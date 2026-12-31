import OMAStatements.S_oeis_a350354

-- Problem: A350354: Number of up/down (or down/up) patterns of length n.
-- Statement: statements/oeis-a350354.lean (declaration OMA.S_oeis_a350354.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Count by actual alphabet, relabel it, and compare binomial sums.
-- Adding one at odd positions changes weak inequalities to strict ones.
-- This enlarges the alphabet by one, so Pascal's identity yields the
-- neighboring pair of summands and the factor of two.
open Finset
open scoped Classical
namespace Alt
open OMA.S_oeis_a350354
variable {n : ℕ}

abbrev Word (n : ℕ) := Fin n → ℕ
def Inv (P : Word n → Prop) := ∀ x y, (∀ i j, x i ≤ x j ↔ y i ≤ y j) → (P x ↔ P y)
noncomputable def F (P : Word n → Prop) (S : Finset ℕ) :=
  (Fintype.piFinset fun _ : Fin n => S).filter fun w => univ.image w = S ∧ P w
noncomputable def sv (P : Word n → Prop) (k : ℕ) := #(F P (Icc 1 k))
noncomputable def W (P : Word n → Prop) (k : ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Icc 1 k).filter P

lemma mem {w : Word n} {S P} : w ∈ F P S ↔ univ.image w = S ∧ P w := by
  simp only [F,mem_filter,Fintype.mem_piFinset]
  exact ⟨And.right,fun h => ⟨fun i => h.1 ▸ mem_image_of_mem w (mem_univ i),h⟩⟩

-- Relabel the alphabet by an arbitrary bijection that preserves the test.
lemma lift {P Q : Word n → Prop} {S T : Finset ℕ} (e : S ≃ T)
    (h : ∀ f : Fin n → S, P (fun i => f i) ↔ Q (fun i => e (f i))) :
    #(F P S) = #(F Q T) := by
  have le {P Q : Word n → Prop} {S T : Finset ℕ} (e : S ≃ T)
      (h : ∀ f : Fin n → S, P (fun i => f i) ↔ Q (fun i => e (f i))) :
      #(F P S) ≤ #(F Q T) := by
    have im (w : F P S) := (mem.mp w.property).1
    let g (w : F P S) (i : Fin n) : S := ⟨w.val i,(im w).le (mem_image_of_mem w.val (mem_univ i))⟩
    let f (w : F P S) : F Q T := ⟨fun i => e (g w i),by
      refine mem.mpr ⟨?_,(h (g w)).mp (mem.mp w.property).2⟩
      ext a
      simp only [mem_image,mem_univ,true_and]
      refine ⟨?_,fun ha => ?_⟩
      · rintro ⟨i,rfl⟩; exact (e _).property
      have m := (e.symm ⟨a,ha⟩).property
      obtain ⟨i,_,b⟩ := mem_image.mp ((im w).ge m)
      exact ⟨i,by rw [show g w i = e.symm ⟨a,ha⟩ from Subtype.ext b]; simp⟩⟩
    apply card_le_card_of_injective (f := f)
    intro w u eq
    exact Subtype.ext (funext fun i => congrArg Subtype.val
      (e.injective (show e (g w i) = e (g u i) from Subtype.ext (congrFun (congrArg Subtype.val eq) i))))
  exact le_antisymm (le e h) (le e.symm fun f => by simpa using (h (e.symm ∘ f)).symm)

lemma mw {P : Word n → Prop} {w m} : w ∈ W P m ↔ (∀ i, 1 ≤ w i ∧ w i ≤ m) ∧ P w := by
  simp [W,Fintype.mem_piFinset]

lemma wordsIn_card {P : Word n → Prop} (hp : Inv P) (m : ℕ) :
    #(W P m) = ∑ k ∈ range (m+1), m.choose k * sv P k := by
  have g : Set.MapsTo (fun w : Word n => univ.image w) ↑(W P m) ↑(Icc 1 m).powerset := by
    intro w hw
    apply mem_powerset.mpr
    rintro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ((mw.mp hw).1 i)
  rw [card_eq_sum_card_fiberwise g]
  suffices ∀ S ∈ (Icc 1 m).powerset, #((W P m).filter fun w => univ.image w=S) = sv P #S by
    rw [sum_congr rfl this,sum_powerset_apply_card (fun k => sv P k)]
    simp
  intro S hs
  have e : S ≃o Icc 1 #S := (S.orderIsoOfFin rfl).symm.trans ((Icc 1 #S).orderIsoOfFin (by simp))
  have p : (W P m).filter (fun w => univ.image w=S) = F P S := by
    ext w
    simp only [mem_filter,mw,mem]
    refine ⟨fun a => ⟨a.2,a.1.2⟩,fun ⟨b,c⟩ => ⟨⟨fun i => mem_Icc.mp (mem_powerset.mp hs ?_),c⟩,b⟩⟩
    rw [← b]; simp
  rw [p]
  exact lift e.toEquiv fun f => hp _ _ fun a b => (e.le_iff_le (x := f a) (y := f b)).symm

lemma binom_inj (a b : ℕ → ℕ)
    (h : ∀ m, ∑ k ∈ range (m + 1), m.choose k * a k =
      ∑ k ∈ range (m + 1), m.choose k * b k) : ∀ k, a k = b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h1 := h k
    rw [sum_range_succ, sum_range_succ, Nat.choose_self, one_mul, one_mul] at h1
    have h2 : ∑ x ∈ range k, k.choose x * a x = ∑ x ∈ range k, k.choose x * b x :=
      sum_congr rfl (fun x hx => by rw [ih x (mem_range.1 hx)])
    omega

lemma pascal_sum (u : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ range (m + 2), (m + 1).choose k * u k =
      ∑ k ∈ range (m + 1), m.choose k * (u k + u (k + 1)) := by
  have h1 : ∑ k ∈ range (m + 1), m.choose k * u k =
      ∑ k ∈ range (m + 1), m.choose (k + 1) * u (k + 1) + u 0 := by
    rw [sum_range_succ' (fun k => m.choose k * u k) m,
      sum_range_succ (fun k => m.choose (k + 1) * u (k + 1)) m]
    simp
  rw [sum_range_succ' (fun k => (m + 1).choose k * u k) (m + 1)]
  simp only [Nat.choose_succ_succ', add_mul, mul_add, sum_add_distrib,
    Nat.choose_zero_right, one_mul]
  omega

lemma allPat (P : Word n → Prop) :
    {w | IsPattern w ∧ P w} = ↑((range (n+1)).biUnion fun k => F P (Icc 1 k)) := by
  ext w
  change (IsPattern w ∧ P w) ↔ w ∈ (range (n+1)).biUnion _
  simp only [mem_biUnion,mem_range,mem,IsPattern]
  constructor
  · rintro ⟨⟨k,p⟩,q⟩
    have e : univ.image w = Icc 1 k := by ext; simp [p]
    have b : #(univ.image w) ≤ n := by simpa using card_image_le (s := univ) (f := w)
    rw [e] at b; simp at b
    exact ⟨k,by omega,e,q⟩
  rintro ⟨k,_,e,q⟩
  exact ⟨⟨k,fun x => by rw [← mem_Icc,← e];simp⟩,q⟩

lemma total (P : Word n → Prop) :
    Set.ncard {w | IsPattern w ∧ P w} = ∑ k ∈ range (n+1), sv P k := by
  rw [allPat,Set.ncard_coe_finset,card_biUnion]
  · rfl
  intro i _ j _ ne
  rw [Function.onFun,disjoint_left]
  intro w u v
  have e := congrArg card ((mem.mp u).1.symm.trans (mem.mp v).1)
  simp at e; exact ne e

lemma inv_upDown : Inv (IsUpDown (n := n)) := by
  intro x y h
  simp only [IsUpDown,lt_iff_not_ge,h]

lemma inv_weaklyUpDown : Inv (IsWeaklyUpDown (n := n)) := by
  intro x y h
  simp only [IsWeaklyUpDown,h]

lemma shift_card (hn : 2 ≤ n) (m : ℕ) :
    #(W (IsWeaklyUpDown (n := n)) m) = #(W (IsUpDown (n := n)) (m+1)) := by
  have r (z : Word n) (hz : z ∈ W IsUpDown (m+1)) (i : Fin n) :
      1+i.val%2 ≤ z i ∧ z i ≤ m+i.val%2 := by
    obtain ⟨b,c⟩ := mw.mp hz
    have := b i
    simp only [IsUpDown,Nat.even_iff,Nat.odd_iff] at c
    by_cases e : i.val=0
    · have := c i ⟨1,by omega⟩ (by simp [e])
      have := b ⟨1,by omega⟩
      omega
    have := c ⟨i.val-1,by omega⟩ i (by simp only; omega)
    simp only at this
    have := b ⟨i.val-1,by omega⟩
    omega
  apply card_nbij' (fun (w : Word n) i => w i+i.val%2) (fun (w : Word n) i => w i-i.val%2)
  · intro w hw
    obtain ⟨b,h⟩ := mw.mp hw
    refine mw.mpr ⟨fun i => by have := b i; beta_reduce; omega,?_⟩
    intro i j e
    have := h i j e
    simp only [Nat.even_iff,Nat.odd_iff] at this ⊢
    omega
  · intro z hz
    refine mw.mpr ⟨fun i => by have := r z hz i; beta_reduce; omega,?_⟩
    intro i j e
    have := (mw.mp hz).2 i j e
    simp only [Nat.even_iff,Nat.odd_iff] at this ⊢
    have := r z hz i
    have := r z hz j
    omega
  · intro w _; funext; simp
  intro z hz; funext i; exact Nat.sub_add_cancel (by have := r z hz i;omega)

lemma weak_eq_two_strict (hn : 2 ≤ n) :
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ IsWeaklyUpDown w} =
      2 * Set.ncard {w : Fin n → ℕ | IsPattern w ∧ IsUpDown w} := by
  have key : ∀ k, sv (IsWeaklyUpDown (n := n)) k =
      sv (IsUpDown (n := n)) k + sv (IsUpDown (n := n)) (k + 1) :=
    binom_inj _ (fun k => sv (IsUpDown (n := n)) k + sv (IsUpDown (n := n)) (k + 1)) (fun m => by
      rw [← wordsIn_card inv_weaklyUpDown m, shift_card hn m, wordsIn_card inv_upDown (m + 1),
        pascal_sum])
  rw [total, total, sum_congr rfl (fun k _ => key k), sum_add_distrib]
  have h1 := sum_range_succ' (fun k => sv (IsUpDown (n := n)) k) (n + 1)
  have h2 := sum_range_succ (fun k => sv (IsUpDown (n := n)) k) (n + 1)
  have z : sv (IsUpDown (n := n)) 0 = 0 := by
    rw [sv,card_eq_zero,eq_empty_iff_forall_notMem]
    intro w hw
    have := (mem.mp hw).1.le (mem_image_of_mem w (mem_univ ⟨0,by omega⟩))
    simp at this
  have b : sv (IsUpDown (n := n)) (n+1) = 0 := by
    rw [sv,card_eq_zero,eq_empty_iff_forall_notMem]
    intro w hw
    have := card_image_le (s := univ) (f := w)
    rw [(mem.mp hw).1] at this; simp at this
  omega

end Alt

theorem OMA.solution : type_of% @OMA.S_oeis_a350354.main := fun _ h => Alt.weak_eq_two_strict h
