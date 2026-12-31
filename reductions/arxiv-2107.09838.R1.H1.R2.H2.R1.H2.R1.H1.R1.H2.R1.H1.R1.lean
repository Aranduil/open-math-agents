import OMAReductions.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1

-- Reduction arxiv-2107.09838.R1.H1.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @Cube-Oakley

namespace OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset

/-!
# A price inequality and a disjoint rearrangement

A level set of a decreasing label can be matched upward to its
reflection by flipping one coordinate at a time. Averaging these
matchings proves the result whenever

  (max b − min m) · gap(d,b) ≤ max b · gap(d,m),

where gap(d,b) pairs d with b minus the reflected b. This includes
disjoint label ranges and allows arbitrary dimension.

Integral assignment duality replaces the optimization over matchings
by natural row and column prices. Any smaller mask splits the price
inequality into independent inequalities on faces. Thus one need only
treat strict records over masks.

For two values L ≤ B of b, remove the decreasing part of m above B.
Its contribution to the target is nonpositive. The rest lives on
the reflection of the low set of b. Rearranging this family so that
paired members are disjoint yields comparable edges after reflection.
The crucial scaling is B · (min(m,B) − L) ≤ (B − L) · m.
-/

/-- Weighted disjoint rearrangement on a hereditary family. The map
on D can depend on both functions. Outside D its values are immaterial. -/
def H1 : Prop := by
  classical
  exact ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    let X := ι → Bool
    ∀ (D : Set X) [DecidablePred (· ∈ D)], IsLowerSet D → ∀ f g : X → ℕ, Antitone f → Monotone g →
    ∃ e : Equiv.Perm X, (∀ x, x ∈ D ↔ e x ∈ D) ∧
      (∀ x ∈ D, ∀ i, x i ≤ !(e x i)) ∧
      (∑ x, if x ∈ D then (f x : ℝ) * g x else 0) ≤
      ∑ x, if x ∈ D then (f x : ℝ) * g (e x) else 0

/-- A sum inequality with only scalar variables. It is only needed at
a strict maximum over all coordinate masks and past the range test. -/
def H2 : Prop := by
  classical
  exact ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    let X := ι → Bool
    ∀ b m d v : X → ℕ, Antitone b → Antitone m → Antitone d → Antitone v →
    (∀ x, b x ≤ m x) → (∃ x, b ⊤ < b x ∧ b x < b ⊥) →
    let c := fun (x : X) i => !(x i)
    let k := fun x => (m x : ℝ) - b x
    let g := fun q : X → ℕ => ∑ x, (d x : ℝ) * ((q x : ℝ) - q (c x))
    let F := fun r : X → X =>
      ∑ x, ((d x : ℝ) * (k (r x) - k x) + (v x : ℝ) * ((b (r x) : ℝ) - b x))
    (b ⊥ : ℝ) * g m < ((b ⊥ : ℝ) - m ⊤) * g b →
    (∀ t : X, (∃ i, t i = false) →
      F (fun x i => if t i then !(x i) else x i) < F c) →
    ∀ u z : X → ℕ,
      (∀ x y, x ≤ y →
        ((d x : ℝ) - d y) * m y - ((v x : ℝ) - v y) * b x ≤ (u x : ℝ) + z y) →
      F c ≤ ∑ x, ((u x : ℝ) + z x)

variable {ι : Type} [DecidableEq ι]

/-- Integral assignment duality, with prices translated to be nonnegative.
The unit price update follows @asieke's Hall argument, specialized here to
one finite type and without an a priori bound on the weights. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afa4d8f4f4f6551a1ccf86150851100b48b6bc97/proofs/opg-linial-berge-path-partition-duality.lean#L959-L1063 (via LTS Wiki)
private theorem cover {X : Type} [Fintype X] [Nonempty X]
    (w : X → X → ℤ) (hw : ∀ x y, 0 ≤ w x y) :
    ∃ (a b : X → ℕ) (e : Equiv.Perm X),
      (∀ x y, w x y ≤ (a x : ℤ) + b y) ∧ ∀ x, w x (e x) = (a x : ℤ) + b (e x) := by
  classical
  let C n := ∃ a b : X → ℤ, (∀ x y, w x y ≤ a x + b y) ∧
    (∑ x, a x) + (∑ y, b y) = n
  have low : ∃ l, ∀ n, C n → l ≤ n := by
    refine ⟨0,?_⟩
    rintro n ⟨a,b,h,rfl⟩
    rw [← sum_add_distrib]
    exact sum_nonneg fun x _ => (hw x x).trans (h x x)
  have live : ∃ n, C n := by
    refine ⟨_,fun x => ∑ y, w x y, fun _ => 0, ?_,rfl⟩
    intro x y
    rw [add_zero]
    exact single_le_sum (f := w x) (fun j _ => hw x j) (mem_univ y)
  obtain ⟨_,⟨a,b,h,rfl⟩,opt⟩ := Int.exists_least_of_bdd low live
  let t x := univ.filter fun y => w x y = a x + b y
  have hall (S : Finset X) : #S ≤ #(S.biUnion t) := by
    let T := S.biUnion t
    let I := fun U : Finset X => fun x => if x ∈ U then (1 : ℤ) else 0
    have update (x y) : w x y ≤ a x - I S x + (b y + I T y) := by
      have edge : x ∈ S → w x y = a x + b y → y ∈ T := fun hx he =>
        mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ y,he⟩⟩
      have := h x y
      simp only [I]
      by_cases hs : x ∈ S
      · by_cases ht : y ∈ T
        · rw [if_pos hs,if_pos ht]
          omega
        · have ne := mt (edge hs) ht
          rw [if_pos hs,if_neg ht]
          omega
      · rw [if_neg hs]
        split <;> omega
    have hsum (U : Finset X) : (∑ x, I U x) = (#U : ℤ) := by
      simp [I, sum_ite_mem]
    have q := opt _ ⟨fun x => a x - I S x, fun y => b y + I T y, update,rfl⟩
    rw [sum_sub_distrib,sum_add_distrib,hsum,hsum] at q
    change #S ≤ #T
    omega
  obtain ⟨e,inj,inT⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  obtain ⟨o,_,ho⟩ := exists_min_image univ a univ_nonempty
  have A (x) : 0 ≤ a x - a o := sub_nonneg.mpr (ho x (mem_univ x))
  have B (y) : 0 ≤ a o + b y := (hw o y).trans (h o y)
  refine ⟨fun x => (a x - a o).toNat, fun y => (a o + b y).toNat,
    Equiv.ofBijective e ⟨inj,Finite.surjective_of_injective inj⟩,?_,?_⟩
  · intro x y
    rw [Int.toNat_of_nonneg (A x),Int.toNat_of_nonneg (B y)]
    linarith only [h x y]
  · intro x
    change w x (e x) = ((a x - a o).toNat : ℤ) + (a o + b (e x)).toNat
    rw [Int.toNat_of_nonneg (A x),Int.toNat_of_nonneg (B (e x)),
      (mem_filter.mp (inT x)).2]
    ring

/-- Total row and column prices are attained by a partial matching for
any integral score on the comparable pairs. -/
private theorem attain {X : Type} [Fintype X] [Nonempty X] [LE X]
    (s : X → X → ℝ) (si : ∀ x y, ∃ n : ℤ, s x y = (n : ℝ)) :
    ∃ (u z : X → ℕ) (P : X → X → Bool),
      (∀ x y, x ≤ y → s x y ≤ (u x : ℝ) + z y) ∧
      (∀ x y, P x y = true → x ≤ y) ∧
      (∀ x y t, P x y = true → P x t = true → y = t) ∧
      (∀ x y t, P x t = true → P y t = true → x = y) ∧
      (∑ x, ((u x : ℝ) + z x)) = ∑ x, ∑ y, if P x y then s x y else 0 := by
  classical
  choose k hk using si
  let w := fun x y => if x ≤ y then max 0 (k x y) else 0
  obtain ⟨u,z,e,hu,he⟩ := cover w (by intro x y; unfold w; split <;> simp)
  let P := fun x y => decide (e x = y ∧ 0 < w x y)
  have ip (x y) : P x y = true ↔ e x = y ∧ 0 < w x y := by simp [P]
  refine ⟨u,z,P,?_,?_,?_,?_,?_⟩
  · intro x y xy
    have h : k x y ≤ (u x : ℤ) + z y :=
      (le_max_right 0 (k x y)).trans (by simpa [w,xy] using hu x y)
    rw [hk]
    exact_mod_cast h
  · intro x y h
    by_contra g
    simpa [w,g] using ((ip x y).mp h).2
  · intro x y t p q
    exact ((ip x y).mp p).1.symm.trans ((ip x t).mp q).1
  · intro x y t p q
    exact e.injective (((ip x t).mp p).1.trans ((ip y t).mp q).1.symm)
  · rw [sum_add_distrib,← Equiv.sum_comp e (fun x => (z x : ℝ)),← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [sum_eq_single (e x)]
    · have hh : (u x : ℝ) + z (e x) = (w x (e x) : ℝ) := by
        exact_mod_cast (he x).symm
      rw [hh,hk]
      by_cases a : x ≤ e x
      · by_cases h : 0 < k x (e x)
        · simp [P,w,a,max_eq_right h.le,h]
        · simp [P,w,a,max_eq_left (le_of_not_gt h)]
      · simp [P,w,a]
    · intro y _ ne
      simp [P,Ne.symm ne]
    · simp

private theorem charge {X : Type} [Fintype X] [LE X] (s : X → X → ℝ)
    (u z : X → ℕ) (price : ∀ x y, x ≤ y → s x y ≤ (u x : ℝ) + z y)
    (P : X → X → Bool)
    (up : ∀ x y, P x y = true → x ≤ y)
    (row : ∀ x y t, P x y = true → P x t = true → y = t)
    (col : ∀ x y t, P x t = true → P y t = true → x = y) :
    (∑ x, ∑ y, if P x y then s x y else 0) ≤ ∑ x, ((u x : ℝ) + z x) := by
  classical
  have once (p : X → Bool) (a : ℕ) (one : ∀ i j, p i = true → p j = true → i = j) :
      (∑ i, if p i then (a : ℝ) else 0) ≤ a := by
    by_cases q : ∃ i, p i = true
    · obtain ⟨i,h⟩ := q
      rw [sum_eq_single i]
      · simp [h]
      · intro j _ ne
        exact if_neg fun r => ne (one j i r h)
      · simp
    · push Not at q
      simp [q]
  calc
    _ ≤ ∑ x, ∑ y, ((if P x y then (u x : ℝ) else 0) +
        (if P x y then (z y : ℝ) else 0)) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      by_cases h : P x y = true
      · simpa [h] using price x y (up x y h)
      · simp [h]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      apply add_le_add (sum_le_sum fun x _ => once (P x) (u x) (row x))
      rw [sum_comm]
      exact sum_le_sum fun y _ => once (fun x => P x y) (z y) (fun i j => col i j y)

/-- Match a lower set upward to its reflection. Flip one coordinate at
a time. Leave a pair alone when both members have the same colour. -/
private theorem reflect (b : (ι → Bool) → ℕ) (hb : Antitone b) (h : ℕ)
    (S : Finset ι) :
    let c := fun (x : ι → Bool) i => if i ∈ S then !(x i) else x i
    ∃ e : Equiv.Perm (ι → Bool), (∀ x, h < b x → x ≤ e x) ∧
      ∀ x, h < b x ↔ h < b (c (e x)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro c
    refine ⟨Equiv.refl _, fun _ _ => le_rfl, fun x => ?_⟩
    simp [c]
  | @insert i S hi ih =>
    let f := fun (x : ι → Bool) j => if j ∈ S then !(x j) else x j
    let t := fun (x : ι → Bool) j => if j = i then !(x j) else x j
    have inv (x : ι → Bool) : t (t x) = x := by
      funext j
      by_cases q : j = i <;> simp [t,q]
    obtain ⟨e,he,he'⟩ := ih
    let A := fun x => h < b (f x)
    let u := fun x => if A x ↔ A (t x) then x else t x
    have ui : Function.Involutive u := by
      intro x
      by_cases a : A x <;> by_cases a' : A (t x) <;> simp [u,inv,a,a']
    have ua (x) : A x ↔ A (t (u x)) := by
      by_cases a : A x <;> by_cases a' : A (t x) <;> simp [u,inv,a,a']
    have uu (x) (a : A x) : x ≤ u x := by
      unfold u
      split
      · exact le_rfl
      next p =>
        have xi : x i = false := by
          by_contra! q
          apply p
          have lt : f (t x) ≤ f x := by
            intro j
            by_cases w : j = i
            · simp [w,f,t,hi,Bool.eq_true_of_not_eq_false q]
            · simp [f,t,w]
          exact iff_of_true a (lt_of_lt_of_le a (hb lt))
        intro j
        by_cases w : j = i <;> simp [t,w,xi]
    intro c
    have eq (x) : c x = f (t x) := by
      funext j
      by_cases w : j = i <;> simp [c,f,t,w,hi]
    refine ⟨e.trans (ui.toPerm u), fun x hx =>
      (he x hx).trans (uu (e x) ((he' x).mp hx)), fun x => ?_⟩
    rw [eq]
    exact (he' x).trans (ua (e x))

variable [Fintype ι]

private theorem count_levels (a N : ℕ) (le : a ≤ N) (r : ℝ) :
    (∑ h ∈ range N, if h < a then r else 0) = a * r := by
  rw [← sum_filter]
  have e : (range N).filter (fun h => h < a) = range a := by
    ext h
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun t => t.trans_le le
  rw [e,sum_const,card_range,nsmul_eq_mul]

/-- A lower test on each edge of a matching suffices. The lower test
need not be nonnegative or monotone. -/
private theorem score_levels (b : (ι → Bool) → ℕ) (hb : Antitone b)
    (N : ℕ) (nb : ∀ x, b x ≤ N)
    (f : (ι → Bool) → ℝ) (s : (ι → Bool) → (ι → Bool) → ℝ)
    (bound : ∀ x y, x ≤ y → f x - f y ≤ s x y) :
    let c := fun (x : ι → Bool) i => !(x i)
    ∃ P : (ι → Bool) → (ι → Bool) → Bool,
      (∀ x y, P x y = true → x ≤ y) ∧
      (∀ x y z, P x y = true → P x z = true → y = z) ∧
      (∀ x y z, P x z = true → P y z = true → x = y) ∧
      (∑ x, f x * ((b x : ℝ) - b (c x))) ≤
        N * (∑ x, ∑ y, if P x y then s x y else 0) := by
  classical
  intro c
  let R h := ∑ x, ((if h < b x then f x else 0) - (if h < b (c x) then f x else 0))
  have eq : (∑ x, f x * ((b x : ℝ) - b (c x))) = ∑ h ∈ range N, R h := by
    unfold R
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_sub_distrib,count_levels _ _ (nb x),count_levels _ _ (nb (c x))]
    ring
  obtain ⟨h,hi,hh⟩ := exists_max_image (insert 0 (range N)) R (by simp)
  obtain ⟨e,up,test⟩ := reflect b hb h univ
  have T (x) : h < b x ↔ h < b (c (e x)) := by simpa [c] using test x
  let P := fun x y => decide (h < b x ∧ e x = y)
  have iffP (x y) : P x y = true ↔ h < b x ∧ e x = y := by simp [P]
  refine ⟨P,fun x y w => ?_,fun x y z w w' => ?_,fun x y z w w' => ?_,?_⟩
  · rw [← ((iffP x y).mp w).2]
    exact up x ((iffP x y).mp w).1
  · exact ((iffP x y).mp w).2.symm.trans ((iffP x z).mp w').2
  · exact e.injective (((iffP x z).mp w).2.trans ((iffP y z).mp w').2.symm)
  have lower : R h ≤ ∑ x, ∑ y, if P x y then s x y else 0 := by
    unfold R
    rw [sum_sub_distrib, ← Equiv.sum_comp e (fun z => if h < b (c z) then f z else 0),
      ← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [sum_eq_single (e x)]
    · by_cases z : h < b x
      · simpa [P,z,(T x).mp z] using bound x (e x) (up x z)
      · simp [P,z,mt (T x).mpr z]
    · intro y _ ne
      simp [P,Ne.symm ne]
    · simp
  rw [eq]
  calc
    _ ≤ ∑ _j ∈ range N, R h :=
      sum_le_sum fun j hj => hh j (mem_insert_of_mem hj)
    _ = (N : ℝ) * R h := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

/-- Opposite vertices minimize this pairing relative to identical ones. -/
private theorem opp_nonneg (d b : (ι → Bool) → ℕ) (hd : Antitone d) (hb : Antitone b) :
    0 ≤ ∑ x, (d x : ℝ) * ((b x : ℝ) - b (fun i => !(x i))) := by
  have q := score_levels b hb (b ⊥) (fun _ => hb bot_le)
    (fun x => -(d x : ℝ)) (fun _ _ => 0) (by
      intro x y le
      exact sub_nonpos.mpr (neg_le_neg (by exact_mod_cast hd le)))
  obtain ⟨P,_,_,_,ep⟩ := q
  simpa only [neg_mul, sum_neg_distrib, ite_self, sum_const_zero, mul_zero,
    neg_nonpos] using ep

/-- A threshold test. This includes every instance where the range of
b lies weakly below the entire range of m. The other two labels and the
number of coordinates are arbitrary. -/
private theorem separated (b m d v : (ι → Bool) → ℕ)
    (hb : Antitone b) (hm : Antitone m) (hd : Antitone d) (hv : Antitone v) :
    let c := fun (x : ι → Bool) i => !(x i)
    let gap := fun q : (ι → Bool) → ℕ => ∑ x, (d x : ℝ) * ((q x : ℝ) - q (c x))
    let k := fun x => (m x : ℝ) - b x
    ((b ⊥ : ℝ) - m ⊤) * gap b ≤ b ⊥ * gap m →
    ∃ P : (ι → Bool) → (ι → Bool) → Bool,
      (∀ x y, P x y = true → x ≤ y) ∧
      (∀ x y z, P x y = true → P x z = true → y = z) ∧
      (∀ x y z, P x z = true → P y z = true → x = y) ∧
      (∑ x, ((d x : ℝ) * (k (c x) - k x) + (v x : ℝ) * ((b (c x) : ℝ) - b x))) ≤
      ∑ x, ∑ y, if P x y then
        ((d x : ℝ) - d y) * m y - ((v x : ℝ) - v y) * b x else 0 := by
  intro c gap k test
  let s := fun x y => ((d x : ℝ) - d y) * m y - ((v x : ℝ) - v y) * b x
  let f := fun x => (m ⊤ : ℝ) * d x - (b ⊥ : ℝ) * v x
  have bd (x y) (xy : x ≤ y) : f x - f y ≤ s x y := by
    have dx : (d y : ℝ) ≤ d x := by exact_mod_cast hd xy
    have vx : (v y : ℝ) ≤ v x := by exact_mod_cast hv xy
    have mb : (m ⊤ : ℝ) ≤ m y := by exact_mod_cast hm (le_top (a := y))
    have bb : (b x : ℝ) ≤ b ⊥ := by exact_mod_cast hb (bot_le (a := x))
    unfold f s
    linarith only [mul_nonneg (sub_nonneg.mpr dx) (sub_nonneg.mpr mb),
      mul_nonneg (sub_nonneg.mpr vx) (sub_nonneg.mpr bb)]
  by_cases z : b ⊥ = 0
  · have bx (x) : b x = 0 := Nat.eq_zero_of_le_zero ((hb bot_le).trans_eq z)
    refine ⟨fun _ _ => false, by simp, by simp, by simp, ?_⟩
    have g := opp_nonneg d m hd hm
    simp only [c,k,bx,Nat.cast_zero,sub_zero,mul_zero,add_zero,
      Bool.false_eq_true, if_false,sum_const_zero]
    have eq (x : ι → Bool) : (m (fun i => !(x i)) : ℝ) - m x =
        -((m x : ℝ) - m (fun i => !(x i))) := by ring
    simp_rw [eq, mul_neg, sum_neg_distrib, neg_nonpos]
    exact g
  obtain ⟨P,up,row,col,sc⟩ := score_levels b hb (b ⊥) (fun _ => hb bot_le) f s bd
  refine ⟨P,up,row,col,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (b ⊥ : ℝ) by exact_mod_cast Nat.pos_of_ne_zero z)
  apply le_trans _ sc
  have eq (x) :
      f x * ((b x : ℝ) - b (c x)) -
      b ⊥ * ((d x : ℝ) * (k (c x) - k x) + (v x : ℝ) * ((b (c x) : ℝ) - b x)) =
      (b ⊥ : ℝ) * ((d x : ℝ) * ((m x : ℝ) - m (c x))) -
      ((b ⊥ : ℝ) - m ⊤) * ((d x : ℝ) * ((b x : ℝ) - b (c x))) := by
    unfold f k
    ring
  apply sub_nonneg.mp
  rw [mul_sum,← sum_sub_distrib]
  rw [sum_congr rfl (fun x _ => eq x)]
  rw [sum_sub_distrib,← mul_sum,← mul_sum]
  exact sub_nonneg.mpr test

private theorem reorder (D : Set (ι → Bool)) [DecidablePred (· ∈ D)]
    (e : Equiv.Perm (ι → Bool)) (mem : ∀ x, x ∈ D ↔ e x ∈ D)
    (d v g : (ι → Bool) → ℕ) (r : ℝ)
    (ok : (∑ x, if x ∈ D then (d x : ℝ) * g x else 0) ≤
      ∑ x, if x ∈ D then (d x : ℝ) * g (e x) else 0) :
    let c := fun (x : ι → Bool) i => !(x i)
    let F := fun x y => ((d x : ℝ) - d (c y)) * g y - r * ((v x : ℝ) - v (c y))
    (∑ x, if x ∈ D then F x x else 0) ≤
    ∑ x, if x ∈ D then F x (e x) else 0 := by
  intro c F
  let G := fun x => r * (v (c x) : ℝ) - (d (c x) : ℝ) * g x
  have eq (x y) : (if x ∈ D then F x y else 0) =
      (if x ∈ D then (d x : ℝ) * g y else 0) -
      (if x ∈ D then r * v x else 0) + (if x ∈ D then G y else 0) := by
    by_cases hx : x ∈ D <;> simp [hx,F,G]
    ring
  have perm : (∑ x, if x ∈ D then G (e x) else 0) = ∑ x, if x ∈ D then G x else 0 := by
    refine Fintype.sum_equiv e _ _ fun x => ?_
    exact if_congr (mem x) rfl rfl
  simp only [eq,sum_add_distrib,sum_sub_distrib,perm]
  gcongr

private theorem transfer (B L m b : ℕ) (lb : L ≤ m) (low : L ≤ B) (h : b ≤ B)
    (d v p : ℝ) (hd : 0 ≤ d) (hv : 0 ≤ v) (hp : d*m - v*b ≤ p) :
    (B : ℝ) * (d * (↑(min m B - L) : ℝ) - ((B : ℝ)-L)*v) ≤
      ((B : ℝ)-L) * p := by
  have non : (L : ℝ) ≤ B := by exact_mod_cast low
  have atmost : (b : ℝ) ≤ B := by exact_mod_cast h
  have scale : (B : ℝ) * (↑(min m B - L) : ℝ) ≤ ((B : ℝ)-L)*m := by
    rw [Nat.cast_sub (le_min lb low)]
    rcases le_total m B with a|a
    · rw [min_eq_left a]
      have t : (m : ℝ) ≤ B := by exact_mod_cast a
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (sub_nonneg.mpr t)]
    · rw [min_eq_right a]
      have t : (B : ℝ) ≤ m := by exact_mod_cast a
      linarith only [mul_nonneg (sub_nonneg.mpr non) (sub_nonneg.mpr t)]
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr non),
    mul_le_mul_of_nonneg_left scale hd, mul_nonneg (sub_nonneg.mpr non)
      (mul_nonneg hv (sub_nonneg.mpr atmost))]

/-- Remove the decreasing part above B. The label b takes only
the values L and B. On the remaining part write everything on D. -/
private theorem two_levels (b m d v : (ι → Bool) → ℕ)
    (B L : ℕ) (lh : L ≤ B) (two : ∀ x, b x = L ∨ b x = B)
    (lb : ∀ x, L ≤ b x) (bm : ∀ x, b x ≤ m x)
    (hm : Antitone m) (hd : Antitone d) :
    let c := fun (x : ι → Bool) i => !(x i)
    let D := fun x => b (c x) = L
    let r := (B : ℝ) - L
    let g := fun x => min (m (c x)) B - L
    let k := fun x => (m x : ℝ) - b x
    (∑ x, ((d x : ℝ) * (k (c x) - k x) + (v x : ℝ) * ((b (c x) : ℝ) - b x))) ≤
      ∑ x, if D x then
        ((d x : ℝ) - d (c x)) * g x - r * ((v x : ℝ) - v (c x)) else 0 := by
  intro c D r g k
  let a := fun x => m x - B
  have ca : Function.Involutive c := by intro x; funext i; simp [c]
  have ha : Antitone a := fun _ _ h => Nat.sub_le_sub_right (hm h) B
  have good : 0 ≤ ∑ x, (d x : ℝ) * ((a x : ℝ) - a (c x)) := opp_nonneg d a hd ha
  have vk (x) : k (c x) = (a (c x) : ℝ) + if D x then (g x : ℝ) else 0 := by
    have eb := bm (c x)
    unfold k g a
    by_cases h : D x
    · rw [if_pos h]
      change b (c x) = L at h
      rw [h,← Nat.cast_sub ((lb (c x)).trans eb),← Nat.cast_add]
      congr 1
      omega
    · rw [if_neg h,add_zero]
      change b (c x) ≠ L at h
      have e := (two (c x)).resolve_left h
      rw [e,Nat.cast_sub (by omega)]
  have vb (x) : (b (c x) : ℝ) = B - if D x then r else 0 := by
    by_cases h : D x
    · rw [if_pos h]
      change b (c x) = L at h
      unfold r
      rw [h]
      ring
    · rw [if_neg h,sub_zero]
      exact congrArg Nat.cast ((two (c x)).resolve_left h)
  let A := fun x => if D x then (d (c x) : ℝ) * g x - r * v (c x) else 0
  have eq (x) :
      (d x : ℝ) * (k (c x) - k x) + (v x : ℝ) * ((b (c x) : ℝ) - b x) =
      (if D x then ((d x : ℝ) - d (c x)) * g x - r * ((v x : ℝ) - v (c x)) else 0)
      + (A x - A (c x)) - (d x : ℝ) * ((a x : ℝ) - a (c x)) := by
    have ik := vk (c x)
    have ib := vb (c x)
    simp only [ca x] at ik ib
    rw [vk x,ik,vb x,ib]
    simp only [A,ca x]
    split_ifs <;> ring
  simp_rw [eq]
  have ac : ∑ x, A (c x) = ∑ x, A x := Equiv.sum_comp (ca.toPerm c) A
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,ac,sub_self,add_zero]
  exact sub_le_self _ good

/- The first hypothesis suffices whenever b has at most two values.
The lower value can be positive. We charge only a fraction (B − L)/B
of each row and column price. -/
set_option maxHeartbeats 1000000 in
private theorem binary (small : H1)
    (b m d v : (ι → Bool) → ℕ)
    (hb : Antitone b) (hm : Antitone m) (hd : Antitone d) (hv : Antitone v)
    (bm : ∀ x, b x ≤ m x)
    (u z : (ι → Bool) → ℕ) (price : ∀ x y, x ≤ y →
      ((d x : ℝ) - d y) * m y - ((v x : ℝ) - v y) * b x ≤ (u x : ℝ) + z y)
    (two : ∀ x, b x = b ⊤ ∨ b x = b ⊥) (pos : 0 < b ⊥) :
    let c := fun (x : ι → Bool) i => !(x i)
    let k := fun x => (m x : ℝ) - b x
    (∑ x, ((d x : ℝ) * (k (c x) - k x) + (v x : ℝ) * ((b (c x) : ℝ) - b x))) ≤
      ∑ x, ((u x : ℝ) + z x) := by
  classical
  intro c k
  let B := b ⊥
  let L := b ⊤
  let r := (B : ℝ) - L
  let D : Set (ι → Bool) := {x | b (c x) = L}
  let g := fun x => min (m (c x)) B - L
  have lb (x) : L ≤ b x := hb le_top
  have lh : L ≤ B := lb ⊥
  have ac : Antitone c := by
    intro x y h i
    have q := h i
    change (!(y i)) ≤ !(x i)
    revert q
    cases x i <;> cases y i <;> simp
  have lo : IsLowerSet D := by
    intro x y xy hy
    change b (c y) = L
    change b (c x) = L at hy
    exact le_antisymm ((hb (ac xy)).trans_eq hy) (lb _)
  have mg : Monotone g := by
    intro x y xy
    exact Nat.sub_le_sub_right (min_le_min_right B (hm (ac xy))) L
  obtain ⟨e,mem,disj,better⟩ := small ι D lo d g hd mg
  have p := reorder D e mem d v g r better
  have inv : Function.Involutive c := by intro x; funext i; simp [c]
  let t := e.trans (inv.toPerm c)
  have mt (x) (h : x ∈ D) : x ≤ t x := disj x h
  have le : r ≤ (B : ℝ) := sub_le_self _ (Nat.cast_nonneg L)
  have pb : 0 < (B : ℝ) := by exact_mod_cast pos
  have T := two_levels b m d v B L lh two lb bm hm hd
  apply le_trans T
  apply le_trans p
  apply le_of_mul_le_mul_left _ pb
  rw [mul_sum]
  calc
    _ ≤ ∑ x, (B : ℝ) * ((u x : ℝ) + z (t x)) := by
      refine sum_le_sum fun x _ => ?_
      by_cases h : x ∈ D
      · rw [if_pos h]
        have dx : 0 ≤ (d x : ℝ) - d (t x) := sub_nonneg.mpr (by exact_mod_cast hd (mt x h))
        have vx : 0 ≤ (v x : ℝ) - v (t x) := sub_nonneg.mpr (by exact_mod_cast hv (mt x h))
        exact (transfer B L (m (t x)) (b x) ((lb _).trans (bm _)) lh
          (hb bot_le) _ _ _ dx vx (price x (t x) (mt x h))).trans
            (mul_le_mul_of_nonneg_right le (by positivity))
      · rw [if_neg h,mul_zero]
        positivity
    _ = _ := by
      rw [← mul_sum,sum_add_distrib,sum_add_distrib,Equiv.sum_comp t (fun x => (z x : ℝ))]

/- A minimal failure of the inequality must be a strict record
among the masks. Otherwise apply the claim to each face of a smaller
cube, using the same row and column prices. -/
set_option maxHeartbeats 1400000 in
private theorem prices (small : H1) (large : H2) (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
    ∀ (b m d v : (ι → Bool) → ℕ), Antitone b → Antitone m → Antitone d → Antitone v →
    (∀ x, b x ≤ m x) → ∀ u z : (ι → Bool) → ℕ,
    (∀ x y, x ≤ y →
      ((d x : ℝ) - d y) * m y - ((v x : ℝ) - v y) * b x ≤ (u x : ℝ) + z y) →
    let c := fun (x : ι → Bool) i => !(x i)
    let k := fun x => (m x : ℝ) - b x
    (∑ x, ((d x : ℝ) * (k (c x) - k x) + (v x : ℝ) * ((b (c x) : ℝ) - b x))) ≤
      ∑ x, ((u x : ℝ) + z x) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι _ _ card b m d v hb hm hd hv bm u z price c k
    let g := fun q : (ι → Bool) → ℕ => ∑ x, (d x : ℝ) * ((q x : ℝ) - q (c x))
    by_cases low : ((b ⊥ : ℝ) - m ⊤) * g b ≤ (b ⊥ : ℝ) * g m
    · obtain ⟨P,up,row,col,ok⟩ := separated b m d v hb hm hd hv low
      exact ok.trans (charge _ u z price P up row col)
    have pos : 0 < b ⊥ := by
      by_contra! h
      have e : b ⊥ = 0 := Nat.eq_zero_of_le_zero h
      apply low
      rw [e,Nat.cast_zero,zero_mul,zero_sub]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        (opp_nonneg d b hd hb)
    by_cases many : ∃ x, b ⊤ < b x ∧ b x < b ⊥
    · let F := fun r : (ι → Bool) → (ι → Bool) =>
        ∑ x, ((d x : ℝ) * (k (r x) - k x) + (v x : ℝ) * ((b (r x) : ℝ) - b x))
      by_cases recd : ∀ t : ι → Bool, (∃ i, t i = false) →
          F (fun x i => if t i then !(x i) else x i) < F c
      · exact large ι b m d v hb hm hd hv bm many (lt_of_not_ge low) recd u z price
      push Not at recd
      obtain ⟨t,⟨i,ti⟩,win⟩ := recd
      apply le_trans win
      let flip := fun (x : ι → Bool) j => if t j then !(x j) else x j
      -- The face maps follow the mask decomposition in our parent reduction.
      -- Source: https://github.com/lefttosolve2/open-math-agents/blob/d3287f42a1499d92fd674d37136230aecf8133c2/reductions/arxiv-2107.09838.R1.H1.R2.H2.R1.H2.R1.H1.R1.H2.R1.lean#L135-L175 (via LTS Wiki)
      let p := fun j => t j = false
      let Y := {j // ¬p j}
      let e := Equiv.piEquivPiSubtypeProd p (fun _ => Bool)
      have lt : Fintype.card Y < n := by
        rw [← card]
        exact Fintype.card_subtype_lt (x := i) (not_not.mpr ti)
      let L := fun x => (d x : ℝ) * (k (flip x) - k x) + (v x : ℝ) * ((b (flip x) : ℝ) - b x)
      change ∑ x, L x ≤ ∑ x, ((u x : ℝ) + z x)
      rw [← e.symm.sum_comp L,← e.symm.sum_comp (fun x => (u x : ℝ) + z x),
        Fintype.sum_prod_type,Fintype.sum_prod_type]
      refine sum_le_sum fun a _ => ?_
      let j := fun (x : Y → Bool) => e.symm (a,x)
      have mono : Monotone j := by
        intro x y xy h
        unfold j e
        rw [Equiv.piEquivPiSubtypeProd_symm_apply,Equiv.piEquivPiSubtypeProd_symm_apply]
        split
        · exact le_rfl
        · exact xy _
      have comp (x : Y → Bool) : j (fun h => !(x h)) = flip (j x) := by
        funext h
        unfold j e flip
        simp only [Equiv.piEquivPiSubtypeProd_symm_apply]
        by_cases w : p h
        · rw [dif_pos w,dif_pos w,show t h = false from w]
          rfl
        · rw [dif_neg w,dif_neg w,show t h = true from Bool.eq_true_of_not_eq_false w]
          rfl
      have q := ih (Fintype.card Y) lt Y rfl (b ∘ j) (m ∘ j) (d ∘ j) (v ∘ j)
        (hb.comp_monotone mono) (hm.comp_monotone mono) (hd.comp_monotone mono)
        (hv.comp_monotone mono) (fun x => bm (j x)) (u ∘ j) (z ∘ j)
        (fun x y h => price _ _ (mono h))
      simp only [Function.comp_apply,comp] at q
      exact q
    · apply binary small b m d v hb hm hd hv bm u z price _ pos
      intro x
      have l : b ⊤ ≤ b x := hb le_top
      have h : b x ≤ b ⊥ := hb bot_le
      by_contra! ne
      exact many ⟨x,lt_of_le_of_ne l ne.1.symm,lt_of_le_of_ne h ne.2⟩

theorem main : H1 → H2 → OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro small large ι _ _ X b m d v hb hm hd hv bm k c
  let s := fun x y => ((d x : ℝ) - d y) * m y - ((v x : ℝ) - v y) * b x
  have si (x y) : ∃ n : ℤ, s x y = (n : ℝ) := by
    refine ⟨((d x : ℤ) - d y) * m y - ((v x : ℤ) - v y) * b x, ?_⟩
    unfold s
    push_cast
    rfl
  obtain ⟨u,z,P,price,up,row,col,eq⟩ := attain s si
  exact ⟨P,up,row,col,(prices small large _ ι rfl b m d v hb hm hd hv bm u z price).trans_eq eq⟩

end OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
