import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @surjray
/-
# Erdős 810 via a common random cut

Expose one fresh sign at a time. On disagreement we can cancel two
scores. On agreement the waiting set grows by one. Its squared size
increases by one on average. Once it has no edge to the unseen vertices,
the waiting set pays for one vertex of an independent set.

All symbol classes use the same cut of the columns. Scores may depend
on the entire cut. H1 and the converse are proved here. H2 remains open.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- No independence between different classes of vertices is required. -/
def H1 : Prop :=
  ∀ (X I J : Type) [DecidableEq X] [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] (T : Finset X) (r : X → I) (d : X → J)
    (G : X → X → Prop) (w : (I → Bool) → X → ℝ),
    (∀ x ∈ T, ∀ y ∈ T, d x = d y → r x = r y → x = y) →
    (∀ x y, G x y → G y x) → (∀ x, ¬ G x x) → (∀ x y, G x y → d x = d y) →
    (∀ s x, x ∈ T → w s x ≤ 1) →
    (∀ s x, x ∈ T → ∀ y ∈ T, G x y → s (r x) ≠ s (r y) → w s x + w s y ≤ 0) →
    ∀ t : ℝ, 0 ≤ t →
    ∃ A : Finset X, A ⊆ T ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ G x y) ∧
      (∑ s, ∑ x ∈ T, 2*t*w s x) ≤
        Fintype.card (I → Bool) * ((T.card : ℝ) + t^2*A.card)

/-- Only diagonals split by the current column cut constrain the scores.
Both crosses are tested in the fixed marked set. -/
def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ q : ℕ, k ≤ q →
    let n := 2*q
    ∃ (L : Fin n → Fin n → Fin n) (T : Finset (Fin n × Fin n))
      (w : (Fin n → Bool) → Fin n × Fin n → ℝ),
      (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective (fun i => L i j)) ∧
      (∀ s x, x ∈ T → w s x ≤ 1) ∧
      (∀ s x, x ∈ T → ∀ y ∈ T, L x.1 x.2 = L y.1 y.2 →
        (x.1,y.2) ∈ T → (y.1,x.2) ∈ T → s x.2 ≠ s y.2 → w s x + w s y ≤ 0) ∧
      (Fintype.card (Fin n → Bool) : ℝ) * (n : ℝ)^2 ≤
        K * (∑ s, ∑ x ∈ T, w s x)

variable {X I J : Type} [DecidableEq X] [DecidableEq I]

variable [Fintype I]

omit [DecidableEq X] [Fintype I] in
theorem equal_halves (F : Finset (I → Bool)) (i j : I) (ne : i ≠ j)
    (fresh : ∀ s ∈ F, (fun k => if k = i then !(s k) else s k) ∈ F) :
    (F.filter fun s => s i = s j).card = (F.filter fun s => ¬ s i = s j).card := by
  let f := fun (s : I → Bool) k => if k = i then !(s k) else s k
  have ff (s : I → Bool) : f (f s) = s := by
    funext k
    by_cases h : k = i <;> simp [f,h]
  refine card_bij (fun s _ => f s) ?_ ?_ ?_
  · intro s hs
    obtain ⟨a,b⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨fresh _ a,by simp [f,ne.symm,b]⟩
  · intro s _ t _ h
    simpa only [ff] using congrArg f h
  · intro s hs
    obtain ⟨a,b⟩ := mem_filter.mp hs
    refine ⟨f s,mem_filter.mpr ⟨fresh _ a,?_⟩,ff s⟩
    simp only [f,if_pos rfl,if_neg ne.symm]
    cases h : s i <;> cases e : s j <;> simp_all

/-- Average the two next states. The new squared sizes are (w+1)^2 and (w-1)^2. -/
theorem split_bound (x y N w a t : ℝ) (f g : ℝ)
    (eq : f = g) (l : x ≤ f * (N-1+(w+1)^2+t^2*a))
    (r : y ≤ g * (N-1+(w-1)^2+t^2*a)) :
    x+y ≤ (f+g)*(N+w^2+t^2*a) := by
  subst g
  linarith only [l,r]

omit [Fintype I] in
set_option maxHeartbeats 800000 in
/-- R consists of unseen vertices. The cuts still available in F are
closed under changing any of their signs. W is the waiting set. -/
theorem play (T : Finset X) (r : X → I) (G : X → X → Prop)
    (w : (I → Bool) → X → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (inj : ∀ x ∈ T, ∀ y ∈ T, r x = r y → x = y)
    (symm : ∀ x y, G x y → G y x) (diag : ∀ x, ¬ G x x)
    (one : ∀ s x, x ∈ T → w s x ≤ 1)
    (zero : ∀ s x, x ∈ T → ∀ y ∈ T, G x y → s (r x) ≠ s (r y) → w s x + w s y ≤ 0)
    (fuel : ℕ) (R W : Finset X) (F : Finset (I → Bool)) (a : ℝ)
    (size : 2*R.card + W.card ≤ fuel)
    (sub : W ∪ R ⊆ T) (dis : Disjoint W R)
    (fresh : ∀ x ∈ R, ∀ s ∈ F, (fun k => if k = r x then !(s k) else s k) ∈ F)
    (cap : ∀ A : Finset X, A ⊆ W ∪ R → (∀ x ∈ A, ∀ y ∈ A, ¬ G x y) → (A.card : ℝ) ≤ a) :
    (∑ s ∈ F, ∑ z ∈ W ∪ R, 2*t*w s z) ≤
      F.card * ((R.card : ℝ)+(W.card : ℝ)^2+t^2*a) := by
  induction fuel generalizing R W F a with
  | zero =>
    have r0 : R = ∅ := card_eq_zero.mp (by omega)
    have w0 : W = ∅ := card_eq_zero.mp (by omega)
    have ha : 0 ≤ a := by simpa using cap ∅ (empty_subset _) (by simp)
    rw [w0,r0]
    simp only [empty_union, sum_empty, sum_const_zero,card_empty,Nat.cast_zero,
      zero_add]
    positivity
  | succ fuel ih =>
    have sw : W ⊆ T := Subset.trans subset_union_left sub
    have sr : R ⊆ T := Subset.trans subset_union_right sub
    by_cases hit : ∃ x ∈ R, ∃ y ∈ W, G x y
    · obtain ⟨x,hx,y,hy,edge⟩ := hit
      have xy : x ≠ y := fun h => diag y (h ▸ edge)
      have ne : r x ≠ r y := fun h => xy (inj x (sr hx) y (sw hy) h)
      have xw : x ∉ W := fun h => disjoint_left.mp dis h hx
      let p := fun s : I → Bool => s (r x) = s (r y)
      let S := F.filter p
      let D := F.filter fun s => ¬ p s
      have sd : S.card = D.card := equal_halves F _ _ ne (fresh x hx)
      have halves : S.card + D.card = F.card := card_filter_add_card_filter_not p
      have same (z) (hz : z ∈ R.erase x) (s) :
          p (fun k => if k = r z then !(s k) else s k) ↔ p s := by
        obtain ⟨zx,zr⟩ := mem_erase.mp hz
        have nx : r x ≠ r z := fun h => zx (inj z (sr zr) x (sr hx) h.symm)
        have ny : r y ≠ r z := fun h => disjoint_left.mp dis hy
          ((inj z (sr zr) y (sw hy) h.symm) ▸ zr)
        simp only [p,if_neg nx,if_neg ny]
      have move : insert x W ∪ R.erase x = W ∪ R := by
        ext z
        simp only [mem_union,mem_insert,mem_erase]
        grind
      have left := ih (R.erase x) (insert x W) S a
        (by rw [card_erase_of_mem hx,card_insert_of_notMem xw]; have := card_pos.mpr ⟨x,hx⟩; omega)
        (by rw [move]; exact sub)
        (disjoint_insert_left.mpr ⟨notMem_erase _ _,dis.mono_right (erase_subset _ _)⟩)
        (fun z hz s hs => mem_filter.mpr ⟨fresh z (mem_of_mem_erase hz) s (mem_filter.mp hs).1,
          (same z hz s).mpr (mem_filter.mp hs).2⟩) (by rw [move]; exact cap)
      have smaller : W.erase y ∪ R.erase x ⊆ W ∪ R :=
        union_subset_union (erase_subset _ _) (erase_subset _ _)
      have ded := dis.mono (erase_subset y W) (erase_subset x R)
      have right := ih (R.erase x) (W.erase y) D a
        (by rw [card_erase_of_mem hx,card_erase_of_mem hy]; omega)
        (smaller.trans sub) ded
        (fun z hz s hs => mem_filter.mpr ⟨fresh z (mem_of_mem_erase hz) s (mem_filter.mp hs).1,
          mt (same z hz s).mp (mem_filter.mp hs).2⟩)
        (fun A ha => cap A (ha.trans smaller))
      have re : ((R.erase x).card : ℝ) = R.card-1 := by
        rw [card_erase_of_mem hx,Nat.cast_sub (card_pos.mpr ⟨x,hx⟩),Nat.cast_one]
      have we : ((W.erase y).card : ℝ) = W.card-1 := by
        rw [card_erase_of_mem hy,Nat.cast_sub (card_pos.mpr ⟨y,hy⟩),Nat.cast_one]
      rw [move,re,card_insert_of_notMem xw,Nat.cast_add,Nat.cast_one] at left
      rw [re,we] at right
      rw [← sum_filter_add_sum_filter_not F p,← halves,Nat.cast_add]
      apply split_bound _ _ _ _ _ _ _ _ (congrArg Nat.cast sd) left
      refine le_trans ?_ right
      apply sum_le_sum
      intro s hs
      rw [sum_union dis,sum_union ded]
      have neg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*t by positivity)
        (zero s x (sr hx) y (sw hy) edge (mem_filter.mp hs).2)
      linarith only [W.add_sum_erase (fun z => 2*t*w s z) hy,
        R.add_sum_erase (fun z => 2*t*w s z) hx,neg]
    · rcases W.eq_empty_or_nonempty with hw|⟨y,hy⟩
      · subst W
        rcases R.eq_empty_or_nonempty with hr|⟨x,hx⟩
        · have ha : 0 ≤ a := by simpa using cap ∅ (empty_subset _) (by simp)
          rw [hr]
          simp only [empty_union,sum_empty,sum_const_zero,card_empty,Nat.cast_zero,zero_add]
          positivity
        have move : {x} ∪ R.erase x = ∅ ∪ R := by simp [hx]
        have first := ih (R.erase x) {x} F a
          (by rw [card_erase_of_mem hx,card_singleton]; have := card_pos.mpr ⟨x,hx⟩; omega)
          (by rw [move]; exact sub) (by simp)
          (fun z hz => fresh z (mem_of_mem_erase hz)) (by rw [move]; exact cap)
        rw [move,card_erase_of_mem hx,Nat.cast_sub (card_pos.mpr ⟨x,hx⟩),card_singleton,
          Nat.cast_one,one_pow,sub_add_cancel] at first
        simpa using first
      have drop (A : Finset X) (ha : A ⊆ ∅ ∪ R) (ok : ∀ x ∈ A, ∀ z ∈ A, ¬ G x z) :
          (A.card : ℝ) ≤ a-1 := by
        rw [empty_union] at ha
        have ya : y ∉ A := fun h => disjoint_left.mp dis hy (ha h)
        have h := cap (insert y A) (insert_subset (mem_union_left _ hy)
          (ha.trans subset_union_right)) (by
            intro x hx z hz
            rcases mem_insert.mp hx with rfl|hxA <;> rcases mem_insert.mp hz with rfl|hzA
            · exact diag _
            · exact fun g => hit ⟨z,ha hzA,_,hy,symm _ _ g⟩
            · exact fun g => hit ⟨x,ha hxA,_,hy,g⟩
            · exact ok x hxA z hzA)
        rw [card_insert_of_notMem ya,Nat.cast_add,Nat.cast_one] at h
        linarith only [h]
      have rest := ih R ∅ F (a-1)
        (by rw [card_empty]; have := card_pos.mpr ⟨y,hy⟩; omega)
        (by simpa using sr) (by simp) fresh drop
      simp only [empty_union,card_empty,Nat.cast_zero] at rest
      have bound (s : I → Bool) : ∑ z ∈ W, 2*t*w s z ≤ W.card*(2*t) := by
        calc
          _ ≤ ∑ _z ∈ W, 2*t := sum_le_sum fun z hz =>
            mul_le_of_le_one_right (by positivity) (one s z (sw hz))
          _ = _ := by rw [sum_const,nsmul_eq_mul]
      have total := sum_le_sum (s := F) fun s _ => bound s
      rw [sum_const,nsmul_eq_mul] at total
      simp_rw [sum_union dis,sum_add_distrib]
      linarith only [total,rest,mul_nonneg (Nat.cast_nonneg (α := ℝ) F.card)
        (sq_nonneg (t-W.card))]

theorem pay_cut (T : Finset X) (r : X → I) (G : X → X → Prop)
    (w : (I → Bool) → X → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (inj : ∀ x ∈ T, ∀ y ∈ T, r x = r y → x = y)
    (symm : ∀ x y, G x y → G y x) (diag : ∀ x, ¬ G x x)
    (one : ∀ s x, x ∈ T → w s x ≤ 1)
    (zero : ∀ s x, x ∈ T → ∀ y ∈ T, G x y → s (r x) ≠ s (r y) → w s x + w s y ≤ 0) :
    ∃ A : Finset X, A ⊆ T ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ G x y) ∧
      (∑ s, ∑ x ∈ T, 2*t*w s x) ≤
        Fintype.card (I → Bool) * ((T.card : ℝ) + t^2*A.card) := by
  classical
  let pred : Finset X → Prop := fun B => ∀ x ∈ B, ∀ y ∈ B, ¬ G x y
  let Q := T.powerset.filter pred
  have nonempty : ∅ ∈ Q := by simp [Q,pred]
  obtain ⟨A,ha,best⟩ := exists_max_image Q card ⟨_,nonempty⟩
  refine ⟨A,mem_powerset.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2,?_⟩
  have h := play T r G w t ht inj symm diag one zero (2*T.card) T ∅ univ A.card
    (by simp) (by simp) (by simp) (by simp) (by
      intro B sub ok
      rw [empty_union] at sub
      exact_mod_cast best B (mem_filter.mpr ⟨mem_powerset.mpr sub,ok⟩))
  simpa using h

/-- Assemble the independent sets without changing the cut. -/
theorem extract : H1 := by
  intro X I J _ _ _ _ _ T r d G w inj symm diag same one zero t ht
  let B (j : J) := T.filter (fun x => d x = j)
  have sub (j) : B j ⊆ T := filter_subset _ _
  have tag (j) (x) (hx : x ∈ B j) : d x = j := (mem_filter.mp hx).2
  choose A a good bound using fun j => pay_cut (B j) r G w t ht
    (fun x hx y hy => inj x (sub j hx) y (sub j hy) ((tag j x hx).trans (tag j y hy).symm))
    symm diag (fun s x hx => one s x (sub j hx))
    (fun s x hx y hy => zero s x (sub j hx) y (sub j hy))
  let U := univ.biUnion A
  have fiber (x) (hx : x ∈ U) : x ∈ A (d x) := by
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hx
    rw [tag j x (a j h)]
    exact h
  refine ⟨U,fun x hx => sub _ (a _ (fiber x hx)),?_,?_⟩
  · intro x hx y hy h
    exact good _ x (fiber x hx) y (by rw [same x y h]; exact fiber y hy) h
  have pair : (↑(univ : Finset J) : Set J).PairwiseDisjoint A := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun x hx hy => ne
      ((tag i x (a i hx)).symm.trans (tag j x (a j hy)))
  have bcard : ∑ j, (B j).card = T.card := by
    simpa [B] using sum_fiberwise T d (fun _ => (1:ℕ))
  have total := sum_le_sum (s := univ) fun j _ => bound j
  rw [sum_comm,← mul_sum,sum_add_distrib,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,
    bcard,← card_biUnion pair] at total
  simpa only [B,sum_fiberwise] using total

theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro take ⟨K,k,hK,hk,boards⟩
  refine ⟨K^2,k,pow_pos hK _,hk,?_⟩
  intro q hq
  let n := 2*q
  obtain ⟨L,T,w,lr,lc,one,zero,cost⟩ := boards q hq
  let d := fun x : Fin n × Fin n => L x.1 x.2
  let G := fun x y : Fin n × Fin n =>
    x ≠ y ∧ d x = d y ∧ (x.1,y.2) ∈ T ∧ (y.1,x.2) ∈ T
  have inj (x) (_ : x ∈ T) (y) (_ : y ∈ T) (a : d x = d y) (b : x.2 = y.2) : x = y := by
    unfold d at a
    rw [b] at a
    exact Prod.ext (lc _ a) b
  obtain ⟨U,sub,avoid,sz⟩ := take _ _ _ T Prod.snd d G w inj
    (fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.2,h.2.2.1⟩) (fun _ h => h.1 rfl)
    (fun _ _ h => h.2.1) one
    (fun s x hx y hy h => zero s x hx y hy h.2.1 h.2.2.1 h.2.2.2) K (by positivity)
  have big : (n : ℝ)^2 ≤ (↑(K^2 : ℕ) : ℝ)*U.card := by
    rw [Nat.cast_pow]
    let N : ℝ := Fintype.card (Fin n → Bool)
    have npos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have small : (T.card : ℝ) ≤ (n : ℝ)^2 := by
      exact_mod_cast (show T.card ≤ n^2 by simpa [sq] using card_le_univ T)
    simp_rw [← mul_sum] at sz
    apply le_of_mul_le_mul_left _ npos
    unfold N
    linarith only [sz,cost,mul_le_mul_of_nonneg_left small npos.le]
  have safe : ∀ e ∈ U, ∀ f ∈ U, L e.1 e.2 = L f.1 f.2 →
      (e.1,f.2) ∈ U → (f.1,e.2) ∈ U → e = f := by
    intro e he f hf eq a b
    by_contra h
    exact avoid e he f hf ⟨h,eq,sub a,sub b⟩
  have pos : 0 < U.card := by
    have pn : 0 < n := Nat.mul_pos (by decide) (hk.trans_le hq)
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at big
    exact (pow_pos (Nat.cast_pos.mpr pn) _).not_ge big
  let w := fun _ : ↥U => (1 : ℝ)
  have eq := OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.clean L lr lc U w safe
  refine ⟨L,U,w,lr,lc,fun _ => one_pos,?_,?_⟩
  · simp [w,pos]
  intro r c A s D
  rw [eq,mul_sub,sub_add_cancel]
  simp only [w,one_pow,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one]
  calc
    _ ≤ (↑(K^2 : ℕ) * (U.card : ℝ)) * (D * U.card) :=
      mul_le_mul_of_nonneg_right big (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by ring

/-- A safe set from the moments gives unit scores on every cut. -/
theorem converse : OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 → H2 := by
  rintro ⟨K,k,hK,hk,boards⟩
  refine ⟨K,k,hK,hk,?_⟩
  intro q hq
  let n := 2*q
  obtain ⟨L,T,w,lr,lc,hw,pos,cost⟩ := boards q hq
  let r := fun x : ↥T => x.val.1
  let c := fun x : ↥T => x.val.2
  let A := fun x y : ↥T =>
    if x ≠ y ∧ L (r x) (c x) = L (r y) (c y) ∧ (r x,c y) ∈ T then w x else 0
  let s := fun (u : Fin n → Bool) (i : Fin n) => if u i then (1 : ℝ) else -1
  let D := (Fintype.card (Fin n → Bool) : ℝ)^2
  have valid (x y) : A x y = 0 ∨ (A x y = w x ∧ r x ≠ r y ∧ c x ≠ c y) := by
    unfold A
    split
    next h => exact Or.inr ⟨rfl,OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.separate L lr lc x y h.1 h.2.1⟩
    next => exact Or.inl rfl
  obtain ⟨V,safe,sz⟩ := OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.extract _ _ r c w A hw valid
  let U := V.map (Function.Embedding.subtype (· ∈ T))
  have dp : 0 < D := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have big : n^2 ≤ K*U.card := by
    unfold U
    rw [card_map]
    exact OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.budget (mul_pos dp (pow_pos pos 2)) sz cost
  have inside : U ⊆ T := by
    intro e he
    obtain ⟨x,_,rfl⟩ := mem_map.mp he
    exact x.property
  refine ⟨L,U,fun _ _ => 1,lr,lc,fun _ _ _ => le_rfl,?_,?_⟩
  · intro u e he f hf eq a b diff
    obtain ⟨x,hx,rfl⟩ := mem_map.mp he
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hf
    have ne : x ≠ y := fun h => diff (congrArg (fun z : ↥T => u z.val.2) h)
    have xy : A x y = w x := if_pos ⟨ne,eq,inside a⟩
    have yx : A y x = w y := if_pos ⟨ne.symm,eq.symm,inside b⟩
    have z := safe x hx y hy
    rw [xy,yx] at z
    exact ((mul_pos (hw x) (hw y)).ne' z).elim
  simp only [sum_const,nsmul_eq_mul,card_univ,mul_one]
  rw [mul_left_comm (K : ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast big) (by positivity)

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
