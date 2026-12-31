import OMAStatements.S_g_ip_proximity_delta_minus_1
import Mathlib
-- Credit: @Qwert-ly
-- From an optimal pair to two finite integer tableau tests at each fixed m and Δ.
-- The least-mass argument of R1 and R2 follows Kuhlmann–Xu and the desk discussion
-- with @brownjasonlee. The cofactor exchange is adapted from R2.H3.R1.

namespace OMA.R_g_ip_proximity_delta_minus_1_R3

open OMA.S_g_ip_proximity_delta_minus_1

/-! In both tests the basis columns are −d times the identity.
The remaining distinct columns X occur with positive multiplicities u.
A deletion v must have integral basic heights Xv/d, lying between zero
and the componentwise ceiling of Xu/d. The short prefix a records where
ordering columns one by one can get stuck. All data are bounded for fixed m,D. -/

-- A nonbasic coordinate reaches the cap.
def H1 : Prop :=
  ∀ (m k d D : ℕ) (X : Matrix (Fin m) (Fin k) ℤ) (u : Fin k → ℤ),
    3 ≤ m → 3 ≤ D → 2 ≤ k → k ≤ (2 * D + 1) ^ m → 2 ≤ d → d ≤ D →
    Function.Injective (fun j i => X i j) → (∀ i j, |X i j| ≤ (D : ℤ)) →
    (∀ g : Fin m → Fin m ⊕ Fin k, ∃ t : ℤ, |t| ≤ (D : ℤ) ∧
      |((Matrix.fromCols ((-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ)) X).submatrix id g).det| =
        (d : ℤ) ^ (m - 1) * |t|) →
    (∀ j, 0 < u j ∧ u j ≤ D) → (d : ℤ) ≤ ∑ j, u j →
    (∀ i, 0 ≤ X.mulVec u i ∧ X.mulVec u i ≤ (d : ℤ) * D) →
    (∃ i, ¬ (d : ℤ) ∣ X.mulVec u i) →
    (∃ j, u j = D) →
    (∃ r q, X r q < 0 ∧ ((∃ i j, i ≠ r ∧ X i j < 0) ∨ ∃ p, (d : ℤ) < X r p - X r q)) →
    (∃ a : Fin k → ℤ, (∀ j, 0 ≤ a j ∧ a j ≤ u j) ∧ (∑ j, a j) < (d : ℤ) ∧
      (∀ i, 0 ≤ X.mulVec a i ∧ (X.mulVec a i < (d : ℤ) ∨ ∀ j, a j < u j → 0 ≤ X i j)) ∧
      ∀ j, a j < u j → ∃ i, X.mulVec a i + X i j < 0 ∨
        ((d : ℤ) ≤ X.mulVec a i + X i j ∧ ∃ q, a q < u q ∧ X i q < 0)) →
    ∃ v : Fin k → ℤ, v ≠ 0 ∧ (∀ j, 0 ≤ v j ∧ v j ≤ u j) ∧
      ∀ i, (d : ℤ) ∣ X.mulVec v i ∧ 0 ≤ X.mulVec v i ∧ X.mulVec v i < X.mulVec u i + d

-- Only a basic height can exceed D − 1.
def H2 : Prop :=
  ∀ (m k d D : ℕ) (X : Matrix (Fin m) (Fin k) ℤ) (u : Fin k → ℤ),
    3 ≤ m → 3 ≤ D → 2 ≤ k → k ≤ (2 * D + 1) ^ m → 2 ≤ d → d ≤ D →
    Function.Injective (fun j i => X i j) → (∀ i j, |X i j| ≤ (D : ℤ)) →
    (∀ g : Fin m → Fin m ⊕ Fin k, ∃ t : ℤ, |t| ≤ (D : ℤ) ∧
      |((Matrix.fromCols ((-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ)) X).submatrix id g).det| =
        (d : ℤ) ^ (m - 1) * |t|) →
    (∀ j, 0 < u j ∧ u j < D) → (d : ℤ) ≤ ∑ j, u j →
    (∀ i, 0 ≤ X.mulVec u i ∧ X.mulVec u i ≤ (d : ℤ) * D) →
    (∃ i, ¬ (d : ℤ) ∣ X.mulVec u i) →
    (∃ i, (d : ℤ) * ((D : ℤ) - 1) < X.mulVec u i) →
    (∃ r q, X r q < 0 ∧ ((∃ i j, i ≠ r ∧ X i j < 0) ∨ ∃ p, (d : ℤ) < X r p - X r q)) →
    (∃ a : Fin k → ℤ, (∀ j, 0 ≤ a j ∧ a j ≤ u j) ∧ (∑ j, a j) < (d : ℤ) ∧
      (∀ i, 0 ≤ X.mulVec a i ∧ (X.mulVec a i < (d : ℤ) ∨ ∀ j, a j < u j → 0 ≤ X i j)) ∧
      ∀ j, a j < u j → ∃ i, X.mulVec a i + X i j < 0 ∨
        ((d : ℤ) ≤ X.mulVec a i + X i j ∧ ∃ q, a q < u q ∧ X i q < 0)) →
    ∃ v : Fin k → ℤ, v ≠ 0 ∧ (∀ j, 0 ≤ v j ∧ v j ≤ u j) ∧
      ∀ i, (d : ℤ) ∣ X.mulVec v i ∧ 0 ≤ X.mulVec v i ∧ X.mulVec v i < X.mulVec u i + d

lemma least_weight {α : Type} (P : α → Prop) (f : α → ℕ) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  classical
  have ex : ∃ k : ℕ, ∃ x, P x ∧ f x = k := by
    obtain ⟨x, hx⟩ := h
    exact ⟨f x, x, hx, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec ex
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [he]
  exact Nat.find_min' ex ⟨y, hy, rfl⟩

lemma shift_sum {n : ℕ} (a x v : Fin n → ℝ) (t : ℝ) :
    (∑ j, a j * (x j + t * v j)) =
      (∑ j, a j * x j) + t * ∑ j, a j * v j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

-- A single radius works for both signs on every positive coordinate.
lemma small_radius {n : ℕ} (x v : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, x j ≠ 0 → t * |v j| ≤ x j := by
  let r : Fin n → ℝ := fun j => if x j = 0 then 1 else x j / (|v j| + 1)
  have hr : ∀ j, 0 < r j := by
    intro j
    dsimp [r]
    split
    · exact zero_lt_one
    · rename_i h
      exact div_pos (lt_of_le_of_ne (hx j) (Ne.symm h)) (by positivity)
  by_cases hs : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ r hs
    refine ⟨r i, hr i, fun j hj => ?_⟩
    have h := hi j (Finset.mem_univ j)
    rw [show r j = x j / (|v j| + 1) from if_neg hj] at h
    have hu := (le_div_iff₀ (by positivity : 0 < |v j| + 1)).mp h
    rw [mul_add, mul_one] at hu
    exact (le_add_of_nonneg_right (hr i).le).trans hu
  · exact ⟨1, zero_lt_one, fun j _ => (hs ⟨j, Finset.mem_univ j⟩).elim⟩

lemma feasible_shift {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {x v : Fin n → ℝ} (hx : x ∈ feasible A b)
    (hv : ∀ i, ∑ j, (A i j : ℝ) * v j = 0)
    (t : ℝ) (hn : ∀ j, 0 ≤ x j + t * v j) :
    (fun j => x j + t * v j) ∈ feasible A b := by
  refine ⟨fun i => ?_, hn⟩
  rw [shift_sum (fun j => (A i j : ℝ)) x v t, hv i, hx.1 i, mul_zero, add_zero]

-- A kernel direction pointing inward at every zero has nonpositive gain.
-- If it vanishes at all zeros, both signs are feasible and extremality kills it.
lemma vertex_direction {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {x c v : Fin n → ℝ} (hx : x ∈ Set.extremePoints ℝ (feasible A b))
    (ho : ∀ y ∈ feasible A b, obj c y ≤ obj c x)
    (hv : ∀ i, ∑ j, (A i j : ℝ) * v j = 0)
    (hz : ∀ j, x j = 0 → 0 ≤ v j) :
    obj c v ≤ 0 ∧ ((∀ j, x j = 0 → v j = 0) → v = 0) := by
  have xf : x ∈ feasible A b := hx.1
  obtain ⟨t, ht, small⟩ := small_radius x v xf.2
  have plus : (fun j => x j + t * v j) ∈ feasible A b := by
    apply feasible_shift xf hv t
    intro j
    by_cases h : x j = 0
    · rw [h, zero_add]
      exact mul_nonneg ht.le (hz j h)
    · have hneg := mul_le_mul_of_nonneg_left (neg_le_abs (v j)) ht.le
      rw [mul_neg] at hneg
      linarith only [small j h, hneg]
  constructor
  · have hp := ho _ plus
    unfold obj at hp ⊢
    rw [shift_sum c x v t] at hp
    by_contra! h
    exact (not_lt_of_ge hp) (lt_add_of_pos_right _ (mul_pos ht h))
  · intro vanish
    have minus : (fun j => x j + (-t) * v j) ∈ feasible A b := by
      apply feasible_shift xf hv (-t)
      intro j
      by_cases h : x j = 0
      · simp [h, vanish j h]
      · have hpos := mul_le_mul_of_nonneg_left (le_abs_self (v j)) ht.le
        rw [neg_mul]
        linarith only [small j h, hpos]
    have he : (fun j => x j + t * v j) = x := by
      apply hx.2 plus minus
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    funext j
    have h : x j + t * v j = x j := congrFun he j
    exact (mul_eq_zero.mp (show t * v j = 0 by linarith only [h])).resolve_left ht.ne'

-- The upper rounded endpoint is bounded by the integer coordinate itself.
lemma box_bounds {x : ℝ} {z w : ℤ} (hx : 0 ≤ x) (hz : 0 ≤ (z : ℝ))
    (hw : ⌊min 0 ((z : ℝ) - x)⌋ ≤ w ∧ w ≤ ⌈max 0 ((z : ℝ) - x)⌉) :
    w ≤ z ∧ (x = 0 → 0 ≤ w) := by
  constructor
  · exact hw.2.trans (Int.ceil_le.mpr (max_le hz (sub_le_self _ hx)))
  · intro h
    refine le_trans ?_ hw.1
    apply Int.le_floor.mpr
    rw [h, sub_zero, Int.cast_zero]
    exact le_min le_rfl hz

lemma delete_optimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {c : Fin n → ℝ} {z w : Fin n → ℤ}
    (hz : (fun j => (z j : ℝ)) ∈ feasible A b)
    (ho : ∀ u : Fin n → ℤ, (fun j => (u j : ℝ)) ∈ feasible A b →
      obj c (fun j => (u j : ℝ)) ≤ obj c (fun j => (z j : ℝ)))
    (hw : ∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0)
    (hle : ∀ j, w j ≤ z j) (hc : obj c (fun j => (w j : ℝ)) ≤ 0) :
    (fun j => ((z j - w j : ℤ) : ℝ)) ∈ feasible A b ∧
      ∀ u : Fin n → ℤ, (fun j => (u j : ℝ)) ∈ feasible A b →
        obj c (fun j => (u j : ℝ)) ≤ obj c (fun j => ((z j - w j : ℤ) : ℝ)) := by
  constructor
  · constructor
    · intro i
      simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      rw [hw i, sub_zero]
      exact hz.1 i
    · intro j
      have hn : 0 ≤ z j - w j := sub_nonneg.mpr (hle j)
      change (0 : ℝ) ≤ ((z j - w j : ℤ) : ℝ)
      exact_mod_cast hn
  · intro u hu
    refine (ho u hu).trans ?_
    simp only [obj, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
    exact (le_sub_self_iff _).mpr hc

-- Measure mass only on a designated set of coordinates.
lemma mass_rigid {n : ℕ} (S : Finset (Fin n)) (z w : Fin n → ℤ)
    (hle : ∀ j, w j ≤ z j) (hn : ∀ j ∈ S, 0 ≤ w j)
    (hmin : (∑ j ∈ S, (z j).toNat) ≤ ∑ j ∈ S, (z j - w j).toNat) :
    ∀ j ∈ S, w j = 0 := by
  intro j hj
  by_contra hne
  apply (not_lt_of_ge hmin)
  apply Finset.sum_lt_sum
  · intro i hi
    have := hn i hi
    omega
  · refine ⟨j, hj, ?_⟩
    have h₁ := hn j hj
    have h₂ := hle j
    omega

section Exchange

variable {r s : ℕ}

variable {B : Matrix (Fin r) (Fin s) ℤ}
variable {e : Fin r → Fin s} {f : Fin (r + 1) → Fin s}

lemma mem_out {j : Fin s} : j ∈ (Finset.univ \ Finset.univ.image e) ↔ j ∉ Set.range e := by
  simp [Set.mem_range]

lemma minor_inj (he : minor B e ≠ 0) : Function.Injective e := by
  intro i j h
  by_contra hh
  apply he
  unfold minor
  apply Matrix.det_zero_of_column_eq hh
  intro k
  simp [h]

lemma cof0 (B : Matrix (Fin r) (Fin s) ℤ) (e : Fin r → Fin s) (j : Fin s) :
    ((-1 : ℤ) ^ (0 : Fin (r + 1)).val * minor B ((Fin.cons j e : Fin (r + 1) → Fin s) ∘ (0 : Fin (r + 1)).succAbove)) = minor B e := by
  have h : (Fin.cons j e : Fin (r + 1) → Fin s) ∘ Fin.succ = e := by
    funext i
    simp
  simp [h]

lemma step_at (hf : Function.Injective f) (B : Matrix (Fin r) (Fin s) ℤ)
    (i : Fin (r + 1)) : (∑ l : Fin (r + 1), if f l = (f i) then (-1 : ℤ) ^ l.val * minor B (f ∘ l.succAbove) else 0) = ((-1 : ℤ) ^ i.val * minor B (f ∘ i.succAbove)) := by
  simp [hf.eq_iff]

lemma step_zero {k : Fin s} (hk : k ∉ Set.range f) (B : Matrix (Fin r) (Fin s) ℤ) :
    (∑ l : Fin (r + 1), if f l = k then (-1 : ℤ) ^ l.val * minor B (f ∘ l.succAbove) else 0) = 0 := by
  have h : ∀ i, f i ≠ k := fun i hi => hk ⟨i, hi⟩
  simp [h]

lemma step_price (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ)
    (f : Fin (r + 1) → Fin s) :
    ∑ k, c k * (∑ l : Fin (r + 1), if f l = k then (-1 : ℤ) ^ l.val * minor B (f ∘ l.succAbove) else 0) = minor (Matrix.of (Fin.cons c (fun i => B i))) f := by
  unfold minor
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro i _
  have h :
      ((Matrix.of (Fin.cons c (fun i => B i))).submatrix id f).submatrix Fin.succ i.succAbove =
        B.submatrix id (f ∘ i.succAbove) := by
    ext a b
    simp
  rw [h]
  simp [mul_ite, mul_comm, mul_assoc]

lemma step_ker (B : Matrix (Fin r) (Fin s) ℤ) (f : Fin (r + 1) → Fin s) :
    ∀ i, ∑ j, B i j * (∑ l : Fin (r + 1), if f l = j then (-1 : ℤ) ^ l.val * minor B (f ∘ l.succAbove) else 0) = 0 := by
  intro i
  rw [step_price B (B i) f]
  unfold minor
  apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i)
  funext j
  simp

lemma step_ker_real (B : Matrix (Fin r) (Fin s) ℤ) (f : Fin (r + 1) → Fin s) :
    ∀ i, ∑ j, (B i j : ℝ) * (((∑ l : Fin (r + 1), if f l = j then (-1 : ℤ) ^ l.val * minor B (f ∘ l.succAbove) else 0 : ℤ) : ℝ)) = 0 := by
  intro i
  exact_mod_cast step_ker B f i

lemma out_exchange {j : Fin s} {i : Fin (r + 1)} {k : Fin s}
    (hk : k ∈ (Finset.univ \ Finset.univ.image ((Fin.cons j e : Fin (r + 1) → Fin s) ∘ i.succAbove)))
    (hne : k ≠ (Fin.cons j e : Fin (r + 1) → Fin s) i) :
    k ∈ (Finset.univ \ Finset.univ.image e) ∧ k ≠ j := by
  let t : Fin (r + 1) → Fin s := Fin.cons j e
  have h : k ∉ Set.range t := by
    rintro ⟨p, hp⟩
    have hpi : p ≠ i := by
      rintro rfl
      exact hne hp.symm
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hpi
    apply mem_out.mp hk
    exact ⟨l, show t (i.succAbove l) = k by rw [hl, hp]⟩
  constructor
  · apply mem_out.mpr
    rintro ⟨a, ha⟩
    exact h ⟨a.succ, by simpa [t] using ha⟩
  · rintro rfl
    exact h ⟨0, by simp [t]⟩

lemma complete_basis (I : Fin s → Prop) (hr : ∃ e, minor B e ≠ 0) (hi : ∀ d : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
    (∀ j, I j → d j = 0) → d = 0) :
    ∃ e, minor B e ≠ 0 ∧ ∀ j ∈ (Finset.univ \ Finset.univ.image e), I j := by
  classical
  let bad := fun e : Fin r → Fin s => ((Finset.univ \ Finset.univ.image e)).filter fun j => ¬ I j
  obtain ⟨e, he, hm⟩ := least_weight (fun e => minor B e ≠ 0)
    (fun e => (bad e).card) hr
  refine ⟨e, he, ?_⟩
  intro j hj
  by_contra hjf
  let t : Fin (r + 1) → Fin s := Fin.cons j e
  have ht : Function.Injective t :=
    Fin.cons_injective_of_injective (mem_out.mp hj) (minor_inj he)
  have hn : (fun k => ((∑ l : Fin (r + 1), if t l = k then (-1 : ℤ) ^ l.val * minor B (t ∘ l.succAbove) else 0 : ℤ) : ℝ)) ≠ 0 := by
    intro h
    have hh : ((∑ l : Fin (r + 1), if t l = (t 0) then (-1 : ℤ) ^ l.val * minor B (t ∘ l.succAbove) else 0 : ℤ) : ℝ) = 0 := congrFun h (t 0)
    rw [step_at ht, show ((-1 : ℤ) ^ (0 : Fin (r + 1)).val * minor B (t ∘ (0 : Fin (r + 1)).succAbove)) = minor B e from cof0 B e j] at hh
    exact he (by exact_mod_cast hh)
  have witness : ∃ k, I k ∧ (∑ l : Fin (r + 1), if t l = k then (-1 : ℤ) ^ l.val * minor B (t ∘ l.succAbove) else 0) ≠ 0 := by
    by_contra hnone
    have hh : ∀ k, I k → (∑ l : Fin (r + 1), if t l = k then (-1 : ℤ) ^ l.val * minor B (t ∘ l.succAbove) else 0) = 0 :=
      fun k hk => Classical.byContradiction fun hnz => hnone ⟨k, hk, hnz⟩
    apply hn
    apply hi _ (step_ker_real B t)
    intro k hk
    rw [hh k hk, Int.cast_zero]
  obtain ⟨k, hk, hk'⟩ := witness
  have hmem : k ∈ Set.range t := by
    by_contra hn'
    exact hk' (step_zero hn' B)
  obtain ⟨i, rfl⟩ := hmem
  rw [step_at ht] at hk'
  have he' : minor B (t ∘ i.succAbove) ≠ 0 := by
    intro h
    exact hk' (by simp [h])
  have sub : bad (t ∘ i.succAbove) ⊆ bad e := by
    intro a ha
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
    have hne : a ≠ t i := fun eq => ha' (eq.symm ▸ hk)
    exact Finset.mem_filter.mpr ⟨(out_exchange (e := e) (j := j) (i := i) ha hne).1, ha'⟩
  apply (not_lt_of_ge (hm _ he'))
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset sub).mpr
  refine ⟨j, Finset.mem_filter.mpr ⟨hj, hjf⟩, ?_⟩
  intro hbad
  have hne : j ≠ t i := fun eq => hjf (eq.symm ▸ hk)
  exact (out_exchange (e := e) (j := j) (i := i)
    (Finset.mem_filter.mp hbad).1 hne).2 rfl

end Exchange

/-! Reflect the signed box, then compress repeated active columns. -/

section Box

variable {m n D : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {x : Fin n → ℝ}

lemma reflect_box (y : Fin n → ℝ) (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0)
    (hi : ∀ w : Fin n → ℤ, (∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0) →
      (∀ j, ⌊min 0 (y j)⌋ ≤ w j ∧ w j ≤ ⌈max 0 (y j)⌉) → w = 0) :
    ∃ P : Matrix (Fin m) (Fin n) ℤ, (∀ e, |minor P e| = |minor A e|) ∧
      (∀ i, ∑ j, (P i j : ℝ) * |y j| = 0) ∧
      ∀ w : Fin n → ℤ, (∀ i, ∑ j, P i j * w j = 0) →
        (∀ j, 0 ≤ w j ∧ w j ≤ ⌈|y j|⌉) → w = 0 := by
  let s : Fin n → ℤ := fun j => if y j < 0 then -1 else 1
  let P : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun i j => s j * A i j
  have hs : ∀ j, |s j| = 1 := by
    intro j
    unfold s
    split <;> norm_num
  refine ⟨P, ?_, ?_, ?_⟩
  · intro e
    change |(Matrix.of (fun i j => s (e j) * (A.submatrix id e) i j)).det| = _
    rw [Matrix.det_mul_row (fun j => s (e j)) (A.submatrix id e), abs_mul, Finset.abs_prod]
    simp [hs, minor]
  · intro i
    rw [← hy i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : y j < 0
    · simp [P, s, hj, abs_of_neg hj]
    · simp [P, s, hj, abs_of_nonneg (le_of_not_gt hj)]
  · intro w hw hb
    have h : (fun j => s j * w j) = 0 := by
      apply hi
      · intro i
        have ht : ∑ j, A i j * (s j * w j) = 0 := by
          rw [← hw i]
          apply Finset.sum_congr rfl
          intro j _
          change _ = s j * A i j * w j
          ring
        exact_mod_cast ht
      · intro j
        specialize hb j
        by_cases hj : y j < 0
        · rw [abs_of_neg hj, Int.ceil_neg] at hb
          simp only [s, hj, if_true, neg_one_mul, min_eq_right hj.le, max_eq_left hj.le,
            Int.ceil_zero]
          omega
        · have hn := le_of_not_gt hj
          rw [abs_of_nonneg hn] at hb
          simpa [s, hj, min_eq_left hn, max_eq_right hn] using hb
    funext j
    have h' : s j * w j = 0 := congrFun h j
    exact (mul_eq_zero.mp h').resolve_left (by
      intro he
      have := hs j
      simp [he] at this)

lemma transfer_sum {R : Type} [CommRing R] (a z : Fin n → R) (t : R) (p q : Fin n)
    (he : a p = a q) :
    (∑ j, a j * (z j + (if j = p then t else 0) - (if j = q then t else 0))) =
      ∑ j, a j * z j := by
  simp only [mul_sub, mul_add, mul_ite, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, he, add_sub_cancel_right]

-- A move in the merged box lifts by sending its overflow back to the old column.
lemma split_merged (p q : Fin n) (hne : p ≠ q) (he : ∀ i, A i p = A i q)
    (hx : ∀ j, 0 ≤ x j)
    (hi : ∀ w : Fin n → ℤ, (∀ i, ∑ j, A i j * w j = 0) →
      (∀ j, 0 ≤ w j ∧ w j ≤ ⌈x j⌉) → w = 0)
    (w : Fin n → ℤ) (hw : ∀ i, ∑ j, A i j * w j = 0)
    (hb : ∀ j, 0 ≤ w j ∧
      w j ≤ ⌈x j + (if j = p then x q else 0) - (if j = q then x q else 0)⌉) :
    w = 0 := by
  let t := max 0 (w p - ⌈x p⌉)
  have hp : 0 ≤ w p ∧ w p ≤ ⌈x p + x q⌉ := by simpa [hne] using hb p
  have hq : w q = 0 := by
    have h : 0 ≤ w q ∧ w q ≤ 0 := by simpa [hne.symm] using hb q
    omega
  have ht : 0 ≤ t ∧ t ≤ ⌈x q⌉ ∧ 0 ≤ w p - t ∧ w p - t ≤ ⌈x p⌉ := by
    have ha : 0 ≤ ⌈x p⌉ := Int.ceil_nonneg (hx p)
    have hb' : 0 ≤ ⌈x q⌉ := Int.ceil_nonneg (hx q)
    have hc := Int.ceil_add_le (x p) (x q)
    unfold t
    omega
  have hs : (fun j => w j + (if j = q then t else 0) - (if j = p then t else 0)) = 0 := by
    apply hi
    · intro i
      rw [transfer_sum (A i) w t q p (he i).symm, hw i]
    · intro j
      by_cases jp : j = p
      · subst j
        simpa [hne] using ht.2.2
      by_cases jq : j = q
      · subst j
        simpa [hne.symm, hq] using And.intro ht.1 ht.2.1
      simpa [jp, jq] using hb j
  have hz : t = 0 := by simpa [hne.symm, hq] using congrFun hs q
  simpa [hz] using hs

lemma distinct_support {D : ℕ} (a : Fin n) (ha : (D : ℝ) - 1 < x a)
    (hx : ∀ j, 0 ≤ x j) (hk : ∀ i, ∑ j, (A i j : ℝ) * x j = 0)
    (hi : ∀ w : Fin n → ℤ, (∀ i, ∑ j, A i j * w j = 0) →
      (∀ j, 0 ≤ w j ∧ w j ≤ ⌈x j⌉) → w = 0) :
    ∃ y : Fin n → ℝ, (D : ℝ) - 1 < y a ∧ (∀ j, 0 ≤ y j) ∧
      (∀ i, ∑ j, (A i j : ℝ) * y j = 0) ∧
      (∀ w : Fin n → ℤ, (∀ i, ∑ j, A i j * w j = 0) →
        (∀ j, 0 ≤ w j ∧ w j ≤ ⌈y j⌉) → w = 0) ∧
      ∀ p q, 0 < y p → 0 < y q → (∀ i, A i p = A i q) → p = q := by
  classical
  let P := fun y : Fin n → ℝ => (D : ℝ) - 1 < y a ∧ (∀ j, 0 ≤ y j) ∧
    (∀ i, ∑ j, (A i j : ℝ) * y j = 0) ∧
    ∀ w : Fin n → ℤ, (∀ i, ∑ j, A i j * w j = 0) →
      (∀ j, 0 ≤ w j ∧ w j ≤ ⌈y j⌉) → w = 0
  let S := fun y : Fin n → ℝ => Finset.univ.filter fun j => 0 < y j
  obtain ⟨y, ⟨hy, hy₀, hyk, hyi⟩, hmin⟩ :=
    least_weight P (fun y => (S y).card) ⟨x, ha, hx, hk, hi⟩
  refine ⟨y, hy, hy₀, hyk, hyi, ?_⟩
  have collapse : ∀ p q, 0 < y p → 0 < y q → (∀ i, A i p = A i q) →
      p ≠ q → q ≠ a → False := by
    intro p q hp hq he hne hqa
    let z := fun j => y j + (if j = p then y q else 0) - (if j = q then y q else 0)
    have zq : z q = 0 := by simp [z, hne.symm]
    have hz : P z := by
      refine ⟨?_, ?_, ?_, split_merged p q hne he hy₀ hyi⟩
      · simp only [z, if_neg hqa.symm, sub_zero]
        exact hy.trans_le (le_add_of_nonneg_right (by split <;> positivity))
      · intro j
        by_cases hj : j = q
        · rw [hj, zq]
        · simp only [z, if_neg hj, sub_zero]
          exact add_nonneg (hy₀ j) (by split <;> positivity)
      · intro i
        unfold z
        rw [transfer_sum (fun j => (A i j : ℝ)) y (y q) p q (by rw [he i]), hyk i]
    apply (not_lt_of_ge (hmin z hz))
    apply Finset.card_lt_card
    have sub : S z ⊆ S y := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases h : j = p
      · exact h.symm ▸ hp
      by_cases h' : j = q
      · exact h'.symm ▸ hq
      simpa [z, h, h'] using (Finset.mem_filter.mp hj).2
    exact (Finset.ssubset_iff_of_subset sub).mpr
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, by simp [S, zq]⟩
  intro p q hp hq he
  by_contra hne
  by_cases hqa : q = a
  · exact collapse q p hq hp (fun i => (he i).symm) (Ne.symm hne) (fun he' => hne (he'.trans hqa.symm))
  · exact collapse p q hp hq he hne hqa

-- Cut down to an integral box of side at most D, retaining a violation.
lemma bounded_box (hD : 2 ≤ D) (a : Fin n) (ha : (D : ℝ) - 1 < x a)
    (hx : ∀ j, 0 ≤ x j) (hk : ∀ i, ∑ j, (A i j : ℝ) * x j = 0) :
    ∃ (b : Fin n) (h : Fin n → ℤ), (∀ j, h j ≤ D ∧ h j ≤ ⌈x j⌉) ∧
      ∃ y : Fin n → ℝ, (D : ℝ) - 1 < y b ∧ (∀ j, 0 ≤ y j ∧ y j ≤ h j) ∧
        ∀ i, ∑ j, (A i j : ℝ) * y j = 0 := by
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ x ⟨a, Finset.mem_univ a⟩
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hfar := ha.trans_le (hb a (Finset.mem_univ _))
  have hpos : 0 < x b := by linarith
  let t := min (x b) D / x b
  have ht : 0 < t := div_pos (lt_min hpos (by linarith)) hpos
  have ht1 : t ≤ 1 := (div_le_one hpos).mpr (min_le_left _ _)
  have htb : t * x b = min (x b) D := div_mul_cancel₀ _ hpos.ne'
  refine ⟨b, fun j => min (D : ℤ) ⌈x j⌉, fun j => ⟨min_le_left _ _, min_le_right _ _⟩,
    fun j => t * x j, ?_, ?_, ?_⟩
  · change (D : ℝ) - 1 < t * x b
    rw [htb]
    exact lt_min hfar (by linarith)
  · intro j
    refine ⟨mul_nonneg ht.le (hx j), ?_⟩
    rw [Int.cast_min, Int.cast_natCast]
    refine le_min ?_ ((mul_le_of_le_one_left (hx j) ht1).trans (Int.le_ceil _))
    exact (mul_le_mul_of_nonneg_left (hb j (Finset.mem_univ _)) ht.le).trans
      (htb.le.trans (min_le_right _ _))
  · intro i
    calc
      _ = t * ∑ j, (A i j : ℝ) * x j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hk i, mul_zero]

lemma first_hit {h : Fin n → ℤ} (hx : ∀ j, 0 ≤ x j ∧ x j ≤ h j)
    (d : Fin n → ℝ) (hd : d ≠ 0)
    (hs : ∀ j, (∃ a : ℤ, x j = a) → d j = 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ j, 0 ≤ x j + t * d j ∧ x j + t * d j ≤ h j) ∧
      ∃ j, (¬ ∃ a : ℤ, x j = a) ∧ ∃ a : ℤ, x j + t * d j = a := by
  classical
  let S := Finset.univ.filter (fun j => d j ≠ 0)
  have hS : S.Nonempty := by
    by_contra h
    apply hd
    funext j
    exact Classical.byContradiction fun hj => h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let r := fun j => if 0 < d j then ((h j : ℝ) - x j) / d j else x j / (-d j)
  have interior : ∀ j ∈ S, 0 < x j ∧ x j < h j := by
    intro j hj
    have hn := (Finset.mem_filter.mp hj).2
    refine ⟨lt_of_le_of_ne (hx j).1 ?_, lt_of_le_of_ne (hx j).2 ?_⟩
    · intro he
      exact hn (hs j ⟨0, by rw [Int.cast_zero, he]⟩)
    · exact fun he => hn (hs j ⟨h j, he⟩)
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image S r hS
  have hp' := (Finset.mem_filter.mp hp).2
  have ht : 0 < r p := by
    unfold r
    split
    · exact div_pos (sub_pos.mpr (interior p hp).2) (by assumption)
    · exact div_pos (interior p hp).1 (by apply neg_pos.mpr; exact lt_of_le_of_ne (by linarith) hp')
  refine ⟨r p, ht, ?_, p, fun he => hp' (hs p he), ?_⟩
  · intro j
    by_cases hz : d j = 0
    · simpa [hz] using hx j
    have hlim := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    by_cases hj : 0 < d j
    · rw [show r j = ((h j : ℝ) - x j) / d j from if_pos hj] at hlim
      exact ⟨add_nonneg (hx j).1 (mul_nonneg ht.le hj.le),
        by linarith only [(le_div_iff₀ hj).mp hlim]⟩
    · have hj' : d j < 0 := lt_of_le_of_ne (le_of_not_gt hj) hz
      rw [show r j = x j / (-d j) from if_neg hj] at hlim
      have hu := (le_div_iff₀ (neg_pos.mpr hj')).mp hlim
      exact ⟨by linarith only [hu],
        (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hj'.le)).trans (hx j).2⟩
  · by_cases hj : 0 < d p
    · refine ⟨h p, ?_⟩
      rw [show r p = ((h p : ℝ) - x p) / d p from if_pos hj, div_mul_cancel₀ _ hp']
      ring
    · refine ⟨0, ?_⟩
      rw [show r p = x p / (-d p) from if_neg hj, div_neg, neg_mul,
        div_mul_cancel₀ _ hp', Int.cast_zero, add_neg_cancel]

-- Among the points over the marked threshold take one with fewest
-- fractional coordinates. A signed direction on those columns would
-- preserve the threshold all the way to the first box face.
lemma fractional_independence (h : Fin n → ℤ) (b : Fin n)
    (hex : ∃ y : Fin n → ℝ, (D : ℝ) - 1 < y b ∧ (∀ j, 0 ≤ y j ∧ y j ≤ h j) ∧
      ∀ i, ∑ j, (A i j : ℝ) * y j = 0) :
    ∃ y : Fin n → ℝ, (D : ℝ) - 1 < y b ∧ (∀ j, 0 ≤ y j ∧ y j ≤ h j) ∧
      (∀ i, ∑ j, (A i j : ℝ) * y j = 0) ∧
      ∀ d : Fin n → ℝ, (∀ i, ∑ j, (A i j : ℝ) * d j = 0) →
        (∀ j, (∃ a : ℤ, y j = a) → d j = 0) → d = 0 := by
  classical
  let S := fun y : Fin n → ℝ => Finset.univ.filter (fun j => ¬ ∃ a : ℤ, y j = a)
  obtain ⟨y, ⟨hy, hyb, hyk⟩, hmin⟩ := least_weight _ (fun y => (S y).card) hex
  refine ⟨y, hy, hyb, hyk, ?_⟩
  have elim_dir : ∀ d : Fin n → ℝ, (∀ i, ∑ j, (A i j : ℝ) * d j = 0) →
      (∀ j, (∃ a : ℤ, y j = a) → d j = 0) → 0 ≤ d b → d = 0 := by
    intro d hd hs hdb
    by_contra hn
    obtain ⟨t, ht, hz, p, hp, hp'⟩ := first_hit hyb d hn hs
    let z := fun j => y j + t * d j
    have hfk : ∀ i, ∑ j, (A i j : ℝ) * z j = 0 := by
      intro i
      unfold z
      rw [shift_sum (fun j => (A i j : ℝ)) y d t, hd i, hyk i, mul_zero, add_zero]
    have hf : (D : ℝ) - 1 < z b := hy.trans_le (le_add_of_nonneg_right (mul_nonneg ht.le hdb))
    apply (not_lt_of_ge (hmin z ⟨hf, hz, hfk⟩))
    apply Finset.card_lt_card
    have sub : S z ⊆ S y := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => (Finset.mem_filter.mp hj).2 ?_⟩
      simpa [z, hs j he] using he
    refine (Finset.ssubset_iff_of_subset sub).mpr
      ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, fun hj => (Finset.mem_filter.mp hj).2 hp'⟩
  intro d hd hs
  by_cases hdb : 0 ≤ d b
  · exact elim_dir d hd hs hdb
  apply neg_eq_zero.mp
  apply elim_dir (-d) _ _ (neg_nonneg.mpr (le_of_not_ge hdb))
  · intro i
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hd i, neg_zero]
  · intro j hj
    simp [hs j hj]

lemma box_basis (hD : 2 ≤ D) (a : Fin n) (ha : (D : ℝ) - 1 < x a)
    (hr : ∃ e, minor A e ≠ 0) (hx : ∀ j, 0 ≤ x j)
    (hk : ∀ i, ∑ j, (A i j : ℝ) * x j = 0)
    (hi : ∀ w : Fin n → ℤ, (∀ i, ∑ j, A i j * w j = 0) →
      (∀ j, 0 ≤ w j ∧ w j ≤ ⌈x j⌉) → w = 0) :
    ∃ (y : Fin n → ℝ) (e : Fin m → Fin n), minor A e ≠ 0 ∧
      (∀ j, j ∉ Set.range e → ∃ t : ℤ, y j = t) ∧
      (∃ b, (D : ℝ) - 1 < y b) ∧ (∀ j, 0 ≤ y j ∧ y j ≤ D) ∧
      (∀ i, ∑ j, (A i j : ℝ) * y j = 0) ∧
      (∀ w : Fin n → ℤ, (∀ i, ∑ j, A i j * w j = 0) →
        (∀ j, 0 ≤ w j ∧ w j ≤ ⌈y j⌉) → w = 0) ∧
      ∀ p q, 0 < y p → 0 < y q → (∀ i, A i p = A i q) → p = q := by
  obtain ⟨z, hz, hz₀, hzk, hzi, hzd⟩ := distinct_support a ha hx hk hi
  obtain ⟨b, h, hh, hex⟩ := bounded_box hD a hz hz₀ hzk
  obtain ⟨y, hy, hyb, hyk, hyi⟩ := fractional_independence h b hex
  obtain ⟨e, he, he'⟩ := complete_basis (fun j => ∃ a : ℤ, y j = a) hr hyi
  have inherit_pos : ∀ j, 0 < y j → 0 < z j := by
    intro j hj
    by_contra! hn
    have ht := (hh j).2.trans (Int.ceil_le.mpr (show z j ≤ ((0 : ℤ) : ℝ) by simpa using hn))
    exact (not_lt_of_ge ((hyb j).2.trans (by exact_mod_cast ht))) hj
  refine ⟨y, e, he, fun j hj => he' j (mem_out.mpr hj), ⟨b, hy⟩, ?_, hyk, ?_, ?_⟩
  · exact fun j => ⟨(hyb j).1, (hyb j).2.trans (by exact_mod_cast (hh j).1)⟩
  · intro w hw hb
    exact hzi w hw fun j => ⟨(hb j).1,
      (hb j).2.trans ((Int.ceil_le.mpr (hyb j).2).trans (hh j).2)⟩
  · exact fun p q hp hq => hzd p q (inherit_pos p hp) (inherit_pos q hq)

end Box

/-! Enumerate the positive nonbasic coordinates and normalize the basis.
All remaining matrix and vector operations use integer coefficients. -/

section Tableau

variable {m n k d D : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
  {B T : Matrix (Fin m) (Fin m) ℤ} {X : Matrix (Fin m) (Fin k) ℤ}
  {e : Fin m → Fin n} {f : Fin k → Fin n} {u : Fin k → ℤ} {y : Fin n → ℝ}

lemma enumerate_free (hint : ∀ j, j ∉ Set.range e → ∃ t : ℤ, y j = t)
    (hy : ∀ j, 0 ≤ y j ∧ y j ≤ D) :
    ∃ (k : ℕ) (f : Fin k → Fin n) (u : Fin k → ℤ), Function.Injective f ∧
      (∀ j, f j ∉ Set.range e) ∧ (∀ j, 0 < u j ∧ u j ≤ D) ∧
      (∀ j, y (f j) = u j) ∧ (∀ j, j ∉ Set.range e → j ∉ Set.range f → y j = 0) := by
  classical
  let J := Finset.univ.filter fun j => j ∉ Set.range e ∧ 0 < y j
  let f : Fin J.card → Fin n := fun j => (J.equivFin.symm j).val
  have hmem : ∀ j, f j ∉ Set.range e ∧ 0 < y (f j) :=
    fun j => (Finset.mem_filter.mp (J.equivFin.symm j).property).2
  choose u hu using fun j => hint (f j) (hmem j).1
  refine ⟨J.card, f, u, ?_, fun j => (hmem j).1, ?_, hu, ?_⟩
  · exact fun _ _ h => J.equivFin.symm.injective (Subtype.ext h)
  · intro j
    have h₁ := (hmem j).2
    have h₂ := (hy (f j)).2
    rw [hu] at h₁ h₂
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · intro j hj hj'
    by_contra hn
    have h : j ∈ J := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hj, lt_of_le_of_ne (hy j).1 (Ne.symm hn)⟩
    exact hj' ⟨J.equivFin ⟨j, h⟩, by simp [f]⟩

lemma sum_blocks {R : Type} [AddCommMonoid R] (he : Function.Injective e)
    (hf : Function.Injective f) (hs : ∀ j, f j ∉ Set.range e)
    (g : Fin n → R) (hg : ∀ j, j ∉ Set.range e → j ∉ Set.range f → g j = 0) :
    ∑ j, g j = (∑ i, g (e i)) + ∑ j, g (f j) := by
  classical
  let E := Finset.univ.image e
  let F := Finset.univ.image f
  have hd : Disjoint E F := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hj
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hj'
    exact hs b ⟨a, ha.trans hb.symm⟩
  rw [← Finset.sum_subset (Finset.subset_univ (E ∪ F)) (f := g) (by
    intro j _ hj
    apply hg
    · rintro ⟨a, rfl⟩
      exact hj (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    · rintro ⟨a, rfl⟩
      exact hj (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))),
    Finset.sum_union hd, Finset.sum_image he.injOn, Finset.sum_image hf.injOn]

lemma signed_adjugate (B : Matrix (Fin m) (Fin m) ℤ) (hd : |B.det| = (d : ℤ)) :
    ∃ T : Matrix (Fin m) (Fin m) ℤ,
      T * B = (-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ) ∧
      B * T = (-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ) ∧
      |T.det| = (d : ℤ) ^ (m - 1) ∧
      ∀ (v : Fin m → ℤ) (i : Fin m), |T.mulVec v i| = |(B.updateCol i v).det| := by
  let s : ℤ := if B.det < 0 then 1 else -1
  have hs : |s| = 1 := by unfold s; split <;> norm_num
  have ht : s * B.det = -(d : ℤ) := by
    unfold s
    split
    · rename_i h
      rw [abs_of_neg h] at hd
      rw [one_mul]
      omega
    · rename_i h
      rw [abs_of_nonneg (le_of_not_gt h)] at hd
      rw [neg_one_mul, hd]
  refine ⟨s • B.adjugate, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, ht]
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, ht]
  · rw [Matrix.det_smul, Matrix.det_adjugate, abs_mul, abs_pow, hs, one_pow, one_mul,
      abs_pow, hd, Fintype.card_fin]
  · intro v i
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul, hs, one_mul,
      ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]

lemma scalar_injective (hd : 0 < d)
    (ht : B * T = (-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    Function.Injective T.mulVec := by
  intro a b h
  have h' := congrArg B.mulVec h
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ht, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.one_mulVec] at h'
  exact funext fun i => mul_left_cancel₀ (show -(d : ℤ) ≠ 0 by omega)
    (show -(d : ℤ) * a i = -(d : ℤ) * b i from congrFun h' i)

lemma column_bound (hb : ∀ g, |minor A g| ≤ (D : ℤ))
    (ht : ∀ (v : Fin m → ℤ) (i : Fin m), |T.mulVec v i| = |((A.submatrix id e).updateCol i v).det|)
    (i : Fin m) (j : Fin n) : |(T * A) i j| ≤ (D : ℤ) := by
  let v := fun l => A l j
  have he : (A.submatrix id e).updateCol i v = A.submatrix id (Function.update e i j) := by
    ext a b
    by_cases h : b = i
    · subst b
      simp [v]
    · simp [h]
  change |T.mulVec v i| ≤ _
  rw [ht, he]
  exact hb _

lemma tableau_minors (hb : ∀ g, |minor A g| ≤ (D : ℤ))
    (ht : T * A.submatrix id e = (-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ))
    (hdet : |T.det| = (d : ℤ) ^ (m - 1)) (f : Fin k → Fin n)
    (g : Fin m → Fin m ⊕ Fin k) :
    ∃ a : ℤ, |a| ≤ (D : ℤ) ∧
      |((Matrix.fromCols ((-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ))
        (T * A.submatrix id f)).submatrix id g).det| = (d : ℤ) ^ (m - 1) * |a| := by
  let p := Sum.elim e f
  have h : (Matrix.fromCols ((-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ))
      (T * A.submatrix id f)).submatrix id g = T * A.submatrix id (p ∘ g) := by
    rw [← ht]
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Function.comp_apply]
    cases g j <;> simp [p, Matrix.mul_apply]
  refine ⟨minor A (p ∘ g), hb _, ?_⟩
  rw [h, Matrix.det_mul, abs_mul, hdet]
  rfl

lemma height_equation
    (he : Function.Injective e) (hf : Function.Injective f) (hs : ∀ j, f j ∉ Set.range e)
    (hu : ∀ j, y (f j) = u j) (hz : ∀ j, j ∉ Set.range e → j ∉ Set.range f → y j = 0)
    (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0)
    (ht : T * A.submatrix id e = (-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ)) (i : Fin m) :
    (((T * A.submatrix id f).mulVec u i : ℤ) : ℝ) = (d : ℝ) * y (e i) := by
  have h : ∑ j, ((T * A) i j : ℝ) * y j = 0 := by
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hy, mul_zero, Finset.sum_const_zero]
  rw [sum_blocks he hf hs _ (fun j hj hj' => by rw [hz j hj hj', mul_zero])] at h
  have h₁ : (∑ j, ((T * A) i (e j) : ℝ) * y (e j)) = -(d : ℝ) * y (e i) := by
    change (∑ j, ((T * A.submatrix id e) i j : ℝ) * y (e j)) = _
    rw [ht]
    simp [Matrix.one_apply, mul_ite, ite_mul]
  have h₂ : (∑ j, ((T * A) i (f j) : ℝ) * y (f j)) =
      (((T * A.submatrix id f).mulVec u i : ℤ) : ℝ) := by
    simp only [hu, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    rfl
  rw [h₁, h₂, neg_mul] at h
  linarith only [h]

lemma distinct_bound (hX : ∀ i j, |X i j| ≤ (D : ℤ))
    (hinj : Function.Injective (fun j i => X i j)) :
    k ≤ (2 * D + 1) ^ m := by
  let encode : Fin k → Fin m → Fin (2 * D + 1) :=
    fun j i => ⟨(X i j + D).toNat, by have := abs_le.mp (hX i j); omega⟩
  have h : Function.Injective encode := by
    intro p q hpq
    apply hinj
    funext i
    have ht : (X i p + D).toNat = (X i q + D).toNat :=
      congrArg Fin.val (congrFun hpq i)
    have hp := abs_le.mp (hX i p)
    have hq := abs_le.mp (hX i q)
    dsimp
    omega
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective encode h

-- Labels modulo the column lattice of B. Only their number and the
-- implication from equal labels to componentwise divisibility are used.
lemma residue_labels (hd : 0 < d) (hdet : B.det.natAbs = d)
    (ht : T * B = (-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ))
    (N : Matrix (Fin m) (Fin k) ℤ) :
    ∃ L : (Fin k → ℤ) → Fin d, ∀ a b, L a = L b →
      ∀ i, (d : ℤ) ∣ (T * N).mulVec (a - b) i := by
  classical
  let M := LinearMap.range B.toLin'
  have inj : Function.Injective B.toLin' := scalar_injective hd ht
  let E := LinearEquiv.ofInjective B.toLin' inj
  have hc : Nat.card ((Fin m → ℤ) ⧸ M) = d := by
    rw [← Submodule.natAbs_det_equiv M E]
    change (LinearMap.det B.toLin').natAbs = d
    rw [LinearMap.det_toLin', hdet]
  let _ : Finite ((Fin m → ℤ) ⧸ M) := Nat.finite_of_card_ne_zero (show Nat.card ((Fin m → ℤ) ⧸ M) ≠ 0 by rw [hc]; exact hd.ne')
  let _ := Fintype.ofFinite ((Fin m → ℤ) ⧸ M)
  let r : ((Fin m → ℤ) ⧸ M) ≃ Fin d :=
    Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])
  refine ⟨fun a => r (M.mkQ (N.mulVec a)), ?_⟩
  intro a b h i
  have hmem : N.mulVec (a - b) ∈ M := by
    rw [Matrix.mulVec_sub]
    exact (Submodule.Quotient.eq M).mp (r.injective h)
  obtain ⟨w, hw⟩ := hmem
  change B.mulVec w = N.mulVec (a - b) at hw
  rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, ht, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  exact ⟨-w i, by ring⟩

lemma assemble_blocks {R : Type} [Zero R] (he : Function.Injective e)
    (hf : Function.Injective f) (hs : ∀ j, f j ∉ Set.range e)
    (p : Fin m → R) (v : Fin k → R) :
    ∃ w : Fin n → R, (∀ i, w (e i) = p i) ∧ (∀ j, w (f j) = v j) ∧
      ∀ j, j ∉ Set.range e → j ∉ Set.range f → w j = 0 := by
  classical
  refine ⟨Function.extend e p (Function.extend f v 0), he.extend_apply _ _, ?_, ?_⟩
  · intro j
    rw [Function.extend_apply' _ _ _ (hs j), hf.extend_apply]
  · intro j hj hj'
    rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj']
    rfl

lemma kernel_lift (he : Function.Injective e) (hf : Function.Injective f)
    (hs : ∀ j, f j ∉ Set.range e) (hinj : Function.Injective T.mulVec)
    (ht : T * A.submatrix id e = (-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ))
    {p : Fin m → ℤ} {v : Fin k → ℤ} {w : Fin n → ℤ}
    (hp : ∀ i, (T * A.submatrix id f).mulVec v i = d * p i)
    (hw : ∀ i, w (e i) = p i) (hw' : ∀ j, w (f j) = v j)
    (hz : ∀ j, j ∉ Set.range e → j ∉ Set.range f → w j = 0) :
    ∀ i, ∑ j, A i j * w j = 0 := by
  suffices A.mulVec w = 0 from fun i => congrFun this i
  apply hinj
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero]
  funext i
  change (∑ j, (T * A) i j * w j) = 0
  rw [sum_blocks he hf hs _ (fun j hj hj' => by rw [hz j hj hj', mul_zero])]
  simp only [hw, hw']
  change (T * A.submatrix id e).mulVec p i + (T * A.submatrix id f).mulVec v i = 0
  rw [ht, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, hp]
  ring

lemma quotient_box {a z : ℤ} {t : ℝ} (hd : 0 < d)
    (ht : (a : ℝ) = (d : ℝ) * t)
    (hz : 0 ≤ (d : ℤ) * z) (hz' : (d : ℤ) * z < a + d) :
    0 ≤ z ∧ z ≤ ⌈t⌉ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨nonneg_of_mul_nonneg_right hz (by exact_mod_cast hd), ?_⟩
  have he : (d : ℝ) * z < (a : ℝ) + d := by exact_mod_cast hz'
  rw [ht] at he
  have hlt : (z : ℝ) < t + 1 := by
    apply lt_of_mul_lt_mul_left _ hd'.le
    linarith only [he]
  have h : (z : ℝ) < (⌈t⌉ : ℝ) + 1 := hlt.trans_le (add_le_add_left (Int.le_ceil _) _)
  have hz'' : z < ⌈t⌉ + 1 := by exact_mod_cast h
  omega

-- A deletion in the scaled tableau gives an actual integer move in
-- the rounded box. The strict upper test represents a ceiling exactly.
lemma no_deletion (he : Function.Injective e) (hf : Function.Injective f)
    (hs : ∀ j, f j ∉ Set.range e) (hinj : Function.Injective T.mulVec)
    (ht : T * A.submatrix id e = (-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ))
    (hd : 0 < d) (hu : ∀ j, y (f j) = u j)
    (heq : ∀ i, (((T * A.submatrix id f).mulVec u i : ℤ) : ℝ) = (d : ℝ) * y (e i))
    (hn : ∀ j, 0 ≤ y j)
    (hi : ∀ w : Fin n → ℤ, (∀ i, ∑ j, A i j * w j = 0) →
      (∀ j, 0 ≤ w j ∧ w j ≤ ⌈y j⌉) → w = 0)
    (v : Fin k → ℤ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ u j)
    (hr : ∀ i, (d : ℤ) ∣ (T * A.submatrix id f).mulVec v i ∧
      0 ≤ (T * A.submatrix id f).mulVec v i ∧
      (T * A.submatrix id f).mulVec v i < (T * A.submatrix id f).mulVec u i + d) :
    v = 0 := by
  choose p hp using fun i => (hr i).1
  obtain ⟨w, hw, hw', hz⟩ := assemble_blocks he hf hs p v
  have hw0 : w = 0 := by
    refine hi w (kernel_lift he hf hs hinj ht hp hw hw' hz) ?_
    intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [hw]
      have h := (hr i).2
      rw [hp] at h
      exact quotient_box hd (heq i) h.1 h.2
    by_cases hj' : j ∈ Set.range f
    · obtain ⟨l, rfl⟩ := hj'
      rw [hw', hu, Int.ceil_intCast]
      exact hv l
    rw [hz j hj hj']
    exact ⟨le_rfl, Int.ceil_nonneg (hn j)⟩
  funext j
  rw [← hw', hw0]
  rfl

lemma tableau_obstruction (hb : ∀ g, |minor A g| ≤ (D : ℤ))
    (hD : 2 ≤ D) (he : minor A e ≠ 0)
    (hint : ∀ j, j ∉ Set.range e → ∃ t : ℤ, y j = t)
    (hfar : ∃ b, (D : ℝ) - 1 < y b) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ D)
    (hk : ∀ i, ∑ j, (A i j : ℝ) * y j = 0)
    (hi : ∀ w : Fin n → ℤ, (∀ i, ∑ j, A i j * w j = 0) →
      (∀ j, 0 ≤ w j ∧ w j ≤ ⌈y j⌉) → w = 0)
    (huniq : ∀ p q, 0 < y p → 0 < y q → (∀ i, A i p = A i q) → p = q) :
    ∃ (k d : ℕ) (X : Matrix (Fin m) (Fin k) ℤ) (u : Fin k → ℤ),
      0 < d ∧ d ≤ D ∧ (∀ j, 0 < u j ∧ u j ≤ D) ∧ (∀ i j, |X i j| ≤ (D : ℤ)) ∧
      Function.Injective (fun j i => X i j) ∧
      (∀ g : Fin m → Fin m ⊕ Fin k, ∃ a : ℤ, |a| ≤ (D : ℤ) ∧
        |((Matrix.fromCols ((-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ)) X).submatrix id g).det| =
          (d : ℤ) ^ (m - 1) * |a|) ∧
      (∀ i, 0 ≤ X.mulVec u i ∧ X.mulVec u i ≤ (d : ℤ) * D) ∧
      ((∃ j, u j = D) ∨ ∃ i, (d : ℤ) * ((D : ℤ) - 1) < X.mulVec u i) ∧
      (∃ L : (Fin k → ℤ) → Fin d, ∀ a b, L a = L b →
        ∀ i, (d : ℤ) ∣ X.mulVec (a - b) i) ∧
      ∀ v : Fin k → ℤ, (∀ j, 0 ≤ v j ∧ v j ≤ u j) →
        (∀ i, (d : ℤ) ∣ X.mulVec v i ∧ 0 ≤ X.mulVec v i ∧
          X.mulVec v i < X.mulVec u i + d) → v = 0 := by
  obtain ⟨k, f, u, hf, hs, hu, hfu, hz⟩ := enumerate_free hint hy
  let B := A.submatrix id e
  let d := B.det.natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr he
  have hd' : |B.det| = (d : ℤ) := (Int.natCast_natAbs B.det).symm
  have hdD : d ≤ D := by
    have h : |B.det| ≤ (D : ℤ) := hb e
    rw [hd'] at h
    exact_mod_cast h
  obtain ⟨T, ht, ht', hdet, hcol⟩ := signed_adjugate B hd'
  have hinj := scalar_injective hd ht'
  let X := T * A.submatrix id f
  have hheight : ∀ i, (X.mulVec u i : ℝ) = (d : ℝ) * y (e i) :=
    height_equation (minor_inj he) hf hs hfu hz hk ht
  refine ⟨k, d, X, u, hd, hdD, hu, fun i j => column_bound hb hcol i (f j), ?_,
    tableau_minors hb ht hdet f, ?_, ?_, residue_labels hd rfl ht _,
    no_deletion (minor_inj he) hf hs hinj ht hd hfu hheight (fun j => (hy j).1) hi⟩
  · intro p q hpq
    have pos : ∀ j, 0 < y (f j) := by
      intro j
      rw [hfu]
      exact_mod_cast (hu j).1
    have h : T.mulVec (fun i => A i (f p)) = T.mulVec (fun i => A i (f q)) := hpq
    exact hf (huniq _ _ (pos p) (pos q) (congrFun (hinj h)))
  · intro i
    have hn : (0 : ℝ) ≤ X.mulVec u i := by
      rw [hheight]
      exact mul_nonneg (by positivity) (hy _).1
    have hl : (X.mulVec u i : ℝ) ≤ (d : ℝ) * D := by
      rw [hheight]
      exact mul_le_mul_of_nonneg_left (hy _).2 (by positivity)
    exact ⟨by exact_mod_cast hn, by exact_mod_cast hl⟩
  · obtain ⟨b, hb'⟩ := hfar
    by_cases h : b ∈ Set.range e
    · obtain ⟨i, rfl⟩ := h
      right
      refine ⟨i, ?_⟩
      have hl := mul_lt_mul_of_pos_left hb' (show (0 : ℝ) < d by positivity)
      rw [← hheight i] at hl
      exact_mod_cast hl
    by_cases h' : b ∈ Set.range f
    · obtain ⟨j, rfl⟩ := h'
      rw [hfu] at hb'
      have hl : (D : ℤ) - 1 < u j := by exact_mod_cast hb'
      exact Or.inl ⟨j, by have := (hu j).2; omega⟩
    rw [hz b h h'] at hb'
    have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith

end Tableau

/-! An ordered chain of submultisets. Comparable good prefixes with the
same label would give a deletion, so the chain must stop before length d. -/

section Prefixes

variable {m k d D : ℕ} {X : Matrix (Fin m) (Fin k) ℤ} {u a b : Fin k → ℤ}

lemma stop_before (L : (Fin k → ℤ) → Fin d) (P : (Fin k → ℤ) → Prop)
    (h0 : P 0) (sep : ∀ a b, P a → P b → a ≤ b → L a = L b → a = b) :
    ∃ a, P a ∧ (∑ j, a j) < (d : ℤ) ∧ ∀ j : Fin k, ¬ P (a + Pi.single j 1) := by
  classical
  by_contra! h
  have fresh : ∀ (a : Fin k → ℤ) (S : Finset (Fin d)), P a →
      (∀ l ∈ S, ∃ b, P b ∧ b ≤ a ∧ b ≠ a ∧ L b = l) → L a ∉ S := by
    intro a S ha hS hm
    obtain ⟨b, hb, hle, hne, he⟩ := hS _ hm
    exact hne (sep b a hb ha hle he)
  have grow : ∀ t : ℕ, t ≤ d → ∃ (a : Fin k → ℤ) (S : Finset (Fin d)),
      P a ∧ (∑ j, a j) = (t : ℤ) ∧ S.card = t ∧
      ∀ l ∈ S, ∃ b, P b ∧ b ≤ a ∧ b ≠ a ∧ L b = l := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨0, ∅, h0, by simp, rfl, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨a, S, ha, hm, hc, hS⟩ := ih (by omega)
      obtain ⟨j, hj⟩ := h a ha (by omega)
      let a' := a + Pi.single j (1 : ℤ)
      have hle : a ≤ a' := by
        intro q
        by_cases hq : q = j <;> simp [a', hq]
      have strict : ∀ b, b ≤ a → b ≠ a' := by
        intro b hb he
        have hh := hb j
        rw [he] at hh
        simp [a'] at hh
      refine ⟨a', insert (L a) S, hj, ?_, ?_, ?_⟩
      · simp [a', Finset.sum_add_distrib, hm]
      · rw [Finset.card_insert_of_notMem (fresh a S ha hS), hc]
      · intro l hl
        rcases Finset.mem_insert.mp hl with he | he
        · exact ⟨a, ha, hle, strict _ le_rfl, he.symm⟩
        obtain ⟨b, hb, hba, _, hbl⟩ := hS l he
        exact ⟨b, hb, hba.trans hle, strict _ hba, hbl⟩
  obtain ⟨a, S, ha, _, hc, hS⟩ := grow d le_rfl
  have he : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hc)
  exact fresh a S ha hS (by rw [he]; exact Finset.mem_univ _)

lemma monotone_row (hab : a ≤ b) (hbu : b ≤ u) (i : Fin m)
    (h : ∀ j, a j < u j → 0 ≤ X i j) : X.mulVec a i ≤ X.mulVec b i := by
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : a j < u j
  · exact mul_le_mul_of_nonneg_left (hab j) (h j hj)
  · have he : a j = b j := le_antisymm (hab j) ((hbu j).trans (le_of_not_gt hj))
    simp only [he, le_refl]

lemma comparable_labels (_hd : 0 < d) (hXu : ∀ i, 0 ≤ X.mulVec u i)
    (L : (Fin k → ℤ) → Fin d)
    (hL : ∀ a b, L a = L b → ∀ i, (d : ℤ) ∣ X.mulVec (a - b) i)
    (hiso : ∀ v : Fin k → ℤ, (∀ j, 0 ≤ v j ∧ v j ≤ u j) →
      (∀ i, (d : ℤ) ∣ X.mulVec v i ∧ 0 ≤ X.mulVec v i ∧
        X.mulVec v i < X.mulVec u i + d) → v = 0)
    (ha : (∀ j, 0 ≤ a j ∧ a j ≤ u j) ∧ ∀ i, 0 ≤ X.mulVec a i ∧
      (X.mulVec a i < (d : ℤ) ∨ ∀ j, a j < u j → 0 ≤ X i j))
    (hb : (∀ j, 0 ≤ b j ∧ b j ≤ u j) ∧ ∀ i, 0 ≤ X.mulVec b i ∧
      (X.mulVec b i < (d : ℤ) ∨ ∀ j, b j < u j → 0 ≤ X i j))
    (hab : a ≤ b) (he : L a = L b) : a = b := by
  have hbu : b ≤ u := fun j => (hb.1 j).2
  symm
  apply sub_eq_zero.mp
  apply hiso
  · intro j
    rw [Pi.sub_apply]
    exact ⟨sub_nonneg.mpr (hab j), (sub_le_self _ (ha.1 j).1).trans (hbu j)⟩
  · intro i
    have hm := hL b a he.symm i
    rw [Matrix.mulVec_sub, Pi.sub_apply] at hm ⊢
    refine ⟨hm, ?_, ?_⟩
    · rcases (ha.2 i).2 with hlow | hmon
      · by_contra! hneg
        have hl := (hb.2 i).1
        have hu := Int.le_of_dvd (by omega : 0 < X.mulVec a i - X.mulVec b i)
          (dvd_sub_comm.mp hm)
        omega
      · exact sub_nonneg.mpr (monotone_row hab hbu i hmon)
    · have hl := (ha.2 i).1
      have hx := hXu i
      rcases (hb.2 i).2 with hlow | hmon
      · omega
      · have := monotone_row hbu le_rfl i hmon
        omega

lemma blocked_prefix (hd : 0 < d) (hu : ∀ j, 0 < u j) (hXu : ∀ i, 0 ≤ X.mulVec u i)
    (L : (Fin k → ℤ) → Fin d)
    (hL : ∀ a b, L a = L b → ∀ i, (d : ℤ) ∣ X.mulVec (a - b) i)
    (hiso : ∀ v : Fin k → ℤ, (∀ j, 0 ≤ v j ∧ v j ≤ u j) →
      (∀ i, (d : ℤ) ∣ X.mulVec v i ∧ 0 ≤ X.mulVec v i ∧
        X.mulVec v i < X.mulVec u i + d) → v = 0) :
    ∃ a : Fin k → ℤ, (∀ j, 0 ≤ a j ∧ a j ≤ u j) ∧ (∑ j, a j) < (d : ℤ) ∧
      (∀ i, 0 ≤ X.mulVec a i ∧ (X.mulVec a i < (d : ℤ) ∨ ∀ j, a j < u j → 0 ≤ X i j)) ∧
      ∀ j, a j < u j → ∃ i, X.mulVec a i + X i j < 0 ∨
        ((d : ℤ) ≤ X.mulVec a i + X i j ∧ ∃ q, a q < u q ∧ X i q < 0) := by
  let P := fun a : Fin k → ℤ => (∀ j, 0 ≤ a j ∧ a j ≤ u j) ∧
    ∀ i, 0 ≤ X.mulVec a i ∧
      (X.mulVec a i < (d : ℤ) ∨ ∀ j, a j < u j → 0 ≤ X i j)
  have h0 : P 0 := by
    refine ⟨fun j => ⟨le_rfl, (hu j).le⟩, fun i => ?_⟩
    rw [Matrix.mulVec_zero, Pi.zero_apply]
    exact ⟨le_rfl, Or.inl (by omega)⟩
  obtain ⟨a, ha, hm, hstop⟩ := stop_before L P h0
    (fun _ _ => comparable_labels hd hXu L hL hiso)
  refine ⟨a, ha.1, hm, ha.2, ?_⟩
  intro j hj
  by_contra! h
  apply hstop j
  constructor
  · intro q
    by_cases hq : q = j
    · subst q
      simp only [Pi.add_apply, Pi.single_eq_same]
      have := ha.1 j
      omega
    · simpa [hq] using ha.1 q
  · intro i
    rw [Matrix.mulVec_add, Matrix.mulVec_single_one, Pi.add_apply, Matrix.col_apply]
    refine ⟨(h i).1, ?_⟩
    by_cases hl : X.mulVec a i + X i j < (d : ℤ)
    · exact Or.inl hl
    right
    intro q hq
    apply (h i).2 (le_of_not_gt hl) q
    by_cases he : q = j
    · exact he.symm ▸ hj
    · simpa [he] using hq

-- If only one row can decrease, a blocked negative step and a blocked
-- nonnegative step in that row must differ by strictly more than d.
lemma wide_or_two (hm : (d : ℤ) ≤ ∑ j, u j) (hXu : ∀ i, 0 ≤ X.mulVec u i)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ u j) (ha' : (∑ j, a j) < (d : ℤ))
    (hp : ∀ i, 0 ≤ X.mulVec a i ∧ (X.mulVec a i < (d : ℤ) ∨ ∀ j, a j < u j → 0 ≤ X i j))
    (hstop : ∀ j, a j < u j → ∃ i, X.mulVec a i + X i j < 0 ∨
        ((d : ℤ) ≤ X.mulVec a i + X i j ∧ ∃ q, a q < u q ∧ X i q < 0)) :
    ∃ r q, X r q < 0 ∧ ((∃ i j, i ≠ r ∧ X i j < 0) ∨ ∃ p, (d : ℤ) < X r p - X r q) := by
  have any : ∃ j, a j < u j := by
    by_contra! h
    exact (not_lt_of_ge (hm.trans (Finset.sum_le_sum fun j _ => h j))) ha'
  have neg : ∃ r q, a q < u q ∧ X r q < 0 := by
    obtain ⟨j, hj⟩ := any
    obtain ⟨r, hr⟩ := hstop j hj
    rcases hr with h | ⟨_, q, hq, hn⟩
    · exact ⟨r, j, hj, by have := (hp r).1; omega⟩
    · exact ⟨r, q, hq, hn⟩
  obtain ⟨r, q, hq, hn⟩ := neg
  refine ⟨r, q, hn, ?_⟩
  by_cases hother : ∃ i j, i ≠ r ∧ X i j < 0
  · exact Or.inl hother
  right
  have only_row : ∀ j, a j < u j →
      X.mulVec a r + X r j < 0 ∨ (d : ℤ) ≤ X.mulVec a r + X r j := by
    intro j hj
    obtain ⟨i, hi⟩ := hstop j hj
    have he : i = r := by
      by_contra hne
      rcases hi with h | ⟨_, p, _, hn'⟩
      · exact hother ⟨i, j, hne, by have := (hp i).1; omega⟩
      · exact hother ⟨i, p, hne, hn'⟩
    subst i
    exact hi.imp_right And.left
  have hlow := (hp r).2.resolve_right (fun h => (not_lt_of_ge (h q hq)) hn)
  have hbad : X.mulVec a r + X r q < 0 :=
    (only_row q hq).resolve_right (by omega)
  have some_pos : ∃ p, a p < u p ∧ 0 ≤ X r p := by
    by_contra! h
    let b := a + Pi.single q (1 : ℤ)
    have hle : X.mulVec u r ≤ X.mulVec b r := by
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : a j < u j
      · apply mul_le_mul_of_nonpos_left _ (h j hj).le
        by_cases hjq : j = q
        · subst j
          simp only [b, Pi.add_apply, Pi.single_eq_same]
          omega
        · simpa [b, hjq] using hj.le
      · have hne : j ≠ q := by rintro rfl; exact hj hq
        have he := le_antisymm (ha j).2 (le_of_not_gt hj)
        simp [b, hne, he]
    unfold b at hle
    rw [Matrix.mulVec_add, Matrix.mulVec_single_one, Pi.add_apply, Matrix.col_apply] at hle
    exact (not_lt_of_ge ((hXu r).trans hle)) hbad
  obtain ⟨p, hp', hp''⟩ := some_pos
  have hgood := only_row p hp'
  have := (hp r).1
  exact ⟨p, by omega⟩

lemma mass_lower (hdD : d ≤ D) (hu : ∀ j, 0 < u j)
    (hX : ∀ i j, |X i j| ≤ (D : ℤ))
    (hfar : (∃ j, u j = D) ∨ ∃ i, (d : ℤ) * ((D : ℤ) - 1) < X.mulVec u i) :
    (d : ℤ) ≤ ∑ j, u j := by
  rcases hfar with ⟨j, hj⟩ | ⟨i, hi⟩
  · have := Finset.single_le_sum (f := u) (fun l _ => (hu l).le) (Finset.mem_univ j)
    omega
  · by_contra! h
    have hsum : X.mulVec u i ≤ (D : ℤ) * ∑ j, u j := by
      unfold Matrix.mulVec dotProduct
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (hX i j)) (hu j).le
    have hle : (∑ j, u j) ≤ (d : ℤ) - 1 := by omega
    have hh := mul_le_mul_of_nonneg_left hle (show (0 : ℤ) ≤ D by omega)
    have hh' : (d : ℤ) ≤ D := by exact_mod_cast hdD
    linarith only [hi, hsum, hh, hh']

lemma two_columns (hu : ∀ j, 0 < u j) (hXu : ∀ i, 0 ≤ X.mulVec u i)
    (r : Fin m) (q : Fin k) (hn : X r q < 0) : 2 ≤ k := by
  by_contra! h
  have he : ∀ j : Fin k, j = q := by intro j; omega
  have heq : X.mulVec u r = X r q * u q := by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_eq_single q
    · exact fun j _ hj => (hj (he j)).elim
    · simp
  exact (not_lt_of_ge (hXu r)) (heq ▸ mul_neg_of_neg_of_pos hn (hu q))

end Prefixes

/-! The bimodular case. Choose a direction of minimal support on the
integral coordinates, leaving the fractional ones free. This is the
bimodular edge argument, here proved by cofactor exchange and two labels. -/

section Bimodular

variable {m n d : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
  {T : Matrix (Fin m) (Fin m) ℤ} {e : Fin m → Fin n}
  {x y z v w : Fin n → ℝ}

lemma basis_formula (he : minor A e ≠ 0)
    (ht : T * A.submatrix id e = (-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ))
    (hz : ∀ i, ∑ j, (A i j : ℝ) * z j = 0)
    (hw : ∀ i, w (e i) = 0) (hw' : ∀ j, j ∉ Set.range e → w j = z j) (i : Fin m) :
    ∑ j, ((T * A) i j : ℝ) * w j = (d : ℝ) * z (e i) := by
  have hk : ∑ j, ((T * A) i j : ℝ) * z j = 0 := by
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hz, mul_zero, Finset.sum_const_zero]
  calc
    _ = ∑ j, ((T * A) i j : ℝ) * (w j - z j) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hk, sub_zero]
    _ = ∑ j ∈ Finset.univ.image e, ((T * A) i j : ℝ) * (w j - z j) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hout : j ∉ Set.range e := by
        rintro ⟨p, rfl⟩
        exact hj (Finset.mem_image_of_mem e (Finset.mem_univ p))
      rw [hw' j hout, sub_self, mul_zero]
    _ = _ := by
      rw [Finset.sum_image (minor_inj he).injOn]
      change (∑ j, ((T * A.submatrix id e) i j : ℝ) * (w (e j) - z (e j))) = _
      rw [ht]
      simp [hw, Matrix.one_apply, mul_ite, ite_mul]

lemma coordinates_det (he : minor A e ≠ 0)
    (ht : T * A.submatrix id e = (-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ))
    (hz : ∀ i, ∑ j, (A i j : ℝ) * z j = 0)
    (hi : ∀ j, j ∉ Set.range e → ∃ t : ℤ, z j = t) :
    ∃ c : Fin n → ℤ, ∀ i, ((T * A).mulVec c i : ℝ) = (d : ℝ) * z (e i) := by
  classical
  have ex : ∀ j, ∃ t : ℤ, (j ∈ Set.range e → t = 0) ∧ (j ∉ Set.range e → (t : ℝ) = z j) := by
    intro j
    by_cases hj : j ∈ Set.range e
    · exact ⟨0, fun _ => rfl, fun hn => (hn hj).elim⟩
    · obtain ⟨t, ht'⟩ := hi j hj
      exact ⟨t, fun h => (hj h).elim, fun _ => ht'.symm⟩
  choose c hc using ex
  refine ⟨c, fun i => ?_⟩
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  exact basis_formula (w := fun j => (c j : ℝ)) he ht hz
    (fun i => by rw [(hc _).1 ⟨i, rfl⟩, Int.cast_zero]) (fun j => (hc j).2) i

lemma supported_basis_zero (he : minor A e ≠ 0)
    (hz : ∀ i, ∑ j, (A i j : ℝ) * z j = 0)
    (hout : ∀ j, j ∉ Set.range e → z j = 0) : z = 0 := by
  let d := (minor A e).natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr he
  obtain ⟨T, ht, _⟩ := signed_adjugate (A.submatrix id e)
    (show |minor A e| = (d : ℤ) from (Int.natCast_natAbs _).symm)
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    have h := basis_formula (w := 0) he ht hz (fun _ => rfl)
      (fun l hl => (hout l hl).symm) i
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  · exact hout _ h

lemma det_two (hb : ∀ g, |minor A g| ≤ (2 : ℤ))
    (he : minor A e ≠ 0) (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0)
    (hint : ∀ j, j ∉ Set.range e → ∃ t : ℤ, y j = t)
    (hfrac : ¬ ∀ j, ∃ t : ℤ, y j = t) : |minor A e| = 2 := by
  by_contra h
  have h₁ : |minor A e| = 1 := by
    have hpos := abs_pos.mpr he
    have hu := hb e
    omega
  obtain ⟨T, ht, _⟩ := signed_adjugate (d := 1) (A.submatrix id e) (by exact h₁)
  obtain ⟨c, hc⟩ := coordinates_det he ht hy hint
  apply hfrac
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    exact ⟨_, by simpa using (hc i).symm⟩
  · exact hint j hj

-- All nonintegral points integral off the same determinant-two basis
-- represent the same nonzero class in its quotient.
lemma same_fraction (he : minor A e ≠ 0) (hd : |minor A e| = 2)
    (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0) (hw : ∀ i, ∑ j, (A i j : ℝ) * w j = 0)
    (hyi : ∀ j, j ∉ Set.range e → ∃ t : ℤ, y j = t)
    (hwi : ∀ j, j ∉ Set.range e → ∃ t : ℤ, w j = t)
    (hyf : ¬ ∀ j, ∃ t : ℤ, y j = t) (hwf : ¬ ∀ j, ∃ t : ℤ, w j = t) :
    ∀ j, ∃ t : ℤ, y j - w j = t := by
  let B := A.submatrix id e
  have hdet : B.det.natAbs = 2 := by
    have h := Int.natCast_natAbs (minor A e)
    rw [hd] at h
    exact_mod_cast h
  obtain ⟨T, ht, _⟩ := signed_adjugate (d := 2) B hd
  obtain ⟨L, hL⟩ := residue_labels (by decide) hdet ht A
  have step : ∀ (x : Fin n → ℝ) (a : Fin n → ℤ), (∀ j, j ∉ Set.range e → ∃ t : ℤ, x j = t) →
      (¬ ∀ j, ∃ t : ℤ, x j = t) →
      (∀ i, ((T * A).mulVec a i : ℝ) = ((2 : ℕ) : ℝ) * x (e i)) → L a ≠ L 0 := by
    intro x a hi hf ha hl
    apply hf
    intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      have hm := hL a 0 hl i
      rw [sub_zero] at hm
      obtain ⟨b, hb⟩ := hm
      refine ⟨b, ?_⟩
      have ht' := ha i
      rw [hb, Int.cast_mul, Int.cast_natCast] at ht'
      exact mul_left_cancel₀ (by norm_num : ((2 : ℕ) : ℝ) ≠ 0) ht'.symm
    · exact hi _ hj
  obtain ⟨a, ha⟩ := coordinates_det he ht hy hyi
  obtain ⟨b, hb⟩ := coordinates_det he ht hw hwi
  have h₁ := step y a hyi hyf ha
  have h₂ := step w b hwi hwf hb
  have hl : L a = L b := by omega
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    obtain ⟨c, hc⟩ := hL a b hl i
    refine ⟨c, ?_⟩
    have h := congrArg (Int.cast : ℤ → ℝ) hc
    rw [Matrix.mulVec_sub, Pi.sub_apply, Int.cast_sub, ha, hb,
      Int.cast_mul, Int.cast_natCast, ← mul_sub] at h
    exact mul_left_cancel₀ (by norm_num : ((2 : ℕ) : ℝ) ≠ 0) h
  · obtain ⟨c, hc⟩ := hyi _ hj
    obtain ⟨t, ht'⟩ := hwi _ hj
    exact ⟨c - t, by rw [hc, ht', Int.cast_sub]⟩

-- Keep a chosen positive coordinate fixed while moving to the first
-- zero of a second direction. This detects all the possible pivots.
lemma sparse_direction (I : Fin n → Prop)
    (hz : ∀ i, ∑ j, (A i j : ℝ) * z j = 0) (hn : ∀ j, I j → 0 ≤ z j) (hne : z ≠ 0)
    (hfree : ∀ b : Fin n → ℝ, (∀ i, ∑ j, (A i j : ℝ) * b j = 0) →
      (∀ j, I j → b j = 0) → b = 0) :
    ∃ (v : Fin n → ℝ) (p : Fin n), (∀ i, ∑ j, (A i j : ℝ) * v j = 0) ∧
      (∀ j, I j → 0 ≤ v j ∧ (z j = 0 → v j = 0)) ∧ I p ∧ 0 < v p ∧
      (∀ j, I j → 0 < v j → v p ≤ v j) ∧
      ∀ b : Fin n → ℝ, (∀ i, ∑ j, (A i j : ℝ) * b j = 0) →
        (∀ j, I j ∧ (j = p ∨ v j = 0) → b j = 0) → b = 0 := by
  classical
  let P := fun v : Fin n → ℝ => v ≠ 0 ∧ (∀ i, ∑ j, (A i j : ℝ) * v j = 0) ∧
    ∀ j, I j → 0 ≤ v j ∧ (z j = 0 → v j = 0)
  let S := fun v : Fin n → ℝ => Finset.univ.filter fun j => I j ∧ 0 < v j
  obtain ⟨v, ⟨hv, hvk, hvn⟩, hmin⟩ :=
    least_weight P (fun v => (S v).card) ⟨z, hne, hz, fun j hj => ⟨hn j hj, id⟩⟩
  have hS : (S v).Nonempty := by
    by_contra h
    apply hv
    apply hfree v hvk
    intro j hj
    exact le_antisymm (le_of_not_gt fun ht => h ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hj, ht⟩⟩) (hvn j hj).1
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image (S v) v hS
  obtain ⟨hpI, hpv⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨v, p, hvk, hvn, hpI, hpv, fun j hj ht => hpmin j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, ht⟩), ?_⟩
  have nonpos : ∀ b : Fin n → ℝ, (∀ i, ∑ j, (A i j : ℝ) * b j = 0) →
      (∀ j, I j ∧ (j = p ∨ v j = 0) → b j = 0) → ∀ j, I j → b j ≤ 0 := by
    intro b hb hb₀ j hj
    by_contra! hj'
    let r := fun l => v l / b l
    obtain ⟨q, hq, hr⟩ := Finset.exists_min_image (S b) r
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hj'⟩⟩
    obtain ⟨hqI, hqb⟩ := (Finset.mem_filter.mp hq).2
    have hqv : 0 < v q := lt_of_le_of_ne (hvn q hqI).1
      (fun he => hqb.ne' (hb₀ q ⟨hqI, Or.inr he.symm⟩))
    have ht : 0 < r q := div_pos hqv hqb
    let w := fun l => v l + (-r q) * b l
    have hzero : ∀ l, I l → v l = 0 → w l = 0 := by
      intro l hl hl'
      simp [w, hl', hb₀ l ⟨hl, Or.inr hl'⟩]
    have hw : P w := by
      refine ⟨?_, ?_, fun l hl => ⟨?_, fun he => hzero l hl ((hvn l hl).2 he)⟩⟩
      · intro he
        have hh : w p = 0 := congrFun he p
        simp [w, hb₀ p ⟨hpI, Or.inl rfl⟩, hpv.ne'] at hh
      · intro i
        unfold w
        rw [shift_sum (fun l => (A i l : ℝ)) v b, hb i, hvk i, mul_zero, add_zero]
      · by_cases hbl : 0 < b l
        · have h := (le_div_iff₀ hbl).mp
            (hr l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hbl⟩))
          unfold w
          linarith only [h]
        · exact add_nonneg (hvn l hl).1 (mul_nonneg_of_nonpos_of_nonpos
            (neg_nonpos.mpr ht.le) (le_of_not_gt hbl))
    have hs : S w ⊆ S v := by
      intro l hl
      obtain ⟨hlI, hlw⟩ := (Finset.mem_filter.mp hl).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlI,
        lt_of_le_of_ne (hvn l hlI).1 (fun he => hlw.ne' (hzero l hlI he.symm))⟩
    have he : w q = 0 := by
      simp [w, r, neg_mul, div_mul_cancel₀ _ hqb.ne']
    apply (not_lt_of_ge (hmin w hw))
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs).mpr
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqI, hqv⟩, by simp [S, he]⟩)
  intro b hb hb₀
  have hn' : ∀ i, ∑ j, (A i j : ℝ) * (-b) j = 0 := by
    intro i
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hb i, neg_zero]
  apply hfree b hb
  intro j hj
  have h := nonpos (-b) hn' (fun l hl => by simp [hb₀ l hl]) j hj
  exact le_antisymm (nonpos b hb hb₀ j hj) (neg_nonpos.mp h)

lemma pivot_bound (hb : ∀ g, |minor A g| ≤ (2 : ℤ))
    (he : minor A e ≠ 0) (hd : |minor A e| = 2)
    (hv : ∀ i, ∑ j, (A i j : ℝ) * v j = 0)
    (p : Fin n) (hp : 0 < v p)
    (hs : ∀ j, j ∉ Set.range e → j = p ∨ v j = 0) : ∀ j, |v j| ≤ v p := by
  have hpe : p ∉ Set.range e := by
    intro hh
    have h0 := supported_basis_zero he hv (fun j hj =>
      (hs j hj).resolve_left (fun eq => hj (eq.symm ▸ hh)))
    exact hp.ne' (congrFun h0 p)
  obtain ⟨T, ht, _, _, ht'⟩ := signed_adjugate (d := 2) (A.submatrix id e) hd
  let w := fun j => if j = p then v p else 0
  have hw : ∀ i, w (e i) = 0 := fun i => if_neg (fun h => hpe ⟨i, h⟩)
  have hw' : ∀ j, j ∉ Set.range e → w j = v j := by
    intro j hj
    by_cases h : j = p
    · simp [w, h]
    · simp [w, h, (hs j hj).resolve_left h]
  intro j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    have h := basis_formula he ht hv hw hw' i
    simp only [w, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    have ht₀ : |((T * A) i p : ℝ)| ≤ 2 := by
      exact_mod_cast column_bound (D := 2) hb ht' i p
    have hm := mul_le_mul_of_nonneg_right ht₀ hp.le
    have hh := congrArg abs h
    rw [abs_mul, abs_of_pos hp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℕ))] at hh
    norm_num at hh
    linarith only [hm, hh]
  · rcases hs j h with rfl | h'
    · exact (abs_of_pos hp).le
    · simpa [h'] using hp.le

lemma short_direction (hb : ∀ g, |minor A g| ≤ (2 : ℤ)) (he : minor A e ≠ 0)
    (I : Fin n → Prop) (ho : ∀ j, j ∉ Set.range e → I j)
    (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0)
    (hyi : ∀ j, I j → ∃ t : ℤ, y j = t) (hyf : ¬ ∀ j, ∃ t : ℤ, y j = t)
    (hz : ∀ i, ∑ j, (A i j : ℝ) * z j = 0) (hn : ∀ j, I j → 0 ≤ z j) (hne : z ≠ 0) :
    ∃ w : Fin n → ℝ, (∀ i, ∑ j, (A i j : ℝ) * w j = 0) ∧ (∀ j, |w j| ≤ 1) ∧
      (∀ j, I j → w j = 0 ∨ (w j = 1 ∧ 0 < z j)) ∧ ∃ p, I p ∧ w p = 1 := by
  have hfree : ∀ b : Fin n → ℝ, (∀ i, ∑ j, (A i j : ℝ) * b j = 0) →
      (∀ j, I j → b j = 0) → b = 0 :=
    fun b hk hs => supported_basis_zero he hk (fun j hj => hs j (ho j hj))
  obtain ⟨v, p, hv, hvn, hpI, hp, hmin, hsep⟩ := sparse_direction I hz hn hne hfree
  obtain ⟨f, hf, hout⟩ := complete_basis (fun j => I j ∧ (j = p ∨ v j = 0)) ⟨e, he⟩ hsep
  have hd := det_two hb hf hy (fun j hj => hyi j (hout j (mem_out.mpr hj)).1) hyf
  have hbound := pivot_bound hb hf hd hv p hp (fun j hj => (hout j (mem_out.mpr hj)).2)
  refine ⟨fun j => v j / v p, ?_, ?_, ?_, p, hpI, div_self hp.ne'⟩
  · intro i
    simp only [← mul_div_assoc, ← Finset.sum_div, hv, zero_div]
  · intro j
    rw [abs_div, abs_of_pos hp]
    exact (div_le_one hp).mpr (hbound j)
  · intro j hj
    by_cases h : v j = 0
    · exact Or.inl (by simp [h])
    have hpos := lt_of_le_of_ne (hvn j hj).1 (Ne.symm h)
    have heq := le_antisymm ((le_abs_self (v j)).trans (hbound j)) (hmin j hj hpos)
    exact Or.inr ⟨by change v j / v p = 1; rw [heq, div_self hp.ne'], lt_of_le_of_ne (hn j hj)
      (fun he' => h ((hvn j hj).2 he'.symm))⟩

-- Do not need a stored decomposition. Subtracting an integral step
-- would lower the mass of a least nonintegral residual.
lemma fractional_step (hb : ∀ g, |minor A g| ≤ (2 : ℤ)) (he : minor A e ≠ 0)
    (I : Fin n → Prop) (ho : ∀ j, j ∉ Set.range e → I j)
    (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0) (hn : ∀ j, 0 ≤ y j)
    (hyi : ∀ j, I j → ∃ t : ℤ, y j = t) (hyf : ¬ ∀ j, ∃ t : ℤ, y j = t) :
    ∃ w : Fin n → ℝ, (∀ i, ∑ j, (A i j : ℝ) * w j = 0) ∧ (∀ j, |w j| ≤ 1) ∧
      (∀ j, I j → w j = 0 ∨ (w j = 1 ∧ 0 < y j)) ∧ (¬ ∀ j, ∃ t : ℤ, w j = t) := by
  classical
  let P := fun z : Fin n → ℝ => (∀ i, ∑ j, (A i j : ℝ) * z j = 0) ∧
    (∀ j, I j → (∃ t : ℤ, z j = t) ∧ 0 ≤ z j ∧ z j ≤ y j) ∧
    (¬ ∀ j, ∃ t : ℤ, z j = t)
  let S := Finset.univ.filter I
  let mass := fun z : Fin n → ℝ => ∑ j ∈ S, ⌊z j⌋.toNat
  obtain ⟨z, ⟨hz, hzi, hzf⟩, hmin⟩ := least_weight P mass
    ⟨y, hy, fun j hj => ⟨hyi j hj, hn j, le_rfl⟩, hyf⟩
  have hne : z ≠ 0 := fun h => hzf (fun j => ⟨0, by simp [h]⟩)
  obtain ⟨w, hw, hw₁, hwz, p, hp, hp'⟩ :=
    short_direction hb he I ho hy hyi hyf hz (fun j hj => (hzi j hj).2.1) hne
  refine ⟨w, hw, hw₁, ?_, ?_⟩
  · intro j hj
    exact (hwz j hj).imp_right fun h => ⟨h.1, h.2.trans_le (hzi j hj).2.2⟩
  intro hwi
  have hsub : ∀ j, I j → 0 ≤ w j ∧ w j ≤ z j := by
    intro j hj
    rcases hwz j hj with h | ⟨h, ht⟩
    · rw [h]
      exact ⟨le_rfl, (hzi j hj).2.1⟩
    obtain ⟨t, he'⟩ := (hzi j hj).1
    rw [he'] at ht
    have ht' : 0 < t := by exact_mod_cast ht
    rw [h, he']
    exact ⟨zero_le_one, by exact_mod_cast (show (1 : ℤ) ≤ t by omega)⟩
  have hP : P (z - w) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hz i, hw i, sub_self]
    · intro j hj
      obtain ⟨⟨a, ha⟩, _, hle⟩ := hzi j hj
      obtain ⟨b, hb'⟩ := hwi j
      exact ⟨⟨a - b, by rw [Pi.sub_apply, ha, hb', Int.cast_sub]⟩, sub_nonneg.mpr (hsub j hj).2,
        (sub_le_self _ (hsub j hj).1).trans hle⟩
    · intro hall
      apply hzf
      intro j
      obtain ⟨a, ha⟩ := hall j
      obtain ⟨b, hb'⟩ := hwi j
      refine ⟨a + b, ?_⟩
      rw [Int.cast_add, ← ha, ← hb', Pi.sub_apply, sub_add_cancel]
  apply (not_lt_of_ge (hmin _ hP))
  unfold mass
  apply Finset.sum_lt_sum
  · intro j hj
    exact Int.toNat_le_toNat (Int.floor_mono (sub_le_self _ (hsub j (Finset.mem_filter.mp hj).2).1))
  · refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, ?_⟩
    have ht := (hsub p hp).2
    rw [hp'] at ht
    have hfloor : 1 ≤ ⌊z p⌋ := Int.le_floor.mpr (by simpa using ht)
    rw [Pi.sub_apply, hp', Int.floor_sub_one]
    omega

lemma bimodular_bound (hb : ∀ g, |minor A g| ≤ (2 : ℤ)) (he : minor A e ≠ 0)
    (hyi : ∀ j, j ∉ Set.range e → ∃ t : ℤ, y j = t) (hn : ∀ j, 0 ≤ y j)
    (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0)
    (hi : ∀ w : Fin n → ℤ, (∀ i, ∑ j, A i j * w j = 0) →
      (∀ j, 0 ≤ w j ∧ w j ≤ ⌈y j⌉) → w = 0) : ∀ j, y j ≤ 1 := by
  classical
  intro p
  by_cases hwhole : ∀ j, ∃ t : ℤ, y j = t
  · choose u hu using hwhole
    have h0 : u = 0 := by
      apply hi
      · intro i
        have h := hy i
        simp only [hu] at h
        exact_mod_cast h
      · intro j
        have h := hn j
        rw [hu] at h
        rw [hu, Int.ceil_intCast]
        exact ⟨by exact_mod_cast h, le_rfl⟩
    simp [hu, h0]
  let I := fun j => ∃ t : ℤ, y j = t
  have hd := det_two hb he hy hyi hwhole
  obtain ⟨w, hw, hw₁, hwi, hwf⟩ :=
    fractional_step hb he I hyi hy hn (fun _ h => h) hwhole
  have hio : ∀ j, j ∉ Set.range e → ∃ t : ℤ, w j = t := by
    intro j hj
    rcases hwi j (hyi _ hj) with h | ⟨h, _⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  choose u hu using same_fraction he hd hy hw hyi hio hwhole hwf
  have h0 : u = 0 := by
    apply hi
    · intro i
      have h : ∑ j, (A i j : ℝ) * (u j : ℝ) = 0 := by
        simp only [← hu, mul_sub, Finset.sum_sub_distrib, hy i, hw i, sub_self]
      exact_mod_cast h
    · intro j
      have h := hu j
      have hle := abs_le.mp (hw₁ j)
      have hlow : (-1 : ℝ) < u j := by
        by_cases hj : y j = 0
        · have hw0 := (hwi j ⟨0, by simp [hj]⟩).resolve_right (fun h' => h'.2.ne hj.symm)
          rw [← h, hj, hw0]
          norm_num
        · have hh := lt_of_le_of_ne (hn j) (Ne.symm hj)
          linarith only [hh, hle.2, h]
      have hupp : (u j : ℝ) < (⌈y j⌉ : ℝ) + 1 := by
        rcases (Int.le_ceil (y j)).eq_or_lt with hh | hh
        · have hnn : 0 ≤ w j := by
            rcases hwi j ⟨_, hh⟩ with ht | ⟨ht, _⟩ <;> simp [ht]
          linarith only [hh, hnn, h]
        · linarith only [hh, hle.1, h]
      have hl : -1 < u j := by exact_mod_cast hlow
      have hr : u j < ⌈y j⌉ + 1 := by exact_mod_cast hupp
      omega
  have h := hu p
  rw [h0, Pi.zero_apply, Int.cast_zero] at h
  exact (sub_eq_zero.mp h).trans_le ((le_abs_self _).trans (hw₁ p))

end Bimodular

-- Use the two finite tests to exclude any positive rounded-box obstruction.
lemma exclude_box (h₁ : H1) (h₂ : H2) {m n D : ℕ} (hm : 3 ≤ m) (hD : 2 ≤ D)
    {A : Matrix (Fin m) (Fin n) ℤ} (hb : ∀ g, |minor A g| ≤ (D : ℤ))
    (hr : ∃ e, minor A e ≠ 0) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hk : ∀ i, ∑ j, (A i j : ℝ) * x j = 0)
    (hi : ∀ w : Fin n → ℤ, (∀ i, ∑ j, A i j * w j = 0) →
      (∀ j, 0 ≤ w j ∧ w j ≤ ⌈x j⌉) → w = 0) :
    ∀ j, x j ≤ (D : ℝ) - 1 := by
  intro j
  by_contra! h
  obtain ⟨y, e, he, hint, hfar, hy, hyk, hyi, hyu⟩ := box_basis hD j h hr hx hk hi
  have hD₃ : 3 ≤ D := by
    by_contra! hsmall
    have heq : D = 2 := by omega
    subst D
    obtain ⟨p, hp⟩ := hfar
    have hp' := bimodular_bound hb he hint (fun l => (hy l).1) hyk hyi p
    norm_num at hp
    linarith only [hp, hp']
  obtain ⟨k, d, X, u, hd, hdD, hu, hX, hinj, hdet, hh, hu_far, ⟨L, hL⟩, hiso⟩ :=
    tableau_obstruction hb hD he hint hfar hy hyk hyi hyu
  have hpos : ∀ j, 0 < u j := fun j => (hu j).1
  have hnon : ∀ i, 0 ≤ X.mulVec u i := fun i => (hh i).1
  have hmass := mass_lower hdD hpos hX hu_far
  have hmod : ∃ i, ¬ (d : ℤ) ∣ X.mulVec u i := by
    by_contra! hfull
    have hu0 := hiso u (fun j => ⟨(hpos j).le, le_rfl⟩)
      (fun i => ⟨hfull i, hnon i, lt_add_of_pos_right _ (by omega)⟩)
    simp [hu0] at hmass
    omega
  have hd2 : 2 ≤ d := by
    by_contra! hd1
    obtain ⟨i, hi'⟩ := hmod
    exact hi' (by simp [show d = 1 by omega])
  have hblock := blocked_prefix hd hpos hnon L hL hiso
  have hblock' := hblock
  obtain ⟨a, ha, ha', hp, hs⟩ := hblock'
  have hmix := wide_or_two hmass hnon ha ha' hp hs
  have hmix' := hmix
  obtain ⟨r, q, hn, _⟩ := hmix'
  have hk2 := two_columns hpos hnon r q hn
  have hkD := distinct_bound hX hinj
  by_cases high : ∃ j, u j = D
  · obtain ⟨v, hv, hvb, hvr⟩ :=
      h₁ m k d D X u hm hD₃ hk2 hkD hd2 hdD hinj hX hdet hu hmass hh hmod high hmix hblock
    exact hv (hiso v hvb hvr)
  · have hlt : ∀ j, 0 < u j ∧ u j < D :=
      fun j => ⟨hpos j, lt_of_le_of_ne (hu j).2 (fun hj => high ⟨j, hj⟩)⟩
    obtain ⟨v, hv, hvb, hvr⟩ :=
      h₂ m k d D X u hm hD₃ hk2 hkD hd2 hdD hinj hX hdet hlt hmass hh hmod
        (hu_far.resolve_left high) hmix hblock
    exact hv (hiso v hvb hvr)

theorem main : H1 → H2 → type_of% @OMA.S_g_ip_proximity_delta_minus_1.main := by
  classical
  intro h₁ h₂ m n A Δ hm hΔ _hr _hg hb attain b c xs hx ho hex
  let S : Finset (Fin n) := Finset.univ.filter (fun j => xs j = 0)
  let mass : (Fin n → ℤ) → ℕ := fun z => ∑ j ∈ S, (z j).toNat
  obtain ⟨z, hz, hmin⟩ := least_weight _ mass hex
  refine ⟨z, hz.1, hz.2, ?_⟩
  let y : Fin n → ℝ := fun j => (z j : ℝ) - xs j
  have xf : xs ∈ feasible A b := hx.1
  have hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0 := by
    intro i
    simp only [y, mul_sub, Finset.sum_sub_distrib]
    rw [hz.1.1 i, xf.1 i, sub_self]
  have isolated : ∀ w : Fin n → ℤ, (∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0) →
      (∀ j, ⌊min 0 (y j)⌋ ≤ w j ∧ w j ≤ ⌈max 0 (y j)⌉) → w = 0 := by
    intro w hw hbox
    have bounds : ∀ j, w j ≤ z j ∧ (xs j = 0 → 0 ≤ w j) :=
      fun j => box_bounds (xf.2 j) (hz.1.2 j) (hbox j)
    have hle : ∀ j, w j ≤ z j := fun j => (bounds j).1
    have hn : ∀ j, xs j = 0 → 0 ≤ (w j : ℝ) := by
      intro j hj
      exact_mod_cast (bounds j).2 hj
    obtain ⟨hc, rigid⟩ := vertex_direction (v := fun j => (w j : ℝ)) hx ho hw hn
    have hd := delete_optimal (z := z) (w := w) hz.1 hz.2 hw hle hc
    have hmass := hmin (fun j => z j - w j) hd
    have vanish := mass_rigid S z w hle
      (fun j hj => (bounds j).2 (Finset.mem_filter.mp hj).2) hmass
    have hv : (fun j => (w j : ℝ)) = 0 := by
      apply rigid
      intro j hj
      rw [vanish j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), Int.cast_zero]
    funext j
    have hj : (w j : ℝ) = 0 := congrFun hv j
    exact_mod_cast hj
  obtain ⟨P, hP, hp, hi⟩ := reflect_box y hy isolated
  have hbound : ∀ e, |minor P e| ≤ (Δ : ℤ) := fun e => (hP e).trans_le (hb e)
  have hr : ∃ e, minor P e ≠ 0 := by
    obtain ⟨e, he⟩ := attain
    refine ⟨e, ?_⟩
    have ht := (hP e).trans he
    intro hzero
    rw [hzero, abs_zero] at ht
    omega
  have hnear := exclude_box h₁ h₂ hm hΔ hbound hr (fun j => |y j|) (fun _ => abs_nonneg _) hp hi
  intro j
  rw [abs_sub_comm]
  exact hnear j

end OMA.R_g_ip_proximity_delta_minus_1_R3
