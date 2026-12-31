import OMAReductions.R_injective_lefschetz_polytope_intersection_algebras_R1_H3_R1

-- Step injective-lefschetz-polytope-intersection-algebras.R1.H3.R1.H1
-- Credit: @PythonProgrammer77
-- Elementary inductive proof of strict degree-1 Hodge-Riemann signature (1, m - 1)
-- for the mixed-volume Gram matrix of any spanning pairwise-independent ray family.

open Finset Matrix
open scoped BigOperators Classical InnerProductSpace

namespace LefschetzH1Proof

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Part 1: Gram volume and base-times-height identities -/

noncomputable def gramVol {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (w : α → E n) : ℝ :=
  Real.sqrt (Matrix.gram ℝ w).det

private lemma gramVol_nonneg {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (w : α → E n) :
    0 ≤ gramVol w :=
  Real.sqrt_nonneg _

private lemma gram_det_nonneg {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (w : α → E n) :
    0 ≤ (Matrix.gram ℝ w).det :=
  (Matrix.posSemidef_gram ℝ w).det_nonneg

private lemma gramVol_pos_iff {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (w : α → E n) :
    0 < gramVol w ↔ LinearIndependent ℝ w := by
  unfold gramVol
  rw [Real.sqrt_pos, ← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)]
  exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (gram_det_nonneg w) h.symm⟩

private lemma gramVol_eq_zero_of_not_linearIndependent {n : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] {w : α → E n} (h : ¬ LinearIndependent ℝ w) : gramVol w = 0 := by
  unfold gramVol
  have h0 : (Matrix.gram ℝ w).det = 0 :=
    by_contra fun hne => h (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hne)
  rw [h0, Real.sqrt_zero]

private lemma gramVol_comp_equiv {n : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (w : β → E n) (e : α ≃ β) :
    gramVol (w ∘ e) = gramVol w := by
  unfold gramVol
  congr 1
  have hsub : Matrix.gram ℝ (w ∘ e) = (Matrix.gram ℝ w).submatrix e e := rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]

private lemma gramVol_comp_isometry {n m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → E n) (Φ : E n →ₗᵢ[ℝ] E m) : gramVol (Φ ∘ w) = gramVol w := by
  unfold gramVol
  congr 1
  congr 1
  ext i j
  simp [Matrix.gram_apply, Φ.inner_map_map]

private lemma gramVol_smul {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (s : α → ℝ) (w : α → E n) :
    gramVol (fun i => s i • w i) = (∏ i, |s i|) * gramVol w := by
  unfold gramVol
  have hmat : Matrix.gram ℝ (fun i => s i • w i) =
      Matrix.diagonal s * Matrix.gram ℝ w * Matrix.diagonal s := by
    ext i j
    simp [Matrix.gram_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      inner_smul_left, inner_smul_right, mul_comm, mul_left_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    mul_comm (∏ i, s i), mul_assoc, ← sq, Real.sqrt_mul (gram_det_nonneg w),
    Real.sqrt_sq_eq_abs, Finset.abs_prod, mul_comm]

private lemma gramVol_append_eq_mul_norm {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → E n) (u : E n) :
    let W := Submodule.span ℝ (Set.range w)
    gramVol (Sum.elim w (fun _ : Fin 1 => u)) =
      gramVol w * ‖u - W.starProjection u‖ := by
  intro W
  by_cases hli : LinearIndependent ℝ w
  · set p : E n := W.starProjection u
    set h : E n := u - p
    have hp_mem : p ∈ W := W.starProjection_apply_mem u
    have hh_orth : ∀ a : α, inner ℝ (w a) h = 0 := fun a => by
      rw [real_inner_comm]
      exact W.starProjection_inner_eq_zero u (w a) (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨c, hc⟩ : ∃ c : α → ℝ, ∑ a, c a • w a = p :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp_mem
    let L : Matrix (α ⊕ Fin 1) (α ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks 1 0 (Matrix.of fun _ a => -c a) 1
    have hLdet : L.det = 1 := by
      dsimp [L]
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have hconj : L * Matrix.gram ℝ (Sum.elim w (fun _ : Fin 1 => u)) * Lᵀ =
        Matrix.fromBlocks (Matrix.gram ℝ w) 0 0 (Matrix.of fun _ _ => ‖h‖ ^ 2) := by
      have hG : Matrix.gram ℝ (Sum.elim w (fun _ : Fin 1 => u)) =
          Matrix.fromBlocks (Matrix.gram ℝ w)
            (Matrix.of fun a _ => inner ℝ (w a) u)
            (Matrix.of fun _ a => inner ℝ u (w a))
            (Matrix.of fun _ _ => inner ℝ u u) := by
        ext i j
        cases i <;> cases j <;> simp [Matrix.gram_apply]
      have hLt : Lᵀ = Matrix.fromBlocks 1 (Matrix.of fun a _ => -c a) 0 1 := by
        ext i j
        cases i <;> cases j <;> simp [L, Matrix.one_apply, eq_comm]
      rw [hG, hLt]
      dsimp only [L]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      congr 1
      · simp
      · ext a j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_mul, Matrix.mul_one,
          Matrix.zero_mul, Matrix.mul_zero, Matrix.of_apply, Matrix.zero_apply,
          add_zero, zero_add]
        have hsum_neg : (∑ x : α, Matrix.gram ℝ w a x * -c x) =
            -(∑ b : α, c b * inner ℝ (w a) (w b)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun b _ => by simp [Matrix.gram_apply]; ring
        have h1 : inner ℝ (w a) (u - ∑ b : α, c b • w b) =
            inner ℝ (w a) u - ∑ b : α, c b * inner ℝ (w a) (w b) := by
          rw [inner_sub_right, inner_sum]
          simp only [inner_smul_right]
        rw [hsum_neg, add_comm, ← sub_eq_add_neg, ← h1, hc]
        exact hh_orth a
      · ext j a
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_mul, Matrix.mul_one,
          Matrix.zero_mul, Matrix.mul_zero, Matrix.of_apply, Matrix.zero_apply,
          add_zero, zero_add]
        have hsum_neg : (∑ x : α, -c x * Matrix.gram ℝ w x a) =
            -(∑ b : α, c b * inner ℝ (w b) (w a)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun b _ => by simp [Matrix.gram_apply]
        have h1 : inner ℝ (u - ∑ b : α, c b • w b) (w a) =
            inner ℝ u (w a) - ∑ b : α, c b * inner ℝ (w b) (w a) := by
          rw [inner_sub_left, sum_inner]
          simp only [inner_smul_left, RCLike.conj_to_real]
        rw [hsum_neg, add_comm, ← sub_eq_add_neg, ← h1, hc, real_inner_comm]
        exact hh_orth a
      · ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_mul, Matrix.mul_one,
          Matrix.zero_mul, Matrix.mul_zero, Matrix.of_apply, add_zero, zero_add]
        have hdot : inner ℝ h h = ‖h‖ ^ 2 := real_inner_self_eq_norm_sq h
        rw [← hdot]
        have hhh : inner ℝ h h = inner ℝ u u - 2 * inner ℝ p u + inner ℝ p p := by
          dsimp [h]
          rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm u p]
          ring
        have hpu : inner ℝ p u = ∑ b : α, c b * inner ℝ (w b) u := by
          rw [← hc, sum_inner]
          simp only [inner_smul_left, RCLike.conj_to_real]
        have hpp : inner ℝ p p = ∑ a : α, ∑ b : α, c a * inner ℝ (w a) (w b) * c b := by
          rw [← hc, sum_inner]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [inner_smul_left, RCLike.conj_to_real, inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [inner_smul_right]
          ring
        have hsum1 : ∑ x : α, (∑ y : α, -c y * Matrix.gram ℝ w y x + inner ℝ u (w x)) * -c x =
            (∑ a : α, ∑ b : α, c a * inner ℝ (w a) (w b) * c b) - ∑ b : α, c b * inner ℝ (w b) u := by
          simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Matrix.gram_apply]
          rw [Finset.sum_comm]
          have hA : ∑ y : α, ∑ x : α, -c y * inner ℝ (w y) (w x) * -c x =
              ∑ a : α, ∑ b : α, c a * inner ℝ (w a) (w b) * c b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          have hB : ∑ x : α, inner ℝ u (w x) * -c x = -∑ b : α, c b * inner ℝ (w b) u := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b _ => by rw [real_inner_comm]; ring
          rw [hA, hB, sub_eq_add_neg]
        have hsum2 : ∑ x : α, -c x * inner ℝ (w x) u = -∑ b : α, c b * inner ℝ (w b) u := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hsum1, hsum2, hhh, hpu, hpp]
        ring
    have hdet : (Matrix.gram ℝ (Sum.elim w (fun _ : Fin 1 => u))).det =
        (Matrix.gram ℝ w).det * ‖h‖ ^ 2 := by
      have h1 := congr_arg Matrix.det hconj
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLdet, one_mul, mul_one,
        Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one] at h1
      simpa using h1
    unfold gramVol
    rw [hdet, Real.sqrt_mul (gram_det_nonneg w), Real.sqrt_sq (norm_nonneg h)]
  · have hli' : ¬ LinearIndependent ℝ (Sum.elim w (fun _ : Fin 1 => u)) := by
      intro h'
      exact hli (h'.comp Sum.inl Sum.inl_injective)
    rw [gramVol_eq_zero_of_not_linearIndependent hli,
      gramVol_eq_zero_of_not_linearIndependent hli', zero_mul]

private lemma gramVol_cons_proj {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (vp : E n) (hvp : vp ≠ 0) (w : β → E n) :
    let Wp := (Submodule.span ℝ ({vp} : Set (E n)))ᗮ
    gramVol (Sum.elim (fun _ : Fin 1 => vp) w) =
      ‖vp‖ * gramVol (fun j : β => Wp.starProjection (w j)) := by
  intro Wp
  set t : β → ℝ := fun j => inner ℝ (w j) vp / ‖vp‖ ^ 2
  have hvp_sq : ‖vp‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hvp)
  have hproj : ∀ j : β, Wp.starProjection (w j) = w j - t j • vp := by
    intro j
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      dsimp [t]
      rw [real_inner_comm (w j) vp]
      field_simp [hvp_sq]
      ring
    · rw [sub_sub_cancel]
      have hmem : t j • vp ∈ Submodule.span ℝ ({vp} : Set (E n)) :=
        Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact Submodule.le_orthogonal_orthogonal _ hmem
  let L : Matrix (Fin 1 ⊕ β) (Fin 1 ⊕ β) ℝ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun j _ => -t j) 1
  have hLdet : L.det = 1 := by
    dsimp [L]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hconj : L * Matrix.gram ℝ (Sum.elim (fun _ : Fin 1 => vp) w) * Lᵀ =
      Matrix.fromBlocks (Matrix.of fun _ _ => ‖vp‖ ^ 2) 0 0
        (Matrix.gram ℝ (fun j : β => Wp.starProjection (w j))) := by
    have hG : Matrix.gram ℝ (Sum.elim (fun _ : Fin 1 => vp) w) =
        Matrix.fromBlocks (Matrix.of fun _ _ => inner ℝ vp vp)
          (Matrix.of fun _ j => inner ℝ vp (w j))
          (Matrix.of fun i _ => inner ℝ (w i) vp)
          (Matrix.gram ℝ w) := by
      ext i j
      cases i <;> cases j <;> simp [Matrix.gram_apply]
    have hLt : Lᵀ = Matrix.fromBlocks 1 (Matrix.of fun _ j => -t j) 0 1 := by
      ext i j
      cases i <;> cases j <;> simp [L, Matrix.one_apply, eq_comm]
    rw [hG, hLt]
    dsimp only [L]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · ext i j
      simp [real_inner_self_eq_norm_sq]
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Matrix.mul_zero, Matrix.of_apply, Matrix.zero_apply,
        add_zero, zero_add, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        real_inner_self_eq_norm_sq]
      dsimp [t]
      rw [real_inner_comm (w j) vp]
      field_simp [hvp_sq]
      ring
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Matrix.mul_zero, Matrix.of_apply, Matrix.zero_apply,
        add_zero, zero_add, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        real_inner_self_eq_norm_sq]
      dsimp [t]
      field_simp [hvp_sq]
      ring
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Matrix.mul_zero, Matrix.of_apply, Matrix.gram_apply,
        add_zero, zero_add, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [hproj i, hproj j, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq]
      simp only [RCLike.conj_to_real]
      dsimp [t]
      rw [real_inner_comm (w j) vp]
      field_simp [hvp_sq]
      ring
  have hdet : (Matrix.gram ℝ (Sum.elim (fun _ : Fin 1 => vp) w)).det =
      ‖vp‖ ^ 2 * (Matrix.gram ℝ (fun j : β => Wp.starProjection (w j))).det := by
    have h1 := congr_arg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLdet, one_mul, mul_one,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one] at h1
    simpa using h1
  unfold gramVol
  rw [hdet, Real.sqrt_mul (sq_nonneg ‖vp‖), Real.sqrt_sq (norm_nonneg vp)]

private lemma gramVol_pair_two (u v : E 2) :
    gramVol (fun k : Fin 2 => if k = 0 then u else v) = |u 0 * v 1 - u 1 * v 0| := by
  unfold gramVol
  have hdet : (Matrix.gram ℝ (fun k : Fin 2 => if k = 0 then u else v)).det =
      (u 0 * v 1 - u 1 * v 0) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    ring
  rw [hdet, Real.sqrt_sq_eq_abs]

/-! ### Part 2: Exact tridiagonal inverse and signature (1, m - 1) in dimension 2 -/

private def nextIdx (m : ℕ) (hm : 0 < m) (k : Fin m) : Fin m :=
  ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩

private def prevIdx (m : ℕ) (hm : 0 < m) (k : Fin m) : Fin m :=
  ⟨(k.val + m - 1) % m, Nat.mod_lt _ hm⟩

private lemma prevIdx_nextIdx (m : ℕ) (hm : 0 < m) (k : Fin m) :
    prevIdx m hm (nextIdx m hm k) = k := by
  ext
  simp only [prevIdx, nextIdx]
  by_cases h : k.val + 1 < m
  · rw [Nat.mod_eq_of_lt h, show k.val + 1 + m - 1 = k.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
  · have hk : k.val = m - 1 := by omega
    rw [show k.val + 1 = m by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), hk]

private lemma nextIdx_prevIdx (m : ℕ) (hm : 0 < m) (k : Fin m) :
    nextIdx m hm (prevIdx m hm k) = k := by
  ext
  simp only [prevIdx, nextIdx]
  by_cases h : k.val = 0
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
      show m - 1 + 1 = m by omega, Nat.mod_self]
  · rw [show k.val + m - 1 = (k.val - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : k.val - 1 < m), show k.val - 1 + 1 = k.val by omega,
      Nat.mod_eq_of_lt k.2]

private def nextEquiv (m : ℕ) (hm : 0 < m) : Fin m ≃ Fin m where
  toFun := nextIdx m hm
  invFun := prevIdx m hm
  left_inv := prevIdx_nextIdx m hm
  right_inv := nextIdx_prevIdx m hm

private lemma sin_three_point {α t₀ d₁ d₂ : ℝ} (hs1 : Real.sin d₁ ≠ 0) (hs2 : Real.sin d₂ ≠ 0) :
    Real.sin (t₀ + d₁ - α) / Real.sin d₁ + Real.sin (t₀ - d₂ - α) / Real.sin d₂ -
      (Real.cos d₁ / Real.sin d₁ + Real.cos d₂ / Real.sin d₂) * Real.sin (t₀ - α) = 0 := by
  have h1 : Real.sin (t₀ + d₁ - α) =
      Real.sin (t₀ - α) * Real.cos d₁ + Real.cos (t₀ - α) * Real.sin d₁ := by
    rw [show t₀ + d₁ - α = (t₀ - α) + d₁ by ring, Real.sin_add]
  have h2 : Real.sin (t₀ - d₂ - α) =
      Real.sin (t₀ - α) * Real.cos d₂ - Real.cos (t₀ - α) * Real.sin d₂ := by
    rw [show t₀ - d₂ - α = (t₀ - α) - d₂ by ring, Real.sin_sub]
  rw [h1, h2]
  field_simp [hs1, hs2]
  ring

private noncomputable def circleGap {m : ℕ} (hm : 2 ≤ m) (φ : Fin m → ℝ) (k : Fin m) : ℝ :=
  if h : k.val + 1 < m then φ ⟨k.val + 1, h⟩ - φ k
  else φ ⟨0, by omega⟩ + Real.pi - φ k

private lemma circleGap_pos {m : ℕ} (hm : 2 ≤ m) {φ : Fin m → ℝ}
    (h0 : 0 ≤ φ ⟨0, by omega⟩) (hmono : StrictMono φ)
    (hlt : φ ⟨m - 1, by omega⟩ < Real.pi) (k : Fin m) :
    0 < circleGap hm φ k ∧ circleGap hm φ k < Real.pi := by
  unfold circleGap
  split_ifs with h
  · have h1 : φ k < φ ⟨k.val + 1, h⟩ := hmono (by simp [Fin.lt_def])
    have h2 : φ ⟨0, by omega⟩ ≤ φ k := hmono.monotone (show (⟨0, by omega⟩ : Fin m) ≤ k from Nat.zero_le k.val)
    have h3 : φ ⟨k.val + 1, h⟩ ≤ φ ⟨m - 1, by omega⟩ :=
      hmono.monotone (by simp [Fin.le_def]; omega)
    constructor <;> linarith
  · have hk : k = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hφk : φ k = φ ⟨m - 1, by omega⟩ := congr_arg φ hk
    rw [hφk]
    have h1 : φ ⟨0, by omega⟩ < φ ⟨m - 1, by omega⟩ :=
      hmono (by simp only [Fin.lt_def]; omega)
    constructor <;> linarith

private lemma circleGap_sum {m : ℕ} (hm : 2 ≤ m) (φ : Fin m → ℝ) :
    ∑ k : Fin m, circleGap hm φ k = Real.pi := by
  have hsum : ∀ r : ℕ, (hr : r < m) →
      ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r), circleGap hm φ k =
        φ ⟨r, hr⟩ - φ ⟨0, by omega⟩ := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hemp : Finset.univ.filter (fun k : Fin m => k.val < 0) = ∅ := by
        ext k; simp
      rw [hemp, Finset.sum_empty, sub_self]
    | succ r ih =>
      intro hr
      let last : Fin m := ⟨r, by omega⟩
      have hsplit : Finset.univ.filter (fun k : Fin m => k.val < r + 1) =
          insert last (Finset.univ.filter (fun k : Fin m => k.val < r)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, last]
        omega
      have hnot : last ∉ Finset.univ.filter (fun k : Fin m => k.val < r) := by
        simp [last]
      rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
      have hgap : circleGap hm φ last = φ ⟨r + 1, hr⟩ - φ last := by
        unfold circleGap
        rw [dif_pos hr]
      rw [hgap]
      ring
  let top : Fin m := ⟨m - 1, by omega⟩
  have hfull : (Finset.univ : Finset (Fin m)) =
      insert top (Finset.univ.filter (fun k : Fin m => k.val < m - 1)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
    change k.val = m - 1 ∨ k.val < m - 1
    have hk := k.2
    omega
  have hnot : top ∉ Finset.univ.filter (fun k : Fin m => k.val < m - 1) := by
    simp [top]
  rw [hfull, Finset.sum_insert hnot, hsum (m - 1) (by omega)]
  have htop : circleGap hm φ top = φ ⟨0, by omega⟩ + Real.pi - φ top := by
    unfold circleGap
    rw [dif_neg (by dsimp [top]; omega)]
  rw [htop]
  ring

private noncomputable def circleQuad {m : ℕ} (hm : 0 < m) (δ y : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m,
    ((y k ^ 2 + y (nextIdx m hm k) ^ 2) * Real.cos (δ k) -
      2 * y k * y (nextIdx m hm k)) / Real.sin (δ k)

private lemma circleGap_of_lt {m : ℕ} (hm : 2 ≤ m) (φ : Fin m → ℝ) (k : Fin m) (hk : k.val + 1 < m) :
    circleGap hm φ k = φ (nextIdx m (by omega) k) - φ k := by
  unfold circleGap
  rw [dif_pos hk]
  congr 1
  exact congr_arg φ (Fin.ext (by simp [nextIdx, Nat.mod_eq_of_lt hk]))

private lemma circleGap_of_last {m : ℕ} (hm : 2 ≤ m) (φ : Fin m → ℝ) (k : Fin m) (hk : k.val + 1 = m) :
    circleGap hm φ k = φ (nextIdx m (by omega) k) + Real.pi - φ k := by
  unfold circleGap
  rw [dif_neg (by omega)]
  have hnext : nextIdx m (by omega) k = ⟨0, by omega⟩ :=
    Fin.ext (by simp [nextIdx, hk])
  rw [hnext]

private lemma circle_inv_entry {m : ℕ} (hm : 2 ≤ m) {φ : Fin m → ℝ}
    (h0 : 0 ≤ φ ⟨0, by omega⟩) (hmono : StrictMono φ)
    (hlt : φ ⟨m - 1, by omega⟩ < Real.pi) (k r : Fin m) :
    let hm0 : 0 < m := by omega
    let δ := circleGap hm φ
    let g := fun j : Fin m => Real.sin |φ j - φ r|
    let kp := nextIdx m hm0 k
    let km := prevIdx m hm0 k
    g kp / Real.sin (δ k) + g km / Real.sin (δ km) -
      (Real.cos (δ k) / Real.sin (δ k) + Real.cos (δ km) / Real.sin (δ km)) * g k =
      if r = k then 2 else 0 := by
  intro hm0 δ g kp km
  have hdk := circleGap_pos hm h0 hmono hlt k
  have hdkm := circleGap_pos hm h0 hmono hlt km
  have hsk : Real.sin (δ k) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hdk.1 hdk.2).ne'
  have hskm : Real.sin (δ km) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hdkm.1 hdkm.2).ne'
  have hkp_gap : Real.sin |φ kp - φ k| = Real.sin (δ k) := by
    by_cases hk : k.val + 1 < m
    · have hδ : δ k = φ kp - φ k := circleGap_of_lt hm φ k hk
      rw [abs_of_pos (by linarith [hdk.1]), hδ]
    · have hk1 : k.val + 1 = m := by omega
      have hδ : δ k = φ kp + Real.pi - φ k := circleGap_of_last hm φ k hk1
      have hneg : φ kp - φ k < 0 := by linarith [hdk.2]
      rw [abs_of_neg hneg, show -(φ kp - φ k) = Real.pi - δ k by linarith, Real.sin_pi_sub]
  have hkm_gap : Real.sin |φ km - φ k| = Real.sin (δ km) := by
    have hnext : nextIdx m hm0 km = k := nextIdx_prevIdx m hm0 k
    by_cases hkm' : km.val + 1 < m
    · have hδ : δ km = φ k - φ km := by
        simpa [hnext] using circleGap_of_lt hm φ km hkm'
      rw [abs_of_neg (by linarith [hdkm.1]), show -(φ km - φ k) = δ km by linarith]
    · have hkm1 : km.val + 1 = m := by omega
      have hδ : δ km = φ k + Real.pi - φ km := by
        simpa [hnext] using circleGap_of_last hm φ km hkm1
      have hpos : 0 < φ km - φ k := by linarith [hdkm.2]
      rw [abs_of_pos hpos, show φ km - φ k = Real.pi - δ km by linarith, Real.sin_pi_sub]
  by_cases hrk : r = k
  · subst hrk
    rw [if_pos rfl]
    dsimp [g]
    rw [sub_self, abs_zero, Real.sin_zero, mul_zero, sub_zero, hkp_gap, hkm_gap,
      div_self hsk, div_self hskm]
    norm_num
  · rw [if_neg hrk]
    dsimp [g]
    have hnext_km : nextIdx m hm0 km = k := nextIdx_prevIdx m hm0 k
    by_cases hk0 : k.val = 0
    · have hk_lt : k.val + 1 < m := by omega
      have hkp_val : kp.val = 1 := by simp [kp, nextIdx, hk0, Nat.mod_eq_of_lt (by omega : 1 < m)]
      have hkm_val : km.val = m - 1 := by
        simp [km, prevIdx, hk0, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      have hd1 : δ k = φ kp - φ k := circleGap_of_lt hm φ k hk_lt
      have hd2 : δ km = φ k + Real.pi - φ km := by
        simpa [hnext_km] using circleGap_of_last hm φ km (by omega)
      have hr_ge : 1 ≤ r.val := by
        have : r.val ≠ 0 := fun h => hrk (Fin.ext (h.trans hk0.symm))
        omega
      have hφk_le : φ k ≤ φ r := hmono.monotone (show k.val ≤ r.val by omega)
      have hφkp_le : φ kp ≤ φ r := hmono.monotone (show kp.val ≤ r.val by omega)
      have hφr_le : φ r ≤ φ km := hmono.monotone (show r.val ≤ km.val by omega)
      have hg0 : Real.sin |φ k - φ r| = -Real.sin (φ k - φ r) := by
        rw [abs_of_nonpos (by linarith), Real.sin_neg]
      have hgp : Real.sin |φ kp - φ r| = -Real.sin (φ k + δ k - φ r) := by
        rw [abs_of_nonpos (by linarith), Real.sin_neg, show φ kp = φ k + δ k by linarith]
      have hgm : Real.sin |φ km - φ r| = -Real.sin (φ k - δ km - φ r) := by
        rw [abs_of_nonneg (by linarith),
          show φ km - φ r = (φ k - δ km - φ r) + Real.pi by linarith, Real.sin_add_pi]
      rw [hg0, hgp, hgm]
      have h3 := sin_three_point (α := φ r) (t₀ := φ k) hsk hskm
      linear_combination -h3
    · by_cases hkl : k.val + 1 = m
      · have hkp_val : kp.val = 0 := by simp [kp, nextIdx, hkl]
        have hkm_val : km.val = m - 2 := by
          simp only [km, prevIdx]
          rw [show k.val + m - 1 = (m - 2) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hd1 : δ k = φ kp + Real.pi - φ k := circleGap_of_last hm φ k hkl
        have hd2 : δ km = φ k - φ km := by
          simpa [hnext_km] using circleGap_of_lt hm φ km (by omega)
        have hr_le : r.val ≤ m - 2 := by
          have : r.val ≠ m - 1 := fun h => hrk (Fin.ext (by omega))
          omega
        have hφr_le_km : φ r ≤ φ km := hmono.monotone (show r.val ≤ km.val by omega)
        have hφr_le_k : φ r ≤ φ k := hmono.monotone (show r.val ≤ k.val by omega)
        have hφkp_le_r : φ kp ≤ φ r := hmono.monotone (show kp.val ≤ r.val by omega)
        have hg0 : Real.sin |φ k - φ r| = Real.sin (φ k - φ r) := by rw [abs_of_nonneg (by linarith)]
        have hgm : Real.sin |φ km - φ r| = Real.sin (φ k - δ km - φ r) := by
          rw [abs_of_nonneg (by linarith), show φ km = φ k - δ km by linarith]
        have hgp : Real.sin |φ kp - φ r| = Real.sin (φ k + δ k - φ r) := by
          rw [abs_of_nonpos (by linarith),
            show -(φ kp - φ r) = Real.pi - (φ k + δ k - φ r) by linarith, Real.sin_pi_sub]
        rw [hg0, hgp, hgm]
        exact sin_three_point (α := φ r) (t₀ := φ k) hsk hskm
      · have hk_lt : k.val + 1 < m := by omega
        have hkp_val : kp.val = k.val + 1 := by simp [kp, nextIdx, Nat.mod_eq_of_lt hk_lt]
        have hkm_val : km.val = k.val - 1 := by
          simp only [km, prevIdx]
          rw [show k.val + m - 1 = (k.val - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hd1 : δ k = φ kp - φ k := circleGap_of_lt hm φ k hk_lt
        have hd2 : δ km = φ k - φ km := by
          simpa [hnext_km] using circleGap_of_lt hm φ km (by omega)
        have hrl_or : r.val ≤ k.val - 1 ∨ k.val + 1 ≤ r.val := by
          have : r.val ≠ k.val := fun h => hrk (Fin.ext h)
          omega
        rcases hrl_or with hle | hge
        · have h1 : φ r ≤ φ km := hmono.monotone (show r.val ≤ km.val by omega)
          have h2 : φ r ≤ φ k := hmono.monotone (show r.val ≤ k.val by omega)
          have h3 : φ r ≤ φ kp := hmono.monotone (show r.val ≤ kp.val by omega)
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
            show φ kp = φ k + δ k by linarith, show φ km = φ k - δ km by linarith]
          exact sin_three_point (α := φ r) (t₀ := φ k) hsk hskm
        · have h1 : φ km ≤ φ r := hmono.monotone (show km.val ≤ r.val by omega)
          have h2 : φ k ≤ φ r := hmono.monotone (show k.val ≤ r.val by omega)
          have h3 : φ kp ≤ φ r := hmono.monotone (show kp.val ≤ r.val by omega)
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
            Real.sin_neg, Real.sin_neg, Real.sin_neg,
            show φ kp = φ k + δ k by linarith, show φ km = φ k - δ km by linarith]
          have hsp := sin_three_point (α := φ r) (t₀ := φ k) hsk hskm
          linear_combination -hsp

private lemma circle_inv_and_quad {m : ℕ} (hm : 2 ≤ m) {φ : Fin m → ℝ}
    (h0 : 0 ≤ φ ⟨0, by omega⟩) (hmono : StrictMono φ)
    (hlt : φ ⟨m - 1, by omega⟩ < Real.pi) (x : Fin m → ℝ) :
    let hm0 : 0 < m := by omega
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => Real.sin |φ i - φ j|
    let y : Fin m → ℝ := A *ᵥ x
    (∀ k : Fin m,
      y (nextIdx m hm0 k) / Real.sin (circleGap hm φ k) +
      y (prevIdx m hm0 k) / Real.sin (circleGap hm φ (prevIdx m hm0 k)) -
      (Real.cos (circleGap hm φ k) / Real.sin (circleGap hm φ k) +
        Real.cos (circleGap hm φ (prevIdx m hm0 k)) / Real.sin (circleGap hm φ (prevIdx m hm0 k))) * y k =
      2 * x k) ∧
    circleQuad hm0 (circleGap hm φ) y = -2 * dotProduct x y := by
  intro hm0 A y
  set δ := circleGap hm φ
  have hinv : ∀ k : Fin m,
      y (nextIdx m hm0 k) / Real.sin (δ k) +
      y (prevIdx m hm0 k) / Real.sin (δ (prevIdx m hm0 k)) -
      (Real.cos (δ k) / Real.sin (δ k) +
        Real.cos (δ (prevIdx m hm0 k)) / Real.sin (δ (prevIdx m hm0 k))) * y k = 2 * x k := by
    intro k
    have hy_def : ∀ j, y j = ∑ r : Fin m, Real.sin |φ j - φ r| * x r := fun j => rfl
    rw [hy_def, hy_def, hy_def, Finset.sum_div, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hterm : ∀ r : Fin m,
        Real.sin |φ (nextIdx m hm0 k) - φ r| * x r / Real.sin (δ k) +
        Real.sin |φ (prevIdx m hm0 k) - φ r| * x r / Real.sin (δ (prevIdx m hm0 k)) -
        (Real.cos (δ k) / Real.sin (δ k) +
          Real.cos (δ (prevIdx m hm0 k)) / Real.sin (δ (prevIdx m hm0 k))) *
          (Real.sin |φ k - φ r| * x r) =
        (if r = k then 2 else 0) * x r := by
      intro r
      have he := circle_inv_entry hm h0 hmono hlt k r
      dsimp only at he
      calc
        _ = (Real.sin |φ (nextIdx m hm0 k) - φ r| / Real.sin (δ k) +
             Real.sin |φ (prevIdx m hm0 k) - φ r| / Real.sin (δ (prevIdx m hm0 k)) -
             (Real.cos (δ k) / Real.sin (δ k) +
               Real.cos (δ (prevIdx m hm0 k)) / Real.sin (δ (prevIdx m hm0 k))) *
               Real.sin |φ k - φ r|) * x r := by ring
        _ = (if r = k then 2 else 0) * x r := by rw [he]
    simp_rw [hterm]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ k (fun r => 2 * x r)]
    simp only [Finset.mem_univ, ↓reduceIte]
  refine ⟨hinv, ?_⟩
  have hdot : 2 * dotProduct x y =
      ∑ k : Fin m,
        (y (nextIdx m hm0 k) / Real.sin (δ k) * y k +
         y (prevIdx m hm0 k) / Real.sin (δ (prevIdx m hm0 k)) * y k -
         (Real.cos (δ k) / Real.sin (δ k)) * y k ^ 2 -
         (Real.cos (δ (prevIdx m hm0 k)) / Real.sin (δ (prevIdx m hm0 k))) * y k ^ 2) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hinv k
    calc
      2 * (x k * y k) = (2 * x k) * y k := by ring
      _ = _ := by rw [← hk]; ring
  have hshift1 : ∑ k : Fin m, y (prevIdx m hm0 k) / Real.sin (δ (prevIdx m hm0 k)) * y k =
      ∑ k : Fin m, y k / Real.sin (δ k) * y (nextIdx m hm0 k) := by
    refine Fintype.sum_equiv (nextEquiv m hm0).symm _ _ fun k => ?_
    change y (prevIdx m hm0 k) / Real.sin (δ (prevIdx m hm0 k)) * y k =
      y (prevIdx m hm0 k) / Real.sin (δ (prevIdx m hm0 k)) * y (nextIdx m hm0 (prevIdx m hm0 k))
    rw [nextIdx_prevIdx]
  have hshift2 : ∑ k : Fin m, (Real.cos (δ (prevIdx m hm0 k)) / Real.sin (δ (prevIdx m hm0 k))) * y k ^ 2 =
      ∑ k : Fin m, (Real.cos (δ k) / Real.sin (δ k)) * y (nextIdx m hm0 k) ^ 2 := by
    refine Fintype.sum_equiv (nextEquiv m hm0).symm _ _ fun k => ?_
    change (Real.cos (δ (prevIdx m hm0 k)) / Real.sin (δ (prevIdx m hm0 k))) * y k ^ 2 =
      (Real.cos (δ (prevIdx m hm0 k)) / Real.sin (δ (prevIdx m hm0 k))) *
        y (nextIdx m hm0 (prevIdx m hm0 k)) ^ 2
    rw [nextIdx_prevIdx]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hdot
  rw [hshift1, hshift2] at hdot
  have hcomb : circleQuad hm0 δ y = -(2 * dotProduct x y) := by
    rw [hdot]
    unfold circleQuad
    rw [neg_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

private lemma quad_diag_circle :
    ∀ m : ℕ, (hm : 2 ≤ m) → ∀ δ : Fin m → ℝ,
      (∀ k, 0 < δ k) → (∑ k : Fin m, δ k = Real.pi) →
      ∃ T : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ), Function.Injective T ∧
        ∀ y : Fin m → ℝ,
          circleQuad (by omega) δ y =
            -(T y ⟨0, by omega⟩) ^ 2 +
            ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), (T y j) ^ 2 := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro hm δ hpos hsum
    by_cases hm2 : m = 1
    · subst hm2
      have hd0_pos : 0 < δ 0 := hpos 0
      have hd1_pos : 0 < δ 1 := hpos 1
      have hsum2 : δ 0 + δ 1 = Real.pi := by simpa [Fin.sum_univ_two] using hsum
      have hd0_lt : δ 0 < Real.pi := by linarith
      have hs0 : 0 < Real.sin (δ 0) := Real.sin_pos_of_pos_of_lt_pi hd0_pos hd0_lt
      have hs_sq : Real.sqrt (Real.sin (δ 0)) ^ 2 = Real.sin (δ 0) := Real.sq_sqrt hs0.le
      have hrt_ne : Real.sqrt (Real.sin (δ 0)) ≠ 0 := (Real.sqrt_pos.mpr hs0).ne'
      let r := Real.sqrt (Real.sin (δ 0))
      let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun y j => if j = 0 then (y 0 + y 1) / r else (y 0 - y 1) / r
          map_add' := fun y₁ y₂ => by
            funext j; fin_cases j <;> simp <;> ring
          map_smul' := fun c y => by
            funext j; fin_cases j <;> simp <;> ring }
      refine ⟨T, ?_, ?_⟩
      · intro y₁ y₂ heq
        have h0 := congr_fun heq 0
        have h1 := congr_fun heq 1
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one] at h0 h1
        have ha : y₁ 0 + y₁ 1 = y₂ 0 + y₂ 1 := (div_left_inj' hrt_ne).mp h0
        have hb : y₁ 0 - y₁ 1 = y₂ 0 - y₂ 1 := (div_left_inj' hrt_ne).mp h1
        funext j
        fin_cases j
        · change y₁ 0 = y₂ 0; linarith
        · change y₁ 1 = y₂ 1; linarith
      · intro y
        have hsin1 : Real.sin (δ 1) = Real.sin (δ 0) := by
          rw [show δ 1 = Real.pi - δ 0 by linarith, Real.sin_pi_sub]
        have hcos1 : Real.cos (δ 1) = -Real.cos (δ 0) := by
          rw [show δ 1 = Real.pi - δ 0 by linarith, Real.cos_pi_sub]
        have hQ : circleQuad (by omega) δ y = -4 * y 0 * y 1 / Real.sin (δ 0) := by
          unfold circleQuad
          rw [Fin.sum_univ_two]
          have hn0 : nextIdx 2 (by omega) 0 = 1 := rfl
          have hn1 : nextIdx 2 (by omega) 1 = 0 := rfl
          rw [hn0, hn1, hsin1, hcos1]
          ring
        have hR : -(T y ⟨0, by omega⟩) ^ 2 +
            ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 2), (T y j) ^ 2 =
            -((y 0 + y 1) / r) ^ 2 + ((y 0 - y 1) / r) ^ 2 := by
          have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
          rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, herase, Finset.sum_singleton]
          simp [T]
        rw [hQ, hR]
        have : -((y 0 + y 1) / r) ^ 2 + ((y 0 - y 1) / r) ^ 2 = -4 * y 0 * y 1 / r ^ 2 := by ring
        rw [this, show r ^ 2 = Real.sin (δ 0) from hs_sq]
    · have hm_ge2 : 2 ≤ m := by omega
      let idxM1 : Fin (m + 1) := ⟨m - 1, by omega⟩
      let idxM : Fin (m + 1) := ⟨m, by omega⟩
      let idx0 : Fin (m + 1) := ⟨0, by omega⟩
      let α : ℝ := δ idxM1
      let β : ℝ := δ idxM
      let δ' : Fin m → ℝ := fun k =>
        if k.val = m - 1 then α + β else δ ⟨k.val, by omega⟩
      have hα_pos : 0 < α := hpos idxM1
      have hβ_pos : 0 < β := hpos idxM
      have h0_lt_sum : δ idx0 + α + β ≤ ∑ k : Fin (m + 1), δ k := by
        let S : Finset (Fin (m + 1)) := {idx0, idxM1, idxM}
        have h1 : idx0 ≠ idxM1 := by simp [Fin.ext_iff, idx0, idxM1]; omega
        have h2 : idx0 ≠ idxM := by simp [Fin.ext_iff, idx0, idxM]; omega
        have h3 : idxM1 ≠ idxM := by simp [Fin.ext_iff, idxM1, idxM]; omega
        have hSsum : ∑ k ∈ S, δ k = δ idx0 + α + β := by
          dsimp [S]
          rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3]
          dsimp [α, β]
          ring
        rw [← hSsum]
        exact Finset.sum_le_univ_sum_of_nonneg fun k => (hpos k).le
      have hαβ_lt : α + β < Real.pi := by linarith [hpos idx0, hsum]
      have hα_lt : α < Real.pi := by linarith
      have hβ_lt : β < Real.pi := by linarith
      have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
      have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
      have hsαβ : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hαβ_lt
      have hδ'_pos : ∀ k : Fin m, 0 < δ' k := by
        intro k; dsimp [δ']; split_ifs
        · linarith
        · exact hpos _
      have hδ'_sum : ∑ k : Fin m, δ' k = Real.pi := by
        rw [← hsum, Fin.sum_univ_castSucc]
        have hcast : ∀ k : Fin m, k.val ≠ m - 1 → δ' k = δ k.castSucc := fun k hk => by
          dsimp [δ']; rw [if_neg hk]; rfl
        let last' : Fin m := ⟨m - 1, by omega⟩
        rw [← Finset.add_sum_erase Finset.univ δ' (Finset.mem_univ last'),
          ← Finset.add_sum_erase Finset.univ (fun k : Fin m => δ k.castSucc) (Finset.mem_univ last')]
        have hrest : ∑ k ∈ Finset.univ.erase last', δ' k =
            ∑ k ∈ Finset.univ.erase last', δ k.castSucc := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : k.val ≠ m - 1 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          exact hcast k hne
        have hlast : δ' last' = α + β := by dsimp [δ', last']; rw [if_pos rfl]
        have hlast2 : δ last'.castSucc = α := rfl
        have hlast3 : δ (Fin.last m) = β := rfl
        rw [hrest, hlast, hlast2, hlast3]
        ring
      obtain ⟨T', hT'inj, hT'eq⟩ := ih hm_ge2 δ' hδ'_pos hδ'_sum
      let c : ℝ := Real.sin (α + β) / (Real.sin α * Real.sin β)
      have hc_pos : 0 < c := div_pos hsαβ (mul_pos hsα hsβ)
      have hrc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
      let ℓ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun y =>
            Real.sqrt c * (y idxM - (y idxM1 / Real.sin α + y idx0 / Real.sin β) / c)
          map_add' := fun y₁ y₂ => by simp only [Pi.add_apply]; ring
          map_smul' := fun r y => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      let restr : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
        { toFun := fun y k => y k.castSucc
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let T : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
        { toFun := fun y j =>
            if h : j.val < m then T' (restr y) ⟨j.val, h⟩ else ℓ y
          map_add' := fun y₁ y₂ => by
            funext j; simp only [Pi.add_apply]
            split_ifs with h
            · rw [show restr (y₁ + y₂) = restr y₁ + restr y₂ from rfl, map_add, Pi.add_apply]
            · rw [map_add]
          map_smul' := fun r y => by
            funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs with h
            · rw [show restr (r • y) = r • restr y from rfl, map_smul, Pi.smul_apply, smul_eq_mul]
            · rw [map_smul, smul_eq_mul] }
      refine ⟨T, ?_, ?_⟩
      · intro y₁ y₂ heq
        have hT'_eq : T' (restr y₁) = T' (restr y₂) := by
          funext j
          have := congr_fun heq j.castSucc
          simpa [T, j.2] using this
        have hrestr_eq : restr y₁ = restr y₂ := hT'inj hT'_eq
        have hℓ_eq : ℓ y₁ = ℓ y₂ := by
          have := congr_fun heq idxM
          simpa [T, idxM] using this
        have hlt_eq : ∀ j : Fin (m + 1), j.val < m → y₁ j = y₂ j := fun j hj =>
          congr_fun hrestr_eq ⟨j.val, hj⟩
        have hy0 : y₁ idx0 = y₂ idx0 := hlt_eq idx0 (by dsimp [idx0]; omega)
        have hym1 : y₁ idxM1 = y₂ idxM1 := hlt_eq idxM1 (by dsimp [idxM1]; omega)
        have hym : y₁ idxM = y₂ idxM := by
          dsimp [ℓ] at hℓ_eq
          have hsub := mul_left_cancel₀ hrc_pos.ne' hℓ_eq
          rw [hy0, hym1] at hsub
          linarith
        funext j
        by_cases hj : j.val < m
        · exact hlt_eq j hj
        · have hj_eq : j = idxM := Fin.ext (by dsimp [idxM]; omega)
          rw [hj_eq]
          exact hym
      · intro y
        have hmerge :
            ((y idxM1 ^ 2 + y idxM ^ 2) * Real.cos α - 2 * y idxM1 * y idxM) / Real.sin α +
            ((y idxM ^ 2 + y idx0 ^ 2) * Real.cos β - 2 * y idxM * y idx0) / Real.sin β =
            (ℓ y) ^ 2 +
            ((y idxM1 ^ 2 + y idx0 ^ 2) * Real.cos (α + β) -
              2 * y idxM1 * y idx0) / Real.sin (α + β) := by
          have hcoeffM : Real.cos α / Real.sin α + Real.cos β / Real.sin β = c := by
            dsimp [c]; rw [Real.sin_add]; field_simp [hsα.ne', hsβ.ne']; ring
          have hcoeff1 : 1 / (c * Real.sin α ^ 2) + Real.cos (α + β) / Real.sin (α + β) =
              Real.cos α / Real.sin α := by
            dsimp [c]
            have hsub : Real.sin β = Real.sin (α + β) * Real.cos α - Real.cos (α + β) * Real.sin α := by
              have := Real.sin_sub (α + β) α
              rw [show α + β - α = β by ring] at this
              exact this
            have hmul : Real.sin α * Real.sin β =
                Real.sin α * (Real.sin (α + β) * Real.cos α - Real.cos (α + β) * Real.sin α) :=
              congr_arg (Real.sin α * ·) hsub
            field_simp [hsα.ne', hsβ.ne', hsαβ.ne']
            linarith [hmul]
          have hcoeff0 : 1 / (c * Real.sin β ^ 2) + Real.cos (α + β) / Real.sin (α + β) =
              Real.cos β / Real.sin β := by
            dsimp [c]
            have hsub : Real.sin α = Real.sin (α + β) * Real.cos β - Real.cos (α + β) * Real.sin β := by
              have := Real.sin_sub (α + β) β
              rw [show α + β - β = α by ring] at this
              exact this
            have hmul : Real.sin β * Real.sin α =
                Real.sin β * (Real.sin (α + β) * Real.cos β - Real.cos (α + β) * Real.sin β) :=
              congr_arg (Real.sin β * ·) hsub
            field_simp [hsα.ne', hsβ.ne', hsαβ.ne']
            linarith [hmul]
          have hcoeff01 : 2 / (c * Real.sin α * Real.sin β) = 2 / Real.sin (α + β) := by
            dsimp [c]; field_simp [hsα.ne', hsβ.ne', hsαβ.ne']
          dsimp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk]
          rw [mul_pow, Real.sq_sqrt hc_pos.le]
          have hLHS :
              ((y idxM1 ^ 2 + y idxM ^ 2) * Real.cos α - 2 * y idxM1 * y idxM) / Real.sin α +
              ((y idxM ^ 2 + y idx0 ^ 2) * Real.cos β - 2 * y idxM * y idx0) / Real.sin β =
              (Real.cos α / Real.sin α + Real.cos β / Real.sin β) * y idxM ^ 2 +
              (Real.cos α / Real.sin α) * y idxM1 ^ 2 +
              (Real.cos β / Real.sin β) * y idx0 ^ 2 -
              2 * y idxM * (y idxM1 / Real.sin α + y idx0 / Real.sin β) := by ring
          have hRHS :
              c * (y idxM - (y idxM1 / Real.sin α + y idx0 / Real.sin β) / c) ^ 2 +
              ((y idxM1 ^ 2 + y idx0 ^ 2) * Real.cos (α + β) -
                2 * y idxM1 * y idx0) / Real.sin (α + β) =
              c * y idxM ^ 2 +
              (1 / (c * Real.sin α ^ 2) + Real.cos (α + β) / Real.sin (α + β)) * y idxM1 ^ 2 +
              (1 / (c * Real.sin β ^ 2) + Real.cos (α + β) / Real.sin (α + β)) * y idx0 ^ 2 +
              (2 / (c * Real.sin α * Real.sin β) - 2 / Real.sin (α + β)) * y idxM1 * y idx0 -
              2 * y idxM * (y idxM1 / Real.sin α + y idx0 / Real.sin β) := by
            field_simp [hc_pos.ne', hsα.ne', hsβ.ne', hsαβ.ne']
            ring
          rw [hLHS, hRHS, hcoeffM, hcoeff1, hcoeff0, hcoeff01]
          ring
        have hQsplit : circleQuad (by omega) δ y = (ℓ y) ^ 2 + circleQuad (by omega) δ' (restr y) := by
          unfold circleQuad
          let last' : Fin m := ⟨m - 1, by omega⟩
          rw [Fin.sum_univ_castSucc,
            ← Finset.add_sum_erase Finset.univ
              (fun k : Fin m =>
                ((y k.castSucc ^ 2 + y (nextIdx (m + 1) (by omega) k.castSucc) ^ 2) *
                  Real.cos (δ k.castSucc) -
                  2 * y k.castSucc * y (nextIdx (m + 1) (by omega) k.castSucc)) /
                  Real.sin (δ k.castSucc))
              (Finset.mem_univ last'),
            ← Finset.add_sum_erase Finset.univ
              (fun k : Fin m =>
                ((restr y k ^ 2 + restr y (nextIdx m (by omega) k) ^ 2) * Real.cos (δ' k) -
                  2 * restr y k * restr y (nextIdx m (by omega) k)) / Real.sin (δ' k))
              (Finset.mem_univ last')]
          have hrest :
              ∑ k ∈ Finset.univ.erase last',
                ((y k.castSucc ^ 2 + y (nextIdx (m + 1) (by omega) k.castSucc) ^ 2) *
                  Real.cos (δ k.castSucc) -
                  2 * y k.castSucc * y (nextIdx (m + 1) (by omega) k.castSucc)) /
                  Real.sin (δ k.castSucc) =
              ∑ k ∈ Finset.univ.erase last',
                ((restr y k ^ 2 + restr y (nextIdx m (by omega) k) ^ 2) * Real.cos (δ' k) -
                  2 * restr y k * restr y (nextIdx m (by omega) k)) / Real.sin (δ' k) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hlt_k : k.val + 1 < m := by
              have hne : k.val ≠ m - 1 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
              omega
            have hδk : δ' k = δ k.castSucc := by dsimp [δ']; rw [if_neg (by omega)]; rfl
            have hn1 : nextIdx (m + 1) (by omega) k.castSucc = (nextIdx m (by omega) k).castSucc := by
              ext; simp [nextIdx, Nat.mod_eq_of_lt hlt_k, Nat.mod_eq_of_lt (by omega : k.val + 1 < m + 1)]
            rw [hδk, hn1]; rfl
          have hn_m1 : nextIdx (m + 1) (by omega) last'.castSucc = idxM := by
            ext; simp [nextIdx, last', idxM, Nat.mod_eq_of_lt (by omega : m - 1 + 1 < m + 1)]; omega
          have hn_m : nextIdx (m + 1) (by omega) (Fin.last m) = idx0 := by
            ext; simp [nextIdx, idx0]
          have hn_m1' : nextIdx m (by omega) last' = ⟨0, by omega⟩ := by
            ext; simp [nextIdx, last', show m - 1 + 1 = m by omega]
          have hδ'_last : δ' last' = α + β := by dsimp [δ', last']; rw [if_pos rfl]
          rw [hrest, hn_m1, hn_m, hn_m1', hδ'_last]
          have hEq1 : last'.castSucc = idxM1 := rfl
          have hEq2 : Fin.last m = idxM := rfl
          rw [hEq1, hEq2]
          change ((y idxM1 ^ 2 + y idxM ^ 2) * Real.cos α - 2 * y idxM1 * y idxM) / Real.sin α +
            (∑ k ∈ Finset.univ.erase last', _) +
            ((y idxM ^ 2 + y idx0 ^ 2) * Real.cos β - 2 * y idxM * y idx0) / Real.sin β =
            (ℓ y) ^ 2 +
            (((y idxM1 ^ 2 + y idx0 ^ 2) * Real.cos (α + β) -
              2 * y idxM1 * y idx0) / Real.sin (α + β) +
              ∑ k ∈ Finset.univ.erase last', _)
          linarith [hmerge]
        rw [hQsplit, hT'eq (restr y)]
        have hT0 : T y idx0 = T' (restr y) ⟨0, by omega⟩ := by
          change (if h : 0 < m then T' (restr y) ⟨0, h⟩ else ℓ y) = _
          rw [dif_pos (by omega)]
        have hsum_erase :
            ∑ j ∈ Finset.univ.erase idx0, (T y j) ^ 2 =
            (ℓ y) ^ 2 + ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), (T' (restr y) j) ^ 2 := by
          have hmem : idxM ∈ Finset.univ.erase idx0 := by
            simp [Fin.ext_iff, idxM, idx0]; omega
          rw [← Finset.add_sum_erase _ _ hmem]
          have hTm : T y idxM = ℓ y := by
            change (if h : m < m then T' (restr y) ⟨m, h⟩ else ℓ y) = _
            rw [dif_neg (by omega)]
          rw [hTm]
          congr 1
          refine Finset.sum_bij (fun (j : Fin (m + 1)) hj =>
            ⟨j.val, by
              have hne1 := (Finset.mem_erase.mp hj).1
              have : j.val ≠ m := fun h => hne1 (Fin.ext (by dsimp [idxM]; exact h))
              omega⟩) ?_ ?_ ?_ ?_
          · intro j hj
            have hne2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            intro h
            exact hne2 (Fin.ext (by simpa [idx0] using congr_arg Fin.val h))
          · intro j₁ _ j₂ _ h
            exact Fin.ext (by simpa using congr_arg Fin.val h)
          · intro b hb
            refine ⟨b.castSucc, ?_, by ext; rfl⟩
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨?_, ?_⟩
            · intro h
              have hv : b.val = m := by simpa [idxM] using congr_arg Fin.val h
              exact b.2.ne hv
            · intro h
              exact (Finset.mem_erase.mp hb).1 (Fin.ext (by simpa [idx0] using congr_arg Fin.val h))
          · intro j hj
            have hlt_j : j.val < m := by
              have hne1 := (Finset.mem_erase.mp hj).1
              have : j.val ≠ m := fun h => hne1 (Fin.ext (by dsimp [idxM]; exact h))
              omega
            change (if h : j.val < m then T' (restr y) ⟨j.val, h⟩ else ℓ y) ^ 2 = _
            rw [dif_pos hlt_j]
        rw [show (⟨0, by omega⟩ : Fin (m + 1)) = idx0 from rfl, hT0, hsum_erase]
        ring

/-! ### Part 3: Strict Hodge-Riemann predicate and Clopen homotopy lemma -/

private def StrictHR {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (a : ι → ℝ) : Prop :=
  0 < dotProduct a (M *ᵥ a) ∧
  ∀ d : ι → ℝ, d ≠ 0 → dotProduct a (M *ᵥ d) = 0 → dotProduct d (M *ᵥ d) < 0

private lemma strictHR_ker_eq_zero {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {a : ι → ℝ}
    (h : StrictHR M a) {d : ι → ℝ} (hd : M *ᵥ d = 0) : d = 0 := by
  by_contra hne
  have h1 : dotProduct a (M *ᵥ d) = 0 := by rw [hd, dotProduct_zero]
  have h2 : dotProduct d (M *ᵥ d) = 0 := by rw [hd, dotProduct_zero]
  linarith [h.2 d hne h1]

private lemma strictHR_nonpos {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {a : ι → ℝ}
    (h : StrictHR M a) {d : ι → ℝ} (horth : dotProduct a (M *ᵥ d) = 0) :
    dotProduct d (M *ᵥ d) ≤ 0 := by
  by_cases hd : d = 0
  · rw [hd, zero_dotProduct]
  · exact (h.2 d hd horth).le

private lemma strictHR_eq_zero_of_quad_eq_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {a : ι → ℝ}
    (h : StrictHR M a) {d : ι → ℝ} (horth : dotProduct a (M *ᵥ d) = 0)
    (h0 : dotProduct d (M *ᵥ d) = 0) : d = 0 := by
  by_contra hne
  linarith [h.2 d hne horth]

private lemma strictHR_iff_pos_aug {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {a : ι → ℝ}
    (hsym : M.IsSymm) (ha : 0 < dotProduct a (M *ᵥ a)) :
    StrictHR M a ↔
      ∀ x : ι → ℝ, x ≠ 0 →
        0 < 2 * (dotProduct a (M *ᵥ x)) ^ 2 / dotProduct a (M *ᵥ a) - dotProduct x (M *ᵥ x) := by
  set c := dotProduct a (M *ᵥ a)
  constructor
  · intro hHR x hx
    set lam := dotProduct a (M *ᵥ x) / c
    set d := x - lam • a
    have hsym_dot : ∀ u v : ι → ℝ, dotProduct u (M *ᵥ v) = dotProduct v (M *ᵥ u) := fun u v => by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hsym.eq]
    have hd_orth : dotProduct a (M *ᵥ d) = 0 := by
      dsimp [d]
      rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      dsimp [lam]
      field_simp [ha.ne']
      ring
    have hx_decomp : dotProduct x (M *ᵥ x) = lam ^ 2 * c + dotProduct d (M *ᵥ d) := by
      have hx_eq : x = lam • a + d := by dsimp [d]; abel
      conv_lhs => rw [hx_eq]
      rw [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, hsym_dot d a, hd_orth]
      dsimp [c]
      ring
    have hQ : 2 * (dotProduct a (M *ᵥ x)) ^ 2 / c - dotProduct x (M *ᵥ x) =
        lam ^ 2 * c - dotProduct d (M *ᵥ d) := by
      rw [hx_decomp]
      dsimp [lam]
      field_simp [ha.ne']
      ring
    rw [hQ]
    by_cases hd0 : d = 0
    · have hx_lam : x = lam • a := sub_eq_zero.mp hd0
      have hlam_ne : lam ≠ 0 := fun h0 => hx (by rw [hx_lam, h0, zero_smul])
      rw [hd0, zero_dotProduct, sub_zero]
      exact mul_pos (sq_pos_of_ne_zero hlam_ne) ha
    · have hd_neg : dotProduct d (M *ᵥ d) < 0 := hHR.2 d hd0 hd_orth
      have h1 : 0 ≤ lam ^ 2 * c := mul_nonneg (sq_nonneg lam) ha.le
      linarith
  · intro hQ
    refine ⟨ha, fun d hd horth => ?_⟩
    have h := hQ d hd
    rw [horth] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      zero_sub] at h
    linarith

private lemma clopen_strictHR {m : ℕ} (hm : 0 < m)
    (M : ℝ → Matrix (Fin m) (Fin m) ℝ) (a : ℝ → (Fin m → ℝ))
    (hMcont : Continuous M) (hacont : Continuous a)
    (hsym : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).IsSymm)
    (ha_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < dotProduct (a t) (M t *ᵥ a t))
    (hker : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ d, M t *ᵥ d = 0 → d = 0)
    (h0 : StrictHR (M 0) (a 0)) :
    StrictHR (M 1) (a 1) := by
  let I : Set ℝ := Set.Icc 0 1
  let Q : ℝ → (Fin m → ℝ) → ℝ := fun t x =>
    2 * (dotProduct (a t) (M t *ᵥ x)) ^ 2 / dotProduct (a t) (M t *ᵥ a t) -
      dotProduct x (M t *ᵥ x)
  let N : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t =>
    Matrix.of fun i j =>
      2 * (M t *ᵥ a t) i * (M t *ᵥ a t) j / dotProduct (a t) (M t *ᵥ a t) - M t i j
  have hQ_eq : ∀ t ∈ I, ∀ x : Fin m → ℝ, Q t x = dotProduct x (N t *ᵥ x) := by
    intro t ht x
    have hsym_t := hsym t ht
    have hdot_ax : dotProduct (a t) (M t *ᵥ x) = dotProduct x (M t *ᵥ a t) := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hsym_t.eq]
    dsimp only [Q, N]
    rw [hdot_ax]
    have hR : dotProduct x ((Matrix.of fun i j =>
        2 * (M t *ᵥ a t) i * (M t *ᵥ a t) j / dotProduct (a t) (M t *ᵥ a t) - M t i j) *ᵥ x) =
        ∑ i : Fin m, ∑ j : Fin m,
          x i * ((2 * (M t *ᵥ a t) i * (M t *ᵥ a t) j / dotProduct (a t) (M t *ᵥ a t) - M t i j) * x j) := by
      simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
    rw [hR]
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [sq, dotProduct, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    · simp only [dotProduct, mulVec, Finset.mul_sum]
  have hNcont : ∀ i j : Fin m, ContinuousOn (fun t => N t i j) I := by
    intro i j
    have hMij : ∀ r c : Fin m, Continuous (fun t => M t r c) := fun r c =>
      (continuous_apply c).comp ((continuous_apply r).comp hMcont)
    have hMa : ∀ r : Fin m, Continuous (fun t => (M t *ᵥ a t) r) := fun r => by
      simp_rw [mulVec, dotProduct]
      exact continuous_finsetSum _ fun k _ =>
        (hMij r k).mul ((continuous_apply k).comp hacont)
    have hden : Continuous (fun t => dotProduct (a t) (M t *ᵥ a t)) := by
      simp_rw [dotProduct]
      exact continuous_finsetSum _ fun r _ =>
        ((continuous_apply r).comp hacont).mul (hMa r)
    exact ((((continuous_const.mul (hMa i)).mul (hMa j)).continuousOn).div hden.continuousOn
      fun t ht => (ha_pos t ht).ne').sub (hMij i j).continuousOn
  let S : Set ℝ := { t ∈ I | StrictHR (M t) (a t) }
  have h0S : (0 : ℝ) ∈ S := ⟨Set.left_mem_Icc.mpr zero_le_one, h0⟩
  have hSopen : IsOpen ((Subtype.val : I → ℝ) ⁻¹' S) := by
    rw [Metric.isOpen_iff]
    rintro ⟨t₀, ht₀⟩ ht₀S
    have hpos_x : ∀ x : Fin m → ℝ, x ≠ 0 → 0 < Q t₀ x :=
      (strictHR_iff_pos_aug (hsym t₀ ht₀) (ha_pos t₀ ht₀)).mp ht₀S.2
    let sph : Set (Fin m → ℝ) := Metric.sphere 0 1
    have hcomp : IsCompact sph := isCompact_sphere 0 1
    have hne : sph.Nonempty := ⟨fun _ => 1, by
      simp only [sph, Metric.mem_sphere, dist_zero_right]
      rw [Pi.norm_def]
      have h1 : (Finset.univ : Finset (Fin m)).Nonempty :=
        ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      simp [Finset.sup_const h1]⟩
    have hQcont_x : Continuous (fun x : Fin m → ℝ => Q t₀ x) := by
      have : (fun x => Q t₀ x) = fun x => dotProduct x (N t₀ *ᵥ x) := funext (hQ_eq t₀ ht₀)
      rw [this]
      simp_rw [dotProduct, mulVec, dotProduct]
      exact continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_apply j))
    obtain ⟨x₀, hx₀_sph, hx₀_min⟩ := hcomp.exists_isMinOn hne hQcont_x.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0'
      have : ‖x₀‖ = 1 := by simpa [sph, Metric.mem_sphere, dist_zero_right] using hx₀_sph
      rw [h0', norm_zero] at this
      norm_num at this
    set eps := Q t₀ x₀
    have heps : 0 < eps := hpos_x x₀ hx₀_ne
    have hdiff_cont : ContinuousOn (fun t => ∑ i : Fin m, ∑ j : Fin m, |N t i j - N t₀ i j|) I :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ((hNcont i j).sub continuousOn_const).abs
    have hdiff0 : (∑ i : Fin m, ∑ j : Fin m, |N t₀ i j - N t₀ i j|) = 0 := by simp
    have hnhds := (Metric.continuousOn_iff.mp hdiff_cont t₀ ht₀) (eps / 2) (by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    refine ⟨δ, hδ_pos, ?_⟩
    rintro ⟨t, ht⟩ hdist
    have htdist : dist t t₀ < δ := hdist
    have hbound : ∑ i : Fin m, ∑ j : Fin m, |N t i j - N t₀ i j| < eps / 2 := by
      have h := hδ t ht htdist
      rw [hdiff0, Real.dist_eq, sub_zero, abs_of_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h
      exact h
    refine ⟨ht, (strictHR_iff_pos_aug (hsym t ht) (ha_pos t ht)).mpr fun x hx => ?_⟩
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : Fin m → ℝ := (‖x‖⁻¹) • x
    have hu_sph : u ∈ sph := by
      simp [sph, u, norm_smul, inv_mul_cancel₀ hnx.ne']
    have hu_le1 : ∀ i : Fin m, |u i| ≤ 1 := fun i => by
      have h := norm_le_pi_norm u i
      rw [show ‖u‖ = 1 by simpa [sph, Metric.mem_sphere, dist_zero_right] using hu_sph] at h
      simpa [Real.norm_eq_abs] using h
    have hQdiff : |Q t u - Q t₀ u| ≤ ∑ i : Fin m, ∑ j : Fin m, |N t i j - N t₀ i j| := by
      rw [hQ_eq t ht u, hQ_eq t₀ ht₀ u]
      have hsub : dotProduct u (N t *ᵥ u) - dotProduct u (N t₀ *ᵥ u) =
          ∑ i : Fin m, ∑ j : Fin m, u i * (N t i j - N t₀ i j) * u j := by
        simp only [dotProduct, mulVec, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      calc
        |∑ i : Fin m, ∑ j : Fin m, u i * (N t i j - N t₀ i j) * u j|
            ≤ ∑ i : Fin m, |∑ j : Fin m, u i * (N t i j - N t₀ i j) * u j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, |u i * (N t i j - N t₀ i j) * u j| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, |N t i j - N t₀ i j| := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              have h1 : |u i| * |N t i j - N t₀ i j| ≤ 1 * |N t i j - N t₀ i j| :=
                mul_le_mul_of_nonneg_right (hu_le1 i) (abs_nonneg _)
              have h2 : |u i| * |N t i j - N t₀ i j| * |u j| ≤
                  (1 * |N t i j - N t₀ i j|) * 1 :=
                mul_le_mul h1 (hu_le1 j) (abs_nonneg _) (by positivity)
              linarith
    have hQtu_pos : 0 < Q t u := by
      have hmin : eps ≤ Q t₀ u := hx₀_min hu_sph
      have h1 : Q t₀ u - Q t u ≤ |Q t u - Q t₀ u| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    have hhom : Q t x = ‖x‖ ^ 2 * Q t u := by
      rw [hQ_eq t ht x, hQ_eq t ht u]
      have hx_eq : x = ‖x‖ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
      conv_lhs => rw [hx_eq]
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    change 0 < Q t x
    rw [hhom]
    exact mul_pos (sq_pos_of_pos hnx) hQtu_pos
  have hSclosed : IsClosed ((Subtype.val : I → ℝ) ⁻¹' S) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u t₀ hu htend
    have ht₀I : (t₀ : ℝ) ∈ I := t₀.2
    have hQnonneg : ∀ x : Fin m → ℝ, 0 ≤ Q t₀ x := by
      intro x
      have hQtend : Filter.Tendsto (fun k => Q (u k) x) Filter.atTop (nhds (Q t₀ x)) := by
        have h1 : ∀ k, Q (u k) x = dotProduct x (N (u k) *ᵥ x) := fun k => hQ_eq (u k) (u k).2 x
        simp_rw [h1, hQ_eq t₀ ht₀I x]
        have hcontN : Continuous (fun s : I => dotProduct x (N s *ᵥ x)) := by
          simp_rw [dotProduct, mulVec, dotProduct]
          exact continuous_finsetSum _ fun i _ =>
            continuous_const.mul (continuous_finsetSum _ fun j _ =>
              ((hNcont i j).comp_continuous continuous_subtype_val (fun s => s.2)).mul continuous_const)
        exact (hcontN.tendsto t₀).comp htend
      refine ge_of_tendsto' hQtend fun k => ?_
      by_cases hx : x = 0
      · rw [hx]; dsimp [Q]; simp
      · exact ((strictHR_iff_pos_aug (hsym (u k) (u k).2) (ha_pos (u k) (u k).2)).mp (hu k).2 x hx).le
    have hsym_t := hsym t₀ ht₀I
    have ha_t := ha_pos t₀ ht₀I
    have hsym_dot : ∀ x y : Fin m → ℝ, dotProduct x (M t₀ *ᵥ y) = dotProduct y (M t₀ *ᵥ x) :=
      fun x y => by rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hsym_t.eq]
    have hHnonpos : ∀ d : Fin m → ℝ, dotProduct (a t₀) (M t₀ *ᵥ d) = 0 →
        dotProduct d (M t₀ *ᵥ d) ≤ 0 := by
      intro d horth
      have h := hQnonneg d
      dsimp [Q] at h
      rw [horth] at h
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
        zero_sub, Left.nonneg_neg_iff] at h
      exact h
    refine ⟨ht₀I, ha_t, fun d₀ hd₀_ne hd₀_orth => ?_⟩
    by_contra hnotlt
    push Not at hnotlt
    have hd₀_zero : dotProduct d₀ (M t₀ *ᵥ d₀) = 0 :=
      le_antisymm (hHnonpos d₀ hd₀_orth) hnotlt
    have hHorth : ∀ u : Fin m → ℝ, dotProduct (a t₀) (M t₀ *ᵥ u) = 0 →
        dotProduct u (M t₀ *ᵥ d₀) = 0 := by
      intro u hu_orth
      by_contra hb_ne
      set b := dotProduct u (M t₀ *ᵥ d₀)
      set c := dotProduct u (M t₀ *ᵥ u)
      set eps := b / (|c| + 1)
      have hcomb_orth : dotProduct (a t₀) (M t₀ *ᵥ (d₀ + eps • u)) = 0 := by
        rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
          hd₀_orth, hu_orth, mul_zero, add_zero]
      have hle := hHnonpos (d₀ + eps • u) hcomb_orth
      have hexp : dotProduct (d₀ + eps • u) (M t₀ *ᵥ (d₀ + eps • u)) =
          2 * eps * b + eps ^ 2 * c := by
        rw [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
          dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, hd₀_zero, hsym_dot d₀ u]
        dsimp [b, c]
        ring
      rw [hexp] at hle
      have hden_pos : 0 < |c| + 1 := by positivity
      have hfactor_pos : 0 < 2 * (|c| + 1) + c := by
        have := neg_le_abs c
        linarith
      have hpos : 0 < 2 * eps * b + eps ^ 2 * c := by
        have hrew : 2 * eps * b + eps ^ 2 * c =
            (b ^ 2 / (|c| + 1) ^ 2) * (2 * (|c| + 1) + c) := by
          dsimp [eps]; field_simp [hden_pos.ne']
        rw [hrew]
        exact mul_pos (div_pos (sq_pos_of_ne_zero hb_ne) (sq_pos_of_pos hden_pos)) hfactor_pos
      linarith
    have hMzero : M t₀ *ᵥ d₀ = 0 := by
      funext i
      let x : Fin m → ℝ := Pi.single i 1
      set lam := dotProduct (a t₀) (M t₀ *ᵥ x) / dotProduct (a t₀) (M t₀ *ᵥ a t₀)
      set u := x - lam • a t₀
      have hu_orth : dotProduct (a t₀) (M t₀ *ᵥ u) = 0 := by
        dsimp [u]
        rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        dsimp [lam]
        field_simp [ha_t.ne']
        ring
      have hxd : dotProduct x (M t₀ *ᵥ d₀) = 0 := by
        have hx_eq : x = lam • a t₀ + u := by dsimp [u]; abel
        rw [hx_eq, add_dotProduct, smul_dotProduct, smul_eq_mul, hd₀_orth, hHorth u hu_orth]
        ring
      simpa [x, dotProduct_single] using hxd
    exact hd₀_ne (hker t₀ ht₀I d₀ hMzero)
  have : PreconnectedSpace I := Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
  have huniv : ((Subtype.val : I → ℝ) ⁻¹' S) = Set.univ :=
    IsClopen.eq_univ ⟨hSclosed, hSopen⟩ ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, h0S⟩
  have h1mem : (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : I) ∈ ((Subtype.val : I → ℝ) ⁻¹' S) := by
    rw [huniv]; trivial
  exact h1mem.2

/-! ### Part 4: Mixed-volume Gram matrix, 2D base case, projection compression, and induction -/

private def pairVec {n : ℕ} (u v : E n) : Fin 2 → E n :=
  fun k => if k = 0 then u else v

private noncomputable def Mmat (d m : ℕ) (v : Fin m → E (d + 2)) (a : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    ∑ r : Fin d → Fin m, (∏ t : Fin d, a (r t)) *
      gramVol (Sum.elim (v ∘ r) (pairVec (v i) (v j)))

private lemma Mmat_isSymm (d m : ℕ) (v : Fin m → E (d + 2)) (a : Fin m → ℝ) :
    (Mmat d m v a).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Mmat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  let e : Fin d ⊕ Fin 2 ≃ Fin d ⊕ Fin 2 :=
    Equiv.sumCongr (Equiv.refl (Fin d)) (Equiv.swap (0 : Fin 2) 1)
  have hcomp : Sum.elim (v ∘ r) (pairVec (v j) (v i)) =
      (Sum.elim (v ∘ r) (pairVec (v i) (v j))) ∘ e := by
    funext x
    cases x with
    | inl t => rfl
    | inr k => fin_cases k <;> rfl
  rw [hcomp, gramVol_comp_equiv]

private lemma Mmat_continuous (d m : ℕ) (v : Fin m → E (d + 2))
    (a : ℝ → (Fin m → ℝ)) (ha : Continuous a) :
    Continuous (fun t => Mmat d m v (a t)) := by
  refine continuous_matrix fun i j => ?_
  simp only [Mmat, Matrix.of_apply]
  exact continuous_finsetSum _ fun r _ =>
    (continuous_finset_prod _ fun s _ =>
      (continuous_apply (r s)).comp ha).mul continuous_const

private def Admissible (d m : ℕ) (v : Fin m → E (d + 2)) (a : Fin m → ℝ) : Prop :=
  (∀ S : Finset (Fin m), S.card ≤ 2 → LinearIndepOn ℝ v (S : Set (Fin m))) ∧
  (∀ i, 0 ≤ a i) ∧
  (∀ i j, a i = 0 → a j = 0 → i = j) ∧
  Submodule.span ℝ (v '' { i : Fin m | 0 < a i }) = ⊤

private lemma linearIndepOn_pair_iff {n m : ℕ} {v : Fin m → E n}
    (hpw : ∀ S : Finset (Fin m), S.card ≤ 2 → LinearIndepOn ℝ v (S : Set (Fin m)))
    {i j : Fin m} (hne : i ≠ j) :
    LinearIndependent ℝ (pairVec (v i) (v j)) := by
  have hS : LinearIndepOn ℝ v (({i, j} : Finset (Fin m)) : Set (Fin m)) :=
    hpw {i, j} (by rw [Finset.card_pair hne])
  let f : Fin 2 → ({i, j} : Finset (Fin m)) :=
    fun k => if k = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    fin_cases k₁ <;> fin_cases k₂ <;> simp_all [f]
  have hcomp : pairVec (v i) (v j) = (fun x : ({i, j} : Finset (Fin m)) => v x.1) ∘ f := by
    funext k; fin_cases k <;> rfl
  rw [hcomp]
  exact hS.comp f hf_inj

private lemma admissible_exists_basis {d m : ℕ} {v : Fin m → E (d + 2)} {a : Fin m → ℝ}
    (hadm : Admissible d m v a) :
    ∃ b : Fin (d + 2) → Fin m, (∀ k, 0 < a (b k)) ∧ LinearIndependent ℝ (v ∘ b) := by
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (v '' { i : Fin m | 0 < a i })
  have hs_top : Submodule.span ℝ s = ⊤ := hs_span.trans hadm.2.2.2
  have hs_fin : s.Finite := (Set.toFinite _).subset hs_sub
  letI : Fintype s := hs_fin.fintype
  let B : Module.Basis s ℝ (E (d + 2)) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype]; exact hs_top.ge)
  have hcard : Fintype.card s = d + 2 := by
    have h1 := Module.finrank_eq_card_basis B
    rw [finrank_euclideanSpace_fin] at h1
    exact h1.symm
  let e : Fin (d + 2) ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hpick : ∀ k : Fin (d + 2), ∃ i : Fin m, 0 < a i ∧ v i = (e k).1 := by
    intro k
    obtain ⟨i, hi, hvi⟩ := hs_sub (e k).2
    exact ⟨i, hi, hvi⟩
  let b : Fin (d + 2) → Fin m := fun k => (hpick k).choose
  refine ⟨b, fun k => (hpick k).choose_spec.1, ?_⟩
  have hvb : v ∘ b = (fun x : s => (x : E (d + 2))) ∘ e := by
    funext k
    exact (hpick k).choose_spec.2
  rw [hvb]
  exact hs_li.comp e e.injective

private lemma admissible_card_ge {d m : ℕ} {v : Fin m → E (d + 2)} {a : Fin m → ℝ}
    (hadm : Admissible d m v a) : d + 2 ≤ m := by
  obtain ⟨b, _, hli⟩ := admissible_exists_basis hadm
  have hbinj : Function.Injective b := Function.Injective.of_comp (f := v) hli.injective
  simpa using Fintype.card_le_of_injective b hbinj

private lemma admissible_vec_ne_zero {d m : ℕ} {v : Fin m → E (d + 2)} {a : Fin m → ℝ}
    (hadm : Admissible d m v a) (i : Fin m) : v i ≠ 0 := by
  have hS : LinearIndepOn ℝ v (({i} : Finset (Fin m)) : Set (Fin m)) :=
    hadm.1 {i} (by simp)
  exact hS.ne_zero (by simp)

private lemma admissible_pos_quad {d m : ℕ} {v : Fin m → E (d + 2)} {a : Fin m → ℝ}
    (hadm : Admissible d m v a) :
    0 < dotProduct a (Mmat d m v a *ᵥ a) := by
  obtain ⟨b, hb_pos, hb_li⟩ := admissible_exists_basis hadm
  have hterm_nonneg : ∀ i j : Fin m, ∀ r : Fin d → Fin m,
      0 ≤ a i * a j * (∏ t : Fin d, a (r t)) *
        gramVol (Sum.elim (v ∘ r) (pairVec (v i) (v j))) := fun i j r =>
    mul_nonneg (mul_nonneg (mul_nonneg (hadm.2.1 i) (hadm.2.1 j))
      (Finset.prod_nonneg fun t _ => hadm.2.1 (r t))) (gramVol_nonneg _)
  let r₀ : Fin d → Fin m := fun t => b ⟨t.val, by omega⟩
  let i₀ : Fin m := b ⟨d, by omega⟩
  let j₀ : Fin m := b ⟨d + 1, by omega⟩
  have hpos_term : 0 < a i₀ * a j₀ * (∏ t : Fin d, a (r₀ t)) *
      gramVol (Sum.elim (v ∘ r₀) (pairVec (v i₀) (v j₀))) := by
    let eqv : Fin d ⊕ Fin 2 ≃ Fin (d + 2) :=
      { toFun := fun x => match x with
          | Sum.inl t => ⟨t.val, by omega⟩
          | Sum.inr k => if k = 0 then ⟨d, by omega⟩ else ⟨d + 1, by omega⟩
        invFun := fun k =>
          if h : k.val < d then Sum.inl ⟨k.val, h⟩
          else if k.val = d then Sum.inr 0 else Sum.inr 1
        left_inv := fun x => by
          cases x with
          | inl t => simp [t.2]
          | inr k => fin_cases k <;> simp
        right_inv := fun k => by
          by_cases h1 : k.val < d
          · simp [h1]
          · by_cases h2 : k.val = d
            · simp [h1, h2, Fin.ext_iff]
            · have h3 : k.val = d + 1 := by omega
              simp [h1, h2, Fin.ext_iff, h3] }
    have hcomp : Sum.elim (v ∘ r₀) (pairVec (v i₀) (v j₀)) = (v ∘ b) ∘ eqv := by
      funext x
      cases x with
      | inl t => rfl
      | inr k => fin_cases k <;> rfl
    have hgv : 0 < gramVol (Sum.elim (v ∘ r₀) (pairVec (v i₀) (v j₀))) := by
      rw [hcomp, gramVol_comp_equiv, gramVol_pos_iff]
      exact hb_li
    exact mul_pos (mul_pos (mul_pos (hb_pos _) (hb_pos _))
      (Finset.prod_pos fun t _ => hb_pos _)) hgv
  have hsum_eq : dotProduct a (Mmat d m v a *ᵥ a) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin d → Fin m,
        a i * a j * (∏ t : Fin d, a (r t)) *
          gramVol (Sum.elim (v ∘ r) (pairVec (v i) (v j))) := by
    simp only [dotProduct, mulVec, Mmat, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun r _ => by ring
  rw [hsum_eq]
  have h1 : a i₀ * a j₀ * (∏ t : Fin d, a (r₀ t)) *
      gramVol (Sum.elim (v ∘ r₀) (pairVec (v i₀) (v j₀))) ≤
      ∑ r : Fin d → Fin m, a i₀ * a j₀ * (∏ t : Fin d, a (r t)) *
        gramVol (Sum.elim (v ∘ r) (pairVec (v i₀) (v j₀))) :=
    Finset.single_le_sum (fun r _ => hterm_nonneg i₀ j₀ r) (Finset.mem_univ r₀)
  have h2 : (∑ r : Fin d → Fin m, a i₀ * a j₀ * (∏ t : Fin d, a (r t)) *
      gramVol (Sum.elim (v ∘ r) (pairVec (v i₀) (v j₀)))) ≤
      ∑ j : Fin m, ∑ r : Fin d → Fin m, a i₀ * a j * (∏ t : Fin d, a (r t)) *
        gramVol (Sum.elim (v ∘ r) (pairVec (v i₀) (v j))) :=
    Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun r _ => hterm_nonneg i₀ j r) (Finset.mem_univ j₀)
  have h3 : (∑ j : Fin m, ∑ r : Fin d → Fin m, a i₀ * a j * (∏ t : Fin d, a (r t)) *
      gramVol (Sum.elim (v ∘ r) (pairVec (v i₀) (v j)))) ≤
      ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin d → Fin m, a i * a j * (∏ t : Fin d, a (r t)) *
        gramVol (Sum.elim (v ∘ r) (pairVec (v i) (v j))) :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun r _ => hterm_nonneg i j r) (Finset.mem_univ i₀)
  linarith

private lemma admissible_pos_col_sum {d m : ℕ} {v : Fin m → E (d + 2)} {a : Fin m → ℝ}
    (hadm : Admissible d m v a) (z : Fin m) :
    0 < ∑ p : Fin m, a p * Mmat d m v a p z := by
  have hvz : v z ≠ 0 := admissible_vec_ne_zero hadm z
  have hs_li : LinearIndepOn ℝ id ({v z} : Set (E (d + 2))) := by
    rw [linearIndepOn_singleton_iff]
    exact hvz
  let tset : Set (E (d + 2)) := insert (v z) (v '' { i : Fin m | 0 < a i })
  obtain ⟨s, hs_sub, hs_ge, ht_span, hs_li'⟩ :=
    exists_linearIndepOn_id_extension hs_li (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hs_top : Submodule.span ℝ s = ⊤ := by
    apply top_unique
    rw [← hadm.2.2.2, Submodule.span_le]
    exact (Set.subset_insert _ _).trans ht_span
  have hs_fin : s.Finite := (Set.toFinite _).subset hs_sub
  letI : Fintype s := hs_fin.fintype
  let B : Module.Basis s ℝ (E (d + 2)) :=
    Module.Basis.mk hs_li' (by simpa only [id_eq, Subtype.range_coe_subtype, Set.setOf_mem_eq] using hs_top.ge)
  have hcard : Fintype.card s = d + 2 := by
    have h1 := Module.finrank_eq_card_basis B
    rw [finrank_euclideanSpace_fin] at h1
    exact h1.symm
  let e₀ : Fin (d + 2) ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let vz_s : s := ⟨v z, hs_ge rfl⟩
  let e : Fin (d + 2) ≃ s :=
    (Equiv.swap (e₀.symm vz_s) (Fin.last (d + 1))).trans e₀
  have he_last : (e (Fin.last (d + 1))).1 = v z := by
    dsimp [e]
    simp [vz_s]
  have hpick : ∀ k : Fin (d + 1), ∃ i : Fin m, 0 < a i ∧ v i = (e k.castSucc).1 := by
    intro k
    have hne : e k.castSucc ≠ vz_s := by
      intro heq
      have h1 : k.castSucc = Fin.last (d + 1) := e.injective (heq.trans (Subtype.ext he_last.symm))
      have h2 := congr_arg Fin.val h1
      simp only [Fin.val_castSucc, Fin.val_last] at h2
      omega
    have hmem := hs_sub (e k.castSucc).2
    rcases Set.mem_insert_iff.mp hmem with hEq | hImg
    · exact (hne (Subtype.ext hEq)).elim
    · obtain ⟨i, hi, hvi⟩ := hImg
      exact ⟨i, hi, hvi⟩
  let r₀ : Fin d → Fin m := fun t => (hpick ⟨t.val, by omega⟩).choose
  let p₀ : Fin m := (hpick ⟨d, by omega⟩).choose
  have hpos_term : 0 < a p₀ * (∏ t : Fin d, a (r₀ t)) *
      gramVol (Sum.elim (v ∘ r₀) (pairVec (v p₀) (v z))) := by
    let eqv : Fin d ⊕ Fin 2 ≃ Fin (d + 2) :=
      { toFun := fun x => match x with
          | Sum.inl t => ⟨t.val, by omega⟩
          | Sum.inr k => if k = 0 then ⟨d, by omega⟩ else Fin.last (d + 1)
        invFun := fun k =>
          if h : k.val < d then Sum.inl ⟨k.val, h⟩
          else if k.val = d then Sum.inr 0 else Sum.inr 1
        left_inv := fun x => by
          cases x with
          | inl t => simp [t.2]
          | inr k => fin_cases k <;> simp [Fin.last]
        right_inv := fun k => by
          by_cases h1 : k.val < d
          · simp [h1]
          · by_cases h2 : k.val = d
            · simp [h1, h2, Fin.ext_iff]
            · have h3 : k.val = d + 1 := by omega
              simp [h1, h2, Fin.ext_iff, Fin.last, h3] }
    have hcomp : Sum.elim (v ∘ r₀) (pairVec (v p₀) (v z)) =
        (fun x : s => (x : E (d + 2))) ∘ e ∘ eqv := by
      funext x
      cases x with
      | inl t => exact (hpick ⟨t.val, by omega⟩).choose_spec.2
      | inr k =>
        fin_cases k
        · exact (hpick ⟨d, by omega⟩).choose_spec.2
        · exact he_last.symm
    have hgv : 0 < gramVol (Sum.elim (v ∘ r₀) (pairVec (v p₀) (v z))) := by
      rw [hcomp, ← Function.comp_assoc, gramVol_comp_equiv _ eqv, gramVol_comp_equiv _ e, gramVol_pos_iff]
      exact hs_li'
    exact mul_pos (mul_pos (hpick ⟨d, by omega⟩).choose_spec.1
      (Finset.prod_pos fun t _ => (hpick ⟨t.val, by omega⟩).choose_spec.1)) hgv
  have hterm_nonneg : ∀ p : Fin m, ∀ r : Fin d → Fin m,
      0 ≤ a p * (∏ t : Fin d, a (r t)) *
        gramVol (Sum.elim (v ∘ r) (pairVec (v p) (v z))) := fun p r =>
    mul_nonneg (mul_nonneg (hadm.2.1 p) (Finset.prod_nonneg fun t _ => hadm.2.1 (r t)))
      (gramVol_nonneg _)
  have hsum_eq : ∑ p : Fin m, a p * Mmat d m v a p z =
      ∑ p : Fin m, ∑ r : Fin d → Fin m,
        a p * (∏ t : Fin d, a (r t)) *
          gramVol (Sum.elim (v ∘ r) (pairVec (v p) (v z))) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Mmat, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hsum_eq]
  have h1 : a p₀ * (∏ t : Fin d, a (r₀ t)) *
      gramVol (Sum.elim (v ∘ r₀) (pairVec (v p₀) (v z))) ≤
      ∑ r : Fin d → Fin m, a p₀ * (∏ t : Fin d, a (r t)) *
        gramVol (Sum.elim (v ∘ r) (pairVec (v p₀) (v z))) :=
    Finset.single_le_sum (fun r _ => hterm_nonneg p₀ r) (Finset.mem_univ r₀)
  have h2 : (∑ r : Fin d → Fin m, a p₀ * (∏ t : Fin d, a (r t)) *
      gramVol (Sum.elim (v ∘ r) (pairVec (v p₀) (v z)))) ≤
      ∑ p : Fin m, ∑ r : Fin d → Fin m, a p * (∏ t : Fin d, a (r t)) *
        gramVol (Sum.elim (v ∘ r) (pairVec (v p) (v z))) :=
    Finset.single_le_sum
      (fun p _ => Finset.sum_nonneg fun r _ => hterm_nonneg p r) (Finset.mem_univ p₀)
  linarith

private lemma hr_deg1_zero (m : ℕ) (v : Fin m → E 2) (a : Fin m → ℝ)
    (hadm : Admissible 0 m v a) :
    StrictHR (Mmat 0 m v a) a := by
  have hm : 2 ≤ m := admissible_card_ge hadm
  have hm0 : 0 < m := by omega
  have hv_ne : ∀ i : Fin m, v i ≠ 0 := admissible_vec_ne_zero hadm
  have hnorm_pos : ∀ i : Fin m, 0 < ‖v i‖ := fun i => norm_pos_iff.mpr (hv_ne i)
  let sgn : Fin m → ℝ := fun i =>
    if 0 < v i 1 ∨ (v i 1 = 0 ∧ 0 < v i 0) then 1 else -1
  have hsgn_abs : ∀ i, |sgn i| = 1 := fun i => by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_sq : ∀ i, sgn i * sgn i = 1 := fun i => by dsimp [sgn]; split_ifs <;> norm_num
  let u : Fin m → E 2 := fun i => (sgn i / ‖v i‖) • v i
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i => by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_div, hsgn_abs, abs_of_pos (hnorm_pos i),
      div_mul_cancel₀ _ (hnorm_pos i).ne']
  have hu_sq : ∀ i, u i 0 ^ 2 + u i 1 ^ 2 = 1 := fun i => by
    have h1 := EuclideanSpace.norm_sq_eq (u i)
    rw [hu_norm i, one_pow, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  have hu_y_nonneg : ∀ i, 0 ≤ u i 1 := fun i => by
    have hvy : u i 1 = (sgn i / ‖v i‖) * v i 1 := rfl
    rw [hvy]
    dsimp [sgn]
    split_ifs with h
    · rcases h with h1 | ⟨h1, _⟩
      · exact mul_nonneg (div_nonneg zero_le_one (hnorm_pos i).le) h1.le
      · rw [h1, mul_zero]
    · push Not at h
      have h1 : v i 1 ≤ 0 := h.1
      have hneg : (-1 : ℝ) / ‖v i‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (hnorm_pos i).le
      exact mul_nonneg_of_nonpos_of_nonpos hneg h1
  have hu_x_of_y0 : ∀ i, u i 1 = 0 → u i 0 = 1 := by
    intro i hy0
    have hvy : (sgn i / ‖v i‖) * v i 1 = 0 := hy0
    have hcoef : sgn i / ‖v i‖ ≠ 0 :=
      div_ne_zero (by dsimp [sgn]; split_ifs <;> norm_num) (hnorm_pos i).ne'
    have hvi1 : v i 1 = 0 := (mul_eq_zero.mp hvy).resolve_left hcoef
    have hvi0_ne : v i 0 ≠ 0 := by
      intro hvi0
      apply hv_ne i
      ext k; fin_cases k <;> assumption
    have hux : u i 0 = (sgn i / ‖v i‖) * v i 0 := rfl
    have hux_pos : 0 < u i 0 := by
      rw [hux]
      dsimp [sgn]
      split_ifs with h
      · rcases h with h1 | ⟨_, h2⟩
        · linarith
        · exact mul_pos (div_pos zero_lt_one (hnorm_pos i)) h2
      · push Not at h
        have hlt : v i 0 < 0 := lt_of_le_of_ne (h.2 hvi1) hvi0_ne
        exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num) (hnorm_pos i)) hlt
    have hsq1 : u i 0 ^ 2 = 1 := by nlinarith [hu_sq i, hy0]
    nlinarith
  let θ : Fin m → ℝ := fun i => Real.arccos (u i 0)
  have hθ_cos : ∀ i, Real.cos (θ i) = u i 0 := fun i => by
    have hle : u i 0 ^ 2 ≤ 1 := by nlinarith [hu_sq i, sq_nonneg (u i 1)]
    exact Real.cos_arccos (by nlinarith) (by nlinarith)
  have hθ_sin : ∀ i, Real.sin (θ i) = u i 1 := fun i => by
    rw [Real.sin_arccos]
    have h1 : 1 - u i 0 ^ 2 = u i 1 ^ 2 := by linarith [hu_sq i]
    rw [h1, Real.sqrt_sq (hu_y_nonneg i)]
  have hθ_bounds : ∀ i, 0 ≤ θ i ∧ θ i < Real.pi := fun i => by
    refine ⟨Real.arccos_nonneg _, lt_of_le_of_ne (Real.arccos_le_pi _) ?_⟩
    intro hpi
    have hcos : u i 0 = -1 := by rw [← hθ_cos i, hpi, Real.cos_pi]
    have hsin : u i 1 = 0 := by rw [← hθ_sin i, hpi, Real.sin_pi]
    linarith [hu_x_of_y0 i hsin]
  have hθ_inj : Function.Injective θ := by
    intro i j heq
    by_contra hne
    have hu_eq : u i = u j := by
      ext k; fin_cases k
      · change u i 0 = u j 0; rw [← hθ_cos i, ← hθ_cos j, heq]
      · change u i 1 = u j 1; rw [← hθ_sin i, ← hθ_sin j, heq]
    have hli := linearIndepOn_pair_iff hadm.1 hne
    have hzero : (sgn i / ‖v i‖) • pairVec (v i) (v j) 0 +
        (-(sgn j / ‖v j‖)) • pairVec (v i) (v j) 1 = 0 := by
      simp only [pairVec, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, neg_smul]
      exact sub_eq_zero.mpr hu_eq
    have hsum : ∑ k : Fin 2, (if k = 0 then sgn i / ‖v i‖ else -(sgn j / ‖v j‖)) •
        pairVec (v i) (v j) k = 0 := by
      rw [Fin.sum_univ_two]; simpa using hzero
    have h0 := Fintype.linearIndependent_iff.mp hli _ hsum 0
    simp only [↓reduceIte] at h0
    have hne0 : sgn i / ‖v i‖ ≠ 0 :=
      div_ne_zero (by dsimp [sgn]; split_ifs <;> norm_num) (hnorm_pos i).ne'
    exact hne0 h0
  let e : Equiv.Perm (Fin m) := Tuple.sort θ
  let φ : Fin m → ℝ := θ ∘ e
  have hφ_mono : StrictMono φ :=
    (Tuple.monotone_sort θ).strictMono_of_injective (hθ_inj.comp e.injective)
  have hφ_0 : 0 ≤ φ ⟨0, hm0⟩ := (hθ_bounds _).1
  have hφ_lt : φ ⟨m - 1, by omega⟩ < Real.pi := (hθ_bounds _).2
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => Real.sin |φ i - φ j|
  have hM_entry : ∀ i j : Fin m,
      Mmat 0 m v a (e i) (e j) = ‖v (e i)‖ * ‖v (e j)‖ * A i j := by
    intro i j
    have hM0 : Mmat 0 m v a (e i) (e j) = gramVol (pairVec (v (e i)) (v (e j))) := by
      simp only [Mmat, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
        Fin.prod_univ_zero, one_mul]
      let eq0 : Fin 0 ⊕ Fin 2 ≃ Fin 2 := Equiv.emptySum (Fin 0) (Fin 2)
      have hcomp : Sum.elim (v ∘ (default : Fin 0 → Fin m)) (pairVec (v (e i)) (v (e j))) =
          pairVec (v (e i)) (v (e j)) ∘ eq0 := by
        funext x; cases x with | inl t => exact Fin.elim0 t | inr k => rfl
      rw [hcomp, gramVol_comp_equiv]
    rw [hM0]
    unfold pairVec
    rw [gramVol_pair_two]
    have hv_eq : ∀ r : Fin m, v r = (sgn r * ‖v r‖) • u r := fun r => by
      dsimp [u]
      rw [smul_smul, show sgn r * ‖v r‖ * (sgn r / ‖v r‖) = (sgn r * sgn r) * (‖v r‖ / ‖v r‖) by ring,
        hsgn_sq r, div_self (hnorm_pos r).ne', one_mul, one_smul]
    have hdet : v (e i) 0 * v (e j) 1 - v (e i) 1 * v (e j) 0 =
        sgn (e i) * sgn (e j) * (‖v (e i)‖ * ‖v (e j)‖) * Real.sin (φ j - φ i) := by
      conv_lhs => rw [hv_eq (e i), hv_eq (e j)]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [← hθ_cos (e i), ← hθ_cos (e j), ← hθ_sin (e i), ← hθ_sin (e j), Real.sin_sub]
      dsimp [φ]
      ring
    rw [hdet, abs_mul, abs_mul, abs_mul, hsgn_abs, hsgn_abs, one_mul, one_mul,
      abs_of_pos (mul_pos (hnorm_pos _) (hnorm_pos _))]
    congr 1
    have hlt_pi : |φ i - φ j| < Real.pi := by
      rw [abs_lt]
      have hbi := hθ_bounds (e i)
      have hbj := hθ_bounds (e j)
      dsimp [φ]
      constructor <;> linarith
    dsimp [A]
    have hsin_nn : 0 ≤ Real.sin |φ i - φ j| :=
      Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) hlt_pi.le
    by_cases hle : φ i ≤ φ j
    · have h1 : |φ i - φ j| = φ j - φ i := by
        rw [abs_of_nonpos (by linarith : φ i - φ j ≤ 0)]; ring
      rw [h1] at hsin_nn ⊢
      exact abs_of_nonneg hsin_nn
    · push Not at hle
      have h1 : |φ i - φ j| = φ i - φ j := abs_of_pos (by linarith)
      rw [h1] at hsin_nn ⊢
      rw [show φ j - φ i = -(φ i - φ j) by ring, Real.sin_neg, abs_neg]
      exact abs_of_nonneg hsin_nn
  have hAsym : A.IsSymm := by
    ext i j; simp [A, abs_sub_comm]
  have hquad_transfer : ∀ x y : Fin m → ℝ,
      dotProduct x (Mmat 0 m v a *ᵥ y) =
        dotProduct (fun i => x (e i) * ‖v (e i)‖) (A *ᵥ (fun j => y (e j) * ‖v (e j)‖)) := by
    intro x y
    simp only [dotProduct, mulVec]
    rw [← Fintype.sum_equiv e (fun i => x (e i) * ∑ j, Mmat 0 m v a (e i) j * y j) _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fintype.sum_equiv e (fun j => Mmat 0 m v a (e i) (e j) * y (e j)) _ (fun _ => rfl),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hM_entry i j]; ring
  let δ := circleGap hm φ
  have hδ_pos : ∀ k, 0 < δ k := fun k => (circleGap_pos hm hφ_0 hφ_mono hφ_lt k).1
  have hδ_sum : ∑ k : Fin m, δ k = Real.pi := circleGap_sum hm φ
  obtain ⟨T, hTinj, hTeq⟩ := quad_diag_circle m hm δ hδ_pos hδ_sum
  have ha_pos := admissible_pos_quad hadm
  refine ⟨ha_pos, fun d hd_ne hd_orth => ?_⟩
  let xa : Fin m → ℝ := fun i => a (e i) * ‖v (e i)‖
  let xd : Fin m → ℝ := fun i => d (e i) * ‖v (e i)‖
  let ya : Fin m → ℝ := A *ᵥ xa
  let yd : Fin m → ℝ := A *ᵥ xd
  have hxa_pos : 0 < dotProduct xa ya := by
    simpa [xa, ya, hquad_transfer a a] using ha_pos
  have hxad_zero : dotProduct xa yd = 0 := by
    simpa [xa, yd, hquad_transfer a d] using hd_orth
  let u0 : Fin m → ℝ := T ya
  let w0 : Fin m → ℝ := T yd
  let idx0 : Fin m := ⟨0, hm0⟩
  have hu0_quad : -(u0 idx0) ^ 2 + ∑ j ∈ Finset.univ.erase idx0, (u0 j) ^ 2 = -2 * dotProduct xa ya := by
    rw [← hTeq ya]
    exact (circle_inv_and_quad hm hφ_0 hφ_mono hφ_lt xa).2
  have hw0_quad : -(w0 idx0) ^ 2 + ∑ j ∈ Finset.univ.erase idx0, (w0 j) ^ 2 = -2 * dotProduct xd yd := by
    rw [← hTeq yd]
    exact (circle_inv_and_quad hm hφ_0 hφ_mono hφ_lt xd).2
  have hpolar : -(u0 idx0 * w0 idx0) + ∑ j ∈ Finset.univ.erase idx0, u0 j * w0 j = 0 := by
    have hplus := (circle_inv_and_quad hm hφ_0 hφ_mono hφ_lt (xa + xd)).2
    have hminus := (circle_inv_and_quad hm hφ_0 hφ_mono hφ_lt (xa - xd)).2
    rw [mulVec_add, hTeq (ya + yd), map_add] at hplus
    rw [mulVec_sub, hTeq (ya - yd), map_sub] at hminus
    have hsym_ad : dotProduct xd ya = dotProduct xa yd := by
      dsimp [ya, yd]; rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hAsym.eq]
    have hdiff_rhs : -2 * dotProduct (xa + xd) (ya + yd) - (-2 * dotProduct (xa - xd) (ya - yd)) = 0 := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, sub_dotProduct, dotProduct_sub,
        dotProduct_sub, hsym_ad, hxad_zero]
      ring
    have hdiff_lhs :
        (-(u0 idx0 + w0 idx0) ^ 2 + ∑ j ∈ Finset.univ.erase idx0, (u0 j + w0 j) ^ 2) -
        (-(u0 idx0 - w0 idx0) ^ 2 + ∑ j ∈ Finset.univ.erase idx0, (u0 j - w0 j) ^ 2) =
        4 * (-(u0 idx0 * w0 idx0) + ∑ j ∈ Finset.univ.erase idx0, u0 j * w0 j) := by
      have hsub : ∑ j ∈ Finset.univ.erase idx0, (u0 j + w0 j) ^ 2 -
          ∑ j ∈ Finset.univ.erase idx0, (u0 j - w0 j) ^ 2 =
          ∑ j ∈ Finset.univ.erase idx0, 4 * (u0 j * w0 j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [← Finset.mul_sum] at hsub
      linarith
    have h1 : (-(u0 idx0 + w0 idx0) ^ 2 + ∑ j ∈ Finset.univ.erase idx0, (u0 j + w0 j) ^ 2) =
        -2 * dotProduct (xa + xd) (ya + yd) := hplus
    have h2 : (-(u0 idx0 - w0 idx0) ^ 2 + ∑ j ∈ Finset.univ.erase idx0, (u0 j - w0 j) ^ 2) =
        -2 * dotProduct (xa - xd) (ya - yd) := hminus
    linarith
  have hu_lt : ∑ j ∈ Finset.univ.erase idx0, (u0 j) ^ 2 < (u0 idx0) ^ 2 := by linarith
  have hu0_pos : 0 < (u0 idx0) ^ 2 := by
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase idx0, (u0 j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hcs : (u0 idx0 * w0 idx0) ^ 2 ≤
      (∑ j ∈ Finset.univ.erase idx0, (u0 j) ^ 2) * (∑ j ∈ Finset.univ.erase idx0, (w0 j) ^ 2) := by
    rw [show u0 idx0 * w0 idx0 = ∑ j ∈ Finset.univ.erase idx0, u0 j * w0 j by linarith]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hw_pos : 0 < ∑ j ∈ Finset.univ.erase idx0, (w0 j) ^ 2 := by
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase idx0, (w0 j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hnn fun hzero => ?_
    have hw_all0 : ∀ j ∈ Finset.univ.erase idx0, w0 j = 0 := fun j hj => by
      have hle := Finset.single_le_sum (fun k _ => sq_nonneg (w0 k)) hj
      nlinarith
    have hw_idx0 : w0 idx0 = 0 := by
      have hsum0 : ∑ j ∈ Finset.univ.erase idx0, u0 j * w0 j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hw_all0 j hj, mul_zero]
      have hmul0 : u0 idx0 * w0 idx0 = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left (fun h => by nlinarith)
    have hw0_eq : T yd = 0 := by
      funext j
      by_cases hj : j = idx0
      · rw [hj]; exact hw_idx0
      · exact hw_all0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have hyd0 : yd = 0 := hTinj (hw0_eq.trans (map_zero T).symm)
    have hxd0 : xd = 0 := by
      funext k
      have hinv := (circle_inv_and_quad hm hφ_0 hφ_mono hφ_lt xd).1 k
      change yd (nextIdx m hm0 k) / Real.sin (circleGap hm φ k) +
        yd (prevIdx m hm0 k) / Real.sin (circleGap hm φ (prevIdx m hm0 k)) -
        (Real.cos (circleGap hm φ k) / Real.sin (circleGap hm φ k) +
          Real.cos (circleGap hm φ (prevIdx m hm0 k)) / Real.sin (circleGap hm φ (prevIdx m hm0 k))) *
          yd k = 2 * xd k at hinv
      rw [hyd0] at hinv
      simp only [Pi.zero_apply, zero_div, add_zero, mul_zero, sub_zero] at hinv
      change xd k = 0
      linarith [hinv]
    apply hd_ne
    funext i
    have hk := congr_fun hxd0 (e.symm i)
    simp only [xd, Equiv.apply_symm_apply, Pi.zero_apply] at hk
    exact (mul_eq_zero.mp hk).resolve_right (hnorm_pos i).ne'
  have hstrict : (u0 idx0) ^ 2 * (w0 idx0) ^ 2 <
      (u0 idx0) ^ 2 * (∑ j ∈ Finset.univ.erase idx0, (w0 j) ^ 2) := by
    have hmul_lt := mul_lt_mul_of_pos_right hu_lt hw_pos
    nlinarith
  have hwd_pos : 0 < -(w0 idx0) ^ 2 + ∑ j ∈ Finset.univ.erase idx0, (w0 j) ^ 2 := by
    have hlt_sq : (w0 idx0) ^ 2 < ∑ j ∈ Finset.univ.erase idx0, (w0 j) ^ 2 :=
      lt_of_mul_lt_mul_left hstrict hu0_pos.le
    linarith
  have hfinal : dotProduct xd yd < 0 := by linarith
  rwa [hquad_transfer d d]

private noncomputable def Mp (d m : ℕ) (v : Fin m → E (d + 3)) (a : Fin m → ℝ) (p : Fin m) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    a p * ∑ r : Fin d → Fin m, (∏ t : Fin d, a (r t)) *
      gramVol (Sum.elim (fun _ : Fin 1 => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j))))

private lemma Mmat_eq_sum_Mp (d m : ℕ) (v : Fin m → E (d + 3)) (a : Fin m → ℝ) :
    Mmat (d + 1) m v a = ∑ p : Fin m, Mp d m v a p := by
  ext i j
  simp only [Mmat, Mp, Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum]
  let eqv : (Fin m × (Fin d → Fin m)) ≃ (Fin (d + 1) → Fin m) :=
    (Fin.consEquiv (fun _ : Fin (d + 1) => Fin m))
  rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv eqv _ _]
  rintro ⟨p, r⟩
  have hprod : (∏ t : Fin (d + 1), a (eqv (p, r) t)) = a p * ∏ t : Fin d, a (r t) := by
    simpa [eqv] using Fin.prod_univ_succ (fun t : Fin (d + 1) => a (eqv (p, r) t))
  let eq2 : Fin 1 ⊕ (Fin d ⊕ Fin 2) ≃ Fin (d + 1) ⊕ Fin 2 :=
    { toFun := fun x => match x with
        | Sum.inl _ => Sum.inl 0
        | Sum.inr (Sum.inl t) => Sum.inl t.succ
        | Sum.inr (Sum.inr k) => Sum.inr k
      invFun := fun x => match x with
        | Sum.inl t => Fin.cases (Sum.inl 0) (fun s => Sum.inr (Sum.inl s)) t
        | Sum.inr k => Sum.inr (Sum.inr k)
      left_inv := fun x => by
        cases x with
        | inl u => fin_cases u; rfl
        | inr y => cases y with | inl t => simp | inr k => rfl
      right_inv := fun x => by
        cases x with
        | inl t => refine Fin.cases ?_ ?_ t <;> simp
        | inr k => rfl }
  have hcomp : Sum.elim (fun _ : Fin 1 => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j))) =
      Sum.elim (v ∘ eqv (p, r)) (pairVec (v i) (v j)) ∘ eq2 := by
    funext x
    cases x with
    | inl u => rfl
    | inr y => cases y with | inl t => rfl | inr k => rfl
  change a p * ((∏ t, a (r t)) * gramVol (Sum.elim (fun _ => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j))))) =
    (∏ t, a (eqv (p, r) t)) * gramVol (Sum.elim (v ∘ eqv (p, r)) (pairVec (v i) (v j)))
  rw [hprod, hcomp, gramVol_comp_equiv, mul_assoc]

private lemma Mp_mulVec_a (d m : ℕ) (v : Fin m → E (d + 3)) (a : Fin m → ℝ) (p i : Fin m) :
    (Mp d m v a p *ᵥ a) i = a p * Mmat (d + 1) m v a p i := by
  simp only [mulVec, dotProduct, Mp, Mmat, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  let eqv : (Fin m × (Fin d → Fin m)) ≃ (Fin (d + 1) → Fin m) :=
    (Fin.consEquiv (fun _ : Fin (d + 1) => Fin m))
  rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv eqv _ _]
  rintro ⟨j, r⟩
  have hprod : (∏ t : Fin (d + 1), a (eqv (j, r) t)) = a j * ∏ t : Fin d, a (r t) := by
    simpa [eqv] using Fin.prod_univ_succ (fun t : Fin (d + 1) => a (eqv (j, r) t))
  let eq2 : Fin 1 ⊕ (Fin d ⊕ Fin 2) ≃ Fin (d + 1) ⊕ Fin 2 :=
    { toFun := fun x => match x with
        | Sum.inl _ => Sum.inr 0
        | Sum.inr (Sum.inl t) => Sum.inl t.succ
        | Sum.inr (Sum.inr k) => if k = 0 then Sum.inr 1 else Sum.inl 0
      invFun := fun x => match x with
        | Sum.inl t => Fin.cases (Sum.inr (Sum.inr 1)) (fun s => Sum.inr (Sum.inl s)) t
        | Sum.inr k => if k = 0 then Sum.inl 0 else Sum.inr (Sum.inr 0)
      left_inv := fun x => by
        cases x with
        | inl u => fin_cases u; rfl
        | inr y => cases y with | inl t => simp | inr k => fin_cases k <;> rfl
      right_inv := fun x => by
        cases x with
        | inl t => refine Fin.cases ?_ ?_ t <;> simp
        | inr k => fin_cases k <;> rfl }
  have hcomp : Sum.elim (fun _ : Fin 1 => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j))) =
      Sum.elim (v ∘ eqv (j, r)) (pairVec (v p) (v i)) ∘ eq2 := by
    funext x
    cases x with
    | inl u => rfl
    | inr y => cases y with | inl t => rfl | inr k => fin_cases k <;> rfl
  change a p * ((∏ t, a (r t)) *
      gramVol (Sum.elim (fun _ => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j))))) * a j =
    a p * ((∏ t, a (eqv (j, r) t)) * gramVol (Sum.elim (v ∘ eqv (j, r)) (pairVec (v p) (v i))))
  rw [hprod, hcomp, gramVol_comp_equiv]
  ring

private lemma Mp_compress {d m : ℕ} {v : Fin m → E (d + 3)} {a : Fin m → ℝ}
    (hadm : Admissible (d + 1) m v a) (p : Fin m) (hap : 0 < a p) :
    ∃ (m' : ℕ) (w : Fin m' → E (d + 2)) (a' : Fin m' → ℝ)
      (comp : (Fin m → ℝ) → (Fin m' → ℝ)),
      Admissible d m' w a' ∧
      comp a = a' ∧
      (∀ x y : Fin m → ℝ,
        dotProduct x (Mp d m v a p *ᵥ y) =
          a p * ‖v p‖ * dotProduct (comp x) (Mmat d m' w a' *ᵥ comp y)) ∧
      (∀ x : Fin m → ℝ, comp x = 0 → ∀ q : Fin m, q ≠ p →
        ∑ i ∈ Finset.univ.filter (fun i => v i ∈ Submodule.span ℝ ({v p, v q} : Set (E (d + 3)))),
          x i * gramVol (pairVec (v p) (v i)) = 0) := by
  have hvp : v p ≠ 0 := admissible_vec_ne_zero hadm p
  let Lp : Submodule ℝ (E (d + 3)) := Submodule.span ℝ ({v p} : Set (E (d + 3)))
  let Wp : Submodule ℝ (E (d + 3)) := Lpᗮ
  have hfinrank_Wp : Module.finrank ℝ Wp = d + 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal Lp
    have h1 : Module.finrank ℝ Lp = 1 := finrank_span_singleton hvp
    rw [finrank_euclideanSpace_fin, h1] at hsum
    change 1 + Module.finrank ℝ Wp = d + 3 at hsum
    omega
  let bW : OrthonormalBasis (Fin (d + 2)) ℝ Wp :=
    (stdOrthonormalBasis ℝ Wp).reindex (finCongr hfinrank_Wp)
  let Φ : Wp ≃ₗᵢ[ℝ] E (d + 2) := bW.repr
  let π : E (d + 3) →ₗ[ℝ] E (d + 2) := Φ.toLinearMap.comp Wp.orthogonalProjectionOnto.toLinearMap
  have hπ_norm : ∀ x : E (d + 3), ‖π x‖ = ‖Wp.starProjection x‖ := fun x => by
    dsimp [π]
    rw [LinearIsometryEquiv.norm_map, Submodule.starProjection_apply]
    rfl
  have hπ_inner : ∀ x y : E (d + 3), inner ℝ (π x) (π y) = inner ℝ (Wp.starProjection x) (Wp.starProjection y) :=
    fun x y => by
      dsimp [π]
      rw [LinearIsometryEquiv.inner_map_map, Submodule.starProjection_apply, Submodule.starProjection_apply]
      rfl
  have hπ_vp : π (v p) = 0 := by
    have h0 : Wp.starProjection (v p) = 0 := by
      apply Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem Wp)
      rw [sub_zero]
      exact Submodule.le_orthogonal_orthogonal Lp (Submodule.subset_span rfl)
    have hn : ‖π (v p)‖ = 0 := by rw [hπ_norm, h0, norm_zero]
    exact norm_eq_zero.mp hn
  have hπ_ne_zero : ∀ i : Fin m, i ≠ p → π (v i) ≠ 0 := by
    intro i hip h0
    have hstar0 : Wp.starProjection (v i) = 0 :=
      norm_eq_zero.mp (by rw [← hπ_norm, h0, norm_zero])
    have hmem_orth : v i ∈ Wpᗮ := by
      simpa [hstar0] using Wp.sub_starProjection_mem_orthogonal (v i)
    have hmem_Lp : v i ∈ Lp := by
      rwa [Submodule.orthogonal_orthogonal] at hmem_orth
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_Lp
    have hli := linearIndepOn_pair_iff hadm.1 hip.symm
    have hcomb : ∑ k : Fin 2, (if k = 0 then c else -1) • pairVec (v p) (v i) k = 0 := by
      rw [Fin.sum_univ_two]
      simp [pairVec, hc]
    have h1 := Fintype.linearIndependent_iff.mp hli _ hcomb 1
    simp at h1
  have hπ_span_iff : ∀ {i q : Fin m}, i ≠ p → q ≠ p →
      (Submodule.span ℝ ({π (v i)} : Set (E (d + 2))) = Submodule.span ℝ ({π (v q)} : Set (E (d + 2))) ↔
       v i ∈ Submodule.span ℝ ({v p, v q} : Set (E (d + 3)))) := by
    intro i q hip hqp
    have hker : ∀ x : E (d + 3), π x = 0 ↔ x ∈ Lp := fun x => by
      constructor
      · intro hx0
        have hs0 : Wp.starProjection x = 0 := norm_eq_zero.mp (by rw [← hπ_norm, hx0, norm_zero])
        have hm : x ∈ Wpᗮ := by simpa [hs0] using Wp.sub_starProjection_mem_orthogonal x
        rwa [Submodule.orthogonal_orthogonal] at hm
      · intro hxm
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxm
        rw [map_smul, hπ_vp, smul_zero]
    constructor
    · intro hsp
      have hmem : π (v i) ∈ Submodule.span ℝ ({π (v q)} : Set (E (d + 2))) := by
        rw [← hsp]; exact Submodule.subset_span rfl
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hsub0 : π (v i - c • v q) = 0 := by rw [map_sub, map_smul, hc, sub_self]
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp ((hker _).mp hsub0)
      have hvi : v i = b • v p + c • v q := by
        have : v i - c • v q = b • v p := hb.symm
        calc v i = (v i - c • v q) + c • v q := by abel
          _ = b • v p + c • v q := by rw [this]
      rw [hvi]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · intro hmem
      rw [Submodule.mem_span_pair] at hmem
      obtain ⟨b, c, hbc⟩ := hmem
      have hπi : π (v i) = c • π (v q) := by
        rw [← hbc, map_add, map_smul, map_smul, hπ_vp, smul_zero, zero_add]
      have hcne : c ≠ 0 := fun hc0 => hπ_ne_zero i hip (by rw [hπi, hc0, zero_smul])
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem, hπi]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        have hπq : π (v q) = c⁻¹ • π (v i) := by rw [hπi, smul_smul, inv_mul_cancel₀ hcne, one_smul]
        rw [hπq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  let U : Finset (Fin m) := Finset.univ.erase p
  let Planes : Finset (Submodule ℝ (E (d + 2))) :=
    U.image fun i => Submodule.span ℝ ({π (v i)} : Set (E (d + 2)))
  let m' : ℕ := Planes.card
  let eP : Fin m' ≃ { L : Submodule ℝ (E (d + 2)) // L ∈ Planes } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Planes)).symm
  have hrep : ∀ q : Fin m', ∃ i ∈ U, Submodule.span ℝ ({π (v i)} : Set (E (d + 2))) = (eP q).1 :=
    fun q => Finset.mem_image.mp (eP q).2
  let w : Fin m' → E (d + 2) := fun q =>
    let u := π (v (hrep q).choose)
    (‖u‖⁻¹) • u
  have hw_norm : ∀ q : Fin m', ‖w q‖ = 1 := fun q => by
    have hi_ne : (hrep q).choose ≠ p := (Finset.mem_erase.mp (hrep q).choose_spec.1).1
    have hne : π (v (hrep q).choose) ≠ 0 := hπ_ne_zero _ hi_ne
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hw_span : ∀ q : Fin m', Submodule.span ℝ ({w q} : Set (E (d + 2))) = (eP q).1 := fun q => by
    have hi_ne : (hrep q).choose ≠ p := (Finset.mem_erase.mp (hrep q).choose_spec.1).1
    have hne : π (v (hrep q).choose) ≠ 0 := hπ_ne_zero _ hi_ne
    have hinv : ‖π (v (hrep q).choose)‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hne)
    rw [← (hrep q).choose_spec.2]
    dsimp [w]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hinv) _
  let cls : (i : Fin m) → i ≠ p → Fin m' := fun i hip =>
    eP.symm ⟨Submodule.span ℝ ({π (v i)} : Set (E (d + 2))),
      Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩, rfl⟩⟩
  have hcls_eq : ∀ {i : Fin m} (hip : i ≠ p),
      ∃ σ : ℝ, π (v i) = σ • w (cls i hip) ∧ |σ| = ‖π (v i)‖ := by
    intro i hip
    have hmem : π (v i) ∈ Submodule.span ℝ ({w (cls i hip)} : Set (E (d + 2))) := by
      rw [hw_span]
      simp [cls, Submodule.subset_span]
    obtain ⟨σ, hσ⟩ := Submodule.mem_span_singleton.mp hmem
    refine ⟨σ, hσ.symm, ?_⟩
    have hn := congr_arg norm hσ.symm
    rw [norm_smul, Real.norm_eq_abs, hw_norm, mul_one] at hn
    exact hn.symm
  let comp : (Fin m → ℝ) → (Fin m' → ℝ) := fun x q =>
    ∑ i ∈ U.attach.filter (fun i => cls i.1 (Finset.mem_erase.mp i.2).1 = q),
      x i.1 * ‖π (v i.1)‖
  let a' : Fin m' → ℝ := comp a
  have hadm' : Admissible d m' w a' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S hScard
      by_cases h0 : S.card = 0
      · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty]
        exact linearIndepOn_empty ℝ w
      · by_cases h1 : S.card = 1
        · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h1
          have hne : w q ≠ 0 := fun h => by have := hw_norm q; rw [h, norm_zero] at this; norm_num at this
          rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
          exact hne
        · have h2 : S.card = 2 := by omega
          obtain ⟨q₁, q₂, hqne, rfl⟩ := Finset.card_eq_two.mp h2
          rw [Finset.coe_pair, linearIndepOn_iff]
          intro l hl hsum
          rw [Finsupp.mem_supported] at hl
          have hsupp : l.support ⊆ {q₁, q₂} := by
            intro x hx
            have := hl hx
            simpa using this
          have hsum2 : l q₁ • w q₁ + l q₂ • w q₂ = 0 := by
            rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum]
            rw [Finset.sum_subset hsupp (fun _ _ hx => by simp [Finsupp.notMem_support_iff.mp hx]),
              Finset.sum_pair hqne]
          by_contra hlne
          have h12 : l q₁ ≠ 0 ∨ l q₂ ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hlne
            ext q
            by_cases hq : q ∈ l.support
            · have := hsupp hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl <;> simp [hall]
            · exact Finsupp.notMem_support_iff.mp hq
          have hspan_eq : (eP q₁).1 = (eP q₂).1 := by
            rw [← hw_span q₁, ← hw_span q₂]
            have hne1 : l q₁ ≠ 0 := by
              rcases h12 with h | h
              · exact h
              · intro h0'; rw [h0', zero_smul, zero_add] at hsum2
                have hw2 : w q₂ ≠ 0 := fun hz => by have := hw_norm q₂; rw [hz, norm_zero] at this; norm_num at this
                exact (smul_eq_zero.mp hsum2).elim h hw2
            have hne2 : l q₂ ≠ 0 := by
              intro h0'; rw [h0', zero_smul, add_zero] at hsum2
              have hw1 : w q₁ ≠ 0 := fun hz => by have := hw_norm q₁; rw [hz, norm_zero] at this; norm_num at this
              exact (smul_eq_zero.mp hsum2).elim hne1 hw1
            have hw1_eq : w q₁ = (-(l q₂ / l q₁)) • w q₂ := by
              have h := eq_neg_of_add_eq_zero_left hsum2
              rw [← neg_smul] at h
              calc w q₁ = (l q₁)⁻¹ • (l q₁ • w q₁) := by rw [smul_smul, inv_mul_cancel₀ hne1, one_smul]
                _ = (l q₁)⁻¹ • ((-l q₂) • w q₂) := by rw [h]
                _ = (-(l q₂ / l q₁)) • w q₂ := by rw [smul_smul]; congr 1; ring
            rw [hw1_eq]
            exact Submodule.span_singleton_smul_eq
              (IsUnit.mk0 _ (neg_ne_zero.mpr (div_ne_zero hne2 hne1))) _
          exact hqne (eP.injective (Subtype.ext hspan_eq))
    · intro q
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hadm.2.1 i.1) (norm_nonneg _)
    · intro q₁ q₂ h1 h2
      have hzero_fiber : ∀ q : Fin m', a' q = 0 →
          ∃ (i : Fin m) (hip : i ≠ p), cls i hip = q ∧ a i = 0 := by
        intro q hq0
        let i₀ := (hrep q).choose
        have hi₀U : i₀ ∈ U := (hrep q).choose_spec.1
        have hi₀_ne : i₀ ≠ p := (Finset.mem_erase.mp hi₀U).1
        have hcls₀ : cls i₀ hi₀_ne = q := by
          dsimp [cls]
          apply eP.injective
          rw [Equiv.apply_symm_apply]
          exact Subtype.ext (hrep q).choose_spec.2
        have hmem : (⟨i₀, hi₀U⟩ : {i // i ∈ U}) ∈
            U.attach.filter (fun i => cls i.1 (Finset.mem_erase.mp i.2).1 = q) :=
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcls₀⟩
        have hle := Finset.single_le_sum
          (fun i _ => mul_nonneg (hadm.2.1 i.1) (norm_nonneg (π (v i.1)))) hmem
        have hprod0 : a i₀ * ‖π (v i₀)‖ = 0 := le_antisymm (hq0 ▸ hle) (mul_nonneg (hadm.2.1 i₀) (norm_nonneg _))
        have hai₀ : a i₀ = 0 := (mul_eq_zero.mp hprod0).resolve_right (norm_ne_zero_iff.mpr (hπ_ne_zero i₀ hi₀_ne))
        exact ⟨i₀, hi₀_ne, hcls₀, hai₀⟩
      obtain ⟨i₁, hi₁_ne, hcls₁, ha₁⟩ := hzero_fiber q₁ h1
      obtain ⟨i₂, hi₂_ne, hcls₂, ha₂⟩ := hzero_fiber q₂ h2
      have heq : i₁ = i₂ := hadm.2.2.1 i₁ i₂ ha₁ ha₂
      subst heq
      rw [← hcls₁, ← hcls₂]
    · rw [eq_top_iff]
      intro y _
      have hy_pre : ∃ x : E (d + 3), π x = y := by
        refine ⟨(Φ.symm y : E (d + 3)), ?_⟩
        dsimp [π]
        have hproj : Wp.orthogonalProjectionOnto (Φ.symm y : E (d + 3)) = Φ.symm y :=
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (Φ.symm y)
        rw [hproj, Φ.apply_symm_apply]
      obtain ⟨x, rfl⟩ := hy_pre
      have hx_span : x ∈ Submodule.span ℝ (v '' { i : Fin m | 0 < a i }) := by
        rw [hadm.2.2.2]; trivial
      have hmap : π x ∈ Submodule.map π (Submodule.span ℝ (v '' { i : Fin m | 0 < a i })) :=
        Submodule.mem_map_of_mem hx_span
      rw [Submodule.map_span] at hmap
      have hle_span : Submodule.span ℝ (π '' (v '' { i : Fin m | 0 < a i })) ≤
          Submodule.span ℝ (w '' { q : Fin m' | 0 < a' q }) := by
        rw [Submodule.span_le]
        rintro z ⟨u, ⟨i, hi_pos, rfl⟩, rfl⟩
        by_cases hip : i = p
        · subst hip; rw [hπ_vp]; exact Submodule.zero_mem _
        · let q := cls i hip
          obtain ⟨σ, hσ, _⟩ := hcls_eq hip
          have hq_pos : 0 < a' q := by
            have hiU : i ∈ U := Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩
            have hmem : (⟨i, hiU⟩ : {k // k ∈ U}) ∈
                U.attach.filter (fun k => cls k.1 (Finset.mem_erase.mp k.2).1 = q) :=
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩
            have hle := Finset.single_le_sum
              (fun k _ => mul_nonneg (hadm.2.1 k.1) (norm_nonneg (π (v k.1)))) hmem
            have hpos_i : 0 < a i * ‖π (v i)‖ :=
              mul_pos hi_pos (norm_pos_iff.mpr (hπ_ne_zero i hip))
            linarith
          rw [hσ]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, hq_pos, rfl⟩)
      exact hle_span hmap
  refine ⟨m', w, a', comp, hadm', rfl, ?_, ?_⟩
  · intro x y
    have hterm : ∀ (r : Fin d → Fin m) (i j : Fin m),
        gramVol (Sum.elim (fun _ : Fin 1 => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j)))) =
        if h : i ≠ p ∧ j ≠ p ∧ ∀ t, r t ≠ p then
          ‖v p‖ * (∏ t : Fin d, ‖π (v (r t))‖) * ‖π (v i)‖ * ‖π (v j)‖ *
            gramVol (Sum.elim (w ∘ fun t => cls (r t) (h.2.2 t))
              (pairVec (w (cls i h.1)) (w (cls j h.2.1))))
        else 0 := by
      intro r i j
      split_ifs with h
      · rw [gramVol_cons_proj (v p) hvp]
        have hgram_eq : gramVol (fun u : Fin d ⊕ Fin 2 =>
            Wp.starProjection (Sum.elim (v ∘ r) (pairVec (v i) (v j)) u)) =
            gramVol (fun u : Fin d ⊕ Fin 2 =>
              π (Sum.elim (v ∘ r) (pairVec (v i) (v j)) u)) := by
          unfold gramVol; congr 1; congr 1; ext u₁ u₂
          simp only [Matrix.gram_apply, hπ_inner]
        rw [hgram_eq]
        let σ : Fin d ⊕ Fin 2 → ℝ := fun u => match u with
          | Sum.inl t => (hcls_eq (h.2.2 t)).choose
          | Sum.inr k => if k = 0 then (hcls_eq h.1).choose else (hcls_eq h.2.1).choose
        have hsmul : (fun u : Fin d ⊕ Fin 2 => π (Sum.elim (v ∘ r) (pairVec (v i) (v j)) u)) =
            fun u => σ u • Sum.elim (w ∘ fun t => cls (r t) (h.2.2 t))
              (pairVec (w (cls i h.1)) (w (cls j h.2.1))) u := by
          funext u
          cases u with
          | inl t => exact (hcls_eq (h.2.2 t)).choose_spec.1
          | inr k =>
            fin_cases k
            · exact (hcls_eq h.1).choose_spec.1
            · exact (hcls_eq h.2.1).choose_spec.1
        rw [hsmul, gramVol_smul, Fintype.prod_sum_type, Fin.prod_univ_two]
        have h1 : ∀ t : Fin d, |σ (Sum.inl t)| = ‖π (v (r t))‖ := fun t => (hcls_eq (h.2.2 t)).choose_spec.2
        have h2 : |σ (Sum.inr 0)| = ‖π (v i)‖ := (hcls_eq h.1).choose_spec.2
        have h3 : |σ (Sum.inr 1)| = ‖π (v j)‖ := (hcls_eq h.2.1).choose_spec.2
        simp_rw [h1, h2, h3]
        ring
      · apply gramVol_eq_zero_of_not_linearIndependent
        intro hli
        apply h
        refine ⟨?_, ?_, ?_⟩
        · intro hip
          have hEq : Sum.elim (fun _ : Fin 1 => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j))) (Sum.inl 0) =
              Sum.elim (fun _ : Fin 1 => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j))) (Sum.inr (Sum.inr 0)) := by
            simp [pairVec, hip]
          exact absurd (hli.injective hEq) (by simp)
        · intro hjp
          have hEq : Sum.elim (fun _ : Fin 1 => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j))) (Sum.inl 0) =
              Sum.elim (fun _ : Fin 1 => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j))) (Sum.inr (Sum.inr 1)) := by
            simp [pairVec, hjp]
          exact absurd (hli.injective hEq) (by simp)
        · intro t hrt
          have hEq : Sum.elim (fun _ : Fin 1 => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j))) (Sum.inl 0) =
              Sum.elim (fun _ : Fin 1 => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j))) (Sum.inr (Sum.inl t)) := by
            simp [hrt]
          exact absurd (hli.injective hEq) (by simp)
    -- Expand LHS and restrict to U = univ.erase p
    let SubU := { i : Fin m // i ∈ U }
    let clsU : SubU → Fin m' := fun i => cls i.1 (Finset.mem_erase.mp i.2).1
    have hLHS : dotProduct x (Mp d m v a p *ᵥ y) =
        a p * ‖v p‖ * ∑ i : SubU, ∑ j : SubU, ∑ r : Fin d → SubU,
          (x i.1 * ‖π (v i.1)‖) * (y j.1 * ‖π (v j.1)‖) *
            (∏ t : Fin d, a (r t).1 * ‖π (v (r t).1)‖) *
            gramVol (Sum.elim (w ∘ fun t => clsU (r t)) (pairVec (w (clsU i)) (w (clsU j)))) := by
      have hpull : ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin d → Fin m,
          x i * (a p * ((∏ t, a (r t)) *
            gramVol (Sum.elim (fun _ : Fin 1 => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j))))) * y j) =
          a p * ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin d → Fin m,
            x i * y j * (∏ t, a (r t)) *
              gramVol (Sum.elim (fun _ : Fin 1 => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j)))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hLHS1 : dotProduct x (Mp d m v a p *ᵥ y) =
          a p * ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin d → Fin m,
            x i * y j * (∏ t, a (r t)) *
              gramVol (Sum.elim (fun _ : Fin 1 => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j)))) := by
        calc
          dotProduct x (Mp d m v a p *ᵥ y)
              = ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin d → Fin m,
                  x i * (a p * ((∏ t, a (r t)) *
                    gramVol (Sum.elim (fun _ : Fin 1 => v p) (Sum.elim (v ∘ r) (pairVec (v i) (v j))))) * y j) := by
                simp only [dotProduct, mulVec, Mp, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
          _ = _ := hpull
      rw [hLHS1, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      have hrestrict_i : ∀ f : Fin m → ℝ, f p = 0 → (∑ i : Fin m, f i) = ∑ i : SubU, f i.1 := by
        intro f hf
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p), hf, zero_add]
        exact (Finset.sum_coe_sort U f).symm
      rw [hrestrict_i _ (by
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => ?_
        rw [hterm r p j, dif_neg (by simp), mul_zero])]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, hrestrict_i _ (by
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hterm r i.1 p, dif_neg (by simp), mul_zero])]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      let goodR : Finset (Fin d → Fin m) := Finset.univ.filter fun r => ∀ t, r t ∈ U
      rw [← Finset.sum_subset (Finset.subset_univ goodR) (fun r _ hr => by
        have hnot : ¬ ∀ t, r t ≠ p := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r,
          fun t => Finset.mem_erase.mpr ⟨h t, Finset.mem_univ _⟩⟩)
        rw [hterm r i.1 j.1, dif_neg (by tauto), mul_zero])]
      refine (Finset.sum_bij (fun (r : Fin d → SubU) _ => fun t => (r t).1) ?_ ?_ ?_ ?_).symm
      · intro r _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => (r t).2⟩
      · intro r₁ _ r₂ _ h
        funext t; exact Subtype.ext (congr_fun h t)
      · intro r hr
        have hmem := (Finset.mem_filter.mp hr).2
        exact ⟨fun t => ⟨r t, hmem t⟩, Finset.mem_univ _, rfl⟩
      · intro r _
        have hi_ne : i.1 ≠ p := (Finset.mem_erase.mp i.2).1
        have hj_ne : j.1 ≠ p := (Finset.mem_erase.mp j.2).1
        have hr_ne : ∀ t, (r t).1 ≠ p := fun t => (Finset.mem_erase.mp (r t).2).1
        rw [hterm (fun t => (r t).1) i.1 j.1, dif_pos ⟨hi_ne, hj_ne, hr_ne⟩, Finset.prod_mul_distrib]
        dsimp [clsU]
        ring
    have hRHS : dotProduct (comp x) (Mmat d m' w a' *ᵥ comp y) =
        ∑ qi : Fin m', ∑ qj : Fin m', ∑ qr : Fin d → Fin m',
          comp x qi * comp y qj * (∏ t : Fin d, comp a (qr t)) *
            gramVol (Sum.elim (w ∘ qr) (pairVec (w qi) (w qj))) := by
      simp only [dotProduct, mulVec, Mmat, Matrix.of_apply, a', Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun qi _ => Finset.sum_congr rfl fun qj _ =>
        Finset.sum_congr rfl fun qr _ => by ring
    rw [hLHS, hRHS]
    congr 1
    -- Group sums over SubU by clsU
    have hfib : ∀ (f : SubU → ℝ) (g : Fin m' → ℝ),
        (∑ i : SubU, f i * g (clsU i)) =
        ∑ q : Fin m', (∑ i ∈ Finset.univ.filter (fun i : SubU => clsU i = q), f i) * g q := by
      intro f g
      rw [← Finset.sum_fiberwise_of_maps_to (g := clsU) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    have hcomp_eq : ∀ (z : Fin m → ℝ) (q : Fin m'),
        comp z q = ∑ i ∈ Finset.univ.filter (fun i : SubU => clsU i = q), z i.1 * ‖π (v i.1)‖ := by
      intro z q
      dsimp [comp]
      rw [← Finset.univ_eq_attach]
    have hfib_r : ∀ (qi qj : Fin m'),
        (∑ r : Fin d → SubU, (∏ t : Fin d, a (r t).1 * ‖π (v (r t).1)‖) *
          gramVol (Sum.elim (w ∘ fun t => clsU (r t)) (pairVec (w qi) (w qj)))) =
        ∑ qr : Fin d → Fin m', (∏ t : Fin d, comp a (qr t)) *
          gramVol (Sum.elim (w ∘ qr) (pairVec (w qi) (w qj))) := by
      intro qi qj
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin d → SubU => fun t => clsU (r t))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun qr _ => ?_
      have hcongr : ∑ r ∈ Finset.univ.filter (fun r : Fin d → SubU => (fun t => clsU (r t)) = qr),
          (∏ t : Fin d, a (r t).1 * ‖π (v (r t).1)‖) *
            gramVol (Sum.elim (w ∘ fun t => clsU (r t)) (pairVec (w qi) (w qj))) =
          (∑ r ∈ Finset.univ.filter (fun r : Fin d → SubU => (fun t => clsU (r t)) = qr),
            ∏ t : Fin d, a (r t).1 * ‖π (v (r t).1)‖) *
            gramVol (Sum.elim (w ∘ qr) (pairVec (w qi) (w qj))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [(Finset.mem_filter.mp hr).2]
      rw [hcongr]
      congr 1
      have hprod_sum : (∏ t : Fin d, comp a (qr t)) =
          ∑ r : (t : Fin d) → { i : SubU // clsU i = qr t },
            ∏ t : Fin d, a (r t).1.1 * ‖π (v (r t).1.1)‖ := by
        have h1 : ∀ t : Fin d, comp a (qr t) =
            ∑ i : { i : SubU // clsU i = qr t }, a i.1.1 * ‖π (v i.1.1)‖ := fun t => by
          rw [hcomp_eq a (qr t)]
          exact Finset.sum_subtype (Finset.univ.filter (fun i : SubU => clsU i = qr t))
            (fun _ => by simp) (fun i => a i.1 * ‖π (v i.1)‖)
        simp_rw [h1]
        exact Fintype.prod_sum (fun t (i : { i : SubU // clsU i = qr t }) => a i.1.1 * ‖π (v i.1.1)‖)
      rw [hprod_sum]
      refine Finset.sum_bij (fun (r : Fin d → SubU) hr => fun t => ⟨r t, congr_fun (Finset.mem_filter.mp hr).2 t⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro r₁ _ r₂ _ h
        funext t
        exact congr_arg Subtype.val (congr_fun h t)
      · intro f _
        exact ⟨fun t => (f t).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun t => (f t).2⟩, rfl⟩
    calc
      ∑ i : SubU, ∑ j : SubU, ∑ r : Fin d → SubU,
          (x i.1 * ‖π (v i.1)‖) * (y j.1 * ‖π (v j.1)‖) *
            (∏ t : Fin d, a (r t).1 * ‖π (v (r t).1)‖) *
            gramVol (Sum.elim (w ∘ fun t => clsU (r t)) (pairVec (w (clsU i)) (w (clsU j))))
          = ∑ i : SubU, (x i.1 * ‖π (v i.1)‖) *
              (∑ j : SubU, (y j.1 * ‖π (v j.1)‖) *
                (∑ r : Fin d → SubU, (∏ t : Fin d, a (r t).1 * ‖π (v (r t).1)‖) *
                  gramVol (Sum.elim (w ∘ fun t => clsU (r t)) (pairVec (w (clsU i)) (w (clsU j)))))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            conv_rhs => rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ qi : Fin m', comp x qi *
            (∑ j : SubU, (y j.1 * ‖π (v j.1)‖) *
              (∑ r : Fin d → SubU, (∏ t : Fin d, a (r t).1 * ‖π (v (r t).1)‖) *
                gramVol (Sum.elim (w ∘ fun t => clsU (r t)) (pairVec (w qi) (w (clsU j)))))) := by
            rw [hfib (fun i => x i.1 * ‖π (v i.1)‖)
              (fun qi => ∑ j : SubU, (y j.1 * ‖π (v j.1)‖) *
                (∑ r : Fin d → SubU, (∏ t : Fin d, a (r t).1 * ‖π (v (r t).1)‖) *
                  gramVol (Sum.elim (w ∘ fun t => clsU (r t)) (pairVec (w qi) (w (clsU j))))))]
            refine Finset.sum_congr rfl fun qi _ => by rw [hcomp_eq]
      _ = ∑ qi : Fin m', ∑ qj : Fin m', comp x qi * comp y qj *
            (∑ r : Fin d → SubU, (∏ t : Fin d, a (r t).1 * ‖π (v (r t).1)‖) *
              gramVol (Sum.elim (w ∘ fun t => clsU (r t)) (pairVec (w qi) (w qj)))) := by
            refine Finset.sum_congr rfl fun qi _ => ?_
            rw [hfib (fun j => y j.1 * ‖π (v j.1)‖)
              (fun qj => ∑ r : Fin d → SubU, (∏ t : Fin d, a (r t).1 * ‖π (v (r t).1)‖) *
                gramVol (Sum.elim (w ∘ fun t => clsU (r t)) (pairVec (w qi) (w qj)))),
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun qj _ => by
              rw [hcomp_eq y qj]
              ring
      _ = _ := by
            refine Finset.sum_congr rfl fun qi _ => Finset.sum_congr rfl fun qj _ => ?_
            rw [hfib_r qi qj, Finset.mul_sum]
            refine Finset.sum_congr rfl fun qr _ => by ring
  · intro x hcomp0 q hqp
    have hq0 := congr_fun hcomp0 (cls q hqp)
    simp only [comp, Pi.zero_apply] at hq0
    have hgv_pair : ∀ i : Fin m, gramVol (pairVec (v p) (v i)) = ‖v p‖ * ‖π (v i)‖ := by
      intro i
      let eq2 : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
        { toFun := fun u => match u with | Sum.inl _ => 0 | Sum.inr _ => 1
          invFun := fun k => if k = 0 then Sum.inl 0 else Sum.inr 0
          left_inv := fun u => by cases u with | inl a => fin_cases a; rfl | inr b => fin_cases b; rfl
          right_inv := fun k => by fin_cases k <;> rfl }
      have hcomp2 : Sum.elim (fun _ : Fin 1 => v p) (fun _ : Fin 1 => v i) =
          pairVec (v p) (v i) ∘ eq2 := by
        funext u; cases u <;> rfl
      rw [← gramVol_comp_equiv (pairVec (v p) (v i)) eq2, ← hcomp2,
        gramVol_cons_proj (v p) hvp]
      congr 1
      unfold gramVol
      rw [Matrix.det_fin_one, Matrix.gram_apply, real_inner_self_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _), hπ_norm]
    simp_rw [hgv_pair]
    have hpull : ∑ i ∈ Finset.univ.filter (fun i => v i ∈ Submodule.span ℝ ({v p, v q} : Set (E (d + 3)))),
        x i * (‖v p‖ * ‖π (v i)‖) =
        ‖v p‖ * ∑ i ∈ Finset.univ.filter (fun i => v i ∈ Submodule.span ℝ ({v p, v q} : Set (E (d + 3)))),
          x i * ‖π (v i)‖ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hpull]
    have hsum0 : (∑ i ∈ Finset.univ.filter (fun i => v i ∈ Submodule.span ℝ ({v p, v q} : Set (E (d + 3)))),
        x i * ‖π (v i)‖) = 0 := by
      have hp_mem : p ∈ Finset.univ.filter (fun i => v i ∈ Submodule.span ℝ ({v p, v q} : Set (E (d + 3)))) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, Submodule.subset_span (by simp)⟩
      rw [← Finset.add_sum_erase _ _ hp_mem, hπ_vp, norm_zero, mul_zero, zero_add]
      rw [← hq0]
      refine Finset.sum_bij (fun i hi =>
        ⟨i, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi
        have hip := (Finset.mem_erase.mp hi).1
        have hmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
        dsimp [cls]
        apply eP.injective
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact Subtype.ext ((hπ_span_iff hip hqp).mpr hmem)
      · intro i₁ _ i₂ _ h; exact congr_arg Subtype.val h
      · intro u hu
        have hcl := (Finset.mem_filter.mp hu).2
        have hip := (Finset.mem_erase.mp u.2).1
        have hsp : Submodule.span ℝ ({π (v u.1)} : Set (E (d + 2))) =
            Submodule.span ℝ ({π (v q)} : Set (E (d + 2))) := by
          have := congr_arg (fun t => (eP t).1) hcl
          simpa [cls] using this
        refine ⟨u.1, Finset.mem_erase.mpr ⟨hip, Finset.mem_filter.mpr
          ⟨Finset.mem_univ u.1, (hπ_span_iff hip hqp).mp hsp⟩⟩, rfl⟩
    rw [hsum0, mul_zero]

private lemma ker_eq_zero_of_step {d : ℕ}
    (ih_d : ∀ m' (w : Fin m' → E (d + 2)) (a' : Fin m' → ℝ),
      Admissible d m' w a' → StrictHR (Mmat d m' w a') a')
    {m : ℕ} {v : Fin m → E (d + 3)} {a : Fin m → ℝ}
    (hadm : Admissible (d + 1) m v a)
    {x : Fin m → ℝ} (hx : Mmat (d + 1) m v a *ᵥ x = 0) :
    x = 0 := by
  have hMp_nonpos : ∀ p : Fin m, 0 < a p →
      dotProduct x (Mp d m v a p *ᵥ x) ≤ 0 ∧
      (dotProduct x (Mp d m v a p *ᵥ x) = 0 →
        ∀ q : Fin m, q ≠ p →
          ∑ i ∈ Finset.univ.filter (fun i => v i ∈ Submodule.span ℝ ({v p, v q} : Set (E (d + 3)))),
            x i * gramVol (pairVec (v p) (v i)) = 0) := by
    intro p hap
    obtain ⟨m', w, a', comp, hadm', hcomp_a, hquad, hplane⟩ := Mp_compress hadm p hap
    have hHR' := ih_d m' w a' hadm'
    have hvp_pos : 0 < a p * ‖v p‖ := mul_pos hap (norm_pos_iff.mpr (admissible_vec_ne_zero hadm p))
    have horth_raw : dotProduct x (Mp d m v a p *ᵥ a) = 0 := by
      have hvec : Mp d m v a p *ᵥ a = fun i => a p * Mmat (d + 1) m v a p i :=
        funext (Mp_mulVec_a d m v a p)
      rw [hvec]
      have hsym := Mmat_isSymm (d + 1) m v a
      have hsum : dotProduct x (fun i => a p * Mmat (d + 1) m v a p i) =
          a p * (Mmat (d + 1) m v a *ᵥ x) p := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpi : Mmat (d + 1) m v a p i = Mmat (d + 1) m v a i p :=
          congr_fun (congr_fun hsym.eq i) p
        rw [hpi]; ring
      rw [hsum, hx, Pi.zero_apply, mul_zero]
    have horth' : dotProduct a' (Mmat d m' w a' *ᵥ comp x) = 0 := by
      have h1 := hquad x a
      rw [horth_raw, hcomp_a] at h1
      have h2 : dotProduct (comp x) (Mmat d m' w a' *ᵥ a') = 0 :=
        (mul_eq_zero.mp h1.symm).resolve_left hvp_pos.ne'
      rwa [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, (Mmat_isSymm d m' w a').eq] at h2
    refine ⟨?_, ?_⟩
    · rw [hquad x x]
      exact mul_nonpos_of_nonneg_of_nonpos hvp_pos.le (strictHR_nonpos hHR' horth')
    · intro h0
      rw [hquad x x] at h0
      have h0' : dotProduct (comp x) (Mmat d m' w a' *ᵥ comp x) = 0 :=
        (mul_eq_zero.mp h0).resolve_left hvp_pos.ne'
      exact hplane x (strictHR_eq_zero_of_quad_eq_zero hHR' horth' h0')
  have hsum_zero : ∑ p : Fin m, dotProduct x (Mp d m v a p *ᵥ x) = 0 := by
    have h1 : dotProduct x (Mmat (d + 1) m v a *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [Mmat_eq_sum_Mp, Matrix.sum_mulVec] at h1
    simp only [dotProduct, Finset.sum_apply, Finset.mul_sum] at h1 ⊢
    rw [Finset.sum_comm] at h1
    exact h1
  have hterm_le : ∀ p : Fin m, dotProduct x (Mp d m v a p *ᵥ x) ≤ 0 := by
    intro p
    rcases lt_or_eq_of_le (hadm.2.1 p) with hpos | heq
    · exact (hMp_nonpos p hpos).1
    · have hMp0 : Mp d m v a p = 0 := by ext i j; simp [Mp, ← heq]
      simp [hMp0]
  have hplane_all : ∀ p : Fin m, 0 < a p → ∀ q : Fin m, q ≠ p →
      ∑ i ∈ Finset.univ.filter (fun i => v i ∈ Submodule.span ℝ ({v p, v q} : Set (E (d + 3)))),
        x i * gramVol (pairVec (v p) (v i)) = 0 := by
    intro p hap
    have h0 : dotProduct x (Mp d m v a p *ᵥ x) = 0 := by
      have hle_rest : ∑ r ∈ Finset.univ.erase p, dotProduct x (Mp d m v a r *ᵥ x) ≤ 0 :=
        Finset.sum_nonpos fun r _ => hterm_le r
      have hadd := Finset.add_sum_erase Finset.univ (fun r => dotProduct x (Mp d m v a r *ᵥ x))
        (Finset.mem_univ p)
      linarith [hterm_le p]
    exact (hMp_nonpos p hap).2 h0
  have hx_pos_zero : ∀ i : Fin m, 0 < a i → x i = 0 := by
    intro i hai
    have hex_j : ∃ j : Fin m, 0 < a j ∧ j ≠ i ∧
        ∀ z : Fin m, a z = 0 → v z ∉ Submodule.span ℝ ({v i, v j} : Set (E (d + 3))) := by
      by_cases hexz : ∃ z : Fin m, a z = 0
      · obtain ⟨z, haz⟩ := hexz
        have hiz : i ≠ z := fun h => by subst h; linarith
        let Piz : Submodule ℝ (E (d + 3)) := Submodule.span ℝ ({v i, v z} : Set (E (d + 3)))
        have hfr_Piz : Module.finrank ℝ Piz = 2 := by
          have hli := linearIndepOn_pair_iff hadm.1 hiz
          have hrange : Set.range (pairVec (v i) (v z)) = {v i, v z} := by
            ext u; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨k, rfl⟩; fin_cases k <;> simp [pairVec]
            · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
          have hfr := finrank_span_eq_card hli
          rw [hrange, Fintype.card_fin] at hfr
          exact hfr
        have hne_top : Piz ≠ ⊤ := by
          intro htop
          have hfr : Module.finrank ℝ Piz = Module.finrank ℝ (⊤ : Submodule ℝ (E (d + 3))) :=
            congr_arg (fun S : Submodule ℝ (E (d + 3)) => Module.finrank ℝ S) htop
          rw [finrank_top, finrank_euclideanSpace_fin, hfr_Piz] at hfr
          omega
        have hex_out : ∃ j : Fin m, 0 < a j ∧ v j ∉ Piz := by
          by_contra hall
          push Not at hall
          have hle_top : Submodule.span ℝ (v '' { k : Fin m | 0 < a k }) ≤ Piz := by
            rw [Submodule.span_le]
            rintro _ ⟨k, hk, rfl⟩
            exact hall k hk
          rw [hadm.2.2.2] at hle_top
          exact hne_top (top_unique hle_top)
        obtain ⟨j, haj, hjnot⟩ := hex_out
        have hji : j ≠ i := fun h => hjnot (by rw [h]; exact Submodule.subset_span (by simp))
        refine ⟨j, haj, hji, fun z' haz' hz'mem => ?_⟩
        have hz'eq : z' = z := hadm.2.2.1 z' z haz' haz
        rw [hz'eq] at hz'mem
        let Pij : Submodule ℝ (E (d + 3)) := Submodule.span ℝ ({v i, v j} : Set (E (d + 3)))
        have hPiz_le : Piz ≤ Pij := by
          rw [Submodule.span_le]
          rintro u (rfl | rfl)
          · exact Submodule.subset_span (by simp)
          · exact hz'mem
        have hfr_Pij : Module.finrank ℝ Pij = 2 := by
          have hli := linearIndepOn_pair_iff hadm.1 hji.symm
          have hrange : Set.range (pairVec (v i) (v j)) = {v i, v j} := by
            ext u; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨k, rfl⟩; fin_cases k <;> simp [pairVec]
            · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
          have hfr := finrank_span_eq_card hli
          rw [hrange, Fintype.card_fin] at hfr
          exact hfr
        have hPeq : Piz = Pij := Submodule.eq_of_le_of_finrank_eq hPiz_le (hfr_Piz.trans hfr_Pij.symm)
        exact hjnot (hPeq.symm ▸ Submodule.subset_span (by simp))
      · push Not at hexz
        obtain ⟨b, hb_pos, hb_li⟩ := admissible_exists_basis hadm
        have hbinj : Function.Injective b := Function.Injective.of_comp (f := v) hb_li.injective
        by_cases h0 : b 0 = i
        · exact ⟨b 1, hb_pos 1, fun h => absurd (hbinj (h.trans h0.symm)) (by simp),
            fun z haz => (hexz z haz).elim⟩
        · exact ⟨b 0, hb_pos 0, h0, fun z haz => (hexz z haz).elim⟩
    obtain ⟨j, haj, hji, hjnoz⟩ := hex_j
    let P : Submodule ℝ (E (d + 3)) := Submodule.span ℝ ({v i, v j} : Set (E (d + 3)))
    have hfr_P : Module.finrank ℝ P = 2 := by
      have hli := linearIndepOn_pair_iff hadm.1 hji.symm
      have hrange : Set.range (pairVec (v i) (v j)) = {v i, v j} := by
        ext u; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨k, rfl⟩; fin_cases k <;> simp [pairVec]
        · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
      have hfr := finrank_span_eq_card hli
      rw [hrange, Fintype.card_fin] at hfr
      exact hfr
    let bP : OrthonormalBasis (Fin 2) ℝ P := (stdOrthonormalBasis ℝ P).reindex (finCongr hfr_P)
    let Ψ : P ≃ₗᵢ[ℝ] E 2 := bP.repr
    let S : Finset (Fin m) := Finset.univ.filter fun k => v k ∈ P
    let sCard : ℕ := S.card
    let eS : Fin sCard ≃ { k : Fin m // k ∈ S } := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let vP : Fin sCard → E 2 := fun r => Ψ ⟨v (eS r).1, (Finset.mem_filter.mp (eS r).2).2⟩
    let aP : Fin sCard → ℝ := fun r => a (eS r).1
    let xP : Fin sCard → ℝ := fun r => x (eS r).1
    have haP_pos : ∀ r : Fin sCard, 0 < aP r := fun r => by
      dsimp [aP]
      rcases lt_or_eq_of_le (hadm.2.1 (eS r).1) with hpos | heq
      · exact hpos
      · exact (hjnoz (eS r).1 heq.symm (Finset.mem_filter.mp (eS r).2).2).elim
    have hadmP : Admissible 0 sCard vP aP := by
      refine ⟨?_, fun r => (haP_pos r).le, fun r₁ r₂ h1 _ => by linarith [haP_pos r₁], ?_⟩
      · intro T hTcard
        let T' : Finset (Fin m) := T.image fun r => (eS r).1
        have hinj : Function.Injective (fun r : Fin sCard => (eS r).1) :=
          Subtype.val_injective.comp eS.injective
        have hT'_card : T'.card ≤ 2 := (Finset.card_image_le).trans hTcard
        have hli' := hadm.1 T' hT'_card
        have hPsi_inj : Function.Injective (Ψ.symm.toLinearMap.comp (LinearMap.id)) :=
          Ψ.symm.injective
        rw [linearIndepOn_iff] at hli' ⊢
        intro l hl hsum
        have hsum_P : (∑ r ∈ l.support, l r • v (eS r).1) = 0 := by
          have h1 : Ψ.symm (Finsupp.linearCombination ℝ vP l) = 0 := by rw [hsum, map_zero]
          have h2 : ((Ψ.symm (Finsupp.linearCombination ℝ vP l) : P) : E (d + 3)) = 0 := by
            rw [h1]; rfl
          rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, AddSubmonoidClass.coe_finsetSum] at h2
          convert h2 using 2 with r _
          rw [map_smul, Submodule.coe_smul]
          dsimp [vP]
          rw [Ψ.symm_apply_apply]
        let l' : Fin m →₀ ℝ := l.mapDomain (fun r => (eS r).1)
        have hl'_supp : l' ∈ Finsupp.supported ℝ ℝ (T' : Set (Fin m)) := by
          rw [Finsupp.mem_supported] at hl ⊢
          intro k hk
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hk)
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, hl hr, rfl⟩)
        have hl'_sum : Finsupp.linearCombination ℝ v l' = 0 := by
          rw [Finsupp.linearCombination_mapDomain]
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hsum_P
        have hl'0 : l' = 0 := hli' l' hl'_supp hl'_sum
        ext r
        have := congr_arg (fun f : Fin m →₀ ℝ => f (eS r).1) hl'0
        rw [Finsupp.mapDomain_apply hinj] at this
        exact this
      · rw [eq_top_iff]
        intro y _
        have hyP : (Ψ.symm y : E (d + 3)) ∈ P := (Ψ.symm y).2
        rw [Submodule.mem_span_pair] at hyP
        obtain ⟨c₁, c₂, hc⟩ := hyP
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Submodule.subset_span (by simp)⟩
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Submodule.subset_span (by simp)⟩
        let ri : Fin sCard := eS.symm ⟨i, hiS⟩
        let rj : Fin sCard := eS.symm ⟨j, hjS⟩
        have hy_eq : y = c₁ • vP ri + c₂ • vP rj := by
          apply Ψ.symm.injective
          apply Subtype.ext
          rw [map_add, map_smul, map_smul, Submodule.coe_add,
            Submodule.coe_smul, Submodule.coe_smul]
          dsimp [vP, ri, rj]
          rw [Ψ.symm_apply_apply, Ψ.symm_apply_apply]
          simpa using hc.symm
        rw [hy_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨ri, haP_pos ri, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨rj, haP_pos rj, rfl⟩))
    have hMP_xP : Mmat 0 sCard vP aP *ᵥ xP = 0 := by
      funext r
      have hr_pos : 0 < a (eS r).1 := haP_pos r
      have hex_q : ∃ q ∈ S, q ≠ (eS r).1 := by
        by_cases hri : (eS r).1 = i
        · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Submodule.subset_span (by simp)⟩,
            by rw [hri]; exact hji⟩
        · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Submodule.subset_span (by simp)⟩,
            Ne.symm hri⟩
      obtain ⟨q, hqS, hqr⟩ := hex_q
      have hspan_eq : Submodule.span ℝ ({v (eS r).1, v q} : Set (E (d + 3))) = P := by
        have hle : Submodule.span ℝ ({v (eS r).1, v q} : Set (E (d + 3))) ≤ P := by
          rw [Submodule.span_le]
          rintro u (rfl | rfl)
          · exact (Finset.mem_filter.mp (eS r).2).2
          · exact (Finset.mem_filter.mp hqS).2
        have hfr2 : Module.finrank ℝ (Submodule.span ℝ ({v (eS r).1, v q} : Set (E (d + 3)))) = 2 := by
          have hli := linearIndepOn_pair_iff hadm.1 hqr.symm
          have hrange : Set.range (pairVec (v (eS r).1) (v q)) = {v (eS r).1, v q} := by
            ext u; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨k, rfl⟩; fin_cases k <;> simp [pairVec]
            · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
          have hfr := finrank_span_eq_card hli
          rw [hrange, Fintype.card_fin] at hfr
          exact hfr
        exact Submodule.eq_of_le_of_finrank_eq hle (hfr2.trans hfr_P.symm)
      have hpl := hplane_all (eS r).1 hr_pos q hqr
      rw [hspan_eq] at hpl
      have hrow : (Mmat 0 sCard vP aP *ᵥ xP) r =
          ∑ k ∈ S, x k * gramVol (pairVec (v (eS r).1) (v k)) := by
        simp only [mulVec, dotProduct, Mmat, Matrix.of_apply, Finset.univ_unique,
          Finset.sum_singleton, Fin.prod_univ_zero, one_mul]
        rw [← Finset.sum_coe_sort S (fun k => x k * gramVol (pairVec (v (eS r).1) (v k))),
          ← Fintype.sum_equiv eS _ _ (fun s => ?_)]
        let eq0 : Fin 0 ⊕ Fin 2 ≃ Fin 2 := Equiv.emptySum (Fin 0) (Fin 2)
        have hcomp0 : Sum.elim (vP ∘ (default : Fin 0 → Fin sCard)) (pairVec (vP r) (vP s)) =
            pairVec (vP r) (vP s) ∘ eq0 := by
          funext u; cases u with | inl t => exact Fin.elim0 t | inr k => rfl
        rw [hcomp0, gramVol_comp_equiv]
        have hgv_iso : gramVol (pairVec (vP r) (vP s)) =
            gramVol (pairVec (v (eS r).1) (v (eS s).1)) := by
          unfold gramVol; congr 1; congr 1; ext a₁ a₂
          fin_cases a₁ <;> fin_cases a₂ <;>
            simp [Matrix.gram_apply, pairVec, vP, LinearIsometryEquiv.inner_map_map]
        rw [hgv_iso, mul_comm]
      rw [hrow]
      exact hpl
    have hxP0 := strictHR_ker_eq_zero (hr_deg1_zero sCard vP aP hadmP) hMP_xP
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Submodule.subset_span (by simp)⟩
    have := congr_fun hxP0 (eS.symm ⟨i, hiS⟩)
    simpa [xP] using this
  funext k
  rcases lt_or_eq_of_le (hadm.2.1 k) with hpos | heq
  · exact hx_pos_zero k hpos
  · have hother : ∀ j : Fin m, j ≠ k → x j = 0 := fun j hjk => by
      rcases lt_or_eq_of_le (hadm.2.1 j) with hjp | hj0
      · exact hx_pos_zero j hjp
      · exact (hjk (hadm.2.2.1 j k hj0.symm heq.symm)).elim
    have hsum0 : ∑ p : Fin m, a p * (Mmat (d + 1) m v a *ᵥ x) p = 0 := by
      rw [hx]; simp
    have hrow : ∀ p : Fin m, (Mmat (d + 1) m v a *ᵥ x) p = Mmat (d + 1) m v a p k * x k := by
      intro p
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single k]
      · intro j _ hjk; rw [hother j hjk, mul_zero]
      · intro h; exact (h (Finset.mem_univ k)).elim
    simp_rw [hrow] at hsum0
    have hfact : (∑ p : Fin m, a p * Mmat (d + 1) m v a p k) * x k = 0 := by
      rw [Finset.sum_mul]
      convert hsum0 using 2 with p _
      ring
    exact (mul_eq_zero.mp hfact).resolve_left (admissible_pos_col_sum hadm k).ne'

private lemma hr_deg1_step {d : ℕ}
    (ih_d : ∀ m' (w : Fin m' → E (d + 2)) (a' : Fin m' → ℝ),
      Admissible d m' w a' → StrictHR (Mmat d m' w a') a') :
    ∀ m (v : Fin m → E (d + 3)) (a : Fin m → ℝ),
      Admissible (d + 1) m v a → StrictHR (Mmat (d + 1) m v a) a := by
  intro m
  induction m with
  | zero =>
    intro v a hadm
    have := admissible_card_ge hadm
    omega
  | succ m ih_m =>
    intro v a hadm
    have hge : d + 3 ≤ m + 1 := admissible_card_ge hadm
    by_cases hbase : m + 1 = d + 3
    · -- Base case: m + 1 = d + 3, v is a basis and all a i > 0
      obtain ⟨b, hb_pos, hb_li⟩ := admissible_exists_basis hadm
      have hbinj : Function.Injective b := Function.Injective.of_comp (f := v) hb_li.injective
      have hcard_eq : Fintype.card (Fin (d + 3)) = Fintype.card (Fin (m + 1)) := by simp [hbase]
      have hbij : Function.Bijective b :=
        (Fintype.bijective_iff_injective_and_card b).mpr ⟨hbinj, hcard_eq⟩
      let eb : Fin (d + 3) ≃ Fin (m + 1) := Equiv.ofBijective b hbij
      have ha_pos : ∀ i : Fin (m + 1), 0 < a i := fun i => by
        have h1 := hb_pos (eb.symm i)
        have h2 : b (eb.symm i) = i := eb.apply_symm_apply i
        rwa [h2] at h1
      have hv_li : LinearIndependent ℝ v := by
        have hcomp : v = (v ∘ b) ∘ eb.symm := by
          funext i
          change v i = v (b (eb.symm i))
          rw [show b (eb.symm i) = i from eb.apply_symm_apply i]
        rw [hcomp]
        exact hb_li.comp eb.symm eb.symm.injective
      set c : ℝ := ((d + 1).factorial : ℝ) * gramVol v * (∏ k : Fin (m + 1), a k)
      have hc_pos : 0 < c :=
        mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          ((gramVol_pos_iff v).mpr hv_li)) (Finset.prod_pos fun k _ => ha_pos k)
      have hM_formula : ∀ i j : Fin (m + 1),
          Mmat (d + 1) (m + 1) v a i j = if i = j then 0 else c / (a i * a j) := by
        intro i j
        simp only [Mmat, Matrix.of_apply]
        split_ifs with hij
        · subst hij
          refine Finset.sum_eq_zero fun r _ => ?_
          have hnot : ¬ LinearIndependent ℝ (Sum.elim (v ∘ r) (pairVec (v i) (v i))) := by
            intro hli
            have hEq : Sum.elim (v ∘ r) (pairVec (v i) (v i)) (Sum.inr 0) =
                Sum.elim (v ∘ r) (pairVec (v i) (v i)) (Sum.inr 1) := rfl
            exact absurd (hli.injective hEq) (by simp)
          rw [gramVol_eq_zero_of_not_linearIndependent hnot, mul_zero]
        · let S := (Finset.univ.erase i).erase j
          have hScard : S.card = d + 1 := by
            have hj_mem : j ∈ Finset.univ.erase i :=
              Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
            rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
            omega
          let good := Finset.univ.filter fun r : Fin (d + 1) → Fin (m + 1) =>
            Function.Injective r ∧ ∀ t, r t ∈ S
          have hzero_out : ∀ r : Fin (d + 1) → Fin (m + 1), r ∉ good →
              (∏ t, a (r t)) * gramVol (Sum.elim (v ∘ r) (pairVec (v i) (v j))) = 0 := by
            intro r hr
            rw [gramVol_eq_zero_of_not_linearIndependent, mul_zero]
            intro hli
            apply hr
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_, ?_⟩
            · intro t₁ t₂ heq
              have h1 : Sum.elim (v ∘ r) (pairVec (v i) (v j)) (Sum.inl t₁) =
                  Sum.elim (v ∘ r) (pairVec (v i) (v j)) (Sum.inl t₂) := by simp [heq]
              exact Sum.inl.inj (hli.injective h1)
            · intro t
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
              · intro htj
                have h1 : Sum.elim (v ∘ r) (pairVec (v i) (v j)) (Sum.inl t) =
                    Sum.elim (v ∘ r) (pairVec (v i) (v j)) (Sum.inr 1) := by simp [pairVec, htj]
                exact absurd (hli.injective h1) (by simp)
              · intro hti
                have h1 : Sum.elim (v ∘ r) (pairVec (v i) (v j)) (Sum.inl t) =
                    Sum.elim (v ∘ r) (pairVec (v i) (v j)) (Sum.inr 0) := by simp [pairVec, hti]
                exact absurd (hli.injective h1) (by simp)
          rw [← Finset.sum_subset (Finset.subset_univ good) (fun r _ hr => hzero_out r hr)]
          have hterm_good : ∀ r ∈ good,
              (∏ t, a (r t)) * gramVol (Sum.elim (v ∘ r) (pairVec (v i) (v j))) =
                gramVol v * (∏ k : Fin (m + 1), a k) / (a i * a j) := by
            intro r hr
            obtain ⟨_, hrinj, hrS⟩ := Finset.mem_filter.mp hr
            let idxFun : Fin (d + 1) ⊕ Fin 2 → Fin (m + 1) :=
              Sum.elim r (fun k => if k = 0 then i else j)
            have hidx_inj : Function.Injective idxFun := by
              intro u₁ u₂ heq
              cases u₁ with
              | inl t₁ =>
                cases u₂ with
                | inl t₂ => exact congr_arg Sum.inl (hrinj heq)
                | inr k₂ =>
                  fin_cases k₂
                  · exact ((Finset.mem_erase.mp (Finset.mem_erase.mp (hrS t₁)).2).1 heq).elim
                  · exact ((Finset.mem_erase.mp (hrS t₁)).1 heq).elim
              | inr k₁ =>
                cases u₂ with
                | inl t₂ =>
                  fin_cases k₁
                  · exact ((Finset.mem_erase.mp (Finset.mem_erase.mp (hrS t₂)).2).1 heq.symm).elim
                  · exact ((Finset.mem_erase.mp (hrS t₂)).1 heq.symm).elim
                | inr k₂ =>
                  fin_cases k₁ <;> fin_cases k₂
                  · rfl
                  · exact (hij heq).elim
                  · exact (hij heq.symm).elim
                  · rfl
            have hidx_bij : Function.Bijective idxFun :=
              (Fintype.bijective_iff_injective_and_card idxFun).mpr
                ⟨hidx_inj, by simp [hbase]⟩
            let eqv := Equiv.ofBijective idxFun hidx_bij
            have hcomp : Sum.elim (v ∘ r) (pairVec (v i) (v j)) = v ∘ eqv := by
              funext u; cases u with | inl t => rfl | inr k => fin_cases k <;> rfl
            rw [hcomp, gramVol_comp_equiv]
            have hprod_eq : (∏ k : Fin (m + 1), a k) = (∏ t : Fin (d + 1), a (r t)) * (a i * a j) := by
              rw [← Fintype.prod_equiv eqv (fun u => a (eqv u)) a (fun _ => rfl),
                Fintype.prod_sum_type, Fin.prod_univ_two]
              rfl
            rw [hprod_eq, mul_div_assoc, mul_div_cancel_right₀ _ (mul_pos (ha_pos i) (ha_pos j)).ne', mul_comm]
          rw [Finset.sum_congr rfl hterm_good, Finset.sum_const, nsmul_eq_mul]
          have hgood_card : good.card = (d + 1).factorial := by
            have hcardS : Fintype.card { k : Fin (m + 1) // k ∈ S } = d + 1 := by
              rw [Fintype.card_coe, hScard]
            let eqS : Fin (d + 1) ≃ { k : Fin (m + 1) // k ∈ S } :=
              (Fintype.equivFinOfCardEq hcardS).symm
            have hbij_good : good.card = Fintype.card (Equiv.Perm (Fin (d + 1))) := by
              rw [← Finset.card_univ]
              refine Finset.card_bij
                (fun (σ : Equiv.Perm (Fin (d + 1))) _ => fun t => (eqS (σ t)).1) ?_ ?_ ?_ |>.symm
              · intro σ _
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun t => (eqS (σ t)).2⟩
                exact Subtype.val_injective.comp (eqS.injective.comp σ.injective)
              · intro σ₁ _ σ₂ _ h
                ext t
                exact congr_arg Fin.val (eqS.injective (Subtype.ext (congr_fun h t)))
              · intro r hr
                obtain ⟨_, hrinj, hrS⟩ := Finset.mem_filter.mp hr
                let f : Fin (d + 1) → Fin (d + 1) := fun t => eqS.symm ⟨r t, hrS t⟩
                have hfinj : Function.Injective f := fun t₁ t₂ h =>
                  hrinj (congr_arg Subtype.val (eqS.symm.injective h))
                let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
                refine ⟨σ, Finset.mem_univ _, ?_⟩
                funext t; simp [σ, f]
            rw [hbij_good, Fintype.card_perm, Fintype.card_fin]
          rw [hgood_card]
          dsimp [c]
          ring
      refine ⟨admissible_pos_quad hadm, fun x hx horth => ?_⟩
      let y : Fin (m + 1) → ℝ := fun i => x i / a i
      have hquad : ∀ u w : Fin (m + 1) → ℝ,
          dotProduct u (Mmat (d + 1) (m + 1) v a *ᵥ w) =
            c * ((∑ i, u i / a i) * (∑ j, w j / a j) - ∑ i, (u i / a i) * (w i / a i)) := by
        intro u w
        simp only [dotProduct, mulVec, hM_formula, mul_ite, mul_zero, ite_mul, zero_mul]
        have h1 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            if i = j then 0 else u i * (c / (a i * a j) * w j)) =
            c * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              if i = j then 0 else (u i / a i) * (w j / a j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        have hrew : (∑ i : Fin (m + 1), u i * ∑ j : Fin (m + 1),
            if i = j then 0 else c / (a i * a j) * w j) =
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              if i = j then 0 else u i * (c / (a i * a j) * w j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hrew, h1]
        congr 1
        have hsplit : ∀ i : Fin (m + 1),
            (∑ j : Fin (m + 1), if i = j then 0 else (u i / a i) * (w j / a j)) =
            (u i / a i) * (∑ j : Fin (m + 1), w j / a j) - (u i / a i) * (w i / a i) := by
          intro i
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, zero_add]
          rw [← Finset.add_sum_erase Finset.univ (fun j => w j / a j) (Finset.mem_univ i),
            mul_add, Finset.mul_sum, add_sub_cancel_left]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
        simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hya : ∑ i : Fin (m + 1), a i / a i = (m + 1 : ℝ) := by
        simp [div_self (ha_pos _).ne']
      have hsum_y : ∑ i : Fin (m + 1), y i = 0 := by
        have h1 := hquad a x
        rw [horth] at h1
        have h2 : ∑ i : Fin (m + 1), (a i / a i) * (x i / a i) = ∑ i, y i :=
          Finset.sum_congr rfl fun i _ => by rw [div_self (ha_pos i).ne', one_mul]
        rw [hya, h2] at h1
        have hm1 : (m : ℝ) ≠ 0 := by
          have : 0 < m := by omega
          exact_mod_cast this.ne'
        have hzero : ((m + 1 : ℝ) - 1) * (∑ i, y i) = 0 := by nlinarith
        have : (m : ℝ) * (∑ i, y i) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hm1
      have hquad_x : dotProduct x (Mmat (d + 1) (m + 1) v a *ᵥ x) =
          -c * ∑ i : Fin (m + 1), (y i) ^ 2 := by
        rw [hquad x x]
        change c * ((∑ i, y i) * (∑ j, y j) - ∑ i, y i * y i) = _
        rw [hsum_y, zero_mul, zero_sub]
        simp_rw [← sq]
        ring
      have hy_pos : 0 < ∑ i : Fin (m + 1), (y i) ^ 2 := by
        have hex : ∃ i, x i ≠ 0 := by
          by_contra hall; push Not at hall; exact hx (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have hpos_i : 0 < (y i₀) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hi₀ (ha_pos i₀).ne')
        have hle := Finset.single_le_sum (fun i _ => sq_nonneg (y i)) (Finset.mem_univ i₀)
        linarith
      rw [hquad_x]
      nlinarith
    · -- Inductive step: d + 3 ≤ m
      have hm_ge : d + 3 ≤ m := by omega
      -- First prove Subcase A as a local helper for any weight vector a0 with a0 z = 0
      have hSubcaseA : ∀ (a0 : Fin (m + 1) → ℝ) (z : Fin (m + 1)),
          Admissible (d + 1) (m + 1) v a0 → a0 z = 0 →
          StrictHR (Mmat (d + 1) (m + 1) v a0) a0 := by
        intro a0 z hadm0 haz0
        let emb : Fin m → Fin (m + 1) := z.succAbove
        let v0 : Fin m → E (d + 3) := v ∘ emb
        let a0' : Fin m → ℝ := a0 ∘ emb
        have hadm0' : Admissible (d + 1) m v0 a0' := by
          refine ⟨?_, fun k => hadm0.2.1 (emb k), fun k₁ k₂ h1 h2 =>
            Fin.succAbove_right_injective (hadm0.2.2.1 _ _ h1 h2), ?_⟩
          · intro S hScard
            let S' := S.image emb
            have hS'card : S'.card ≤ 2 := Finset.card_image_le.trans hScard
            have hli' := hadm0.1 S' hS'card
            rw [linearIndepOn_iff] at hli' ⊢
            intro l hl hsum
            let l' := l.mapDomain emb
            have hl'_supp : l' ∈ Finsupp.supported ℝ ℝ (S' : Set (Fin (m + 1))) := by
              rw [Finsupp.mem_supported] at hl ⊢
              intro i hi
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hi)
              exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, hl hk, rfl⟩)
            have hl'_sum : Finsupp.linearCombination ℝ v l' = 0 := by
              rw [Finsupp.linearCombination_mapDomain]; exact hsum
            have hl'0 := hli' l' hl'_supp hl'_sum
            ext k
            have := congr_arg (fun f : Fin (m + 1) →₀ ℝ => f (emb k)) hl'0
            rw [Finsupp.mapDomain_apply Fin.succAbove_right_injective] at this
            exact this
          · have hset : v0 '' { k : Fin m | 0 < a0' k } = v '' { i : Fin (m + 1) | 0 < a0 i } := by
              ext u; simp only [Set.mem_image, Set.mem_setOf_eq]
              constructor
              · rintro ⟨k, hk, rfl⟩; exact ⟨emb k, hk, rfl⟩
              · rintro ⟨i, hi, rfl⟩
                have hiz : i ≠ z := fun h => by subst h; linarith
                obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hiz
                exact ⟨k, hi, rfl⟩
            rw [hset]
            exact hadm0.2.2.2
        have hHR0' : StrictHR (Mmat (d + 1) m v0 a0') a0' := ih_m v0 a0' hadm0'
        let M0 := Mmat (d + 1) (m + 1) v a0
        let A0 := Mmat (d + 1) m v0 a0'
        have hM0_block : ∀ k₁ k₂ : Fin m, M0 (emb k₁) (emb k₂) = A0 k₁ k₂ := by
          intro k₁ k₂
          simp only [M0, A0, Mmat, Matrix.of_apply]
          let goodR := Finset.univ.filter fun r : Fin (d + 1) → Fin (m + 1) => ∀ t, r t ≠ z
          rw [← Finset.sum_subset (Finset.subset_univ goodR) (fun r _ hr => by
            have hex : ∃ t, r t = z := by
              by_contra hall; push Not at hall
              exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hall⟩)
            obtain ⟨t₀, ht₀⟩ := hex
            have hp0 : (∏ t : Fin (d + 1), a0 (r t)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ t₀) (by rw [ht₀, haz0])
            rw [hp0, zero_mul])]
          refine (Finset.sum_bij (fun (r : Fin (d + 1) → Fin m) _ => emb ∘ r) ?_ ?_ ?_ ?_).symm
          · intro r _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => Fin.succAbove_ne z (r t)⟩
          · intro r₁ _ r₂ _ h
            funext t; exact Fin.succAbove_right_injective (congr_fun h t)
          · intro r hr
            have hne := (Finset.mem_filter.mp hr).2
            refine ⟨fun t => (Fin.exists_succAbove_eq (hne t)).choose, Finset.mem_univ _, ?_⟩
            funext t; exact (Fin.exists_succAbove_eq (hne t)).choose_spec
          · intro r _; rfl
        have hM0_zz : M0 z z = 0 := by
          simp only [M0, Mmat, Matrix.of_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          have hnot : ¬ LinearIndependent ℝ (Sum.elim (v ∘ r) (pairVec (v z) (v z))) := by
            intro hli
            have hEq : Sum.elim (v ∘ r) (pairVec (v z) (v z)) (Sum.inr 0) =
                Sum.elim (v ∘ r) (pairVec (v z) (v z)) (Sum.inr 1) := rfl
            exact absurd (hli.injective hEq) (by simp)
          rw [gramVol_eq_zero_of_not_linearIndependent hnot, mul_zero]
        let bvec : Fin m → ℝ := fun k => M0 (emb k) z
        -- Since A0 has trivial kernel, A0 is surjective, so ∃ y0, A0 *ᵥ y0 = -bvec
        have hA0_inj : Function.Injective (Matrix.mulVecLin A0) := by
          rw [injective_iff_map_eq_zero]
          intro y hy
          exact strictHR_ker_eq_zero hHR0' hy
        have hA0_surj : Function.Surjective (Matrix.mulVecLin A0) :=
          LinearMap.injective_iff_surjective.mp hA0_inj
        obtain ⟨y0, hy0⟩ := hA0_surj (-bvec)
        let d0 : Fin (m + 1) → ℝ := fun i =>
          if h : i = z then 1 else y0 (Fin.exists_succAbove_eq h).choose
        have hd0_emb : ∀ k : Fin m, d0 (emb k) = y0 k := fun k => by
          dsimp [d0]
          rw [dif_neg (Fin.succAbove_ne z k)]
          congr 1
          exact Fin.succAbove_right_injective (Fin.exists_succAbove_eq (Fin.succAbove_ne z k)).choose_spec
        have hd0_z : d0 z = 1 := by dsimp [d0]; rw [dif_pos rfl]
        have hsum_split : ∀ f : Fin (m + 1) → ℝ,
            (∑ i : Fin (m + 1), f i) = f z + ∑ k : Fin m, f (emb k) := fun f =>
          Fin.sum_univ_succAbove f z
        have hM0_d0_emb : ∀ k : Fin m, (M0 *ᵥ d0) (emb k) = 0 := fun k => by
          simp only [mulVec, dotProduct]
          rw [hsum_split, hd0_z, mul_one]
          have h1 : (∑ j : Fin m, M0 (emb k) (emb j) * d0 (emb j)) = (A0 *ᵥ y0) k := by
            simp only [mulVec, dotProduct]
            refine Finset.sum_congr rfl fun j _ => by rw [hM0_block, hd0_emb]
          rw [h1, show (A0 *ᵥ y0) k = -bvec k from congr_fun hy0 k]
          dsimp [bvec]; ring
        have hs_le : dotProduct d0 (M0 *ᵥ d0) ≤ 0 := by
          have hsum_Mp : dotProduct d0 (M0 *ᵥ d0) = ∑ p : Fin (m + 1), dotProduct d0 (Mp d (m + 1) v a0 p *ᵥ d0) := by
            dsimp [M0]
            rw [Mmat_eq_sum_Mp, Matrix.sum_mulVec]
            simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
            exact Finset.sum_comm
          rw [hsum_Mp]
          refine Finset.sum_nonpos fun p _ => ?_
          rcases lt_or_eq_of_le (hadm0.2.1 p) with hap | hap0
          · have hpz : p ≠ z := fun h => by subst h; linarith
            obtain ⟨kp, rfl⟩ := Fin.exists_succAbove_eq hpz
            obtain ⟨m', w, a', comp, hadm', hcomp_a, hquad, _⟩ := Mp_compress hadm0 (emb kp) hap
            have hHR' := ih_d m' w a' hadm'
            have hvp_pos : 0 < a0 (emb kp) * ‖v (emb kp)‖ :=
              mul_pos hap (norm_pos_iff.mpr (admissible_vec_ne_zero hadm0 (emb kp)))
            have horth_raw : dotProduct d0 (Mp d (m + 1) v a0 (emb kp) *ᵥ a0) = 0 := by
              have hvec : Mp d (m + 1) v a0 (emb kp) *ᵥ a0 = fun i => a0 (emb kp) * M0 (emb kp) i :=
                funext (Mp_mulVec_a d (m + 1) v a0 (emb kp))
              rw [hvec]
              have hsym0 := Mmat_isSymm (d + 1) (m + 1) v a0
              have hsum : dotProduct d0 (fun i => a0 (emb kp) * M0 (emb kp) i) =
                  a0 (emb kp) * (M0 *ᵥ d0) (emb kp) := by
                simp only [dotProduct, mulVec, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hpi : M0 (emb kp) i = M0 i (emb kp) := congr_fun (congr_fun hsym0.eq i) (emb kp)
                rw [hpi]; ring
              rw [hsum, hM0_d0_emb kp, mul_zero]
            have horth' : dotProduct a' (Mmat d m' w a' *ᵥ comp d0) = 0 := by
              have h1 := hquad d0 a0
              rw [horth_raw, hcomp_a] at h1
              have h2 : dotProduct (comp d0) (Mmat d m' w a' *ᵥ a') = 0 :=
                (mul_eq_zero.mp h1.symm).resolve_left hvp_pos.ne'
              rwa [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, (Mmat_isSymm d m' w a').eq] at h2
            rw [hquad d0 d0]
            exact mul_nonpos_of_nonneg_of_nonpos hvp_pos.le (strictHR_nonpos hHR' horth')
          · have hMp0 : Mp d (m + 1) v a0 p = 0 := by ext i j; simp [Mp, ← hap0]
            simp [hMp0]
        have hs_lt : dotProduct d0 (M0 *ᵥ d0) < 0 := by
          refine lt_of_le_of_ne hs_le fun h0 => ?_
          have hM0_d0_z : (M0 *ᵥ d0) z = 0 := by
            have h1 : dotProduct d0 (M0 *ᵥ d0) = (M0 *ᵥ d0) z := by
              simp only [dotProduct]
              rw [hsum_split, hd0_z, one_mul]
              have hrest : ∑ k : Fin m, d0 (emb k) * (M0 *ᵥ d0) (emb k) = 0 :=
                Finset.sum_eq_zero fun k _ => by rw [hM0_d0_emb k, mul_zero]
              rw [hrest, add_zero]
            linarith
          have hM0_d0_all : M0 *ᵥ d0 = 0 := by
            funext i
            by_cases hiz : i = z
            · rw [hiz]; exact hM0_d0_z
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hiz
              exact hM0_d0_emb k
          have hd0_zero := ker_eq_zero_of_step ih_d hadm0 hM0_d0_all
          have := congr_fun hd0_zero z
          rw [hd0_z] at this
          norm_num at this
        refine ⟨admissible_pos_quad hadm0, fun x hx horth => ?_⟩
        set β := x z
        let w : Fin m → ℝ := fun k => x (emb k) - β * y0 k
        let wext : Fin (m + 1) → ℝ := x - β • d0
        have hwext_z : wext z = 0 := by simp [wext, β, hd0_z]
        have hwext_emb : ∀ k : Fin m, wext (emb k) = w k := fun k => by simp [wext, w, hd0_emb]
        have hsym0 := Mmat_isSymm (d + 1) (m + 1) v a0
        have hsym_dot : ∀ u₁ u₂ : Fin (m + 1) → ℝ, dotProduct u₁ (M0 *ᵥ u₂) = dotProduct u₂ (M0 *ᵥ u₁) :=
          fun u₁ u₂ => by rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hsym0.eq]
        have hcross : dotProduct wext (M0 *ᵥ d0) = 0 := by
          simp only [dotProduct]
          rw [hsum_split, hwext_z, zero_mul, zero_add]
          exact Finset.sum_eq_zero fun k _ => by rw [hM0_d0_emb k, mul_zero]
        have ha0_d0 : dotProduct a0 (M0 *ᵥ d0) = 0 := by
          simp only [dotProduct]
          rw [hsum_split, haz0, zero_mul, zero_add]
          exact Finset.sum_eq_zero fun k _ => by rw [hM0_d0_emb k, mul_zero]
        have hquad_wext : ∀ u : Fin (m + 1) → ℝ, u z = 0 →
            dotProduct u (M0 *ᵥ wext) = dotProduct (u ∘ emb) (A0 *ᵥ w) := by
          intro u huz
          simp only [dotProduct, mulVec]
          rw [hsum_split, huz, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          congr 1
          rw [hsum_split, hwext_z, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun k₂ _ => by rw [hM0_block, hwext_emb]
        have hw_orth : dotProduct a0' (A0 *ᵥ w) = 0 := by
          rw [← hquad_wext a0 haz0]
          dsimp [wext]
          rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, horth, ha0_d0]
          ring
        have hx_decomp : dotProduct x (M0 *ᵥ x) =
            dotProduct w (A0 *ᵥ w) + β ^ 2 * dotProduct d0 (M0 *ᵥ d0) := by
          have hx_eq : x = wext + β • d0 := by dsimp [wext]; abel
          conv_lhs => rw [hx_eq]
          rw [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
            dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            smul_eq_mul, hsym_dot d0 wext, hcross, hquad_wext wext hwext_z]
          have : (wext ∘ emb) = w := funext hwext_emb
          rw [this]
          ring
        rw [hx_decomp]
        by_cases hβ : β = 0
        · have hw_ne : w ≠ 0 := by
            intro hw0
            apply hx
            funext i
            by_cases hiz : i = z
            · rw [hiz]; exact hβ
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hiz
              have := congr_fun hw0 k
              dsimp [w] at this
              rw [hβ, zero_mul, sub_zero] at this
              exact this
          rw [hβ, zero_pow (by norm_num), zero_mul, add_zero]
          exact hHR0'.2 w hw_ne hw_orth
        · have h1 : dotProduct w (A0 *ᵥ w) ≤ 0 := strictHR_nonpos hHR0' hw_orth
          have h2 : β ^ 2 * dotProduct d0 (M0 *ᵥ d0) < 0 :=
            mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hβ) hs_lt
          linarith
      by_cases hexz : ∃ z : Fin (m + 1), a z = 0
      · obtain ⟨z, haz⟩ := hexz
        exact hSubcaseA a z hadm haz
      · -- Subcase B: all a i > 0; drop one vector outside a basis via clopen homotopy
        push Not at hexz
        have ha_all_pos : ∀ i : Fin (m + 1), 0 < a i := fun i =>
          lt_of_le_of_ne (hadm.2.1 i) (Ne.symm (hexz i))
        obtain ⟨b, _, hb_li⟩ := admissible_exists_basis hadm
        let Bset : Finset (Fin (m + 1)) := Finset.univ.image b
        have hBcard : Bset.card ≤ d + 3 := Finset.card_image_le.trans (by simp)
        have hex_out : ∃ z : Fin (m + 1), z ∉ Bset := by
          by_contra hall
          push Not at hall
          have huniv : Finset.univ ⊆ Bset := fun z _ => hall z
          have hle := Finset.card_le_card huniv
          rw [Finset.card_univ, Fintype.card_fin] at hle
          omega
        obtain ⟨z, hz_out⟩ := hex_out
        let at_vec : ℝ → (Fin (m + 1) → ℝ) := fun t i => if i = z then t * a z else a i
        have hat_cont : Continuous at_vec := by
          rw [continuous_pi_iff]
          intro i
          dsimp [at_vec]
          split_ifs
          · exact continuous_id.mul continuous_const
          · exact continuous_const
        have hat_adm : ∀ t ∈ Set.Icc (0 : ℝ) 1, Admissible (d + 1) (m + 1) v (at_vec t) := by
          intro t ht
          refine ⟨hadm.1, ?_, ?_, ?_⟩
          · intro i; dsimp [at_vec]; split_ifs
            · exact mul_nonneg ht.1 (ha_all_pos z).le
            · exact (ha_all_pos i).le
          · intro i j hi hj
            dsimp [at_vec] at hi hj
            split_ifs at hi hj with hiz hjz
            · exact hiz.trans hjz.symm
            · linarith [ha_all_pos j]
            · linarith [ha_all_pos i]
            · linarith [ha_all_pos i]
          · rw [eq_top_iff]
            have hb_span : Submodule.span ℝ (Set.range (v ∘ b)) = ⊤ :=
              Submodule.eq_top_of_finrank_eq
                (by rw [finrank_span_eq_card hb_li, Fintype.card_fin, finrank_euclideanSpace_fin])
            rw [← hb_span, Submodule.span_le]
            rintro _ ⟨k, rfl⟩
            have hbk_ne : b k ≠ z := fun h => hz_out (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h⟩)
            refine Submodule.subset_span ⟨b k, ?_, rfl⟩
            dsimp [at_vec]
            rw [if_neg hbk_ne]
            exact ha_all_pos (b k)
        have h0_HR : StrictHR (Mmat (d + 1) (m + 1) v (at_vec 0)) (at_vec 0) :=
          hSubcaseA (at_vec 0) z (hat_adm 0 (Set.left_mem_Icc.mpr zero_le_one)) (by simp [at_vec])
        have h1_HR := clopen_strictHR (Nat.succ_pos m)
          (fun t => Mmat (d + 1) (m + 1) v (at_vec t)) at_vec
          (Mmat_continuous (d + 1) (m + 1) v at_vec hat_cont) hat_cont
          (fun t _ => Mmat_isSymm (d + 1) (m + 1) v (at_vec t))
          (fun t ht => admissible_pos_quad (hat_adm t ht))
          (fun t ht x hx => ker_eq_zero_of_step ih_d (hat_adm t ht) hx)
          h0_HR
        have hat1 : at_vec 1 = a := by
          funext i; dsimp [at_vec]; split_ifs with h
          · simp [h]
          · rfl
        rwa [hat1] at h1_HR

private lemma hr_deg1 (d : ℕ) :
    ∀ m (v : Fin m → E (d + 2)) (a : Fin m → ℝ),
      Admissible d m v a → StrictHR (Mmat d m v a) a := by
  induction d with
  | zero => exact hr_deg1_zero
  | succ d ih => exact hr_deg1_step ih

end LefschetzH1Proof

theorem OMA.solution :
    OMA.R_injective_lefschetz_polytope_intersection_algebras_R1_H3_R1.H1 := by
  intro n ι _ v hspan hn3 hpw _ a ha d hflat
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hsub : k + 2 - 2 = k := by omega
  let m := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let v' : Fin m → LefschetzH1Proof.E (k + 2) := v ∘ e
  let a' : Fin m → ℝ := a ∘ e
  let d' : Fin m → ℝ := d ∘ e
  have hadm : LefschetzH1Proof.Admissible k m v' a' := by
    refine ⟨?_, fun i => (ha (e i)).le, fun i _ h0 => by dsimp [a'] at h0; linarith [ha (e i)], ?_⟩
    · intro S hScard
      let S' := S.image e
      have hS'card : S'.card ≤ 2 := Finset.card_image_le.trans hScard
      have hli' := hpw S' hS'card
      rw [linearIndepOn_iff] at hli' ⊢
      intro l hl hsum
      let l' := l.mapDomain e
      have hl'_supp : l' ∈ Finsupp.supported ℝ ℝ (S' : Set ι) := by
        rw [Finsupp.mem_supported] at hl ⊢
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hl hi, rfl⟩)
      have hl'_sum : Finsupp.linearCombination ℝ v l' = 0 := by
        rw [Finsupp.linearCombination_mapDomain]; exact hsum
      have hl'0 := hli' l' hl'_supp hl'_sum
      ext i
      have := congr_arg (fun f : ι →₀ ℝ => f (e i)) hl'0
      rw [Finsupp.mapDomain_apply e.injective] at this
      exact this
    · have hset : v' '' { i : Fin m | 0 < a' i } = Set.range v := by
        ext u; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range, v', a', Function.comp_apply]
        constructor
        · rintro ⟨i, _, rfl⟩; exact ⟨e i, rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨e.symm x, by simpa using ha x, by simp⟩
      rw [hset]
      exact hspan
  have hMd0 : LefschetzH1Proof.Mmat k m v' a' *ᵥ d' = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, LefschetzH1Proof.Mmat, Matrix.of_apply, Pi.zero_apply]
    let Wfun : (Fin k → Fin m) × Fin m → Submodule ℝ (LefschetzH1Proof.E (k + 2)) := fun r =>
      Submodule.span ℝ (Set.range (Sum.elim (v' ∘ r.1) (fun _ : Fin 1 => v' r.2)))
    have hrewrite :
        (∑ i : Fin m, (∑ r : Fin k → Fin m, (∏ t : Fin k, a' (r t)) *
          LefschetzH1Proof.gramVol (Sum.elim (v' ∘ r) (LefschetzH1Proof.pairVec (v' j) (v' i)))) * d' i) =
        ∑ r : (Fin k → Fin m) × Fin m,
          ((∏ t : Fin k, a' (r.1 t)) * d' r.2 *
            LefschetzH1Proof.gramVol (Sum.elim (v' ∘ r.1) (fun _ : Fin 1 => v' r.2))) *
            ‖v' j - (Wfun r).starProjection (v' j)‖ := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      let eq2 : (Fin k ⊕ Fin 1) ⊕ Fin 1 ≃ Fin k ⊕ Fin 2 :=
        { toFun := fun u => match u with
            | Sum.inl (Sum.inl t) => Sum.inl t
            | Sum.inl (Sum.inr _) => Sum.inr 1
            | Sum.inr _ => Sum.inr 0
          invFun := fun u => match u with
            | Sum.inl t => Sum.inl (Sum.inl t)
            | Sum.inr k => if k = 0 then Sum.inr 0 else Sum.inl (Sum.inr 0)
          left_inv := fun u => by
            cases u with
            | inl x => cases x with | inl t => rfl | inr b => fin_cases b; rfl
            | inr b => fin_cases b; rfl
          right_inv := fun u => by
            cases u with | inl t => rfl | inr k => fin_cases k <;> rfl }
      have hcomp : Sum.elim (Sum.elim (v' ∘ r) (fun _ : Fin 1 => v' i)) (fun _ : Fin 1 => v' j) =
          Sum.elim (v' ∘ r) (LefschetzH1Proof.pairVec (v' j) (v' i)) ∘ eq2 := by
        funext u
        cases u with
        | inl x => cases x with | inl t => rfl | inr b => rfl
        | inr b => rfl
      rw [← LefschetzH1Proof.gramVol_comp_equiv _ eq2, ← hcomp,
        LefschetzH1Proof.gramVol_append_eq_mul_norm]
      dsimp [Wfun]
      ring
    rw [hrewrite]
    let Flats := Finset.univ.image Wfun
    rw [← Finset.sum_fiberwise_of_maps_to (g := Wfun) (t := Flats)
      (fun r _ => Finset.mem_image_of_mem Wfun (Finset.mem_univ r))]
    refine Finset.sum_eq_zero fun W hW => ?_
    obtain ⟨r₀, _, rfl⟩ := Finset.mem_image.mp hW
    have hfactor :
        ∑ r ∈ Finset.univ.filter (fun r => Wfun r = Wfun r₀),
          ((∏ t : Fin k, a' (r.1 t)) * d' r.2 *
            LefschetzH1Proof.gramVol (Sum.elim (v' ∘ r.1) (fun _ : Fin 1 => v' r.2))) *
            ‖v' j - (Wfun r).starProjection (v' j)‖ =
        (∑ r : (Fin k → Fin m) × Fin m,
          if Wfun r = Wfun r₀ then
            (∏ t : Fin k, a' (r.1 t)) * d' r.2 *
              LefschetzH1Proof.gramVol (Sum.elim (v' ∘ r.1) (fun _ : Fin 1 => v' r.2))
          else 0) * ‖v' j - (Wfun r₀).starProjection (v' j)‖ := by
      rw [← Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [(Finset.mem_filter.mp hr).2]
    rw [hfactor]
    have hzero_flat :
        (∑ r : (Fin k → Fin m) × Fin m,
          if Wfun r = Wfun r₀ then
            (∏ t : Fin k, a' (r.1 t)) * d' r.2 *
              LefschetzH1Proof.gramVol (Sum.elim (v' ∘ r.1) (fun _ : Fin 1 => v' r.2))
          else 0) = 0 := by
      let eqCast : Fin (k + 2 - 2) ≃ Fin k := finCongr hsub
      let q₀ : Fin (k + 2 - 2) → ι := fun t => e (r₀.1 (eqCast t))
      let i₀ : ι := e r₀.2
      have hfl := hflat q₀ i₀
      let eqR : ((Fin (k + 2 - 2) → ι) × ι) ≃ ((Fin k → Fin m) × Fin m) :=
        Equiv.prodCongr (Equiv.arrowCongr eqCast e.symm) e.symm
      rw [← Fintype.sum_equiv eqR _ _]
      · exact hfl
      · rintro ⟨q, i⟩
        have hW_eq : ∀ (q' : Fin (k + 2 - 2) → ι) (i' : ι),
            Submodule.span ℝ (Set.range (Sum.elim (v ∘ q') (fun _ : Fin 1 => v i'))) =
              Wfun (fun t => e.symm (q' (eqCast.symm t)), e.symm i') := by
          intro q' i'
          dsimp [Wfun, v']
          congr 1
          ext u
          simp only [Set.mem_range, Sum.exists, Function.comp_apply, Equiv.apply_symm_apply]
          constructor
          · rintro (⟨t, rfl⟩ | ⟨b, rfl⟩)
            · left; exact ⟨eqCast t, by simp⟩
            · right; exact ⟨b, rfl⟩
          · rintro (⟨t, rfl⟩ | ⟨b, rfl⟩)
            · left; exact ⟨eqCast.symm t, by simp⟩
            · right; exact ⟨b, rfl⟩
        have hW0 : Submodule.span ℝ (Set.range (Sum.elim (v ∘ q₀) (fun _ : Fin 1 => v i₀))) = Wfun r₀ := by
          rw [hW_eq q₀ i₀]
          have : (fun t => e.symm (q₀ (eqCast.symm t)), e.symm i₀) = r₀ := by
            ext t <;> simp [q₀, i₀]
          rw [this]
        have hW1 : Submodule.span ℝ (Set.range (Sum.elim (v ∘ q) (fun _ : Fin 1 => v i))) = Wfun (eqR (q, i)) := by
          exact hW_eq q i
        rw [hW0, hW1]
        split_ifs
        · have hprod : (∏ t : Fin (k + 2 - 2), a (q t)) = ∏ t : Fin k, a' ((eqR (q, i)).1 t) := by
            refine Fintype.prod_equiv eqCast _ _ fun t => ?_
            simp [eqR, a']
          have hgv : Real.sqrt (Matrix.gram ℝ (Sum.elim (v ∘ q) (fun _ : Fin 1 => v i))).det =
              LefschetzH1Proof.gramVol (Sum.elim (v' ∘ (eqR (q, i)).1) (fun _ : Fin 1 => v' (eqR (q, i)).2)) := by
            let eqS : Fin (k + 2 - 2) ⊕ Fin 1 ≃ Fin k ⊕ Fin 1 := Equiv.sumCongr eqCast (Equiv.refl _)
            have hcompS : Sum.elim (v ∘ q) (fun _ : Fin 1 => v i) =
                Sum.elim (v' ∘ (eqR (q, i)).1) (fun _ : Fin 1 => v' (eqR (q, i)).2) ∘ eqS := by
              funext u
              cases u with
              | inl t => simp [eqS, eqR, v']
              | inr b => simp [eqS, eqR, v']
            change LefschetzH1Proof.gramVol (Sum.elim (v ∘ q) (fun _ : Fin 1 => v i)) = _
            rw [hcompS, LefschetzH1Proof.gramVol_comp_equiv]
          rw [hprod, hgv]
          simp [eqR, d']
        · rfl
    rw [hzero_flat, zero_mul]
  have hd'0 := LefschetzH1Proof.strictHR_ker_eq_zero
    (LefschetzH1Proof.hr_deg1 k m v' a' hadm) hMd0
  intro i
  have := congr_fun hd'0 (e.symm i)
  simpa [d'] using this

