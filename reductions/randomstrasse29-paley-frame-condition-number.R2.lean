import OMAStatements.S_randomstrasse29_paley_frame_condition_number

-- Reduction randomstrasse29-paley-frame-condition-number.R2
-- Factors the Paley ETF uniform condition-number conjecture into:
--   H1: the universal upper Rayleigh bound v^T G_p[T,T] v <= 2 ||v||^2
--       (consequence of the Seidel conference-matrix identity S_p^2 = p I, G_p^2 = 2 G_p);
--   H2: the open lower Rayleigh bound beyond the square-root scale.

namespace OMA.R_randomstrasse29_paley_frame_condition_number_R2

open OMA.S_randomstrasse29_paley_frame_condition_number

private lemma paleyS_isHermitian (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    (paleyS p).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, paleyS, Matrix.of_apply]
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some _ => rfl
  | some a =>
    cases j with
    | none => rfl
    | some b =>
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp only [hab, hba, ↓reduceIte]
        -- direct proof via ZMod.exists_sq_eq_neg_one_iff
        have hsq : IsSquare (-1 : ZMod p) := by
          rw [ZMod.exists_sq_eq_neg_one_iff]
          omega
        have hqneg : quadraticChar (ZMod p) (-1 : ZMod p) = 1 := by
          have hne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
          exact (quadraticChar_one_iff_isSquare hne).mpr hsq
        have hsub : b - a = (-1 : ZMod p) * (a - b) := by ring
        rw [hsub, map_mul, hqneg, one_mul]

private lemma paleyGram_submatrix_isHermitian (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1)
    (T : Finset (Option (ZMod p))) :
    ((paleyGram p).submatrix ((↑) : T → Option (ZMod p)) (↑)).IsHermitian := by
  have hS : (paleyS p).IsHermitian := paleyS_isHermitian p hp4
  have hG : (paleyGram p).IsHermitian := by
    unfold paleyGram
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, star_trivial, hS.eq]
  ext i j
  simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using
    congrArg (fun M : Matrix (Option (ZMod p)) (Option (ZMod p)) ℝ => M i.1 j.1) hG.eq

/-- Universal upper Rayleigh bound for every principal submatrix of the Paley ETF Gram matrix
`G_p = I + S_p / √p` when `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
    ∀ (T : Finset (Option (ZMod p))) (v : T → ℝ),
      ∑ i : T, ∑ j : T,
        v i * (paleyGram p).submatrix ((↑) : T → Option (ZMod p)) (↑) i j * v j ≤
        2 * ∑ i : T, (v i) ^ 2

/-- Uniform lower Rayleigh bound for principal submatrices of size `⌊p^(1/2 + ε)⌋` beyond the
square-root bottleneck. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∃ δ : ℝ, 0 < δ ∧
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], p % 4 = 1 →
      ∀ T : Finset (Option (ZMod p)), T.card = ⌊(p : ℝ) ^ (1 / 2 + ε)⌋₊ →
        ∀ v : T → ℝ,
          δ * ∑ i : T, (v i) ^ 2 ≤
            ∑ i : T, ∑ j : T,
              v i * (paleyGram p).submatrix ((↑) : T → Option (ZMod p)) (↑) i j * v j

theorem main : H1 → H2 → type_of% @OMA.S_randomstrasse29_paley_frame_condition_number.main := by
  intro hUpper hLower
  rcases hLower with ⟨ε, hε0, hε1, δ, hδ0, P, hP⟩
  refine ⟨ε, hε0, hε1, max 1 (Real.sqrt (2 / δ)), le_max_left _ _, P, ?_⟩
  intro p hp _ hp4 T hT
  set A : Matrix T T ℝ := (paleyGram p).submatrix ((↑) : T → Option (ZMod p)) (↑)
  have hH : A.IsHermitian := paleyGram_submatrix_isHermitian p hp4 T
  have hquad : ∀ v : T → ℝ,
      star v ⬝ᵥ A.mulVec v = ∑ i : T, ∑ j : T, v i * A i j * v j := by
    intro v
    simp only [dotProduct, star_trivial, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hpos : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv => ?_
    rw [hquad v]
    have hlow := hP p hp hp4 T hT v
    have hsum_pos : 0 < ∑ i : T, (v i) ^ 2 := by
      have hex : ∃ i : T, v i ≠ 0 := Function.ne_iff.mp hv
      rcases hex with ⟨i0, hi0⟩
      refine lt_of_lt_of_le (sq_pos_of_ne_zero hi0) ?_
      exact Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i0)
    exact lt_of_lt_of_le (mul_pos hδ0 hsum_pos) hlow
  refine ⟨hpos, fun i j => ?_⟩
  have heig_bounds : ∀ k : T, δ ≤ hpos.isHermitian.eigenvalues k ∧
      hpos.isHermitian.eigenvalues k ≤ 2 := by
    intro k
    set u : EuclideanSpace ℝ T := hpos.isHermitian.eigenvectorBasis k
    have hu_norm : ∑ t : T, (u t) ^ 2 = 1 := by
      have h1 : ‖u‖ = 1 := hpos.isHermitian.eigenvectorBasis.orthonormal.1 k
      have h2 : ‖u‖ ^ 2 = 1 := by rw [h1, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    have hmul : A.mulVec (fun t => u t) = hpos.isHermitian.eigenvalues k • (fun t => u t) := by
      simpa [u] using hpos.isHermitian.mulVec_eigenvectorBasis k
    have heval : ∑ t : T, ∑ s : T, u t * A t s * u s = hpos.isHermitian.eigenvalues k := by
      rw [← hquad (fun t => u t), hmul]
      simp only [dotProduct, star_trivial, Pi.smul_apply, smul_eq_mul]
      have : (∑ t : T, u t * (hpos.isHermitian.eigenvalues k * u t)) =
          hpos.isHermitian.eigenvalues k * ∑ t : T, (u t) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
      rw [this, hu_norm, mul_one]
    constructor
    · have hl := hP p hp hp4 T hT (fun t => u t)
      rw [hu_norm, mul_one, heval] at hl
      exact hl
    · have hu := hUpper p hp4 T (fun t => u t)
      rw [hu_norm, mul_one, heval] at hu
      exact hu
  have hi := (heig_bounds i).2
  have hj := (heig_bounds j).1
  have hK2 : 2 / δ ≤ (max 1 (Real.sqrt (2 / δ))) ^ 2 := by
    have hsq : Real.sqrt (2 / δ) ^ 2 = 2 / δ := Real.sq_sqrt (div_nonneg (by norm_num) hδ0.le)
    calc 2 / δ = Real.sqrt (2 / δ) ^ 2 := hsq.symm
      _ ≤ (max 1 (Real.sqrt (2 / δ))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg (2 / δ)) (le_max_right (1 : ℝ) (Real.sqrt (2 / δ))) 2
  have hmul_le : 2 ≤ (max 1 (Real.sqrt (2 / δ))) ^ 2 * δ := by
    have := (div_le_iff₀ hδ0).mp hK2
    linarith
  have hK2_nonneg : 0 ≤ (max 1 (Real.sqrt (2 / δ))) ^ 2 := sq_nonneg _
  exact hi.trans (hmul_le.trans (mul_le_mul_of_nonneg_left hj hK2_nonneg))

end OMA.R_randomstrasse29_paley_frame_condition_number_R2
