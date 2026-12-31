import OMAReductions.R_arxiv_2610_22875_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- Write Q as B* B, then express the columns of B in an orthonormal
   basis of its range. This gives exactly rank Q rows, even for rank zero. -/

open scoped MatrixOrder InnerProductSpace
open Matrix

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_arxiv_2610_22875_R1_H1_R1.H2 := by
  classical
  intro ι _ Q hQ
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  let W := LinearMap.range (Matrix.toLpLin 2 2 B)
  have hdim : Module.finrank ℝ W = Q.rank := by
    unfold W
    rw [Matrix.toLpLin_eq_toLin, ← Matrix.rank_eq_finrank_range_toLin,
      hB, Matrix.star_eq_conjTranspose, Matrix.rank_conjTranspose_mul_self]
  let e := (stdOrthonormalBasis ℝ W).reindex (finCongr hdim)
  let v : ι → W := fun a => ⟨WithLp.toLp 2 (B.col a), by
    refine ⟨WithLp.toLp 2 (Pi.single a 1), ?_⟩
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_single_one]⟩
  let U := fun r a => ⟪e r, v a⟫_ℝ
  have gram (a b : ι) : Q a b = ∑ r, U r a * U r b := by
    calc
      Q a b = ⟪v a, v b⟫_ℝ := by
        change Q a b = ⟪WithLp.toLp 2 (B.col a), WithLp.toLp 2 (B.col b)⟫_ℝ
        rw [hB, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
          EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Matrix.col, mul_comm]
      _ = _ := by
        rw [← e.sum_inner_mul_inner (v a) (v b)]
        exact Finset.sum_congr rfl fun r _ => by rw [real_inner_comm (e r) (v a)]
  refine ⟨U, fun z => ?_⟩
  simp only [gram, sq, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  exact Finset.sum_congr rfl fun b _ => by ring
