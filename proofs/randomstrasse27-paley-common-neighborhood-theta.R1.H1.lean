import OMAReductions.R_randomstrasse27_paley_common_neighborhood_theta_R1
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with Gemini 4 Neon

/-!
Proof of `OMA.R_randomstrasse27_paley_common_neighborhood_theta_R1.H1`:
for any feasible `X` of `ϑ(Gᶜ)`, any positive semidefinite `D`, and `s, t : ℝ` with
`s + D i i + ∑ j, (if G.Adj i j then |s + D i j| else 0) ≤ t` for all `i`,
we have `s * ∑ i, ∑ j, X i j ≤ t`.

Let `M i i = t - s - D i i`, `M i j = -(s + D i j)` on edges of `G`, and `M i j = 0` on
non-edges. By Gershgorin's circle theorem every eigenvalue of `M` is nonnegative, so `M + D`
is positive semidefinite and `0 ≤ (X * (M + D)).trace = t - s * ∑ i, ∑ j, X i j`.
-/

theorem OMA.solution : OMA.R_randomstrasse27_paley_common_neighborhood_theta_R1.H1 :=
  by
  classical
  intro V _ G X D ⟨hXp, hXt, hX0⟩ hD s t hrow
  let M : Matrix V V ℝ := .of fun i j =>
    if i = j then t - s - D i i else if G.Adj i j then -(s + D i j) else 0
  have hM : M.IsHermitian := by
    ext i j
    obtain rfl | h := eq_or_ne i j
    · simp
    · simp [M, h, h.symm, G.adj_comm, ← hD.isHermitian.apply i j]
  have hMp : M.PosSemidef := by
    refine hM.posSemidef_iff_eigenvalues_nonneg.mpr fun a => ?_
    obtain ⟨k, hk⟩ := eigenvalue_mem_ball (Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      (Matrix.spectrum_toLin' M ▸ hM.eigenvalues_mem_spectrum_real a))
    have : ∑ j ∈ Finset.univ.erase k, ‖M k j‖ = ∑ j, if G.Adj k j then |s + D k j| else 0 := by
      refine (Finset.sum_congr rfl fun j hj => ?_).trans (Finset.sum_erase _ (by simp))
      simp [M, (Finset.ne_of_mem_erase hj).symm, apply_ite abs, -neg_add_rev]
    rw [this, Metric.mem_closedBall, Real.dist_eq, abs_le,
      show M k k = t - s - D k k from if_pos rfl] at hk
    simp only [Pi.zero_apply]
    linarith [hrow k]
  have h : 0 ≤ (X * (M + D)).trace := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hXp.nonneg
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    exact ((hMp.add hD).mul_mul_conjTranspose_same C).trace_nonneg
  have e : (X * (M + D)).trace = t * X.trace - s * ∑ i, ∑ j, X i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show t * X i i = ∑ j, if i = j then t * X i j else 0 by simp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Matrix.add_apply, show M i i = t - s - D i i from if_pos rfl]
      ring
    · rw [if_neg hij, Matrix.add_apply]
      by_cases hadj : G.Adj i j
      · rw [show M j i = -(s + D j i) by simp [M, Ne.symm hij, hadj.symm, -neg_add_rev]]
        ring
      · simp [hX0 i j ⟨hij, hadj⟩]
  rw [e, hXt, mul_one] at h
  linarith
