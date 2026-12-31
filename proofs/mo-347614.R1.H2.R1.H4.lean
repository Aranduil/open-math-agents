import OMAReductions.R_mo_347614_R1_H2_R1
import Mathlib

/-!
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
A square root of a transcendental generator would have order 1/2 at
zero. The proof uses only the integer trailing degrees after clearing
denominators. No coprimality convention on rational functions is needed.
-/
open IntermediateField Polynomial

theorem OMA.solution : OMA.R_mo_347614_R1_H2_R1.H4 := by
  intro M _ F U V hu _ hw
  obtain ⟨w,hw,e⟩ := hw
  have hle : F⟮U⟯ ≤ F⟮V⟯ := by
    apply adjoin_simple_le_iff.mpr
    exact e ▸ pow_mem hw 2
  by_contra! ge
  have eq := IntermediateField.eq_of_le_of_finrank_le' hle ge
  rw [← eq] at hw
  have hU : U ≠ 0 := by
    intro h
    apply hu
    rw [h]
    exact isAlgebraic_zero
  obtain ⟨P,Q,hw⟩ := (mem_adjoin_simple_iff F w).mp hw
  have hqv : aeval U Q ≠ 0 := by intro h;apply hU;rw [← e,hw,h];simp
  have hq : Q ≠ 0 := by intro h;simp [h] at hqv
  have hp : P ≠ 0 := by intro h;apply hU;rw [← e,hw,h];simp
  have he : P^2 = X*Q^2 := by
    apply transcendental_iff_injective.mp hu
    rw [map_mul,map_pow,map_pow,aeval_X]
    rw [hw,div_pow] at e
    exact (div_eq_iff (pow_ne_zero 2 hqv)).mp e
  have h := congrArg natTrailingDegree he
  rw [pow_two,pow_two,natTrailingDegree_mul hp hp,
    natTrailingDegree_mul X_ne_zero (mul_ne_zero hq hq),
    natTrailingDegree_X,natTrailingDegree_mul hq hq] at h
  omega
