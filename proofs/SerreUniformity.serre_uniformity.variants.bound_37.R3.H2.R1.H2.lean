import OMAReductions.R_SerreUniformity_serre_uniformity_variants_bound_37_R3_H2_R1
import Mathlib

/-!
# At most twice the degree many nonzero points in a signed orbit
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
-/
open OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3.TorsionPlanes

theorem OMA.solution :
    OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3_H2_R1.H2 := by
  intro V _ X z trans fiber
  let S := MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) z
  have fin : S.Finite := by
    unfold S
    rw [orbit_poly]
    exact Polynomial.rootSet_finite _ _
  have bound := (signed_fibers S fin X (fun v nv => trans v nv) fiber).2
  rw [← orbit_size]
  exact bound
