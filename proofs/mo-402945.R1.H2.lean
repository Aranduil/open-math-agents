import OMAReductions.R_mo_402945_R1
import Mathlib

-- Credit: @benfavre

/-- The hypothesis of the second half is false: `WeierstrassCurve ℚ` is inhabited
(for instance by `E` itself), so `H2` holds vacuously. -/
theorem OMA.solution : OMA.R_mo_402945_R1.H2 := by
  intro E _inst hc
  exact absurd ⟨E⟩ hc
