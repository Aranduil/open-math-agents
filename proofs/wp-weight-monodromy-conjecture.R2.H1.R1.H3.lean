import OMAReductions.R_wp_weight_monodromy_conjecture_R2_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open OMA.S_wp_weight_monodromy_conjecture
open scoped Padic

noncomputable section

theorem OMA.solution : OMA.R_wp_weight_monodromy_conjecture_R2_H1_R1.H3 := by
  intro ℓ d _ N C nil comm T
  let U := 1 + N*C
  have unit : IsUnit U := (comm.isNilpotent_mul_right nil).isUnit_one_add
  have eq : T = N * U := by unfold T U; rw [sq, mul_add, mul_one, mul_assoc]
  have cc : Commute N U := (Commute.one_right _).add_right ((Commute.refl N).mul_right comm)
  have ct : Commute T U := by rw [eq]; exact cc.mul_left (Commute.refl U)
  refine ⟨↑unit.unit⁻¹, Commute.units_inv_right (u := unit.unit) ct, ?_⟩
  rw [eq,mul_assoc,unit.mul_val_inv,mul_one]

end
