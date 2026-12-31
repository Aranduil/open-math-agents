import OMAReductions.R_mse_2012619_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2012619_R1_H1

lemma floor_three_div_two_pow (k : ℕ) :
    ⌊(3 / 2 : ℝ) ^ k⌋ = ((3 ^ k) / (2 ^ k) : ℤ) := by
  have hcast : ((3 / 2 : ℝ) ^ k) = (((3 : ℤ) ^ k : ℤ) : ℝ) / (((2 : ℤ) ^ k : ℤ) : ℝ) := by
    rw [div_pow]
    push_cast
    rfl
  rw [hcast, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]

end OMA.P_mse_2012619_R1_H1

theorem OMA.solution : OMA.R_mse_2012619_R1.H1 := by
  unfold OMA.R_mse_2012619_R1.H1
  intro k
  rw [OMA.P_mse_2012619_R1_H1.floor_three_div_two_pow k]
  have hmod : ((3 ^ k) % (2 ^ k) : ℤ) = (3 : ℤ) ^ k - (2 : ℤ) ^ k * ((3 ^ k) / (2 ^ k) : ℤ) :=
    Int.emod_def ((3 : ℤ) ^ k) ((2 : ℤ) ^ k)
  rw [hmod]
