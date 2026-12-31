import OMAReductions.R_mse_437110_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_437110_R1_H1

end OMA.P_mse_437110_R1_H1

theorem OMA.solution : OMA.R_mse_437110_R1.H1 := by
  intro x hodd hdig
  have hsq_odd : Odd (x ^ 2) := hodd.pow
  obtain ⟨k, hk⟩ := hsq_odd
  have hmem : x ^ 2 % 10 ∈ Nat.digits 10 (x ^ 2) := by
    rw [Nat.digits_def' (by omega) (by omega)]
    simp
  rcases hdig (x ^ 2 % 10) hmem with h0 | h1
  · omega
  · exact h1
