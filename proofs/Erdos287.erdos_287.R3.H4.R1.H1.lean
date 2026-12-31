import OMAReductions.R_Erdos287_erdos_287_R3_H4_R1
import Mathlib
-- Step Erdos287.erdos_287.R3.H4.R1.H1: hypothesis H1 of reduction Erdos287.erdos_287.R3.H4.R1
-- Credit: @yidakra
-- B ≤ 338 gives 1000 * B ≤ 338000, which is below 1059 * 2 ^ 10835.
theorem OMA.solution : OMA.R_Erdos287_erdos_287_R3_H4_R1.H1 := by
  intro B _ h1 h2
  have h3 : 1024 ≤ 2 ^ 10835 := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 10 ≤ 10835 by norm_num))
  exact absurd h2 (by omega)
