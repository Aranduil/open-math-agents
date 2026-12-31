import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H1_R1_H2_R1

-- Step OeisA76495.conjecture.R2.H4.R1.H2.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA76495.conjecture.R2.H4.R1.H2.R3.H1.R1.H2.R1
-- Credit: @Guria
-- OEIS A076495 records computational bounds by Alekseyev, Sullivan and Sponaugle.

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H1_R1_H2_R1.H1 := by
  intro n lo hi _ _ _ dvd _ _ _
  obtain ⟨k, rfl⟩ := dvd
  have hk : 76 ≤ k := by omega
  have hk' : k ≤ 150 := by omega
  interval_cases k <;> decide +kernel
