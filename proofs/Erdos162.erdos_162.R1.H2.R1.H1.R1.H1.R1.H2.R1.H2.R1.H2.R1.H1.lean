import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos162.erdos_162.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos162.erdos_162.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ (b : ℕ), b % 2 = 0 → b % 2 ≠ 0 → b % 2 ≠ 0 → 300 < b → ∃ l : ℝ, Tendsto (fun a : ℕ =>     Real.log (diagonalRamsey (3^b * 2^a)) / ((3:ℝ)^b * 2^a)) atTop (𝓝 l)

theorem OMA.solution : OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro b h0 h1
  exact absurd h0 h1
