import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H2.R1
-- Credit: @Chokyotager

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro n h0 _ _ hmem _
  have hall : ∀ r ∈ ([196927, 196935, 197403, 197659, 197663, 197915, 198191, 198427, 198471, 198719, 198983, 199451, 199487, 199707, 199963, 199983, 199999, 200007, 200223, 200239, 200475, 200479, 200731, 200735, 200751, 213023, 213055] : List ℕ), r % 2 = 1 := by
    decide
  have hodd := hall _ hmem
  omega
