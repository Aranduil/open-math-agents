import OMAReductions.R_oeis_a402155_R1_H4_R1_H1_R1

-- Step oeis-a402155.R1.H4.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a402155.R1.H4.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ m : ℤ, 0 < m → m = 0 → ∃ B : ℝ, ∀ N : ℕ, |(c N m : ℝ) - N * q m| ≤ B

theorem OMA.solution : OMA.R_oeis_a402155_R1_H4_R1_H1_R1.H2 := by
  intro x
  repeat' (first | (exfalso; omega) | (exfalso; linarith) | intro _)
