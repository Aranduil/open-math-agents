import OMAReductions.R_oeis_a280074_R1_H1_R1_H2_R1

-- Step oeis-a280074.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a280074.R1.H1.R1.H2.R1
-- Credit: @op200
-- H2 := ∀ m : ℕ, 7814853364204051720684 < m → m ≤ 7814853364204051720684 → ¬ ∀ i < 8, ...

/-- The two bounds on m contradict each other, so the implication is vacuous. -/
theorem OMA.solution : OMA.R_oeis_a280074_R1_H1_R1_H2_R1.H2 := by
  intro m hm hmle
  omega
