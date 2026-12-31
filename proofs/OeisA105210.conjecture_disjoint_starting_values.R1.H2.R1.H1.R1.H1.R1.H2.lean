import OMAReductions.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1_H1_R1_H1_R1

-- Step OeisA105210.conjecture_disjoint_starting_values.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction OeisA105210.conjecture_disjoint_starting_values.R1.H2.R1.H1.R1.H1.R1
-- Credit: @sturdy4days
-- Source: https://oeis.org/A105210

/-!
No admissible starting value lies strictly above 150 and at most 300.
The neighbouring branches retain all five genuine starting values.
-/

theorem OMA.solution : OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro j _ hlo hhi hj
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
  omega
