import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/186863 (same even-step argument)
-- The list only contains odd residues. We prove descent without the restrictions.
-- H1 := ∀ (n : ℕ), n % 2 = 0 → 602 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 262144 ∈ ([239, 251, 487, 495, 743, 751, 763, 991, 1007, 1255, 1263, 1279, 1503, 1511, 1767, 2047, 2287, 2527, 2535, 2543, 2559, 2815, 3055, 3071, 3311, 3323, 3567, 3823, 3839, 16623, 16879, 16895, 17151, 17375, 17407, 17647, 17663, 17887, 17895, 17903, 17919, 18151, 18175, 18427, 18431, 18663, 18671, 18683, 18911, 18927, 18943, 19175, 19183, 19195, 19439, 19455, 19695, 19711, 19951, 19967, 20223, 33019, 33247, 33263, 33279, 33511, 33519, 33535, 33759, 33791, 34023, 34031, 34047, 34279, 34303, 34559, 34811, 34815, 35055, 35295, 35303, 35327, 35559, 35823, 35839, 36079, 36091, 36095, 36335, 36351, 36583, 36591, 36607, 49391, 49647, 49663, 49895, 49903, 49919, 50159, 50175, 50415, 50427, 50431, 50655, 50671, 50687, 50919, 50927, 50943, 51195, 51199, 51439, 51679, 51687, 51695, 51711, 51943, 52207, 52455, 52463, 52479, 52719, 52975] : List ℕ) →     ∃ k : ℕ, collatzStep^[k] n < n

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hEven hLow _ _
  refine ⟨1, ?_⟩
  change CollatzConjecture.collatzStep n < n
  rw [CollatzConjecture.collatzStep, if_pos (Nat.even_iff.mpr hEven)]
  exact Nat.div_lt_self (by omega) (by decide)
