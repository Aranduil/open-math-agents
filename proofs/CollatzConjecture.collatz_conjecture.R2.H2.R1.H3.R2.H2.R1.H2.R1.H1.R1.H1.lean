import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R1.H1.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a2c212db41a13dbbef496be73b0e9060062f8b1/reductions/CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R1.H1.R1.lean

private def rs : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]

private theorem empty : rs.filter (fun x => decide (x % 2 = 0)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro n he _ h
  have hp : n % 1024 % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd n (show 2 ∣ 1024 by decide), he]
  have hin : n % 1024 ∈ rs.filter (fun x => decide (x % 2 = 0)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hp⟩
  rw [empty] at hin
  exact False.elim (List.not_mem_nil hin)
