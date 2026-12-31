import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R1_H1_R1_H2_R1_H2_R1

/-!
The gap of two in the Surányi equation gives a square on one side.
For a at most 1200 this square is bounded by 2403 squared. Already
at b equal to 10 the factorial side exceeds that bound, and it
remains larger by monotonicity.
-/

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a b _ ha hb _
  apply ne_of_lt
  calc
    (2 * a + 3) ^ 2 ≤ 2403 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ < 4 * Nat.factorial 10 + 1 := by decide
    _ ≤ 4 * b.factorial + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.factorial_le (by omega))) 1
