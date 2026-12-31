import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H4_R1_H1_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R1.H4.R1.H1.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R1.H4.R1.H1.R1
-- Credit: @s618392
-- H1 := ∀ (n : ℕ), n % 2 = 0 → 1000 ≤ n → n ≤ 1300 → n % 256 ∈ ([231, 239, 251, 255] : List ℕ) → Nat.testBit 0xffeffefeffffdafeffeefbeeffdefafefeceeeb6ffcfdbcaeba4fffeffcffedaffeffefeffffdafeffeefbeeffcefadafadccfb6ffdffbfefbecfffeffcffedaffeefefeffdedafefacceb82dd5efafefedeefb6ffdffbfefbecfffeffcefadafecfe

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H4_R1_H1_R1.H1 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H4_R1_H1_R1.H1
  first
  | decide
  | (intros; omega)
  | (intros; simp only [Nat.odd_iff, Nat.even_iff] at *; omega)
  | (intros; norm_num at *; done)
  | (intros; norm_num at * <;> omega)
  | (intros; simp_all; done)
  | (intros; simp_all <;> omega)
  | (intros; contradiction)
  | (intros; exfalso; omega)
  | (intros; norm_num [Nat.odd_iff, Nat.even_iff] at *; omega)
  | (intros; simp_all [Nat.odd_iff, Nat.even_iff] <;> omega)
  | (intros; linarith)
  | (intros; nlinarith)
  | (intros; positivity)
  | (intros; tauto)
  | (intros; subst_vars; decide)
  | trivial
  | (intros; rfl)
  | (intros; aesop; done)
