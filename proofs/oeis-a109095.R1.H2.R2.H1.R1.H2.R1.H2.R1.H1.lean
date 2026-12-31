import OMAReductions.R_oeis_a109095_R1_H2_R2_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

-- The endpoints force a = 9. Its discriminant lies strictly between
-- the odd squares corresponding to N = 602 and N = 603.
private theorem factorial_window {N a : ℕ} (lo : 202 ≤ N) (hi : N ≤ 1905)
    (eq : 4 * a.factorial + 1 = (2 * N - 1) ^ 2) : False := by
  have lower := Nat.pow_le_pow_left (show 403 ≤ 2 * N - 1 by omega) 2
  have upper := Nat.pow_le_pow_left (show 2 * N - 1 ≤ 3809 by omega) 2
  have ha : a = 9 := by
    by_cases h : a ≤ 8
    · have bound : a.factorial ≤ 40320 := Nat.factorial_le h
      omega
    by_cases h' : 10 ≤ a
    · have bound : 3628800 ≤ a.factorial := Nat.factorial_le h'
      omega
    omega
  subst a
  change 1451521 = (2 * N - 1) ^ 2 at eq
  by_cases h : N ≤ 602
  · have := Nat.pow_le_pow_left (show 2 * N - 1 ≤ 1203 by omega) 2
    omega
  · have := Nat.pow_le_pow_left (show 1205 ≤ 2 * N - 1 by omega) 2
    omega

theorem OMA.solution : OMA.R_oeis_a109095_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro N a lo hi _ _ eq
  exact (factorial_window (by omega) (by omega) eq).elim
