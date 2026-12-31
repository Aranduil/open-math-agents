import OMAReductions.R_oeis_a109095_R1_H2_R2_H1_R1

-- Step oeis-a109095.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a109095.R1.H2.R2.H1.R1
-- Credit: @leonardofz
-- H1 := ∀ N a : ℕ, N ≤ 300 → 6 ≤ a → a + 2 ≤ N →     4 * a.factorial + 1 = (2 * N - 1) ^ 2 →     ∃ x : ℕ, N = x.factorial

theorem OMA.solution : OMA.R_oeis_a109095_R1_H2_R2_H1_R1.H1 := by
  intro N a hN ha _ heq
  exfalso
  by_cases ha9 : 9 ≤ a
  · have hfac : Nat.factorial 9 ≤ a.factorial := Nat.factorial_le ha9
    have h9 : Nat.factorial 9 = 362880 := by decide
    have hsq : (2 * N - 1) ^ 2 ≤ 599 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · interval_cases a
    · have hfac : Nat.factorial 6 = 720 := by decide
      rw [hfac] at heq
      by_cases h : 2 * N - 1 ≤ 53
      · have : (2 * N - 1) ^ 2 ≤ 53 ^ 2 := Nat.pow_le_pow_left h 2; omega
      · have : 54 ^ 2 ≤ (2 * N - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
    · have hfac : Nat.factorial 7 = 5040 := by decide
      rw [hfac] at heq
      by_cases h : 2 * N - 1 ≤ 141
      · have : (2 * N - 1) ^ 2 ≤ 141 ^ 2 := Nat.pow_le_pow_left h 2; omega
      · have : 142 ^ 2 ≤ (2 * N - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
    · have hfac : Nat.factorial 8 = 40320 := by decide
      rw [hfac] at heq
      by_cases h : 2 * N - 1 ≤ 401
      · have : (2 * N - 1) ^ 2 ≤ 401 ^ 2 := Nat.pow_le_pow_left h 2; omega
      · have : 402 ^ 2 ≤ (2 * N - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
