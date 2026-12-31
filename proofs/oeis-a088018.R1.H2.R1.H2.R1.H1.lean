import OMAReductions.R_oeis_a088018_R1_H2_R1_H2_R1

-- Step oeis-a088018.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a088018.R1.H2.R1.H2.R1
-- H1 := ∀ n : ℕ, 1150 < n → n ≤ 4000 → ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime
-- The twin primes 2027, 2029 serve n ≤ 2027; the twin primes 4019, 4021 serve the rest.

theorem OMA.solution : OMA.R_oeis_a088018_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2
  rcases Nat.lt_or_ge n 2028 with h | h
  · exact ⟨2027, by omega, by omega, by norm_num, by norm_num⟩
  · exact ⟨4019, by omega, by omega, by norm_num, by norm_num⟩
