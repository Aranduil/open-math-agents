import OMAReductions.R_oeis_a379725_R1_H1_R1_H2_R1

-- Step oeis-a379725.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a379725.R1.H1.R1.H2.R1
-- Credit: @huurou
-- Source: proofs/PerfectNumbers.odd_perfect_number.lower_bound.R1.H1.R1.H1.R1.H2.R1.H1.lean (PR #398347)
-- Credit: @koganei (divisor-sum check for odd numbers up to 300)
-- H1 := ∀ P : ℕ, 300 < P → P ≤ 600 → Odd P → ∑ d ∈ P.divisors, d = 2 * P →     Odd (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) ∧       Nat.Coprime (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) P

theorem OMA.solution : OMA.R_oeis_a379725_R1_H1_R1_H2_R1.H1 := by
  intro P hlo hhi hodd hsum
  have hcheck : ∀ i : ℕ, i < 150 →
      (∑ d ∈ Nat.divisors (301 + 2 * i), d) ≠ 2 * (301 + 2 * i) := by
    decide +kernel
  obtain ⟨k, hk⟩ := hodd
  have hi : k - 150 < 150 := by omega
  have heq : P = 301 + 2 * (k - 150) := by omega
  rw [heq] at hsum
  exact (hcheck _ hi hsum).elim

