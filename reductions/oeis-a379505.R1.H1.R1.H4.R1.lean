import OMAReductions.R_oeis_a379505_R1_H1_R1

-- Reduction oeis-a379505.R1.H1.R1.H4.R1 of step oeis-a379505.R1.H1.R1.H4
-- Credit: @Gonhog-Creator

/-!
Case split on the size of the surplus witness for the A379505
partition claim: a non-prime-power n > 1 whose divisor sum
satisfies sigma(n) + 1 = 2 * (n + c) with c >= 2 cannot have
a n = 1. Small candidates n <= 100 (H1) are a decidable finite
check per instance; the tail n > 100 (H2) carries the open
claim that a larger odd surplus forces a second partition.
-/

namespace OMA.R_oeis_a379505_R1_H1_R1_H4_R1

open OMA.S_oeis_a379505

/-- The small cases n <= 100, each a decidable instance. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 100 →
    ¬ (∃ p k : ℕ, p.Prime ∧ n = p ^ (k + 1)) →
    (∃ c : ℕ, 2 ≤ c ∧ n.divisors.sum id + 1 = 2 * (n + c)) →
    a n = 1 → ∃ k : ℕ, n = 2 ^ k

/-- The tail n > 100: the open claim that surplus c >= 2 forces a n != 1. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 100 < n →
    ¬ (∃ p k : ℕ, p.Prime ∧ n = p ^ (k + 1)) →
    (∃ c : ℕ, 2 ≤ c ∧ n.divisors.sum id + 1 = 2 * (n + c)) →
    a n = 1 → ∃ k : ℕ, n = 2 ^ k

theorem main : H1 → H2 → OMA.R_oeis_a379505_R1_H1_R1.H4 := by
  intro h1 h2 n hn hpp hc ha
  by_cases hb : n ≤ 100
  · exact h1 n hn hb hpp hc ha
  · exact h2 n hn (by omega) hpp hc ha

end OMA.R_oeis_a379505_R1_H1_R1_H4_R1
