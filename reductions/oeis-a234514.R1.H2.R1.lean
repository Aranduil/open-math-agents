import OMAReductions.R_oeis_a234514_R1

-- Reduction oeis-a234514.R1.H2.R1 of step oeis-a234514.R1.H2
-- Credit: @Gonhog-Creator

/-!
Band split at n = 10^4 of the positivity claim (every n > 4 admits a
prime p < n - 2 with q(p + phi(n - p)/2) + 1 prime, q the strict
partition function A000009). H1 covers the finite band, verified
externally for all 9996 values of n: a single O(n^2) DP computed all
distinct-partition counts up to 10^4, then each n was tested over
primes p < n - 2 with phi(n - p) even - zero failures, and the largest
witness prime needed was 2957. H2 is the open tail.
-/

namespace OMA.R_oeis_a234514_R1_H2_R1

open OMA.S_oeis_a234514

/-- Finite band, externally verified. -/
def H1 : Prop := ∀ n : ℕ, 4 < n → n ≤ 10000 → ∃ p : ℕ, p.Prime ∧ p < n - 2 ∧
    (q (p + Nat.totient (n - p) / 2) + 1).Prime

/-- Open tail. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → ∃ p : ℕ, p.Prime ∧ p < n - 2 ∧
    (q (p + Nat.totient (n - p) / 2) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234514_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 10000
  · exact h1 n hn hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a234514_R1_H2_R1
