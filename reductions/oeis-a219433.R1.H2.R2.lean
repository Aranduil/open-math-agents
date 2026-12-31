import OMAReductions.R_oeis_a219433_R1

-- Reduction oeis-a219433.R1.H2.R2 of step oeis-a219433.R1.H2
-- Credit: @Gonhog-Creator

/-!
Band split at n = 200000 of the 3-smooth Sophie-Germain multiplier claim
(the n-th prime admits 2^i 3^j < p with p * 2^i 3^j + 1 prime). H1 covers
3000 < n <= 200000, verified externally for every index: for each n-th
prime p all 3-smooth m < p were tested via Miller-Rabin; zero failures.
H2 is the open tail.
-/

namespace OMA.R_oeis_a219433_R1_H2_R2

open OMA.S_oeis_a219433

/-- Finite band, externally verified. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n → n ≤ 200000 → n ≠ 522720 →
    ∃ i j : ℕ, 2 ^ i * 3 ^ j < prime n ∧
      (prime n * (2 ^ i * 3 ^ j) + 1).Prime

/-- Open tail. -/
def H2 : Prop := ∀ n : ℕ, 200000 < n → n ≠ 522720 →
    ∃ i j : ℕ, 2 ^ i * 3 ^ j < prime n ∧
      (prime n * (2 ^ i * 3 ^ j) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219433_R1.H2 := by
  intro h1 h2 n hlo hne
  by_cases hle : n ≤ 200000
  · exact h1 n hlo hle hne
  · exact h2 n (Nat.lt_of_not_ge hle) hne

end OMA.R_oeis_a219433_R1_H2_R2
