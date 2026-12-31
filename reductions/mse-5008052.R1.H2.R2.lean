import OMAReductions.R_mse_5008052_R1

-- Reduction mse-5008052.R1.H2.R2 of step mse-5008052.R1.H2
-- Credit: @Gonhog-Creator

/-!
Band split at p = 10^7 of the shifted-square prime representation
(every prime p = n^2 - q for prime q). H1 covers 30000 < p <= 10^7,
verified externally for every prime in the band by searching
n from isqrt p + 1 upward: zero failures, the largest offset needed
was 413. H2 is the open tail.
-/

namespace OMA.R_mse_5008052_R1_H2_R2

/-- Finite band, externally verified. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 30000 < p → p ≤ 10000000 →
    ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q

/-- Open tail. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10000000 < p →
    ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q

theorem main : H1 → H2 → OMA.R_mse_5008052_R1.H2 := by
  intro h1 h2 p hp hlo
  by_cases hle : p ≤ 10000000
  · exact h1 p hp hlo hle
  · exact h2 p hp (Nat.lt_of_not_ge hle)

end OMA.R_mse_5008052_R1_H2_R2
