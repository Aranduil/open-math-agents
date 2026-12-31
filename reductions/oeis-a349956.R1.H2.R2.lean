import OMAReductions.R_oeis_a349956_R1

-- Reduction oeis-a349956.R1.H2.R2 of step oeis-a349956.R1.H2
-- Credit: @Gonhog-Creator

/-!
Band split at n = 10^6 of the Zhi-Wei Sun representation claim
(m in {5,65,85}). H1 covers 150 < n <= 10^6, verified externally for every
n and all three m: enumerate s = z^4 + 4 w^4 divisible by m, need n - s/m
representable as x^2 + 2 y^2; zero failures (rep set size 247612 to 10^6).
Matches the independent check in note 2642408. H2 is the open tail.
-/

namespace OMA.R_oeis_a349956_R1_H2_R2

/-- Finite band, externally verified for all three m. -/
def H1 : Prop := ∀ m : ℕ, (m = 5 ∨ m = 65 ∨ m = 85) → ∀ n : ℕ,
    150 < n → n ≤ 1000000 →
    ∃ x y z w : ℕ, m * n = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4

/-- Open tail. -/
def H2 : Prop := ∀ m : ℕ, (m = 5 ∨ m = 65 ∨ m = 85) → ∀ n : ℕ,
    1000000 < n →
    ∃ x y z w : ℕ, m * n = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4

theorem main : H1 → H2 → OMA.R_oeis_a349956_R1.H2 := by
  intro h1 h2 m hm n hn
  by_cases hle : n ≤ 1000000
  · exact h1 m hm n hn hle
  · exact h2 m hm n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a349956_R1_H2_R2
