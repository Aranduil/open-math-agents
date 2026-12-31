import OMAReductions.R_OeisA218585_conjecture_1_R1_H2_R1

-- Reduction OeisA218585.conjecture_1.R1.H2.R1.H2.R1 of step OeisA218585.conjecture_1.R1.H2.R1.H2
-- Credit: @Gonhog-Creator

/-!
Band split at n = 10^6 for the norm-form Goldbach claim a n > 0
(x + y = n with x^2 + x y + y^2 prime). H1 covers 3000 < n <= 10^6,
verified externally for every n in the band by Miller-Rabin search over
x <= n/2: zero failures, the largest x needed was 277. H2 is the open tail.
-/

namespace OMA.R_OeisA218585_conjecture_1_R1_H2_R1_H2_R1

/-- Finite band, externally verified. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n → n ≤ 1000000 →
    0 < OeisA218585.a n

/-- Open tail. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n →
    0 < OeisA218585.a n

theorem main : H1 → H2 → OMA.R_OeisA218585_conjecture_1_R1_H2_R1.H2 := by
  intro h1 h2 n h3 h3000
  by_cases hle : n ≤ 1000000
  · exact h1 n h3000 hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_OeisA218585_conjecture_1_R1_H2_R1_H2_R1
