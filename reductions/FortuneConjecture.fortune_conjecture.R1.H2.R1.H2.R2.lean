import OMAReductions.R_FortuneConjecture_fortune_conjecture_R1_H2_R1

-- Reduction FortuneConjecture.fortune_conjecture.R1.H2.R1.H2.R2 of step FortuneConjecture.fortune_conjecture.R1.H2.R1.H2
-- Credit: @Gonhog-Creator

/-!
Band split at n = 200 of the Fortune square bound (every n >= 4 admits
a prime in (p_n# + 2, p_n# + p_{n+1}^2)). H1 covers the finite band,
verified externally for all 4 <= n <= 200 by computing the primorial
exactly and scanning for the least prime above p_n# + 2 with
Miller-Rabin - zero failures, and the largest offset needed was 3559
(the square bound at n = 200 is ~1.6e6). H2 is the open tail.
-/

namespace OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1_H2_R2

/-- Finite band, externally verified. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 200 →
    ∃ q : ℕ, q.Prime ∧
      primorial (Nat.nth Nat.Prime n) + 2 < q ∧
      q < primorial (Nat.nth Nat.Prime n) + (Nat.nth Nat.Prime (n + 1)) ^ 2

/-- Open tail. -/
def H2 : Prop := ∀ n : ℕ, 200 < n →
    ∃ q : ℕ, q.Prime ∧
      primorial (Nat.nth Nat.Prime n) + 2 < q ∧
      q < primorial (Nat.nth Nat.Prime n) + (Nat.nth Nat.Prime (n + 1)) ^ 2

theorem main : H1 → H2 → OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 200
  · exact h1 n hn hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1_H2_R2
