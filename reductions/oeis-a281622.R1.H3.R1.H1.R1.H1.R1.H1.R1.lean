import OMAReductions.R_oeis_a281622_R1_H3_R1_H1_R1_H1_R1

/-!
Bisect H1 at q = 75.
-/

namespace OMA.R_oeis_a281622_R1_H3_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ q a b : ℕ, q ≤ 75 → q.Prime → q ≠ 2 → 2 ≤ a → (a + 1).Prime → q % (a + 1) ≠ 1 → 1 ≤ b →
    (b + 1).Prime → (sigma 1 (q ^ a)).Prime → sigma 1 (q ^ a) = sigma 1 (2 ^ b) →
    sigma 1 (q ^ a) = 31

def H2 : Prop :=
  ∀ q a b : ℕ, 75 < q → q ≤ 150 → q.Prime → q ≠ 2 → 2 ≤ a → (a + 1).Prime → q % (a + 1) ≠ 1 → 1 ≤ b →
    (b + 1).Prime → (sigma 1 (q ^ a)).Prime → sigma 1 (q ^ a) = sigma 1 (2 ^ b) →
    sigma 1 (q ^ a) = 31

theorem main : H1 → H2 → OMA.R_oeis_a281622_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q a b hhi
  by_cases h : q ≤ 75
  · exact h1 q a b h
  · exact h2 q a b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a281622_R1_H3_R1_H1_R1_H1_R1_H1_R1
