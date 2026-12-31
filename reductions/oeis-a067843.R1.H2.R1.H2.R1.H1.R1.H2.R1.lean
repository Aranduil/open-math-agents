import OMAReductions.R_oeis_a067843_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at q = 300.
-/

namespace OMA.R_oeis_a067843_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ q b : ℕ, 150 < q → q ≤ 300 → q ≤ 300 → q.Prime → q % 4 = 3 → 7 ≤ q → 2 ≤ b →
    (∀ p ∈ (2 * q ^ b - 3).primeFactors, p % 3 = 2) →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

def H2 : Prop :=
  ∀ q b : ℕ, 300 < q → q ≤ 300 → q.Prime → q % 4 = 3 → 7 ≤ q → 2 ≤ b →
    (∀ p ∈ (2 * q ^ b - 3).primeFactors, p % 3 = 2) →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 q b hlo
  by_cases h : q ≤ 300
  · exact h1 q b hlo h
  · exact h2 q b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a067843_R1_H2_R1_H2_R1_H1_R1_H2_R1
