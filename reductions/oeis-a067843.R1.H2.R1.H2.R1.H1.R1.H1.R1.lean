import OMAReductions.R_oeis_a067843_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at q = 75.
-/

namespace OMA.R_oeis_a067843_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ q b : ℕ, q ≤ 75 → q.Prime → q % 4 = 3 → 7 ≤ q → 2 ≤ b →
    (∀ p ∈ (2 * q ^ b - 3).primeFactors, p % 3 = 2) →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

def H2 : Prop :=
  ∀ q b : ℕ, 75 < q → q ≤ 150 → q.Prime → q % 4 = 3 → 7 ≤ q → 2 ≤ b →
    (∀ p ∈ (2 * q ^ b - 3).primeFactors, p % 3 = 2) →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 q b hhi
  by_cases h : q ≤ 75
  · exact h1 q b h
  · exact h2 q b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a067843_R1_H2_R1_H2_R1_H1_R1_H1_R1
