import OMAReductions.R_mo_235576_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at b = 1200.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ b q : ℕ, 600 < b → b ≤ 1200 → Odd b → b.primeFactors.Nontrivial → q.Prime → 5 ≤ q →
    (∀ p : ℕ, p.Prime → p ∣ b → q < p) →
    (q = 5 → ¬ 7 ∣ b → 3 ≤ b.primeFactors.card) →
    8 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    q * (sigma 1 (b ^ 2) - b ^ 2) ≠ b ^ 2 - 1

def H2 : Prop :=
  ∀ b q : ℕ, 1200 < b → Odd b → b.primeFactors.Nontrivial → q.Prime → 5 ≤ q →
    (∀ p : ℕ, p.Prime → p ∣ b → q < p) →
    (q = 5 → ¬ 7 ∣ b → 3 ≤ b.primeFactors.card) →
    8 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    q * (sigma 1 (b ^ 2) - b ^ 2) ≠ b ^ 2 - 1

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b q hlo
  by_cases h : b ≤ 1200
  · exact h1 b q hlo h
  · exact h2 b q (Nat.lt_of_not_ge h)

end OMA.R_mo_235576_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
