import OMAReductions.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at b = 1200.
-/

namespace OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction
open Finset

def H1 : Prop :=
  ∀ b : ℕ, 600 < b → b ≤ 1200 → Odd b → 1 < b → 3 < (b*b).minFac → (b*b).primeFactors.card = 3 →
    (∀ p e m : ℕ, p.Prime → 0 < e → ¬ p ∣ m → b*b = p^e*m →
      p^e + p - 1 ≤ 3*sigma 1 m ∧ 3*sigma 1 m < 4*m) →
    3 * sigma 1 (b*b) + 1 ≠ 4*(b*b)

def H2 : Prop :=
  ∀ b : ℕ, 1200 < b → Odd b → 1 < b → 3 < (b*b).minFac → (b*b).primeFactors.card = 3 →
    (∀ p e m : ℕ, p.Prime → 0 < e → ¬ p ∣ m → b*b = p^e*m →
      p^e + p - 1 ≤ 3*sigma 1 m ∧ 3*sigma 1 m < 4*m) →
    3 * sigma 1 (b*b) + 1 ≠ 4*(b*b)

theorem main : H1 → H2 → OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 1200
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
