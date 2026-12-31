import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H4_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H4_R1_H2_R1_H2_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ a t s k : ℕ, 600 < a → a ≤ 1200 → a+1 = 10*t → Odd t → 86 ≤ k → (Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
      2^(a+1)-1 ∣ k*s^2+10 ∧
      (∀ d : ℕ, d ∣ sigma 1 (2^a*s^2) → jacobiSym (-(10*(k:ℤ))) d ≠ -1)) →
    sigma 1 (2^a*s^2) ≠ k*(2^a*s^2)+5

def H2 : Prop :=
  ∀ a t s k : ℕ, 1200 < a → a+1 = 10*t → Odd t → 86 ≤ k → (Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
      2^(a+1)-1 ∣ k*s^2+10 ∧
      (∀ d : ℕ, d ∣ sigma 1 (2^a*s^2) → jacobiSym (-(10*(k:ℤ))) d ≠ -1)) →
    sigma 1 (2^a*s^2) ≠ k*(2^a*s^2)+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 a t s k hlo
  by_cases h : a ≤ 1200
  · exact h1 a t s k hlo h
  · exact h2 a t s k (Nat.lt_of_not_ge h)

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H4_R1_H2_R1_H2_R1
