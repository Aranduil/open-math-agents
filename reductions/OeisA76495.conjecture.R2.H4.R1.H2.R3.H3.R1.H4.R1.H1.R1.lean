import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H4_R1

/-!
Bisect H1 at a = 150.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H4_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ a t s k : ℕ, a ≤ 150 → a+1 = 10*t → Odd t → 86 ≤ k → (Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
      2^(a+1)-1 ∣ k*s^2+10 ∧
      (∀ d : ℕ, d ∣ sigma 1 (2^a*s^2) → jacobiSym (-(10*(k:ℤ))) d ≠ -1)) →
    sigma 1 (2^a*s^2) ≠ k*(2^a*s^2)+5

def H2 : Prop :=
  ∀ a t s k : ℕ, 150 < a → a ≤ 300 → a+1 = 10*t → Odd t → 86 ≤ k → (Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
      2^(a+1)-1 ∣ k*s^2+10 ∧
      (∀ d : ℕ, d ∣ sigma 1 (2^a*s^2) → jacobiSym (-(10*(k:ℤ))) d ≠ -1)) →
    sigma 1 (2^a*s^2) ≠ k*(2^a*s^2)+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H4_R1.H1 := by
  intro h1 h2 a t s k hhi
  by_cases h : a ≤ 150
  · exact h1 a t s k h
  · exact h2 a t s k (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H4_R1_H1_R1
