import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H4_R1_H2_R1

/-!
Bisect H1 band (300, 600] at a = 450.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H4_R1_H2_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ a t s k : ℕ, 300 < a → a ≤ 450 → a+1 = 10*t → Odd t → 86 ≤ k → (Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
      2^(a+1)-1 ∣ k*s^2+10 ∧
      (∀ d : ℕ, d ∣ sigma 1 (2^a*s^2) → jacobiSym (-(10*(k:ℤ))) d ≠ -1)) →
    sigma 1 (2^a*s^2) ≠ k*(2^a*s^2)+5

def H2 : Prop :=
  ∀ a t s k : ℕ, 450 < a → a ≤ 600 → a+1 = 10*t → Odd t → 86 ≤ k → (Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
      2^(a+1)-1 ∣ k*s^2+10 ∧
      (∀ d : ℕ, d ∣ sigma 1 (2^a*s^2) → jacobiSym (-(10*(k:ℤ))) d ≠ -1)) →
    sigma 1 (2^a*s^2) ≠ k*(2^a*s^2)+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 a t s k hlo hhi
  by_cases h : a ≤ 450
  · exact h1 a t s k hlo h
  · exact h2 a t s k (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H4_R1_H2_R1_H1_R1
