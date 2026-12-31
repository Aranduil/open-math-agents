import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H3_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H3_R1_H1_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ a t s : ℕ, a ≤ 75 → a+1 = 10*t → (t = 1 ∨ (t.Prime ∧ (t%52 = 3 ∨ t%52 = 49))) →
    (7 ∣ s → 7 ≤ s.factorization 7) → (Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
      2^(a+1)-1 ∣ 53*s^2+10 ∧
      (∀ d : ℕ, d ∣ sigma 1 (2^a*s^2) → jacobiSym (-(10*(53:ℤ))) d ≠ -1)) →
    sigma 1 (2^a*s^2) ≠ 53*(2^a*s^2)+5

def H2 : Prop :=
  ∀ a t s : ℕ, 75 < a → a ≤ 150 → a+1 = 10*t → (t = 1 ∨ (t.Prime ∧ (t%52 = 3 ∨ t%52 = 49))) →
    (7 ∣ s → 7 ≤ s.factorization 7) → (Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
      2^(a+1)-1 ∣ 53*s^2+10 ∧
      (∀ d : ℕ, d ∣ sigma 1 (2^a*s^2) → jacobiSym (-(10*(53:ℤ))) d ≠ -1)) →
    sigma 1 (2^a*s^2) ≠ 53*(2^a*s^2)+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 a t s hhi
  by_cases h : a ≤ 75
  · exact h1 a t s h
  · exact h2 a t s (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H3_R1_H1_R1_H1_R1
