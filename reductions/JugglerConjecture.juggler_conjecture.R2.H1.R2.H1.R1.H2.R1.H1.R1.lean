import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H1_R2_H1_R1_H2_R1

/-!
Bisect H1 band (101001, 202002] at n = 151501.
-/

namespace OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R2_H1_R1_H2_R1_H1_R1

open JugglerConjecture

def H1 : Prop :=
  ∀ n : ℕ, 101001 < n → n ≤ 151501 → Odd n → (¬ ∃ a : ℕ, n = a^2) → Odd (Nat.sqrt (n^3)) →
    ∃ k, Even ((fun a : ℕ => Nat.sqrt (a^3))^[k] n)

def H2 : Prop :=
  ∀ n : ℕ, 151501 < n → n ≤ 202002 → Odd n → (¬ ∃ a : ℕ, n = a^2) → Odd (Nat.sqrt (n^3)) →
    ∃ k, Even ((fun a : ℕ => Nat.sqrt (a^3))^[k] n)

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 151501
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R2_H1_R1_H2_R1_H1_R1
