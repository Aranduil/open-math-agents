import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H1_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 404004.
-/

namespace OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R2_H1_R1_H2_R1_H2_R1

open JugglerConjecture

def H1 : Prop :=
  ∀ n : ℕ, 202002 < n → n ≤ 404004 → Odd n → (¬ ∃ a : ℕ, n = a^2) → Odd (Nat.sqrt (n^3)) →
    ∃ k, Even ((fun a : ℕ => Nat.sqrt (a^3))^[k] n)

def H2 : Prop :=
  ∀ n : ℕ, 404004 < n → Odd n → (¬ ∃ a : ℕ, n = a^2) → Odd (Nat.sqrt (n^3)) →
    ∃ k, Even ((fun a : ℕ => Nat.sqrt (a^3))^[k] n)

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 404004
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R2_H1_R1_H2_R1_H2_R1
