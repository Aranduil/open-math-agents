import OMAReductions.R_OeisA4290_conjecture_R2_H2_R3_H1_R1_H1_R1

/-!
Bisect H1 at t = 75.
-/

namespace OMA.R_OeisA4290_conjecture_R2_H2_R3_H1_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ t e d : ℕ, t ≤ 75 → e ≤ 3 → 0 < 9*t+e → 2^e*10^t < d → d.Coprime 10 →
    d < 10^(9*t+e) → (9*t+e ≠ 18 ∨ 999 < d) →
    ∃ j : ℕ, 0 < j ∧ j < d ∧
      (∀ i < 9*t+e, 10^(9*t+e)*j / d / 10^i % 10 ≤ 8) ∧
      ∃ i < 9*t+e, 10^(9*t+e)*j / d / 10^i % 10 < 8

def H2 : Prop :=
  ∀ t e d : ℕ, 75 < t → t ≤ 150 → e ≤ 3 → 0 < 9*t+e → 2^e*10^t < d → d.Coprime 10 →
    d < 10^(9*t+e) → (9*t+e ≠ 18 ∨ 999 < d) →
    ∃ j : ℕ, 0 < j ∧ j < d ∧
      (∀ i < 9*t+e, 10^(9*t+e)*j / d / 10^i % 10 ≤ 8) ∧
      ∃ i < 9*t+e, 10^(9*t+e)*j / d / 10^i % 10 < 8

theorem main : H1 → H2 → OMA.R_OeisA4290_conjecture_R2_H2_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 t e d hhi
  by_cases h : t ≤ 75
  · exact h1 t e d h
  · exact h2 t e d (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA4290_conjecture_R2_H2_R3_H1_R1_H1_R1_H1_R1
