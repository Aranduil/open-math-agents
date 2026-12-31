import OMAReductions.R_mo_441440_R1_H2_R1_H2_R1

/-!
Refine H2 at M = 1200.
-/

namespace OMA.R_mo_441440_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ M : ℕ, 600 < M → M ≤ 1200 → ∃ X : ℕ, M ≤ X ∧
    3 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1}.ncard ≤
      2 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime}.ncard

def H2 : Prop :=
  ∀ M : ℕ, 1200 < M → ∃ X : ℕ, M ≤ X ∧
    3 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1}.ncard ≤
      2 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime}.ncard

theorem main : H1 → H2 → OMA.R_mo_441440_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 M hlo
  by_cases h : M ≤ 1200
  · exact h1 M hlo h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_mo_441440_R1_H2_R1_H2_R1_H2_R1
