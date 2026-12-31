import OMAReductions.R_mo_441440_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at M = 450.
-/

namespace OMA.R_mo_441440_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ M : ℕ, 300 < M → M ≤ 450 → ∃ X : ℕ, M ≤ X ∧
    3 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1}.ncard ≤
      2 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime}.ncard

def H2 : Prop :=
  ∀ M : ℕ, 450 < M → M ≤ 600 → ∃ X : ℕ, M ≤ X ∧
    3 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1}.ncard ≤
      2 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime}.ncard

theorem main : H1 → H2 → OMA.R_mo_441440_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 M hlo hhi
  by_cases h : M ≤ 450
  · exact h1 M hlo h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_441440_R1_H2_R1_H2_R1_H1_R1
