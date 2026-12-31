import OMAReductions.R_mo_441440_R1_H2_R1

/-!
Bisect H1 at M = 150.
-/

namespace OMA.R_mo_441440_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 150 → ∃ X : ℕ, M ≤ X ∧
    3 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1}.ncard ≤
      2 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime}.ncard

def H2 : Prop :=
  ∀ M : ℕ, 150 < M → M ≤ 300 → ∃ X : ℕ, M ≤ X ∧
    3 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1}.ncard ≤
      2 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime}.ncard

theorem main : H1 → H2 → OMA.R_mo_441440_R1_H2_R1.H1 := by
  intro h1 h2 M hhi
  by_cases h : M ≤ 150
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_441440_R1_H2_R1_H1_R1
