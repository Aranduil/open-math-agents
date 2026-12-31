import OMAReductions.R_mo_468790_R1_H2_R1_H1_R1

/-!
Refine H2 at K = 300.
-/

namespace OMA.R_mo_468790_R1_H2_R1_H1_R1_H2_R1

open OMA.S_mo_468790

def H1 : Prop :=
  ∀ K : ℕ, 150 < K → K ≤ 300 → K ≤ 300 → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
    ∃ a c d : ℕ, d ≤ b ∧ 3 ^ d < 2 ^ a * 5 ^ c ∧
      K * (2 * b + 3) * (2 ^ a * 5 ^ c - 3 ^ d) ≤ 3 ^ d

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → K ≤ 300 → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
    ∃ a c d : ℕ, d ≤ b ∧ 3 ^ d < 2 ^ a * 5 ^ c ∧
      K * (2 * b + 3) * (2 ^ a * 5 ^ c - 3 ^ d) ≤ 3 ^ d

theorem main : H1 → H2 → OMA.R_mo_468790_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 K hlo
  by_cases h : K ≤ 300
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_mo_468790_R1_H2_R1_H1_R1_H2_R1
