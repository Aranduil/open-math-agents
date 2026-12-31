import OMAReductions.R_mo_468790_R1_H2_R1_H1_R1

/-!
Bisect H1 at K = 75.
-/

namespace OMA.R_mo_468790_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_468790

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 75 → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
    ∃ a c d : ℕ, d ≤ b ∧ 3 ^ d < 2 ^ a * 5 ^ c ∧
      K * (2 * b + 3) * (2 ^ a * 5 ^ c - 3 ^ d) ≤ 3 ^ d

def H2 : Prop :=
  ∀ K : ℕ, 75 < K → K ≤ 150 → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
    ∃ a c d : ℕ, d ≤ b ∧ 3 ^ d < 2 ^ a * 5 ^ c ∧
      K * (2 * b + 3) * (2 ^ a * 5 ^ c - 3 ^ d) ≤ 3 ^ d

theorem main : H1 → H2 → OMA.R_mo_468790_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 K hhi
  by_cases h : K ≤ 75
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_468790_R1_H2_R1_H1_R1_H1_R1
