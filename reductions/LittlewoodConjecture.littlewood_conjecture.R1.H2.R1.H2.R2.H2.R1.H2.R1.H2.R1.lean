import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at K = 1232.
-/

namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ K : ℕ, 616 < K → K ≤ 1232 → ∃ D : ℕ, 0 < D ∧ ∀ x y : ℤ,
    ∃ (a : ℤ) (A B : ℕ) (c : ℤ), |a| < (A : ℤ) ∧ 0 < B ∧
      (2 * (K : ℤ)^2 * A * B * (|a*x + B*y - c*D| + A + B) ≤ D ∨
       2 * (K : ℤ)^2 * A * B * (|a*y + B*x - c*D| + A + B) ≤ D)

def H2 : Prop :=
  ∀ K : ℕ, 1232 < K → ∃ D : ℕ, 0 < D ∧ ∀ x y : ℤ,
    ∃ (a : ℤ) (A B : ℕ) (c : ℤ), |a| < (A : ℤ) ∧ 0 < B ∧
      (2 * (K : ℤ)^2 * A * B * (|a*x + B*y - c*D| + A + B) ≤ D ∨
       2 * (K : ℤ)^2 * A * B * (|a*y + B*x - c*D| + A + B) ≤ D)

theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 K hlo
  by_cases h : K ≤ 1232
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
