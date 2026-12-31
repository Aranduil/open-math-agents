import OMAReductions.R_oeis_a176187_R4_H1_R1_H2_R1

/-!
Refine H2 at n₀ = 1200.
-/

namespace OMA.R_oeis_a176187_R4_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a176187 hiding main

def H1 : Prop :=
  ∀ n₀ : ℕ, 600 < n₀ → n₀ ≤ 1200 → ∃ B : ℕ, ∀ m : ℕ, (2 * f^[m] n₀ + 1).Prime → f (f^[m] n₀) ≤ B

def H2 : Prop :=
  ∀ n₀ : ℕ, 1200 < n₀ → ∃ B : ℕ, ∀ m : ℕ, (2 * f^[m] n₀ + 1).Prime → f (f^[m] n₀) ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a176187_R4_H1_R1_H2_R1.H2 := by
  intro h1 h2 n₀ hlo
  by_cases h : n₀ ≤ 1200
  · exact h1 n₀ hlo h
  · exact h2 n₀ (Nat.lt_of_not_ge h)

end OMA.R_oeis_a176187_R4_H1_R1_H2_R1_H2_R1
