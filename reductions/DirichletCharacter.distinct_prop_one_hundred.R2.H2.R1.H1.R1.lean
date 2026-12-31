import OMAReductions.R_DirichletCharacter_distinct_prop_one_hundred_R2_H2_R1

/-!
Bisect H1 at M = 150.
-/

namespace OMA.R_DirichletCharacter_distinct_prop_one_hundred_R2_H2_R1_H1_R1

open ZetaZeros Filter Asymptotics

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 150 → ∀ [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (j - 1) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ j * Nd (DirichletCharacter.LFunction χ) T (2 * T)

def H2 : Prop :=
  ∀ M : ℕ, 150 < M → M ≤ 300 → ∀ [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (j - 1) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ j * Nd (DirichletCharacter.LFunction χ) T (2 * T)

theorem main : H1 → H2 → OMA.R_DirichletCharacter_distinct_prop_one_hundred_R2_H2_R1.H1 := by
  intro h1 h2 M hhi
  by_cases h : M ≤ 150
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_DirichletCharacter_distinct_prop_one_hundred_R2_H2_R1_H1_R1
