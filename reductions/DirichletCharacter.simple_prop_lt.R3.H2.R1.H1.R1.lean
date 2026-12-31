import OMAReductions.R_DirichletCharacter_simple_prop_lt_R3_H2_R1

/-!
Bisect H1 at M = 150.
-/

namespace OMA.R_DirichletCharacter_simple_prop_lt_R3_H2_R1_H1_R1

open ZetaZeros Filter Asymptotics Finset

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 150 → ∀ [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ∃ finite : (nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T)).Finite,
        1000 * (∑ z ∈ finite.toFinset, (analyticOrderNatAt (DirichletCharacter.LFunction χ) z) ^ 2) ≤
          1321 * N (DirichletCharacter.LFunction χ) T (2 * T)

def H2 : Prop :=
  ∀ M : ℕ, 150 < M → M ≤ 300 → ∀ [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ∃ finite : (nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T)).Finite,
        1000 * (∑ z ∈ finite.toFinset, (analyticOrderNatAt (DirichletCharacter.LFunction χ) z) ^ 2) ≤
          1321 * N (DirichletCharacter.LFunction χ) T (2 * T)

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_lt_R3_H2_R1.H1 := by
  intro h1 h2 M hhi
  by_cases h : M ≤ 150
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_DirichletCharacter_simple_prop_lt_R3_H2_R1_H1_R1
