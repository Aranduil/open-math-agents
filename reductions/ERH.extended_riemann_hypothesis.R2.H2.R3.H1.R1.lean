import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R3
import Mathlib

-- Reduction ERH.extended_riemann_hypothesis.R2.H2.R3.H1.R1 of step ERH.extended_riemann_hypothesis.R2.H2.R3.H1
-- Credit: @joseantoniovegaruiz2
-- Primitive non-vanishing plus the Euler-factor transfer from a character to its primitive character.

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R3_H1_R1

/-- No primitive Dirichlet L-function vanishes strictly to the right of the critical line (except the pole at 1). -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

/-- Euler-factor transfer from the primitive character of an imprimitive character. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) [NeZero χ.conductor],
    ¬ χ.IsPrimitive →
    ∀ s : ℂ, 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
      χ.primitiveCharacter.LFunction s ≠ 0 → χ.LFunction s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R3.H1 := by
  intro h1 h2 q _ χ s hgt hdisj
  by_cases hp : χ.IsPrimitive
  · exact h1 q χ hp s hgt hdisj
  · haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hdisj₀ : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
      rcases hdisj with hχ | hs
      · left
        intro h
        apply hχ
        calc χ = (DirichletCharacter.changeLevel χ.conductor_dvd_level) χ.primitiveCharacter :=
              (DirichletCharacter.changeLevel_primitiveCharacter χ).symm
          _ = (DirichletCharacter.changeLevel χ.conductor_dvd_level)
                (1 : DirichletCharacter ℂ χ.conductor) := by rw [h]
          _ = 1 := DirichletCharacter.changeLevel_one χ.conductor_dvd_level
      · exact Or.inr hs
    have hne₀ : χ.primitiveCharacter.LFunction s ≠ 0 :=
      h1 χ.conductor χ.primitiveCharacter (DirichletCharacter.primitiveCharacter_isPrimitive χ)
        s hgt hdisj₀
    exact h2 q χ hp s hgt hdisj hne₀

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R3_H1_R1
