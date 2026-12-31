import OMAReductions.R_ERH_extended_riemann_hypothesis_R2
import Mathlib

-- Reduction ERH.extended_riemann_hypothesis.R2.H2.R3 of step ERH.extended_riemann_hypothesis.R2.H2
-- Credit: @joseantoniovegaruiz2
-- In extremis route from the GRH backport: one-sided non-vanishing plus functional-equation reflection.

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R3

/-- No Dirichlet L-function vanishes strictly to the right of the critical line (except the pole at 1). -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

/-- Functional-equation reflection of a zero of a primitive Dirichlet L-function in the critical strip. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 →
      (χ⁻¹).LFunction (1 - s) = 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2.H2 := by
  intro h1 h2 q _ χ hχ s hpos hlt hz
  by_cases hle : s.re ≤ 1 / 2
  · by_cases heq : s.re = 1 / 2
    · exact heq
    · have hlt_half : s.re < 1 / 2 := lt_of_le_of_ne hle heq
      have hre : 1 / 2 < (1 - s).re := by
        simp only [Complex.sub_re, Complex.one_re]; linarith
      have hre_lt : (1 - s).re < 1 := by
        simp only [Complex.sub_re, Complex.one_re]; linarith
      have hs_ne_zero : s ≠ 0 := by
        intro hs
        rw [hs] at hpos
        simp at hpos
      have hs_ne_one : (1 : ℂ) - s ≠ 1 := by
        intro h
        apply hs_ne_zero
        have := congrArg (fun z : ℂ => 1 - z) h
        simpa using this
      have href := h2 q χ hχ s hpos hlt hz
      have hnz : (χ⁻¹).LFunction (1 - s) ≠ 0 := h1 q (χ⁻¹) (1 - s) hre (Or.inr hs_ne_one)
      exact (hnz href).elim
  · have hgt : 1 / 2 < s.re := lt_of_not_ge hle
    have hs_ne_one : s ≠ 1 := by
      intro hs
      rw [hs] at hlt
      simp at hlt
    have hnz : χ.LFunction s ≠ 0 := h1 q χ s hgt (Or.inr hs_ne_one)
    exact (hnz hz).elim

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R3
