import Mathlib

/-!
# Translating the mean-square estimate for a nonprincipal character

Source: https://mathoverflow.net/questions/504287
Credit: @Aranduil

The question asks whether the estimate in Montgomery and Vaughan, *Multiplicative
Number Theory II*, Theorem 18.13, remains valid on arbitrary translates. We use
the strict cutoff from the question. The book supplies the logarithmic factor
and assumes the generalized Riemann hypothesis for Dirichlet L-functions. For a
nonprincipal character its corrected sum and the sum below coincide.
-/

namespace OMA.S_mo_504287

open ArithmeticFunction

/-- All zeros in the open critical strip of every Dirichlet L-function lie on the critical line. -/
def dirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- The nonprincipal character is extended by zero on nonunits. The ceiling implements `n < x`
also at integral values of the real cutoff. -/
noncomputable def psi {q : ℕ} (χ : DirichletCharacter ℂ q) (x β : ℝ) : ℂ :=
  ∑ n ∈ Finset.range ⌈x⌉₊, (vonMangoldt n : ℂ) * χ (n : ZMod q) *
    Complex.exp (2 * Real.pi * β * Complex.I) ^ n

/-- One absolute implied constant works for every nonprincipal character and every translated interval. -/
def translatedEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ x : ℝ, 2 ≤ x → ∀ x₀ δ : ℝ, 0 < δ →
      (∫ β in x₀ - δ..x₀ + δ, ‖psi χ x β‖ ^ 2) ≤ C * δ * x * Real.log (q * x) ^ 4

/-- Does the Montgomery–Vaughan estimate remain valid on every translated interval under GRH? -/
theorem main : dirichletGRH → translatedEstimate := by
  sorry

end OMA.S_mo_504287
