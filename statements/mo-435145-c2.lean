-- corrects: mo-435145
import Mathlib

/-!
Source: https://mathoverflow.net/questions/435145
Formalization: AI-generated

The exponent is the guess in Will Sawin’s comment. We choose the all-integer
range to retain both axes, since dropping b = 0 loses a term of order √x.
Each absolute-value pair receives its exact sign multiplicity.
-/

namespace OMA.S_mo_435145_c2

noncomputable def mangoldt (m : ℕ) : ℝ := by
  classical
  exact if ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ m = p ^ k
    then Real.log (m.minFac : ℝ) else 0

noncomputable def weightedSum (x : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (⌊x⌋₊ + 1),
    ∑ b ∈ Finset.range (⌊x⌋₊ + 1),
      if 0 < a ^ 2 + b ^ 4 ∧ ((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x
      then (if a = 0 ∨ b = 0 then (2 : ℝ) else 4) * mangoldt (a ^ 2 + b ^ 4) else 0

noncomputable def kappa : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 4)

theorem main :
    ∀ ε : ℝ, 0 < ε →
      ∃ C X : ℝ, 0 < C ∧ 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
        |weightedSum x - (16 * kappa / Real.pi) * Real.rpow x (3 / 4)| ≤
          C * Real.rpow x (3 / 8 + ε) := by
  sorry

end OMA.S_mo_435145_c2
