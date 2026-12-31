-- corrects: mo-257494
import Mathlib

/-!
# Derivative and jump behavior of a parameter-dependent integral with indicator and max

Source: https://mathoverflow.net/questions/257494
Question body and comments 634843, 634845, 634847, 634849, 634944.
Extends and corrects the parent statement `mo-257494` (AI-generated with Codex,
model gpt-6.2, submitted by `@Genbox`).
Formalization: Credit: @yhay81.

The question considers
`F(x) = ∫_a^b 1_{v + x - h(v) ≥ 0} max(h(v) - y - x, 0) dv`
for a continuous function `h` and constant `y > 0`, asks how to apply the fundamental theorem
of calculus or Leibniz's rule to compute `dF/dx`, and wonders whether `dF/dx` contains a
Dirac delta term `δ(x)`.

This corrected edition states:
1. General Leibniz derivative formula: for any `a < b`, `y > 0`, `x₀ : ℝ`, `v₀ ∈ (a, b)`,
   and `h` continuous on `[a, b]` such that `v ↦ v - h v` is strictly increasing on `[a, b]`,
   `v₀ - h v₀ = -x₀`, `h` has derivative `d < 1` at `v₀`, and `{v ∈ [a, b] | h v = y + x₀}`
   has Lebesgue measure zero, `Fgen a b y h` is differentiable at `x₀` with derivative
   `max (h v₀ - y - x₀) 0 / (1 - d) - ∫ v in v₀..b, (if y + x₀ < h v then 1 else 0)`.
   (No Dirac delta appears at interior crossing points.)
2. Continuity criterion: for any `a ≤ b`, `y > 0`, `x₀ : ℝ`, and `h` continuous on `[a, b]`,
   if `{v ∈ [a, b] | v + x₀ - h v = 0}` has Lebesgue measure zero, then `Fgen a b y h` is
   continuous at `x₀`.
3. Finite kink (non-differentiability without a jump) at the boundary `x₀ = h a - a`:
   under the same monotonicity and derivative assumptions at `v₀ = a` with `y < a`, the left
   derivative is `(a - y) / (1 - d) - ∫ v in a..b, (if y + x₀ < h v then 1 else 0)` and the
   right derivative is `-∫ v in a..b, (if y + x₀ < h v then 1 else 0)`, so `Fgen a b y h` is
   continuous at `x₀` yet not differentiable there.
4. General flat-cutoff jump formula: for any `a ≤ b`, `y > 0`, and `c : ℝ`, when
   `h v = v + c` (so `v - h v` is constant), `Fgen a b y h` vanishes for `x < c`, equals
   `∫ v in a..b, max (v + c - y - x) 0` for `x ≥ c`, and has right limit
   `∫ v in a..b, max (v - y) 0` at `c` (strictly positive when `a < b` and `y < b`, yielding a jump
   discontinuity corresponding to a Dirac delta weight in the distributional derivative).
5. The parent statement `mo-257494` (`a = 0`, `b = 1`, `y = 1/4`, `h = id`) preserved
   verbatim.

Not covered: distributional derivatives in the space of Schwartz distributions, functions `h`
where `v ↦ v - h v` is non-monotone (multiple moving crossing points), and cases where
`{v ∈ [a, b] | h v = y + x₀}` has positive Lebesgue measure.
-/

namespace OMA.S_mo_257494_c2

open MeasureTheory Set Filter Topology

/-- General parameter-dependent integral from MO 257494. -/
noncomputable def Fgen (a b y : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v in a..b, if 0 ≤ v + x - h v then max (h v - y - x) 0 else 0

/-- Parent specialization `a = 0`, `b = 1`, `y = 1/4`, `h = id` from `mo-257494`. -/
noncomputable def F (x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, if 0 ≤ v + x - v then max (v - 1 / 4 - x) 0 else 0

theorem main :
    (∀ (a b y x₀ v₀ d : ℝ) (h : ℝ → ℝ),
        a < b → 0 < y → v₀ ∈ Ioo a b → ContinuousOn h (Icc a b) →
        StrictMonoOn (fun v => v - h v) (Icc a b) →
        v₀ - h v₀ = -x₀ → HasDerivAt h d v₀ → d < 1 →
        volume {v ∈ Icc a b | h v = y + x₀} = 0 →
        HasDerivAt (Fgen a b y h)
          (max (h v₀ - y - x₀) 0 / (1 - d) -
            ∫ v in v₀..b, if y + x₀ < h v then (1 : ℝ) else 0) x₀) ∧
    (∀ (a b y x₀ : ℝ) (h : ℝ → ℝ),
        a ≤ b → 0 < y → ContinuousOn h (Icc a b) →
        volume {v ∈ Icc a b | v + x₀ - h v = 0} = 0 →
        ContinuousAt (Fgen a b y h) x₀) ∧
    (∀ (a b y d : ℝ) (h : ℝ → ℝ),
        a < b → 0 < y → y < a → ContinuousOn h (Icc a b) →
        StrictMonoOn (fun v => v - h v) (Icc a b) →
        HasDerivAt h d a → d < 1 →
        volume {v ∈ Icc a b | h v = y + (h a - a)} = 0 →
        let x₀ := h a - a
        let I := ∫ v in a..b, if y + x₀ < h v then (1 : ℝ) else 0
        HasDerivWithinAt (Fgen a b y h) ((a - y) / (1 - d) - I) (Iic x₀) x₀ ∧
        HasDerivWithinAt (Fgen a b y h) (-I) (Ici x₀) x₀ ∧
        ContinuousAt (Fgen a b y h) x₀ ∧
        ¬ DifferentiableAt ℝ (Fgen a b y h) x₀) ∧
    (∀ (a b y c : ℝ), a ≤ b → 0 < y →
        (∀ x : ℝ, x < c → Fgen a b y (fun v => v + c) x = 0) ∧
        (∀ x : ℝ, c ≤ x → Fgen a b y (fun v => v + c) x = ∫ v in a..b, max (v + c - y - x) 0) ∧
        Tendsto (Fgen a b y (fun v => v + c)) (𝓝[>] c)
          (𝓝 (∫ v in a..b, max (v - y) 0)) ∧
        (a < b → y < b → 0 < ∫ v in a..b, max (v - y) 0 ∧ ¬ ContinuousAt (Fgen a b y (fun v => v + c)) c)) ∧
    ((∀ x : ℝ, x < 0 → F x = 0) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 3 / 4 → F x = (3 / 4 - x) ^ 2 / 2) ∧
      ¬ ContinuousAt F 0) := by
  sorry

end OMA.S_mo_257494_c2
