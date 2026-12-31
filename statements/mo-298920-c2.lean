-- corrects: mo-298920
import Mathlib

/-!
# Mean and variance of the maximum of independent Gaussian random variables

Source: https://mathoverflow.net/questions/298920
Credit: @yhay81

The question. Given random variables `x₁, …, xₙ` (assumed Gaussian) with known means `μᵢ` and
variances `σᵢ²`, how does one compute the mean and variance of `max(x₁, …, xₙ)`? The answer (by Carlo Beenakker, not accepted)
treats independently distributed Gaussians, notes the integral formula for the moments
of the maximum from the product of CDFs, and records the explicit formulas in the i.i.d. `n = 2`
case (`μ + σ / √π` and `(1 - 1 / π) * σ²`).

What was wrong before. The former edition (`mo-298920`) omitted the independence hypothesis
`iIndepFun X P`, allowing perfectly dependent Gaussians such as `X` and `-X` whose maximum has
a different mean and variance than two independent Gaussians with the same marginals.

What is stated here. Adding `iIndepFun X P`:
1. For every `n : ℕ`, there is a function `F` depending only on the means `m` and variances `v`
   that equals `(𝔼[max_i X_i], Var(max_i X_i))` for all independent `X_i ~ N(m_i, v_i)`.
2. For two independent Gaussians `X₀ ~ N(m₀, v₀)` and `X₁ ~ N(m₁, v₁)` (including degenerate
   zero-variance cases), `(𝔼[max(X₀, X₁)], Var(max(X₀, X₁)))` equals the exact Clark (1961)
   closed-form expressions in terms of the standard normal density `φ` and CDF `Φ`. In the
   i.i.d. case `m₀ = m₁ = μ`, `v₀ = v₁ = σ²`, this recovers `μ + σ / √π` and `(1 - 1 / π) * σ²`.

Conventions.
* `gaussianReal m v` is Mathlib's real Gaussian measure with mean `m : ℝ` and variance `v : ℝ≥0`.
* `iIndepFun X P` is mutual independence of the family `X : Fin (n + 1) → Ω → ℝ` under `P`.
* `stdNormPDF` and `stdNormCDF` denote the standard normal PDF and CDF (with `gaussianPDFReal 0 1`).
* What is not stated: closed-form elementary formulas for `n ≥ 3` non-identical Gaussians or
  large-`n` asymptotics.
-/

namespace OMA.S_mo_298920_c2

open MeasureTheory ProbabilityTheory
open scoped NNReal

def sampleMax : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ
  | 0, x => x 0
  | n + 1, x => max (x 0) (sampleMax n (fun i => x i.succ))

noncomputable def stdNormPDF (t : ℝ) : ℝ := gaussianPDFReal 0 1 t

noncomputable def stdNormCDF (t : ℝ) : ℝ := ∫ x in Set.Iic t, stdNormPDF x

noncomputable def clarkMean (m₀ m₁ : ℝ) (v₀ v₁ : ℝ≥0) : ℝ :=
  if (v₀ : ℝ) + v₁ = 0 then max m₀ m₁
  else
    let θ := Real.sqrt ((v₀ : ℝ) + v₁)
    let α := (m₀ - m₁) / θ
    m₀ * stdNormCDF α + m₁ * stdNormCDF (-α) + θ * stdNormPDF α

noncomputable def clarkVar (m₀ m₁ : ℝ) (v₀ v₁ : ℝ≥0) : ℝ :=
  if (v₀ : ℝ) + v₁ = 0 then 0
  else
    let θ := Real.sqrt ((v₀ : ℝ) + v₁)
    let α := (m₀ - m₁) / θ
    (m₀ ^ 2 + (v₀ : ℝ)) * stdNormCDF α + (m₁ ^ 2 + (v₁ : ℝ)) * stdNormCDF (-α) +
      (m₀ + m₁) * θ * stdNormPDF α - (clarkMean m₀ m₁ v₀ v₁) ^ 2

theorem main :
    (∀ n : ℕ, ∃ F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ≥0) → ℝ × ℝ,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (m : Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ≥0) (X : Fin (n + 1) → Ω → ℝ),
        iIndepFun X P →
        (∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) →
        let M := fun ω => sampleMax n (fun i => X i ω)
        F m v = (∫ ω, M ω ∂P, variance M P)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (m : Fin 2 → ℝ) (v : Fin 2 → ℝ≥0) (X : Fin 2 → Ω → ℝ),
      iIndepFun X P →
      (∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) →
      let M := fun ω => max (X 0 ω) (X 1 ω)
      ∫ ω, M ω ∂P = clarkMean (m 0) (m 1) (v 0) (v 1) ∧
      variance M P = clarkVar (m 0) (m 1) (v 0) (v 1)) := by
  sorry

end OMA.S_mo_298920_c2
