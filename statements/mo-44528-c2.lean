-- corrects: mo-44528
import Mathlib

/-!
# Fractional Brownian motion decomposition X = Y + Z for H <= 1/2 and L^2 representation of Y

Source: https://mathoverflow.net/questions/44528 (Shai Covo, 2010-11-02).

The parent statement `mo-44528` (flagged in community_review.json and issue #196093) formalized
only the parenthetical background remark that `C_Y(s, t) = (max(s, t)^(2H) - |t - s|^(2H)) / 2`
fails to be nonnegative definite for `H > 1/2`, omitting the `H < 1/2` regime, the decomposition
`C_X = C_Y + C_Z`, and any representation of `Y`.

This corrected edition formalizes the mathematical core of MathOverflow 44528:
1. Exact covariance decomposition `covX H s t = covY H s t + covZ H s t` on `[0, infinity)^2`
   for all `H in (0, 1)`, together with the explicit `L^2(R)` representation of `covZ H`
   (corresponding to the time-changed Brownian motion `Z(t) = W(t^(2H)/2)`).
2. Explicit, elementary `L^2(R x R)` Hilbert-space / white-noise kernel representation of `Y`
   for every `H in (0, 1/2)` via
     `kernelY H t (u, v) = (2 * levyNorm H)^(-1/2) * exp(-u * t) * u^(-(1 + 2*H)/2)`
       on `0 < u`, `0 < v <= exp(2*u*t) - exp(u*t)` (and `0` elsewhere),
   which satisfies `MemLp (kernelY H t) 2 volume` and
     `integral p, kernelY H s p * kernelY H t p = covY H s t`
   for all `s, t >= 0`, directly answering Question 4 (and for `H = 1/2`, `covY (1/2) = covZ (1/2)`
   is a scaled Brownian motion covariance `min(s, t) / 2`).
3. Complete nonnegative-definiteness dichotomy across all `H in (0, 1)`:
     `IsPosSemidef (covY H) <-> H <= 1/2`.
4. Immediate consequence for fractional Brownian motion: `IsPosSemidef (covX H)` for all
   `H in (0, 1/2]`.

Scope note: Questions 1-3 of MathOverflow 44528 are prose literature and application queries
(addressed in the MO answers cited below); this formalization captures the complete mathematical
existence, dichotomy, decomposition, and explicit representation content of the post.

Earlier work:
- MathOverflow 44528 answers (2010-2019): `jzadeh` (#45156, 2010-11-07) pointed to P. Lei and
  D. Nualart, Statistics & Probability Letters 79 (2009), 619-624 (arXiv:0803.2227) for
  bifractional Brownian motion decompositions; `Paul Jung` (#99470 on 2012-06-13, #101173 on
  2012-07-02) cited Li-Linde (1998), Cheridito (2003), and Alos-Mazet-Nualart (SPA 2000) and
  noted the `max(s, t)` symmetrization; `Anna Talarczyk` (#325993, 2019-03-21) reported proving
  nonnegative definiteness of `C_Y` for `H < 1/2` in arXiv:1902.09633.
- Upstream parent PRs #129265, #129285, #180275 (`@yhay81`), #197941 (`@vavo`), and open batch
  #334039 (`@adamwoodland-personal`) concerned only the flagged `H > 1/2` parent `mo-44528`.
- Review issue #196093 (`@CydeWeys`, 2026-12-05, with comments by `@asefal`, `@jswiergo`, and
  `@Cameron-Lyons`, who noted the `(1 - eps, 1)` two-point witness for `H > 1/2`) contained prose
  review discussion only and no Lean proof of the `H <= 1/2` theorem or representation of `Y`.
-/

namespace OMA.S_mo_44528_c2

/-- Fractional Brownian motion covariance `C_X(s, t) = (t^(2H) + s^(2H) - |t - s|^(2H)) / 2`. -/
noncomputable def covX (H s t : ℝ) : ℝ :=
  (t ^ (2 * H) + s ^ (2 * H) - |t - s| ^ (2 * H)) / 2

/-- Symmetric covariance candidate `C_Y(s, t) = (max(s, t)^(2H) - |t - s|^(2H)) / 2`. -/
noncomputable def covY (H s t : ℝ) : ℝ :=
  (max s t ^ (2 * H) - |t - s| ^ (2 * H)) / 2

/-- Covariance `C_Z(s, t) = min(s, t)^(2H) / 2` of time-changed Brownian motion `W(t^(2H)/2)`. -/
noncomputable def covZ (H s t : ℝ) : ℝ :=
  min s t ^ (2 * H) / 2

/-- Positive semidefiniteness (nonnegative definiteness) of a kernel on `[0, infinity)`. -/
def IsPosSemidef (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (t c : Fin n → ℝ), (∀ i, 0 ≤ t i) →
    0 ≤ ∑ i, ∑ j, c i * c j * K (t i) (t j)

/-- Levy-Khintchine normalizing constant `I_{2H} = integral_{w > 0} (1 - exp(-w)) w^(-1 - 2H) dw`. -/
noncomputable def levyNorm (H : ℝ) : ℝ :=
  ∫ w in Set.Ioi (0 : ℝ), (1 - Real.exp (-w)) * w ^ (-(1 + 2 * H))

/-- Elementary `L^2(R x R)` white-noise representation kernel for the Gaussian process `Y`
when `0 < H < 1/2`. -/
noncomputable def kernelY (H t : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ Real.exp (2 * p.1 * t) - Real.exp (p.1 * t) then
    (2 * levyNorm H) ^ (-(1 : ℝ) / 2) * Real.exp (-p.1 * t) * p.1 ^ (-(1 + 2 * H) / 2)
  else
    0

/-- Elementary `L^2(R)` white-noise representation kernel for the time-changed Brownian motion `Z`. -/
noncomputable def kernelZ (H t : ℝ) (v : ℝ) : ℝ :=
  if 0 < v ∧ v ≤ t ^ (2 * H) / 2 then 1 else 0

/-- Complete characterization of the fBm decomposition `X = Y + Z`, explicit `L^2` kernel
representations of `Y` (for `0 < H < 1/2`, plus `H = 1/2`) and `Z`, and the exact positivity
threshold `IsPosSemidef (covY H) <-> H <= 1/2` across `H in (0, 1)`. -/
theorem main :
    (∀ H s t : ℝ, 0 < H → H < 1 → 0 ≤ s → 0 ≤ t →
      covX H s t = covY H s t + covZ H s t ∧
      MeasureTheory.MemLp (kernelZ H t) 2 MeasureTheory.volume ∧
      MeasureTheory.Integrable (fun v => kernelZ H s v * kernelZ H t v) MeasureTheory.volume ∧
      (∫ v, kernelZ H s v * kernelZ H t v) = covZ H s t) ∧
    (∀ H : ℝ, 0 < H → H < 1 → IsPosSemidef (covZ H)) ∧
    (∀ H : ℝ, 0 < H → H < 1 / 2 →
      0 < levyNorm H ∧
      MeasureTheory.IntegrableOn
        (fun w : ℝ => (1 - Real.exp (-w)) * w ^ (-(1 + 2 * H)))
        (Set.Ioi 0) MeasureTheory.volume ∧
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        MeasureTheory.MemLp (kernelY H t) 2 MeasureTheory.volume ∧
        MeasureTheory.Integrable (fun p => kernelY H s p * kernelY H t p) MeasureTheory.volume ∧
        (∫ p, kernelY H s p * kernelY H t p) = covY H s t) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      covY (1 / 2) s t = min s t / 2 ∧ covY (1 / 2) s t = covZ (1 / 2) s t) ∧
    (∀ H : ℝ, 0 < H → H < 1 → (IsPosSemidef (covY H) ↔ H ≤ 1 / 2)) ∧
    (∀ H : ℝ, 0 < H → H ≤ 1 / 2 → IsPosSemidef (covX H)) := by
  sorry

end OMA.S_mo_44528_c2
