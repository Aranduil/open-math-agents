import OMAStatements.S_torquato_stillinger_exponential_sphere_packing_lower_bound
import Mathlib

/-!
Structural reduction of `torquato-stillinger-exponential-sphere-packing-lower-bound`
(Torquato-Stillinger conjecture; arXiv:2608.00920).

We establish basic upper bounds on `coveredFraction` and `phiMax`, and factor the
exponential lower bound cleanly into:
* `H1`: the classical Minkowski saturated-packing baseline `2^(-d) <= packingDensity X`
  for every dimension `d >= 1`;
* `H2`: an exponential density amplification factor `2^(c d)` (`c > 0`) over any
  packing meeting the Minkowski `2^(-d)` baseline.
-/

namespace OMA.R_torquato_stillinger_exponential_sphere_packing_lower_bound_R1

open OMA.S_torquato_stillinger_exponential_sphere_packing_lower_bound
open MeasureTheory Filter
open scoped ENNReal

lemma coveredFraction_le_one {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) :
    coveredFraction X R ≤ 1 := by
  unfold coveredFraction
  exact ENNReal.div_le_of_le_mul (by
    rw [one_mul]
    exact measure_mono Set.inter_subset_right)

lemma packingDensity_le_phiMax {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsUnitBallPacking X) : packingDensity X ≤ phiMax d :=
  le_iSup₂_of_le X hX le_rfl

/-- Classical Minkowski saturated-packing baseline: in every dimension `d >= 1`,
there exists a unit ball packing of upper density at least `2^(-d)`. -/
def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∃ X : Set (EuclideanSpace ℝ (Fin d)),
      IsUnitBallPacking X ∧
      ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ))) ≤ packingDensity X

/-- Exponential density amplification over the Minkowski baseline: there is `c > 0`
such that for all sufficiently large `d`, any unit ball packing with density at
least `2^(-d)` can be improved by an exponential factor `2^(c d)`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∀ X : Set (EuclideanSpace ℝ (Fin d)),
      IsUnitBallPacking X →
      ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ))) ≤ packingDensity X →
      ∃ Y : Set (EuclideanSpace ℝ (Fin d)),
        IsUnitBallPacking Y ∧
        ENNReal.ofReal ((2 : ℝ) ^ (c * (d : ℝ))) * packingDensity X ≤ packingDensity Y

theorem main : H1 → H2 →
    type_of% @OMA.S_torquato_stillinger_exponential_sphere_packing_lower_bound.main := by
  intro h1 h2
  obtain ⟨c, hc, hamp⟩ := h2
  refine ⟨c, hc, ?_⟩
  filter_upwards [hamp, eventually_ge_atTop 1] with d hd hd1
  obtain ⟨X, hX, hXdens⟩ := h1 d hd1
  obtain ⟨Y, hY, hYdens⟩ := hd X hX hXdens
  have hmul : ENNReal.ofReal ((2 : ℝ) ^ (-(1 - c) * (d : ℝ))) =
      ENNReal.ofReal ((2 : ℝ) ^ (c * (d : ℝ))) * ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    ring
  calc
    ENNReal.ofReal ((2 : ℝ) ^ (-(1 - c) * (d : ℝ)))
        = ENNReal.ofReal ((2 : ℝ) ^ (c * (d : ℝ))) * ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ))) := hmul
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (c * (d : ℝ))) * packingDensity X :=
      mul_le_mul_right hXdens _
    _ ≤ packingDensity Y := hYdens
    _ ≤ phiMax d := packingDensity_le_phiMax hY

end OMA.R_torquato_stillinger_exponential_sphere_packing_lower_bound_R1
