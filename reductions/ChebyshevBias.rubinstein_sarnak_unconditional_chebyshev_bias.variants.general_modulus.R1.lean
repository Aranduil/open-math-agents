import FormalConjectures.Wikipedia.ChebyshevBias
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# A limiting-distribution reduction for the general-modulus Chebyshev bias

The sign of the normalized prime-counting gap determines the winner of the race.
Weak convergence gives its logarithmic density, while symmetry about a positive
center and full support give the strict bounds.
-/

-- Credit: @UCHAkerman

namespace OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_variants_general_modulus_R1

open Filter Finset MeasureTheory Set
open scoped Classical Topology

private theorem positive_normalized_gap_iff (q a b k : ℕ) :
    0 < Real.log (k : ℝ) / Real.sqrt (k : ℝ) *
      ((k.primeCountingMod q b : ℝ) - (k.primeCountingMod q a : ℝ)) ↔
      k.primeCountingMod q a < k.primeCountingMod q b := by
  by_cases hk : 1 < k
  · have hk' : (1 : ℝ) < k := by exact_mod_cast hk
    have hscale := div_pos (Real.log_pos hk') (Real.sqrt_pos.2 (by linarith))
    rw [mul_pos_iff_of_pos_left hscale, sub_pos, Nat.cast_lt]
  · have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;> simp

private theorem tendsto_real_measure_of_null_frontier
    {μs : ℕ → FiniteMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hlim : Tendsto μs atTop (𝓝 μ.toFiniteMeasure)) {s : Set ℝ}
    (hnull : (μ : Measure ℝ) (frontier s) = 0) :
    Tendsto (fun n => (μs n : Measure ℝ).real s) atTop (𝓝 ((μ : Measure ℝ).real s)) := by
  have hnorm := FiniteMeasure.tendsto_normalize_of_tendsto hlim μ.toFiniteMeasure_nonzero
  rw [_root_.ProbabilityMeasure.toFiniteMeasure_normalize_eq_self μ] at hnorm
  have hboundary : μ (frontier s) = 0 := by
    simp [ProbabilityMeasure.coeFn_def, hnull]
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hnorm hboundary
  have hp := hlim.mass.mul h
  have heval (n : ℕ) := (μs n).self_eq_mass_mul_normalize s
  simp only [← heval, ProbabilityMeasure.mass_toFiniteMeasure, one_mul] at hp
  exact (NNReal.continuous_coe.tendsto _).comp hp

private theorem race_probability_bounds (μ : ProbabilityMeasure ℝ) {m : ℝ} (hm : 0 < m)
    (hsym : Measure.map (fun x => 2 * m - x) (μ : Measure ℝ) = (μ : Measure ℝ))
    (hsupport : ∀ l r : ℝ, l < r → 0 < (μ : Measure ℝ).real (Ioo l r)) :
    (1 : ℝ) / 2 < (μ : Measure ℝ).real (Ioi 0) ∧ (μ : Measure ℝ).real (Ioi 0) < 1 := by
  let ν : Measure ℝ := μ
  have hreflect : (fun x : ℝ => 2 * m - x) ⁻¹' Ioi m = Iio m := by
    ext x
    change (m < 2 * m - x) ↔ x < m
    constructor <;> intro hx <;> linarith
  have hreflect_meas : Measurable (fun x : ℝ => 2 * m - x) := by fun_prop
  have hbalance : ν.real (Iio m) = ν.real (Ioi m) := by
    change (ν (Iio m)).toReal = (ν (Ioi m)).toReal
    rw [← hreflect, ← Measure.map_apply hreflect_meas measurableSet_Ioi, hsym]
  have hhalf : (1 : ℝ) / 2 ≤ ν.real (Ici m) := by
    have htotal := measureReal_add_measureReal_compl (μ := ν) (s := Iio m) measurableSet_Iio
    rw [compl_Iio, probReal_univ] at htotal
    have hle : ν.real (Ioi m) ≤ ν.real (Ici m) :=
      measureReal_mono fun _ hx => Set.mem_Ici.mpr (Set.mem_Ioi.mp hx).le
    linarith
  constructor
  · have hsplit : Ioo 0 m ∪ Ici m = Ioi (0 : ℝ) := by
      ext x
      change (0 < x ∧ x < m) ∨ m ≤ x ↔ 0 < x
      constructor
      · rintro (hx | hx)
        · exact hx.1
        · exact hm.trans_le hx
      · intro hx
        exact (lt_or_ge x m).imp (fun h => ⟨hx, h⟩) id
    have hd : Disjoint (Ioo 0 m) (Ici m) :=
      Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hy) hx.2
    have hadd := measureReal_union (μ := ν) hd measurableSet_Ici
    rw [hsplit] at hadd
    linarith [hsupport 0 m hm]
  · have htotal := measureReal_add_measureReal_compl (μ := ν) (s := Ioi 0) measurableSet_Ioi
    rw [compl_Ioi, probReal_univ] at htotal
    have hle : ν.real (Ioo (-1) 0) ≤ ν.real (Iic 0) :=
      measureReal_mono fun _ hx => Set.mem_Iic.mpr hx.2.le
    linarith [hsupport (-1) 0 (by norm_num)]

/-- The log-weighted empirical measures of the normalized race converge weakly to a
probability law with no atom at zero. -/
def H1 : Prop :=
  ∀ (q a b : ℕ), 3 ≤ q → a.Coprime q → b.Coprime q →
    IsSquare (a : ZMod q) → ¬ IsSquare (b : ZMod q) →
    ∃ (μs : ℕ → FiniteMeasure ℝ) (μ : ProbabilityMeasure ℝ),
      (∀ (n : ℕ) (s : Set ℝ), MeasurableSet s →
          (μs n : Measure ℝ).real s =
            ∑ k ∈ (Finset.Iic n).filter (fun k : ℕ =>
              Real.log (k : ℝ) / Real.sqrt (k : ℝ) *
                ((k.primeCountingMod q b : ℝ) - (k.primeCountingMod q a : ℝ)) ∈ s),
              (k : ℝ)⁻¹ / Real.log (n : ℝ)) ∧
      Tendsto μs atTop (𝓝 μ.toFiniteMeasure) ∧ (μ : Measure ℝ) {0} = 0

/-- The limiting law is invariant under reflection about a strictly positive center. -/
def H2 : Prop :=
  ∀ (q a b : ℕ), 3 ≤ q → a.Coprime q → b.Coprime q →
    IsSquare (a : ZMod q) → ¬ IsSquare (b : ZMod q) →
    ∀ (μs : ℕ → FiniteMeasure ℝ) (μ : ProbabilityMeasure ℝ),
      (∀ (n : ℕ) (s : Set ℝ), MeasurableSet s →
          (μs n : Measure ℝ).real s =
            ∑ k ∈ (Finset.Iic n).filter (fun k : ℕ =>
              Real.log (k : ℝ) / Real.sqrt (k : ℝ) *
                ((k.primeCountingMod q b : ℝ) - (k.primeCountingMod q a : ℝ)) ∈ s),
              (k : ℝ)⁻¹ / Real.log (n : ℝ)) →
      Tendsto μs atTop (𝓝 μ.toFiniteMeasure) →
      ∃ m : ℝ, 0 < m ∧ Measure.map (fun x => 2 * m - x) (μ : Measure ℝ) = (μ : Measure ℝ)

/-- The limiting law assigns positive mass to every nonempty open interval. -/
def H3 : Prop :=
  ∀ (q a b : ℕ), 3 ≤ q → a.Coprime q → b.Coprime q →
    IsSquare (a : ZMod q) → ¬ IsSquare (b : ZMod q) →
    ∀ (μs : ℕ → FiniteMeasure ℝ) (μ : ProbabilityMeasure ℝ),
      (∀ (n : ℕ) (s : Set ℝ), MeasurableSet s →
          (μs n : Measure ℝ).real s =
            ∑ k ∈ (Finset.Iic n).filter (fun k : ℕ =>
              Real.log (k : ℝ) / Real.sqrt (k : ℝ) *
                ((k.primeCountingMod q b : ℝ) - (k.primeCountingMod q a : ℝ)) ∈ s),
              (k : ℝ)⁻¹ / Real.log (n : ℝ)) →
      Tendsto μs atTop (𝓝 μ.toFiniteMeasure) →
      ∀ l r : ℝ, l < r → 0 < (μ : Measure ℝ).real (Ioo l r)

theorem main : H1 → H2 → H3 →
    type_of% @ChebyshevBias.rubinstein_sarnak_unconditional_chebyshev_bias.variants.general_modulus := by
  classical
  intro h1 h2 h3 q a b hq ha hb hres hnonres
  obtain ⟨μs, μ, hemp, hlim, hnull⟩ := h1 q a b hq ha hb hres hnonres
  obtain ⟨m, hm, hsym⟩ := h2 q a b hq ha hb hres hnonres μs μ hemp hlim
  obtain ⟨hhalf, hone⟩ := race_probability_bounds μ hm hsym
    (h3 q a b hq ha hb hres hnonres μs μ hemp hlim)
  refine ⟨(μ : Measure ℝ).real (Ioi 0), hhalf, hone, ?_⟩
  have h := tendsto_real_measure_of_null_frontier hlim (s := Ioi 0) (by rwa [frontier_Ioi])
  have heval (n : ℕ) := hemp n (Ioi 0) measurableSet_Ioi
  simpa only [Set.HasLogDensity, heval, Set.mem_Ioi, Set.mem_ofPred_eq,
    positive_normalized_gap_iff] using h

end OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_variants_general_modulus_R1
