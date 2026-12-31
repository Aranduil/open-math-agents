import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter
open scoped Topology
namespace SpectralDecay

def band (a : ℝ) : Set Spacetime := {p | 0 < time p ∧ time p < a}
def positive : Set Spacetime := {p | 0 < time p}
private theorem ct : Continuous time := PiLp.continuous_apply 2 _ timeAxis
private theorem mb (a : ℝ) : MeasurableSet (band a) :=
  ((isOpen_lt continuous_const ct).inter (isOpen_lt ct continuous_const)).measurableSet
private theorem mp : MeasurableSet positive := (isOpen_lt continuous_const ct).measurableSet

noncomputable def moment (μ : Measure Spacetime) (n : ℕ) : ℝ :=
  ∫ p in positive, Real.exp (-time p) ^ n ∂μ

private theorem integ (μ : Measure Spacetime) [IsFiniteMeasure μ] (n : ℕ) :
    IntegrableOn (fun p => Real.exp (-time p) ^ n) positive μ := by
  apply (integrable_const (1:ℝ)).mono' ((Real.continuous_exp.comp ct.neg).pow n).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := μ) mp] with p hp
  have hp' : 0 < time p := hp
  change ‖Real.exp (-(time p)) ^ n‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.exp_pos _).le _)]
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp'.le))

theorem lower (μ : Measure Spacetime) [IsFiniteMeasure μ] (a : ℝ) (n : ℕ) :
    μ.real (band a) * Real.exp (-a)^n ≤ moment μ n := by
  have sub : band a ⊆ positive := fun _ h => h.1
  calc
    _ = ∫ _ in band a, Real.exp (-a)^n ∂μ := by simp
    _ ≤ ∫ p in band a, Real.exp (-time p)^n ∂μ := by
      apply integral_mono_ae (integrable_const _) ((integ μ n).mono_set sub)
      filter_upwards [ae_restrict_mem (μ := μ) (mb a)] with p hp
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg hp.2.le)) _
    _ ≤ _ := setIntegral_mono_set (integ μ n) (Eventually.of_forall fun _ => by positivity) sub.eventuallyLE

theorem null_of_decay (μ : Measure Spacetime) [IsFiniteMeasure μ] {a b C : ℝ} (ab : a < b)
    (h : ∀ᶠ n : ℕ in atTop, moment μ n ≤ C * Real.exp (-b)^n) : μ (band a) = 0 := by
  let q := Real.exp (-b) / Real.exp (-a)
  have small : q < 1 := (div_lt_one (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr (neg_lt_neg ab))
  have lim : Tendsto (fun n : ℕ => C * q^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ q by dsimp [q]; positivity) small).const_mul C
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp; apply le_antisymm _ ENNReal.toReal_nonneg
  apply ge_of_tendsto lim
  filter_upwards [h] with n hn
  have hh := (lower μ a n).trans hn
  dsimp [q]; rw [div_pow, ← mul_div_assoc]; exact (le_div_iff₀ (pow_pos (Real.exp_pos _) _)).mpr hh

variable {H : HilbertSpace} (E : EnergyMomentumMeasure H)

theorem projection_iff {s : Set Spacetime} (hs : MeasurableSet s) {x : H.carrier} :
    E.projection s x = 0 ↔ E.diagonal x s = 0 := by
  have idemp : E.projection s (E.projection s x) = E.projection s x := by
    simpa using congrArg (fun A : H.Operator => A x) (E.intersection hs hs)
  have eqn := E.diagonalIdentity hs x
  have normid : inner ℂ (E.projection s x) (E.projection s x) = inner ℂ x (E.projection s x) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, E.selfAdjoint hs, idemp]
  rw [← normid] at eqn
  constructor
  · intro z; rw [z] at eqn; apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    simpa using congrArg Complex.re eqn
  · intro z; apply (inner_self_eq_zero (𝕜 := ℂ)).mp; rw [← eqn]; simp [measureReal_def,z]

end SpectralDecay

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter SpectralDecay

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3.H3 := by
  intro H L F E dom excited bounds
  obtain ⟨b,hb,decay⟩ := bounds
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hb
  let A := E.projection (band (1 / ((k : ℝ) + 1)))
  have word (w : List (L.carrier × TestFunction)) : A (F.vector w).1 = 0 := by
    obtain ⟨K,hK⟩ := decay w
    apply (projection_iff E (mb _)).mpr
    exact null_of_decay _ hk hK
  have ker : F.domain ≤ LinearMap.ker A.toLinearMap := by
    rw [dom.cyclicVacuum, Submodule.span_le]; rintro _ ⟨w,rfl⟩; exact word w
  have vanish : A = 0 := by
    have closed : IsClosed {x : H.carrier | A x = 0} := isClosed_eq A.continuous continuous_const
    ext x; exact (closure_minimal (show (F.domain : Set H.carrier) ⊆ {v | A v = 0} from ker) closed) (dom.denseDomain x)
  obtain ⟨x,hx⟩ := excited
  have exhausted : {p : Spacetime | 0 < time p} = ⋃ m : ℕ, band ((m : ℝ)+1) := by
    ext p; constructor
    · intro pos; obtain ⟨m,hm⟩ := exists_nat_gt (time p)
      exact mem_iUnion.mpr ⟨m,pos,by linarith⟩
    · intro hp; obtain ⟨m,hm⟩ := mem_iUnion.mp hp; exact hm.1
  rw [exhausted] at hx
  obtain ⟨m,hm⟩ : ∃ m : ℕ, E.diagonal x (band ((m:ℝ)+1)) ≠ 0 := by
    by_contra! allzero; exact hx (measure_iUnion_null allzero)
  refine ⟨k,m,vanish,fun h => hm ?_⟩
  apply (projection_iff E (mb _)).mp
  change E.projection {p | 0 < time p ∧ time p < (m:ℝ)+1} x = 0
  simp [h]
