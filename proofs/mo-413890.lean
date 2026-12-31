import OMAStatements.S_mo_413890

/-!
A compact truncation converges in all Schwartz seminorms. This converts the
input function into ordinary bounded-region observations even when it grows
too quickly for an absolute Fourier integral. Normalized bumps and Lebesgue
differentiation recover a regular transform almost everywhere.

On a bounded frequency window an integrable density factors as a product of
two L² functions, giving the weighted estimate. Conversely Hahn–Banach
extends the functional on the weighted probes, and Hilbert space duality
gives an L² representing vector. Its product with the weight is integrable.
The recovered values identify the local representatives on overlapping balls.
-/
noncomputable section
open scoped SchwartzMap FourierTransform ENNReal Topology InnerProductSpace ComplexConjugate
open Set Metric Function Distribution FourierTransform MeasureTheory Filter

namespace OMA.S_mo_413890

theorem cutoff_smooth {n : ℕ} (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (frequencyCutoff (n:=n) j) :=
  (baseWindow n).contDiff.comp (scale n j).contDiff

theorem cutoff_compact {n : ℕ} (j : ℕ) : HasCompactSupport (frequencyCutoff (n:=n) j) :=
  show HasCompactSupport fun x : Space n ↦ baseWindow n (((j:ℝ)+1)⁻¹ • x) from
    (baseWindow n).hasCompactSupport.comp_smul (inv_ne_zero (Nat.cast_add_one_ne_zero j))

theorem cutoff_one {n j : ℕ} {z : Space n} (h : ‖z‖ ≤ (j:ℝ)+1) : frequencyCutoff j z = 1 := by
  apply (baseWindow n).one_of_mem_closedBall
  change dist (((j:ℝ)+1)⁻¹ • z) 0 ≤ 1
  rwa [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]

theorem cutTest_apply {n : ℕ} (j : ℕ) (v : 𝓢(Space n, ℂ)) (z : Space n) :
    cutTest j v z = frequencyCutoff j z • v z :=
  SchwartzMap.smulLeftCLM_apply_apply ((cutoff_compact j).hasTemperateGrowth (cutoff_smooth j)) v z

theorem cutTest_compact {n : ℕ} (j : ℕ) (v : 𝓢(Space n, ℂ)) : HasCompactSupport (cutTest j v) :=
  (cutoff_compact j).mono fun z h h0 ↦ h (by rw [cutTest_apply, h0, zero_smul])

abbrev derivativeBound (n i : ℕ) : ℝ :=
  SchwartzMap.seminorm ℝ 0 i ((baseWindow n).hasCompactSupport.toSchwartzMap (baseWindow n).contDiff)

theorem cutoff_derivative {n : ℕ} (j i : ℕ) (z : Space n) :
    ‖iteratedFDeriv ℝ i (frequencyCutoff j) z‖ ≤ derivativeBound n i := by
  change ‖iteratedFDeriv ℝ i (fun y ↦ baseWindow n (((j:ℝ)+1)⁻¹ • y)) z‖ ≤ _
  rw [iteratedFDeriv_comp_const_smul _ (baseWindow n).contDiff, norm_smul, norm_pow, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by simp)))).trans
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ((baseWindow n).hasCompactSupport.toSchwartzMap (baseWindow n).contDiff) i _)

theorem cutoff_tendsto {n : ℕ} (v : 𝓢(Space n, ℂ)) : Tendsto (fun j ↦ cutTest j v) atTop (𝓝 v) := by
  refine ((schwartz_withSeminorms ℝ (Space n) ℂ).tendsto_nhds _ _).2 fun ⟨k,i⟩ ε hε ↦ ?_
  have hb : ∃ M, ∀ j, SchwartzMap.seminorm ℝ (k+1) i (cutTest j v - v) ≤ M := by
    refine ⟨(∑ l ∈ Finset.range (i+1), i.choose l * derivativeBound n l * SchwartzMap.seminorm ℝ (k+1) (i-l) v) +
      SchwartzMap.seminorm ℝ (k+1) i v, fun j ↦ (map_sub_le_add _ _ _).trans (add_le_add ?_ le_rfl)⟩
    refine SchwartzMap.seminorm_le_bound ℝ _ _ _ (by positivity) fun z ↦ ?_
    rw [show ⇑(cutTest j v) = fun y ↦ frequencyCutoff j y • v y from funext (cutTest_apply j v)]
    refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le (cutoff_smooth j) (v.smooth ⊤) z
      (mod_cast le_top)) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (cutoff_derivative j l z) (by positivity))
      (SchwartzMap.le_seminorm ℝ (k+1) (i-l) v z) (by positivity) (by positivity)
  obtain ⟨M,hb⟩ := hb
  filter_upwards [((tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat M)).eventually_lt_const hε] with j hj
  have h0 : 0 ≤ M := (apply_nonneg _ _).trans (hb j)
  refine (SchwartzMap.seminorm_le_bound ℝ k i _ (by positivity) fun z ↦ ?_).trans_lt hj
  have hR : (0:ℝ) < (j+1 : ℕ) := by positivity
  by_cases hz : ‖z‖ < (j+1 : ℕ)
  · have he : ⇑(cutTest j v - v) =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
      simp [cutTest_apply, cutoff_one ((le_of_lt hy).trans_eq (Nat.cast_add_one j))]
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
    simpa using div_nonneg h0 hR.le
  refine (le_div_iff₀ hR).2 (le_trans ?_ ((SchwartzMap.le_seminorm ℝ (k+1) i _ z).trans (hb j)))
  rw [pow_succ, mul_right_comm _ ‖z‖]
  exact mul_le_mul_of_nonneg_left (not_lt.1 hz) (by positivity)

theorem reading_tendsto {n : ℕ} {T : 𝓢'(Space n, ℂ)} {f : Space n → ℂ}
    (hf : represents T f) (v : 𝓢(Space n, ℂ)) : Tendsto (reading f v) atTop (𝓝 ((𝓕 T) v)) :=
  ((T.continuous.tendsto _).comp (cutoff_tendsto (𝓕 v))).congr fun j ↦
    (hf _ (cutTest_compact j _)).trans (integral_congr_ae (Eventually.of_forall fun x ↦
      congrArg (f x * ·) (cutTest_apply j _ x)))

/-- A quadratic bound on the observations produces an actual vector representing them. -/
theorem hilbert_factor {V H : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : V →ₗ[ℂ] H) (B : V →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ v, ‖B v‖ ≤ C * ‖A v‖) :
    ∃ u : H, ∀ v, B v = inner ℂ u (A v) := by
  obtain ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have right (x : LinearMap.range A) : A (s x) = x := congrArg Subtype.val (DFunLike.congr_fun hs x)
  obtain ⟨G, hG, _⟩ := exists_extension_norm_eq (LinearMap.range A)
    ((B.comp s).mkContinuous C fun x ↦ by simpa [right x] using h (s x))
  refine ⟨(InnerProductSpace.toDual ℂ H).symm G, fun v ↦ ?_⟩
  have e := h (v - s (A.rangeRestrict v))
  simp [right, sub_eq_zero] at e
  rw [InnerProductSpace.toDual_symm_apply]
  exact e.trans (hG (A.rangeRestrict v)).symm

abbrev Hilb (n : ℕ) := Lp ℂ 2 (volume : Measure (Space n))

/-- Multiplication of a Schwartz probe by an L² weight. -/
def weighted {n : ℕ} (b : Hilb n) : 𝓢(Space n, ℂ) →ₗ[ℂ] Hilb n :=
  (((ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 ⊤ 2 b).comp
    (SchwartzMap.toLpCLM ℂ ℂ ⊤ volume)).toLinearMap

theorem coe_weighted {n : ℕ} (b : Hilb n) (v : 𝓢(Space n, ℂ)) :
    weighted b v =ᵐ[volume] fun x ↦ b x * v x := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=2) b (v.toLp ⊤ volume)
  filter_upwards [h,v.coeFn_toLp ⊤ volume] with x hx hv
  simpa [weighted,hv] using hx

theorem inner_weighted {n : ℕ} (a b : Hilb n) (v : 𝓢(Space n, ℂ)) :
    inner ℂ a (weighted b v) = ∫ x, inner ℂ (a x) (b x) * v x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_weighted b v] with x hx
  simp only [hx,RCLike.inner_apply']; ring

theorem root_mem {n : ℕ} {q : Space n → ℂ} (hq : Integrable q volume) :
    MemLp (rootWeight q) 2 volume := by
  have hm : AEStronglyMeasurable (rootWeight q) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable hq.aestronglyMeasurable.norm)
  apply (memLp_two_iff_integrable_sq_norm hm).2
  simpa [rootWeight] using hq.norm

theorem square_factors {n : ℕ} {q : Space n → ℂ} (hq : Integrable q volume) :
    ∃ a : Hilb n, ∀ᵐ x ∂volume, q x = inner ℂ (a x) (((root_mem hq).toLp (rootWeight q)) x) := by
  have hb := root_mem hq
  have hu : MemLp (fun x ↦ conj (q x / rootWeight q x)) 2 volume := hb.norm.mono'
    (Complex.continuous_conj.comp_aestronglyMeasurable
      (hq.1.aemeasurable.div hb.1.aemeasurable).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by simp [rootWeight, abs_of_nonneg, Real.div_sqrt])
  refine ⟨hu.toLp _, ?_⟩
  filter_upwards [hu.coeFn_toLp,hb.coeFn_toLp] with x hx hy
  rw [hx,hy,RCLike.inner_apply',starRingEnd_self_apply,div_mul_cancel_of_imp]
  simp [rootWeight]

theorem norm_weighted {n : ℕ} {b : Space n → ℂ} (hb : MemLp b 2 volume)
    (v : 𝓢(Space n, ℂ)) : ‖weighted (hb.toLp b) v‖ = energy b v := by
  rw [Lp.norm_def,energy]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((coe_weighted _ v).mp (hb.coeFn_toLp.mono fun x hbx hx ↦ hx.trans (congrArg (· * v x) hbx))))

theorem unchanged {n R : ℕ} (v : 𝓢(Space n, ℂ))
    (h : ∀ x, v x ≠ 0 → ‖x‖ ≤ (R:ℝ)+1) : cutTest R v = v := by
  ext x
  rw [cutTest_apply]
  by_cases hx : v x = 0
  · simp [hx]
  · rw [cutoff_one (h x hx), one_smul]

theorem local_recovery {n R : ℕ} {T : 𝓢'(Space n, ℂ)} {f q : Space n → ℂ}
    (hf : represents T f) (hq : Integrable q volume)
    (hs : ∀ v : 𝓢(Space n, ℂ), (𝓕 T) (cutTest R v) = ∫ x, q x * v x) :
    ∀ᵐ y ∂volume, ‖y‖ < (R:ℝ)+1 → Tendsto (fun j ↦ sample f j y) atTop (𝓝 (q y)) := by
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := narrow n) (K := 2)
    tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun j ↦ by dsimp [narrow]; linarith)
    hq.locallyIntegrable] with y hy hyR
  apply hy.congr'
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.mpr hyR)] with j hj
  have e : cutTest R (window j y) = window j y := unchanged _ fun z hz ↦ by
    have hb : y-z ∈ support ((narrow n j).normed volume) := fun h ↦ hz (congrArg Complex.ofReal h)
    rw [ContDiffBump.support_normed_eq,mem_ball_zero_iff] at hb
    change ‖y-z‖ < 1/((j:ℝ)+1) at hb
    linarith [norm_le_norm_add_norm_sub y z]
  rw [show sample f j y = _ from (reading_tendsto hf _).limUnder_eq, ← e, hs, convolution_eq_swap]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    change ((narrow n j).normed volume (y-z)) • q z = q z * (((narrow n j).normed volume (y-z) : ℝ) : ℂ)
    rw [Complex.real_smul,mul_comm])

theorem assemble {n : ℕ} {T : 𝓢'(Space n, ℂ)} {f : Space n → ℂ}
    (hf : represents T f)
    (pieces : ∀ R : ℕ, ∃ q : Space n → ℂ, Integrable q volume ∧
      ∀ v : 𝓢(Space n, ℂ), (𝓕 T) (cutTest R v) = ∫ x, q x * v x) :
    LocallyIntegrable (recovered f) volume ∧ represents (𝓕 T) (recovered f) := by
  choose q hq h using pieces
  have eqR (R : ℕ) := local_recovery hf (hq R) (h R)
  refine ⟨fun x ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
    refine ⟨ball 0 ((R:ℝ)+1), isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)), (hq R).integrableOn.congr ?_⟩
    exact (ae_restrict_iff' measurableSet_ball).2 ((eqR R).mono fun y hy h ↦ (hy (mem_ball_zero_iff.1 h)).limUnder_eq.symm)
  · obtain ⟨C,hC⟩ := hv.isCompact.isBounded.exists_norm_le
    obtain ⟨R,hR⟩ := exists_nat_gt C
    have inside (x : Space n) (hx : v x ≠ 0) : ‖x‖ < (R:ℝ)+1 := by
      linarith [hC x (subset_tsupport _ hx)]
    have hvR := unchanged (R:=R) v fun x hx ↦ (inside x hx).le
    rw [← hvR, h R, hvR]
    exact integral_congr_ae ((eqR R).mono fun x hx ↦
      mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun h ↦ (hx (inside x h)).limUnder_eq.symm))

theorem piece {n : ℕ} {T : 𝓢'(Space n, ℂ)} {g : Space n → ℂ} (hr : represents (𝓕 T) g) (R : ℕ)
    (v : 𝓢(Space n, ℂ)) : (𝓕 T) (cutTest R v) = ∫ x, band R g x * v x := by
  rw [hr _ (cutTest_compact R v)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [cutTest_apply, band, Complex.real_smul]; ring)

theorem band_integrable {n : ℕ} {g : Space n → ℂ} (hg : LocallyIntegrable g volume) (R : ℕ) :
    Integrable (band R g) volume :=
  hg.integrable_smul_left_of_hasCompactSupport (cutoff_smooth R).continuous (cutoff_compact R)

theorem necessary {n R : ℕ} {T : 𝓢'(Space n, ℂ)} {f q : Space n → ℂ} (hf : represents T f)
    (hq : Integrable q volume) (h : ∀ v : 𝓢(Space n, ℂ), (𝓕 T) (cutTest R v) = ∫ x, q x * v x) :
    passesBound f R (rootWeight q) := by
  obtain ⟨a, hab⟩ := square_factors hq
  refine ⟨‖a‖, norm_nonneg _, fun v ↦ ?_⟩
  rw [show observation f R v = inner ℂ a (weighted ((root_mem hq).toLp _) v) from
    ((reading_tendsto hf _).limUnder_eq.trans (h v)).trans (by
      rw [inner_weighted]; exact integral_congr_ae (hab.mono fun x hx ↦ congrArg (· * v x) hx)),
    ← norm_weighted (root_mem hq)]
  exact norm_inner_le_norm _ _

def linearCut {n : ℕ} (R : ℕ) : 𝓢(Space n, ℂ) →ₗ[ℂ] 𝓢(Space n, ℂ) where
  toFun := cutTest R
  map_add' u v := by ext x; simp [cutTest_apply,smul_add]
  map_smul' c v := by ext x; simp [cutTest_apply]; ring

theorem sufficient {n : ℕ} {T : 𝓢'(Space n, ℂ)} {f : Space n → ℂ}
    (hf : represents T f)
    (h : ∀ R : ℕ, ∃ b : Space n → ℂ, MemLp b 2 volume ∧ passesBound f R b) :
    LocallyIntegrable (recovered f) volume ∧ represents (𝓕 T) (recovered f) := by
  refine assemble hf fun R ↦ ?_
  obtain ⟨b,hb,C,_,hC⟩ := h R
  obtain ⟨a,ha⟩ := hilbert_factor (weighted (hb.toLp b))
    ((𝓕 T).toLinearMap.comp (linearCut R)) (C := C) fun v ↦ by
      rw [norm_weighted]
      change ‖(𝓕 T) (cutTest R v)‖ ≤ C * energy b v
      rw [← (reading_tendsto hf _).limUnder_eq]
      exact hC v
  exact ⟨_, L2.integrable_inner a (hb.toLp b), fun v ↦ (ha v).trans (inner_weighted a (hb.toLp b) v)⟩

end OMA.S_mo_413890

open OMA.S_mo_413890 in
theorem OMA.solution : type_of% @OMA.S_mo_413890.main := by
  intro n T f _ hf
  refine ⟨⟨?_, fun h ↦ ⟨_, sufficient hf h⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨g,hg,hr⟩ R
    exact ⟨_, root_mem (band_integrable hg R), necessary hf (band_integrable hg R) (piece hr R)⟩
  · rintro ⟨g,hg,hr⟩
    obtain ⟨hg', hr'⟩ := assemble hf fun R ↦ ⟨_, band_integrable hg R, piece hr R⟩
    exact ⟨hg', fun R ↦ necessary hf (band_integrable hg' R) (piece hr' R)⟩
  · rintro ⟨hg,h⟩
    exact ⟨_, sufficient hf fun R ↦ ⟨_, root_mem (band_integrable hg R), h R⟩⟩
  · intro g hg hr
    filter_upwards [ae_all_iff.2 fun R ↦ local_recovery hf (band_integrable hg R) (piece hr R)] with y hy
    obtain ⟨R,hR⟩ := exists_nat_gt ‖y‖
    have := hy R (by linarith)
    rw [band, cutoff_one (by linarith), one_smul] at this
    exact ⟨this, this.limUnder_eq⟩

end
