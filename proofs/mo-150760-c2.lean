import OMAStatements.S_mo_150760_c2
import Mathlib

namespace MK150
open OMA.S_mo_150760_c2 MeasureTheory ProbabilityTheory Set Filter Topology

namespace MK


variable {E : Type} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  {ι : E → ℝ} (hι : MeasurableEmbedding ι)
  (ν : Set E → Measure E) [hνf : ∀ A, IsFiniteMeasure (ν A)]
  (hνu : ∀ A, MeasurableSet A → ν A univ = μ A)
  (h : Set E → E → ℝ) (hint : ∀ B, Integrable (h B) μ) (hmeas : ∀ B, Measurable (h B))
  (hset : ∀ A B, MeasurableSet A → MeasurableSet B → ∫ x in A, h B x ∂μ = (ν A B).toReal)

/-- The rational cdf. -/
def F (h : Set E → E → ℝ) (ι : E → ℝ) : E → ℚ → ℝ := fun x q => h (ι ⁻¹' Iic (q : ℝ)) x

include hι in
lemma mBq (q : ℝ) : MeasurableSet (ι ⁻¹' Iic q) := hι.measurable measurableSet_Iic

include hι hint hset in
lemma mono' {q r : ℚ} (hqr : q ≤ r) : ∀ᵐ x ∂μ, F h ι x q ≤ F h ι x r := by
  apply ae_le_of_forall_setIntegral_le (hint _) (hint _)
  intro A hA _
  rw [hset A _ hA (mBq hι _), hset A _ hA (mBq hι _)]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (preimage_mono (Iic_subset_Iic.2 (by exact_mod_cast hqr))))

include hι hint hset in
lemma nonneg' (q : ℚ) : ∀ᵐ x ∂μ, 0 ≤ F h ι x q := by
  apply ae_nonneg_of_forall_setIntegral_nonneg (hint _)
  intro A hA _
  rw [hset A _ hA (mBq hι _)]
  exact ENNReal.toReal_nonneg

include hι hint hset hνu in
lemma le_one' (q : ℚ) : ∀ᵐ x ∂μ, F h ι x q ≤ 1 := by
  apply ae_le_of_forall_setIntegral_le (hint _) (integrable_const 1)
  intro A hA _
  rw [hset A _ hA (mBq hι _), setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    ← hνu A hA]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))

include hι hset in
lemma integral_F (q : ℚ) : ∫ x, F h ι x q ∂μ = (ν univ (ι ⁻¹' Iic (q : ℝ))).toReal := by
  rw [← setIntegral_univ]
  exact hset _ _ MeasurableSet.univ (mBq hι _)

include hι hset hνu in
lemma tendsto_mono (seq : ℕ → ℚ) (hs : Monotone seq) (hst : Tendsto seq atTop atTop) :
    Tendsto (fun m => ∫ x, F h ι x (seq m) ∂μ) atTop (𝓝 (μ.real univ)) := by
  simp_rw [integral_F hι ν h hset]
  rw [measureReal_def, ← hνu univ MeasurableSet.univ]
  have hU : ⋃ m, ι ⁻¹' Iic ((seq m : ℚ) : ℝ) = univ := by
    ext x
    simp only [mem_iUnion, mem_preimage, mem_Iic, mem_univ, iff_true]
    obtain ⟨q, hq⟩ := exists_rat_gt (ι x)
    obtain ⟨m, hm⟩ := (hst.eventually (eventually_ge_atTop q)).exists
    exact ⟨m, hq.le.trans (by exact_mod_cast hm)⟩
  have hmono : Monotone fun m => ι ⁻¹' Iic ((seq m : ℚ) : ℝ) := fun a b hab =>
    preimage_mono (Iic_subset_Iic.2 (by exact_mod_cast hs hab))
  have := tendsto_measure_iUnion_atTop (μ := ν univ) hmono
  rw [hU] at this
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this

include hι hset in
lemma tendsto_anti (seq : ℕ → ℚ) (hs : Antitone seq) (hst : Tendsto seq atTop atBot) :
    Tendsto (fun m => ∫ x, F h ι x (seq m) ∂μ) atTop (𝓝 0) := by
  simp_rw [integral_F hι ν h hset]
  have hI : ⋂ m, ι ⁻¹' Iic ((seq m : ℚ) : ℝ) = ∅ := by
    ext x
    simp only [mem_iInter, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_forall,
      not_le]
    obtain ⟨q, hq⟩ := exists_rat_lt (ι x)
    obtain ⟨m, hm⟩ := (hst.eventually (eventually_le_atBot q)).exists
    exact ⟨m, lt_of_le_of_lt (by exact_mod_cast hm) hq⟩
  have hanti : Antitone fun m => ι ⁻¹' Iic ((seq m : ℚ) : ℝ) := fun a b hab =>
    preimage_mono (Iic_subset_Iic.2 (by exact_mod_cast hs hab))
  have := tendsto_measure_iInter_atTop (μ := ν univ) (fun m => (mBq hι _).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hI, measure_empty] at this
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  exact h2


include hι hint hset in
lemma mono_ae : ∀ᵐ x ∂μ, Monotone (F h ι x) := by
  unfold Monotone
  simp_rw [ae_all_iff]
  exact fun _ _ hqr => mono' hι ν h hint hset hqr

include hι hint hset in
lemma nonneg_ae : ∀ᵐ x ∂μ, ∀ q, 0 ≤ F h ι x q := ae_all_iff.2 (nonneg' hι ν h hint hset)

include hι hint hset hνu in
lemma le_one_ae : ∀ᵐ x ∂μ, ∀ q, F h ι x q ≤ 1 := ae_all_iff.2 (le_one' hι ν hνu h hint hset)

include hι hint hset hνu in
lemma tendsto_atTop_one : ∀ᵐ x ∂μ, Tendsto (F h ι x) atTop (𝓝 1) := by
  suffices ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => F h ι x n) atTop (𝓝 1) by
    filter_upwards [this, mono_ae hι ν h hint hset] with x hx hm
    rw [tendsto_iff_tendsto_subseq_of_monotone hm tendsto_natCast_atTop_atTop]
    exact hx
  refine tendsto_of_integral_tendsto_of_monotone (fun n => hint _) (integrable_const _) ?_ ?_ ?_
  · rw [integral_const, smul_eq_mul, mul_one]
    exact tendsto_mono hι ν hνu h hset Nat.cast Nat.mono_cast tendsto_natCast_atTop_atTop
  · filter_upwards [mono_ae hι ν h hint hset] with x hx using fun n m hnm => hx (by exact_mod_cast hnm)
  · filter_upwards [le_one_ae hι ν hνu h hint hset] with x hx using fun n => hx _

include hι hint hset in
lemma tendsto_atBot_zero : ∀ᵐ x ∂μ, Tendsto (F h ι x) atBot (𝓝 0) := by
  suffices ∀ᵐ x ∂μ, Tendsto (fun q : ℚ => F h ι x (-q)) atTop (𝓝 0) by
    filter_upwards [this] with x hx
    exact tendsto_comp_neg_atTop_iff.mp hx
  suffices ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => F h ι x (-n)) atTop (𝓝 0) by
    filter_upwards [this, mono_ae hι ν h hint hset] with x hx hm
    have h_anti : Antitone (fun q => F h ι x (-q)) := hm.comp_antitone monotone_id.neg
    exact (tendsto_iff_tendsto_subseq_of_antitone h_anti tendsto_natCast_atTop_atTop).mpr hx
  refine tendsto_of_integral_tendsto_of_antitone (fun n => hint _) (integrable_const _) ?_ ?_ ?_
  · rw [integral_zero]
    exact tendsto_anti hι ν h hset _ Nat.mono_cast.neg
      (tendsto_neg_atBot_iff.mpr tendsto_natCast_atTop_atTop)
  · filter_upwards [mono_ae hι ν h hint hset] with x hx using fun n m hnm =>
      hx (neg_le_neg (by exact_mod_cast hnm))
  · filter_upwards [nonneg_ae hι ν h hint hset] with x hx using fun n => hx _

include hι hint hset hνu hmeas in
lemma integrable_iInf (q : ℚ) : Integrable (fun x => ⨅ r : Ioi q, F h ι x r) μ := by
  refine Integrable.of_bound (Measurable.iInf fun i => (hmeas _)).aestronglyMeasurable 1 ?_
  filter_upwards [nonneg_ae hι ν h hint hset, le_one_ae hι ν hνu h hint hset] with x h0 h1
  have hbdd : BddBelow (range fun r : Ioi q => F h ι x r) := ⟨0, by
    rintro _ ⟨r, rfl⟩; exact h0 _⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (le_ciInf fun r => h0 _)]
  exact (ciInf_le hbdd ⟨q + 1, by simp⟩).trans (h1 _)

include hι in
lemma iInf_meas (A : Set E) (q : ℚ) :
    ⨅ r : Ioi q, ν A (ι ⁻¹' Iic ((r : ℚ) : ℝ)) = ν A (ι ⁻¹' Iic (q : ℝ)) := by
  rw [← Monotone.measure_iInter]
  · congr 1
    ext x
    simp only [mem_iInter, mem_preimage, mem_Iic, Subtype.forall, mem_Ioi]
    refine ⟨fun hx => ?_, fun hx r hr => hx.trans (by exact_mod_cast hr.le)⟩
    exact le_of_forall_lt_rat_imp_le fun r hr => hx r (by exact_mod_cast hr)
  · exact fun r r' hrr' => preimage_mono (Iic_subset_Iic.2 (by exact_mod_cast hrr'))
  · exact fun _ => (mBq hι _).nullMeasurableSet
  · exact ⟨⟨q + 1, by simp⟩, measure_ne_top _ _⟩

include hι hint hset hνu hmeas in
lemma setIntegral_iInf (q : ℚ) {A : Set E} (hA : MeasurableSet A) :
    ∫ x in A, ⨅ r : Ioi q, F h ι x r ∂μ = (ν A (ι ⁻¹' Iic (q : ℝ))).toReal := by
  have hbdd : ∀ᵐ x ∂μ, BddBelow (range fun r : Ioi q => F h ι x r) := by
    filter_upwards [nonneg_ae hι ν h hint hset] with x h0
    exact ⟨0, by rintro _ ⟨r, rfl⟩; exact h0 _⟩
  refine le_antisymm ?_ ?_
  · have hr : ∀ r : Ioi q, ∫ x in A, ⨅ r' : Ioi q, F h ι x r' ∂μ
        ≤ (ν A (ι ⁻¹' Iic ((r : ℚ) : ℝ))).toReal := by
      intro r
      rw [← hset A _ hA (mBq hι _)]
      refine setIntegral_mono_ae (integrable_iInf hι ν hνu h hint hmeas hset q).integrableOn
        (hint _).integrableOn ?_
      filter_upwards [hbdd] with x hx using ciInf_le hx r
    calc ∫ x in A, ⨅ r : Ioi q, F h ι x r ∂μ
        ≤ ⨅ r : Ioi q, (ν A (ι ⁻¹' Iic ((r : ℚ) : ℝ))).toReal := by
          haveI : Nonempty (Ioi q) := ⟨⟨q + 1, by simp⟩⟩
          exact le_ciInf hr
      _ = (ν A (ι ⁻¹' Iic (q : ℝ))).toReal := by
          rw [← iInf_meas hι ν A q]
          exact (ENNReal.toReal_iInf (fun r => measure_ne_top _ _)).symm
  · rw [← hset A _ hA (mBq hι _)]
    refine setIntegral_mono_ae (hint _).integrableOn
      (integrable_iInf hι ν hνu h hint hmeas hset q).integrableOn ?_
    filter_upwards [mono_ae hι ν h hint hset] with x hm
    haveI : Nonempty (Ioi q) := ⟨⟨q + 1, by simp⟩⟩
    exact le_ciInf fun r => hm (le_of_lt r.prop)

include hι hint hset hνu hmeas in
lemma iInf_eq_ae : ∀ᵐ x ∂μ, ∀ q : ℚ, ⨅ r : Ioi q, F h ι x r = F h ι x q := by
  rw [ae_all_iff]
  refine fun q => ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := μ) ?_ ?_ ?_
  · exact fun _ _ _ => (integrable_iInf hι ν hνu h hint hmeas hset q).integrableOn
  · exact fun _ _ _ => (hint _).integrableOn
  · intro A hA _
    rw [setIntegral_iInf hι ν hνu h hint hmeas hset q hA, ← hset A _ hA (mBq hι _)]
    rfl

include hι hint hset hνu hmeas in
lemma stieltjes_ae : ∀ᵐ x ∂μ, IsRatStieltjesPoint (F h ι) x := by
  filter_upwards [tendsto_atTop_one hι ν hνu h hint hset, tendsto_atBot_zero hι ν h hint hset,
    iInf_eq_ae hι ν hνu h hint hmeas hset, mono_ae hι ν h hint hset] with x h1 h2 h3 h4
  exact ⟨h4, h1, h2, h3⟩

include hmeas in
lemma meas_F : Measurable (F h ι) := measurable_pi_lambda _ fun q => hmeas _

/-- The kernel to the line. -/
noncomputable def Kr : Kernel E ℝ where
  toFun x := (stieltjesOfMeasurableRat (F h ι) (meas_F h hmeas) x).measure
  measurable' := measurable_measure_stieltjesOfMeasurableRat _

instance : IsMarkovKernel (Kr h hmeas (ι := ι)) :=
  ⟨fun x => by
    change IsProbabilityMeasure (stieltjesOfMeasurableRat (F h ι) (meas_F h hmeas) x).measure
    infer_instance⟩

include hι hint hset hνu in
lemma lint_Kr_rat {A : Set E} (hA : MeasurableSet A) (q : ℚ) :
    ∫⁻ x in A, Kr h hmeas (ι := ι) x (Iic (q : ℝ)) ∂μ = ν A (ι ⁻¹' Iic (q : ℝ)) := by
  have hae : ∀ᵐ x ∂μ.restrict A, Kr h hmeas (ι := ι) x (Iic (q : ℝ)) = ENNReal.ofReal (F h ι x q) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [stieltjes_ae hι ν hνu h hint hmeas hset] with x hx
    change (stieltjesOfMeasurableRat (F h ι) (meas_F h hmeas) x).measure (Iic (q : ℝ)) = _
    rw [measure_stieltjesOfMeasurableRat_Iic, stieltjesOfMeasurableRat_eq,
      toRatCDF_of_isRatStieltjesPoint hx]
  rw [lintegral_congr_ae hae]
  show ∫⁻ a in A, ENNReal.ofReal (h (ι ⁻¹' Iic (q : ℝ)) a) ∂μ = _
  rw [← ofReal_integral_eq_lintegral_ofReal (hint _).integrableOn]
  · rw [hset A _ hA (mBq hι _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · exact ae_restrict_of_ae (nonneg' hι ν h hint hset q)

include hι hint hset hνu in
lemma bind_Kr {A : Set E} (hA : MeasurableSet A) :
    (μ.restrict A).bind (Kr h hmeas (ι := ι)) = (ν A).map ι := by
  haveI : IsFiniteMeasure ((μ.restrict A).bind (Kr h hmeas (ι := ι))) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    simp
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
    Real.isPiSystem_Iic_rat ?_ ?_
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩

    rw [Measure.bind_apply measurableSet_Iic (Kernel.aemeasurable _),
      Measure.map_apply hι.measurable measurableSet_Iic]
    exact lint_Kr_rat hι ν hνu h hint hmeas hset hA q
  · rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _),
      Measure.map_apply hι.measurable MeasurableSet.univ, preimage_univ, hνu A hA]
    simp

include hι hint hset hνu hmeas in
lemma core : ∃ K : Kernel E E, IsMarkovKernel K ∧
    ∀ A B, MeasurableSet A → MeasurableSet B → ∫⁻ x in A, K x B ∂μ = ν A B := by
  set K0 := Kr h hmeas (ι := ι) with hK0
  have hR : MeasurableSet (range ι)ᶜ := hι.measurableSet_range.compl
  have hbind := fun A (hA : MeasurableSet A) => bind_Kr hι ν hνu h hint hmeas hset hA
  have hzero : ∀ᵐ x ∂μ, K0 x (range ι)ᶜ = 0 := by
    have := congrArg (fun m => m (range ι)ᶜ) (hbind univ MeasurableSet.univ)
    simp only [Measure.restrict_univ] at this
    rw [Measure.bind_apply hR (Kernel.aemeasurable _),
      Measure.map_apply hι.measurable hR, preimage_compl, preimage_range, compl_univ,
      measure_empty] at this
    exact (lintegral_eq_zero_iff (Kernel.measurable_coe _ hR)).1 this
  have hS : MeasurableSet {x | K0 x (range ι)ᶜ = 0} :=
    Kernel.measurable_coe _ hR (measurableSet_singleton 0)
  set K1 := Kernel.piecewise hS K0 (Kernel.deterministic ι hι.measurable) with hK1
  have hK1r : ∀ x, K1 x (range ι) = 1 := by
    intro x
    rw [hK1, Kernel.piecewise_apply']
    split_ifs with hx
    · exact (prob_compl_eq_zero_iff hι.measurableSet_range).1 hx
    · rw [Kernel.deterministic_apply' _ _ hι.measurableSet_range]
      simp
  refine ⟨Kernel.comapRight K1 hι, Kernel.IsMarkovKernel.comapRight _ hι hK1r, fun A B hA hB => ?_⟩
  have hB' : MeasurableSet (ι '' B) := hι.measurableSet_image.2 hB
  have hae : ∀ᵐ x ∂μ.restrict A, Kernel.comapRight K1 hι x B = K0 x (ι '' B) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hzero] with x hx
    rw [Kernel.comapRight_apply' _ _ _ hB, hK1, Kernel.piecewise_apply, if_pos (show x ∈ {x | K0 x (range ι)ᶜ = 0} from hx)]
  rw [lintegral_congr_ae hae, ← Measure.bind_apply hB' (Kernel.aemeasurable _), hbind A hA,
    Measure.map_apply hι.measurable hB', hι.injective.preimage_image]

end MK

namespace MK


variable {E : Type} [MeasurableSpace E] {μ : Measure E}

lemma abs_le_P (P : (E →₁[μ] ℝ) →ₗ[ℝ] (E →₁[μ] ℝ)) (hpos : ∀ f, 0 ≤ f → 0 ≤ P f)
    (f : E →₁[μ] ℝ) : |P f| ≤ P |f| := by
  refine abs_le'.2 ⟨?_, ?_⟩
  · have := hpos (|f| - f) (sub_nonneg.2 (le_abs_self f))
    rw [map_sub] at this
    exact sub_nonneg.1 this
  · have := hpos (|f| + f) (by
      rw [← sub_neg_eq_add]; exact sub_nonneg.2 (neg_le_abs f))
    rw [map_add] at this
    rw [← sub_nonneg, sub_neg_eq_add]
    exact this

lemma norm_mono_nonneg {a b : E →₁[μ] ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ‖a‖ ≤ ‖b‖ :=
  norm_le_norm_of_abs_le_abs (by rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]; exact hab)

lemma bounded (P : (E →₁[μ] ℝ) →ₗ[ℝ] (E →₁[μ] ℝ)) (hpos : ∀ f, 0 ≤ f → 0 ≤ P f) :
    ∃ C : ℝ, ∀ f, ‖P f‖ ≤ C * ‖f‖ := by
  by_contra hne
  push_neg at hne
  choose f hf using fun n : ℕ => hne ((4 : ℝ) ^ n)
  set a := fun n => |f n| with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => abs_nonneg _
  have hPa : ∀ n, (4 : ℝ) ^ n * ‖a n‖ < ‖P (a n)‖ := by
    intro n
    have h1 : ‖P (f n)‖ ≤ ‖P (a n)‖ := by
      refine norm_le_norm_of_abs_le_abs ?_
      rw [abs_of_nonneg (hpos _ (ha0 n))]
      exact abs_le_P P hpos _
    simp only [ha, norm_abs_eq_norm]
    exact (hf n).trans_le h1
  have hpos_a : ∀ n, 0 < ‖a n‖ := by
    intro n
    rcases (norm_nonneg (a n)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : a n = 0 := norm_eq_zero.1 h.symm
      have := hPa n
      rw [h0, map_zero, norm_zero] at this
      simp at this
  set g := fun n => ((2 : ℝ) ^ n * ‖a n‖)⁻¹ • a n with hg
  have hc : ∀ n, 0 < ((2 : ℝ) ^ n * ‖a n‖)⁻¹ := fun n => inv_pos.2 (mul_pos (pow_pos two_pos n) (hpos_a n))
  have hg0 : ∀ n, 0 ≤ g n := by
    intro n
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_smul (((2 : ℝ) ^ n * ‖a n‖)⁻¹) (a n), (Lp.coeFn_nonneg _).2 (ha0 n)]
      with x h1 h2
    rw [hg]; simp only
    rw [h1, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (hc n).le (h2)
  have hgn : ∀ n, ‖g n‖ = (1 / 2 : ℝ) ^ n := by
    intro n
    simp only [hg, norm_smul, Real.norm_eq_abs, abs_of_pos (hc n)]
    have := hpos_a n
    field_simp
    rw [← mul_pow]; norm_num
  have hPg : ∀ n, (2 : ℝ) ^ n < ‖P (g n)‖ := by
    intro n
    simp only [hg, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (hc n)]
    have h1 := hPa n
    have h2 := hpos_a n
    rw [lt_inv_mul_iff₀ (mul_pos (pow_pos two_pos n) h2)]
    calc (2 : ℝ) ^ n * ‖a n‖ * (2 : ℝ) ^ n = (4 : ℝ) ^ n * ‖a n‖ := by
          rw [mul_comm, ← mul_assoc, ← mul_pow]; norm_num
      _ < _ := h1
  have hs : Summable g := by
    refine Summable.of_norm ?_
    simp_rw [hgn]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖P (∑' n, g n)‖ (by norm_num : (1 : ℝ) < 2)
  have hle : g n ≤ ∑' n, g n := le_hasSum hs.hasSum n (fun j _ => hg0 j)
  have h3 : P (g n) ≤ P (∑' n, g n) := by
    have := hpos _ (sub_nonneg.2 hle)
    rw [map_sub] at this
    exact sub_nonneg.1 this
  have h4 := norm_mono_nonneg (hpos _ (hg0 n)) h3
  linarith [hPg n]

end MK

namespace MK


variable {E : Type} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  {K : Kernel E E} [IsMarkovKernel K] {C : NNReal}
  (hC : ∀ A, MeasurableSet A → ∫⁻ x, K x A ∂μ ≤ C * μ A)

include hC in
lemma null_tr {N : Set E} (hN : μ N = 0) : ∀ᵐ x ∂μ, K x N = 0 := by
  have hT : μ (toMeasurable μ N) = 0 := by rw [measure_toMeasurable]; exact hN
  have h0 : ∫⁻ x, K x (toMeasurable μ N) ∂μ = 0 :=
    le_antisymm ((hC _ (measurableSet_toMeasurable _ _)).trans (by rw [hT, mul_zero])) bot_le
  rw [lintegral_eq_zero_iff (Kernel.measurable_coe _ (measurableSet_toMeasurable _ _))] at h0
  filter_upwards [h0] with x hx
  exact measure_mono_null (subset_toMeasurable _ _) hx

include hC in
lemma ae_tr {f g : E → ℝ} (h : f =ᵐ[μ] g) : ∀ᵐ x ∂μ, f =ᵐ[K x] g := by
  have := null_tr hC (ae_iff.1 h)
  filter_upwards [this] with x hx using ae_iff.2 hx

include hC in
lemma bind_le : μ.bind K ≤ (C : ENNReal) • μ := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.smul_apply, smul_eq_mul]
  exact hC s hs

include hC in
lemma lint_le {g : E → ENNReal} (hg : Measurable g) :
    ∫⁻ x, ∫⁻ y, g y ∂(K x) ∂μ ≤ C * ∫⁻ y, g y ∂μ := by
  rw [← Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
  calc ∫⁻ x, g x ∂(μ.bind K) ≤ ∫⁻ x, g x ∂((C : ENNReal) • μ) := lintegral_mono' (bind_le hC) le_rfl
    _ = _ := lintegral_smul_measure _ _

include hC in
lemma int_ae {f : E → ℝ} (hf : Integrable f μ) : ∀ᵐ x ∂μ, Integrable f (K x) := by
  set f' := hf.1.mk f
  have hm : StronglyMeasurable f' := hf.1.stronglyMeasurable_mk
  have hf' : Integrable f' μ := hf.congr hf.1.ae_eq_mk
  have hfin : ∫⁻ x, ∫⁻ y, ‖f' y‖ₑ ∂(K x) ∂μ < ⊤ :=
    (lint_le hC hm.measurable.enorm).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hf'.2)
  have hae := ae_lt_top (hm.measurable.enorm.lintegral_kernel) hfin.ne
  filter_upwards [hae, ae_tr hC hf.1.ae_eq_mk] with x hx hx2
  exact (Integrable.congr ⟨hm.aestronglyMeasurable, hx⟩ hx2.symm)

include hC in
lemma int_int {f : E → ℝ} (hf : Integrable f μ) : Integrable (fun x => ∫ y, f y ∂(K x)) μ := by
  set f' := hf.1.mk f
  have hm : StronglyMeasurable f' := hf.1.stronglyMeasurable_mk
  have hf' : Integrable f' μ := hf.congr hf.1.ae_eq_mk
  have hI : Integrable (fun x => ∫ y, f' y ∂(K x)) μ := by
    refine ⟨hm.integral_kernel.aestronglyMeasurable, ?_⟩
    calc ∫⁻ x, ‖∫ y, f' y ∂(K x)‖ₑ ∂μ ≤ ∫⁻ x, ∫⁻ y, ‖f' y‖ₑ ∂(K x) ∂μ :=
          lintegral_mono fun x => enorm_integral_le_lintegral_enorm _
      _ ≤ C * ∫⁻ y, ‖f' y‖ₑ ∂μ := lint_le hC hm.measurable.enorm
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hf'.2
  refine hI.congr ?_
  filter_upwards [ae_tr hC hf.1.ae_eq_mk] with x hx
  exact (integral_congr_ae hx).symm

/-- The operator generated by the kernel. -/
noncomputable def Gop : (E →₁[μ] ℝ) →ₗ[ℝ] (E →₁[μ] ℝ) where
  toFun f := (int_int hC (L1.integrable_coeFn f)).toL1 _
  map_add' f g := by
    ext1
    filter_upwards [Integrable.coeFn_toL1 (int_int hC (L1.integrable_coeFn (f + g))),
      Lp.coeFn_add ((int_int hC (L1.integrable_coeFn f)).toL1 _)
        ((int_int hC (L1.integrable_coeFn g)).toL1 _),
      Integrable.coeFn_toL1 (int_int hC (L1.integrable_coeFn f)),
      Integrable.coeFn_toL1 (int_int hC (L1.integrable_coeFn g)),
      ae_tr hC (Lp.coeFn_add f g), int_ae hC (L1.integrable_coeFn f),
      int_ae hC (L1.integrable_coeFn g)] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, Pi.add_apply, h3, h4, integral_congr_ae h5, Pi.add_def, integral_add h6 h7]
  map_smul' c f := by
    ext1
    filter_upwards [Integrable.coeFn_toL1 (int_int hC (L1.integrable_coeFn (c • f))),
      Lp.coeFn_smul c ((int_int hC (L1.integrable_coeFn f)).toL1 _),
      Integrable.coeFn_toL1 (int_int hC (L1.integrable_coeFn f)),
      ae_tr hC (Lp.coeFn_smul c f)] with x h1 h2 h3 h5
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, integral_congr_ae h5]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul]

lemma Gop_ae (f : E →₁[μ] ℝ) : Gop hC f =ᵐ[μ] fun x => ∫ y, f y ∂(K x) :=
  Integrable.coeFn_toL1 (int_int hC (L1.integrable_coeFn f))

lemma Gop_gen {f : E → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Gop hC (hf.toL1 f) x = ∫ y, f y ∂(K x) := by
  filter_upwards [Gop_ae hC (hf.toL1 f), ae_tr hC (Integrable.coeFn_toL1 hf)] with x h1 h2
  rw [h1, integral_congr_ae h2]

lemma Gop_bound (f : E →₁[μ] ℝ) : ‖Gop hC f‖ ≤ C * ‖f‖ := by
  have h := Gop_ae hC f
  rw [L1.norm_def, L1.norm_def, lintegral_congr_ae (h.mono fun x hx => by rw [hx])]
  set f' := (L1.integrable_coeFn f).1.mk f
  have hm : StronglyMeasurable f' := (L1.integrable_coeFn f).1.stronglyMeasurable_mk
  have hfe : (f : E → ℝ) =ᵐ[μ] f' := (L1.integrable_coeFn f).1.ae_eq_mk
  have h2 : ∫⁻ x, ‖∫ y, f y ∂(K x)‖ₑ ∂μ ≤ C * ∫⁻ y, ‖f y‖ₑ ∂μ := by
    calc ∫⁻ x, ‖∫ y, f y ∂(K x)‖ₑ ∂μ = ∫⁻ x, ‖∫ y, f' y ∂(K x)‖ₑ ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_tr hC hfe] with x hx
          rw [integral_congr_ae hx]
      _ ≤ ∫⁻ x, ∫⁻ y, ‖f' y‖ₑ ∂(K x) ∂μ :=
          lintegral_mono fun x => enorm_integral_le_lintegral_enorm _
      _ ≤ C * ∫⁻ y, ‖f' y‖ₑ ∂μ := lint_le hC hm.measurable.enorm
      _ = C * ∫⁻ y, ‖f y‖ₑ ∂μ := by
          rw [lintegral_congr_ae (hfe.mono fun x hx => (by rw [hx] : ‖(f : E → ℝ) x‖ₑ = ‖f' x‖ₑ))]
  have hfin : ∫⁻ y, ‖f y‖ₑ ∂μ ≠ ⊤ := (L1.integrable_coeFn f).2.ne
  calc (∫⁻ x, ‖∫ y, f y ∂(K x)‖ₑ ∂μ).toReal ≤ (C * ∫⁻ y, ‖f y‖ₑ ∂μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) h2
    _ = C * (∫⁻ y, ‖f y‖ₑ ∂μ).toReal := by rw [ENNReal.toReal_mul]; rfl

lemma Gop_pos (f : E →₁[μ] ℝ) (hf : 0 ≤ f) : 0 ≤ Gop hC f := by
  rw [← Lp.coeFn_nonneg] at hf ⊢
  filter_upwards [Gop_ae hC f, ae_tr hC (hf.mono fun x hx => (show (f : E → ℝ) x = max (f x) 0 from
    (max_eq_left hx).symm))] with x h1 h2
  rw [h1, integral_congr_ae h2]
  exact integral_nonneg fun y => le_max_right _ _

lemma Gop_one : Gop hC (Lp.const 1 μ (1 : ℝ)) = Lp.const 1 μ (1 : ℝ) := by
  ext1
  filter_upwards [Gop_ae hC (Lp.const 1 μ (1 : ℝ)), ae_tr hC (Lp.coeFn_const 1 (μ := μ) (1 : ℝ)),
    Lp.coeFn_const 1 (μ := μ) (1 : ℝ)] with x h1 h2 h3
  rw [h1, integral_congr_ae h2, h3]
  simp

end MK

namespace MK
variable {E : Type} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]

/-- The indicator of `B` in `L¹(μ)` (zero for non-measurable `B`). -/
noncomputable def ind (μ : Measure E) [IsFiniteMeasure μ] (B : Set E) : E →₁[μ] ℝ := by
  classical
  exact if hB : MeasurableSet B then indicatorConstLp 1 hB (measure_ne_top μ B) (1 : ℝ) else 0

lemma ind_of_meas {B : Set E} (hB : MeasurableSet B) :
    ind μ B = indicatorConstLp 1 hB (measure_ne_top μ B) (1 : ℝ) := by
  simp [ind, hB]

theorem exists_nu (P : (E →₁[μ] ℝ) →ₗ[ℝ] (E →₁[μ] ℝ)) (hpos : ∀ f, 0 ≤ f → 0 ≤ P f)
    (C : ℝ) (hC : ∀ f, ‖P f‖ ≤ C * ‖f‖) (h1 : P (Lp.const 1 μ (1 : ℝ)) = Lp.const 1 μ (1 : ℝ))
    {A : Set E} (hA : MeasurableSet A) :
    ∃ ν : Measure E, (∀ B, MeasurableSet B → ν B = ENNReal.ofReal (∫ x in A, P (ind μ B) x ∂μ)) ∧
      ν univ = μ A := by
  classical
  -- the set integral over `A` as a linear functional on `L¹`
  let G : (E →₁[μ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x in A, f x ∂μ
      map_add' := fun f g => by
        rw [← integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_restrict_of_ae ((Lp.coeFn_smul c f).mono fun x hx => by
          rw [hx]; rfl)) }
  have hG : ∀ f, G f = ∫ x in A, f x ∂μ := fun f => rfl
  have hGc : Continuous fun f : E →₁[μ] ℝ => G (P f) := by
    have hP : Continuous P := by
      refine AddMonoidHomClass.continuous_of_bound P C fun f => ?_
      exact hC f
    exact (continuous_setIntegral A).comp hP
  set m : Set E → ℝ := fun B => ∫ x in A, P (ind μ B) x ∂μ with hm
  have hmG : ∀ B, m B = G (P (ind μ B)) := fun B => rfl
  have hind_nn : ∀ B, 0 ≤ ind μ B := by
    intro B
    by_cases hB : MeasurableSet B
    · rw [ind_of_meas hB, ← Lp.coeFn_nonneg]
      filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hB) (hμs := measure_ne_top μ B)
        (c := (1 : ℝ))] with x hx
      rw [Pi.zero_apply, hx]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    · simp [ind, hB]
  have hm_nn : ∀ B, 0 ≤ m B := by
    intro B
    have h := (Lp.coeFn_nonneg _).2 (hpos _ (hind_nn B))
    exact integral_nonneg_of_ae (ae_restrict_of_ae h)
  have hm_empty : m ∅ = 0 := by
    rw [hmG, ind_of_meas MeasurableSet.empty, indicatorConstLp_empty, map_zero, map_zero]
  have hind_union : ∀ {B B' : Set E}, MeasurableSet B → MeasurableSet B' → Disjoint B B' →
      ind μ (B ∪ B') = ind μ B + ind μ B' := by
    intro B B' hB hB' hd
    rw [ind_of_meas (hB.union hB'), ind_of_meas hB, ind_of_meas hB']
    exact indicatorConstLp_disjoint_union hB hB' (measure_ne_top μ B) (measure_ne_top μ B') hd 1
  have mU : ∀ ⦃f : ℕ → Set E⦄ (h : ∀ i, MeasurableSet (f i)), Pairwise (Function.onFun Disjoint f) →
      ENNReal.ofReal (m (⋃ i, f i)) = ∑' i, ENNReal.ofReal (m (f i)) := by
    intro f hf hd
    set U : ℕ → Set E := fun n => ⋃ i ∈ Finset.range n, f i with hU
    have hUm : ∀ n, MeasurableSet (U n) := fun n =>
      Finset.measurableSet_biUnion _ fun i _ => hf i
    have hUsum : ∀ n, ind μ (U n) = ∑ i ∈ Finset.range n, ind μ (f i) := by
      intro n
      induction n with
      | zero => simp [hU, ind_of_meas MeasurableSet.empty, indicatorConstLp_empty]
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        have : U (n + 1) = U n ∪ f n := by
          simp only [hU, Finset.range_add_one, Finset.set_biUnion_insert]
          exact Set.union_comm _ _
        rw [this]
        refine hind_union (hUm n) (hf n) ?_
        simp only [hU, Set.disjoint_iUnion_left]
        intro i hi
        exact hd (Finset.mem_range.1 hi).ne
    have hmU : ∀ n, m (U n) = ∑ i ∈ Finset.range n, m (f i) := by
      intro n
      rw [hmG, hUsum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => (hmG _).symm
    have hUU : (⋃ n, U n) = ⋃ i, f i := by
      ext x
      simp only [hU, Set.mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨n, i, -, hx⟩; exact ⟨i, hx⟩
      · rintro ⟨i, hx⟩; exact ⟨i + 1, i, Nat.lt_succ_self i, hx⟩
    have hW : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
    have hsub : ∀ n, U n ⊆ ⋃ i, f i := fun n => hUU ▸ Set.subset_iUnion U n
    -- `ind (U n) → ind (⋃ f)` in `L¹`
    have htend_meas : Tendsto (fun n => μ (symmDiff (U n) (⋃ i, f i))) atTop (𝓝 0) := by
      have e : ∀ n, symmDiff (U n) (⋃ i, f i) = (⋃ i, f i) \ U n := fun n => symmDiff_of_le (hsub n)
      simp_rw [e]
      have hanti : Antitone fun n => (⋃ i, f i) \ U n := by
        intro a b hab
        refine Set.sdiff_subset_sdiff_right ?_
        intro x hx
        simp only [hU, Set.mem_iUnion, Finset.mem_range, exists_prop] at hx ⊢
        obtain ⟨i, hi, hx⟩ := hx
        exact ⟨i, lt_of_lt_of_le hi hab, hx⟩
      have h := tendsto_measure_iInter_atTop (μ := μ)
        (fun n => (hW.diff (hUm n)).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
      have hI : (⋂ n, (⋃ i, f i) \ U n) = ∅ := by
        rw [← Set.sdiff_iUnion, hUU, Set.sdiff_self]
      rw [hI, measure_empty] at h
      exact h
    have htend_ind : Tendsto (fun n => ind μ (U n)) atTop (𝓝 (ind μ (⋃ i, f i))) := by
      have : (fun n => ind μ (U n)) = fun n =>
          indicatorConstLp 1 (hUm n) (measure_ne_top μ (U n)) (1 : ℝ) := by
        funext n; exact ind_of_meas (hUm n)
      rw [this, ind_of_meas hW]
      exact tendsto_indicatorConstLp_set ENNReal.one_ne_top htend_meas
    have htend_m : Tendsto (fun n => m (U n)) atTop (𝓝 (m (⋃ i, f i))) := by
      have := (hGc.tendsto _).comp htend_ind
      simpa [Function.comp_def, hmG] using this
    simp_rw [hmU] at htend_m
    have hsum : HasSum (fun i => m (f i)) (m (⋃ i, f i)) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun i => hm_nn _) _).2 htend_m
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => hm_nn _) hsum.summable]
  refine ⟨Measure.ofMeasurable (fun B _ => ENNReal.ofReal (m B))
    (by simp only [hm_empty, ENNReal.ofReal_zero]) mU, ?_, ?_⟩
  · intro B hB
    rw [Measure.ofMeasurable_apply _ hB]
  · rw [Measure.ofMeasurable_apply _ MeasurableSet.univ]
    have hu : ind μ univ = Lp.const 1 μ (1 : ℝ) := by
      rw [ind_of_meas MeasurableSet.univ, indicatorConstLp_univ]
    simp only [hm, hu, h1]
    have : ∫ x in A, (Lp.const 1 μ (1 : ℝ)) x ∂μ = μ.real A := by
      rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_const 1 μ (1 : ℝ)))]
      simp
    rw [this, ofReal_measureReal]

end MK

namespace MK

variable {E : Type} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]

lemma bounded' (P : (E →₁[μ] ℝ) →ₗ[ℝ] (E →₁[μ] ℝ)) (hpos : ∀ f, 0 ≤ f → 0 ≤ P f) :
    ∃ C : NNReal, ∀ f, ‖P f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := bounded P hpos
  refine ⟨Real.toNNReal C, fun f => (hC f).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _)

lemma integrable_ind {A : Set E} (hA : MeasurableSet A) :
    Integrable (A.indicator fun _ => (1 : ℝ)) μ :=
  (integrable_const 1).indicator hA

lemma norm_ind_toL1 {A : Set E} (hA : MeasurableSet A) :
    ‖(integrable_ind (μ := μ) hA).toL1 _‖ = μ.real A := by
  rw [Integrable.norm_toL1_eq_lintegral_enorm]
  simp_rw [enorm_indicator_eq_indicator_enorm]
  rw [lintegral_indicator hA]
  simp [measureReal_def]

/-- If a positive bounded `P` has `P 1_A = K(·, A)`, the kernel satisfies the bound. -/
lemma kernel_bound (P : (E →₁[μ] ℝ) →ₗ[ℝ] (E →₁[μ] ℝ)) (hpos : ∀ f, 0 ≤ f → 0 ≤ P f)
    (C : NNReal) (hC : ∀ f, ‖P f‖ ≤ C * ‖f‖) (K : Kernel E E) [IsMarkovKernel K]
    (hK : ∀ A (hA : MeasurableSet A), ∀ᵐ x ∂μ,
      P ((integrable_ind (μ := μ) hA).toL1 _) x = (K x).real A)
    (A : Set E) (hA : MeasurableSet A) : ∫⁻ x, K x A ∂μ ≤ C * μ A := by
  set g := P ((integrable_ind (μ := μ) hA).toL1 _)
  have h1 : ∫⁻ x, K x A ∂μ = ∫⁻ x, ‖g x‖ₑ ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hK A hA] with x hx
    rw [hx, Real.enorm_eq_ofReal measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [h1, ← L1.ofReal_norm_eq_lintegral]
  calc ENNReal.ofReal ‖g‖ ≤ ENNReal.ofReal (C * μ.real A) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := hC ((integrable_ind (μ := μ) hA).toL1 _)
        rwa [norm_ind_toL1 hA] at this
    _ = C * μ A := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
          ENNReal.ofReal_coe_nnreal]

lemma gen_ind {P : (E →₁[μ] ℝ) →ₗ[ℝ] (E →₁[μ] ℝ)} {K : Kernel E E} [IsMarkovKernel K]
    (hg : Generates μ P K) (A : Set E) (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, P ((integrable_ind (μ := μ) hA).toL1 _) x = (K x).real A := by
  filter_upwards [hg _ (integrable_ind (μ := μ) hA)] with x hx
  rw [hx, integral_indicator hA]
  simp [measureReal_def]

theorem conj2 (K : Kernel E E) [IsMarkovKernel K] :
    (∃ P : (E →₁[μ] ℝ) →ₗ[ℝ] (E →₁[μ] ℝ), IsMarkovOp μ P ∧ Generates μ P K) ↔
      ∃ C : NNReal, ∀ A, MeasurableSet A → ∫⁻ x, K x A ∂μ ≤ C * μ A := by
  constructor
  · rintro ⟨P, ⟨hpos, -⟩, hg⟩
    obtain ⟨C, hC⟩ := bounded' P hpos
    exact ⟨C, kernel_bound P hpos C hC K (gen_ind hg)⟩
  · rintro ⟨C, hC⟩
    exact ⟨Gop hC, ⟨Gop_pos hC, Gop_one hC⟩, fun f hf => Gop_gen hC hf⟩

theorem conj3 : ∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ) (K : Kernel ℝ ℝ), IsMarkovKernel K ∧
    ¬ ∃ P : (ℝ →₁[μ] ℝ) →ₗ[ℝ] (ℝ →₁[μ] ℝ), IsMarkovOp μ P ∧ Generates μ P K := by
  refine ⟨Measure.dirac 1, inferInstance, Kernel.const ℝ (Measure.dirac 0), inferInstance, ?_⟩
  rw [conj2]
  rintro ⟨C, hC⟩
  have := hC {0} (measurableSet_singleton 0)
  simp only [Kernel.const_apply, Measure.dirac_apply_of_mem (mem_singleton (0 : ℝ)),
    lintegral_const, measure_univ, mul_one] at this
  rw [Measure.dirac_apply' _ (measurableSet_singleton 0)] at this
  simp at this

end MK
namespace MK

variable {E : Type} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]

lemma ind_coe {B : Set E} (hB : MeasurableSet B) :
    (ind μ B : E → ℝ) =ᵐ[μ] B.indicator fun _ => (1 : ℝ) := by
  rw [ind_of_meas hB]
  exact indicatorConstLp_coeFn

lemma ind_eq_toL1 {B : Set E} (hB : MeasurableSet B) :
    (integrable_ind (μ := μ) hB).toL1 _ = ind μ B := by
  ext1
  filter_upwards [Integrable.coeFn_toL1 (integrable_ind (μ := μ) hB), ind_coe (μ := μ) hB]
    with x h1 h2
  rw [h1, h2]

lemma ind_nonneg (B : Set E) : 0 ≤ ind μ B := by
  by_cases hB : MeasurableSet B
  · rw [← Lp.coeFn_nonneg]
    filter_upwards [ind_coe (μ := μ) hB] with x hx
    rw [hx]
    exact indicator_nonneg (fun _ _ => zero_le_one) x
  · simp [ind, hB]

lemma indc {s : Set E} (hs : MeasurableSet s) (c : ℝ) :
    indicatorConstLp 1 hs (measure_ne_top μ s) c = c • ind μ s := by
  ext1
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := measure_ne_top μ s) (c := c),
    Lp.coeFn_smul c (ind μ s), ind_coe (μ := μ) hs] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  by_cases hx : x ∈ s <;> simp [hx]

theorem ae_eq_of_sets {E : Type} [MeasurableSpace E] [StandardBorelSpace E] {μ : Measure E}
    (K K' : Kernel E E) [IsMarkovKernel K] [IsMarkovKernel K']
    (h : ∀ B, MeasurableSet B → ∀ᵐ x ∂μ, K' x B = K x B) : ∀ᵐ x ∂μ, K' x = K x := by
  obtain ⟨ι, hι⟩ := exists_measurableEmbedding_real E
  have hq : ∀ᵐ x ∂μ, ∀ q : ℚ, K' x (ι ⁻¹' Iic (q : ℝ)) = K x (ι ⁻¹' Iic (q : ℝ)) :=
    ae_all_iff.2 fun q => h _ (hι.measurable measurableSet_Iic)
  filter_upwards [hq] with x hx
  have hmap : (K' x).map ι = (K x).map ι := by
    refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
      Real.isPiSystem_Iic_rat ?_ ?_
    · intro s hs
      simp only [mem_iUnion, mem_singleton_iff] at hs
      obtain ⟨q, rfl⟩ := hs
      rw [Measure.map_apply hι.measurable measurableSet_Iic,
        Measure.map_apply hι.measurable measurableSet_Iic]
      exact hx q
    · rw [Measure.map_apply hι.measurable MeasurableSet.univ,
        Measure.map_apply hι.measurable MeasurableSet.univ, preimage_univ, measure_univ,
        measure_univ]
  rw [← hι.comap_map (K' x), ← hι.comap_map (K x), hmap]


theorem conj1 [StandardBorelSpace E] (P : (E →₁[μ] ℝ) →ₗ[ℝ] (E →₁[μ] ℝ)) (hP : IsMarkovOp μ P) :
    ∃ K : Kernel E E, IsMarkovKernel K ∧ Generates μ P K ∧
      ∀ K' : Kernel E E, IsMarkovKernel K' → Generates μ P K' → ∀ᵐ x ∂μ, K' x = K x := by
  obtain ⟨hpos, h1⟩ := hP
  obtain ⟨C, hC⟩ := bounded' P hpos
  have hν : ∀ A, ∃ ν : Measure E, IsFiniteMeasure ν ∧ (MeasurableSet A →
      (∀ B, MeasurableSet B → ν B = ENNReal.ofReal (∫ x in A, P (ind μ B) x ∂μ)) ∧
        ν univ = μ A) := by
    intro A
    by_cases hA : MeasurableSet A
    · obtain ⟨ν, h1', h2'⟩ := exists_nu P hpos C hC h1 hA
      exact ⟨ν, ⟨by rw [h2']; exact measure_lt_top μ A⟩, fun _ => ⟨h1', h2'⟩⟩
    · exact ⟨0, inferInstance, fun h => absurd h hA⟩
  choose ν hνf hνp using hν
  haveI : ∀ A, IsFiniteMeasure (ν A) := hνf
  have hPB : ∀ B, 0 ≤ᵐ[μ] (P (ind μ B) : E → ℝ) := fun B =>
    (Lp.coeFn_nonneg _).2 (hpos _ (ind_nonneg B))
  set h : Set E → E → ℝ := fun B => (Lp.aestronglyMeasurable (P (ind μ B))).mk _ with hh
  have hmk : ∀ B, (P (ind μ B) : E → ℝ) =ᵐ[μ] h B := fun B =>
    (Lp.aestronglyMeasurable (P (ind μ B))).ae_eq_mk
  have hmeas : ∀ B, Measurable (h B) := fun B =>
    (Lp.aestronglyMeasurable (P (ind μ B))).stronglyMeasurable_mk.measurable
  have hint : ∀ B, Integrable (h B) μ := fun B => (L1.integrable_coeFn _).congr (hmk B)
  have hint' : ∀ A B, MeasurableSet A → MeasurableSet B →
      ∫ x in A, P (ind μ B) x ∂μ = (ν A B).toReal := by
    intro A B hA hB
    rw [(hνp A hA).1 B hB, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg_ae hA ((hPB B).mono fun x hx _ => hx)
  have hset : ∀ A B, MeasurableSet A → MeasurableSet B →
      ∫ x in A, h B x ∂μ = (ν A B).toReal := by
    intro A B hA hB
    rw [← hint' A B hA hB]
    exact integral_congr_ae (ae_restrict_of_ae (hmk B).symm)
  obtain ⟨ι, hι⟩ := exists_measurableEmbedding_real (α := E)
  obtain ⟨K, hK, hKs⟩ := core hι ν (fun A hA => (hνp A hA).2) h hint hmeas hset
  have hslice : ∀ B, MeasurableSet B → ∀ᵐ x ∂μ, P (ind μ B) x = (K x).real B := by
    intro B hB
    have hgm : Measurable fun x => (K x).real B :=
      (Kernel.measurable_coe K hB).ennreal_toReal
    have hgi : Integrable (fun x => (K x).real B) μ := by
      refine Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ => (L1.integrable_coeFn _).integrableOn) (fun s _ _ => hgi.integrableOn) ?_
    intro s hs _
    rw [hint' s B hs hB, ← hKs s B hs hB]
    simp_rw [measureReal_def]
    rw [integral_toReal (Kernel.measurable_coe K hB).aemeasurable
      (ae_of_all _ fun x => measure_lt_top _ _)]
  have hslice' : ∀ A (hA : MeasurableSet A), ∀ᵐ x ∂μ,
      P ((integrable_ind (μ := μ) hA).toL1 _) x = (K x).real A := by
    intro A hA
    rw [ind_eq_toL1 hA]
    exact hslice A hA
  have hCK := kernel_bound P hpos C hC K hslice'
  have hPG : ∀ f, P f = Gop hCK f := by
    refine Lp.induction ENNReal.one_ne_top _ ?_ ?_ ?_
    · intro c s hs hμs
      rw [Lp.simpleFunc.coe_indicatorConst, indc hs c, map_smul, map_smul]
      congr 1
      ext1
      filter_upwards [hslice s hs, Gop_ae hCK (ind μ s), ae_tr hCK (ind_coe (μ := μ) hs)]
        with x h1 h2 h3
      rw [h1, h2, integral_congr_ae h3, integral_indicator hs]
      simp [measureReal_def]
    · intro f g hf hg _ h1 h2
      rw [map_add, map_add, h1, h2]
    · exact isClosed_eq (AddMonoidHomClass.continuous_of_bound P C hC)
        (AddMonoidHomClass.continuous_of_bound (Gop hCK) C (Gop_bound hCK))
  refine ⟨K, hK, fun f hf => ?_, fun K' hK' hg' => ?_⟩
  · filter_upwards [Gop_gen hCK hf] with x hx
    rw [hPG]
    exact hx
  · refine ae_eq_of_sets K K' fun B hB => ?_
    filter_upwards [gen_ind hg' B hB, hslice' B hB] with x h1 h2
    rw [h1] at h2
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h2

end MK

theorem final_thm :
    (∀ (E : Type) [MeasurableSpace E] [StandardBorelSpace E] (μ : Measure E)
        [IsFiniteMeasure μ] (P : (E →₁[μ] ℝ) →ₗ[ℝ] (E →₁[μ] ℝ)), IsMarkovOp μ P →
        ∃ K : Kernel E E, IsMarkovKernel K ∧ Generates μ P K ∧
          ∀ K' : Kernel E E, IsMarkovKernel K' → Generates μ P K' → ∀ᵐ x ∂μ, K' x = K x) ∧
    (∀ (E : Type) [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ] (K : Kernel E E),
        IsMarkovKernel K →
        ((∃ P : (E →₁[μ] ℝ) →ₗ[ℝ] (E →₁[μ] ℝ), IsMarkovOp μ P ∧ Generates μ P K) ↔
          ∃ C : NNReal, ∀ A, MeasurableSet A → ∫⁻ x, K x A ∂μ ≤ C * μ A)) ∧
    (∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ) (K : Kernel ℝ ℝ), IsMarkovKernel K ∧
        ¬ ∃ P : (ℝ →₁[μ] ℝ) →ₗ[ℝ] (ℝ →₁[μ] ℝ), IsMarkovOp μ P ∧ Generates μ P K) :=
  ⟨fun _ _ _ _ _ P hP => MK.conj1 P hP, fun _ _ _ _ K _ => MK.conj2 K, MK.conj3⟩
end MK150

theorem OMA.solution : type_of% @OMA.S_mo_150760_c2.main := MK150.final_thm
