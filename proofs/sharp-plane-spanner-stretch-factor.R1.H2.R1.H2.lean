import OMAReductions.R_sharp_plane_spanner_stretch_factor_R1_H2_R1
-- 角度比较改编自 Mo、Cheng、Ding 的 Ramulux 直接证明，已适配本题的 Mathlib 版本。
-- https://github.com/MoGuanlin/ramulux (f6adf19), Apache-2.0, arXiv:2612.41435.
-- 本文件下半部分构造独立的 383 段分段线性函数，并由内核检查各区间上的有理数证书。
noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Set Metric MeasureTheory Filter
open scoped NNReal Topology

theorem exists_lipschitz_extension_cthickening {E : Type*} [MetricSpace E] [ProperSpace E]
    {K U : Set E} {u : E → ℝ} (hK : IsCompact K) (hU : IsOpen U) (hsub : K ⊆ U)
    (hu : LocallyLipschitzOn U u) :
    ∃ δ > 0, cthickening δ K ⊆ U ∧
      ∃ L G, LipschitzWith L G ∧ EqOn G u (cthickening δ K) := by
  obtain ⟨δ, hδ, hs⟩ := hK.exists_cthickening_subset_open hU hsub
  obtain ⟨L, hL⟩ := (hu.mono hs).exists_lipschitzOnWith_of_compact hK.cthickening
  obtain ⟨G, hG, he⟩ := hL.extend_real
  exact ⟨δ, hδ, hs, L, G, hG, he.symm⟩

section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  {u : E → ℝ} {μ : Measure E} {r : ℝ} {L : ℝ≥0}

def shiftAverage (u : E → ℝ) (μ : Measure E) (a : E) : ℝ :=
  ∫ h, u (a - h) ∂μ

variable [BorelSpace E] [ProperSpace E]

theorem integrable_shift [IsFiniteMeasure μ] (hu : Continuous u)
    (hb : ∀ᵐ h ∂μ, h ∈ closedBall 0 r) (a : E) :
    Integrable (fun h => u (a - h)) μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hb]
  exact (hu.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 r)

variable [IsProbabilityMeasure μ]

theorem lipschitzWith_shiftAverage (hu : LipschitzWith L u)
    (hb : ∀ᵐ h ∂μ, h ∈ closedBall 0 r) :
    LipschitzWith L (shiftAverage u μ) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun a b => ?_
  rw [shiftAverage, shiftAverage, ← integral_sub (integrable_shift hu.continuous hb a)
    (integrable_shift hu.continuous hb b)]
  have hbound : ∀ᵐ h ∂μ, ‖u (a - h) - u (b - h)‖ ≤ L * ‖a - b‖ :=
    Eventually.of_forall fun h => by
      simpa only [sub_sub_sub_cancel_right] using hu.norm_sub_le (a - h) (b - h)
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hbound

theorem abs_shiftAverage_sub_le (hu : LipschitzWith L u)
    (hb : ∀ᵐ h ∂μ, h ∈ closedBall 0 r) (a : E) :
    |shiftAverage u μ a - u a| ≤ L * r := by
  have hbound : ∀ᵐ h ∂μ, ‖u (a - h) - u a‖ ≤ L * r := by
    filter_upwards [hb] with h hh
    rw [← dist_eq_norm]
    refine (hu.dist_le_mul _ _).trans ?_
    rw [dist_self_sub_left]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hh) L.coe_nonneg
  have hi := norm_integral_le_of_norm_le_const hbound
  rw [integral_sub (integrable_shift hu.continuous hb a) (integrable_const _),
    integral_const, probReal_univ, one_smul, mul_one, Real.norm_eq_abs] at hi
  exact hi

end

theorem hasFDerivAt_shiftAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E → ℝ} {μ : Measure E} [IsFiniteMeasure μ] {r : ℝ} {L : ℝ≥0} {a : E}
    (hu : LipschitzWith L u) (hb : ∀ᵐ h ∂μ, h ∈ closedBall 0 r)
    (hd : ∀ᵐ h ∂μ, DifferentiableAt ℝ u (a - h)) :
    Integrable (fun h => fderiv ℝ u (a - h)) μ ∧
      HasFDerivAt (shiftAverage u μ) (∫ h, fderiv ℝ u (a - h) ∂μ) a := by
  refine hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun x h => u (x - h)) (F' := fun h => fderiv ℝ u (a - h))
    (bound := fun _ => (L : ℝ)) univ_mem
    (fun x _ => (integrable_shift hu.continuous hb x).aestronglyMeasurable)
    (integrable_shift hu.continuous hb a) ?_ ?_ (integrable_const _) ?_
  · exact ((measurable_fderiv ℝ u).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun h x _ => by
      simpa only [sub_sub_sub_cancel_right] using hu.norm_sub_le (x - h) (a - h)
  · filter_upwards [hd] with h hh
    exact hh.hasFDerivAt.comp a (hasFDerivAt_sub_const h)

section

variable {E : Type*} [PseudoMetricSpace E] [Zero E] [MeasurableSpace E] (μ : Measure E)

def shiftBallMeasure (r : ℝ) : Measure E :=
  (μ (closedBall 0 r))⁻¹ • μ.restrict (closedBall 0 r)

theorem shiftBallMeasure_absolutelyContinuous (r : ℝ) :
    shiftBallMeasure μ r ≪ μ.restrict (closedBall 0 r) :=
  Measure.smul_absolutelyContinuous

theorem isProbabilityMeasure_shiftBallMeasure [ProperSpace E] [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (shiftBallMeasure μ r) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (measure_closedBall_pos μ 0 hr).ne' measure_closedBall_lt_top.ne

end

variable {f g : ℝ → ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)} {δ r P ε : ℝ} {L : ℝ≥0}

theorem eventually_small_shiftRadius (hδ : 0 < δ) (C : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 δ ∧ C * r < ε := by
  have ht : Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝 (C * 0)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  rw [mul_zero] at ht
  exact Eventually.and (Ioo_mem_nhdsGT hδ) (ht.eventually (gt_mem_nhds hε))

end DelaunayDirect.TerminalRefinement
end

noncomputable section
namespace DelaunayDirect
open Real Set MeasureTheory
namespace ProfileMatch
def cornerValue (W : ℝ → ℝ → ℝ) (a b u v : ℝ) : ℝ :=
  sin a * (1 + W a u) + sin b * (1 - W b v)

def cornerDistance (a b u v : ℝ) : ℝ :=
  ‖((sin b * (1 - v) : ℝ) : ℂ) -
    ((sin a * (1 + u) : ℝ) : ℂ) * Complex.exp ((↑(b - a) : ℂ) * Complex.I)‖

def cornerRadicand (a b r s : ℝ) : ℝ :=
  let p := sin a * (1 - r)
  let q := sin b * (1 - s)
  p ^ 2 + q ^ 2 - 2 * p * q * cos (b - a)

theorem cornerRadicand_eq_sq (a b r s : ℝ) :
    cornerRadicand a b r s = cornerDistance a b (-r) s ^ 2 := by
  have h : Complex.normSq (Complex.exp ((b - a : ℝ) * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [cornerDistance, ← sub_eq_add_neg, Complex.sq_norm, Complex.normSq_sub,
    Complex.normSq_mul, h, Complex.normSq_ofReal, Complex.normSq_ofReal,
    Complex.re_ofReal_mul, Complex.conj_re, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, cornerRadicand]
  ring

theorem cornerDistance_eq_sqrt (a b r s : ℝ) :
    cornerDistance a b (-r) s = √(cornerRadicand a b r s) := by
  rw [cornerRadicand_eq_sq, Real.sqrt_sq (show 0 ≤ cornerDistance a b (-r) s from norm_nonneg _)]

end ProfileMatch
namespace SaturatedPrice
def Candidate (V : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  V ∈ Icc (1 : ℝ) 2 ∧
  LocallyLipschitzOn (Ioo 0 π ×ˢ Icc (-1) 1) (Function.uncurry w) ∧
  (∀ r ∈ Icc (-1 : ℝ) 1, AntitoneOn (fun a => w a r) (Ioo 0 π)) ∧
  ∀ a ∈ Ioo 0 π, w a (-1) = -1 ∧ w a 1 = 1 ∧
    ∀ r ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, |slope (w a) r s| ≤ V

def Differential (V : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1),
    DifferentiableAt ℝ (fun b => w b p.2) p.1 ∧ DifferentiableAt ℝ (w p.1) p.2 ∧
    0 ≤ V ^ 2 - deriv (w p.1) p.2 ^ 2 ∧
    1 - cos p.1 * w p.1 p.2 - sin p.1 * deriv (fun b => w b p.2) p.1 +
      cos p.1 * (p.2 - cos p.1) * deriv (w p.1) p.2 ≤
    sin p.1 * (1 - cos p.1 * p.2) * √(V ^ 2 - deriv (w p.1) p.2 ^ 2)

def Corner (V : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ a ∈ Ioo 0 π, ∀ b ∈ Ioo a π, b - sin b = a + sin a →
    ∀ r ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      sin a * (1 + w a (-r)) + sin b * (1 - w b s) ≤
        V * √(ProfileMatch.cornerRadicand a b r s)

def Passes (V : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  Candidate V w ∧ Differential V w ∧ Corner V w

theorem Passes.price_mem {V : ℝ} {w : ℝ → ℝ → ℝ} (hw : Passes V w) : V ∈ Icc (1 : ℝ) 2 :=
  hw.1.1

end SaturatedPrice
end DelaunayDirect
end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set
open scoped ComplexConjugate

def Z (a r : ℝ) : ℂ := (cos a : ℂ) + (sin a * r : ℝ) * Complex.I

def J (w : ℝ → ℝ → ℝ) (σ a r : ℝ) : ℝ := sin a * w a (σ * r) - a

def Δ (σ τ e b : ℝ) : ℝ := τ * sin b - σ * sin e

def markDistance (δ e b r s : ℝ) : ℝ :=
  ‖Z e r - Complex.exp (↑(-δ) * Complex.I) * Z b s‖

structure AdmissiblePair (σ τ e b : ℝ) : Prop where
  nonneg : 0 ≤ e
  lt : e < b
  le_pi : b ≤ π
  left_sign : |σ| = 1
  right_sign : |τ| = 1
  gap : |Δ σ τ e b| ≤ b - e

def PairComparison (V : ℝ) (w : ℝ → ℝ → ℝ) (σ τ e b : ℝ) : Prop :=
  ∀ r ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
    J w σ e r - J w τ b s ≤ V * markDistance (Δ σ τ e b) e b r s

def LocalComparison (V : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃σ τ e b : ℝ⦄, AdmissiblePair σ τ e b → PairComparison V w σ τ e b

variable {V σ τ a e b r s : ℝ} {w : ℝ → ℝ → ℝ}

@[simp] theorem J_zero (w : ℝ → ℝ → ℝ) (σ r : ℝ) : J w σ 0 r = 0 := by simp [J]
@[simp] theorem J_pi (w : ℝ → ℝ → ℝ) (σ r : ℝ) : J w σ π r = -π := by simp [J]

theorem pairComparison_zero_iff :
    PairComparison V w σ τ 0 b ↔ PairComparison V w τ τ 0 b := by
  simp only [PairComparison, J_zero, Δ, sin_zero, mul_zero]

theorem pairComparison_pi_iff :
    PairComparison V w σ τ e π ↔ PairComparison V w σ σ e π := by
  simp only [PairComparison, J_pi, Δ, sin_pi, mul_zero]

theorem conj_Z (a r : ℝ) : conj (Z a r) = Z a (-r) := by
  simp only [Z, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.ofReal_neg, neg_mul]

theorem Δ_neg (σ τ e b : ℝ) : Δ (-σ) (-τ) e b = -Δ σ τ e b := by
  simp only [Δ, neg_mul, neg_sub_neg, neg_sub]

theorem AdmissiblePair.neg (h : AdmissiblePair σ τ e b) : AdmissiblePair (-σ) (-τ) e b :=
  ⟨h.nonneg, h.lt, h.le_pi, (abs_neg σ).trans h.left_sign, (abs_neg τ).trans h.right_sign,
    by rw [Δ_neg, abs_neg]; exact h.gap⟩

theorem markDistance_neg (δ e b r s : ℝ) :
    markDistance (-δ) e b r s = markDistance δ e b (-r) (-s) := by
  unfold markDistance
  rw [← Complex.norm_conj, map_sub, map_mul, conj_Z, conj_Z, ← Complex.exp_conj, neg_neg,
    map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

theorem PairComparison.neg (h : PairComparison V w σ τ e b) :
    PairComparison V w (-σ) (-τ) e b := by
  have hn {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : -t ∈ Icc (-1 : ℝ) 1 :=
    ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  intro r hr s hs
  rw [Δ_neg, markDistance_neg]
  simpa only [J, mul_neg, neg_mul] using h (-r) (hn hr) (-s) (hn hs)

theorem AdmissiblePair.pos_pos (he : 0 ≤ e) (heb : e < b) (hb : b ≤ π) :
    AdmissiblePair 1 1 e b := by
  refine ⟨he, heb, hb, abs_one, abs_one, ?_⟩
  simpa only [Δ, one_mul, abs_of_nonneg (sub_nonneg.mpr heb.le)] using abs_sin_sub_sin_le b e

theorem Δ_neg_pos (e b : ℝ) : Δ (-1) 1 e b = sin e + sin b := by
  rw [Δ, one_mul, neg_one_mul, sub_neg_eq_add, add_comm]

theorem admissiblePair_neg_pos_iff (he : 0 ≤ e) (heb : e < b) (hb : b ≤ π) :
    AdmissiblePair (-1) 1 e b ↔ sin e + sin b ≤ b - e := by
  have hp := add_nonneg (sin_nonneg_of_mem_Icc ⟨he, heb.le.trans hb⟩)
    (sin_nonneg_of_mem_Icc ⟨he.trans heb.le, hb⟩)
  have h : |Δ (-1) 1 e b| = sin e + sin b := by rw [Δ_neg_pos, abs_of_nonneg hp]
  exact ⟨fun p => h ▸ p.gap, fun hg =>
    ⟨he, heb, hb, (abs_neg _).trans abs_one, abs_one, h.trans_le hg⟩⟩

theorem localComparison_iff_signs :
    LocalComparison V w ↔
      (∀ ⦃e b : ℝ⦄, 0 ≤ e → e < b → b ≤ π → PairComparison V w 1 1 e b) ∧
      (∀ ⦃e b : ℝ⦄, 0 < e → e < b → b < π → sin e + sin b ≤ b - e →
        PairComparison V w (-1) 1 e b) := by
  constructor
  · intro h
    exact ⟨fun _ _ he heb hb => h (.pos_pos he heb hb),
      fun _ _ he heb hb hg => h ((admissiblePair_neg_pos_iff he.le heb hb.le).mpr hg)⟩
  rintro ⟨hpp, hmp⟩
  have aux {σ e b : ℝ} (h : AdmissiblePair σ 1 e b) : PairComparison V w σ 1 e b := by
    have hp := hpp h.nonneg h.lt h.le_pi
    rcases (abs_eq zero_le_one).mp h.left_sign with rfl | rfl
    · exact hp
    rcases h.nonneg.eq_or_lt with he | he
    · subst e
      exact pairComparison_zero_iff.mpr hp
    rcases h.le_pi.eq_or_lt with hb | hb
    · subst b
      exact pairComparison_pi_iff.mpr hp.neg
    exact hmp he h.lt hb ((admissiblePair_neg_pos_iff he.le h.lt hb.le).mp h)
  intro σ τ e b h
  rcases (abs_eq zero_le_one).mp h.right_sign with rfl | rfl
  · exact aux h
  have hn := h.neg
  rw [neg_neg] at hn
  simpa only [neg_neg] using (aux hn).neg

theorem markDistance_self (a r s : ℝ) :
    markDistance 0 a a r s = |sin a| * |r - s| := by
  have h : Z a r - Z a s = ((sin a * (r - s) : ℝ) : ℂ) * Complex.I := by
    rw [Z, Z, add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub, ← mul_sub]
  rw [markDistance, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]

theorem Candidate.abs_sub_le (hw : Candidate V w) (ha : a ∈ Ioo 0 π)
    (hr : r ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    |w a r - w a s| ≤ V * |r - s| := by
  have h := mul_le_mul_of_nonneg_left ((hw.2.2.2 a ha).2.2 s hs r hr) (abs_nonneg (r - s))
  rw [← abs_mul, ← smul_eq_mul, sub_smul_slope, vsub_eq_sub, mul_comm _ V] at h
  exact h

theorem Z_eq_exp_sub (a r : ℝ) :
    Z a r = Complex.exp (a * Complex.I) - (sin a * (1 - r) : ℝ) * Complex.I := by
  rw [Z, Complex.exp_ofReal_mul_I, mul_sub, mul_one, Complex.ofReal_sub]
  ring

theorem markDistance_rotate (δ e b r s : ℝ) :
    markDistance δ e b r s = ‖Complex.exp (δ * Complex.I) * Z e r - Z b s‖ := by
  have h : Complex.exp (δ * Complex.I) * Complex.exp (↑(-δ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_neg_cancel,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  calc
    _ = ‖Complex.exp (δ * Complex.I) *
        (Z e r - Complex.exp (↑(-δ) * Complex.I) * Z b s)‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, markDistance]
    _ = _ := by rw [mul_sub, ← mul_assoc, h, one_mul]

theorem rotated_sub_eq (e b r s : ℝ) :
    Complex.exp (↑(b - e) * Complex.I) * Z e r - Z b s =
      (((sin b * (1 - s) : ℝ) : ℂ) -
        (sin e * (1 - r) : ℝ) * Complex.exp (↑(b - e) * Complex.I)) * Complex.I := by
  rw [Z_eq_exp_sub, Z_eq_exp_sub, mul_sub, ← Complex.exp_add, ← add_mul,
    ← Complex.ofReal_add, sub_add_cancel]
  ring

theorem markDistance_span (e b r s : ℝ) :
    markDistance (b - e) e b r s = ProfileMatch.cornerDistance e b (-r) s := by
  rw [markDistance_rotate, rotated_sub_eq, norm_mul, Complex.norm_I, mul_one,
    ProfileMatch.cornerDistance, ← sub_eq_add_neg]

theorem Δ_match (hm : b - sin b = e + sin e) : Δ (-1) 1 e b = b - e := by
  rw [Δ_neg_pos]
  linarith only [hm]

theorem AdmissiblePair.matched (he : e ∈ Ioo 0 π) (hb : b ∈ Ioo e π)
    (hm : b - sin b = e + sin e) : AdmissiblePair (-1) 1 e b := by
  apply (admissiblePair_neg_pos_iff he.1.le hb.1 hb.2.le).mpr
  exact ((Δ_neg_pos e b).symm.trans (Δ_match hm)).le

theorem J_sub_J_match (w : ℝ → ℝ → ℝ) (hm : b - sin b = e + sin e) (r s : ℝ) :
    J w (-1) e r - J w 1 b s = ProfileMatch.cornerValue w e b (-r) s := by
  rw [J, J, neg_one_mul, one_mul, ProfileMatch.cornerValue]
  linarith only [hm]

theorem markDistance_match (hm : b - sin b = e + sin e) (r s : ℝ) :
    markDistance (Δ (-1) 1 e b) e b r s = √(ProfileMatch.cornerRadicand e b r s) := by
  rw [Δ_match hm, markDistance_span, ProfileMatch.cornerDistance_eq_sqrt]

theorem pairComparison_match_iff (hm : b - sin b = e + sin e) :
    PairComparison V w (-1) 1 e b ↔
      ∀ r ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
        sin e * (1 + w e (-r)) + sin b * (1 - w b s) ≤
          V * √(ProfileMatch.cornerRadicand e b r s) := by
  simp only [PairComparison, J_sub_J_match w hm, ProfileMatch.cornerValue, markDistance_match hm]

theorem Corner.matched (h : Corner V w) (he : e ∈ Ioo 0 π) (hb : b ∈ Ioo e π)
    (hm : b - sin b = e + sin e) : PairComparison V w (-1) 1 e b :=
  (pairComparison_match_iff hm).mpr (h e he b hb hm)

theorem LocalComparison.corner (h : LocalComparison V w) : Corner V w :=
  fun _ he _ hb hm => (pairComparison_match_iff hm).mp (h (.matched he hb hm))

theorem localComparison_iff_corner :
    LocalComparison V w ↔
      Corner V w ∧
      (∀ ⦃e b : ℝ⦄, 0 ≤ e → e < b → b ≤ π → PairComparison V w 1 1 e b) ∧
      (∀ ⦃e b : ℝ⦄, 0 < e → e < b → b < π → sin e + sin b < b - e →
        PairComparison V w (-1) 1 e b) := by
  constructor
  · intro h
    obtain ⟨hp, hn⟩ := localComparison_iff_signs.mp h
    exact ⟨h.corner, hp, fun _ _ he heb hb hg => hn he heb hb hg.le⟩
  rintro ⟨hc, hp, hn⟩
  refine localComparison_iff_signs.mpr ⟨hp, ?_⟩
  intro e b he heb hb hg
  rcases hg.lt_or_eq with h | h
  · exact hn he heb hb h
  · exact hc.matched ⟨he, heb.trans hb⟩ ⟨heb, hb⟩ (by linarith only [h])

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set MeasureTheory

variable {V B u Y a r : ℝ} {w : ℝ → ℝ → ℝ}

theorem Candidate.lipschitzOnWith_position (hw : Candidate V w) (ha : a ∈ Ioo 0 π) :
    LipschitzOnWith V.toNNReal (w a) (Icc (-1) 1) := by
  apply LipschitzOnWith.of_dist_le'
  intro r hr s hs
  simpa only [Real.dist_eq] using hw.abs_sub_le ha hr hs

theorem Candidate.abs_deriv_position_le (hw : Candidate V w) (ha : a ∈ Ioo 0 π)
    (hr : r ∈ Ioo (-1 : ℝ) 1) : |deriv (w a) r| ≤ V := by
  have h := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hr.1 hr.2)
    (hw.lipschitzOnWith_position ha)
  simpa only [Real.norm_eq_abs, Real.coe_toNNReal V (zero_le_one.trans hw.1.1)] using h

theorem Candidate.position_radicand_nonneg (hw : Candidate V w) (ha : a ∈ Ioo 0 π)
    (hr : r ∈ Ioo (-1 : ℝ) 1) : 0 ≤ V ^ 2 - deriv (w a) r ^ 2 :=
  sub_nonneg.mpr (sq_le_sq.mpr ((hw.abs_deriv_position_le ha hr).trans (le_abs_self V)))

def normalSpeed (a r : ℝ) : ℝ := sin a * (1 - cos a * r)

theorem normalSpeed_pos (ha : a ∈ Ioo 0 π) (hr : r ∈ Ioo (-1 : ℝ) 1) :
    0 < normalSpeed a r := by
  refine mul_pos (sin_pos_of_pos_of_lt_pi ha.1 ha.2) (sub_pos.mpr ?_)
  apply (le_abs_self _).trans_lt
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg r) (abs_cos_le_one a)).trans_lt (abs_lt.mpr hr)

theorem mul_sqrt_le_direction (hu : |u| ≤ V) (B t : ℝ) :
    B * √(V ^ 2 - u ^ 2) ≤ t * u + V * √(B ^ 2 + t ^ 2) := by
  have hV := (abs_nonneg u).trans hu
  have hs := sub_nonneg.mpr (sq_le_sq.mpr (hu.trans (le_abs_self V)))
  rw [← sub_le_iff_le_add']
  calc
    _ ≤ √((B ^ 2 + t ^ 2) * (√(V ^ 2 - u ^ 2) ^ 2 + u ^ 2)) := by
      apply le_sqrt_of_sq_le
      rw [sq_add_sq_mul_sq_add_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by
      rw [sq_sqrt hs, sub_add_cancel, sqrt_mul' _ (sq_nonneg V), sqrt_sq hV, mul_comm]

private theorem scale_direction (h : ∀ t : ℝ, Y ≤ t * u + V * √(B ^ 2 + t ^ 2))
    {d : ℝ} (hd : 0 < d) (s : ℝ) :
    d * Y ≤ s * u + V * √((d * B) ^ 2 + s ^ 2) := by
  have he : (d * B) ^ 2 + s ^ 2 = d ^ 2 * (B ^ 2 + (s / d) ^ 2) := by
    rw [mul_add, ← mul_pow, ← mul_pow, mul_div_cancel₀ _ hd.ne']
  rw [he, sqrt_mul (sq_nonneg _), sqrt_sq hd.le]
  have ht := mul_le_mul_of_nonneg_left (h (s / d)) hd.le
  rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ hd.ne', mul_left_comm d V] at ht

theorem le_mul_sqrt_iff_forall (hB : 0 < B) (hu : |u| ≤ V) :
    Y ≤ B * √(V ^ 2 - u ^ 2) ↔ ∀ t : ℝ, Y ≤ t * u + V * √(B ^ 2 + t ^ 2) := by
  refine ⟨fun h t => h.trans (mul_sqrt_le_direction hu B t), ?_⟩
  intro h
  rcases le_or_gt Y 0 with hY | hY
  · exact hY.trans (mul_nonneg hB.le (sqrt_nonneg _))
  let y := Y / B
  have hy : 0 < y := div_pos hY hB
  have he : y / B * Y = y ^ 2 := by
    rw [div_mul_eq_mul_div, mul_div_assoc, sq]
  have ht := scale_direction h (div_pos hy hB) (-u)
  rw [he, div_mul_cancel₀ _ hB.ne', neg_mul, ← sq, neg_sq, neg_add_eq_sub,
    le_sub_iff_add_le] at ht
  have hs := add_pos_of_pos_of_nonneg (sq_pos_of_pos hy) (sq_nonneg u)
  have hn : √(y ^ 2 + u ^ 2) ≤ V := by
    apply (mul_le_mul_iff_left₀ (sqrt_pos.mpr hs)).mp
    rwa [mul_self_sqrt hs.le]
  rw [mul_comm, ← div_le_iff₀ hB]
  exact le_sqrt_of_sq_le (le_sub_iff_add_le.mpr ((sqrt_le_left ((abs_nonneg u).trans hu)).mp hn))

theorem le_mul_sqrt_iff_forall_shift (hB : 0 < B) (hu : |u| ≤ V) (k : ℝ) :
    Y ≤ B * √(V ^ 2 - u ^ 2) ↔
      ∀ ν : ℝ, Y ≤ (ν - k) * u + V * √(B ^ 2 + (ν - k) ^ 2) := by
  rw [le_mul_sqrt_iff_forall hB hu]
  exact ⟨fun h ν => h (ν - k), fun h t => by simpa only [add_sub_cancel_right] using h (t + k)⟩

def markSpeed (a r ν : ℝ) : ℝ := √(normalSpeed a r ^ 2 + (ν - cos a ^ 2) ^ 2)

def JRate (w : ℝ → ℝ → ℝ) (a r ν : ℝ) : ℝ :=
  cos a * (w a r - r * deriv (w a) r) + sin a * deriv (fun b => w b r) a - 1 +
    ν * deriv (w a) r

theorem JRate_eq (w : ℝ → ℝ → ℝ) (a r ν : ℝ) :
    JRate w a r ν = (ν - cos a ^ 2) * deriv (w a) r -
      (1 - cos a * w a r - sin a * deriv (fun b => w b r) a +
        cos a * (r - cos a) * deriv (w a) r) := by
  unfold JRate
  ring

theorem Candidate.differential_iff_directions_at (hw : Candidate V w) (ha : a ∈ Ioo 0 π)
    (hr : r ∈ Ioo (-1 : ℝ) 1) :
    1 - cos a * w a r - sin a * deriv (fun b => w b r) a +
        cos a * (r - cos a) * deriv (w a) r ≤
      normalSpeed a r * √(V ^ 2 - deriv (w a) r ^ 2) ↔
    ∀ ν : ℝ, 0 ≤ JRate w a r ν + V * markSpeed a r ν := by
  rw [le_mul_sqrt_iff_forall_shift (normalSpeed_pos ha hr) (hw.abs_deriv_position_le ha hr)
    (cos a ^ 2)]
  apply forall_congr'
  intro ν
  rw [JRate_eq, sub_add_eq_add_sub _ _ (V * markSpeed a r ν), sub_nonneg, markSpeed]

def DirectionalTests (V : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1),
    DifferentiableAt ℝ (fun b => w b p.2) p.1 ∧ DifferentiableAt ℝ (w p.1) p.2 ∧
    ∀ ν : ℝ, 0 ≤ JRate w p.1 p.2 ν + V * markSpeed p.1 p.2 ν

theorem Candidate.differential_iff_directionalTests (hw : Candidate V w) :
    Differential V w ↔ DirectionalTests V w := by
  apply Filter.eventually_congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  rw [and_iff_right (hw.position_radicand_nonneg hp.1 hp.2)]
  exact and_congr_right' (and_congr_right' (hw.differential_iff_directions_at hp.1 hp.2))

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set MeasureTheory Filter
open scoped Topology

variable {V a r ν : ℝ} {z : ℝ → ℝ} {w : ℝ → ℝ → ℝ}

def rotatedMark (e a z : ℝ) : ℂ :=
  Complex.exp (↑(-(sin a - sin e)) * Complex.I) * ((cos a : ℂ) + z * Complex.I)

def markVelocity (e a r ν : ℝ) : ℂ :=
  Complex.exp (↑(-(sin a - sin e)) * Complex.I) *
    (↑(-normalSpeed a r) + ↑(ν - cos a ^ 2) * Complex.I)

theorem rotatedMark_eq (e a r : ℝ) :
    rotatedMark e a (sin a * r) = Complex.exp (↑(-Δ 1 1 e a) * Complex.I) * Z a r := by
  simp only [rotatedMark, Δ, one_mul, Z]

@[simp] theorem rotatedMark_start (a r : ℝ) : rotatedMark a a (sin a * r) = Z a r := by
  simp [rotatedMark, Z]

theorem markDistance_pos_pos (e b r s : ℝ) :
    markDistance (Δ 1 1 e b) e b r s =
      ‖rotatedMark e e (sin e * r) - rotatedMark e b (sin b * s)‖ := by
  rw [rotatedMark_start, rotatedMark_eq, markDistance]

theorem hasDerivAt_rotatedMark (e : ℝ) (hz : HasDerivAt z ν a) (hr : z a = sin a * r) :
    HasDerivAt (fun b => rotatedMark e b (z b)) (markVelocity e a r ν) a := by
  have hφ := (((Real.hasDerivAt_sin a).sub_const (sin e)).neg.ofReal_comp.mul_const
    Complex.I).cexp
  have hZ := (Real.hasDerivAt_cos a).ofReal_comp.fun_add (hz.ofReal_comp.mul_const Complex.I)
  refine (hφ.fun_mul hZ).congr_deriv ?_
  simp only [Pi.neg_apply, hr, markVelocity, normalSpeed, mul_assoc, ← mul_add]
  congr 1
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

theorem norm_markVelocity (e a r ν : ℝ) : ‖markVelocity e a r ν‖ = markSpeed a r ν := by
  rw [markVelocity, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_def,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, markSpeed]
  congr 1
  ring

theorem hasDerivAt_partials (hd : DifferentiableAt ℝ (Function.uncurry w) (a, r)) :
    HasDerivAt (fun b => w b r) (fderiv ℝ (Function.uncurry w) (a, r) (1, 0)) a ∧
    HasDerivAt (w a) (fderiv ℝ (Function.uncurry w) (a, r) (0, 1)) r :=
  ⟨hd.hasFDerivAt.comp_hasDerivAt_of_eq a
    ((hasDerivAt_id' a).prodMk (hasDerivAt_const a r)) rfl,
   hd.hasFDerivAt.comp_hasDerivAt_of_eq r
    ((hasDerivAt_const r a).prodMk (hasDerivAt_id' r)) rfl⟩

theorem fderiv_uncurry_apply (hd : DifferentiableAt ℝ (Function.uncurry w) (a, r)) (u v : ℝ) :
    fderiv ℝ (Function.uncurry w) (a, r) (u, v) =
      u * deriv (fun b => w b r) a + v * deriv (w a) r := by
  obtain ⟨ha, hr⟩ := hasDerivAt_partials hd
  have h : (u, v) = u • ((1, 0) : ℝ × ℝ) + v • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha.deriv, hr.deriv]

theorem hasDerivAt_transversePosition (ha : a ∈ Ioo 0 π) (hz : HasDerivAt z ν a)
    (hr : z a = sin a * r) :
    HasDerivAt (fun b => z b / sin b) ((ν - cos a * r) / sin a) a := by
  have hn := (sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
  refine (hz.fun_div (Real.hasDerivAt_sin a) hn).congr_deriv ?_
  rw [hr]
  field_simp

theorem hasDerivAt_J (ha : a ∈ Ioo 0 π) (hz : HasDerivAt z ν a) (hr : z a = sin a * r)
    (hd : DifferentiableAt ℝ (Function.uncurry w) (a, r)) :
    HasDerivAt (fun b => J w 1 b (z b / sin b)) (JRate w a r ν) a := by
  have hn := (sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
  have he : z a / sin a = r := by rw [hr, mul_div_cancel_left₀ _ hn]
  have hw : HasDerivAt (fun b => w b (z b / sin b))
      (fderiv ℝ (Function.uncurry w) (a, r) (1, (ν - cos a * r) / sin a)) a :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq a
      ((hasDerivAt_id' a).prodMk (hasDerivAt_transversePosition ha hz hr)) (Prod.ext rfl he.symm)
  simp only [J, one_mul]
  refine (((Real.hasDerivAt_sin a).fun_mul hw).fun_sub (hasDerivAt_id' a)).congr_deriv ?_
  rw [he, fderiv_uncurry_apply hd, JRate]
  field_simp
  ring

private theorem rate_nonneg_of_increments {X : ℝ → ℂ} {F : ℝ → ℝ} {X' : ℂ} {F' : ℝ}
    (hX : HasDerivAt X X' a) (hF : HasDerivAt F F' a)
    (h : ∀ᶠ b in 𝓝[>] a, F a - F b ≤ V * ‖X a - X b‖) :
    0 ≤ F' + V * ‖X'‖ := by
  have hx := (hasDerivAt_iff_tendsto_slope_left_right.mp hX).2.norm
  have hf := (hasDerivAt_iff_tendsto_slope_left_right.mp hF).2
  apply ge_of_tendsto (hf.add (hx.const_mul V))
  filter_upwards [h, self_mem_nhdsWithin] with b hb hab
  have hp : 0 < (b - a)⁻¹ := inv_pos.mpr (sub_pos.mpr hab)
  rw [slope_def_module, slope_def_module, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hp, mul_left_comm V, ← mul_add]
  apply mul_nonneg hp.le
  rwa [norm_sub_rev, ← neg_le_iff_add_nonneg', neg_sub]

theorem direction_of_pairComparison (ha : a ∈ Ioo 0 π) (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hd : DifferentiableAt ℝ (Function.uncurry w) (a, r))
    (hc : ∀ᶠ b in 𝓝[>] a, PairComparison V w 1 1 a b) (ν : ℝ) :
    0 ≤ JRate w a r ν + V * markSpeed a r ν := by
  let z := fun b : ℝ => sin a * r + (b - a) * ν
  have he : z a = sin a * r := by simp [z]
  have hz : HasDerivAt z ν a := by
    simpa only [one_mul] using
      (((hasDerivAt_id' a).sub_const a).mul_const ν).const_add (sin a * r)
  have hp : z a / sin a = r := by
    rw [he, mul_div_cancel_left₀ _ (sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne']
  have hs : ∀ᶠ b in 𝓝 a, z b / sin b ∈ Ioo (-1 : ℝ) 1 :=
    (hasDerivAt_transversePosition ha hz he).continuousAt.eventually
      (isOpen_Ioo.eventually_mem (by simpa only [hp] using hr))
  rw [← norm_markVelocity a]
  refine rate_nonneg_of_increments (hasDerivAt_rotatedMark a hz he) (hasDerivAt_J ha hz he hd) ?_
  filter_upwards [hc, hs.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT ha.2] with b hb hs' hba
  have hn := (sin_pos_of_pos_of_lt_pi (ha.1.trans hba.1) hba.2).ne'
  have h := hb r (Ioo_subset_Icc_self hr) _ (Ioo_subset_Icc_self hs')
  rw [markDistance_pos_pos, mul_div_cancel₀ _ hn] at h
  rwa [hp, he]

theorem Candidate.ae_differentiableAt (hw : Candidate V w) :
    ∀ᵐ p ∂volume.restrict (Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1),
      DifferentiableAt ℝ (Function.uncurry w) p := by
  let U := Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1
  have ho : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hl : LocallyLipschitzOn U (Function.uncurry w) :=
    hw.2.1.mono (prod_mono_right Ioo_subset_Icc_self)
  choose! L t ht hL using fun p hp => hl (x := p) hp
  have hn (p) (hp : p ∈ U) : interior (t p) ∈ 𝓝[U] p := by
    rw [ho.nhdsWithin_eq hp, interior_mem_nhds, ← ho.nhdsWithin_eq hp]
    exact ht p hp
  obtain ⟨s, hs, hcount, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin hn
  rw [Measure.volume_eq_prod ℝ ℝ]
  apply ae_restrict_of_ae_restrict_of_subset hcover
  rw [ae_restrict_biUnion_iff _ hcount]
  intro p hp
  rw [ae_restrict_iff' isOpen_interior.measurableSet]
  filter_upwards [(hL p (hs hp)).ae_differentiableWithinAt_of_mem] with q hq hmem
  exact (hq (interior_subset hmem)).differentiableAt (mem_interior_iff_mem_nhds.mp hmem)

theorem Candidate.directionalTests_of_pos_pos (hw : Candidate V w)
    (hc : ∀ ⦃e b : ℝ⦄, 0 < e → e < b → b < π → PairComparison V w 1 1 e b) :
    DirectionalTests V w := by
  filter_upwards [hw.ae_differentiableAt,
    ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hd hp
  obtain ⟨ha, hr⟩ := hasDerivAt_partials hd
  refine ⟨ha.differentiableAt, hr.differentiableAt, direction_of_pairComparison hp.1 hp.2 hd ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hp.1.2] with b hb
  exact hc hp.1.1 hb.1 hb.2

theorem Candidate.differential_of_pos_pos (hw : Candidate V w)
    (hc : ∀ ⦃e b : ℝ⦄, 0 < e → e < b → b < π → PairComparison V w 1 1 e b) :
    Differential V w :=
  hw.differential_iff_directionalTests.mpr (hw.directionalTests_of_pos_pos hc)

theorem LocalComparison.differential (h : LocalComparison V w) (hw : Candidate V w) :
    Differential V w :=
  hw.differential_of_pos_pos fun _ _ he heb hb => h (.pos_pos he.le heb hb.le)

theorem LocalComparison.passes (h : LocalComparison V w) (hw : Candidate V w) :
    Passes V w :=
  ⟨hw, h.differential hw, h.corner⟩

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set AffineMap

variable {φ ψ θ e a b r s v : ℝ} {Y : ℂ}

def chordMark (φ a r : ℝ) : ℂ := Complex.exp (↑(-φ) * Complex.I) * Z a r

def chordHeight (φ a : ℝ) (Y : ℂ) : ℝ :=
  (Complex.exp (φ * Complex.I) * Y).re - cos a

def chordPosition (φ a : ℝ) (Y : ℂ) : ℝ :=
  (Complex.exp (φ * Complex.I) * Y).im / sin a

@[simp] theorem Z_re (a r : ℝ) : (Z a r).re = cos a := by
  rw [Z, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

@[simp] theorem Z_im (a r : ℝ) : (Z a r).im = sin a * r := by
  rw [Z, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]

@[simp] theorem chordMark_zero (a r : ℝ) : chordMark 0 a r = Z a r := by
  simp [chordMark]

theorem chordMark_eq_rotatedMark (e a r : ℝ) :
    chordMark (sin a - sin e) a r = rotatedMark e a (sin a * r) := rfl

theorem exp_mul_chordMark (ψ φ a r : ℝ) :
    Complex.exp (ψ * Complex.I) * chordMark φ a r =
      Complex.exp (↑(ψ - φ) * Complex.I) * Z a r := by
  rw [chordMark, ← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    ← sub_eq_add_neg]

@[simp] theorem exp_mul_chordMark_self (φ a r : ℝ) :
    Complex.exp (φ * Complex.I) * chordMark φ a r = Z a r := by
  simp [exp_mul_chordMark]

@[simp] theorem chordHeight_chordMark (φ a r : ℝ) :
    chordHeight φ a (chordMark φ a r) = 0 := by
  rw [chordHeight, exp_mul_chordMark_self, Z_re, sub_self]

theorem chordMark_chordPosition (ha : a ∈ Ioo 0 π) (h : chordHeight φ a Y = 0) :
    chordMark φ a (chordPosition φ a Y) = Y := by
  apply mul_left_cancel₀ (Complex.exp_ne_zero (φ * Complex.I))
  rw [exp_mul_chordMark_self]
  apply Complex.ext
  · rw [Z_re]
    exact (sub_eq_zero.mp h).symm
  · rw [Z_im, chordPosition, mul_div_cancel₀ _ (sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne']

theorem norm_chordMark_sq (φ a r : ℝ) :
    ‖chordMark φ a r‖ ^ 2 = cos a ^ 2 + sin a ^ 2 * r ^ 2 := by
  rw [chordMark, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm,
    Complex.normSq_apply, Z_re, Z_im, ← sq, ← sq, mul_pow]

theorem norm_chordMark_lt_one_iff (ha : a ∈ Ioo 0 π) :
    ‖chordMark φ a r‖ < 1 ↔ r ∈ Ioo (-1 : ℝ) 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_chordMark_sq, ← lt_sub_iff_add_lt',
    ← sin_sq, mul_lt_iff_lt_one_right (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi ha.1 ha.2)),
    sq_lt_one_iff_abs_lt_one, abs_lt, mem_Ioo]

theorem chordPosition_mem (ha : a ∈ Ioo 0 π) (h : chordHeight φ a Y = 0) (hY : ‖Y‖ < 1) :
    chordPosition φ a Y ∈ Ioo (-1 : ℝ) 1 := by
  rw [← norm_chordMark_lt_one_iff (φ := φ) ha, chordMark_chordPosition ha h]
  exact hY

theorem chordHeight_at_mark (ψ b φ e r : ℝ) :
    chordHeight ψ b (chordMark φ e r) =
      cos (ψ - φ) * cos e - sin (ψ - φ) * (sin e * r) - cos b := by
  rw [chordHeight, exp_mul_chordMark, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Z_re, Z_im]

private theorem sinc_pos {x : ℝ} (h : |x| < π) : 0 < sinc x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [← sinc_neg, sinc_of_ne_zero (neg_pos.mpr hx).ne']
    exact div_pos (sin_pos_of_pos_of_lt_pi (neg_pos.mpr hx) ((neg_le_abs _).trans_lt h)) (neg_pos.mpr hx)
  · simp [hx]
  rw [sinc_of_ne_zero hx.ne']
  exact div_pos (sin_pos_of_pos_of_lt_pi hx ((le_abs_self _).trans_lt h)) hx

private theorem height_split (hd : |ψ - φ| < π) (e b r : ℝ) :
    chordHeight ψ b (chordMark φ e r) = cos (e + |ψ - φ|) - cos b +
      sin e * sinc (ψ - φ) * (|ψ - φ| - (ψ - φ) * r) := by
  have h : sin (ψ - φ) = sinc (ψ - φ) * (ψ - φ) := by
    by_cases hz : ψ - φ = 0
    · simp [hz]
    rw [sinc_of_ne_zero hz, div_mul_cancel₀ _ hz]
  rw [chordHeight_at_mark, cos_add, cos_abs, ← abs_sin_eq_sin_abs_of_abs_le_pi hd.le,
    h, abs_mul, abs_of_pos (sinc_pos hd)]
  ring

theorem chordHeight_earlier (he : 0 < e) (hb : b < π) (hg : |ψ - φ| ≤ b - e)
    (hr : r ∈ Icc (-1 : ℝ) 1) :
    0 ≤ chordHeight ψ b (chordMark φ e r) ∧
      (chordHeight ψ b (chordMark φ e r) = 0 ↔ (ψ - φ) * r = b - e) := by
  have hd := hg.trans_lt ((sub_lt_self _ he).trans hb)
  have h₀ := add_nonneg he.le (abs_nonneg (ψ - φ))
  have h₁ := le_sub_iff_add_le'.mp hg
  have hc := sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi h₀ hb.le h₁)
  have hep := (sub_nonneg.mp ((abs_nonneg _).trans hg)).trans_lt hb
  have hp := mul_pos (sin_pos_of_pos_of_lt_pi he hep) (sinc_pos hd)
  have hu : (ψ - φ) * r ≤ |ψ - φ| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hr)
  have ht := mul_nonneg hp.le (sub_nonneg.mpr hu)
  rw [height_split hd]
  refine ⟨add_nonneg hc ht, ?_⟩
  rw [add_eq_zero_iff_of_nonneg hc ht, sub_eq_zero,
    injOn_cos.eq_iff ⟨h₀, h₁.trans hb.le⟩ ⟨h₀.trans h₁, hb.le⟩,
    mul_eq_zero, or_iff_right hp.ne', sub_eq_zero]
  constructor
  · rintro ⟨h₁', h₂'⟩
    linarith only [h₁', h₂']
  intro h
  constructor <;> linarith only [h, hu, hg]

theorem chordHeight_supplement (ψ φ e b s : ℝ) :
    chordHeight ψ (π - e) (chordMark φ (π - b) s) = -chordHeight φ e (chordMark ψ b s) := by
  rw [chordHeight_at_mark, chordHeight_at_mark, cos_pi_sub, cos_pi_sub, sin_pi_sub,
    ← neg_sub ψ φ, cos_neg, sin_neg]
  ring

theorem chordHeight_later (he : 0 < e) (hb : b < π) (hg : |ψ - φ| ≤ b - e)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    chordHeight φ e (chordMark ψ b s) ≤ 0 ∧
      (chordHeight φ e (chordMark ψ b s) = 0 ↔ (ψ - φ) * s = b - e) := by
  have hg' : |ψ - φ| ≤ (π - e) - (π - b) := by rwa [sub_sub_sub_cancel_left]
  simpa only [chordHeight_supplement, sub_sub_sub_cancel_left, neg_nonneg, neg_eq_zero] using
    chordHeight_earlier (sub_pos.mpr hb) (sub_lt_self π he) hg' hs

private theorem rotation_mul_lt (heb : e < b) (hg : |ψ - φ| ≤ b - e)
    (hr : r ∈ Ioo (-1 : ℝ) 1) : (ψ - φ) * r < b - e := by
  apply (le_abs_self _).trans_lt
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hg (abs_nonneg _)).trans_lt
    (mul_lt_of_lt_one_right (sub_pos.mpr heb) (abs_lt.mpr hr))

theorem chordHeight_earlier_pos (he : 0 < e) (heb : e < b) (hb : b < π)
    (hg : |ψ - φ| ≤ b - e) (hr : r ∈ Ioo (-1 : ℝ) 1) :
    0 < chordHeight ψ b (chordMark φ e r) := by
  obtain ⟨h, hzero⟩ := chordHeight_earlier he hb hg (Ioo_subset_Icc_self hr)
  exact h.lt_of_ne fun hz => (rotation_mul_lt heb hg hr).ne (hzero.mp hz.symm)

theorem chordHeight_later_neg (he : 0 < e) (heb : e < b) (hb : b < π)
    (hg : |ψ - φ| ≤ b - e) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    chordHeight φ e (chordMark ψ b s) < 0 := by
  obtain ⟨h, hzero⟩ := chordHeight_later he hb hg (Ioo_subset_Icc_self hs)
  exact h.lt_of_ne fun hz => (rotation_mul_lt heb hg hs).ne (hzero.mp hz)

theorem chordHeight_lineMap (θ a : ℝ) (X Y : ℂ) (v : ℝ) :
    chordHeight θ a (lineMap X Y v) =
      (1 - v) * chordHeight θ a X + v * chordHeight θ a Y := by
  simp only [chordHeight, lineMap_apply_module, mul_add, Algebra.mul_smul_comm,
    Complex.add_re, Complex.smul_re, smul_eq_mul]
  ring

theorem norm_lineMap_chordMark_lt_one (he : e ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π)
    (hr : r ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ) (hv : v ∈ Icc 0 1) :
    ‖lineMap (chordMark φ e r) (chordMark ψ b s) v‖ < 1 := by
  rw [← mem_ball_zero_iff]
  exact (convex_ball _ _).lineMap_mem
    (mem_ball_zero_iff.mpr ((norm_chordMark_lt_one_iff he).mpr hr))
    (mem_ball_zero_iff.mpr ((norm_chordMark_lt_one_iff hb).mpr hs)) hv

theorem exists_middle_chordMark (he : 0 < e) (hea : e < a) (hab : a < b) (hb : b < π)
    (h₁ : |θ - φ| ≤ a - e) (h₂ : |ψ - θ| ≤ b - a)
    (hr : r ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ∃ t ∈ Ioo (-1 : ℝ) 1,
      chordMark θ a t ∈ openSegment ℝ (chordMark φ e r) (chordMark ψ b s) := by
  let X := chordMark φ e r
  let Y := chordMark ψ b s
  have ha : a ∈ Ioo 0 π := ⟨he.trans hea, hab.trans hb⟩
  have hc : Continuous (fun v : ℝ => chordHeight θ a (lineMap X Y v)) := by
    simp_rw [chordHeight_lineMap]
    exact ((continuous_const.sub continuous_id').mul continuous_const).add
      (continuous_id'.mul continuous_const)
  have h : (0 : ℝ) ∈ Ioo (chordHeight θ a (lineMap X Y (1 : ℝ)))
      (chordHeight θ a (lineMap X Y (0 : ℝ))) := by
    rw [lineMap_apply_one, lineMap_apply_zero]
    exact ⟨chordHeight_later_neg ha.1 hab hb h₂ hs, chordHeight_earlier_pos he hea ha.2 h₁ hr⟩
  obtain ⟨v, hv, hz⟩ := intermediate_value_Ioo' zero_le_one hc.continuousOn h
  have hn := norm_lineMap_chordMark_lt_one ⟨he, hea.trans ha.2⟩ ⟨ha.1.trans hab, hb⟩
    hr hs φ ψ (Ioo_subset_Icc_self hv)
  refine ⟨chordPosition θ a (lineMap X Y v), chordPosition_mem ha hz hn, ?_⟩
  rw [chordMark_chordPosition ha hz]
  exact lineMap_mem_openSegment ℝ X Y hv

structure EqualSignSegment (e b : ℝ) where
  r : ℝ
  s : ℝ
  pos : 0 < e
  lt : e < b
  lt_pi : b < π
  left : r ∈ Ioo (-1 : ℝ) 1
  right : s ∈ Ioo (-1 : ℝ) 1

namespace EqualSignSegment

variable (p : EqualSignSegment e b)

def point (v : ℝ) : ℂ := lineMap (chordMark 0 e p.r) (chordMark (sin b - sin e) b p.s) v

def H (a v : ℝ) : ℝ := chordHeight (sin a - sin e) a (p.point v)

@[simp] theorem point_zero : p.point 0 = Z e p.r := by
  rw [point, lineMap_apply_zero, chordMark_zero]

@[simp] theorem point_one : p.point 1 = chordMark (sin b - sin e) b p.s :=
  lineMap_apply_one _ _

theorem markDistance_eq : markDistance (Δ 1 1 e b) e b p.r p.s = ‖p.point 0 - p.point 1‖ := by
  rw [point_zero, point_one, markDistance, Δ, one_mul, one_mul]
  rfl

theorem norm_point_lt_one (hv : v ∈ Icc 0 1) : ‖p.point v‖ < 1 :=
  norm_lineMap_chordMark_lt_one ⟨p.pos, p.lt.trans p.lt_pi⟩ ⟨p.pos.trans p.lt, p.lt_pi⟩
    p.left p.right _ _ hv

theorem H_affine (a v : ℝ) : p.H a v = (1 - v) * p.H a 0 + v * p.H a 1 := by
  simp only [H, point, lineMap_apply_zero, lineMap_apply_one, chordHeight_lineMap]

@[simp] theorem H_start : p.H e 0 = 0 := by
  rw [H, point, lineMap_apply_zero, sub_self, chordHeight_chordMark]

@[simp] theorem H_end : p.H b 1 = 0 := by
  rw [H, point_one, chordHeight_chordMark]

theorem H_zero_pos (ha : a ∈ Ioc e b) : 0 < p.H a 0 := by
  rw [H, point, lineMap_apply_zero]
  apply chordHeight_earlier_pos p.pos ha.1 (ha.2.trans_lt p.lt_pi) _ p.left
  rw [sub_zero]
  simpa only [abs_of_nonneg (sub_nonneg.mpr ha.1.le)] using abs_sin_sub_sin_le a e

theorem H_one_neg (ha : a ∈ Ico e b) : p.H a 1 < 0 := by
  rw [H, point_one]
  apply chordHeight_later_neg (p.pos.trans_le ha.1) ha.2 p.lt_pi _ p.right
  rw [sub_sub_sub_cancel_right]
  simpa only [abs_of_nonneg (sub_nonneg.mpr ha.2.le)] using abs_sin_sub_sin_le b a

theorem H_endpoints (ha : a ∈ Icc e b) :
    0 ≤ p.H a 0 ∧ p.H a 1 ≤ 0 ∧ p.H a 1 < p.H a 0 := by
  rcases ha.1.eq_or_lt with rfl | hl
  · have h := p.H_one_neg ⟨le_rfl, p.lt⟩
    rw [H_start]
    exact ⟨le_rfl, h.le, h⟩
  have h := p.H_zero_pos ⟨hl, ha.2⟩
  have h' : p.H a 1 ≤ 0 := by
    rcases ha.2.eq_or_lt with rfl | hu
    · exact p.H_end.le
    exact (p.H_one_neg ⟨hl.le, hu⟩).le
  exact ⟨h.le, h', h'.trans_lt h⟩

end EqualSignSegment

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.EqualSignSegment

open Real Set AffineMap
open scoped ContDiff

variable {e b a u : ℝ} (p : EqualSignSegment e b)

def v (a : ℝ) : ℝ := p.H a 0 / (p.H a 0 - p.H a 1)

theorem H_gap_pos (ha : a ∈ Icc e b) : 0 < p.H a 0 - p.H a 1 :=
  sub_pos.mpr (p.H_endpoints ha).2.2

theorem H_eq (a u : ℝ) : p.H a u = p.H a 0 - u * (p.H a 0 - p.H a 1) := by
  rw [p.H_affine a u]
  ring

theorem H_eq_zero_iff (ha : a ∈ Icc e b) : p.H a u = 0 ↔ u = p.v a := by
  rw [p.H_eq a u, sub_eq_zero, eq_comm, v, eq_div_iff (p.H_gap_pos ha).ne']

theorem H_v (ha : a ∈ Icc e b) : p.H a (p.v a) = 0 :=
  (p.H_eq_zero_iff ha).mpr rfl

theorem mapsTo_v : MapsTo p.v (Icc e b) (Icc 0 1) := by
  intro a ha
  obtain ⟨h₀, h₁, _⟩ := p.H_endpoints ha
  exact ⟨div_nonneg h₀ (p.H_gap_pos ha).le,
    (div_le_one (p.H_gap_pos ha)).mpr (le_sub_iff_add_le.mpr (add_le_of_nonpos_right h₁))⟩

@[simp] theorem v_start : p.v e = 0 :=
  ((p.H_eq_zero_iff (left_mem_Icc.mpr p.lt.le)).mp p.H_start).symm

@[simp] theorem v_end : p.v b = 1 :=
  ((p.H_eq_zero_iff (right_mem_Icc.mpr p.lt.le)).mp p.H_end).symm

def z (a : ℝ) : ℝ := (Complex.exp (↑(sin a - sin e) * Complex.I) * p.point (p.v a)).im

def position (a : ℝ) : ℝ := p.z a / sin a

include p in
theorem sin_pos (ha : a ∈ Icc e b) : 0 < sin a :=
  sin_pos_of_pos_of_lt_pi (p.pos.trans_le ha.1) (ha.2.trans_lt p.lt_pi)

theorem z_eq (ha : a ∈ Icc e b) : p.z a = sin a * p.position a :=
  (mul_div_cancel₀ _ (p.sin_pos ha).ne').symm

theorem mapsTo_position : MapsTo p.position (Icc e b) (Ioo (-1) 1) :=
  fun _ ha => chordPosition_mem (Icc_subset_Ioo p.pos p.lt_pi ha)
    (p.H_v ha) (p.norm_point_lt_one (p.mapsTo_v ha))

theorem rotatedMark_eq_point (ha : a ∈ Icc e b) :
    rotatedMark e a (p.z a) = p.point (p.v a) := by
  rw [p.z_eq ha, ← chordMark_eq_rotatedMark]
  exact chordMark_chordPosition (Icc_subset_Ioo p.pos p.lt_pi ha) (p.H_v ha)

@[simp] theorem z_start : p.z e = sin e * p.r := by
  simp [z]

@[simp] theorem z_end : p.z b = sin b * p.s := by
  rw [z, v_end, point_one, exp_mul_chordMark_self, Z_im]

@[simp] theorem position_start : p.position e = p.r := by
  rw [position, z_start, mul_div_cancel_left₀ _ (p.sin_pos (left_mem_Icc.mpr p.lt.le)).ne']

@[simp] theorem position_end : p.position b = p.s := by
  rw [position, z_end, mul_div_cancel_left₀ _ (p.sin_pos (right_mem_Icc.mpr p.lt.le)).ne']

private theorem contDiff_rotation (e : ℝ) :
    ContDiff ℝ ∞ (fun a => Complex.exp (↑(sin a - sin e) * Complex.I)) :=
  ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.sub contDiff_const)).mul
    contDiff_const).cexp

theorem contDiff_H (u : ℝ) : ContDiff ℝ ∞ (fun a => p.H a u) :=
  (Complex.reCLM.contDiff.comp ((contDiff_rotation e).mul contDiff_const)).sub Real.contDiff_cos

theorem contDiffAt_v (ha : a ∈ Icc e b) : ContDiffAt ℝ ∞ p.v a :=
  (p.contDiff_H 0).contDiffAt.div ((p.contDiff_H 0).sub (p.contDiff_H 1)).contDiffAt
    (p.H_gap_pos ha).ne'

theorem contDiffAt_z (ha : a ∈ Icc e b) : ContDiffAt ℝ ∞ p.z a := by
  have hY : ContDiff ℝ ∞ p.point := contDiff_lineMap _ _
  exact Complex.imCLM.contDiff.contDiffAt.comp a ((contDiff_rotation e).contDiffAt.mul
    (hY.contDiffAt.comp a (p.contDiffAt_v ha)))

theorem contDiffAt_position (ha : a ∈ Icc e b) : ContDiffAt ℝ ∞ p.position a :=
  (p.contDiffAt_z ha).div Real.contDiff_sin.contDiffAt (p.sin_pos ha).ne'

theorem hasDerivAt_H_angle (a u : ℝ) :
    HasDerivAt (fun t => p.H t u)
      (sin a - cos a * (Complex.exp (↑(sin a - sin e) * Complex.I) * p.point u).im) a := by
  have hφ := (((Real.hasDerivAt_sin a).sub_const (sin e)).ofReal_comp.mul_const
    Complex.I).cexp.mul_const (p.point u)
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hφ).fun_sub
    (Real.hasDerivAt_cos a)).congr_deriv ?_
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem normalSpeed_eq (ha : a ∈ Icc e b) :
    normalSpeed a (p.position a) = sin a - cos a * p.z a := by
  rw [normalSpeed, mul_sub, mul_one, mul_left_comm, ← p.z_eq ha]

theorem H_angle_pos (ha : a ∈ Icc e b) : 0 < sin a - cos a * p.z a := by
  rw [← p.normalSpeed_eq ha]
  exact normalSpeed_pos (Icc_subset_Ioo p.pos p.lt_pi ha) (p.mapsTo_position ha)

theorem hasDerivAt_v (ha : a ∈ Icc e b) :
    HasDerivAt p.v ((sin a - cos a * p.z a) / (p.H a 0 - p.H a 1)) a := by
  have h₀ := ((p.contDiff_H 0).differentiable (by simp) a).hasDerivAt
  have hd := (((p.contDiff_H 0).sub (p.contDiff_H 1)).differentiable (by simp) a).hasDerivAt
  have h : HasDerivAt (fun t => p.H t (p.v a)) (sin a - cos a * p.z a) a :=
    p.hasDerivAt_H_angle a (p.v a)
  rw [funext (fun t => p.H_eq t (p.v a))] at h
  rw [h.unique (h₀.fun_sub (hd.const_mul (p.v a)))]
  have hn := (p.H_gap_pos ha).ne'
  refine (h₀.fun_div hd hn).congr_deriv ?_
  rw [v]
  field_simp

theorem deriv_v_pos (ha : a ∈ Icc e b) : 0 < deriv p.v a := by
  rw [(p.hasDerivAt_v ha).deriv]
  exact div_pos (p.H_angle_pos ha) (p.H_gap_pos ha)

theorem hasDerivAt_point (u : ℝ) : HasDerivAt p.point (p.point 1 - p.point 0) u := by
  simp only [point, lineMap_apply_zero, lineMap_apply_one]
  exact hasDerivAt_lineMap

theorem hasDerivAt_z (ha : a ∈ Icc e b) : HasDerivAt p.z (deriv p.z a) a :=
  ((p.contDiffAt_z ha).differentiableAt (by simp)).hasDerivAt

theorem markVelocity_eq (ha : a ∈ Icc e b) :
    markVelocity e a (p.position a) (deriv p.z a) =
      deriv p.v a • (p.point 1 - p.point 0) := by
  have hX := hasDerivAt_rotatedMark e (p.hasDerivAt_z ha) (p.z_eq ha)
  have hY := (p.hasDerivAt_point (p.v a)).scomp a (p.hasDerivAt_v ha).differentiableAt.hasDerivAt
  exact (uniqueDiffOn_Icc p.lt a ha).eq_deriv _ hX.hasDerivWithinAt
    (hY.hasDerivWithinAt.congr_of_mem (fun _ ht => p.rotatedMark_eq_point ht) ha)

theorem markSpeed_eq (ha : a ∈ Icc e b) :
    markSpeed a (p.position a) (deriv p.z a) =
      deriv p.v a * markDistance (Δ 1 1 e b) e b p.r p.s := by
  rw [← norm_markVelocity e, p.markVelocity_eq ha, norm_smul, Real.norm_eq_abs,
    abs_of_pos (p.deriv_v_pos ha), p.markDistance_eq, norm_sub_rev]

def graph : Set (ℝ × ℝ) := (fun a => (a, p.position a)) '' Icc e b

theorem mem_graph (ha : a ∈ Icc e b) : (a, p.position a) ∈ p.graph :=
  ⟨a, ha, rfl⟩

theorem isCompact_graph : IsCompact p.graph := by
  have hc : ContinuousOn p.position (Icc e b) :=
    fun _ ha => (p.contDiffAt_position ha).continuousAt.continuousWithinAt
  exact isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hc)

theorem graph_subset : p.graph ⊆ Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1 := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨Icc_subset_Ioo p.pos p.lt_pi ha, p.mapsTo_position ha⟩

end DelaunayDirect.SaturatedPrice.EqualSignSegment

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set Metric MeasureTheory Filter
open scoped NNReal Topology

variable {V δ d : ℝ} {L : ℝ≥0} {w g : ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ)} {y : ℝ × ℝ}

theorem Candidate.abs_le (hw : Candidate V w) {a r : ℝ} (ha : a ∈ Ioo 0 π)
    (hr : r ∈ Icc (-1 : ℝ) 1) : |w a r| ≤ 1 + V := by
  obtain ⟨hl, hu, _⟩ := hw.2.2.2 a ha
  obtain ⟨s, hs, he, hd⟩ : ∃ s ∈ Icc (-1 : ℝ) 1, |w a s| = 1 ∧ |r - s| ≤ 1 := by
    rcases le_total r 0 with h | h
    · refine ⟨-1, left_mem_Icc.mpr (neg_le_self zero_le_one), by rw [hl, abs_neg, abs_one], ?_⟩
      rwa [abs_of_nonneg (sub_nonneg.mpr hr.1), sub_neg_eq_add, add_le_iff_nonpos_left]
    · refine ⟨1, right_mem_Icc.mpr (neg_le_self zero_le_one), by rw [hu, abs_one], ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2), neg_sub]
      exact sub_le_self _ h
  rw [← sub_le_iff_le_add', ← he]
  exact (abs_sub_abs_le_abs_sub _ _).trans ((hw.abs_sub_le ha hr hs).trans
    (mul_le_of_le_one_right (zero_le_one.trans hw.1.1) hd))

structure DirectionalExtensionOn (w g : ℝ → ℝ → ℝ) (K : Set (ℝ × ℝ))
    (δ : ℝ) (L : ℝ≥0) : Prop where
  pos : 0 < δ
  inside : cthickening δ K ⊆ Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1
  lipschitz : LipschitzWith L (Function.uncurry g)
  eqOn : EqOn (Function.uncurry g) (Function.uncurry w) (cthickening δ K)

theorem Candidate.exists_directionalExtension (hw : Candidate V w)
    (hK : IsCompact K) (hsub : K ⊆ Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1) :
    ∃ δ L g, DirectionalExtensionOn w g K δ L := by
  obtain ⟨δ, hδ, hs, L, G, hG, he⟩ :=
    TerminalRefinement.exists_lipschitz_extension_cthickening hK
      (isOpen_Ioo.prod isOpen_Ioo) hsub (hw.2.1.mono (prod_mono_right Ioo_subset_Icc_self))
  exact ⟨δ, L, Function.curry G, hδ, hs, hG, he⟩

theorem isAddHaarMeasure_planeVolume :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

local instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := isAddHaarMeasure_planeVolume

namespace DirectionalExtensionOn

variable (hg : DirectionalExtensionOn w g K δ L)
include hg

theorem abs_le (hw : Candidate V w) (hy : y ∈ cthickening δ K) :
    |Function.uncurry g y| ≤ 1 + V := by
  rw [hg.eqOn hy]
  exact hw.abs_le (hg.inside hy).1 (Ioo_subset_Icc_self (hg.inside hy).2)

theorem thickening_subset : thickening δ K ⊆ Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1 :=
  (thickening_subset_cthickening δ K).trans hg.inside

theorem eventuallyEq (hy : y ∈ thickening δ K) :
    Function.uncurry g =ᶠ[𝓝 y] Function.uncurry w :=
  hg.eqOn.eventuallyEq_of_mem
    (mem_interior_iff_mem_nhds.mp (thickening_subset_interior_cthickening δ K hy))

theorem fderiv_eq (hy : y ∈ thickening δ K) :
    fderiv ℝ (Function.uncurry g) y = fderiv ℝ (Function.uncurry w) y :=
  (hg.eventuallyEq hy).fderiv_eq

theorem derivs_eq (hy : y ∈ thickening δ K) :
    deriv (fun a => g a y.2) y.1 = deriv (fun a => w a y.2) y.1 ∧
    deriv (g y.1) y.2 = deriv (w y.1) y.2 := by
  have he := hg.eventuallyEq hy
  have ha : Continuous (fun a : ℝ => (a, y.2)) := Continuous.prodMk_left _
  have hr : Continuous (fun r : ℝ => (y.1, r)) := Continuous.prodMk_right _
  exact ⟨(he.comp_tendsto (ha.tendsto y.1)).deriv_eq,
    (he.comp_tendsto (hr.tendsto y.2)).deriv_eq⟩

theorem JRate_eq (hy : y ∈ thickening δ K) (ν : ℝ) :
    JRate g y.1 y.2 ν = JRate w y.1 y.2 ν := by
  have he : g y.1 y.2 = w y.1 y.2 := (hg.eventuallyEq hy).eq_of_nhds
  rw [JRate, JRate, he, (hg.derivs_eq hy).1, (hg.derivs_eq hy).2]

theorem abs_derivs_le (y : ℝ × ℝ) :
    |deriv (fun a => g a y.2) y.1| ≤ L ∧ |deriv (g y.1) y.2| ≤ L := by
  have ha := hg.lipschitz.comp (LipschitzWith.prodMk_right y.2)
  have hr := hg.lipschitz.comp (LipschitzWith.prodMk_left y.1)
  rw [mul_one] at ha hr
  simp only [← Real.norm_eq_abs]
  exact ⟨norm_deriv_le_of_lipschitz ha, norm_deriv_le_of_lipschitz hr⟩

theorem measurable_derivs :
    Measurable (fun y : ℝ × ℝ => deriv (fun a => g a y.2) y.1) ∧
    Measurable (fun y : ℝ × ℝ => deriv (g y.1) y.2) := by
  have hc := hg.lipschitz.continuous
  have ha : Continuous (Function.uncurry (fun r a => g a r)) := hc.comp continuous_swap
  exact ⟨(measurable_deriv_with_param ha).comp measurable_swap, measurable_deriv_with_param hc⟩

theorem ae_differentiableAt : ∀ᵐ y ∂volume, DifferentiableAt ℝ (Function.uncurry g) y :=
  hg.lipschitz.ae_differentiableAt

theorem ae_tests (ht : DirectionalTests V w) :
    ∀ᵐ y ∂volume.restrict (thickening δ K), DifferentiableAt ℝ (Function.uncurry g) y ∧
      ∀ ν : ℝ, 0 ≤ JRate g y.1 y.2 ν + V * markSpeed y.1 y.2 ν := by
  filter_upwards [ae_restrict_mem isOpen_thickening.measurableSet,
    ae_restrict_of_ae hg.ae_differentiableAt,
    ae_restrict_of_ae_restrict_of_subset hg.thickening_subset ht] with y hy hd h
  refine ⟨hd, fun ν => ?_⟩
  rw [hg.JRate_eq hy]
  exact h.2.2 ν

theorem ae_differentiableAt_sub (y : ℝ × ℝ) :
    ∀ᵐ h ∂volume, DifferentiableAt ℝ (Function.uncurry g) (y - h) :=
  (volume.measurePreserving_sub_left y).quasiMeasurePreserving.ae hg.ae_differentiableAt

omit hg in
theorem mapsTo_sub_thickening (hy : y ∈ K) (hd : d < δ) :
    MapsTo (fun h => y - h) (closedBall 0 d) (thickening δ K) :=
  fun h hh => mem_thickening_iff.mpr ⟨y, hy, (dist_self_sub_left y h).trans_lt
    ((mem_closedBall_zero_iff.mp hh).trans_lt hd)⟩

theorem ae_tests_sub (ht : DirectionalTests V w) (hy : y ∈ K) (hd : d < δ) :
    ∀ᵐ h ∂volume.restrict (closedBall 0 d), DifferentiableAt ℝ (Function.uncurry g) (y - h) ∧
      ∀ ν : ℝ, 0 ≤ JRate g (y - h).1 (y - h).2 ν + V * markSpeed (y - h).1 (y - h).2 ν :=
  ((volume.measurePreserving_sub_left y).quasiMeasurePreserving.restrict
    (mapsTo_sub_thickening hy hd)).ae (hg.ae_tests ht)

end DirectionalExtensionOn

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set Metric MeasureTheory Filter
open scoped NNReal Topology
open TerminalRefinement (shiftAverage integrable_shift hasFDerivAt_shiftAverage
  lipschitzWith_shiftAverage abs_shiftAverage_sub_le shiftBallMeasure
  isProbabilityMeasure_shiftBallMeasure shiftBallMeasure_absolutelyContinuous
  eventually_small_shiftRadius)

def directionalAverage (g : ℝ → ℝ → ℝ) (μ : Measure (ℝ × ℝ)) (a r : ℝ) : ℝ :=
  shiftAverage (Function.uncurry g) μ (a, r)

theorem uncurry_directionalAverage (g : ℝ → ℝ → ℝ) (μ : Measure (ℝ × ℝ)) (y : ℝ × ℝ) :
    Function.uncurry (directionalAverage g μ) y = ∫ h, Function.uncurry g (y - h) ∂μ := rfl

namespace DirectionalExtensionOn

variable {w g : ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ)} {δ d : ℝ} {L : ℝ≥0}
  {μ : Measure (ℝ × ℝ)} {y : ℝ × ℝ}

theorem ae_mem_shiftBall (hμ : μ ≪ volume.restrict (closedBall 0 d)) :
    ∀ᵐ h ∂μ, h ∈ closedBall 0 d :=
  (ae_restrict_mem measurableSet_closedBall).filter_mono hμ.ae_le

theorem ae_sub_mem_thickening (hμ : μ ≪ volume.restrict (closedBall 0 d))
    (hy : y ∈ K) (hd : d < δ) : ∀ᵐ h ∂μ, y - h ∈ thickening δ K :=
  (ae_mem_shiftBall hμ).mono fun _ hh => mapsTo_sub_thickening hy hd hh

variable (hg : DirectionalExtensionOn w g K δ L)
include hg

theorem integrable_derivs_sub [IsFiniteMeasure μ] (y : ℝ × ℝ) :
    Integrable (fun h => deriv (fun a => g a (y - h).2) (y - h).1) μ ∧
    Integrable (fun h => deriv (g (y - h).1) (y - h).2) μ := by
  have hi {D : ℝ × ℝ → ℝ} (hm : Measurable D) (hb : ∀ z, |D z| ≤ L) :
      Integrable (fun h => D (y - h)) μ := by
    refine (integrable_const (L : ℝ)).mono'
      (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun h => (Real.norm_eq_abs _).trans_le (hb (y - h))
  obtain ⟨ha, hr⟩ := hg.measurable_derivs
  exact ⟨hi ha (fun z => (hg.abs_derivs_le z).1), hi hr (fun z => (hg.abs_derivs_le z).2)⟩

variable (hμ : μ ≪ volume.restrict (closedBall 0 d))
include hμ

theorem ae_differentiableAt_shift (y : ℝ × ℝ) :
    ∀ᵐ h ∂μ, DifferentiableAt ℝ (Function.uncurry g) (y - h) :=
  (hg.ae_differentiableAt_sub y).filter_mono (hμ.trans Measure.absolutelyContinuous_restrict).ae_le

section

variable [IsFiniteMeasure μ]

theorem integrable_uncurry_sub (y : ℝ × ℝ) :
    Integrable (fun h => Function.uncurry g (y - h)) μ :=
  integrable_shift hg.lipschitz.continuous (ae_mem_shiftBall hμ) y

theorem integrable_fderiv_sub (y : ℝ × ℝ) :
    Integrable (fun h => fderiv ℝ (Function.uncurry g) (y - h)) μ :=
  (hasFDerivAt_shiftAverage hg.lipschitz (ae_mem_shiftBall hμ)
    (hg.ae_differentiableAt_shift hμ y)).1

theorem hasFDerivAt_directionalAverage (y : ℝ × ℝ) :
    HasFDerivAt (Function.uncurry (directionalAverage g μ))
      (∫ h, fderiv ℝ (Function.uncurry g) (y - h) ∂μ) y :=
  (hasFDerivAt_shiftAverage hg.lipschitz (ae_mem_shiftBall hμ)
    (hg.ae_differentiableAt_shift hμ y)).2

theorem differentiable_directionalAverage :
    Differentiable ℝ (Function.uncurry (directionalAverage g μ)) :=
  fun y => (hg.hasFDerivAt_directionalAverage hμ y).differentiableAt

theorem fderiv_directionalAverage_apply (y v : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry (directionalAverage g μ)) y v =
      ∫ h, fderiv ℝ (Function.uncurry g) (y - h) v ∂μ := by
  rw [(hg.hasFDerivAt_directionalAverage hμ y).fderiv,
    ContinuousLinearMap.integral_apply (hg.integrable_fderiv_sub hμ y)]

theorem hasDerivAt_directionalAverage (y : ℝ × ℝ) :
    HasDerivAt (fun a => directionalAverage g μ a y.2)
      (∫ h, deriv (fun a => g a (y - h).2) (y - h).1 ∂μ) y.1 ∧
    HasDerivAt (directionalAverage g μ y.1) (∫ h, deriv (g (y - h).1) (y - h).2 ∂μ) y.2 := by
  obtain ⟨ha, hr⟩ := hasDerivAt_partials (hg.differentiable_directionalAverage hμ y)
  have hs := hg.ae_differentiableAt_shift hμ y
  refine ⟨ha.congr_deriv ?_, hr.congr_deriv ?_⟩
  · rw [hg.fderiv_directionalAverage_apply hμ]
    exact integral_congr_ae (hs.mono fun _ h => (hasDerivAt_partials h).1.deriv.symm)
  · rw [hg.fderiv_directionalAverage_apply hμ]
    exact integral_congr_ae (hs.mono fun _ h => (hasDerivAt_partials h).2.deriv.symm)

theorem derivs_directionalAverage (y : ℝ × ℝ) :
    deriv (fun a => directionalAverage g μ a y.2) y.1 =
      (∫ h, deriv (fun a => g a (y - h).2) (y - h).1 ∂μ) ∧
    deriv (directionalAverage g μ y.1) y.2 = ∫ h, deriv (g (y - h).1) (y - h).2 ∂μ := by
  obtain ⟨ha, hr⟩ := hg.hasDerivAt_directionalAverage hμ y
  exact ⟨ha.deriv, hr.deriv⟩

theorem directionalAverage_eq_on (hy : y ∈ K) (hd : d < δ) :
    Function.uncurry (directionalAverage g μ) y = (∫ h, Function.uncurry w (y - h) ∂μ) ∧
    deriv (fun a => directionalAverage g μ a y.2) y.1 =
      (∫ h, deriv (fun a => w a (y - h).2) (y - h).1 ∂μ) ∧
    deriv (directionalAverage g μ y.1) y.2 = ∫ h, deriv (w (y - h).1) (y - h).2 ∂μ := by
  have hs := ae_sub_mem_thickening hμ hy hd
  obtain ⟨ha, hr⟩ := hg.derivs_directionalAverage hμ y
  rw [uncurry_directionalAverage, ha, hr]
  exact ⟨integral_congr_ae (hs.mono fun _ h => (hg.eventuallyEq h).eq_of_nhds),
    integral_congr_ae (hs.mono fun _ h => (hg.derivs_eq h).1),
    integral_congr_ae (hs.mono fun _ h => (hg.derivs_eq h).2)⟩

end

variable [IsProbabilityMeasure μ]

theorem lipschitz_directionalAverage :
    LipschitzWith L (Function.uncurry (directionalAverage g μ)) :=
  lipschitzWith_shiftAverage hg.lipschitz (ae_mem_shiftBall hμ)

theorem abs_directionalAverage_sub_le (hy : y ∈ K) :
    |Function.uncurry (directionalAverage g μ) y - Function.uncurry w y| ≤ L * d := by
  rw [← hg.eqOn (self_subset_cthickening K hy)]
  exact abs_shiftAverage_sub_le hg.lipschitz (ae_mem_shiftBall hμ) y

theorem abs_directionalAverage_sub_le_on (hy : y ∈ K) (hd : d < δ) :
    |Function.uncurry (directionalAverage w μ) y - Function.uncurry w y| ≤ L * d := by
  rw [uncurry_directionalAverage, ← (hg.directionalAverage_eq_on hμ hy hd).1]
  exact hg.abs_directionalAverage_sub_le hμ hy

theorem average (hd : d ∈ Ioo 0 δ) :
    DirectionalExtensionOn (directionalAverage w μ) (directionalAverage g μ) K (δ - d) L where
  pos := sub_pos.mpr hd.2
  inside := (cthickening_mono (sub_le_self δ hd.1.le) K).trans hg.inside
  lipschitz := hg.lipschitz_directionalAverage hμ
  eqOn := by
    have hs := cthickening_cthickening_subset hd.1.le (sub_pos.mpr hd.2).le K
    rw [add_comm, sub_add_cancel] at hs
    intro z hz
    rw [uncurry_directionalAverage, uncurry_directionalAverage]
    apply integral_congr_ae
    filter_upwards [ae_mem_shiftBall hμ] with h hh
    exact hg.eqOn (hs (mem_cthickening_of_dist_le _ z d _ hz
      ((dist_self_sub_left z h).trans_le (mem_closedBall_zero_iff.mp hh))))

theorem hasFDerivAt_directionalAverage_on (hy : y ∈ K) (hd : d ∈ Ioo 0 δ) :
    HasFDerivAt (Function.uncurry (directionalAverage w μ))
      (∫ h, fderiv ℝ (Function.uncurry w) (y - h) ∂μ) y := by
  have he := hg.average hμ hd
  have hs := ae_sub_mem_thickening hμ hy hd.2
  rw [← integral_congr_ae (hs.mono fun _ h => hg.fderiv_eq h)]
  exact (hg.hasFDerivAt_directionalAverage hμ y).congr_of_eventuallyEq
    (he.eventuallyEq (self_subset_thickening he.pos K hy)).symm

end DirectionalExtensionOn

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set Metric MeasureTheory
open scoped NNReal

variable {V δ d : ℝ} {L : ℝ≥0} {w g : ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ)}
  {y z : ℝ × ℝ} {μ : Measure (ℝ × ℝ)}

private theorem unit_product_sub_le {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a * b - c * d| ≤ |a - c| + |b - d| := by
  refine (abs_sub_le _ (c * b) _).trans ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
    (mul_le_of_le_one_left (abs_nonneg _) hc)

private theorem angle_sub_le (y z : ℝ × ℝ) : |y.1 - z.1| ≤ dist y z := by
  rw [Prod.dist_eq, ← Real.dist_eq]
  exact le_max_left _ _

private theorem cos_mul_sub_le (hy : |y.2| ≤ 1) (z : ℝ × ℝ) :
    |cos y.1 * y.2 - cos z.1 * z.2| ≤ 2 * dist y z := by
  rw [two_mul]
  refine (unit_product_sub_le hy (abs_cos_le_one z.1)).trans (add_le_add
    ((abs_cos_sub_cos_le _ _).trans (angle_sub_le y z)) ?_)
  rw [Prod.dist_eq, ← Real.dist_eq]
  exact le_max_right _ _

theorem abs_normalSpeed_sub_le (hy : |y.2| ≤ 1) (z : ℝ × ℝ) :
    |normalSpeed y.1 y.2 - normalSpeed z.1 z.2| ≤ 4 * dist y z := by
  have hs := (abs_sin_sub_sin_le _ _).trans (angle_sub_le y z)
  have hc : |cos y.1 * y.2| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans hy
  rw [normalSpeed, normalSpeed, mul_sub, mul_sub, mul_one, mul_one, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add hs
    ((unit_product_sub_le hc (abs_sin_le_one _)).trans
      (add_le_add hs (cos_mul_sub_le hy z)))).trans_eq ?_)
  ring

theorem abs_markSpeed_sub_le (hy : |y.2| ≤ 1) (z : ℝ × ℝ) (ν : ℝ) :
    |markSpeed y.1 y.2 ν - markSpeed z.1 z.2 ν| ≤ 6 * dist y z := by
  have hn (a r : ℝ) : markSpeed a r ν = ‖(⟨normalSpeed a r, ν - cos a ^ 2⟩ : ℂ)‖ := by
    rw [markSpeed, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq]
  have hc := (abs_cos_sub_cos_le _ _).trans (angle_sub_le y z)
  rw [hn, hn]
  refine (abs_norm_sub_norm_le _ _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
  change |normalSpeed y.1 y.2 - normalSpeed z.1 z.2| +
    |ν - cos y.1 ^ 2 - (ν - cos z.1 ^ 2)| ≤ _
  rw [sub_sub_sub_cancel_left, abs_sub_comm (cos z.1 ^ 2), sq, sq]
  refine (add_le_add (abs_normalSpeed_sub_le hy z)
    ((unit_product_sub_le (abs_cos_le_one _) (abs_cos_le_one _)).trans
      (add_le_add hc hc))).trans_eq ?_
  ring

def directionalResidual (V ν : ℝ) (g : ℝ → ℝ → ℝ) (y z : ℝ × ℝ) : ℝ :=
  cos y.1 * Function.uncurry g z + sin y.1 * deriv (fun a => g a z.2) z.1 +
    (ν - cos y.1 * y.2) * deriv (g z.1) z.2 + (V * markSpeed y.1 y.2 ν - 1)

theorem directionalResidual_self (V ν : ℝ) (g : ℝ → ℝ → ℝ) (y : ℝ × ℝ) :
    directionalResidual V ν g y y = JRate g y.1 y.2 ν + V * markSpeed y.1 y.2 ν := by
  unfold directionalResidual Function.uncurry JRate
  ring

def directionalErrorConstant (V : ℝ) (L : ℝ≥0) : ℝ := 1 + 7 * V + 3 * L

theorem le_directionalErrorConstant (hV : 0 ≤ V) (L : ℝ≥0) :
    (L : ℝ) ≤ directionalErrorConstant V L := by
  unfold directionalErrorConstant
  linarith only [L.coe_nonneg, hV]

namespace DirectionalExtensionOn

variable (hg : DirectionalExtensionOn w g K δ L)
include hg

theorem coefficient_bound (hw : Candidate V w) (hy : y ∈ cthickening δ K)
    (hz : z ∈ cthickening δ K) (ν : ℝ) :
    |directionalResidual V ν g y z - directionalResidual V ν g z z| ≤
      directionalErrorConstant V L * dist y z := by
  have hr := (abs_lt.mpr (hg.inside hy).2).le
  have hV := zero_le_one.trans hw.1.1
  obtain ⟨ha, hp⟩ := hg.abs_derivs_le z
  have add_bound {a b A B : ℝ} (h : |a| ≤ A) (h' : |b| ≤ B) : |a + b| ≤ A + B :=
    (abs_add_le _ _).trans (add_le_add h h')
  have mul_bound {a b A B : ℝ} (h : |a| ≤ A) (h' : |b| ≤ B) : |a * b| ≤ A * B :=
    (abs_mul _ _).trans_le (mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h))
  have hval := mul_bound ((abs_cos_sub_cos_le _ _).trans (angle_sub_le y z)) (hg.abs_le hw hz)
  have hang := mul_bound ((abs_sin_sub_sin_le _ _).trans (angle_sub_le y z)) ha
  have hpos := mul_bound ((abs_sub_comm _ _).trans_le (cos_mul_sub_le hr z)) hp
  have hspeed := mul_bound (abs_markSpeed_sub_le hr z ν) (abs_of_nonneg hV).le
  calc
    _ = |(cos y.1 - cos z.1) * Function.uncurry g z +
        (sin y.1 - sin z.1) * deriv (fun a => g a z.2) z.1 +
        (cos z.1 * z.2 - cos y.1 * y.2) * deriv (g z.1) z.2 +
        (markSpeed y.1 y.2 ν - markSpeed z.1 z.2 ν) * V| := by
      unfold directionalResidual
      congr 1
      ring
    _ ≤ dist y z * (1 + V) + dist y z * L + 2 * dist y z * L + 6 * dist y z * V :=
      add_bound (add_bound (add_bound hval hang) hpos) hspeed
    _ = _ := by unfold directionalErrorConstant; ring

theorem ae_le_directionalResidual (hw : Candidate V w) (ht : DirectionalTests V w)
    (hμ : μ ≪ volume.restrict (closedBall 0 d)) (hy : y ∈ K) (hd : d < δ) :
    ∀ᵐ h ∂μ, ∀ ν : ℝ, -(directionalErrorConstant V L * d) ≤
      directionalResidual V ν g y (y - h) := by
  have hC := L.coe_nonneg.trans (le_directionalErrorConstant (zero_le_one.trans hw.1.1) L)
  filter_upwards [(hg.ae_tests_sub ht hy hd).filter_mono hμ.ae_le,
    ae_mem_shiftBall hμ] with h htest hh
  intro ν
  have hdist : dist (y - h) y ≤ d :=
    (dist_self_sub_left y h).trans_le (mem_closedBall_zero_iff.mp hh)
  have hz := mem_cthickening_of_dist_le _ _ δ K hy (hdist.trans hd.le)
  have he := hg.coefficient_bound hw (self_subset_cthickening K hy) hz ν
  rw [dist_comm] at he
  have h₀ : 0 ≤ directionalResidual V ν g (y - h) (y - h) := by
    rw [directionalResidual_self]
    exact htest.2 ν
  exact (_root_.abs_le.mp (he.trans (mul_le_mul_of_nonneg_left hdist hC))).1.trans
    (sub_le_self _ h₀)

variable [IsProbabilityMeasure μ]

theorem integral_directionalResidual (hμ : μ ≪ volume.restrict (closedBall 0 d))
    (V ν : ℝ) (y : ℝ × ℝ) :
    Integrable (fun h => directionalResidual V ν g y (y - h)) μ ∧
      (∫ h, directionalResidual V ν g y (y - h) ∂μ) =
        JRate (directionalAverage g μ) y.1 y.2 ν + V * markSpeed y.1 y.2 ν := by
  obtain ⟨ia, ir⟩ := hg.integrable_derivs_sub (μ := μ) y
  have iw := (hg.integrable_uncurry_sub hμ y).const_mul (cos y.1)
  have ix := ia.const_mul (sin y.1)
  have ip := ir.const_mul (ν - cos y.1 * y.2)
  have ic := integrable_const (μ := μ) (V * markSpeed y.1 y.2 ν - 1)
  have iwx := iw.fun_add ix
  have iwxp := iwx.fun_add ip
  refine ⟨iwxp.fun_add ic, ?_⟩
  obtain ⟨ha, hr⟩ := hg.derivs_directionalAverage hμ y
  rw [← directionalResidual_self]
  simp only [directionalResidual, uncurry_directionalAverage, ha, hr]
  rw [integral_add iwxp ic, integral_add iwx ip, integral_add iw ix]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]

theorem directionalAverage_extension_bound (hw : Candidate V w) (ht : DirectionalTests V w)
    (hμ : μ ≪ volume.restrict (closedBall 0 d)) (hy : y ∈ K) (hd : d < δ) (ν : ℝ) :
    -(directionalErrorConstant V L * d) ≤
      JRate (directionalAverage g μ) y.1 y.2 ν + V * markSpeed y.1 y.2 ν := by
  obtain ⟨hi, he⟩ := hg.integral_directionalResidual hμ V ν y
  have h := integral_mono_ae (integrable_const _) hi
    ((hg.ae_le_directionalResidual hw ht hμ hy hd).mono fun _ h' => h' ν)
  rwa [integral_const, probReal_univ, one_smul, he] at h

theorem directionalAverage_bound (hw : Candidate V w) (ht : DirectionalTests V w)
    (hμ : μ ≪ volume.restrict (closedBall 0 d)) (hy : y ∈ K) (hd : d ∈ Ioo 0 δ) (ν : ℝ) :
    -(directionalErrorConstant V L * d) ≤
      JRate (directionalAverage w μ) y.1 y.2 ν + V * markSpeed y.1 y.2 ν := by
  have he := hg.average hμ hd
  rw [← he.JRate_eq (self_subset_thickening he.pos K hy) ν]
  exact hg.directionalAverage_extension_bound hw ht hμ hy hd.2 ν

end DirectionalExtensionOn

theorem Candidate.exists_directionalAverage_bounds (hw : Candidate V w) (hD : Differential V w)
    (hK : IsCompact K) (hsub : K ⊆ Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1) :
    ∃ δ > 0, ∃ C ≥ (0 : ℝ), ∀ d ∈ Ioo 0 δ, ∀ {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ],
      μ ≪ volume.restrict (closedBall 0 d) → ∀ y ∈ K,
        DifferentiableAt ℝ (Function.uncurry (directionalAverage w μ)) y ∧
        |Function.uncurry (directionalAverage w μ) y - Function.uncurry w y| ≤ C * d ∧
        ∀ ν : ℝ, -(C * d) ≤ JRate (directionalAverage w μ) y.1 y.2 ν +
          V * markSpeed y.1 y.2 ν := by
  obtain ⟨δ, L, g, hg⟩ := hw.exists_directionalExtension hK hsub
  have hL := le_directionalErrorConstant (zero_le_one.trans hw.1.1) L
  refine ⟨δ, hg.pos, _, L.coe_nonneg.trans hL, fun d hd μ _ hμ y hy => ?_⟩
  exact ⟨(hg.hasFDerivAt_directionalAverage_on hμ hy hd).differentiableAt,
    (hg.abs_directionalAverage_sub_le_on hμ hy hd.2).trans (mul_le_mul_of_nonneg_right hL hd.1.le),
    hg.directionalAverage_bound hw (hw.differential_iff_directionalTests.mp hD) hμ hy hd⟩

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set MeasureTheory Filter
open scoped Topology
open TerminalRefinement (isProbabilityMeasure_shiftBallMeasure
  shiftBallMeasure_absolutelyContinuous)

variable {e b a V ε : ℝ} {u w : ℝ → ℝ → ℝ}

namespace EqualSignSegment

variable (p : EqualSignSegment e b)

def lengthAt (a : ℝ) : ℝ := p.v a * markDistance (Δ 1 1 e b) e b p.r p.s

@[simp] theorem lengthAt_start : p.lengthAt e = 0 := by
  rw [lengthAt, v_start, zero_mul]

@[simp] theorem lengthAt_end :
    p.lengthAt b = markDistance (Δ 1 1 e b) e b p.r p.s := by
  rw [lengthAt, v_end, one_mul]

theorem hasDerivAt_lengthAt (ha : a ∈ Icc e b) :
    HasDerivAt p.lengthAt (markSpeed a (p.position a) (deriv p.z a)) a := by
  rw [p.markSpeed_eq ha]
  exact (p.hasDerivAt_v ha).differentiableAt.hasDerivAt.mul_const _

def JWithLength (V : ℝ) (u : ℝ → ℝ → ℝ) (a : ℝ) : ℝ :=
  J u 1 a (p.position a) + V * p.lengthAt a

theorem hasDerivAt_JWithLength (V : ℝ) (ha : a ∈ Icc e b)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (a, p.position a)) :
    HasDerivAt (p.JWithLength V u)
      (JRate u a (p.position a) (deriv p.z a) +
        V * markSpeed a (p.position a) (deriv p.z a)) a :=
  (hasDerivAt_J (Icc_subset_Ioo p.pos p.lt_pi ha) (p.hasDerivAt_z ha) (p.z_eq ha) hu).fun_add
    ((p.hasDerivAt_lengthAt ha).const_mul V)

theorem J_sub_le_of_direction
    (hu : ∀ y ∈ p.graph, DifferentiableAt ℝ (Function.uncurry u) y)
    (ht : ∀ a ∈ Icc e b, -ε ≤ JRate u a (p.position a) (deriv p.z a) +
      V * markSpeed a (p.position a) (deriv p.z a)) :
    J u 1 e p.r - J u 1 b p.s ≤ V * markDistance (Δ 1 1 e b) e b p.r p.s + ε * (b - e) := by
  have hd (a : ℝ) (ha : a ∈ Icc e b) :=
    p.hasDerivAt_JWithLength V ha (hu _ (p.mem_graph ha))
  have hle (a : ℝ) (ha : a ∈ Icc e b) : -ε ≤ deriv (p.JWithLength V u) a := by
    rw [(hd a ha).deriv]
    exact ht a ha
  have h := (convex_Icc e b).mul_sub_le_image_sub_of_le_deriv
    (HasDerivAt.continuousOn hd)
    (fun a ha => (hd a (interior_subset ha)).differentiableAt.differentiableWithinAt)
    (fun a ha => hle a (interior_subset ha))
    e (left_mem_Icc.mpr p.lt.le) b (right_mem_Icc.mpr p.lt.le) p.lt.le
  simp only [JWithLength, position_start, position_end, lengthAt_start, lengthAt_end,
    mul_zero, add_zero] at h
  linarith only [h]

theorem abs_J_sub_le (hc : ∀ y ∈ p.graph, |Function.uncurry u y - Function.uncurry w y| ≤ ε)
    (ha : a ∈ Icc e b) :
    |J u 1 a (p.position a) - J w 1 a (p.position a)| ≤ ε := by
  rw [J, J, one_mul, sub_sub_sub_cancel_right, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one a)).trans (hc _ (p.mem_graph ha))

theorem abs_J_increment_sub_le
    (hc : ∀ y ∈ p.graph, |Function.uncurry u y - Function.uncurry w y| ≤ ε) :
    |(J u 1 e p.r - J u 1 b p.s) - (J w 1 e p.r - J w 1 b p.s)| ≤ 2 * ε := by
  have he := p.abs_J_sub_le hc (left_mem_Icc.mpr p.lt.le)
  have hb := p.abs_J_sub_le hc (right_mem_Icc.mpr p.lt.le)
  rw [position_start] at he
  rw [position_end] at hb
  rw [sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add he hb)

theorem J_sub_le_of_approximation {η : ℝ}
    (hu : ∀ y ∈ p.graph, DifferentiableAt ℝ (Function.uncurry u) y)
    (hc : ∀ y ∈ p.graph, |Function.uncurry u y - Function.uncurry w y| ≤ η)
    (ht : ∀ a ∈ Icc e b, -ε ≤ JRate u a (p.position a) (deriv p.z a) +
      V * markSpeed a (p.position a) (deriv p.z a)) :
    J w 1 e p.r - J w 1 b p.s ≤
      V * markDistance (Δ 1 1 e b) e b p.r p.s + ε * (b - e) + 2 * η := by
  have h := (abs_sub_le_iff.mp (p.abs_J_increment_sub_le hc)).2
  exact (sub_le_iff_le_add'.mp h).trans (add_le_add (p.J_sub_le_of_direction hu ht) le_rfl)

theorem J_sub_le (hw : Candidate V w) (hD : Differential V w) :
    J w 1 e p.r - J w 1 b p.s ≤ V * markDistance (Δ 1 1 e b) e b p.r p.s := by
  obtain ⟨δ, hδ, C, _, h⟩ :=
    hw.exists_directionalAverage_bounds hD p.isCompact_graph p.graph_subset
  let B := V * markDistance (Δ 1 1 e b) e b p.r p.s
  have hzero : Tendsto (fun d : ℝ => C * d) (𝓝[>] 0) (𝓝 (C * 0)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  have hlim : Tendsto (fun d => B + C * d * (b - e) + 2 * (C * d)) (𝓝[>] 0) (𝓝 B) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      ((hzero.mul_const (b - e)).const_add B).add (hzero.const_mul 2)
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hδ] with d hd
  have := isProbabilityMeasure_shiftBallMeasure (volume : Measure (ℝ × ℝ)) hd.1
  have hu := h d hd (shiftBallMeasure_absolutelyContinuous volume d)
  exact p.J_sub_le_of_approximation (fun y hy => (hu y hy).1)
    (fun y hy => (hu y hy).2.1) (fun a ha => (hu _ (p.mem_graph ha)).2.2 (deriv p.z a))

end EqualSignSegment

theorem Candidate.pos_pos_interior (hw : Candidate V w) (hD : Differential V w)
    (he : 0 < e) (heb : e < b) (hb : b < π)
    {r s : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    J w 1 e r - J w 1 b s ≤ V * markDistance (Δ 1 1 e b) e b r s :=
  (EqualSignSegment.mk r s he heb hb hr hs).J_sub_le hw hD

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set Filter
open scoped Topology

variable {V σ τ a e b r : ℝ} {w : ℝ → ℝ → ℝ}

theorem sign_mul_mem (hσ : |σ| = 1) (hr : r ∈ Icc (-1 : ℝ) 1) :
    σ * r ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le, abs_mul, hσ, one_mul]
  exact abs_le.mpr hr

theorem continuous_signed_markDistance {α : Type*} [TopologicalSpace α]
    {e b r s : α → ℝ} (σ τ : ℝ) (he : Continuous e) (hb : Continuous b)
    (hr : Continuous r) (hs : Continuous s) :
    Continuous (fun x => markDistance (Δ σ τ (e x) (b x)) (e x) (b x) (r x) (s x)) := by
  unfold markDistance Δ Z
  fun_prop

namespace Candidate

variable (hw : Candidate V w)
include hw

theorem continuousOn_J_position (ha : a ∈ Ioo 0 π) (hσ : |σ| = 1) :
    ContinuousOn (J w σ a) (Icc (-1) 1) := by
  have hm : MapsTo (fun r => σ * r) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ hr => sign_mul_mem hσ hr
  have h := (hw.lipschitzOnWith_position ha).continuousOn.comp'
    (continuous_id.const_mul σ).continuousOn hm
  exact (h.const_mul (sin a)).sub continuousOn_const

theorem pairComparison_of_interior (he : e ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π)
    (hσ : |σ| = 1) (hτ : |τ| = 1)
    (h : ∀ ⦃r s : ℝ⦄, r ∈ Ioo (-1 : ℝ) 1 → s ∈ Ioo (-1 : ℝ) 1 →
      J w σ e r - J w τ b s ≤ V * markDistance (Δ σ τ e b) e b r s) :
    PairComparison V w σ τ e b := by
  let U := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have hcl : closure U = Icc (-1) 1 ×ˢ Icc (-1) 1 := by
    unfold U
    rw [closure_prod_eq, closure_Ioo (neg_lt_self zero_lt_one).ne]
  let F := fun x : ℝ × ℝ => J w σ e x.1 - J w τ b x.2
  let G := fun x : ℝ × ℝ => V * markDistance (Δ σ τ e b) e b x.1 x.2
  have hF : ContinuousOn F (closure U) := by
    rw [hcl]
    exact ((hw.continuousOn_J_position he hσ).comp continuousOn_fst mapsTo_fst_prod).sub
      ((hw.continuousOn_J_position hb hτ).comp continuousOn_snd mapsTo_snd_prod)
  have hG : Continuous G := (continuous_signed_markDistance σ τ
    continuous_const continuous_const continuous_fst continuous_snd).const_mul V
  have hle : ∀ x ∈ U, F x ≤ G x := fun _ hx => h hx.1 hx.2
  intro r hr s hs
  exact le_on_closure hle hF hG.continuousOn (x := (r, s)) (by rw [hcl]; exact ⟨hr, hs⟩)

theorem tendstoUniformlyOn_sin_mul_at_tip (ha : sin a = 0) :
    TendstoUniformlyOn (fun t r => sin t * w t r) (fun _ => 0)
      (𝓝[Ioo 0 π] a) (Icc (-1) 1) := by
  have hlim : Tendsto (fun t => |sin t| * (1 + V)) (𝓝[Ioo 0 π] a) (𝓝 0) := by
    simpa only [ha, abs_zero, zero_mul] using
      ((continuous_sin.abs.mul_const (1 + V)).continuousWithinAt
        (x := a) (s := Ioo 0 π)).tendsto
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_mem_nhdsWithin, hlim.eventually_lt_const hε] with t ht htε
  intro r hr
  rw [dist_comm, Real.dist_eq, sub_zero, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hw.abs_le ht hr) (abs_nonneg _)).trans_lt htε

theorem tendsto_J_at_tip (ha : sin a = 0) (hσ : |σ| = 1) (hr : r ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun t => J w σ t r) (𝓝[Ioo 0 π] a) (𝓝 (J w σ a r)) := by
  have h := (hw.tendstoUniformlyOn_sin_mul_at_tip ha).tendsto_at (sign_mul_mem hσ hr)
  simpa only [J, ha, zero_mul, id_eq] using h.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

theorem pairComparison_zero_of_eventually (hσ : |σ| = 1)
    (h : ∀ᶠ t in 𝓝[>] 0, PairComparison V w σ τ t b) : PairComparison V w σ τ 0 b := by
  intro r hr s hs
  have hj := hw.tendsto_J_at_tip sin_zero hσ hr
  rw [nhdsWithin_Ioo_eq_nhdsGT pi_pos] at hj
  have hd : Continuous (fun t => V * markDistance (Δ σ τ t b) t b r s) :=
    (continuous_signed_markDistance σ τ continuous_id continuous_const
      continuous_const continuous_const).const_mul V
  exact le_of_tendsto_of_tendsto (hj.sub_const (J w τ b s)) hd.continuousWithinAt
    (h.mono fun _ ht => ht r hr s hs)

theorem pairComparison_pi_of_eventually (hτ : |τ| = 1)
    (h : ∀ᶠ t in 𝓝[<] π, PairComparison V w σ τ e t) : PairComparison V w σ τ e π := by
  intro r hr s hs
  have hj := hw.tendsto_J_at_tip sin_pi hτ hs
  rw [nhdsWithin_Ioo_eq_nhdsLT pi_pos] at hj
  have hd : Continuous (fun t => V * markDistance (Δ σ τ e t) e t r s) :=
    (continuous_signed_markDistance σ τ continuous_const continuous_id
      continuous_const continuous_const).const_mul V
  exact le_of_tendsto_of_tendsto (hj.const_sub (J w σ e r)) hd.continuousWithinAt
    (h.mono fun _ ht => ht r hr s hs)

theorem equal_sign_of_interior_angles (hσ : |σ| = 1)
    (h : ∀ ⦃e b : ℝ⦄, 0 < e → e < b → b < π → PairComparison V w σ σ e b)
    (he : 0 ≤ e) (heb : e < b) (hb : b ≤ π) : PairComparison V w σ σ e b := by
  have left {t : ℝ} (het : e < t) (ht : t < π) : PairComparison V w σ σ e t := by
    rcases he.eq_or_lt with rfl | he'
    · apply hw.pairComparison_zero_of_eventually hσ
      filter_upwards [Ioo_mem_nhdsGT het] with u hu
      exact h hu.1 hu.2 ht
    · exact h he' het ht
  rcases hb.eq_or_lt with rfl | hb'
  · apply hw.pairComparison_pi_of_eventually hσ
    filter_upwards [Ioo_mem_nhdsLT heb] with t ht
    exact left ht.1 ht.2
  · exact left heb hb'

theorem pos_pos_of_differential (hD : Differential V w)
    (he : 0 ≤ e) (heb : e < b) (hb : b ≤ π) : PairComparison V w 1 1 e b := by
  refine hw.equal_sign_of_interior_angles abs_one ?_ he heb hb
  intro u v hu huv hv
  exact hw.pairComparison_of_interior ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩ abs_one abs_one
    (fun _ _ hr hs => hw.pos_pos_interior hD hu huv hv hr hs)

theorem differential_iff_pos_pos :
    Differential V w ↔
      ∀ ⦃e b : ℝ⦄, 0 ≤ e → e < b → b ≤ π → PairComparison V w 1 1 e b :=
  ⟨fun hD _ _ => hw.pos_pos_of_differential hD, fun h =>
    hw.differential_of_pos_pos fun _ _ he heb hb => h he.le heb hb.le⟩

end Candidate

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect

namespace SaturatedPrice

open Real Set

variable {P V σ μ τ e a b r s : ℝ} {w : ℝ → ℝ → ℝ}

theorem Δ_sub (σ μ τ e a b : ℝ) :
    Δ σ τ e b - Δ σ μ e a = Δ μ τ a b :=
  sub_sub_sub_cancel_right _ _ _

theorem dist_chordMark (φ ψ e b r s : ℝ) :
    dist (chordMark φ e r) (chordMark ψ b s) = markDistance (ψ - φ) e b r s := by
  calc
    _ = ‖Complex.exp (φ * Complex.I) * (chordMark φ e r - chordMark ψ b s)‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, dist_eq_norm]
    _ = _ := by
      rw [mul_sub, exp_mul_chordMark_self, exp_mul_chordMark, markDistance, neg_sub]

theorem AdmissiblePair.exists_markDistance_add (p : AdmissiblePair σ μ e a)
    (q : AdmissiblePair μ τ a b) (he : 0 < e) (hb : b < π)
    (hr : r ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ∃ t ∈ Ioo (-1 : ℝ) 1,
      markDistance (Δ σ μ e a) e a r t + markDistance (Δ μ τ a b) a b t s =
        markDistance (Δ σ τ e b) e b r s := by
  have h₁ : |Δ σ μ e a - 0| ≤ a - e := by rw [sub_zero]; exact p.gap
  have h₂ : |Δ σ τ e b - Δ σ μ e a| ≤ b - a := by rw [Δ_sub]; exact q.gap
  obtain ⟨t, ht, hseg⟩ := exists_middle_chordMark he p.lt q.lt hb h₁ h₂ hr hs
  refine ⟨t, ht, ?_⟩
  have h := dist_add_dist_of_mem_segment (openSegment_subset_segment ℝ _ _ hseg)
  simpa only [dist_chordMark, sub_zero, Δ_sub] using h

theorem PairComparison.trans_interior (h₁ : PairComparison V w σ μ e a)
    (h₂ : PairComparison V w μ τ a b) (p : AdmissiblePair σ μ e a)
    (q : AdmissiblePair μ τ a b) (he : 0 < e) (hb : b < π)
    (hr : r ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    J w σ e r - J w τ b s ≤ V * markDistance (Δ σ τ e b) e b r s := by
  obtain ⟨t, ht, hadd⟩ := p.exists_markDistance_add q he hb hr hs
  have ht' := Ioo_subset_Icc_self ht
  have h := add_le_add (h₁ r (Ioo_subset_Icc_self hr) t ht')
    (h₂ t ht' s (Ioo_subset_Icc_self hs))
  rwa [sub_add_sub_cancel, ← mul_add, hadd] at h

theorem match_between (he : 0 < e) (heb : e < b) (hb : b < π)
    (hg : sin e + sin b < b - e) :
    ∃ a ∈ Ioo e b, b - sin b = a + sin a := by
  have hp := sin_pos_of_pos_of_lt_pi (he.trans heb) hb
  have h1 : e + sin e < b - sin b := by linarith
  have h2 : b - sin b < b + sin b := by linarith
  obtain ⟨a,ha,heq⟩ := intermediate_value_Icc heb.le
    (f:=fun x => x + sin x) (by fun_prop) (show b - sin b ∈ Icc _ _ from ⟨h1.le,h2.le⟩)
  refine ⟨a,⟨lt_of_le_of_ne ha.1 ?_,lt_of_le_of_ne ha.2 ?_⟩,heq.symm⟩
  · exact fun h => h1.ne (h.symm ▸ heq)
  · exact fun h => h2.ne (h ▸ heq.symm)

theorem Candidate.neg_pos_interior (hw : Candidate V w) (hD : Differential V w)
    (hC : Corner V w) (he : 0 < e) (heb : e < b) (hb : b < π)
    (hg : sin e + sin b < b - e)
    (hr : r ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    J w (-1) e r - J w 1 b s ≤ V * markDistance (Δ (-1) 1 e b) e b r s := by
  obtain ⟨a, ⟨hea, hab⟩, hm⟩ := match_between he heb hb hg
  have ha : a ∈ Ioo 0 π := ⟨he.trans hea, hab.trans hb⟩
  have p := (AdmissiblePair.pos_pos he.le hea ha.2.le).neg
  have q := AdmissiblePair.matched ha ⟨hab, hb⟩ hm
  have h₁ := (hw.pos_pos_of_differential hD he.le hea ha.2.le).neg
  have h₂ := hC.matched ha ⟨hab, hb⟩ hm
  exact h₁.trans_interior h₂ p q he hb hr hs

theorem Candidate.neg_pos_of_lt (hw : Candidate V w) (hD : Differential V w)
    (hC : Corner V w) (he : 0 < e) (heb : e < b) (hb : b < π)
    (hg : sin e + sin b < b - e) : PairComparison V w (-1) 1 e b :=
  hw.pairComparison_of_interior ⟨he, heb.trans hb⟩ ⟨he.trans heb, hb⟩
    ((abs_neg _).trans abs_one) abs_one
    (fun _ _ hr hs => hw.neg_pos_interior hD hC he heb hb hg hr hs)

theorem Candidate.localComparison_iff (hw : Candidate V w) :
    LocalComparison V w ↔ Differential V w ∧ Corner V w := by
  refine ⟨fun h => (h.passes hw).2, ?_⟩
  rintro ⟨hD, hC⟩
  exact localComparison_iff_corner.mpr
    ⟨hC, hw.differential_iff_pos_pos.mp hD, fun _ _ => hw.neg_pos_of_lt hD hC⟩

theorem Passes.localComparison (h : Passes V w) : LocalComparison V w :=
  h.1.localComparison_iff.mpr h.2

end SaturatedPrice

end DelaunayDirect

end

-- 在半区间上构造价格函数，再关于 (π/2,0) 反射。
noncomputable section
namespace PlaneProfile
open Real Set MeasureTheory Filter
open scoped Topology NNReal

def taper (a : ℝ) := sin (min a (π/2)) ^ 5

def W (q : ℝ → ℝ) (a r : ℝ) :=
  r + taper (π-a) * (q (max r 0) - max r 0) - taper a * (q (max (-r) 0) - max (-r) 0)

def front (t v p x c : ℝ) : Prop :=
  0 ≤ c*v+c*(c-t)*p-1+x*(1-c*t)*√(1.5948^2-p^2)

def back (t v p x c : ℝ) : Prop :=
  0 ≤ -x+(1+c*t)*√(1.5948^2-(1+x^5*(p-1))^2)+c*x^4*((c+t)*(p-1)-6*(v-t))

def Safe (t v p : ℝ) : Prop :=
  ∀ x c : ℝ, 0 ≤ x → 0 ≤ c → x^2+c^2 = 1 → front t v p x c ∧ back t v p x c

structure Shape (q : ℝ → ℝ) : Prop where
  zero : q 0 = 0
  one : q 1 = 1
  lower : ∀ t ∈ Icc (0:ℝ) 1, t ≤ q t
  lip : ∀ t s : ℝ, |q t - q s| ≤ 1.5948 * |t-s|
  regular : ∀ᵐ t : ℝ, t ∈ Ioo 0 1 →
    ∃ p : ℝ, |p| ≤ 1.5948 ∧ HasDerivAt q p t ∧ Safe t (q t) p

variable {q : ℝ → ℝ} {a r s t : ℝ}

theorem taper_hi (h : π/2 ≤ a) : taper a = 1 := by
  rw [taper,min_eq_right h,sin_pi_div_two,one_pow]

theorem taper_lo (h : a ≤ π/2) : taper a = sin a ^ 5 := by
  rw [taper,min_eq_left h]

theorem taper_mem (ha : 0 ≤ a) : taper a ∈ Icc (0:ℝ) 1 := by
  have h := sin_nonneg_of_nonneg_of_le_pi (le_min ha pi_div_two_pos.le)
    ((min_le_right _ _).trans (by linarith [pi_pos] : π/2 ≤ π))
  exact ⟨pow_nonneg h _,pow_le_one₀ h (sin_le_one _)⟩

theorem taper_mono (ha : 0 ≤ a) (hab : a ≤ t) : taper a ≤ taper t := by
  have hm := le_min ha pi_div_two_pos.le
  exact pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hm
    ((min_le_right _ _).trans (by linarith [pi_pos] : π/2 ≤ π)))
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ min a (π/2))
        (min_le_right _ _) (min_le_min_right _ hab)) _

theorem reflectW (q : ℝ → ℝ) (a r : ℝ) : W q (π-a) (-r) = - W q a r := by
  simp only [W,sub_sub_cancel,neg_neg]
  ring

theorem Wpos (h : Shape q) (a : ℝ) (hr : 0 ≤ r) :
    W q a r = r+taper (π-a)*(q r-r) := by
  simp [W,max_eq_left hr,max_eq_right (neg_nonpos.mpr hr),h.zero]

theorem Wneg (h : Shape q) (a : ℝ) (hr : 0 ≤ r) :
    W q a (-r) = -r-taper a*(q r-r) := by
  simp [W,max_eq_left hr,max_eq_right (neg_nonpos.mpr hr),h.zero]

theorem Wanti (h : Shape q) (hr : r ∈ Icc (-1:ℝ) 1) :
    AntitoneOn (fun a => W q a r) (Ioo 0 π) := by
  intro a ha b hb hab
  change W _ _ _ ≤ W _ _ _
  rcases le_total 0 r with h0|h0
  · rw [Wpos h _ h0,Wpos h _ h0]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (taper_mono (sub_nonneg.mpr hb.2.le) (sub_le_sub_left hab π))
      (sub_nonneg.mpr (h.lower _ ⟨h0,hr.2⟩))) _
  have hr' : -r ∈ Icc (0:ℝ) 1 := ⟨neg_nonneg.mpr h0,by linarith [hr.1]⟩
  have he := fun a => Wneg h a hr'.1
  simp only [neg_neg] at he
  rw [he,he]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (taper_mono ha.1.le hab)
    (sub_nonneg.mpr (h.lower _ hr'))) _

theorem blend (h : Shape q) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (r s : ℝ) :
    |(r+u*(q r-r))-(s+u*(q s-s))| ≤ 1.5948*|r-s| := by
  rw [show (r+u*(q r-r))-(s+u*(q s-s)) = (1-u)*(r-s)+u*(q r-q s) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.2),abs_of_nonneg hu.1]
  linarith only [mul_le_mul_of_nonneg_left (h.lip r s) hu.1,
    mul_nonneg (sub_nonneg.mpr hu.2) (abs_nonneg (r-s))]

theorem Wlip (h : Shape q) (ha : a ∈ Ioo 0 π) (r s : ℝ) :
    |W q a r - W q a s| ≤ 1.5948*|r-s| := by
  have pos : ∀ x y, 0 ≤ x → 0 ≤ y → |W q a x-W q a y| ≤ 1.5948*|x-y| := by
    intro x y hx hy
    rw [Wpos h _ hx,Wpos h _ hy]
    exact blend h (taper_mem (sub_nonneg.mpr ha.2.le)) x y
  have neg : ∀ x y, x ≤ 0 → y ≤ 0 → |W q a x-W q a y| ≤ 1.5948*|x-y| := by
    intro x y hx hy
    have e := fun z (hz : z ≤ 0) => Wneg h a (neg_nonneg.mpr hz)
    simp only [neg_neg] at e
    rw [e x hx,e y hy]
    have b := blend h (taper_mem ha.1.le) (-x) (-y)
    rw [neg_sub_neg,abs_sub_comm y] at b
    convert b using 1
    rw [← abs_neg (x - _ - _)]
    congr 1
    ring
  have both : ∀ x y, x ≤ 0 → 0 ≤ y → |W q a x-W q a y| ≤ 1.5948*|x-y| := by
    intro x y hx hy
    refine (abs_sub_le _ (W q a 0) _).trans ((add_le_add (neg x 0 hx le_rfl)
        (pos 0 y le_rfl hy)).trans ?_)
    rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonpos (sub_nonpos.mpr hy),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith
  rcases le_total r 0 with hr|hr <;> rcases le_total s 0 with hs|hs
  · exact neg _ _ hr hs
  · exact both _ _ hr hs
  · rw [abs_sub_comm,abs_sub_comm r]
    exact both _ _ hs hr
  exact pos _ _ hr hs

theorem Wlocal (h : Shape q) : LocallyLipschitz (Function.uncurry (W q)) := by
  have lq : LipschitzWith (1.5948:ℝ≥0) q := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq]
    simpa using (show |q x - q y| ≤ ↑(1.5948:ℝ≥0)*|x-y| by norm_num; linarith only [h.lip x y])
  have t₀ : LocallyLipschitz taper :=
    (show ContDiff ℝ 1 (fun a : ℝ => sin a ^ 5) by fun_prop).locallyLipschitz.comp
      (LocallyLipschitz.id.min (LocallyLipschitz.const (π/2)))
  have m : LocallyLipschitz (fun x : ℝ => q (max x 0) - max x 0) :=
    ((lq.locallyLipschitz.sub LocallyLipschitz.id).comp (LocallyLipschitz.id.max_const 0))
  have mul : LocallyLipschitz (fun x : ℝ × ℝ => x.1*x.2) :=
    (show ContDiff ℝ 1 (fun x : ℝ × ℝ => x.1*x.2) by fun_prop).locallyLipschitz
  have x := (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) by fun_prop).locallyLipschitz
  have y := (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.2) by fun_prop).locallyLipschitz
  have nx := (show ContDiff ℝ 1 (fun p : ℝ × ℝ => π-p.1) by fun_prop).locallyLipschitz
  have ny := (show ContDiff ℝ 1 (fun p : ℝ × ℝ => -p.2) by fun_prop).locallyLipschitz
  exact (y.add (mul.comp ((t₀.comp nx).prodMk (m.comp y)))).sub
    (mul.comp ((t₀.comp x).prodMk (m.comp ny)))

open DelaunayDirect.SaturatedPrice

theorem candidate (h : Shape q) : Candidate 1.5948 (W q) := by
  refine ⟨by constructor <;> norm_num,(Wlocal h).locallyLipschitzOn,fun _ hr => Wanti h hr,?_⟩
  intro a ha
  refine ⟨by rw [Wneg h a zero_le_one,h.one];ring,by rw [Wpos h a zero_le_one,h.one];ring,?_⟩
  intro r _ s _
  rw [slope_def_field,abs_div]
  rcases eq_or_ne s r with e|e
  · subst s; norm_num
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr e))).mpr (Wlip h ha s r)

def Flow (q : ℝ → ℝ) (a r : ℝ) : Prop :=
  ∃ d p : ℝ, HasDerivAt (fun b => W q b r) d a ∧ HasDerivAt (W q a) p r ∧
  0 ≤ 1.5948^2-p^2 ∧
  1 - cos a * W q a r - sin a * d + cos a * (r-cos a)*p ≤
    sin a*(1-cos a*r)*√(1.5948^2-p^2)

theorem reflFlow (h : Flow q (π-a) (-r)) : Flow q a r := by
  obtain ⟨d,p,hd,hp,hb,he⟩ := h
  rw [reflectW,sin_pi_sub,cos_pi_sub] at he
  refine ⟨d,p,?_,?_,hb,by linarith only [he]⟩
  · have hh := (hd.comp a ((hasDerivAt_id' a).const_sub π)).neg
    rw [mul_neg_one,neg_neg] at hh
    exact hh.congr_of_eventuallyEq (.of_forall fun u => by
      change W q u r = - W q (π-u) (-r)
      rw [reflectW,neg_neg])
  · have hh := (hp.comp r (hasDerivAt_id' r).neg).neg
    rw [mul_neg_one,neg_neg] at hh
    exact hh.congr_of_eventuallyEq (.of_forall fun u => by
      change W q a u = - W q (π-a) (-u)
      rw [reflectW,neg_neg])

def SmoothAt (q : ℝ → ℝ) (r : ℝ) : Prop :=
  r ∈ Ioo (0:ℝ) 1 → ∃ p : ℝ, |p| ≤ 1.5948 ∧ HasDerivAt q p r ∧ Safe r (q r) p

theorem cap {p : ℝ} (hp : |p| ≤ 1.5948) : 0 ≤ 1.5948^2-p^2 :=
  sub_nonneg.mpr (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp 2)

set_option maxHeartbeats 900000 in
theorem basicFlow (h : Shape q) (ha : a ∈ Ioo 0 (π/2)) (ht : t ∈ Ioo (0:ℝ) 1)
    (ht' : SmoothAt q t) : Flow q a t ∧ Flow q a (-t) := by
  obtain ⟨p,hp,hd,hs⟩ := ht' ht
  have hx := sin_nonneg_of_nonneg_of_le_pi ha.1.le
    (show a ≤ π by linarith [ha.2,pi_pos])
  have hc := cos_nonneg_of_mem_Icc (show a ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [ha.1,pi_pos],ha.2.le⟩)
  have he : ∀ b u : ℝ, b < π/2 → 0 ≤ u → W q b u = q u := by
    intro b u hb hu
    rw [Wpos h b hu,taper_hi (show π/2 ≤ π-b by linarith)]
    ring
  obtain ⟨hf,hb⟩ := hs _ _ hx hc (sin_sq_add_cos_sq a)
  constructor
  · refine ⟨0,p,?_,?_,cap hp,?_⟩
    · exact (hasDerivAt_const a (q t)).congr_of_eventuallyEq
        ((gt_mem_nhds ha.2).mono fun b hb => he b t hb ht.1.le)
    · exact hd.congr_of_eventuallyEq
        ((lt_mem_nhds ht.1).mono fun u hu => he a u ha.2 (le_of_lt hu))
    · rw [he a t ha.2 ht.1.le]
      unfold front at hf
      linarith only [hf]
  have hbnd : |1+sin a^5*(p-1)| ≤ 1.5948 := by
    have hl : sin a ^ 5 ≤ 1 := pow_le_one₀ hx (sin_le_one _)
    have hn := pow_nonneg hx 5
    rw [abs_le] at hp ⊢
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hp.1 hn,mul_le_mul_of_nonneg_left hp.2 hn]
  refine ⟨-(5*sin a^4*cos a*(q t-t)),1+sin a^5*(p-1),?_,?_,cap hbnd,?_⟩
  · have H := ((((Real.hasDerivAt_sin a).pow 5).mul_const (q t-t)).const_sub (-t))
    norm_num only [Nat.cast_ofNat,Nat.reduceSub] at H
    apply H.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ha.2] with b hb
    rw [Wneg h _ ht.1.le,taper_lo (le_of_lt hb)]; rfl
  · have hm : HasDerivAt (fun z => q (-z) - -z) ((p-1)*(-1)) (-t) := by
      have hh := hd.sub (hasDerivAt_id' t)
      have hh' : HasDerivAt (fun z => q z-z) (p-1) (- -t) := by rw [neg_neg]; exact hh
      exact hh'.comp (-t) (hasDerivAt_id' (-t)).neg
    have H := (hasDerivAt_id' (-t)).sub (hm.const_mul (sin a ^ 5))
    rw [show 1 + sin a ^ 5 * (p - 1) = 1 - sin a ^ 5 * ((p-1)*(-1)) by ring]
    apply H.congr_of_eventuallyEq
    ·
      filter_upwards [gt_mem_nhds (neg_neg_of_pos ht.1)] with y hy
      have hh := Wneg h a (neg_nonneg.mpr (le_of_lt hy))
      rw [taper_lo ha.2.le,neg_neg] at hh
      exact hh
  · rw [Wneg h a ht.1.le,taper_lo ha.2.le]
    unfold back at hb
    linarith only [mul_nonneg hx hb,sin_sq_add_cos_sq a]

theorem diff (h : Shape q) : Differential 1.5948 (W q) := by
  have hs : ∀ᵐ t : ℝ, SmoothAt q t := h.regular
  have hn : ∀ᵐ t : ℝ, SmoothAt q (-t) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hs
  have hu : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  have hv : ∀ᵐ t : ℝ, t ≠ π/2 := by rw [ae_iff]; simp
  have hh : ∀ᵐ z : ℝ × ℝ, z.1 ≠ π/2 ∧ z.2 ≠ 0 ∧ SmoothAt q z.2 ∧ SmoothAt q (-z.2) :=
    (Measure.quasiMeasurePreserving_fst.ae hv).and
      (Measure.quasiMeasurePreserving_snd.ae (hu.and (hs.and hn)))
  filter_upwards [ae_restrict_of_ae hh,ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
    with z hz hm
  obtain ⟨a,r⟩ := z
  have h0 : Flow q a r := by
    obtain ⟨ha,hr,h1,h2⟩ := hz
    obtain ⟨⟨ha1,ha2⟩,⟨hr1,hr2⟩⟩ := hm
    dsimp at *
    rcases lt_or_gt_of_ne ha with he|he <;> rcases lt_or_gt_of_ne hr with h'|h'
    · simpa only [neg_neg] using (basicFlow h ⟨ha1,he⟩ ⟨neg_pos.mpr h',by linarith⟩ h2).2
    · exact (basicFlow h ⟨ha1,he⟩ ⟨h',hr2⟩ h1).1
    · exact reflFlow (basicFlow h ⟨sub_pos.mpr ha2,by linarith⟩ ⟨neg_pos.mpr h',by linarith⟩ h2).1
    exact reflFlow (basicFlow h ⟨sub_pos.mpr ha2,by linarith⟩ ⟨h',hr2⟩ h1).2
  obtain ⟨d,p,hd,hp,hb,he⟩ := h0
  dsimp only
  rw [hd.deriv,hp.deriv]
  exact ⟨hd.differentiableAt,hp.differentiableAt,hb,he⟩

-- 负位置的微分条件。各矩形分别验证根号的下界和整个表达式的下界。
structure Band where
  l : ℚ
  u : ℚ
  p : ℚ
  r : ℚ
  m : ℚ

def Band.holds (b : Band) (t v p : ℝ) : Prop :=
  ↑b.l ≤ t ∧ t ≤ ↑b.u ∧ ↑b.p ≤ p ∧ p ≤ ↑b.r ∧ v-t ≤ ↑b.m

def Band.good (b : Band) : Prop :=
  ∀ t v p x c : ℝ, b.holds t v p → 0 ≤ x → 0 ≤ c → x^2+c^2 = 1 → back t v p x c

def across {α : Type} (g : ℚ → α → Bool) (right : α → ℚ) (v : ℚ) : ℚ → List α → Bool
  | a, [] => decide (v ≤ a)
  | a, x::xs => g a x && across g right v (right x) xs

theorem across_sound {α : Type} {g : ℚ → α → Bool} {right : α → ℚ} {v a : ℚ}
    {xs : List α} (P : ℝ → Prop) (step : ∀ l z, g l z = true →
    ∀ x : ℝ, ↑l ≤ x → x ≤ ↑(right z) → P x)
    (h : across g right v a xs = true) (x : ℝ) (hx : ↑a ≤ x) (hx' : x < ↑v) : P x := by
  induction xs generalizing a with
  | nil =>
    have he : v ≤ a := of_decide_eq_true h
    exact (hx'.not_ge ((show (v:ℝ) ≤ a by exact_mod_cast he).trans hx)).elim
  | cons z zs ih =>
    rw [across,Bool.and_eq_true] at h
    rcases le_total x (↑(right z)) with hh|hh
    · exact step a z h.1 _ hx hh
    exact ih h.2 hh

structure Slice where
  d : ℚ
  x : ℚ
  y : ℚ
  z : ℚ

def testSlice (b : Band) (l : ℚ) (w : Slice) : Bool :=
  let X := w.x^5
  let Y := w.y^5
  let p := b.p-1
  let r := b.r-1
  let k := (7974/5000:ℚ)^2-w.z^2
  decide (0 ≤ b.l ∧ 0 ≤ b.m ∧ 0 ≤ l ∧ 0 ≤ w.x ∧ 0 ≤ w.y ∧ 0 ≤ w.z ∧
    w.x^2+w.d^2 ≤ 1 ∧ 1 ≤ w.y^2+l^2 ∧
    (1+X*p)^2 ≤ k ∧ (1+Y*p)^2 ≤ k ∧ (1+X*r)^2 ≤ k ∧ (1+Y*r)^2 ≤ k ∧
    0 ≤ -w.y+(1+l*b.l)*w.z+w.d*w.y^4*((w.d+b.u)*min 0 p-6*b.m))

def testBand (b : Band) := across (testSlice b) Slice.d 1 0

theorem square_bound {p r y x z : ℝ} (h : x ≤ y) (h' : y ≤ z)
    (hx : (1+x*p)^2 ≤ r) (hz : (1+z*p)^2 ≤ r) : (1+y*p)^2 ≤ r := by
  rcases le_total 0 (1+y*p) with he|he <;> rcases le_total 0 p with hp|hp
  · exact (pow_le_pow_left₀ he (by nlinarith : 1+y*p ≤ 1+z*p) 2).trans hz
  · exact (pow_le_pow_left₀ he (by nlinarith : 1+y*p ≤ 1+x*p) 2).trans hx
  · nlinarith only [hx,he,mul_le_mul_of_nonneg_right h hp]
  · nlinarith only [hz,he,mul_le_mul_of_nonpos_right h' hp]

set_option maxHeartbeats 1200000 in
theorem bandSound {b : Band} {xs : List Slice} (hb0 : 0 ≤ b.l) (h : testBand b xs = true) : b.good := by
  intro t v p x c hb hx hc he
  obtain ⟨ht,hu,hp,hr,hm⟩ := hb
  have ht0 : 0 ≤ t := (show (0:ℝ) ≤ ↑b.l by exact_mod_cast hb0).trans ht
  have h1 : c ≤ 1 := by nlinarith [sq_nonneg x]
  rcases h1.eq_or_lt with eq|lt
  · have : x = 0 := by nlinarith
    subst x; simp [back];positivity
  let P := fun d => ∀ y, 0 ≤ y → 0 ≤ (d:ℝ) → y^2+d^2 = 1 → back t v p y d
  refine across_sound P ?_ h c (by simpa using hc) (by simpa using lt) _ hx hc he
  intro l w hw c hl hd x hx hc he
  unfold testSlice at hw
  dsimp only at hw
  have hw' := of_decide_eq_true hw
  have co : ∀ {u v : ℚ}, (u:ℝ) ≤ ↑v ↔ u ≤ v := fun {_ _} => Rat.cast_le
  obtain ⟨bl,bm,ll,wx,wy,wz,s1,s2,h1,h2,h3,h4,hh⟩ := hw'
  replace bl := co.mpr bl
  replace bm := co.mpr bm
  replace ll := co.mpr ll
  replace wx := co.mpr wx
  replace wy := co.mpr wy
  replace wz := co.mpr wz
  replace s1 := co.mpr s1
  replace s2 := co.mpr s2
  replace h1 := co.mpr h1
  replace h2 := co.mpr h2
  replace h3 := co.mpr h3
  replace h4 := co.mpr h4
  replace hh := co.mpr hh
  push_cast at bl bm ll wx wy wz s1 s2 h1 h2 h3 h4 hh
  have xl : (w.x:ℝ) ≤ x := by nlinarith only [s1,he,hx,wx,pow_le_pow_left₀ hc hd 2]
  have xu : x ≤ (w.y:ℝ) := by nlinarith only [s2,he,hx,wy,pow_le_pow_left₀ ll hl 2]
  have a1 := pow_le_pow_left₀ wx xl 5
  have a2 := pow_le_pow_left₀ hx xu 5
  have hL := square_bound a1 a2 h1 h2
  have hR := square_bound a1 a2 h3 h4
  rw [mul_comm (x^5)] at hL hR
  have hh' := square_bound (sub_le_sub hp (le_refl (1:ℝ))) (sub_le_sub hr (le_refl (1:ℝ))) hL hR
  rw [mul_comm _ (x^5)] at hh'
  have hy : (w.z:ℝ) ≤ √(1.5948^2-(1+x^5*(p-1))^2) :=
    Real.le_sqrt_of_sq_le (by linarith only [hh'])
  have hb0 : 0 ≤ (b.u:ℝ) := bl.trans (ht.trans hu)
  have hd0 := hc.trans hd
  have hu' : (↑w.d+↑b.u)*min 0 ((b.p:ℝ)-1) ≤ (c+t)*(p-1) := by
    exact (mul_le_mul_of_nonpos_right (add_le_add hd hu) (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (sub_le_sub hp (le_refl (1:ℝ))))
        (add_nonneg hc (bl.trans ht)))
  have hb' := sub_le_sub hu' (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 6))
  have hhi : c*x^4 ≤ (w.d:ℝ)*w.y^4 := by gcongr
  have hn : (↑w.d+↑b.u)*min 0 ((b.p:ℝ)-1)-6*↑b.m ≤ 0 :=
    sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (add_nonneg hd0 hb0) (min_le_left _ _)).trans
      (by positivity))
  refine hh.trans (add_le_add (add_le_add (neg_le_neg xu) ?_) ?_)
  · gcongr
  exact (mul_le_mul_of_nonpos_right hhi hn).trans
    (mul_le_mul_of_nonneg_left hb' (by positivity))

-- 正位置的微分条件。半角代换后验证齐次四次式在第一象限非负。

def nonneg4 (A B C D E : ℤ) := decide (0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E)

def test4 : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, a,b,c,d,e => nonneg4 a b c d e
  | n+1,a,b,c,d,e => nonneg4 a b c d e ||
    (test4 n a (4*a+b) (6*a+3*b+c) (4*a+3*b+2*c+d) (a+b+c+d+e) &&
    test4 n (a+b+c+d+e) (b+2*c+3*d+4*e) (c+3*d+6*e) (d+4*e) e)

def form4 (a b c d e x y : ℝ) := a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+e*y^4

set_option maxHeartbeats 800000 in
theorem test4_sound {n : ℕ} {a b c d e : ℤ} (h : test4 n a b c d e = true)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ form4 a b c d e x y := by
  have good : ∀ a b c d e : ℤ, nonneg4 a b c d e = true →
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ form4 a b c d e x y := by
    intro a b c d e h x y hx hy
    unfold nonneg4 at h
    rw [decide_eq_true_eq] at h
    obtain ⟨ha,hb,hc,hd,he⟩ := h
    unfold form4
    positivity
  induction n generalizing a b c d e x y with
  | zero => exact good a b c d e h x y hx hy
  | succ n ih =>
    rw [test4,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨hl,hr⟩
    · exact good a b c d e h x y hx hy
    rcases le_total y x with he|he
    · have H := ih hl (sub_nonneg.mpr he) hy
      push_cast at H
      convert H using 1
      unfold form4; ring
    have H := ih hr hx (sub_nonneg.mpr he)
    push_cast at H
    convert H using 1
    unfold form4; ring

def qtest (a b c d e : ℚ) : Bool :=
  test4 24 (a.num*b.den*c.den*d.den*e.den) (b.num*a.den*c.den*d.den*e.den)
    (c.num*a.den*b.den*d.den*e.den) (d.num*a.den*b.den*c.den*e.den)
    (e.num*a.den*b.den*c.den*d.den)

set_option maxHeartbeats 1200000 in
theorem qtest_sound {a b c d e : ℚ} (h : qtest a b c d e = true) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ form4 a b c d e x y := by
  unfold qtest at h
  have hh := test4_sound h hx hy
  have ha : 0 < (a.den:ℝ) := by exact_mod_cast a.den_pos
  have hb : 0 < (b.den:ℝ) := by exact_mod_cast b.den_pos
  have hc : 0 < (c.den:ℝ) := by exact_mod_cast c.den_pos
  have hd : 0 < (d.den:ℝ) := by exact_mod_cast d.den_pos
  have he : 0 < (e.den:ℝ) := by exact_mod_cast e.den_pos
  push_cast at hh
  apply nonneg_of_mul_nonneg_left _ (show 0 < (a.den:ℝ)*b.den*c.den*d.den*e.den by positivity)
  have hq : ∀ r : ℚ, (r.num : ℝ) = ↑r * (r.den:ℝ) := by
    intro r
    exact (div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den:ℝ) ≠ 0)).mp r.cast_def.symm
  rw [hq a,hq b,hq c,hq d,hq e] at hh
  convert hh using 1 <;> try rfl
  unfold form4;ring

def testFront (t v p y : ℚ) : Bool :=
  let a := v+(1-t)*p-1
  let b := 2*y*(1-t)
  let c := -2*p-2
  let d := 2*y*(1+t)
  let e := -v+(1+t)*p-1
  decide (0 ≤ y ∧ y^2+p^2 ≤ (7974/5000:ℚ)^2) &&
    qtest a (4*a+b) (6*a+3*b+c) (4*a+3*b+2*c+d) (a+b+c+d+e)

set_option maxHeartbeats 1400000 in
theorem frontSound {T U P Y : ℚ} (h : testFront T U P Y = true)
    {x c t v : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (he : x^2+c^2=1)
    (ht : t ≤ T) (hT : (T:ℝ) ≤ 1) (hv : (U:ℝ) = v+(↑T-t)*P) :
    front t v P x c := by
  unfold testFront at h
  dsimp only at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hy,hy'⟩,hq⟩ := h
  have hY : (0:ℝ) ≤ Y := by exact_mod_cast hy
  have hy0 : (Y:ℝ)^2+(P:ℝ)^2 ≤ ((7974:ℝ)/5000)^2 := by
    have hl : ((↑(Y^2+P^2:ℚ)):ℝ) ≤ ↑(((7974/5000:ℚ)^2)) := Rat.cast_le.mpr hy'
    push_cast at hl
    exact hl
  have hy1 : (Y:ℝ) ≤ √(1.5948^2-(P:ℝ)^2) :=
    Real.le_sqrt_of_sq_le (by linarith only [hy0])
  have h1 : c ≤ 1 := by nlinarith [sq_nonneg x]
  have h2 : x ≤ 1 := by nlinarith [sq_nonneg c]
  let z := x/(1+c)
  have hz : 0 ≤ z := by unfold z;positivity
  have hw : 0 ≤ 1-z := sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 1+c)).mpr (by linarith))
  have H := qtest_sound hq hw hz
  push_cast at H
  have hz1 : c*(1+z^2) = 1-z^2 := by
    unfold z
    field_simp
    linear_combination (1+c)*he
  have hz2 : x*(1+z^2) = 2*z := by
    unfold z
    field_simp
    linear_combination x*he
  have hf : 0 ≤ c*↑U+c*(c-↑T)*↑P-1+x*(1-c*↑T)*↑Y := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < (1+z^2)^2 by positivity)
    unfold form4 at H
    convert H using 1 <;> try rfl
    linear_combination
      ((↑U-↑T*↑P)*(1+z^2)+↑P*(c*(1+z^2)+(1-z^2))-2*z*↑T*↑Y)*hz1 +
      ((1+z^2)-c*(1+z^2)*↑T)*↑Y*hz2
  have hct : 0 ≤ 1-c*t := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (ht.trans hT) hc).trans
    (by simpa using h1))
  unfold front
  rw [hv] at hf
  linarith only [hf,mul_le_mul_of_nonneg_left hy1 (mul_nonneg hx hct),
    mul_nonneg (mul_nonneg (mul_nonneg hx hc) (sub_nonneg.mpr ht)) hY]

-- 相邻斜率递减，故每段的延长线都是全局上界。

structure Knot where
  t : ℚ
  v : ℚ
  y : ℚ

abbrev Mesh := ℕ → Knot

namespace Mesh
variable (u : Mesh) (i : ℕ)
def slopeQ := ((u (i+1)).v-(u i).v)/((u (i+1)).t-(u i).t)
def T : ℝ := (u i).t
def V : ℝ := (u i).v
def S : ℝ := slopeQ u i
def L (t : ℝ) := u.V i + (t-u.T i)*u.S i

def test (b : Band) : Bool :=
  let A := u i
  let B := u (i+1)
  let p := u.slopeQ i
  decide (A.t < B.t ∧ B.t ≤ 1 ∧ -1.5948 ≤ p ∧ p ≤ 1.5948 ∧
    (i = 0 ∨ p ≤ u.slopeQ (i-1)) ∧
    b.l ≤ A.t ∧ B.t ≤ b.u ∧ b.p ≤ p ∧ p ≤ b.r ∧
    A.v-A.t ≤ b.m ∧ B.v-B.t ≤ b.m ∧
    A.t ≤ A.v ∧ B.t ≤ B.v ∧
    1+A.v ≤ 1.07351*(1+A.t) ∧ 1+B.v ≤ 1.07351*(1+B.t)) &&
    testFront B.t B.v p A.y

structure Valid : Prop where
  inc : u.T i < u.T (i+1)
  bound : |u.S i| ≤ 1.5948
  dec : i = 0 ∨ u.S i ≤ u.S (i-1)
  safe : ∀ t ∈ Icc (u.T i) (u.T (i+1)), Safe t (u.L i t) (u.S i)
  low : ∀ t ∈ Icc (u.T i) (u.T (i+1)), t ≤ u.L i t
  high : ∀ t ∈ Icc (u.T i) (u.T (i+1)), 1+u.L i t ≤ 1.07351*(1+t)

theorem eval_left : u.L i (u.T i) = u.V i := by simp [L]
theorem eval_right (h : u.T i < u.T (i+1)) : u.L i (u.T (i+1)) = u.V (i+1) := by
  have he : u.S i = (u.V (i+1)-u.V i)/(u.T (i+1)-u.T i) := by
    unfold S V T slopeQ
    push_cast; rfl
  rw [L,he,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]
  ring

set_option maxHeartbeats 1200000 in
theorem test_sound {b : Band} (hb : b.good) (h : u.test i b = true) : u.Valid i := by
  unfold test at h
  dsimp only at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩,hf⟩ := h
  have hi : u.T i < u.T (i+1) := Rat.cast_lt.mpr h1
  have he := u.eval_right i hi
  have co : ∀ {a b : ℚ}, a ≤ b → (a:ℝ) ≤ b := fun {_ _} => Rat.cast_le.mpr
  replace h2 := co h2
  replace h3 := co h3
  replace h4 := co h4
  replace h10 := co h10
  replace h11 := co h11
  replace h14 := co h14
  replace h15 := co h15
  norm_num at h2 h3 h4 h14 h15
  push_cast at h10 h11
  refine ⟨hi,?_,h5.imp_right (fun e => co e),?_,?_,?_⟩
  · rw [abs_le]; unfold S; constructor <;> norm_num <;> assumption
  · intro t ht x c hx hc hx2
    have hv : u.V (i+1) = u.L i t+(u.T (i+1)-t)*u.S i := by
      rw [← he,L,L];ring
    refine ⟨frontSound hf hx hc hx2 ht.2 h2 hv,hb _ _ _ _ _ ?_ hx hc hx2⟩
    refine ⟨(co h6).trans ht.1,ht.2.trans (co h7),co h8,co h9,?_⟩
    change u.V i-u.T i ≤ ↑b.m at h10
    change u.V (i+1)-u.T (i+1) ≤ ↑b.m at h11
    rcases le_total (u.S i) 1 with hp|hp
    · rw [L];linarith only [h10,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.1)]
    linarith only [hv,h11,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.2)]
  · intro t ht
    have hl : u.T i ≤ u.V i := co h12
    have hr : u.T (i+1) ≤ u.V (i+1) := co h13
    rcases le_total (u.S i) 1 with hp|hp
    · rw [L] at he ⊢
      linarith only [he,hr,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.2)]
    rw [L]
    linarith only [hl,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.1)]
  · intro t ht
    have hl : 1+u.V i ≤ 1.07351*(1+u.T i) := by unfold V T;norm_num;exact h14
    have hr : 1+u.V (i+1) ≤ 1.07351*(1+u.T (i+1)) := by unfold V T;norm_num;exact h15
    rw [L] at he ⊢
    rcases le_total (u.S i) 1.07351 with hp|hp
    · linarith only [hl,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.1)]
    linarith only [he,hr,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.2)]

def batch (b : Band) (a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => u.test (a+k) b && batch b a k

theorem batch_sound {b : Band} {a k : ℕ} (hb : b.good) (h : u.batch b a k = true) :
    ∀ i, a ≤ i → i < a+k → u.Valid i := by
  induction k with
  | zero => intro i h1 h2;omega
  | succ k ih =>
    rw [batch,Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.eq_or_lt_of_le (show i ≤ a+k by omega) with e|e
    · subst i;exact u.test_sound _ hb h.1
    exact ih h.2 _ h1 e

structure Regular (n : ℕ) : Prop where
  pos : 0 < n
  left : u.T 0 = 0
  right : u.T n = 1
  zero : u.V 0 = 0
  one : u.V n = 1
  valid : ∀ i, i < n → u.Valid i

variable {u i} {n : ℕ} {x y t : ℝ}

theorem Regular.mono (h : u.Regular n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    u.T i ≤ u.T j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih => exact (ih (by omega)).trans (h.valid j (by omega)).inc.le

theorem Regular.pick (h : u.Regular n) (t : ℝ) :
    ∃ i < n, (i = 0 ∨ u.T i ≤ t) ∧ (i+1 = n ∨ t ≤ u.T (i+1)) := by
  have haux : ∀ k, 0 < k → k ≤ n →
      ∃ i < k, (i = 0 ∨ u.T i ≤ t) ∧ (i+1 = k ∨ t ≤ u.T (i+1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk hn
      by_cases e : k = 0 ∨ u.T k ≤ t
      · exact ⟨k,by omega,e,Or.inl rfl⟩
      simp only [not_or,not_le] at e
      obtain ⟨i,hi,hl,hr⟩ := ih (by omega) (by omega)
      refine ⟨i,by omega,hl,Or.inr ?_⟩
      rcases hr with he|he
      · rw [he];exact e.2.le
      exact he
  exact haux n h.pos le_rfl

theorem Regular.onSegment (h : u.Regular n) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ i < n, t ∈ Icc (u.T i) (u.T (i+1)) := by
  obtain ⟨i,hi,hl,hr⟩ := h.pick t
  refine ⟨i,hi,hl.elim (fun e => by rw [e,h.left];exact ht.1) id,?_⟩
  exact hr.elim (fun e => by rw [e,h.right];exact ht.2) id

theorem Regular.lowest (h : u.Regular n) (hi : i < n)
    (hl : i = 0 ∨ u.T i ≤ t) (hr : i+1 = n ∨ t ≤ u.T (i+1)) :
    ∀ j < n, u.L i t ≤ u.L j t := by
  have cross : ∀ k, k+1 < n →
      u.L (k+1) t-u.L k t = (t-u.T (k+1))*(u.S (k+1)-u.S k) := by
    intro k hk
    have e := u.eval_right k (h.valid k (by omega)).inc
    rw [L] at e
    rw [L,L]
    linear_combination -e
  have dec : ∀ k, k+1 < n → u.S (k+1)-u.S k ≤ 0 := by
    intro k hk
    exact sub_nonpos.mpr ((h.valid (k+1) hk).dec.resolve_left (by omega))
  intro j hj
  rcases le_total i j with h1|h1
  · induction j, h1 using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      refine (ih (by omega)).trans (sub_nonneg.mp ?_)
      rw [cross j hj]
      have he := hr.resolve_left (by omega)
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (he.trans (h.mono (by omega) (by omega)))) (dec j hj)
  have aux : ∀ k, j ≤ k → k ≤ i → u.L k t ≤ u.L j t := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro; exact le_rfl
    | succ k hjk ih =>
      intro hk
      refine le_trans (sub_nonpos.mp ?_) (ih (by omega))
      rw [cross k (by omega)]
      have he := hl.resolve_left (by omega)
      exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr ((h.mono hk hi.le).trans he)) (dec k (by omega))
  exact aux i h1 le_rfl

def Q (u : Mesh) (n : ℕ) (t : ℝ) := sInf {v | ∃ j < n, u.L j t = v}

theorem Regular.minLine (h : u.Regular n) (t : ℝ) :
    ∃ i < n, u.Q n t = u.L i t ∧ ∀ j < n, u.L i t ≤ u.L j t := by
  obtain ⟨i,hi,hl,hr⟩ := h.pick t
  have e := h.lowest hi hl hr
  refine ⟨i,hi,?_,e⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨i,hi,rfl⟩,?_⟩
  rintro v ⟨j,hj,rfl⟩
  exact e j hj

theorem Regular.support (h : u.Regular n) (hi : i < n) (t : ℝ) :
    u.Q n t ≤ u.L i t := by
  obtain ⟨_,_,e,hl⟩ := h.minLine t
  exact e.trans_le (hl i hi)

theorem Regular.eqLine (h : u.Regular n) (hi : i < n) (ht : t ∈ Icc (u.T i) (u.T (i+1))) :
    u.Q n t = u.L i t := by
  obtain ⟨j,hj,e,_⟩ := h.minLine t
  exact le_antisymm (h.support hi t)
    ((h.lowest hi (Or.inr ht.1) (Or.inr ht.2) j hj).trans_eq e.symm)

theorem Regular.atKnot (h : u.Regular n) (hi : i ≤ n) : u.Q n (u.T i) = u.V i := by
  rcases hi.eq_or_lt with e|e
  · obtain ⟨k,hk⟩ : ∃ k, i = k+1 := ⟨i-1,by have := h.pos;omega⟩
    rw [hk]
    have hki : k < n := by omega
    exact (h.eqLine hki ⟨(h.valid k hki).inc.le,le_rfl⟩).trans (u.eval_right k (h.valid k hki).inc)
  exact (h.eqLine e ⟨le_rfl,(h.valid i e).inc.le⟩).trans (u.eval_left i)

theorem Regular.lip (h : u.Regular n) (t s : ℝ) :
    u.Q n t-u.Q n s ≤ 1.5948*|t-s| := by
  obtain ⟨i,hi,he,_⟩ := h.minLine s
  refine (sub_le_sub (h.support hi t) he.ge).trans ?_
  rw [show u.L i t - u.L i s = u.S i*(t-s) by unfold L;ring]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h.valid i hi).bound (abs_nonneg _)

theorem Regular.shape (h : u.Regular n) : Shape (u.Q n) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [h.left,h.zero] using h.atKnot (Nat.zero_le _)
  · simpa only [h.right,h.one] using h.atKnot le_rfl
  · intro t ht
    obtain ⟨i,hi,hit⟩ := h.onSegment ht
    rw [h.eqLine hi hit]
    exact (h.valid i hi).low t hit
  · intro t s
    apply abs_sub_le_iff.mpr
    exact ⟨h.lip t s,by rw [abs_sub_comm];exact h.lip s t⟩
  have he : ∀ᵐ t : ℝ, t ∉ Set.range u.T := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_mem_eq] using (Set.countable_range u.T).measure_zero (volume : Measure ℝ)
  filter_upwards [he] with t hn
  intro ht
  obtain ⟨i,hi,hit⟩ := h.onSegment (Ioo_subset_Icc_self ht)
  refine ⟨u.S i,(h.valid i hi).bound,?_,?_⟩
  · have he : HasDerivAt (u.L i) (u.S i) t := by
      simpa only [one_mul] using! (((hasDerivAt_id' t).sub_const (u.T i)).mul_const
        (u.S i)).const_add (u.V i)
    apply he.congr_of_eventuallyEq
    have h1 := lt_of_le_of_ne hit.1 (fun e => hn ⟨i,e⟩)
    have h2 := lt_of_le_of_ne hit.2 (fun e => hn ⟨i+1,e.symm⟩)
    filter_upwards [Icc_mem_nhds h1 h2] with x hx
    exact h.eqLine hi hx
  rw [h.eqLine hi hit]
  exact (h.valid i hi).safe t hit

theorem Regular.high (h : u.Regular n) (ht : t ∈ Icc (0:ℝ) 1) :
    1+u.Q n t ≤ 1.07351*(1+t) := by
  obtain ⟨i,hi,hit⟩ := h.onSegment ht
  rw [h.eqLine hi hit]
  exact (h.valid i hi).high t hit

theorem Regular.chord (h : u.Regular n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) (x y : ℝ) :
    a*u.Q n x + b*u.Q n y ≤ u.Q n (a*x+b*y) := by
  obtain ⟨i,hi,he,_⟩ := h.minLine (a*x+b*y)
  rw [he]
  refine (add_le_add (mul_le_mul_of_nonneg_left (h.support hi x) ha)
    (mul_le_mul_of_nonneg_left (h.support hi y) hb)).trans_eq ?_
  unfold L
  linear_combination (u.V i-u.T i*u.S i)*hab

end Mesh

-- 配对角度的间距与正弦之比。

def frac (k : ℝ) := k/(1+k)^2

theorem frac_upper {k l : ℝ} (hk : k ∈ Icc (0:ℝ) 1) (hl : 0 ≤ l) :
    frac l ≤ frac k + (1-k)/(1+k)^3*(l-k) := by
  have hk0 := hk.1
  have hp : 0 < (1+k)^3*(1+l)^2 := by positivity
  have he : 0 ≤ (k-l)^2*(2+(1-k)*l) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hk.2) hl))
  unfold frac
  field_simp
  linarith only [he]

theorem frac_interp {a b k l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hk : k ∈ Icc (0:ℝ) 1) (hl : l ∈ Icc (0:ℝ) 1) :
    a*frac k+b*frac l ≤ frac (a*k+b*l) := by
  have hm : a*k+b*l ∈ Icc (0:ℝ) 1 :=
    (convex_Icc (0:ℝ) 1) hk hl ha hb he
  have hh := add_le_add (mul_le_mul_of_nonneg_left (frac_upper hm hk.1) ha)
    (mul_le_mul_of_nonneg_left (frac_upper hm hl.1) hb)
  refine hh.trans_eq ?_
  linear_combination (frac (a*k+b*l) - (1-(a*k+b*l))/(1+(a*k+b*l))^3*(a*k+b*l))*he

theorem frac_cmp {k l : ℝ} (hk : k ∈ Icc (0:ℝ) 1) (hl : 0 ≤ l)
    (he : frac k ≤ frac l) : k ≤ l := by
  by_contra! hlt
  have h0 := hk.1
  have h1 : l < 1 := hlt.trans_le hk.2
  have hm : 0 < (k-l)*(1-k*l) := mul_pos (sub_pos.mpr hlt)
    (sub_pos.mpr ((mul_le_of_le_one_left hl hk.2).trans_lt h1))
  unfold frac at he
  field_simp at he
  linarith only [hm,he]

theorem sinc_int (l : ℝ) : sinc l = ∫ u in (0:ℝ)..1, cos (u*l) := by
  by_cases hl : l = 0
  · simp [hl]
  rw [intervalIntegral.integral_comp_mul_right _ hl,integral_cos,sinc_of_ne_zero hl]
  simp [div_eq_mul_inv,mul_comm]

theorem sinc_interp {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hx : x ∈ Icc (0:ℝ) (π/2)) (hy : y ∈ Icc (0:ℝ) (π/2)) :
    a*sinc x+b*sinc y ≤ sinc (a*x+b*y) := by
  have hc (d : ℝ) : IntervalIntegrable (fun t => cos (t*d)) volume 0 1 :=
    (show Continuous (fun t : ℝ => cos (t*d)) by fun_prop).intervalIntegrable _ _
  rw [sinc_int,sinc_int,sinc_int,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      ((hc _).const_mul _) ((hc _).const_mul _)]
  apply intervalIntegral.integral_mono_on zero_le_one
    (((hc _).const_mul _).add ((hc _).const_mul _)) (hc _)
  intro t ht
  have hh {z : ℝ} (hz : z ∈ Icc (0:ℝ) (π/2)) : t*z ∈ Icc (-(π/2)) (π/2) :=
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans (mul_nonneg ht.1 hz.1),
      (mul_le_of_le_one_left hz.1 ht.2).trans hz.2⟩
  rw [show t*(a*x+b*y)=a*(t*x)+b*(t*y) by ring]
  exact strictConcaveOn_cos_Icc.concaveOn.2 (hh hx) (hh hy) ha hb he

theorem cos_interp {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    cos (a*x+b*y) ≤ a*cos x+b*cos y+(y-x)^2/8 := by
  have hconv : ConvexOn ℝ univ (fun z => cos z+z^2/2) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f':=fun z => -sin z+z)
      (f'':=fun z => -cos z+1) convex_univ (by fun_prop) ?_ ?_ ?_
    · intro z _
      apply HasDerivAt.hasDerivWithinAt
      have hd := (hasDerivAt_cos z).add (((hasDerivAt_id' z).pow 2).div_const 2)
      convert hd using 1 <;> first | rfl | (norm_num <;> ring)
    · exact fun z _ => ((hasDerivAt_sin z).neg.add (hasDerivAt_id' z)).hasDerivWithinAt
    · intro z _; linarith [cos_le_one z]
  have h := hconv.2 (mem_univ x) (mem_univ y) ha hb he
  simp only [smul_eq_mul] at h
  have hp : a*b ≤ 1/4 := by nlinarith [sq_nonneg (a-b),congrArg (fun z => z^2) he]
  have ht : a*x^2+b*y^2-(a*x+b*y)^2=a*b*(y-x)^2 := by
    linear_combination -(a*x^2+b*y^2)*he
  linarith only [h,ht,mul_le_mul_of_nonneg_right hp (sq_nonneg (y-x))]

def adom (l : ℝ) := l ∈ Icc (0:ℝ) (π/2)

def Matched (l k : ℝ) : Prop :=
  adom l ∧ k ∈ Icc (0:ℝ) 1 ∧ 2*(1+cos l)*frac k + sinc l ^ 2 = 1

set_option maxHeartbeats 1000000 in
theorem frac_bound {x y k l s t c d a b r : ℝ}
    (hx : adom x) (hy : adom y) (hk : k ∈ Icc (0:ℝ) 1) (hl : l ∈ Icc (0:ℝ) 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : s ≤ sinc x) (hv : t ≤ sinc y)
    (hc : c ≤ cos x) (hd : d ≤ cos y)
    (h1 : 1 ≤ 2*(1+c)*frac k+s^2) (h2 : 1 ≤ 2*(1+d)*frac l+t^2)
    (h3 : (s-t)^2 ≤ 2*(c-d)*(frac l-frac k))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hm : Matched (a*x+b*y) r) : r ≤ a*k+b*l := by
  have h4 : a*c+b*d ≤ cos (a*x+b*y) :=
    (add_le_add (mul_le_mul_of_nonneg_left hc ha) (mul_le_mul_of_nonneg_left hd hb)).trans
      (strictConcaveOn_cos_Icc.concaveOn.2
        ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hx.1,hx.2⟩
        ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hy.1,hy.2⟩ ha hb he)
  have h5 : a*s+b*t ≤ sinc (a*x+b*y) :=
    (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)).trans
      (sinc_interp ha hb he hx hy)
  have h6 : 1 ≤ 2*(1+(a*c+b*d))*(a*frac k+b*frac l)+(a*s+b*t)^2 := by
    have hh := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    have eq : 2*(1+(a*c+b*d))*(a*frac k+b*frac l)+(a*s+b*t)^2 =
        a*(2*(1+c)*frac k+s^2)+b*(2*(1+d)*frac l+t^2)+
          a*b*(2*(c-d)*(frac l-frac k)-(s-t)^2) := by
      linear_combination (2*(a*c*frac k+b*d*frac l)+a*s^2+b*t^2)*he
    rw [eq]
    linarith only [he,hh,mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr h3)]
  have hk0 := hk.1
  have hl0 := hl.1
  have he1 : 0 < 2*(1+cos (a*x+b*y)) := by
    have hp := cos_nonneg_of_mem_Icc
      (show a*x+b*y ∈ Icc (-(π/2)) (π/2) from
        ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hm.1.1,hm.1.2⟩)
    positivity
  apply frac_cmp hm.2.1 (by positivity)
  apply le_of_mul_le_mul_left _ he1
  have ht1 := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right h4 1) zero_le_two)
    (frac_interp ha hb he hk hl) (by unfold frac; positivity) he1.le
  linarith only [hm.2.2,h6,ht1,pow_le_pow_left₀ (by positivity) h5 2]

-- 用导数符号递推证明交错的 Taylor 上下界。

private theorem inc_of_posDeriv {f g : ℝ → ℝ} (h : ∀ x : ℝ, HasDerivAt f (g x) x)
    (h0 : f 0 = 0) (hg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Ici (0:ℝ))
    (continuous_iff_continuousAt.mpr fun x => (h x).continuousAt).continuousOn
    (fun x _ => (h x).hasDerivWithinAt) (fun x hx => hg x (interior_subset hx))
  exact h0.ge.trans (hm (Set.mem_Ici.mpr (le_refl (0:ℝ))) ht ht)

def err1 (x : ℝ) := (x)-sin x
set_option maxHeartbeats 1600000 in
theorem err1_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err1 x := by
  exact sub_nonneg.mpr (sin_le hx)
def err2 (x : ℝ) := cos x-(1-x^2/2)
set_option maxHeartbeats 1600000 in
theorem err2_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err2 x := by
  apply inc_of_posDeriv (g:=err1) _ (by norm_num [err2]) err1_ok hx
  intro x
  have h := (hasDerivAt_cos x).sub ((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2))
  convert h using 1 <;> first | rfl | (unfold err1; norm_num;ring)
def err3 (x : ℝ) := sin x-(x-x^3/6)
set_option maxHeartbeats 1600000 in
theorem err3_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err3 x := by
  apply inc_of_posDeriv (g:=err2) _ (by norm_num [err3]) err2_ok hx
  intro x
  have h := (hasDerivAt_sin x).sub ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6))
  convert h using 1 <;> first | rfl | (unfold err2; norm_num;ring)
def err4 (x : ℝ) := (1-x^2/2+x^4/24)-cos x
set_option maxHeartbeats 1600000 in
theorem err4_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err4 x := by
  apply inc_of_posDeriv (g:=err3) _ (by norm_num [err4]) err3_ok hx
  intro x
  have h := (((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (hasDerivAt_cos x)
  convert h using 1 <;> first | rfl | (unfold err3; norm_num;ring)
def err5 (x : ℝ) := (x-x^3/6+x^5/120)-sin x
set_option maxHeartbeats 1600000 in
theorem err5_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err5 x := by
  apply inc_of_posDeriv (g:=err4) _ (by norm_num [err5]) err4_ok hx
  intro x
  have h := (((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (hasDerivAt_sin x)
  convert h using 1 <;> first | rfl | (unfold err4; norm_num;ring)
def err6 (x : ℝ) := cos x-(1-x^2/2+x^4/24-x^6/720)
set_option maxHeartbeats 1600000 in
theorem err6_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err6 x := by
  apply inc_of_posDeriv (g:=err5) _ (by norm_num [err6]) err5_ok hx
  intro x
  have h := (hasDerivAt_cos x).sub ((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720))
  convert h using 1 <;> first | rfl | (unfold err5; norm_num;ring)
def err7 (x : ℝ) := sin x-(x-x^3/6+x^5/120-x^7/5040)
set_option maxHeartbeats 1600000 in
theorem err7_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err7 x := by
  apply inc_of_posDeriv (g:=err6) _ (by norm_num [err7]) err6_ok hx
  intro x
  have h := (hasDerivAt_sin x).sub ((((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040))
  convert h using 1 <;> first | rfl | (unfold err6; norm_num;ring)
def err8 (x : ℝ) := (1-x^2/2+x^4/24-x^6/720+x^8/40320)-cos x
set_option maxHeartbeats 1600000 in
theorem err8_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err8 x := by
  apply inc_of_posDeriv (g:=err7) _ (by norm_num [err8]) err7_ok hx
  intro x
  have h := (((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (hasDerivAt_cos x)
  convert h using 1 <;> first | rfl | (unfold err7; norm_num;ring)
def err9 (x : ℝ) := (x-x^3/6+x^5/120-x^7/5040+x^9/362880)-sin x
set_option maxHeartbeats 1600000 in
theorem err9_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err9 x := by
  apply inc_of_posDeriv (g:=err8) _ (by norm_num [err9]) err8_ok hx
  intro x
  have h := (((((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)).add (((hasDerivAt_id' x).pow 9).div_const 362880)).sub (hasDerivAt_sin x)
  convert h using 1 <;> first | rfl | (unfold err8; norm_num;ring)
def err10 (x : ℝ) := cos x-(1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800)
set_option maxHeartbeats 1600000 in
theorem err10_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err10 x := by
  apply inc_of_posDeriv (g:=err9) _ (by norm_num [err10]) err9_ok hx
  intro x
  have h := (hasDerivAt_cos x).sub ((((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (((hasDerivAt_id' x).pow 10).div_const 3628800))
  convert h using 1 <;> first | rfl | (unfold err9; norm_num;ring)
def err11 (x : ℝ) := sin x-(x-x^3/6+x^5/120-x^7/5040+x^9/362880-x^11/39916800)
set_option maxHeartbeats 1600000 in
theorem err11_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err11 x := by
  apply inc_of_posDeriv (g:=err10) _ (by norm_num [err11]) err10_ok hx
  intro x
  have h := (hasDerivAt_sin x).sub ((((((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)).add (((hasDerivAt_id' x).pow 9).div_const 362880)).sub (((hasDerivAt_id' x).pow 11).div_const 39916800))
  convert h using 1 <;> first | rfl | (unfold err10; norm_num;ring)
def err12 (x : ℝ) := (1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800+x^12/479001600)-cos x
set_option maxHeartbeats 1600000 in
theorem err12_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err12 x := by
  apply inc_of_posDeriv (g:=err11) _ (by norm_num [err12]) err11_ok hx
  intro x
  have h := (((((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (((hasDerivAt_id' x).pow 10).div_const 3628800)).add (((hasDerivAt_id' x).pow 12).div_const 479001600)).sub (hasDerivAt_cos x)
  convert h using 1 <;> first | rfl | (unfold err11; norm_num;ring)
def err13 (x : ℝ) := (x-x^3/6+x^5/120-x^7/5040+x^9/362880-x^11/39916800+x^13/6227020800)-sin x
set_option maxHeartbeats 1600000 in
theorem err13_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err13 x := by
  apply inc_of_posDeriv (g:=err12) _ (by norm_num [err13]) err12_ok hx
  intro x
  have h := (((((((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)).add (((hasDerivAt_id' x).pow 9).div_const 362880)).sub (((hasDerivAt_id' x).pow 11).div_const 39916800)).add (((hasDerivAt_id' x).pow 13).div_const 6227020800)).sub (hasDerivAt_sin x)
  convert h using 1 <;> first | rfl | (unfold err12; norm_num;ring)
def err14 (x : ℝ) := cos x-(1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800+x^12/479001600-x^14/87178291200)
set_option maxHeartbeats 1600000 in
theorem err14_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err14 x := by
  apply inc_of_posDeriv (g:=err13) _ (by norm_num [err14]) err13_ok hx
  intro x
  have h := (hasDerivAt_cos x).sub ((((((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (((hasDerivAt_id' x).pow 10).div_const 3628800)).add (((hasDerivAt_id' x).pow 12).div_const 479001600)).sub (((hasDerivAt_id' x).pow 14).div_const 87178291200))
  convert h using 1 <;> first | rfl | (unfold err13; norm_num;ring)
def err15 (x : ℝ) := sin x-(x-x^3/6+x^5/120-x^7/5040+x^9/362880-x^11/39916800+x^13/6227020800-x^15/1307674368000)
set_option maxHeartbeats 1600000 in
theorem err15_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err15 x := by
  apply inc_of_posDeriv (g:=err14) _ (by norm_num [err15]) err14_ok hx
  intro x
  have h := (hasDerivAt_sin x).sub ((((((((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)).add (((hasDerivAt_id' x).pow 9).div_const 362880)).sub (((hasDerivAt_id' x).pow 11).div_const 39916800)).add (((hasDerivAt_id' x).pow 13).div_const 6227020800)).sub (((hasDerivAt_id' x).pow 15).div_const 1307674368000))
  convert h using 1 <;> first | rfl | (unfold err14; norm_num;ring)
def err16 (x : ℝ) := (1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800+x^12/479001600-x^14/87178291200+x^16/20922789888000)-cos x
set_option maxHeartbeats 1600000 in
theorem err16_ok (x : ℝ) (hx : 0 ≤ x) : 0 ≤ err16 x := by
  apply inc_of_posDeriv (g:=err15) _ (by norm_num [err16]) err15_ok hx
  intro x
  have h := (((((((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (((hasDerivAt_id' x).pow 10).div_const 3628800)).add (((hasDerivAt_id' x).pow 12).div_const 479001600)).sub (((hasDerivAt_id' x).pow 14).div_const 87178291200)).add (((hasDerivAt_id' x).pow 16).div_const 20922789888000)).sub (hasDerivAt_cos x)
  convert h using 1 <;> first | rfl | (unfold err15; norm_num;ring)
def tay13 (x : ℚ) := x-x^3/6+x^5/120-x^7/5040+x^9/362880-x^11/39916800+x^13/6227020800
def tay14 (x : ℚ) := 1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800+x^12/479001600-x^14/87178291200
def tay15 (x : ℚ) := x-x^3/6+x^5/120-x^7/5040+x^9/362880-x^11/39916800+x^13/6227020800-x^15/1307674368000
def tay16 (x : ℚ) := 1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800+x^12/479001600-x^14/87178291200+x^16/20922789888000
def taySinc (x : ℚ) := 1-x^2/6+x^4/120-x^6/5040+x^8/362880-x^10/39916800+x^12/6227020800-x^14/1307674368000
theorem tay14_ok (x : ℚ) (hx : 0 ≤ (x:ℝ)) : ↑(tay14 x) ≤ cos x := by
  unfold tay14
  push_cast
  exact sub_nonneg.mp (err14_ok x hx)
theorem tay15_ok (x : ℚ) (hx : 0 ≤ (x:ℝ)) : ↑(tay15 x) ≤ sin x := by
  unfold tay15
  push_cast
  exact sub_nonneg.mp (err15_ok x hx)
theorem tay16_ok (x : ℚ) (hx : 0 ≤ (x:ℝ)) : cos x ≤ ↑(tay16 x) := by
  unfold tay16
  push_cast
  exact sub_nonneg.mp (err16_ok x hx)

theorem taySinc_ok (x : ℚ) (hx : 0 ≤ (x:ℝ)) : ↑(taySinc x) ≤ sinc x := by
  rcases hx.eq_or_lt with h|h
  · have he : x = 0 := by exact_mod_cast h.symm
    subst x;norm_num [taySinc]
  rw [sinc_of_ne_zero h.ne',le_div_iff₀ h]
  refine le_trans (le_of_eq ?_) (tay15_ok x hx)
  unfold taySinc tay15;push_cast;ring

-- 约束配对角度之差，导出比例恒等式。

theorem weights {x y t : ℝ} (hx : x ≤ t) (hy : t ≤ y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ t=a*x+b*y := by
  rcases (hx.trans hy).eq_or_lt with e|e
  · exact ⟨1,0,zero_le_one,le_rfl,by ring,by linarith⟩
  have hp := sub_pos.mpr e
  refine ⟨(y-t)/(y-x),(t-x)/(y-x),div_nonneg (sub_nonneg.mpr hy) hp.le,
    div_nonneg (sub_nonneg.mpr hx) hp.le,?_,?_⟩ <;> field_simp <;> ring

theorem gap_limit {e b : ℝ} (he : 0 < e) (hb : b < π) (heb : e < b)
    (hl : b-e = sin e+sin b) : b-e < 1.48 := by
  have hh : (b-e)/2 ∈ Icc 0 (π/2) := ⟨by linarith,by linarith⟩
  have ht := cos_nonneg_of_mem_Icc
    (show (b-e)/2 ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hh.2⟩)
  have hE : sin e+sin b = 2*sin ((b+e)/2)*cos ((b-e)/2) := by
    have h1 := sin_add ((b+e)/2) ((b-e)/2)
    have h2 := sin_sub ((b+e)/2) ((b-e)/2)
    rw [show (b+e)/2+(b-e)/2=b by ring] at h1
    rw [show (b+e)/2-(b-e)/2=e by ring] at h2
    linarith
  by_contra! h
  have hc : cos ((b-e)/2) ≤ cos ((37/50:ℚ):ℝ) :=
    cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_pos]) (by norm_num;linarith)
  have h0 := tay16_ok (37/50) (by norm_num)
  have h1 := hc.trans h0
  norm_num [tay16] at h1
  linarith only [h1,h,hl,hE,mul_le_mul_of_nonneg_right (sin_le_one ((b+e)/2)) ht]

theorem ratio_large {e b k : ℝ} (he : 0 < e) (hb : b < π) (heb : e < b)
    (hle : sin e ≤ sin b) (hl : b-e = sin e+sin b)
    (hk : sin e = k*sin b) (h0 : 0 ≤ k) (hbig : π/2 < b) : 0.27 ≤ k := by
  have ha : 0.28 ≤ e := by linarith [pi_gt_three,pi_gt_d2,sin_le he.le,sin_le_one b]
  have hem : e ≤ π/2 := by
    by_contra! hm
    have ht := strictMonoOn_sin
      (show π-b ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith⟩)
      (show π-e ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith⟩)
      (sub_lt_sub_left heb π)
    rw [sin_pi_sub,sin_pi_sub] at ht
    exact ht.not_ge hle
  have h1 : sin ((7/25:ℚ):ℝ) ≤ sin e :=
    sin_le_sin_of_le_of_le_pi_div_two (by norm_num;linarith [pi_pos]) hem (by norm_num;linarith)
  have h2 := (tay15_ok (7/25) (by norm_num)).trans h1
  norm_num [tay15] at h2
  linarith only [h2,hk,mul_le_mul_of_nonneg_left (sin_le_one b) h0]

set_option maxHeartbeats 900000 in
theorem ratio_eq {e b k : ℝ} (he : 0 < e) (hb : b < π) (heb : e < b)
    (hl : b-e = sin e+sin b) (hk : sin e = k*sin b) (h0 : k ∈ Icc (0:ℝ) 1) :
    Matched (b-e) k := by
  have hu := gap_limit he hb heb hl
  refine ⟨⟨sub_nonneg.mpr heb.le,by linarith [pi_gt_three]⟩,h0,?_⟩
  have h1 : sin (b-e)^2=sin e^2+sin b^2-2*sin e*sin b*cos (b-e) := by
    rw [sin_sub,cos_sub]
    linear_combination sin b^2*(sin_sq_add_cos_sq e)+sin e^2*(sin_sq_add_cos_sq b)
  have hp := sin_pos_of_pos_of_lt_pi (he.trans heb) hb
  have hk0 := h0.1
  have hl0 := sub_pos.mpr heb
  have h2 : b-e=(1+k)*sin b := by rw [hl,hk];ring
  rw [sinc_of_ne_zero hl0.ne',div_pow,h1,hk,frac]
  rw [h2]
  field_simp
  <;> ring

-- 在角度区间内用端点数据控制正弦、余弦、正弦比及权重。

structure Window where
  y : ℚ
  k : ℚ
  l : ℚ
  s : ℚ
  t : ℚ
  c : ℚ
  d : ℚ
  C : ℚ
  D : ℚ
  m : ℚ

def fracQ (z : ℚ) := z/(1+z)^2

def within (x : ℚ) (w : Window) : Bool :=
  let y := w.y
  let u := taySinc x
  let v := taySinc y
  let f := fracQ w.k
  let g := fracQ w.l
  let err := (y-x)^2/8
  decide (0 ≤ x ∧ x ≤ y ∧ y ≤ 1.48 ∧
    w.s ≤ tay15 x ∧ w.t ≤ tay15 y ∧ w.c ≤ tay14 x ∧ w.d ≤ tay14 y ∧
    tay16 x + err ≤ w.C ∧ tay16 y + err ≤ w.D ∧
    0 ≤ w.k ∧ w.k ≤ 1 ∧ 0 ≤ w.l ∧ w.l ≤ 1 ∧
    ((w.k=1 ∧ w.l=1) ∨
    (0 ≤ u ∧ 0 ≤ v ∧ 1 ≤ 2*(1+w.c)*f+u^2 ∧ 1 ≤ 2*(1+w.d)*g+v^2 ∧
      (u-v)^2 ≤ 2*(w.c-w.d)*(g-f))) ∧
    0 ≤ w.m ∧ (w.m ≤ 1 ∧ w.k < 0.27 ∧ w.l < 0.27 ∨
    w.m ≤ (x/(1+w.k))^5 ∧ w.m ≤ (y/(1+w.l))^5))

structure Info (w : Window) (a b z r m : ℝ) : Prop where
  ap : 0 ≤ a
  bp : 0 ≤ b
  sum : a+b=1
  sina : a*w.s+b*w.t ≤ sin z
  cosa : a*w.c+b*w.d ≤ cos z
  cosb : cos z ≤ a*w.C+b*w.D
  ratio : r ≤ a*w.k+b*w.l
  lower : 0 ≤ (w.m:ℝ)
  taper : (w.m:ℝ) ≤ m

def admiss (z r m : ℝ) : Prop :=
  Matched z r ∧ (r < 0.27 → m=1) ∧ (z/(1+r))^5 ≤ m

theorem rle {a b : ℚ} (h : a ≤ b) : (a:ℝ) ≤ b := Rat.cast_le.mpr h
theorem rlt {a b : ℚ} (h : a < b) : (a:ℝ) < b := Rat.cast_lt.mpr h

set_option maxHeartbeats 1900000 in
theorem withinSound {x : ℚ} {w : Window} (hw : within x w = true)
    {z r m : ℝ} (hz : (x:ℝ) ≤ z) (hz' : z ≤ w.y) (hr : admiss z r m) :
    ∃ a b : ℝ, Info w a b z r m := by
  obtain ⟨a,b,ha,hb,hab,eq⟩ := weights hz hz'
  subst z
  unfold within at hw
  dsimp only at hw
  rw [decide_eq_true_eq] at hw
  obtain ⟨x0,xy,y1,sx,sy,cx,cy,dx,dy,hk,hu,hl,hv,hf,hm,ht⟩ := hw
  have h0 : (0:ℝ) ≤ x := by exact_mod_cast x0
  have h1 : (0:ℝ) ≤ w.y := h0.trans (rle xy)
  have h2 := rle y1
  norm_num at h2
  have h3 : (w.y:ℝ) ≤ π/2 := by linarith [pi_gt_three]
  have he : adom x := ⟨h0,(rle xy).trans h3⟩
  have he' : adom w.y := ⟨h1,h3⟩
  have hc := (rle cx).trans (tay14_ok x h0)
  have hd := (rle cy).trans (tay14_ok w.y h1)
  have hk' : (w.k:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by exact_mod_cast hk,by exact_mod_cast hu⟩
  have hl' : (w.l:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by exact_mod_cast hl,by exact_mod_cast hv⟩
  have hr' : r ≤ a*w.k+b*w.l := by
    rcases hf with ⟨hk1,hl1⟩|⟨h1',h2',h3',h4',h5'⟩
    · rw [hk1,hl1,Rat.cast_one,mul_one,mul_one,hab]
      exact hr.1.2.1.2
    have h1'' := rle h1'
    have h2'' := rle h2'
    have h3'' := rle h3'
    have h4'' := rle h4'
    have h5'' := rle h5'
    unfold fracQ at h3'' h4'' h5''
    push_cast at h1'' h2'' h3'' h4'' h5''
    exact frac_bound he he' hk' hl' h1'' h2'' (taySinc_ok x h0) (taySinc_ok w.y h1)
      hc hd h3'' h4'' h5'' ha hb hab hr.1
  refine ⟨a,b,ha,hb,hab,?_,?_,?_,hr',by exact_mod_cast hm,?_⟩
  · refine (add_le_add (mul_le_mul_of_nonneg_left ((rle sx).trans (tay15_ok x h0)) ha)
      (mul_le_mul_of_nonneg_left ((rle sy).trans (tay15_ok w.y h1)) hb)).trans ?_
    exact strictConcaveOn_sin_Icc.concaveOn.2
      ⟨h0,by linarith [he.2,pi_pos]⟩ ⟨h1,by linarith [pi_pos]⟩ ha hb hab
  · refine (add_le_add (mul_le_mul_of_nonneg_left hc ha) (mul_le_mul_of_nonneg_left hd hb)).trans ?_
    exact strictConcaveOn_cos_Icc.concaveOn.2
      ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans h0,he.2⟩
      ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans h1,h3⟩ ha hb hab
  · have d1 := rle dx
    have d2 := rle dy
    push_cast at d1 d2
    have d3 := add_le_add (mul_le_mul_of_nonneg_left (tay16_ok x h0) ha)
      (mul_le_mul_of_nonneg_left (tay16_ok w.y h1) hb)
    have d4 := add_le_add (mul_le_mul_of_nonneg_left d1 ha) (mul_le_mul_of_nonneg_left d2 hb)
    refine (cos_interp ha hb hab).trans ?_
    linarith only [d3,d4,congrArg (fun z : ℝ => z*((w.y:ℝ)-x)^2/8) hab]
  · rcases ht with ⟨hm1,k1,l1⟩|⟨m1,m2⟩
    · have kh := rlt k1
      have lh := rlt l1
      norm_num at kh lh
      have he1 : r < 0.27 := by
        rcases lt_or_eq_of_le ha with hp|hp
        · linarith only [hab,hr',mul_lt_mul_of_pos_left kh hp,mul_le_mul_of_nonneg_left lh.le hb]
        linarith only [hab,hr',lh,hp,congrArg (fun z : ℝ => z*w.k) hp,
          congrArg (fun z : ℝ => z*w.l) (show b=1 by linarith)]
      rw [hr.2.1 he1]
      exact_mod_cast hm1
    have m1' := rle m1
    have m2' := rle m2
    push_cast at m1' m2'
    let A := (x:ℝ)/(1+w.k)
    let B := (w.y:ℝ)/(1+w.l)
    have k0 := hk'.1
    have l0 := hl'.1
    have r0 := hr.1.2.1.1
    have hmin : 0 ≤ min A B := by unfold A B;positivity
    have H : (w.m:ℝ) ≤ min A B ^ 5 := by
      rcases le_total A B with e|e
      · rw [min_eq_left e];exact m1'
      rw [min_eq_right e];exact m2'
    refine H.trans ((pow_le_pow_left₀ hmin ?_ 5).trans hr.2.2)
    rw [le_div_iff₀ (by positivity : 0 < 1+r)]
    have hA := (le_div_iff₀ (by positivity : 0 < 1+(w.k:ℝ))).mp (min_le_left A B)
    have hB := (le_div_iff₀ (by positivity : 0 < 1+(w.l:ℝ))).mp (min_le_right A B)
    linarith only [mul_le_mul_of_nonneg_left hA ha,mul_le_mul_of_nonneg_left hB hb,
      mul_le_mul_of_nonneg_left hr' hmin,congrArg (fun z => z*min A B) hab]

-- 每个矩形选取一条支撑直线，并在端点验证投影不等式。

structure Dual where
  p : ℚ
  d : ℚ
  y : ℚ

def planeQ (u : Mesh) (j : ℕ) : Dual :=
  let p := u.slopeQ j
  ⟨p,1+(u j).v-p*(1+(u j).t),(u j).y⟩

def roofQ (u : Mesh) (i : ℕ) : Dual :=
  if i=0 then ⟨1.07351,0,117939108/100000000⟩ else planeQ u (i-1)

def Dual.valid (q : ℝ → ℝ) (d : Dual) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, 1+q x ≤ d.p*(1+x)+(d.d:ℝ)

theorem dualPlane {u : Mesh} {n j : ℕ} (hu : u.Regular n) (hj : j < n) :
    Dual.valid (u.Q n) (planeQ u j) := by
  intro x hx
  simp only [planeQ]
  push_cast
  have h := hu.support hj x
  unfold Mesh.L Mesh.S Mesh.T Mesh.V at h
  linarith only [h]

theorem dualRoof {u : Mesh} {n i : ℕ} (hu : u.Regular n) (hi : i ≤ n) :
    Dual.valid (u.Q n) (roofQ u i) := by
  rcases i with _|i
  · intro x hx
    simp only [roofQ,if_pos rfl]
    have h := hu.high hx
    norm_num at h ⊢
    exact h
  simpa only [roofQ,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel] using
    dualPlane hu (show i < n by omega)

def allowed (d : Dual) : Bool :=
  decide (0 ≤ d.y ∧ d.p^2+d.y^2 ≤ (7974/5000:ℚ)^2 ∧ 0 ≤ d.d)

def ordinate (d : Dual) (s c C : ℚ) : ℚ :=
  d.y*s - d.p*(if 0 ≤ d.p then C else c)

def Dual.ok (d : Dual) : Prop := 0 ≤ (d.y:ℝ) ∧ (d.p:ℝ)^2+(d.y:ℝ)^2 ≤ 1.5948^2 ∧ 0 ≤ (d.d:ℝ)

theorem allowed_ok {d : Dual} (h : allowed d = true) : d.ok := by
  unfold allowed at h
  rw [decide_eq_true_eq] at h
  obtain ⟨a,b,c⟩ := h
  have eb := rle b
  norm_num at eb
  exact ⟨by exact_mod_cast a, by norm_num; exact eb,by exact_mod_cast c⟩

theorem ordinate_bound {w : Window} {a b z r m : ℝ} {d : Dual}
    (h : Info w a b z r m) (hd : d.ok) :
    a*↑(ordinate d w.s w.c w.C)+b*↑(ordinate d w.t w.d w.D) ≤
      ↑d.y*sin z-↑d.p*cos z := by
  have e := mul_le_mul_of_nonneg_left h.sina hd.1
  by_cases hp : 0 ≤ d.p
  · have hp' : (0:ℝ) ≤ d.p := by exact_mod_cast hp
    simp only [ordinate,if_pos hp]
    push_cast
    linarith only [e,mul_le_mul_of_nonneg_left h.cosb hp']
  have hp' : (d.p:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hp)
  simp only [ordinate,if_neg hp]
  push_cast
  linarith only [e,mul_le_mul_of_nonpos_left h.cosa hp']

def under (w : Window) (d : Dual) (q v : ℚ) : Bool :=
  decide (v ≤ q*ordinate d w.s w.c w.C-w.k*d.d ∧ v ≤ q*ordinate d w.t w.d w.D-w.l*d.d)

def underR (z r : ℝ) (d : Dual) (q v : ℝ) : Prop :=
  v ≤ q*(↑d.y*sin z-↑d.p*cos z)-r*d.d

set_option maxHeartbeats 600000 in
theorem under_sound {w : Window} {a b z r m : ℝ} {d : Dual}
    (h : Info w a b z r m) (hd : d.ok) {q v : ℚ} (hq : (0:ℝ) ≤ q)
    (he : under w d q v = true) : underR z r d q v := by
  unfold under at he
  rw [decide_eq_true_eq] at he
  have ha := rle he.1
  have hb := rle he.2
  push_cast at ha hb
  unfold underR
  have h1 := mul_le_mul_of_nonneg_left (ordinate_bound h hd) hq
  have h2 := mul_le_mul_of_nonneg_right h.ratio hd.2.2
  have h3 : a*↑v+b*↑v= (v:ℝ) := by rw [← add_mul,h.sum,one_mul]
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left ha h.ap,mul_le_mul_of_nonneg_left hb h.bp]

def Admits (u : Mesh) (n : ℕ) (z r q v : ℝ) : Prop :=
  ∃ d : Dual, Dual.valid (u.Q n) d ∧ d.ok ∧ underR z r d q v

structure Tile where
  stop : ℕ
  slope : ℕ
  right : ℕ

def posEdge (w : Window) (d : Dual) (v : Knot) : Bool :=
  under w d (1-v.t) (1-v.t-w.m*(v.v-v.t))

def negEdge (w : Window) (d g : Dual) (v : Knot) : Bool :=
  under w d (1+v.t) (g.p*(1+v.t)+g.d)

def tileOk (u : Mesh) (n : ℕ) (w : Window) (pos : Bool) (j : ℕ) (f : Tile) : Bool :=
  let d := roofQ u f.slope
  let g := planeQ u f.right
  decide (j ≤ n ∧ f.stop ≤ n ∧ f.slope ≤ n) && allowed d &&
    if pos then posEdge w d (u j) && posEdge w d (u f.stop)
    else decide (f.right < n) && negEdge w d g (u j) && negEdge w d g (u f.stop)

def tiles (u : Mesh) (n : ℕ) (w : Window) (pos : Bool) : ℕ → List Tile → Bool
  | j, [] => decide (j = n)
  | j, f::fs => tileOk u n w pos j f && tiles u n w pos f.stop fs

section
variable {u : Mesh} {n j : ℕ} {w : Window} {a b z r m : ℝ} {d g : Dual}
theorem knot_mem (hu : u.Regular n) (hj : j ≤ n) : u.T j ∈ Icc (0:ℝ) 1 := by
  exact ⟨hu.left.ge.trans (hu.mono (Nat.zero_le _) hj),(hu.mono hj le_rfl).trans_eq hu.right⟩

theorem pos_edge_bound (hu : u.Regular n) (hj : j ≤ n)
    (h : Info w a b z r m) (hd : d.ok) (he : posEdge w d (u j) = true) :
    underR z r d (1-u.T j) (1-u.T j-m*(u.Q n (u.T j)-u.T j)) := by
  have hl := (knot_mem hu hj).2
  have hi : (0:ℝ) ≤ ↑(1-(u j).t:ℚ) := by push_cast; exact sub_nonneg.mpr hl
  have hh := under_sound h hd hi he
  unfold underR at hh ⊢
  push_cast at hh
  have hq := mul_le_mul_of_nonneg_right h.taper
    (sub_nonneg.mpr (hu.shape.lower _ (knot_mem hu hj)))
  rw [hu.atKnot hj] at hq ⊢
  unfold Mesh.T Mesh.V at *
  linarith only [hh,hq]

theorem neg_edge_bound (hu : u.Regular n) (hj : j ≤ n)
    (h : Info w a b z r m) (hd : d.ok) (he : negEdge w d g (u j) = true) :
    underR z r d (1+u.T j) (g.p*(1+u.T j)+(g.d:ℝ)) := by
  have hl := (knot_mem hu hj).1
  have hi : (0:ℝ) ≤ ↑(1+(u j).t:ℚ) := by push_cast;exact add_nonneg zero_le_one hl
  have hh := under_sound h hd hi he
  push_cast at hh
  exact hh

theorem blend_under {x y f g i j α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α+β=1)
    (hx : underR z r d x f) (hy : underR z r d y g)
    (hi : i = α*x+β*y) (hj : j ≤ α*f+β*g) : underR z r d i j := by
  unfold underR at *
  rw [hi]
  refine hj.trans ((add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq ?_)
  linear_combination -(r*d.d)*hab

def cornerRule (u : Mesh) (n : ℕ) (z r m : ℝ) (p : Bool) (x : ℝ) : Prop :=
  if p then Admits u n z r (1-x) (1-x-m*(u.Q n x-x))
  else Admits u n z r (1+x) (1+u.Q n x)

set_option maxHeartbeats 800000 in
theorem tile_bound (hu : u.Regular n) (h : Info w a b z r m) (hm : 0 ≤ m)
    {p : Bool} {f : Tile} (ht : tileOk u n w p j f = true) :
    j ≤ n ∧ f.stop ≤ n ∧ ∀ t : ℝ, u.T j ≤ t → t ≤ u.T f.stop → cornerRule u n z r m p t := by
  unfold tileOk at ht
  dsimp only at ht
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hj,hk,hi⟩,hd⟩,he⟩ := ht
  refine ⟨hj,hk,?_⟩
  intro t ht ht'
  obtain ⟨α,β,ha,hb,hab,eq⟩ := weights ht ht'
  have hd' := allowed_ok hd
  have hv := dualRoof hu hi
  cases p with
  | true =>
    change Admits _ _ _ _ _ _
    simp only [if_true,Bool.and_eq_true] at he
    have h1 := pos_edge_bound hu hj h hd' he.1
    have h2 := pos_edge_bound hu hk h hd' he.2
    refine ⟨_,hv,hd',blend_under ha hb hab h1 h2 (by linarith only [eq,hab]) ?_⟩
    have hq := hu.chord ha hb hab (u.T j) (u.T f.stop)
    rw [← eq] at hq
    linarith only [hab,eq,mul_le_mul_of_nonneg_left hq hm,congrArg (fun z => m*z) eq]
  | false =>
    change Admits _ _ _ _ _ _
    simp only [Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at he
    have h1 := neg_edge_bound hu hj h hd' he.1.2
    have h2 := neg_edge_bound hu hk h hd' he.2
    have ht0 := (knot_mem hu hj).1.trans ht
    have ht1 := ht'.trans (knot_mem hu hk).2
    refine ⟨_,hv,hd',blend_under ha hb hab h1 h2 (by linarith only [eq,hab]) ?_⟩
    refine (dualPlane hu he.1.1 _ ⟨ht0,ht1⟩).trans_eq ?_
    linear_combination ((planeQ u f.right).p:ℝ)*eq -
      ((planeQ u f.right).p+(planeQ u f.right).d:ℝ)*hab

theorem tiles_bound (hu : u.Regular n) (h : Info w a b z r m) (hm : 0 ≤ m)
    {p : Bool} {fs : List Tile} (ht : tiles u n w p j fs = true) (t : ℝ) (ht1 : t ≤ 1)
    (hj : j < n) (ht0 : u.T j ≤ t) : cornerRule u n z r m p t := by
  induction fs generalizing j with
  | nil =>
    rw [tiles,decide_eq_true_eq] at ht
    omega
  | cons f fs ih =>
    rw [tiles,Bool.and_eq_true] at ht
    obtain ⟨_,hf,hh⟩ := tile_bound hu h hm ht.1
    rcases le_or_gt t (u.T f.stop) with e|e
    · exact hh t ht0 e
    apply ih ht.2 _ e.le
    exact lt_of_le_of_ne hf (fun he => by rw [he,hu.right] at e;exact e.not_ge ht1)

end

structure Strip where
  w : Window
  pos : List Tile
  neg : List Tile

def stripTest (u : Mesh) (n : ℕ) (x : ℚ) (s : Strip) :=
  within x s.w && tiles u n s.w true 0 s.pos && tiles u n s.w false 0 s.neg

def covered (u : Mesh) (n : ℕ) (z : ℝ) : Prop :=
  ∀ r m, admiss z r m → ∀ p t, t ∈ Icc (0:ℝ) 1 → cornerRule u n z r m p t

theorem stripSound {u : Mesh} {n : ℕ} (hu : u.Regular n)
    {x : ℚ} {s : Strip} (h : stripTest u n x s = true)
    (z : ℝ) (hx : ↑x ≤ z) (hy : z ≤ s.w.y) : covered u n z := by
  intro r m hr p t ht
  unfold stripTest at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨a,b,hf⟩ := withinSound h.1.1 hx hy hr
  have hm := hf.lower.trans hf.taper
  have ht0 := hu.left.le.trans ht.1
  cases p
  · exact tiles_bound hu hf hm h.2 t ht.2 hu.pos ht0
  exact tiles_bound hu hf hm h.1.2 t ht.2 hu.pos ht0

-- 将归一化后的投影不等式还原成两复数标记间的距离下界。

theorem admiss_gap {e b k : ℝ} (he : 0 < e) (hb : b < π) (heb : e < b)
    (hl : b-e = sin e+sin b) (hk : sin e = k*sin b) (h0 : k ∈ Icc (0:ℝ) 1) :
    admiss (b-e) k (taper (π-b)) := by
  have h1 := h0.1
  have h2 := sin_pos_of_pos_of_lt_pi (he.trans heb) hb
  have h3 : (b-e)/(1+k) = sin b := by
    rw [div_eq_iff (by positivity : 1+k ≠ 0),hl,hk]
    ring
  have hle : sin e ≤ sin b := hk.trans_le (mul_le_of_le_one_left h2.le h0.2)
  refine ⟨ratio_eq he hb heb hl hk h0,?_,?_⟩
  · intro hk'
    have hh : b ≤ π/2 := le_of_not_gt fun h => hk'.not_ge (ratio_large he hb heb hle hl hk h1 h)
    exact taper_hi (by linarith)
  rw [h3]
  rcases le_total (π-b) (π/2) with h|h
  · rw [taper_lo h,sin_pi_sub]
  rw [taper_hi h]
  exact pow_le_one₀ h2.le (sin_le_one _)

theorem dualLeft {d : Dual} (h : Shape q) (hd : d.valid q) (hd' : d.ok)
    (ha : 0 < a) (ha' : a < π) (hr : r ∈ Icc (-1:ℝ) 1) :
    1+W q a r ≤ d.p*(1+r)+(d.d:ℝ) := by
  rcases le_total 0 r with hp|hp
  · refine le_trans ?_ (hd _ ⟨hp,hr.2⟩)
    rw [Wpos h _ hp]
    have hi := mul_le_of_le_one_left (sub_nonneg.mpr (h.lower r ⟨hp,hr.2⟩))
      (taper_mem (sub_nonneg.mpr ha'.le)).2
    linarith
  have h0 := hd 0 ⟨le_rfl,zero_le_one⟩
  rw [h.zero] at h0
  have hm : -r ∈ Icc (0:ℝ) 1 := ⟨neg_nonneg.mpr hp,by linarith [hr.1]⟩
  have e := Wneg h a hm.1
  rw [neg_neg] at e
  rw [e]
  have h1 := mul_nonneg (taper_mem ha.le).1 (sub_nonneg.mpr (h.lower _ hm))
  have hl : 0 ≤ 1+r := by linarith [hr.1]
  linarith only [h1,mul_le_mul_of_nonneg_left h0 hl,mul_nonpos_of_nonneg_of_nonpos hd'.2.2 hp]

theorem dualRight {u : Mesh} {n : ℕ} (hu : u.Regular n)
    {e b k : ℝ} (he : 0 < e) (hb : b < π) (heb : e < b)
    (hl : b-e = sin e+sin b) (hk : sin e = k*sin b) (h0 : k ∈ Icc (0:ℝ) 1)
    (hh : covered u n (b-e)) (hs : s ∈ Icc (-1:ℝ) 1) :
    Admits u n (b-e) k (1-s) (1-W (u.Q n) b s) := by
  have H := hh _ _ (admiss_gap he hb heb hl hk h0)
  rcases le_total 0 s with hp|hp
  · rw [Wpos hu.shape _ hp,← sub_sub]
    exact H true s ⟨hp,hs.2⟩
  have hm : -s ∈ Icc (0:ℝ) 1 := ⟨neg_nonneg.mpr hp,by linarith [hs.1]⟩
  have hneg : Admits u n (b-e) k (1+ -s) (1+u.Q n (-s)) := H false _ hm
  rw [← sub_eq_add_neg] at hneg
  obtain ⟨d,hd,hp,hu'⟩ := hneg
  refine ⟨d,hd,hp,le_trans ?_ hu'⟩
  have e1 := Wneg hu.shape b hm.1
  rw [neg_neg] at e1
  rw [e1]
  have hi := mul_le_of_le_one_left (sub_nonneg.mpr (hu.shape.lower _ hm))
    (taper_mem (he.trans heb).le).2
  linarith

set_option maxHeartbeats 650000 in
theorem norm_support {p y : ℝ} (hp : p^2+y^2 ≤ 1.5948^2) (P Q L : ℝ) :
    p*P+Q*(y*sin L-p*cos L) ≤ 1.5948*√(P^2+Q^2-2*P*Q*cos L) := by
  have he : P^2+Q^2-2*P*Q*cos L = (P-Q*cos L)^2+(Q*sin L)^2 := by
    linear_combination -Q^2*(sin_sq_add_cos_sq L)
  rw [he]
  have h0 : 0 ≤ (P-Q*cos L)^2+(Q*sin L)^2 := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt h0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp h0)
  linarith only [sq_nonneg (y*(P-Q*cos L)-p*(Q*sin L))]

open DelaunayDirect.ProfileMatch

set_option maxHeartbeats 950000 in
theorem smallCorner {u : Mesh} {n : ℕ} (hu : u.Regular n)
    (rows : ∀ t, 0 ≤ t → t < 1.48 → covered u n t)
    {e b : ℝ} (he : 0 < e) (hb : b < π) (heb : e < b)
    (hl : b-e = sin e+sin b) (hle : sin e ≤ sin b)
    (hr : r ∈ Icc (-1:ℝ) 1) (hs : s ∈ Icc (-1:ℝ) 1) :
    sin e*(1+W (u.Q n) e (-r)) + sin b*(1-W (u.Q n) b s) ≤
      1.5948 * √(cornerRadicand e b r s) := by
  let k := sin e / sin b
  have he0 := sin_pos_of_pos_of_lt_pi he (heb.trans hb)
  have hb0 := sin_pos_of_pos_of_lt_pi (he.trans heb) hb
  have hk : sin e = k*sin b := (div_mul_cancel₀ _ hb0.ne').symm
  have h0 : k ∈ Icc (0:ℝ) 1 := ⟨(div_pos he0 hb0).le,(div_le_one hb0).mpr hle⟩
  obtain ⟨d,hd,hi,hv⟩ := dualRight hu he hb heb hl hk h0
    (rows _ (sub_nonneg.mpr heb.le) (gap_limit he hb heb hl)) hs
  have hm : -r ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hr.2],by linarith [hr.1]⟩
  have hx := dualLeft hu.shape hd hi he (heb.trans hb) hm
  unfold underR at hv
  unfold cornerRadicand
  refine le_trans ?_ (norm_support hi.2.1 _ _ _)
  linarith only [mul_le_mul_of_nonneg_left hx he0.le,mul_le_mul_of_nonneg_left hv hb0.le,
    congrArg (fun z : ℝ => z * d.d) hk]

theorem corner {u : Mesh} {n : ℕ} (hu : u.Regular n)
    (rows : ∀ t, 0 ≤ t → t < 1.48 → covered u n t) : Corner 1.5948 (W (u.Q n)) := by
  intro e he b hb heq r hr s hs
  have hl : b-e = sin e+sin b := by linarith only [heq]
  rcases le_total (sin e) (sin b) with h|h
  · exact smallCorner hu rows he.1 hb.2 hb.1 hl h hr hs
  have H := smallCorner hu rows (sub_pos.mpr hb.2) (sub_lt_self π he.1)
    (sub_lt_sub_left hb.1 π) (by rw [sin_pi_sub,sin_pi_sub];linarith only [hl])
    (by rw [sin_pi_sub,sin_pi_sub];exact h) hs hr
  have he' : W (u.Q n) (π-e) r = -W (u.Q n) e (-r) := by
    simpa only [neg_neg] using reflectW (u.Q n) e (-r)
  rw [sin_pi_sub,sin_pi_sub,reflectW,he',sub_neg_eq_add,← sub_eq_add_neg,add_comm] at H
  have hd : cornerRadicand (π-b) (π-e) s r = cornerRadicand e b r s := by
    unfold cornerRadicand
    rw [sin_pi_sub,sin_pi_sub,show π-e-(π-b)=b-e by ring]
    ring
  rwa [hd] at H

-- 每个节点占 122 位，依次记录横坐标、函数值和根号下界。
def b0 : Band := ⟨0,3/20,3081/2500,12327/10000,7/200⟩
def slices0 : List Slice := [⟨1/32,1999023/2000000,1,5059243/5000000⟩,⟨3/64,9989007/10000000,2498779/2500000,5062699/5000000⟩,⟨1/16,9980449/10000000,624313/625000,10134013/10000000⟩,⟨5/64,1993887/2000000,199609/200000,5073013/5000000⟩,⟨11/128,1992601/2000000,2492359/2500000,10161393/10000000⟩,⟨3/32,9955957/10000000,4981503/5000000,5085157/5000000⟩,⟨13/128,9948291/10000000,4977979/5000000,10180051/10000000⟩,⟨7/64,1988001/2000000,2487073/2500000,5095297/5000000⟩,⟨1/8,9921567/10000000,4970003/5000000,10201931/10000000⟩,⟨9/64,9900629/10000000,310049/312500,10226949/10000000⟩,⟨5/32,395087/400000,990063/1000000,10255011/10000000⟩,⟨3/16,4911323/5000000,1234647/1250000,10286011/10000000⟩,⟨1/4,4841229/5000000,9822647/10000000,10356359/10000000⟩,⟨3/8,1158781/1250000,9682459/10000000,5263359/5000000⟩,⟨1/2,4330127/5000000,9270249/10000000,5475807/5000000⟩,⟨1,0,1732051/2000000,1427313/1250000⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem good0 : b0.good := bandSound (by decide +kernel) (xs:=slices0) (by decide +kernel)
def b1 : Band := ⟨3/20,21/80,6107/5000,6159/5000,121/2000⟩
def slices1 : List Slice := [⟨1/32,1999023/2000000,1,10129441/10000000⟩,⟨3/64,9989007/10000000,2498779/2500000,5068157/5000000⟩,⟨1/16,9980449/10000000,624313/625000,10144879/10000000⟩,⟨9/128,39901/40000,199609/200000,406273/400000⟩,⟨5/64,1993887/2000000,9975251/10000000,10164051/10000000⟩,⟨11/128,1992601/2000000,2492359/2500000,1271513/1250000⟩,⟨3/32,9955957/10000000,4981503/5000000,636311/625000⟩,⟨13/128,9948291/10000000,4977979/5000000,5095329/5000000⟩,⟨7/64,1988001/2000000,2487073/2500000,10201141/10000000⟩,⟨15/128,4965549/5000000,4970003/5000000,159569/156250⟩,⟨1/8,9921567/10000000,9931099/10000000,1022447/1000000⟩,⟨9/64,9900629/10000000,310049/312500,5118647/5000000⟩,⟨5/32,395087/400000,990063/1000000,10265199/10000000⟩,⟨3/16,4911323/5000000,1234647/1250000,2574007/2500000⟩,⟨7/32,9757809/10000000,9822647/10000000,10365989/10000000⟩,⟨1/4,4841229/5000000,975781/1000000,5223083/5000000⟩,⟨3/8,1158781/1250000,9682459/10000000,2633857/2500000⟩,⟨1/2,4330127/5000000,9270249/10000000,10958133/10000000⟩,⟨1,0,1732051/2000000,11422777/10000000⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem good1 : b1.good := bandSound (by decide +kernel) (xs:=slices1) (by decide +kernel)
def b2 : Band := ⟨21/80,3/8,11979/10000,12151/10000,419/5000⟩
def slices2 : List Slice := [⟨1/16,9980449/10000000,1,10329177/10000000⟩,⟨3/32,9955957/10000000,199609/200000,2588441/2500000⟩,⟨1/8,9921567/10000000,4977979/5000000,10384157/10000000⟩,⟨5/32,395087/400000,310049/312500,2606519/2500000⟩,⟨3/16,4911323/5000000,1234647/1250000,10478913/10000000⟩,⟨1/4,4841229/5000000,9822647/10000000,1317739/1250000⟩,⟨3/8,1158781/1250000,9682459/10000000,668423/625000⟩,⟨1/2,4330127/5000000,9270249/10000000,5538889/5000000⟩,⟨1,0,1732051/2000000,5750739/5000000⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem good2 : b2.good := bandSound (by decide +kernel) (xs:=slices2) (by decide +kernel)
def b3 : Band := ⟨3/8,21/40,11437/10000,2969/2500,68/625⟩
def slices3 : List Slice := [⟨1/16,9980449/10000000,1,2128843/2000000⟩,⟨1/8,9921567/10000000,199609/200000,133307/125000⟩,⟨3/16,4911323/5000000,310049/312500,1340559/1250000⟩,⟨1/4,4841229/5000000,9822647/10000000,5410341/5000000⟩,⟨3/8,1158781/1250000,9682459/10000000,2737021/2500000⟩,⟨1/2,4330127/5000000,9270249/10000000,11269503/10000000⟩,⟨1,0,1732051/2000000,5814337/5000000⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem good3 : b3.good := bandSound (by decide +kernel) (xs:=slices3) (by decide +kernel)
def b4 : Band := ⟨21/40,6107/10000,2187/2000,11243/10000,1183/10000⟩
def slices4 : List Slice := [⟨1/8,9921567/10000000,1,1413847/1250000⟩,⟨1/4,4841229/5000000,310049/312500,11358273/10000000⟩,⟨1/2,4330127/5000000,9682459/10000000,11491909/10000000⟩,⟨1,0,1732051/2000000,11910573/10000000⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem good4 : b4.good := bandSound (by decide +kernel) (xs:=slices4) (by decide +kernel)
def b5 : Band := ⟨3053/5000,9407/10000,573/2000,2731/2500,617/5000⟩
def slices5 : List Slice := [⟨1/16,9980449/10000000,1,5809581/5000000⟩,⟨1/8,9921567/10000000,199609/200000,5813807/5000000⟩,⟨5/32,395087/400000,310049/312500,2913149/2500000⟩,⟨3/16,4911323/5000000,1234647/1250000,11670969/10000000⟩,⟨7/32,9757809/10000000,9822647/10000000,730813/625000⟩,⟨15/64,4860731/5000000,975781/1000000,1464809/1250000⟩,⟨1/4,4841229/5000000,9721463/10000000,11732403/10000000⟩,⟨17/64,2410191/2500000,9682459/10000000,11747083/10000000⟩,⟨9/32,1919269/2000000,1928153/2000000,11762473/10000000⟩,⟨19/64,9549163/10000000,4798173/5000000,11778531/10000000⟩,⟨5/16,9499177/10000000,2387291/2500000,2359043/2000000⟩,⟨21/64,9446343/10000000,4749589/5000000,11812479/10000000⟩,⟨11/32,2347653/2500000,1180793/1250000,11830277/10000000⟩,⟨3/8,1158781/1250000,9390613/10000000,11848563/10000000⟩,⟨13/32,9137619/10000000,9270249/10000000,7429/6250⟩,⟨7/16,1124023/1250000,456881/500000,1490699/1250000⟩,⟨1/2,4330127/5000000,1798437/2000000,11965727/10000000⟩,⟨5/8,7806247/10000000,1732051/2000000,12047147/10000000⟩,⟨3/4,3307189/5000000,975781/1250000,12202871/10000000⟩,⟨1,0,6614379/10000000,2465647/2000000⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem good5 : b5.good := bandSound (by decide +kernel) (xs:=slices5) (by decide +kernel)
def b6 : Band := ⟨4703/5000,613/625,-2293/10000,699/2500,679/10000⟩
def slices6 : List Slice := [⟨1/4,4841229/5000000,1,15471467/10000000⟩,⟨3/8,1158781/1250000,9682459/10000000,756067/500000⟩,⟨1/2,4330127/5000000,9270249/10000000,2913487/2000000⟩,⟨5/8,7806247/10000000,1732051/2000000,13847133/10000000⟩,⟨3/4,3307189/5000000,975781/1250000,13105261/10000000⟩,⟨1,0,6614379/10000000,776457/625000⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem good6 : b6.good := bandSound (by decide +kernel) (xs:=slices6) (by decide +kernel)
def b7 : Band := ⟨9807/10000,9931/10000,-37/80,-229/1000,299/10000⟩
def slices7 : List Slice := [⟨1/4,4841229/5000000,1,3815659/2500000⟩,⟨3/8,1158781/1250000,9682459/10000000,3939833/2500000⟩,⟨1/2,4330127/5000000,9270249/10000000,964677/625000⟩,⟨5/8,7806247/10000000,1732051/2000000,14591031/10000000⟩,⟨3/4,3307189/5000000,975781/1250000,13529109/10000000⟩,⟨1,0,6614379/10000000,776457/625000⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem good7 : b7.good := bandSound (by decide +kernel) (xs:=slices7) (by decide +kernel)
def b8 : Band := ⟨993/1000,1,-10739/10000,-2339/5000,133/10000⟩
def slices8 : List Slice := [⟨1/16,9980449/10000000,1,11790359/10000000⟩,⟨3/32,9955957/10000000,199609/200000,1197117/1000000⟩,⟨1/8,9921567/10000000,4977979/5000000,3046827/2500000⟩,⟨5/32,395087/400000,310049/312500,311817/250000⟩,⟨3/16,4911323/5000000,1234647/1250000,3203117/2500000⟩,⟨7/32,9757809/10000000,9822647/10000000,206099/156250⟩,⟨1/4,4841229/5000000,975781/1000000,6794799/5000000⟩,⟨5/16,9499177/10000000,9682459/10000000,3498517/2500000⟩,⟨3/8,1158781/1250000,4749589/5000000,14759777/10000000⟩,⟨1/2,4330127/5000000,9270249/10000000,3846351/2500000⟩,⟨5/8,7806247/10000000,1732051/2000000,14877207/10000000⟩,⟨3/4,3307189/5000000,975781/1250000,6856587/5000000⟩,⟨1,0,6614379/10000000,776457/625000⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem good8 : b8.good := bandSound (by decide +kernel) (xs:=slices8) (by decide +kernel)

def packed : ℕ := 0x246139ca800246139ca8002bed082639186e7311a091830a53b00b29a8245a462ae280b9645fda4f2142cb0585c6918c7099ff4917dc68f1f8b3234bbaa463981cd6ae45efb590142ce130493919087d9f1d9179ddbb740b3e5c082a464b99efe3a45de5e54b82d119258e91957c0721991751af1718b4a65baae466120a57c245c99f40fa2d417de1b919b4a90e4c916f7e31568b5651d472467a0bae95a45b17852e62d70f354291a1f0e75359169077aa60b62208192469650c786e4595e98c702d9ff38ab91a96c798369161b6cddd0b6dd2016646b5e5afad64576f2ec9e2dce7f9a291b1bab70cb91598c2afb8b79669c1a46d8c02466e455494746a2dfc98ad591bad91005191508791848b84de9e7a46fed5e6096452ece21e02e2a3ff9a91c4c4f384c9146a901f50b903a559e47281cb0f7645059ff6f42e5776b5c91cf7bd161e913bf07c0e8b9b7a0fde47548a4488644d909f2ac2e843e19b91dafb1933091305dffd10ba69e1a6e4784145e1fe44a90c16022eb09757691e7403a5169123f18d7b0bb1a6c1d247b6b0bd12a4475a65ffc2edc839f791f448a491f9116ab24ce0bbc94514a47ec551fbb6443ed8d09a2f08041c8920211c78b491088ac5ca0bc767128e4824f74474e4404a367dc2f3319f2892109912d4290f990706f0bd21f4e3648608ce999a43c70625c22f5dc6401921fdbf5c7190e9bc24fb8bdcbd4af2489f0bcc94a4386010b462f880a1dc922fd7e037990d90de3310be7414e4e48e069acb3a434194176e2fb1e69f492408a41bc590c785ab0f8bf1ab9c5249249c4764242f9bf4b342fdb5cd099251f089b1090b5237cd58bfbfc777e496b995cdbe42ae82a4a4389c24de2925f9af1acd90a1e758060e2af008c64991731042a425fde25b238bb94a0692692ae2d73908dd13d1e0e32f3f23e49b810bfc12420dd1cd6438dbf3eee9272e7f55b69078e12c1d8e3b1c2f8e49df543948e41b85d9cb438fd0dfec927cca806f990631724878e43705a9a4a071d4b776415f8191ae391eb0b339286ca5c02c904c7326d90e4be3ce124a2f4ae8afa41033dae463940ad4df9290df29efd9034f532d38e546ab80e4a57bb2b6c640a391f27c3962d7c56929b0055faa901c9d48b58e5cf9f3f24a804b588c240407e5c5c39850656992a52516f3590036b68020e6586ecaa4aa8d7dfa1e3fda02edda39a7111bb92af446ec808fe95f91360e6e046cc64ad13ca9d463f701fa5fc39c8d1f5c92b9553dfb18fce79c4130e76605b3a4af955b69ba3f02d484c239ea24ac692c34e6a1608fb2ba00d78e7e9b85de4b20fd678da3e92218b263a0a9938e92cd26f9f128f962047068e86a6ccea4b48103906a3e1e06b82e3a2a5e34992d6d5796648f78ac971d0e8e74a3d24b6e68d3ba63da6840bda3a490bd5d92e0510d85f8f5a5ef11b0e9600a8964b93e3557323d2b99862a3a66b077492e99063be68f3b3754838e9d41aed64bb85aa6e123cad4728183a830306b92f28a992ee8f1b35c1d38ea42ad1f24bdbac3ebee3c2b8cf0aa3a9dfb08592fb36ef3018efa5a38cc8eaabb97ca4bfdb475dce3ba66adfe03ab781dec93038c841868ed8a4b96e8eb0eca1ae4c1e503fd6e3b1de0f5ba3acb4ff0d930b9036afe8eb61543f80eb2d3fc364c4eb7ef29a3a4aaf60aa3acb4ff0d9317cf9a2ab8e80a565d38eb34bb33e4c6fdd8a0ba39b9a1d8183ae16898f931fe3bd1d08e5bf508838ebac08f924c8edd0d4fe39252c762a3af76988293276433e808e366ab51b0ec08e36aa4cabb65902a388d4f3bda3b0d2dd80932e4f25ed88e10066b5b8ec5baa8164cc62b29fea37f20a282e3b2086cb093349d35afc8de8c82b450eca4836764cde1ec633a37535d3b263b31790d3933a47660268dc0aff4d78ece3ad76e4cf37598a4a36b14874c23b4010874933f46e90468d97bdc8518ed197992a4d061448c6e360bcbd5fc3b4c4428b934395c6e888d6df1a5360ed4652c3e4d15e16004e3562e75dda3b56457ec93472cb4d368d434b8c408ed6a0db164d22c3a9b3e34b69b0c5c3b5e1cc87934a058cfad8d17cb7cb58ed84fa6724d2ca39dac63406e6e27c3b63d5812934c1a7d9d48ceb7177120ed979e7664d336667bfa3353cadf403b677a694934d6504c038cbe3d7b178eda21388e4d36f5bf79e329d4702a83b6917cda934de088ecb8c902f88c60eda4ae8fa4d37399955e31e35b4cb43b68c4724934d8604f988c6147a01d8ed9f9b6764d341d3cede312607be5e3b668e6e4934c50cedfd8c3185c15c8ed930bd364d2d88d400a30654c56ac3b62886b0934a3b30d148c00e9ec448ed7f46f424d2368cb7f62fa129159e3b5cbd2b593473fd9e098bcf7420d58ed64961ca4d15a87e2462ed99dfb343b5536c5f934359953678b9d245f4e0ed43684024d043550dd62e0eab08683b4bfe7ca933e83b99a68b69faa76f8ed1ba39664ceef845f762d40503c403b41479759338ba243968b35f6f93a0eced338be4cd5df039a22c6e8d96bc3b3500e969331f6de30f8b011954ad8ecb91a8e24cb8d994a4a2b996318d63b273e0bb932a363ec908acb61ba088ec7f310164c97d5c970a2ac0d0c09a3b180240b932173839a48a94d0290c8ec3fbfd964c72c15cbe629e4d68ffc3b076e2369317aabbab68a5d64a1b98ebfacfcce4c498b9884a29057486fc3af587fdb930cd7921498a251f240f8ebb0bf82e4c1c2488d6a2822aaa3a63ae26aa689300f6684c889ebffb04d0eb611ccce4bea7a465ee273c78e7ee3ace4420e92f4037ac5d89b20646338eb0d2f0d64bb4843e4d62652df52da3ab87170592e5f9067bb897732e5c30eab5c2e524b7a2e3dec22565dde5643aa1de86592d6d6bb4f7893b858f3a0ea585db724b3b69b01be2475749d983a8a177f292c69666b8888fefe421b8e9f78c25e4af829f0d622381a37d6a3a717417092b5365a00488c19cfee48e992a7e6e4ab0645b4ba228a6a83e03a57b189c92a2b28f793888361c5950e929bc6e64a6408895ee218fc9b1f43a3d0eb83928f07e65cc88444c95b00e8bd213ba4a130af7f822091c105b23a21803c3927a332a25488045d6fb28e84d92a3249bd615384a1f9050810e3a058d3e3926433c2fb187c394535e0e7de061ae4963142cdca1e8b78240839e941ac3924d0bc28358781f140f10e76b506da49041e50b561d8337ecac39cc334079234b813b9f873f7437ee8e6f59609648a073aa07e1c778fdcee39ae69d5a921b35bb63f86fc1d38d38e67cf86364838087deee1b687ff3d4398feb9a9920081cf65186b7ec43618e601af2de47cad1a7aba1a5608315e3970c0ee991e49993f788672e157d70e583c28864758c41058619402896863950f612b91c77a5e1b3862cfc75f58e50353eaa46e1d5431761826e122523930903d291a92192f6a85e63d9dbd0e480924624665fb39736170a31d4c2390f952ea91898cb6059859ea4cf2d8e3fb93f6645e52c12b1e15ea1aadd638ee10b999168b968c748556320a470e3746db32455f5e647ca14c69bae8838cc086599146a555749850ce54f480e2eb517a244d4894687a139fb4d5de38a98086391234e43aec84c2be9df20e2604b9ce4444a3ce20e12756623d838868708f90feb2196508477bdf6838e1d376c5243afa5ba12e1147af997038631be8a90d8ceba8cd842be3587f8e144ffcea431586fa1de10169134b2383f4556790b1a22c86383df2ec4630e0b4e740a42763f7c2b60ee20af792381b152a790892a969ca8391a039ef8e023610be41d1c8549ba0daa1ce21037f681f2a905f6617ff3834337b9638df906ea76412819dde760c6ec6f23837d19f759903452f94e782f3f542420defc3892e40792d91dba0b300929fe37ac67c209007ef7ef8b82a3d8d5080de66ca68a3fc4fc8178a09ede388683786eac588fda3a139fa8252e271770ddd02f5123f0b8059dee08a8560d7637612482c8fab310f9f582011217cd8dd38b157e3e4cb332262075f60ba22373b240488f7ad31c26681ae67c7cd0dca03106e3d888f3929a0613038d723714e577b8f491eb378b815ae381758dc06cdec23cbf0e9721604c33e876636ee751008f16127b61381068544c70db6ca6fc23bf02c2069e037011a7fe36c7cf9c78ee1ad1a50b80b14d12000dad1bf9de3b1be260d1202197cf03436a1050f18eabed58c86805b3ae8a38da363eb9a3a422ccf17a00bf805f0e367a105218e74d2019ca80044ec92e8d99a1ac8239630666cf5ff621bf48c3652f86bc8e3c59e1b8c7fac88b3a10d8fd873ca387e6ad2d0dfe014fb1a8362bc368d8e0283eec107f53e8a77e0d86069a96379455917a9fc9d1b95683604711188dc74f03c017efa6ea5428d7c305ada36a4c2af3a5fb357f9fcc35dd0bfac8d8aba3b7e27ea01aacee8d72544fb635afae4ba79f9ca7bd0d435b58e7c48d4cc48acd57e44ecbe050d687359e234b51451d85f85c10297a358e086138d0d6d11f527de8e4d9030d5e8ff7ce33b4f1992fdf6ea3ca7ca3566745558cccb2f59567d8c02fdaa0d54a9825a32af428d861f575014db8353ed4b948c8a95533f67d2e472bfa0d4ac14d9631a403cf195f3fc5e1b443517344f78c47136b61c7ccfb163f30d40d89b4e3093328620df280530f7434ef8ff648c022c7d7da7c7041a5d38d36eeb5222f7ccb875bdf100e0294e34c7eab2e8bbbdfc3c4b7c0ff7f15d0d2d06c4762e60cc334ddef7e056bc034a04c4fc8b742ca70397baed446ce0d231fb2522d3f31f4881edf7c2d3dc3478aeaac8b2b12706657b4cd6a5a98d1939b5d22c17f9f27b5ec6e1863963451213988ae0908e0717ae9ff0e6c8d0f5789b22aeb2247339eae10619f434299df278a94a6755127a864d80d88d05783b9229b8a89b8a5e9508bf6f634022337a8a47538ab567a21c1fced8cfb9be01a28808a7e2fde7bca9fb9633dabfd5c89f8975469779bc5c82ea0cf1c5209a2742c6671e1e6256025e033b36dd0e89a8716044e79561d128f8ce7f3020225ff5a63331e48aae77c8338c2f6e48956e1352bc78ef03abde0cde25559624b644816f5e2ec94f14e336505b228903e6582e17887104f140cd45efe8e2367833e211e14b13907e333df870088af8079fac781e42fbb48cca9ed46a2213152d575dfa62a574c331704dd18859af37a9477b49bb23c8cc0e44dce20b8f8a84b9ddfdd944be32f02a7338802722575b774a1a72ac0cb732bfb61f592c7c33ddc522059ce32c97312687a9c90cb1376debf3c860cad88b94a1df3af935e5daa2ff948832a2daacf874fb39e28c76728a10478ca3e6a79e1c8880bdf6dd8f076f6e0327c5ee6e86f43186f7676057aedb20c9a4c523e1b179ea60bdd73a8680d632560c6208697428ecf2759791d4c58c90bc187a19a108bfc4dd5812e3076322fdd77e8638e6855337528cec5c08c8734f46a1824be21651d3c46e07b43209d39c085d91d3256874b931c0648c7db740a216a2bdf5855d20446059631e3ed2328577e65c58b7448bac4b18c7442e75a151b075145dd040b62a1c31be3428c851541e016e73d769d2e60c6ad9bb3a138d99ea409ce79be76403198a410984b12f9f2bd73653eea850c617aee6611fa75277d9ccaf5ee80e31733e0d0844baf76b8172f23a0c0b8c5825d07610619863d3dcae1978274314e0097d83e4c138d71727e5b373b0c4edd3e8e0ec3034f8d5c9106842843128f48ac837c64e6d2b7209a26c520c459fda7e0d1eb5bd361c73bd12a32310415b7b83129a6ad3771940fab120c3c6de4b60b74af5d87dc563d2378a30df6519982a761b3ac8711da2f37b0c3346a0ce09c4efd33a5c3886b6d7a30bae0dfa823abaa532670a65c458d0c2a2ccdde080f77102e5c1a99cc914309691a6181cca550960702e3ba1868c211f1186065445284e9bfc7664c4c307273312815d21b03e06fb54106ea8c181da02204935a0e001bde1c7f628304e864cc80ec2fc36066f3b6c76360c0f28ab6202ccb5c3f21bbf8c1c6a8302ac888d8079cf853fd6ec0bdef690c063fd8520100582ae35ba0c53bdcc3007430c780060102b1c6e453572068bfd64e7f9ff2e41b9cb1b81c7ddc8e2fe3f13047f90c44f4016dc8d2fe8b8bf496f45dfd56729c269b6294021f42fc0d397e7f1a1977bbf6d4b9694f80bebd62575fb78eb0ceb9b4329a8ef82f9deaddd7ea2008bd9a6ccd8034cf0be321e479f995ab36bbdb2388d21a62f7b359527e28799444a6c4e8fde8d8bda7c448df7acb388f91b03b17dbf22f58ba1937dad84bae776bcec591f50bd1e42e9df5be0485129ae3a3abce22f36750597d31221902b6b4e214f058bc959c241f3c99e960c5ac35f5c4762f1466d377cb351cacef6acca315bf0bc0dd1cc1f1cf8233819aa2e48f3a82ef28ced37c3413e8c7a6a4a4ae6600bb86dcf25efcfafaf8a5a82334497e2ed0ef8487bb3689a68569c718c0aa0bb00d744dedca27e4d59a614b7c5f82eaf8a2ec7b31500d13769430ca4db8ba7bb2a29ebbeeb6ae05a402d36a102e8e5d49f7aadca673f268be2692778b9f770761e9adfae0acda1ed8733d22e6d692da7a28d7d2e8e68386689fb0b974047bde79756d4a299fd4d325322e4cab92279a2786e54a67b1cc8b278b8f1916d5e57b00111659db8b73e302e2c2b838791aac7cbb2672a58963b8b870044d5e358f7776319b99337cd82e0be51327891742e25b66a20aaaba0b7ef5e2b5e1313dd03b1997647e31e2debd88257806cfb5e586618e2c9200b76fa0031df03d3ea741974ff470082dcc060d5777abf48cc9658ee0f12f0b6f0bdc05dcd0ba8192195263923962dac6b67076ed43116a565040523258b672d7f15da97f28b4e992f915fec22d8d0f361765e5b5c37064784f5ec50b5f5dc67dd8597d132f190c88b00922d6dedad675ce086469c63ebbfa40d8b579cbd69d6155b0a2258e949829062d4f06f79753c4a673fe635e55f2ff0b4fea6df5d3cb8d691718c5d3d781e2d305b3af74a921a3f0062d0124b998b4846e145d17c1531ca58a227aeed42d11e7e1174148e55c4d6240f4ae1b8b40b19b29cf26f340a1d87e4508c2e2cf3b3c7c737e90c3e3261b0fd1a468b392bfd79cccc28e767985a2be502c2cd5bafa372e7293acda61202b90590b31b535e1ca6bb73d685835dc43bc82cb7fd90d724e5800789608e800fd60b2a4d4a1dc8059f5dff98115624d0e2c9a7ba1071b41d5da105ffbfa993a8b22f43f25c599e270a097ec99886ec2c7d353d47118799bf875f689b2c480b1ba97529c328818674d7c7a66e6742c60287c7707b6cfd3e75ed461c93d0b146e82fdc0b17de23417a27cd6ca02c435a84a6fdcf7dd9645e3f4e6f9c8b0d4279e9be34d8d8fc977d1cc1a6a2c26c83636f3d1a8c4365da9611fe38b06255c4dbbb293a7f51757862eed82c0a719966e9bd5599d65d1299da120aff172be1b92aaf94a9d731b91eae42bee56b416df928970645c7af89dab0af817e9ddb69d2de7b9170bb590c9a2bd27779b6d55149850c5be27d6b2b8af1270b31b40a0fdfe956e57b855ee2bb6d27526caf99a9de75b492842550aea45eaa5b17156e23b56bf0afc5e62b9b6bccf6c08b82f3ba5aaef923278ae373b701aed30463a4169863f5d7c2b8040d756b6070806e35a13f00de18adcb06f9dac2f19c3f456718671abc2b655190d6ab6c2f666659780d02448ad5fc1371a985986cf6564a726ff9a2b4a9df486a0bafebc4e58db5000508acf56a109a6d681cc00962327f0c162b3025a65695f37bbd21583db908058ac8c00805a421d74cd015fba6f3e3c2b15e7e4b68b15ac15aa579f4819a20ac2382129a1679a5932d5d3ef798002afbe80616257ed9ba2551dac207a00a8916e74570d61e03671319718a5002966839e355f7a1ebe8b46f0ca4ae00a2fc44d4d3e890ef059105ef39b200282b5aa3f4938c640eca3c06d28e2009ea4dba410af7f7e19ecda475abf002736e1b963c34582ba2c311cdad16009b4ba8310d677c57acc0ae9f7bcc00267c1c3c22efca5a1a6c2632e314a0098c5f9c08a1487894ad882f79cd90025f241563219fdb46cf81b48eb57e0096f6f122c6b9cf3fbdd8574fbde60025b3d70e4142d6dbf399105ef39b20096cf5c3901ae73cfef7815d3ef798025b3d70e40000000000000000000000
def table : Mesh := fun i =>
  let k := packed >>> (122*i)
  ⟨(↑(k%2^44:ℕ):ℚ)/10000000000000,(↑((k >>> 44)%2^44:ℕ):ℚ)/10000000000000,
    (↑((k >>> 88)%2^34:ℕ):ℚ)/10000000000⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch0 : table.batch b0 0 3 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch1 : table.batch b1 3 3 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch2 : table.batch b2 6 3 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch3 : table.batch b3 9 4 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch4 : table.batch b4 13 7 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch5 : table.batch b5 20 40 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch6 : table.batch b5 60 40 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch7 : table.batch b5 100 40 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch8 : table.batch b5 140 40 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch9 : table.batch b5 180 40 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch10 : table.batch b5 220 25 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch11 : table.batch b6 245 40 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch12 : table.batch b6 285 21 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch13 : table.batch b7 306 33 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch14 : table.batch b8 339 40 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem batch15 : table.batch b8 379 4 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem certified : table.Regular 383 := by
  refine ⟨by decide,?_,?_,?_,?_,?_⟩
  · have h : (table 0).t = 0 := by decide +kernel
    unfold Mesh.T;rw [h]; norm_num
  · have h : (table 383).t = 1 := by decide +kernel
    unfold Mesh.T;rw [h]; norm_num
  · have h : (table 0).v = 0 := by decide +kernel
    unfold Mesh.V;rw [h]; norm_num
  · have h : (table 383).v = 1 := by decide +kernel
    unfold Mesh.V;rw [h]; norm_num
  intro i hi
  by_cases h0 : i < 3
  · exact table.batch_sound good0 batch0 i (by omega) (by omega)
  by_cases h1 : i < 6
  · exact table.batch_sound good1 batch1 i (by omega) (by omega)
  by_cases h2 : i < 9
  · exact table.batch_sound good2 batch2 i (by omega) (by omega)
  by_cases h3 : i < 13
  · exact table.batch_sound good3 batch3 i (by omega) (by omega)
  by_cases h4 : i < 20
  · exact table.batch_sound good4 batch4 i (by omega) (by omega)
  by_cases h5 : i < 60
  · exact table.batch_sound good5 batch5 i (by omega) (by omega)
  by_cases h6 : i < 100
  · exact table.batch_sound good5 batch6 i (by omega) (by omega)
  by_cases h7 : i < 140
  · exact table.batch_sound good5 batch7 i (by omega) (by omega)
  by_cases h8 : i < 180
  · exact table.batch_sound good5 batch8 i (by omega) (by omega)
  by_cases h9 : i < 220
  · exact table.batch_sound good5 batch9 i (by omega) (by omega)
  by_cases h10 : i < 245
  · exact table.batch_sound good5 batch10 i (by omega) (by omega)
  by_cases h11 : i < 285
  · exact table.batch_sound good6 batch11 i (by omega) (by omega)
  by_cases h12 : i < 306
  · exact table.batch_sound good6 batch12 i (by omega) (by omega)
  by_cases h13 : i < 339
  · exact table.batch_sound good7 batch13 i (by omega) (by omega)
  by_cases h14 : i < 379
  · exact table.batch_sound good8 batch14 i (by omega) (by omega)
  by_cases h15 : i < 383
  · exact table.batch_sound good8 batch15 i (by omega) (by omega)
  omega

-- 覆盖角度差 [0,1.48] 的有理数分段。
def row0 : Strip := ⟨⟨1/32,0,8160273/100000000000,-1/10000000000,781122847/25000000000,9999999999/10000000000,49975587919/50000000000,100012207043/100000000000,99963382891/100000000000,1⟩,[⟨378,383,0⟩,⟨382,46,0⟩,⟨383,0,0⟩],[⟨11,383,4⟩,⟨16,383,13⟩,⟨65,383,39⟩,⟨135,383,97⟩,⟨383,383,209⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest0 : stripTest table 383 (0) row0 = true := by decide +kernel
def row1 : Strip := ⟨⟨1/16,8160273/100000000000,8152039/25000000000,781122847/25000000000,3122965887/50000000000,49975587919/50000000000,4990237553/5000000000,99963382891/100000000000,99816958113/100000000000,1⟩,[⟨370,383,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest1 : stripTest table 383 (1/32) row1 = true := by decide +kernel
def row2 : Strip := ⟨⟨1/8,8152039/25000000000,130807699/100000000000,3122965887/50000000000,779217083/6250000000,4990237553/5000000000,12402470839/12500000000,99853579207/100000000000,99268594859/100000000000,1⟩,[⟨350,383,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest2 : stripTest table 383 (1/16) row2 = true := by decide +kernel
def row3 : Strip := ⟨⟨1/4,130807699/100000000000,265133259/50000000000,779217083/6250000000,4948079183/20000000000,12402470839/12500000000,96891242161/100000000000,49707539617/50000000000,97086554683/100000000000,1⟩,[⟨286,383,0⟩,⟨340,203,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest3 : stripTest table 383 (1/8) row3 = true := by decide +kernel
def row4 : Strip := ⟨⟨5/16,265133259/50000000000,5231709/625000000,4948079183/20000000000,3842981431/12500000000,96891242161/100000000000,47578397397/50000000000,24235017577/25000000000,95205622941/100000000000,1⟩,[⟨306,344,0⟩,⟨329,156,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest4 : stripTest table 383 (1/4) row4 = true := by decide +kernel
def row5 : Strip := ⟨⟨3/8,5231709/625000000,1220812149/100000000000,3842981431/12500000000,18313626449/50000000000,47578397397/50000000000,93050762181/100000000000,95205622941/100000000000,11637448791/12500000000,1⟩,[⟨278,344,0⟩,⟨305,184,0⟩,⟨307,151,0⟩,⟨311,145,0⟩,⟨320,134,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest5 : stripTest table 383 (5/16) row5 = true := by decide +kernel
def row6 : Strip := ⟨⟨25/64,1220812149/100000000000,66470731/5000000000,18313626449/50000000000,38076640889/100000000000,93050762181/100000000000,11558390767/12500000000,93053813961/100000000000,23117544479/25000000000,1⟩,[⟨282,344,0⟩,⟨302,171,0⟩,⟨304,146,0⟩,⟨305,143,0⟩,⟨309,141,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest6 : stripTest table 383 (3/8) row6 = true := by decide +kernel
def row7 : Strip := ⟨⟨51/128,66470731/5000000000,1385684767/100000000000,38076640889/100000000000,19398935481/50000000000,11558390767/12500000000,92166833547/100000000000,46233944549/50000000000,23041899127/25000000000,1⟩,[⟨68,383,0⟩,⟨293,289,0⟩,⟨301,156,0⟩,⟨303,145,0⟩,⟨307,139,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest7 : stripTest table 383 (25/64) row7 = true := by decide +kernel
def row8 : Strip := ⟨⟨13/32,1385684767/100000000000,1443285763/100000000000,19398935481/50000000000,19758366507/50000000000,92166833547/100000000000,91860915569/100000000000,23041899127/25000000000,9186167853/10000000000,1⟩,[⟨11,383,0⟩,⟨289,317,0⟩,⟨299,160,0⟩,⟨301,146,0⟩,⟨306,138,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest8 : stripTest table 383 (51/128) row8 = true := by decide +kernel
def row9 : Strip := ⟨⟨27/64,1443285763/100000000000,781268781/50000000000,19758366507/50000000000,8189435539/20000000000,91860915569/100000000000,91232278477/100000000000,91863967349/100000000000,91235330257/100000000000,1⟩,[⟨252,365,0⟩,⟨293,197,0⟩,⟨296,154,0⟩,⟨297,150,0⟩,⟨298,148,0⟩,⟨300,145,0⟩,⟨304,138,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest9 : stripTest table 383 (13/32) row9 = true := by decide +kernel
def row10 : Strip := ⟨⟨7/16,781268781/50000000000,67491557/4000000000,8189435539/20000000000,4236762571/10000000000,91232278477/100000000000,22645342083/25000000000,91235330257/100000000000,5661526257/6250000000,1⟩,[⟨2,383,0⟩,⟨279,334,0⟩,⟨291,169,0⟩,⟨293,154,0⟩,⟨294,151,0⟩,⟨295,149,0⟩,⟨296,147,0⟩,⟨301,141,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest10 : stripTest table 383 (27/64) row10 = true := by decide +kernel
def row11 : Strip := ⟨⟨29/64,67491557/4000000000,363533209/20000000000,4236762571/10000000000,43777730277/100000000000,22645342083/25000000000,44954172023/50000000000,5661526257/6250000000,3596455833/4000000000,1⟩,[⟨5,383,0⟩,⟨275,325,0⟩,⟨287,171,0⟩,⟨289,157,0⟩,⟨290,154,0⟩,⟨291,152,0⟩,⟨292,151,0⟩,⟨297,144,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest11 : stripTest table 383 (7/16) row11 = true := by decide +kernel
def row12 : Strip := ⟨⟨15/32,363533209/20000000000,1953802797/100000000000,43777730277/100000000000,45177147139/100000000000,44954172023/50000000000,44606684963/50000000000,3596455833/4000000000,44608210853/50000000000,1⟩,[⟨13,383,0⟩,⟨272,301,0⟩,⟨283,173,0⟩,⟨285,160,0⟩,⟨286,157,0⟩,⟨287,155,0⟩,⟨288,154,0⟩,⟨294,146,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest12 : stripTest table 383 (29/64) row12 = true := by decide +kernel
def row13 : Strip := ⟨⟨31/64,1953802797/100000000000,2095841167/100000000000,45177147139/100000000000,5820691831/12500000000,44606684963/50000000000,44248307821/50000000000,44608210853/50000000000,44249833711/50000000000,1⟩,[⟨14,383,0⟩,⟨268,296,0⟩,⟨279,175,0⟩,⟨281,163,0⟩,⟨282,160,0⟩,⟨284,157,0⟩,⟨290,149,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest13 : stripTest table 383 (15/32) row13 = true := by decide +kernel
def row14 : Strip := ⟨⟨1/2,2095841167/100000000000,2243931709/100000000000,5820691831/12500000000,958851077/2000000000,44248307821/50000000000,87758256179/100000000000,44249833711/50000000000,43880653979/50000000000,1⟩,[⟨48,383,0⟩,⟨265,283,0⟩,⟨275,176,0⟩,⟨277,165,0⟩,⟨278,162,0⟩,⟨280,160,0⟩,⟨287,151,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest14 : stripTest table 383 (31/64) row14 = true := by decide +kernel
def row15 : Strip := ⟨⟨33/64,2243931709/100000000000,2398234049/100000000000,958851077/2000000000,9861573713/20000000000,87758256179/100000000000,17399694359/20000000000,43880653979/50000000000,3480060943/4000000000,1⟩,[⟨123,383,0⟩,⟨263,259,0⟩,⟨271,176,0⟩,⟨273,167,0⟩,⟨274,165,0⟩,⟨276,162,0⟩,⟨283,153,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest15 : stripTest table 383 (1/2) row15 = true := by decide +kernel
def row16 : Strip := ⟨⟨17/32,2398234049/100000000000,639729357/25000000000,9861573713/20000000000,50661145471/100000000000,17399694359/20000000000,86217447983/100000000000,3480060943/4000000000,86220499763/100000000000,1⟩,[⟨173,383,0⟩,⟨261,236,0⟩,⟨267,176,0⟩,⟨269,169,0⟩,⟨270,167,0⟩,⟨272,164,0⟩,⟨279,156,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest16 : stripTest table 383 (33/64) row16 = true := by decide +kernel
def row17 : Strip := ⟨⟨35/64,639729357/25000000000,545232259/20000000000,50661145471/100000000000,10400410837/20000000000,86217447983/100000000000,85415375417/100000000000,86220499763/100000000000,85418427197/100000000000,1⟩,[⟨196,344,0⟩,⟨258,222,0⟩,⟨263,177,0⟩,⟨265,171,0⟩,⟨267,168,0⟩,⟨276,158,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest17 : stripTest table 383 (17/32) row17 = true := by decide +kernel
def row18 : Strip := ⟨⟨9/16,545232259/20000000000,2900155941/100000000000,10400410837/20000000000,53330267343/100000000000,85415375417/100000000000,84592449913/100000000000,85418427197/100000000000,21148875423/25000000000,1⟩,[⟨215,343,0⟩,⟨255,208,0⟩,⟨259,177,0⟩,⟨261,173,0⟩,⟨263,170,0⟩,⟨272,160,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest18 : stripTest table 383 (35/64) row18 = true := by decide +kernel
def row19 : Strip := ⟨⟨37/64,2900155941/100000000000,3081103201/100000000000,53330267343/100000000000,54645460681/100000000000,84592449913/100000000000,669990979/800000000,21148875423/25000000000,41875962077/50000000000,1⟩,[⟨173,344,0⟩,⟨248,230,0⟩,⟨254,182,0⟩,⟨256,176,0⟩,⟨259,172,0⟩,⟨268,162,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest19 : stripTest table 383 (9/16) row19 = true := by decide +kernel
def row20 : Strip := ⟨⟨19/32,3081103201/100000000000,3269217211/100000000000,54645460681/100000000000,27973656557/50000000000,669990979/800000000,66307879/80000000,41875962077/50000000000,8288790053/10000000000,1⟩,[⟨7,383,0⟩,⟨233,298,0⟩,⟨248,192,0⟩,⟨251,179,0⟩,⟨254,175,0⟩,⟨264,164,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest20 : stripTest table 383 (37/64) row20 = true := by decide +kernel
def row21 : Strip := ⟨⟨39/64,3269217211/100000000000,216545327/6250000000,27973656557/50000000000,57235506813/100000000000,66307879/80000000,82000589979/100000000000,8288790053/10000000000,82003641759/100000000000,1⟩,[⟨81,383,0⟩,⟨234,261,0⟩,⟨244,189,0⟩,⟨247,180,0⟩,⟨250,176,0⟩,⟨260,166,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest21 : stripTest table 383 (19/32) row21 = true := by decide +kernel
def row22 : Strip := ⟨⟨5/8,216545327/6250000000,916967137/25000000000,57235506813/100000000000,14627431821/25000000000,82000589979/100000000000,4054815597/5000000000,82003641759/100000000000,2027484093/2500000000,1⟩,[⟨167,343,0⟩,⟨234,227,0⟩,⟨240,187,0⟩,⟨242,182,0⟩,⟨245,178,0⟩,⟨256,168,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest22 : stripTest table 383 (39/64) row22 = true := by decide +kernel
def row23 : Strip := ⟨⟨41/64,916967137/25000000000,775780691/20000000000,14627431821/25000000000,59769663443/100000000000,4054815597/5000000000,80172235399/100000000000,2027484093/2500000000,80175287179/100000000000,1⟩,[⟨213,302,0⟩,⟨233,200,0⟩,⟨237,185,0⟩,⟨240,181,0⟩,⟨252,170,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest23 : stripTest table 383 (5/8) row23 = true := by decide +kernel
def row24 : Strip := ⟨⟨21/32,775780691/20000000000,512262791/12500000000,59769663443/100000000000,61015007697/100000000000,80172235399/100000000000,79228585957/100000000000,80175287179/100000000000,79231637737/100000000000,1⟩,[⟨206,300,0⟩,⟨228,202,0⟩,⟨232,187,0⟩,⟨235,183,0⟩,⟨248,172,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest24 : stripTest table 383 (41/64) row24 = true := by decide +kernel
def row25 : Strip := ⟨⟨11/16,512262791/12500000000,2281084529/50000000000,61015007697/100000000000,63460707991/100000000000,79228585957/100000000000,15456698921/20000000000,7924079301/10000000000,38647850829/50000000000,1⟩,[⟨145,343,0⟩,⟨213,231,0⟩,⟨220,196,0⟩,⟨222,191,0⟩,⟨223,189,0⟩,⟨224,188,0⟩,⟨225,187,0⟩,⟨226,186,0⟩,⟨227,185,0⟩,⟨228,184,0⟩,⟨231,181,0⟩,⟨244,171,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest25 : stripTest table 383 (21/32) row25 = true := by decide +kernel
def row26 : Strip := ⟨⟨23/32,2281084529/50000000000,316413563/6250000000,63460707991/100000000000,65844439981/100000000000,15456698921/20000000000,75262937231/100000000000,38647850829/50000000000,15055028857/20000000000,1⟩,[⟨167,296,0⟩,⟨205,217,0⟩,⟨211,196,0⟩,⟨214,192,0⟩,⟨216,189,0⟩,⟨220,186,0⟩,⟨235,174,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest26 : stripTest table 383 (11/16) row26 = true := by decide +kernel
def row27 : Strip := ⟨⟨3/4,316413563/6250000000,2801169991/50000000000,65844439981/100000000000,8520484499/12500000000,75262937231/100000000000,73168886877/100000000000,15055028857/20000000000,7318109393/10000000000,1⟩,[⟨5,378,0⟩,⟨177,283,0⟩,⟨197,208,0⟩,⟨203,196,0⟩,⟨209,190,0⟩,⟨226,177,0⟩,⟨383,0,0⟩],[⟨383,383,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest27 : stripTest table 383 (23/32) row27 = true := by decide +kernel
def row28 : Strip := ⟨⟨25/32,2801169991/50000000000,193269853/3125000000,8520484499/12500000000,14083350227/20000000000,73168886877/100000000000,35501694173/50000000000,7318109393/10000000000,71015595399/100000000000,1⟩,[⟨121,310,0⟩,⟨180,228,0⟩,⟨190,201,0⟩,⟨198,193,0⟩,⟨217,179,0⟩,⟨383,0,0⟩],[⟨383,371,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest28 : stripTest table 383 (3/4) row28 = true := by decide +kernel
def row29 : Strip := ⟨⟨13/16,193269853/3125000000,6813274627/100000000000,14083350227/20000000000,18150216379/25000000000,35501694173/50000000000,17192139053/25000000000,71015595399/100000000000,13756152653/20000000000,1⟩,[⟨11,344,0⟩,⟨156,264,0⟩,⟨175,209,0⟩,⟨185,197,0⟩,⟨207,182,0⟩,⟨383,0,0⟩],[⟨383,352,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest29 : stripTest table 383 (25/32) row29 = true := by decide +kernel
def row30 : Strip := ⟨⟨7/8,6813274627/100000000000,4113794331/50000000000,18150216379/25000000000,76754350213/100000000000,17192139053/25000000000,32049842903/50000000000,68817384359/100000000000,64148513953/100000000000,1⟩,[⟨50,315,0⟩,⟨136,241,0⟩,⟨149,213,0⟩,⟨153,207,0⟩,⟨156,205,0⟩,⟨158,203,0⟩,⟨159,202,0⟩,⟨161,201,0⟩,⟨162,200,0⟩,⟨163,199,0⟩,⟨165,198,0⟩,⟨168,196,0⟩,⟨174,193,0⟩,⟨197,180,0⟩,⟨383,0,0⟩],[⟨383,344,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest30 : stripTest table 383 (13/16) row30 = true := by decide +kernel
def row31 : Strip := ⟨⟨15/16,4113794331/50000000000,9888841937/100000000000,76754350213/100000000000,2519003463/3125000000,32049842903/50000000000,59180507499/100000000000,64148513953/100000000000,29614667823/50000000000,1⟩,[⟨91,268,0⟩,⟨116,220,0⟩,⟨124,211,0⟩,⟨128,207,0⟩,⟨131,205,0⟩,⟨135,203,0⟩,⟨139,200,0⟩,⟨147,196,0⟩,⟨175,183,0⟩,⟨383,0,0⟩],[⟨383,343,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest31 : stripTest table 383 (7/8) row31 = true := by decide +kernel
def row32 : Strip := ⟨⟨1,9888841937/100000000000,11856645669/100000000000,2519003463/3125000000,8414709847/10000000000,59180507499/100000000000,3376889411/6250000000,29614667823/50000000000,54079058723/100000000000,1⟩,[⟨58,258,0⟩,⟨83,220,0⟩,⟨91,212,0⟩,⟨95,209,0⟩,⟨99,207,0⟩,⟨103,205,0⟩,⟨108,202,0⟩,⟨117,198,0⟩,⟨151,185,0⟩,⟨383,0,0⟩],[⟨383,343,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest32 : stripTest table 383 (15/16) row32 = true := by decide +kernel
def row33 : Strip := ⟨⟨17/16,11856645669/100000000000,2843029889/20000000000,8414709847/10000000000,43678746753/50000000000,3376889411/6250000000,1216724169/2500000000,54079058723/100000000000,48717794907/100000000000,1⟩,[⟨12,269,0⟩,⟨36,229,0⟩,⟨50,215,0⟩,⟨55,211,0⟩,⟨58,209,0⟩,⟨60,208,0⟩,⟨62,207,0⟩,⟨64,206,0⟩,⟨66,205,0⟩,⟨70,204,0⟩,⟨75,202,0⟩,⟨85,198,0⟩,⟨125,185,0⟩,⟨383,0,0⟩],[⟨383,324,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest33 : stripTest table 383 (1) row33 = true := by decide +kernel
def row34 : Strip := ⟨⟨35/32,2843029889/20000000000,15577379167/100000000000,43678746753/50000000000,5552218727/6250000000,1216724169/2500000000,45915727179/100000000000,48681173813/100000000000,5740991779/12500000000,1⟩,[⟨11,261,0⟩,⟨23,220,0⟩,⟨45,205,0⟩,⟨95,189,0⟩,⟨383,0,0⟩],[⟨383,312,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest34 : stripTest table 383 (17/16) row34 = true := by decide +kernel
def row35 : Strip := ⟨⟨9/8,15577379167/100000000000,1708800803/10000000000,5552218727/6250000000,90226759399/100000000000,45915727179/100000000000,43117651669/100000000000,5740991779/12500000000,43129858723/100000000000,1⟩,[⟨7,271,0⟩,⟨14,222,0⟩,⟨24,204,0⟩,⟨78,189,0⟩,⟨383,0,0⟩],[⟨383,298,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest35 : stripTest table 383 (35/32) row35 = true := by decide +kernel
def row36 : Strip := ⟨⟨37/32,1708800803/10000000000,938663859/5000000000,90226759399/100000000000,22882478567/25000000000,43117651669/100000000000,8055494501/20000000000,43129858723/100000000000,20144839779/50000000000,1⟩,[⟨12,225,0⟩,⟨14,204,0⟩,⟨15,196,0⟩,⟨61,185,0⟩,⟨383,0,0⟩],[⟨383,287,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest36 : stripTest table 383 (9/8) row36 = true := by decide +kernel
def row37 : Strip := ⟨⟨19/16,938663859/5000000000,20666888927/100000000000,22882478567/25000000000,5796480733/6250000000,8055494501/20000000000,584343173/1562500000,20144839779/50000000000,299281361/800000000,1⟩,[⟨11,218,0⟩,⟨13,200,0⟩,⟨43,184,0⟩,⟨383,0,0⟩],[⟨383,274,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest37 : stripTest table 383 (37/32) row37 = true := by decide +kernel
def row38 : Strip := ⟨⟨39/32,20666888927/100000000000,1140655747/5000000000,5796480733/6250000000,93866906547/100000000000,584343173/1562500000,34481935163/100000000000,299281361/800000000,4311767777/12500000000,1⟩,[⟨7,219,0⟩,⟨11,201,0⟩,⟨23,183,0⟩,⟨383,0,0⟩],[⟨383,260,12⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest38 : stripTest table 383 (19/16) row38 = true := by decide +kernel
def row39 : Strip := ⟨⟨5/4,1140655747/5000000000,6317933359/25000000000,93866906547/100000000000,3795938477/4000000000,34481935163/100000000000,31532236229/100000000000,4311767777/12500000000,15772221641/50000000000,1⟩,[⟨7,205,0⟩,⟨10,193,0⟩,⟨15,176,0⟩,⟨383,0,0⟩],[⟨295,245,11⟩,⟨383,292,321⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest39 : stripTest table 383 (39/32) row39 = true := by decide +kernel
def row40 : Strip := ⟨⟨103/80,6317933359/25000000000,718862867/2500000000,3795938477/4000000000,96013926003/100000000000,31532236229/100000000000,27952209411/100000000000,3943726797/12500000000,13984893779/50000000000,19784023801/20000000000⟩,[⟨3,200,0⟩,⟨6,192,0⟩,⟨7,187,0⟩,⟨8,184,0⟩,⟨13,173,0⟩,⟨383,0,0⟩],[⟨141,222,9⟩,⟨383,275,213⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest40 : stripTest table 383 (5/4) row40 = true := by decide +kernel
def row41 : Strip := ⟨⟨209/160,718862867/2500000000,3077508327/10000000000,96013926003/100000000000,96521122267/100000000000,27952209411/100000000000,522942809/2000000000,6989150991/25000000000,26151535003/100000000000,4971374673/5000000000⟩,[⟨5,185,0⟩,⟨11,173,0⟩,⟨383,0,0⟩],[⟨93,210,8⟩,⟨383,265,179⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest41 : stripTest table 383 (103/80) row41 = true := by decide +kernel
def row42 : Strip := ⟨⟨53/40,3077508327/10000000000,33031826147/100000000000,96521122267/100000000000,96994386319/100000000000,522942809/2000000000,6083219851/25000000000,26151535003/100000000000,24337273957/100000000000,98017050031/100000000000⟩,[⟨4,178,0⟩,⟨10,168,0⟩,⟨383,0,0⟩],[⟨15,196,6⟩,⟨383,249,124⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest42 : stripTest table 383 (209/160) row42 = true := by decide +kernel
def row43 : Strip := ⟨⟨43/32,33031826147/100000000000,35578290479/100000000000,96994386319/100000000000,4871677589/5000000000,6083219851/25000000000,22510064081/100000000000,24337273957/100000000000,11257229317/50000000000,95640451701/100000000000⟩,[⟨1,176,0⟩,⟨3,170,0⟩,⟨9,162,0⟩,⟨383,0,0⟩],[⟨13,180,5⟩,⟨383,234,100⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest43 : stripTest table 383 (53/40) row43 = true := by decide +kernel
def row44 : Strip := ⟨⟨109/80,35578290479/100000000000,962223941/2500000000,4871677589/5000000000,48919232131/50000000000,22510064081/100000000000,161557307/781250000,11257229317/50000000000,20683729849/100000000000,92173657803/100000000000⟩,[⟨2,162,0⟩,⟨8,155,0⟩,⟨383,0,0⟩],[⟨11,169,4⟩,⟨383,217,78⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest44 : stripTest table 383 (43/32) row44 = true := by decide +kernel
def row45 : Strip := ⟨⟨221/160,962223941/2500000000,41872245629/100000000000,48919232131/50000000000,98208981417/100000000000,161557307/781250000,4710334161/25000000000,20683729849/100000000000,9422865599/50000000000,87473044011/100000000000⟩,[⟨6,148,0⟩,⟨383,0,0⟩],[⟨11,160,4⟩,⟨383,202,78⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest45 : stripTest table 383 (109/80) row45 = true := by decide +kernel
def row46 : Strip := ⟨⟨7/5,41872245629/100000000000,45895926587/100000000000,98208981417/100000000000,24636243247/25000000000,4710334161/25000000000,424917857/2500000000,9422865599/50000000000,17001108833/100000000000,81362511431/100000000000⟩,[⟨5,136,0⟩,⟨383,0,0⟩],[⟨9,153,3⟩,⟨183,178,27⟩,⟨383,218,243⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest46 : stripTest table 383 (221/160) row46 = true := by decide +kernel
def row47 : Strip := ⟨⟨567/400,45895926587/100000000000,50476012691/100000000000,24636243247/25000000000,98827310993/100000000000,424917857/2500000000,7634831359/50000000000,17000542427/100000000000,3054698173/20000000000,74178656619/100000000000⟩,[⟨2,120,0⟩,⟨383,0,0⟩],[⟨8,144,3⟩,⟨71,154,12⟩,⟨383,192,164⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest47 : stripTest table 383 (7/5) row47 = true := by decide +kernel
def row48 : Strip := ⟨⟨287/200,50476012691/100000000000,7035951933/12500000000,98827310993/100000000000,49539691953/50000000000,7634831359/50000000000,13537934943/100000000000,3054698173/20000000000,1354176309/10000000000,65258438853/100000000000⟩,[⟨383,0,0⟩],[⟨6,131,2⟩,⟨12,131,8⟩,⟨173,150,52⟩,⟨383,185,236⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest48 : stripTest table 383 (567/400) row48 = true := by decide +kernel
def row49 : Strip := ⟨⟨581/400,7035951933/12500000000,64297767087/100000000000,49539691953/50000000000,24825278633/25000000000,13537934943/100000000000,73762883/625000000,1354176309/10000000000,11805889427/100000000000,27001780591/50000000000⟩,[⟨383,0,0⟩],[⟨6,112,2⟩,⟨8,115,7⟩,⟨10,117,8⟩,⟨14,118,11⟩,⟨184,130,76⟩,⟨383,162,244⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest49 : stripTest table 383 (287/200) row49 = true := by decide +kernel
def row50 : Strip := ⟨⟨1169/800,64297767087/100000000000,17477613011/25000000000,24825278633/25000000000,1553134061/1562500000,73762883/625000000,546636791/5000000000,11803018333/100000000000,10933692873/100000000000,5880742417/12500000000⟩,[⟨383,0,0⟩],[⟨8,98,3⟩,⟨14,100,10⟩,⟨139,111,60⟩,⟨383,141,212⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest50 : stripTest table 383 (581/400) row50 = true := by decide +kernel
def row51 : Strip := ⟨⟨147/100,17477613011/25000000000,78010835861/100000000000,1553134061/1562500000,99492434967/100000000000,546636791/5000000000,628910833/6250000000,10933692873/100000000000,10063530381/100000000000,3840205599/10000000000⟩,[⟨383,0,0⟩],[⟨9,83,3⟩,⟨15,87,11⟩,⟨134,90,68⟩,⟨383,117,208⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest51 : stripTest table 383 (1169/800) row51 = true := by decide +kernel
def row52 : Strip := ⟨⟨294817/200000,78010835861/100000000000,83907343491/100000000000,99492434967/100000000000,4976635517/5000000000,628910833/6250000000,301751997/3125000000,10062781941/100000000000,2414068129/25000000000,6616788829/20000000000⟩,[⟨383,0,0⟩],[⟨10,61,4⟩,⟨71,67,13⟩,⟨262,88,146⟩,⟨383,116,299⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest52 : stripTest table 383 (147/100) row52 = true := by decide +kernel
def row53 : Strip := ⟨⟨147817/100000,83907343491/100000000000,99858535143/100000000000,4976635517/5000000000,9957132479/10000000000,301751997/3125000000,4624696673/50000000000,2414068129/25000000000,9249601959/100000000000,22131376151/100000000000⟩,[⟨383,0,0⟩],[⟨10,41,4⟩,⟨13,49,11⟩,⟨60,49,18⟩,⟨151,51,101⟩,⟨383,63,220⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest53 : stripTest table 383 (294817/200000) row53 = true := by decide +kernel
def row54 : Strip := ⟨⟨37/25,1,1,9957132479/10000000000,99588084443/100000000000,4624696673/50000000000,2266790609/25000000000,924943523/10000000000,9067204319/100000000000,22053216499/100000000000⟩,[⟨383,0,0⟩],[⟨12,0,5⟩,⟨138,0,40⟩,⟨383,60,211⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem rowTest54 : stripTest table 383 (147817/100000) row54 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem allRows (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1.48) : covered table 383 t := by
  by_cases e0 : t ≤ ↑(1/32:ℚ)
  · exact stripSound certified rowTest0 t (by simpa using h0) e0
  by_cases e1 : t ≤ ↑(1/16:ℚ)
  · exact stripSound certified rowTest1 t (by exact (not_le.mp e0).le) e1
  by_cases e2 : t ≤ ↑(1/8:ℚ)
  · exact stripSound certified rowTest2 t (by exact (not_le.mp e1).le) e2
  by_cases e3 : t ≤ ↑(1/4:ℚ)
  · exact stripSound certified rowTest3 t (by exact (not_le.mp e2).le) e3
  by_cases e4 : t ≤ ↑(5/16:ℚ)
  · exact stripSound certified rowTest4 t (by exact (not_le.mp e3).le) e4
  by_cases e5 : t ≤ ↑(3/8:ℚ)
  · exact stripSound certified rowTest5 t (by exact (not_le.mp e4).le) e5
  by_cases e6 : t ≤ ↑(25/64:ℚ)
  · exact stripSound certified rowTest6 t (by exact (not_le.mp e5).le) e6
  by_cases e7 : t ≤ ↑(51/128:ℚ)
  · exact stripSound certified rowTest7 t (by exact (not_le.mp e6).le) e7
  by_cases e8 : t ≤ ↑(13/32:ℚ)
  · exact stripSound certified rowTest8 t (by exact (not_le.mp e7).le) e8
  by_cases e9 : t ≤ ↑(27/64:ℚ)
  · exact stripSound certified rowTest9 t (by exact (not_le.mp e8).le) e9
  by_cases e10 : t ≤ ↑(7/16:ℚ)
  · exact stripSound certified rowTest10 t (by exact (not_le.mp e9).le) e10
  by_cases e11 : t ≤ ↑(29/64:ℚ)
  · exact stripSound certified rowTest11 t (by exact (not_le.mp e10).le) e11
  by_cases e12 : t ≤ ↑(15/32:ℚ)
  · exact stripSound certified rowTest12 t (by exact (not_le.mp e11).le) e12
  by_cases e13 : t ≤ ↑(31/64:ℚ)
  · exact stripSound certified rowTest13 t (by exact (not_le.mp e12).le) e13
  by_cases e14 : t ≤ ↑(1/2:ℚ)
  · exact stripSound certified rowTest14 t (by exact (not_le.mp e13).le) e14
  by_cases e15 : t ≤ ↑(33/64:ℚ)
  · exact stripSound certified rowTest15 t (by exact (not_le.mp e14).le) e15
  by_cases e16 : t ≤ ↑(17/32:ℚ)
  · exact stripSound certified rowTest16 t (by exact (not_le.mp e15).le) e16
  by_cases e17 : t ≤ ↑(35/64:ℚ)
  · exact stripSound certified rowTest17 t (by exact (not_le.mp e16).le) e17
  by_cases e18 : t ≤ ↑(9/16:ℚ)
  · exact stripSound certified rowTest18 t (by exact (not_le.mp e17).le) e18
  by_cases e19 : t ≤ ↑(37/64:ℚ)
  · exact stripSound certified rowTest19 t (by exact (not_le.mp e18).le) e19
  by_cases e20 : t ≤ ↑(19/32:ℚ)
  · exact stripSound certified rowTest20 t (by exact (not_le.mp e19).le) e20
  by_cases e21 : t ≤ ↑(39/64:ℚ)
  · exact stripSound certified rowTest21 t (by exact (not_le.mp e20).le) e21
  by_cases e22 : t ≤ ↑(5/8:ℚ)
  · exact stripSound certified rowTest22 t (by exact (not_le.mp e21).le) e22
  by_cases e23 : t ≤ ↑(41/64:ℚ)
  · exact stripSound certified rowTest23 t (by exact (not_le.mp e22).le) e23
  by_cases e24 : t ≤ ↑(21/32:ℚ)
  · exact stripSound certified rowTest24 t (by exact (not_le.mp e23).le) e24
  by_cases e25 : t ≤ ↑(11/16:ℚ)
  · exact stripSound certified rowTest25 t (by exact (not_le.mp e24).le) e25
  by_cases e26 : t ≤ ↑(23/32:ℚ)
  · exact stripSound certified rowTest26 t (by exact (not_le.mp e25).le) e26
  by_cases e27 : t ≤ ↑(3/4:ℚ)
  · exact stripSound certified rowTest27 t (by exact (not_le.mp e26).le) e27
  by_cases e28 : t ≤ ↑(25/32:ℚ)
  · exact stripSound certified rowTest28 t (by exact (not_le.mp e27).le) e28
  by_cases e29 : t ≤ ↑(13/16:ℚ)
  · exact stripSound certified rowTest29 t (by exact (not_le.mp e28).le) e29
  by_cases e30 : t ≤ ↑(7/8:ℚ)
  · exact stripSound certified rowTest30 t (by exact (not_le.mp e29).le) e30
  by_cases e31 : t ≤ ↑(15/16:ℚ)
  · exact stripSound certified rowTest31 t (by exact (not_le.mp e30).le) e31
  by_cases e32 : t ≤ ↑(1:ℚ)
  · exact stripSound certified rowTest32 t (by exact (not_le.mp e31).le) e32
  by_cases e33 : t ≤ ↑(17/16:ℚ)
  · exact stripSound certified rowTest33 t (by exact (not_le.mp e32).le) e33
  by_cases e34 : t ≤ ↑(35/32:ℚ)
  · exact stripSound certified rowTest34 t (by exact (not_le.mp e33).le) e34
  by_cases e35 : t ≤ ↑(9/8:ℚ)
  · exact stripSound certified rowTest35 t (by exact (not_le.mp e34).le) e35
  by_cases e36 : t ≤ ↑(37/32:ℚ)
  · exact stripSound certified rowTest36 t (by exact (not_le.mp e35).le) e36
  by_cases e37 : t ≤ ↑(19/16:ℚ)
  · exact stripSound certified rowTest37 t (by exact (not_le.mp e36).le) e37
  by_cases e38 : t ≤ ↑(39/32:ℚ)
  · exact stripSound certified rowTest38 t (by exact (not_le.mp e37).le) e38
  by_cases e39 : t ≤ ↑(5/4:ℚ)
  · exact stripSound certified rowTest39 t (by exact (not_le.mp e38).le) e39
  by_cases e40 : t ≤ ↑(103/80:ℚ)
  · exact stripSound certified rowTest40 t (by exact (not_le.mp e39).le) e40
  by_cases e41 : t ≤ ↑(209/160:ℚ)
  · exact stripSound certified rowTest41 t (by exact (not_le.mp e40).le) e41
  by_cases e42 : t ≤ ↑(53/40:ℚ)
  · exact stripSound certified rowTest42 t (by exact (not_le.mp e41).le) e42
  by_cases e43 : t ≤ ↑(43/32:ℚ)
  · exact stripSound certified rowTest43 t (by exact (not_le.mp e42).le) e43
  by_cases e44 : t ≤ ↑(109/80:ℚ)
  · exact stripSound certified rowTest44 t (by exact (not_le.mp e43).le) e44
  by_cases e45 : t ≤ ↑(221/160:ℚ)
  · exact stripSound certified rowTest45 t (by exact (not_le.mp e44).le) e45
  by_cases e46 : t ≤ ↑(7/5:ℚ)
  · exact stripSound certified rowTest46 t (by exact (not_le.mp e45).le) e46
  by_cases e47 : t ≤ ↑(567/400:ℚ)
  · exact stripSound certified rowTest47 t (by exact (not_le.mp e46).le) e47
  by_cases e48 : t ≤ ↑(287/200:ℚ)
  · exact stripSound certified rowTest48 t (by exact (not_le.mp e47).le) e48
  by_cases e49 : t ≤ ↑(581/400:ℚ)
  · exact stripSound certified rowTest49 t (by exact (not_le.mp e48).le) e49
  by_cases e50 : t ≤ ↑(1169/800:ℚ)
  · exact stripSound certified rowTest50 t (by exact (not_le.mp e49).le) e50
  by_cases e51 : t ≤ ↑(147/100:ℚ)
  · exact stripSound certified rowTest51 t (by exact (not_le.mp e50).le) e51
  by_cases e52 : t ≤ ↑(294817/200000:ℚ)
  · exact stripSound certified rowTest52 t (by exact (not_le.mp e51).le) e52
  by_cases e53 : t ≤ ↑(147817/100000:ℚ)
  · exact stripSound certified rowTest53 t (by exact (not_le.mp e52).le) e53
  by_cases e54 : t ≤ ↑(37/25:ℚ)
  · exact stripSound certified rowTest54 t (by exact (not_le.mp e53).le) e54
  norm_num at e54
  linarith only [h1,e54]

theorem profile_passes : Passes 1.5948 (W (table.Q 383)) :=
  ⟨candidate certified.shape,diff certified.shape,corner certified allRows⟩

end PlaneProfile
end

open PlaneProfile DelaunayDirect.SaturatedPrice
set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_sharp_plane_spanner_stretch_factor_R1_H2_R1.H2 := by
  refine ⟨W (table.Q 383),profile_passes.1.2.2.1,?_⟩
  intro σ τ e b h0 h1 h2 h3 h4 h5
  exact profile_passes.localComparison (σ:=σ) (τ:=τ) (e:=e) (b:=b) ⟨h0,h1,h2,h3,h4,h5⟩

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 Ramulus Authors

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
