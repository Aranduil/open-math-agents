import OMAReductions.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H4_R1_H4_R1

-- 改编自 lefttosolve2/open-math-agents @ 9a3fcaa9，Apache-2.0。
-- 原文件为 Erdos462.erdos_462.R1.H1.R2.H4.R1.H4.R1.H3.lean，沿用 @laurilehtinen 对 OpenAI 证明的移植。
-- 本题将数域上的比较定理与临界线上的分析估计相接。

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
-- Folded single-file step proof (<= 1,850 KiB) combining reduction + child proofs.

section

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Radial ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public instance : SigmaFinite rayMeasure := by unfold rayMeasure; infer_instance
lemma ae_pos_ray : ∀ᵐ r ∂rayMeasure, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
lemma setIntegral_ray {s : Set ℝ} (hs : MeasurableSet s) (hpos : s ⊆ Set.Ioi 0)
    (f : ℝ → ℝ) :
    ∫ r in s, f r ∂rayMeasure = ∫ r in s, (r ^ 2)⁻¹ * f r := by
  rw [rayMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs, Measure.restrict_restrict hs,
    Set.inter_eq_self_of_subset_left hpos]
  simp [ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))]
lemma rayMeasure_Ioi {a : ℝ} (ha : 0 < a) :
    rayMeasure (Set.Ioi a) = ENNReal.ofReal a⁻¹ := by
  have h : rayMeasure.real (Set.Ioi a) = a⁻¹ := by
    have key := setIntegral_ray measurableSet_Ioi (Set.Ioi_subset_Ioi ha.le) (fun _ => 1)
    simp only [mul_one, setIntegral_const, smul_eq_mul] at key
    rw [key]
    convert! integral_Ioi_rpow_of_lt (a := -2) (by norm_num) ha using 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [Real.rpow_neg (ha.trans hx).le, Real.rpow_ofNat]
    · norm_num
      rw [Real.rpow_neg ha.le, Real.rpow_one]
  have fin : rayMeasure (Set.Ioi a) ≠ ∞ := by
    intro he
    rw [Measure.real, he, ENNReal.toReal_top] at h
    exact (inv_pos.mpr ha).ne h
  rw [← h, Measure.real, ENNReal.ofReal_toReal fin]
lemma radial_tail {ρ : Plane → ℝ} (hc : Continuous ρ)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x) {a : ℝ} (ha : 0 < a) :
    radial {x | a < ρ x} = ENNReal.ofReal ((∫ x, max (ρ x) 0 ∂angular) / a) := by
  have ms := measurableSet_lt (measurable_const (a := a)) hc.measurable
  rw [radial_def, Measure.map_apply (by fun_prop) ms, Measure.prod_apply (ms.preimage (by fun_prop)),
    ← integral_div,
    ofReal_integral_eq_lintegral_ofReal (Continuous.integrable_angular (by fun_prop))
      (.of_forall fun _ => div_nonneg (le_max_right _ _) ha.le)]
  refine lintegral_congr fun x => ?_
  change rayMeasure {r | a < ρ (r • x)} = ENNReal.ofReal (max (ρ x) 0 / a)
  rcases le_or_gt (ρ x) 0 with h | h
  · rw [max_eq_right h, zero_div, ENNReal.ofReal_zero, ← measure_empty (μ := rayMeasure)]
    refine measure_congr ?_
    filter_upwards [ae_pos_ray] with r hr
    have : ¬ a < ρ (r • x) := by
      rw [hom r hr]
      exact not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hr.le h).trans ha.le)
    exact eq_false this
  · rw [max_eq_left h.le, ← inv_div, ← rayMeasure_Ioi (div_pos ha h)]
    refine measure_congr ?_
    filter_upwards [ae_pos_ray] with r hr
    change (a < ρ (r • x)) = (a / ρ x < r)
    rw [hom r hr, div_lt_iff₀ h]
open scoped Topology in
lemma radial_lt_top {s : Set Plane} (hs : sᶜ ∈ 𝓝 (0 : Plane)) : radial s < ∞ := by
  obtain ⟨a, ha, h⟩ := Metric.mem_nhds_iff.mp hs
  have sub : s ⊆ {x | a / 2 < ‖x‖} := by
    intro x hx
    by_contra! hn
    have : ‖x‖ < a := (le_of_not_gt hn).trans_lt (half_lt_self ha)
    exact h (Metric.mem_ball.mpr (by rwa [dist_zero_right])) hx
  refine (measure_mono sub).trans_lt ?_
  rw [radial_tail continuous_norm (by
    intro r hr x; rw [norm_smul, Real.norm_of_nonneg hr.le]) (half_pos ha)]
  exact ENNReal.ofReal_lt_top
lemma integrable_radial_iff {f : Plane → ℝ} (hf : Measurable f) :
    Integrable f radial ↔
      (∀ᵐ θ ∂angular, Integrable (fun r => f (r • θ)) rayMeasure) ∧
      Integrable (fun θ => ∫ r, ‖f (r • θ)‖ ∂rayMeasure) angular := by
  rw [radial_def, integrable_map_measure hf.aestronglyMeasurable (by fun_prop),
    integrable_prod_iff (by exact (hf.comp (by fun_prop)).aestronglyMeasurable)]
  rfl
lemma integral_radial_aux {f : Plane → ℝ} (hf : Integrable f radial) :
    Integrable (fun θ => ∫ r, f (r • θ) ∂rayMeasure) angular ∧
      (∫ x, f x ∂radial) = ∫ θ, ∫ r, f (r • θ) ∂rayMeasure ∂angular := by
  rw [radial_def] at hf ⊢
  have h := (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mp hf
  exact ⟨h.integral_prod_left,
    (integral_map (by fun_prop) hf.aestronglyMeasurable).trans (integral_prod _ h)⟩
lemma integral_radial {f : Plane → ℝ} (hf : Integrable f radial) :
    (∫ x, f x ∂radial) = ∫ θ, ∫ r, f (r • θ) ∂rayMeasure ∂angular :=
  (integral_radial_aux hf).2
lemma setIntegral_Icc_ray {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Set.Icc a b, r ∂rayMeasure = Real.log b - Real.log a := by
  rw [setIntegral_ray measurableSet_Icc (fun r hr => ha.trans_le hr.1)]
  simp_rw [show ∀ r : ℝ, (r ^ 2)⁻¹ * r = r⁻¹ from fun r => by
    by_cases h : r = 0
    · simp [h]
    · field_simp]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab), Real.log_div (ha.trans_le hab).ne' ha.ne']
lemma integrableOn_Icc_ray {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r => r) (Set.Icc a b) rayMeasure := by
  refine IntegrableOn.of_bound ?_ (by fun_prop) b ?_
  · have : Set.Icc a b ⊆ Set.Ioi (a / 2) := fun _ h => (half_lt_self ha).trans_le h.1
    refine (measure_mono this).trans_lt ?_
    rw [rayMeasure_Ioi (half_pos ha)]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa [Real.norm_of_nonneg (ha.le.trans hr.1)] using hr.2
private lemma shell_ray {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ f : Plane → ℝ}
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0)
    (x : Plane) :
    let g := (ρ ⁻¹' Set.Icc a b).indicator f
    Integrable (fun r => g (r • x)) rayMeasure ∧
      (∫ r, g (r • x) ∂rayMeasure) = (Real.log b - Real.log a) * f x := by
  classical
  intro g
  obtain h | h := le_or_gt (ρ x) 0
  · have he : (fun r => g (r • x)) =ᵐ[rayMeasure] 0 := by
      filter_upwards [ae_pos_ray] with r hr
      simp [g, Set.indicator_apply, hf r hr, hf0 x h]
    refine ⟨(integrable_zero _ _ _).congr he.symm, ?_⟩
    rw [integral_congr_ae he, hf0 x h]
    simp
  · have he : (fun r => g (r • x)) =ᵐ[rayMeasure]
        (Set.Icc (a / ρ x) (b / ρ x)).indicator (fun r => r * f x) := by
      filter_upwards [ae_pos_ray] with r hr
      simp [g, Set.indicator_apply, hρ r hr, hf r hr, div_le_iff₀ h, le_div_iff₀ h]
    constructor
    · refine Integrable.congr ((integrable_indicator_iff measurableSet_Icc).mpr ?_) he.symm
      exact (integrableOn_Icc_ray (div_pos ha h)).mul_const _
    · rw [integral_congr_ae he, integral_indicator measurableSet_Icc,
        integral_mul_const, setIntegral_Icc_ray (div_pos ha h)
          (div_le_div_of_nonneg_right hab h.le),
        Real.log_div (ha.trans_le hab).ne' h.ne', Real.log_div ha.ne' h.ne',
        sub_sub_sub_cancel_right]
lemma shell_integral_of_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ρ f : Plane → ℝ} (mρ : Measurable ρ) (mf : Measurable f) (if' : Integrable f angular)
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0) :
    IntegrableOn f (ρ ⁻¹' Set.Icc a b) radial ∧
      (∫ x in ρ ⁻¹' Set.Icc a b, f x ∂radial) =
        (Real.log b - Real.log a) * ∫ x, f x ∂angular := by
  let h := shell_ray ha hab hρ hf hf0
  have ms := mρ (measurableSet_Icc (a := a) (b := b))
  have hi : Integrable ((ρ ⁻¹' Set.Icc a b).indicator f) radial := by
    rw [integrable_radial_iff (mf.indicator ms)]
    refine ⟨.of_forall fun x => (h x).1, ?_⟩
    refine (if'.norm.const_mul (Real.log b - Real.log a)).congr (.of_forall fun x => ?_)
    simpa only [norm_indicator_eq_indicator_norm] using (shell_ray ha hab (f := fun x => ‖f x‖) hρ
      (fun r hr x => by rw [hf r hr, norm_mul, Real.norm_of_nonneg hr.le])
      (fun x hx => by rw [hf0 x hx, norm_zero]) x).2.symm
  refine ⟨(integrable_indicator_iff ms).mp hi, ?_⟩
  rw [← integral_indicator ms, integral_radial hi, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => (h x).2)
lemma shell_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ f : Plane → ℝ}
    (cρ : Continuous ρ) (cf : Continuous f)
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0) :
    IntegrableOn f (ρ ⁻¹' Set.Icc a b) radial ∧
      (∫ x in ρ ⁻¹' Set.Icc a b, f x ∂radial) =
        (Real.log b - Real.log a) * ∫ x, f x ∂angular :=
  shell_integral_of_integrable ha hab cρ.measurable cf.measurable cf.integrable_angular hρ hf hf0
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Batch ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {q : ℕ} {E : Type}
public structure IsProbe (f : PL) : Prop where
  nonneg : ∀ P, 0 ≤ f P
  bounded : ∃ c, ∀ P, f P ≤ c
  vanishes : ∀ᶠ P in 𝓝 0, f P = 0
theorem IsProbe.zero {f : PL} (hf : IsProbe f) : f 0 = 0 :=
  hf.vanishes.self_of_nhds
theorem IsProbe.smul {f : PL} (hf : IsProbe f) {r : ℝ} (hr : 0 ≤ r) : IsProbe (r • f) where
  nonneg P := mul_nonneg hr (hf.nonneg P)
  bounded := hf.bounded.elim fun c hc ↦
    ⟨r * c, fun P ↦ mul_le_mul_of_nonneg_left (hc P) hr⟩
  vanishes := hf.vanishes.mono fun _ h ↦ mul_eq_zero_of_right _ h
public abbrev Batch (q : ℕ) (E : Type) := Set ((E → ZMod q) × PL)
public def singleBand {i : Type} (x : E → i → ZMod q) (f : PL) : Batch q E :=
  Set.range fun a ↦ ((fun e ↦ x e a), f)
theorem singleBand_mem {i : Type} (x : E → i → ZMod q) (f : PL) (a : i) :
    ((fun e ↦ x e a), f) ∈ singleBand x f := Set.mem_range_self a
public structure Good (X : Batch q E) : Prop where
  finite : X.Finite
  probes : ∀ z ∈ X, IsProbe z.2
namespace Good
theorem empty : Good (∅ : Batch q E) :=
  ⟨Set.finite_empty, by simp⟩
theorem insert {X : Batch q E} (hX : Good X) (z : (E → ZMod q) × PL)
    (hz : IsProbe z.2) : Good (insert z X) :=
  ⟨hX.finite.insert z, Set.forall_mem_insert.mpr ⟨hz, hX.probes⟩⟩
theorem union {X Y : Batch q E} (hX : Good X) (hY : Good Y) : Good (X ∪ Y) :=
  ⟨hX.finite.union hY.finite, fun z hz ↦ hz.elim (hX.probes z) (hY.probes z)⟩
theorem subset {X Y : Batch q E} (hX : Good X) (h : Y ⊆ X) : Good Y :=
  ⟨hX.finite.subset h, fun z hz ↦ hX.probes z (h hz)⟩
theorem singleBand {i : Type} [Finite i] (x : E → i → ZMod q)
    {f : PL} (hf : IsProbe f) : Good (singleBand x f) :=
  ⟨Set.finite_range _, by rintro _ ⟨a, rfl⟩; exact hf⟩
end Good
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Depth ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
public structure Depth (q : ℕ) (E : Type) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra (ZMod q) A]
  [nontrivial : Nontrivial A]
  ι : (E → ZMod q) →ₐ[ZMod q] A
  Has : A → (Plane → ℝ) → Prop
  zero (f) : Has 0 f
  bottom (x) : Has x 0
  mono {x f g} : Has x f → (∀ P, g P ≤ f P) → Has x g
  sup {x f g} : Has x f → Has x g → Has x (fun P ↦ max (f P) (g P))
  add {x y f g} : Has x f → Has y g → Has (x + y) (fun P ↦ min (f P) (g P))
  smul {x f} : Has x f → ∀ c : ZMod q, Has (c • x) f
  mul {x y f g h} : Has x f → Has y g →
    (∀ U V, h (U + V) ≤ f U + g V) → Has (x * y) h
  pow {x f} : Has x f → ∀ j : ℕ, Has (x ^ (q ^ j)) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P))
  split {x f} : Has (ι x) f → ∀ g h : PL, (∀ P, min (g P) (h P) ≤ 0) →
    ∃ y, Has y (fun P ↦ f P + g P) ∧ Has (ι x - y) (fun P ↦ f P + h P)
namespace Depth
public noncomputable instance _inst_depth_ring {q : ℕ} {E : Type} (d : Depth q E) : CommRing d.A := d.ring
public noncomputable instance _inst_depth_alg {q : ℕ} {E : Type} (d : Depth q E) : Algebra (ZMod q) d.A := d.algebra
public noncomputable instance _inst_depth_nt {q : ℕ} {E : Type} (d : Depth q E) : Nontrivial d.A := d.nontrivial
variable {q : ℕ} {E : Type} {d : Depth q E}
public instance [Fact q.Prime] : CharP d.A q :=
  charP_of_injective_algebraMap (algebraMap (ZMod q) d.A).injective q
variable {x y : d.A} {f g h : Plane → ℝ}
namespace Has
theorem mono (v : d.Has x f) (h : ∀ P, g P ≤ f P) : d.Has x g := d.mono v h
theorem sup (v : d.Has x f) (w : d.Has x g) : d.Has x (fun P ↦ max (f P) (g P)) := d.sup v w
theorem nonneg (v : d.Has x f) : d.Has x (fun P ↦ max (f P) 0) := v.sup (d.bottom _)
theorem add (v : d.Has x f) (w : d.Has y g) : d.Has (x + y) (fun P ↦ min (f P) (g P)) :=
  d.add v w
theorem add_same (v : d.Has x f) (w : d.Has y f) : d.Has (x + y) f := by
  simpa only [min_self] using v.add w
theorem smul (v : d.Has x f) (c : ZMod q) : d.Has (c • x) f := d.smul v c
theorem neg (v : d.Has x f) : d.Has (-x) f := by simpa using v.smul (-1)
theorem sub (v : d.Has x f) (w : d.Has y g) : d.Has (x - y) (fun P ↦ min (f P) (g P)) := by
  simpa only [sub_eq_add_neg] using v.add w.neg
theorem sub_same (v : d.Has x f) (w : d.Has y f) : d.Has (x - y) f := by
  simpa only [min_self] using v.sub w
theorem mul (v : d.Has x f) (w : d.Has y g)
    (b : ∀ U V, h (U + V) ≤ f U + g V) : d.Has (x * y) h := d.mul v w b
theorem pow (v : d.Has x f) (j : ℕ) :
    d.Has (x ^ (q ^ j)) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P)) := d.pow v j
end Has
theorem sum {i : Type*} {s : Finset i} {x : i → d.A}
    (h : ∀ a ∈ s, d.Has (x a) f) : d.Has (∑ a ∈ s, x a) f :=
  Finset.sum_induction x (d.Has · f) (fun _ _ ↦ Has.add_same) (d.zero f) h
theorem cover_finset {i : Type*} {s : Finset i} {g : i → Plane → ℝ}
    (h : ∀ a ∈ s, d.Has x (g a))
    (hbound : ∀ P, 0 < f P → ∃ a ∈ s, f P ≤ g a P) : d.Has x f := by
  have : Nonempty {v // d.Has x v} := ⟨⟨_, d.bottom x⟩⟩
  have dir : Directed (· ≤ ·) (fun v : {v // d.Has x v} ↦ v.val) :=
    fun v w ↦ ⟨⟨_, v.2.sup w.2⟩, le_sup_left, le_sup_right⟩
  obtain ⟨v, hv⟩ := dir.finite_le (fun a : s ↦ ⟨_, h _ a.2⟩)
  refine v.2.nonneg.mono fun P ↦ ?_
  rcases le_or_gt (f P) 0 with hf | hf
  · exact le_max_of_le_right hf
  · obtain ⟨a, ha, hga⟩ := hbound P hf
    exact le_max_of_le_left (hga.trans (hv ⟨a, ha⟩ P))
end Depth
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Tariff ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
open scoped RealInnerProductSpace
variable {E : Type}
public structure Tariff (q : ℕ) (T : View Plane E) where
  depth : Batch q E → Depth q E
  request {X : Batch q E} {x} {f : PL} : (x, f) ∈ X → (depth X).Has ((depth X).ι x) f
  holds (X) {V x} : T.center.Holds V x →
    (depth X).Has ((depth X).ι x) (fun P ↦ ⟪V, P⟫)
  persist {X Y x g} (h : X ⊆ Y) :
    (depth X).Has ((depth X).ι x) g → (depth Y).Has ((depth Y).ι x) g
  cost : Batch q E → ℝ
  empty : cost ∅ = 0
  mono {X Y} : Good Y → X ⊆ Y → cost X ≤ cost Y
  inc {X x f} {g : Plane → ℝ} : Good X → IsProbe f →
    Measurable g → (∀ P, 0 ≤ g P) →
    (depth X).Has ((depth X).ι x) g →
    cost (insert (x, f) X) ≤ cost X + ∫ P, max (f P - g P) 0 ∂radial
  convex {X f} (hX : Good X) (hf : IsProbe f) {i : Type} [Finite i] (x : E → i → ZMod q) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ cost (X ∪ singleBand x (t • f)))
namespace Tariff
variable {q : ℕ} {T : View Plane E} (D : Tariff q T)
theorem nonneg {X} (hX : Good X) : 0 ≤ D.cost X :=
  D.empty ▸ D.mono hX (Set.empty_subset X)
theorem inc_band {X f} {g : Plane → ℝ}
    (hX : Good X) (hf : IsProbe f)
    {i : Type} [Finite i] (x : E → i → ZMod q)
    (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hd : ∀ a, (D.depth X).Has ((D.depth X).ι (fun e ↦ x e a)) g) :
    D.cost (X ∪ singleBand x f) ≤
      D.cost X + Nat.card i * ∫ P, max (f P - g P) 0 ∂radial := by
  classical
  cases nonempty_fintype i
  let z : i → (E → ZMod q) × PL := fun a ↦ ((fun e ↦ x e a), f)
  let c := ∫ P, max (f P - g P) 0 ∂radial
  change D.cost (X ∪ Set.range z) ≤ D.cost X + Nat.card i * c
  suffices ∀ s : Finset i,
      D.cost (X ∪ z '' (s : Set i)) ≤ D.cost X + s.card * c by
    simpa [Nat.card_eq_fintype_card] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.union_insert,
      Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    have hgood : Good (X ∪ z '' (s : Set i)) :=
      hX.union ((Good.singleBand x hf).subset (Set.image_subset_range _ _))
    exact (D.inc hgood hf hg hg0 (D.persist Set.subset_union_left (hd a))).trans
      (add_le_add_left ih _)
theorem request_band {X f} {i : Type} (x : E → i → ZMod q)
    (h : singleBand x f ⊆ X) (a : i) :
    (D.depth X).Has ((D.depth X).ι (fun e ↦ x e a)) f :=
  D.request (h (singleBand_mem _ _ _))
end Tariff
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.API ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
open scoped RealInnerProductSpace
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E]
public structure Rules (J : ColdPrice (ZMod q)) (T : View Plane E)
    extends Tariff q T where
  compare {i : Type} [Finite i] (x : E → i → ZMod q) {f : PL}
    (hf : IsProbe f) (F : Profile) (h : ∀ P, f P ≤ F P) :
    cost (singleBand x f) ≤ J.readCost T x F
  complete {X} (hX : Good X)
    {i : Type} [Finite i] (x : E → i → ZMod q)
    {g : Plane → ℝ} (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hd : ∀ a, (depth X).Has ((depth X).ι (fun e ↦ x e a)) g)
    (V : Plane) (ρ : PL) (hh : ρ.Homog) (hp : ∀ P, P ≠ 0 → 0 < ρ P) :
    J.center (T ⊔ View.copy V x) - J.center T ≤
      cost X + Nat.card i * ∫ P in ρ ⁻¹' Set.Icc 1 (q : ℝ), max (⟪V, P⟫ - g P) 0 ∂radial
public def Rulebook : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (J : ColdPrice (ZMod q)),
    ∀ (E : Type) [Finite E] [Nonempty E] (T : View Plane E), Nonempty (Rules J T)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end


namespace OMAFold.N611298374511

open OAI.NumberTheory.ExtendedRiemannHypothesis

def H1 : Prop := FiniteRead → Mask.Law → Probes.Rulebook
def H2 : Prop :=
  Reflection.Mirror.MirrorBound → FiniteRead → Fan.SplittingThm → Mask.Law →
    Probes.Rulebook → Resonance.PulseTheorem

theorem main : H1 → H2 → OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H4_R1_H4_R1.H3 :=
  fun h1 h2 hM hFR hF hMask => h2 hM hFR hF hMask (h1 hFR hMask)

end OMAFold.N611298374511
end


-- === FOLDED CHILD H1 ===
section

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Join ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
theorem price_join_le_add {S X : Type} {I R : Type*} [Fintype I]
    [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    (f : View S X → R) (V : View S X) (u : I → View S X) (cost : I → R)
    (h : ∀ W ≥ V, ∀ i, f (W ⊔ u i) ≤ f W + cost i) :
    f (V ⊔ join u) ≤ f V + ∑ i, cost i := by
  classical
  rw [join_eq_sup]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, sup_comm (u i), ← sup_assoc, Finset.sum_insert hi,
      add_comm (cost i), ← add_assoc]
    exact (h _ le_sup_left i).trans (add_le_add_left ih _)
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hyperbolic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open Real Filter Set
open scoped Topology
def axis (t x : ℝ) : ℝ := 1 / (4 * t ^ 2 * sinh (x / (2 * t)) ^ 2)
def tail (t x : ℝ) : ℝ := (1 / (exp (x / t) - 1)) / t
def potential (t x : ℝ) : ℝ := -log (1 - exp (-(x / t)))
variable {t x : ℝ}
theorem kernel_nonneg (ht : 0 < t) (hx : 0 ≤ x) : 0 ≤ kernel t x := by
  unfold kernel
  have : 0 ≤ sinh (x / (2 * t)) := sinh_nonneg_iff.mpr (by positivity)
  positivity
theorem hasDerivAt_neg_axis (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -axis t x) (2 * π * x * kernel t x) x := by
  have : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr (by positivity)
  convert! ((hasDerivAt_const x (1 : ℝ)).div
    (((((hasDerivAt_id' x).div_const (2 * t)).sinh).fun_pow 2).const_mul (4 * t ^ 2))
    (by dsimp; positivity)).neg using 1
  unfold kernel
  field_simp
  ring
theorem hasDerivAt_neg_tail (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -tail t x) (axis t x) x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hs : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr (by positivity)
  convert! (((hasDerivAt_const x (1 : ℝ)).div
    (((hasDerivAt_id' x).div_const t).exp.sub_const 1) he.ne').div_const t).neg using 1
  unfold axis
  field_simp
  rw [sinh_eq, exp_neg, show exp (x / t) = exp (x / (2 * t)) ^ 2 by
    rw [← exp_nat_mul]; congr 1; ring]
  field_simp
  ring
theorem tail_nonneg (ht : 0 < t) (hx : 0 < x) : 0 ≤ tail t x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  unfold tail
  positivity
theorem hasDerivAt_neg_potential (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -potential t x) (tail t x) x := by
  have h : 0 < x / t := by positivity
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr h)
  have he' : 0 < 1 - exp (-(x / t)) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
  simp only [potential, neg_neg]
  convert! (((hasDerivAt_id' x).div_const t).neg.exp.const_sub 1).log he'.ne' using 1
  unfold tail
  dsimp
  field_simp
  rw [exp_neg]
  field_simp
theorem tendsto_axis (ht : 0 < t) : Tendsto (axis t) atTop (𝓝 0) := by
  have hs : Tendsto sinh atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact self_le_sinh_iff.mpr hx
  refine tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity) ?_)
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (hs.comp (tendsto_id.atTop_div_const (by positivity)))
theorem tendsto_tail (ht : 0 < t) : Tendsto (tail t) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_add_const_right _ (-1) (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const ht)))
  unfold tail
  simpa [sub_eq_add_neg] using h.div_const t
theorem tendsto_potential (ht : 0 < t) : Tendsto (potential t) atTop (𝓝 0) := by
  have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const ht))
  unfold potential
  simpa using ((h.const_sub 1).log (by norm_num)).neg
private theorem mul_cosh_le (hx : 0 ≤ x) : x ^ 3 * cosh x ≤ sinh x ^ 3 := by
  let r (x : ℝ) := cosh x ^ (1 / 3 : ℝ)
  have rc (x) : r x ^ 3 = cosh x := by
    unfold r
    rw [← rpow_mul_natCast (cosh_pos x).le]; norm_num
  have rp (x) : 0 < r x := rpow_pos_of_pos (cosh_pos x) _
  have rd (x) : HasDerivAt r (sinh x * (1 / 3) * (r x / cosh x)) x := by
    convert! (hasDerivAt_cosh x).rpow_const (p := 1 / 3) (.inl (cosh_pos x).ne') using 1
    rw [rpow_sub_one (cosh_pos x).ne']
  have d (x) : HasDerivAt (fun x => sinh x / r x - x)
      ((r x ^ 2 - 1) ^ 2 * (2 * r x ^ 2 + 1) / (3 * cosh x * r x)) x := by
    convert! ((hasDerivAt_sinh x).div (rd x) (rp x).ne').sub (hasDerivAt_id' x) using 1
    rw [← rc]
    have := rp x
    field_simp
    have h := cosh_sq_sub_sinh_sq x
    rw [← rc] at h
    linear_combination -h
  have h := monotone_of_hasDerivAt_nonneg d (fun x => by have := rp x; dsimp; positivity) hx
  simp only [sinh_zero, zero_div, sub_zero, sub_nonneg] at h
  rw [← rc, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hx (rp x).le) ((le_div_iff₀ (rp x)).mp h) _
theorem kernel_le (ht : 0 < t) (hx : 0 < x) :
    kernel t x ≤ 1 / (π * x ^ 4) := by
  have hy : 0 < x / (2 * t) := by positivity
  have : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr hy
  have h := mul_cosh_le hy.le
  unfold kernel
  field_simp at h ⊢
  linear_combination h
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Projection ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {t a x : ℝ}
private theorem ftc {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt (fun x => -f x) (g x) x)
    (hp : ∀ x ∈ Ioi a, 0 ≤ g x) (hl : Tendsto f atTop (𝓝 0)) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (g x) = ENNReal.ofReal (f a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hd hp hl.neg)
    ((ae_restrict_mem measurableSet_Ioi).mono hp), integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl.neg]
  simp
private theorem radial_sq {f : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (f (y ^ 2 + z ^ 2)) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (2 * π * r * f (r ^ 2)) := by
  rw [← lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (f (p.1 ^ 2 + p.2 ^ 2))) (by fun_prop),
    ← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm, polarCoord_target]
  simp only [polarCoord_symm_apply, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, smul_eq_mul]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  dsimp only
  rw [setLIntegral_const, volume_Ioo, sub_neg_eq_add, ← two_mul,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π * r), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π)]
  ac_rfl
private theorem measurable_kernel (t) : Measurable (kernel t) := by
  unfold kernel
  fun_prop
private theorem lintegral_kernel (ht : 0 < t) (hx : x ≠ 0) :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(x ^ 2 + y ^ 2 + z ^ 2))) =
      ENNReal.ofReal (axis t |x|) := by
  simp_rw [add_assoc]
  rw [radial_sq (f := fun r => kernel t (√(x ^ 2 + r))) ((measurable_kernel t).comp (by fun_prop)),
    ftc (f := fun r => axis t (√(x ^ 2 + r ^ 2)))]
  · simp [sqrt_sq_eq_abs]
  · intro r hr
    have h : 0 < x ^ 2 + r ^ 2 := by positivity
    convert! (hasDerivAt_neg_axis ht (sqrt_pos_of_pos h)).comp r
      ((((hasDerivAt_id' r).fun_pow 2).const_add (x ^ 2)).sqrt h.ne') using 1
    dsimp
    field_simp
  · intro r (hr : 0 < r)
    exact mul_nonneg (by positivity) (kernel_nonneg ht (sqrt_nonneg _))
  · exact (tendsto_axis ht).comp (tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _
      (tendsto_pow_atTop (by decide))))
variable {u : Plane}
private theorem coordinates (hu : ‖u‖ = 1) {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ P, f ⟪u, P⟫ (‖P‖ ^ 2) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x (x ^ 2 + y ^ 2) := by
  obtain ⟨e, he⟩ : ∃ e : Plane ≃ₗᵢ[ℝ] ℂ, e u = 1 := by
    let e := Complex.orthonormalBasisOneI.repr.symm
    exact ⟨e.trans (ℝ ∙ (e u - 1))ᗮ.reflection, Submodule.reflection_sub (by simp [hu])⟩
  have hm : Measurable (fun p : ℝ × ℝ => f p.1 (p.1 ^ 2 + p.2 ^ 2)) :=
    hf.comp (f := fun p : ℝ × ℝ => (p.1, p.1 ^ 2 + p.2 ^ 2)) (by fun_prop)
  rw [← lintegral_prod _ hm.aemeasurable, ← Measure.volume_eq_prod,
    ← (Complex.volume_preserving_equiv_real_prod.comp e.measurePreserving).lintegral_comp hm]
  refine lintegral_congr fun P => ?_
  rw [← e.inner_map_map, he, Complex.inner, map_one, mul_one, ← e.norm_map P,
    Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  rfl
private theorem measurable_int_kernel (t : ℝ) :
    Measurable (fun r : ℝ => ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(r + z ^ 2)))) :=
  Measurable.lintegral_prod_right'
    (f := fun p : ℝ × ℝ => ENNReal.ofReal (kernel t (√(p.1 + p.2 ^ 2))))
    (ENNReal.measurable_ofReal.comp ((measurable_kernel t).comp
      (Real.continuous_sqrt.measurable.comp (measurable_fst.add (measurable_snd.pow_const 2)))))
theorem measurable_density (t) : Measurable (density t) :=
  (measurable_int_kernel t).comp (continuous_norm.measurable.pow_const 2)
theorem projection (ht : 0 < t) (hu : ‖u‖ = 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ P, f ⟪u, P⟫ ∂(bose t) = ∫⁻ x, ENNReal.ofReal (axis t |x|) * f x := by
  rw [bose_def ht, lintegral_withDensity_eq_lintegral_mul _ (measurable_density t) (by fun_prop)]
  apply (coordinates hu (f := fun x r =>
    (∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(r + z ^ 2)))) * f x)
    (((measurable_int_kernel t).comp measurable_snd).mul (hf.comp measurable_fst))).trans
  apply lintegral_congr_ae
  have : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with x hx
  have hm_y : Measurable (fun y : ℝ => ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(x ^ 2 + y ^ 2 + z ^ 2)))) :=
    (measurable_int_kernel t).comp (measurable_const.add (measurable_id.pow_const 2))
  rw [lintegral_mul_const _ hm_y, lintegral_kernel ht hx]
theorem mass (ht : 0 < t) (hu : ‖u‖ = 1) (ha : 0 < a) :
    bose t {P | a < ⟪u, P⟫} = ENNReal.ofReal (tail t a) := by
  have h := projection ht hu (f := (Ioi a).indicator 1) (measurable_one.indicator measurableSet_Ioi)
  simp only [← indicator_comp_right (fun P => ⟪u, P⟫),
    ← indicator_mul_right _ (fun x => ENNReal.ofReal (axis t |x|)), Pi.one_apply, mul_one] at h
  rw [lintegral_indicator measurableSet_Ioi] at h
  refine (lintegral_indicator_one (by measurability)).symm.trans (h.trans ?_)
  apply ftc _ _ (tendsto_tail ht)
  · intro x hx
    rw [abs_of_pos (ha.trans_le hx)]
    exact hasDerivAt_neg_tail ht (ha.trans_le hx)
  · intro x _
    unfold axis
    positivity
private theorem unit_hinge (ht : 0 < t) (hu : ‖u‖ = 1) (ha : 0 < a) :
    ∫⁻ P, ENNReal.ofReal (⟪u, P⟫ - a)⁺ ∂(bose t) = ENNReal.ofReal (potential t a) := by
  rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop)]
  calc
    _ = ∫⁻ x in Ioi 0, ENNReal.ofReal (tail t (x + a)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      simp only [posPart_def, lt_sup_iff, lt_sub_iff_add_lt, hx.not_gt, or_false]
      exact mass ht hu (by positivity)
    _ = _ := by
      rw [ftc (f := fun x => potential t (x + a)), zero_add]
      · intro x hx
        exact (hasDerivAt_neg_potential ht (add_pos_of_nonneg_of_pos hx ha)).comp_add_const x a
      · exact fun _ hx => tail_nonneg ht (add_pos hx ha)
      · exact (tendsto_potential ht).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
theorem lintegral_hinge (ht : 0 < t) (u : Plane) (ha : 0 < a) :
    ∫⁻ P, ENNReal.ofReal (⟪u, P⟫ - a)⁺ ∂(bose t) = ENNReal.ofReal (‖u‖ * potential t (a / ‖u‖)) := by
  by_cases h : u = 0
  · simp [h, posPart_eq_zero.mpr (neg_nonpos.mpr ha.le)]
  have hu : 0 < ‖u‖ := by positivity
  have h1 : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hu.ne']
  rw [ENNReal.ofReal_mul hu.le, ← unit_hinge ht h1 (div_pos ha hu), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun P => ?_
  simp only [← ENNReal.ofReal_mul hu.le, posPart_def, real_inner_smul_left]
  rw [mul_max_of_nonneg _ _ hu.le, mul_zero, mul_sub, mul_inv_cancel_left₀ hu.ne',
    mul_div_cancel₀ _ hu.ne']
theorem integrable_hinge (t : ℝ) (u : Plane) (ha : 0 < a) :
    Integrable (fun P => (⟪u, P⟫ - a)⁺) (bose t) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [bose_of_nonpos ht]
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => posPart_nonneg _)).mpr ?_⟩
  rw [lintegral_hinge ht u ha]
  exact ENNReal.ofReal_lt_top
theorem potential_nonneg (ht : 0 < t) (ha : 0 ≤ a) : 0 ≤ potential t a :=
  neg_nonneg.mpr (log_nonpos
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (sub_le_self _ (by positivity)))
theorem integral_hinge (ht : 0 < t) (u : Plane) (ha : 0 < a) :
    ∫ P, (⟪u, P⟫ - a)⁺ ∂(bose t) = ‖u‖ * potential t (a / ‖u‖) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop),
    lintegral_hinge ht u ha, ENNReal.toReal_ofReal
      (mul_nonneg (norm_nonneg _) (potential_nonneg ht (by positivity)))]
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Radial ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real Set Filter MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure
private theorem vertical {r : ℝ} (hr : 0 < r) :
    ∫⁻ x : ℝ, ENNReal.ofReal (1 / (π * (r ^ 2 + x ^ 2) ^ 2)) =
      ENNReal.ofReal (1 / (2 * r ^ 3)) := by
  have hd x := ((hasDerivAt_id' x).div_const r).arctan
  have hm := monotone_of_hasDerivAt_nonneg hd (fun x => by dsimp; positivity)
  have hs : Function.Surjective (fun x => x/r) := fun y => ⟨y*r, mul_div_cancel_right₀ _ hr.ne'⟩
  calc
    _ = ∫⁻ θ in (fun x => arctan (x/r)) '' univ, ENNReal.ofReal (cos θ ^ 2 / (π * r ^ 3)) := by
      rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
        (fun x _ => (hd x).hasDerivWithinAt) (hm.monotoneOn _), Measure.restrict_univ]
      refine lintegral_congr (fun x => ?_)
      rw [cos_sq_arctan, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ = _ := by
      rw [image_univ, show range (fun x => arctan (x/r)) = _ from hs.range_comp arctan, range_arctan,
        restrict_Ioo_eq_restrict_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal ((show Continuous _ from ?_).integrableOn_Ioc)
          (Eventually.of_forall fun _ => by dsimp; positivity), integral_div,
        ← intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_cos_sq]
      · congr 1
        rw [cos_neg, cos_pi_div_two]
        field_simp
        ring
      · fun_prop
theorem bose_le_radial (t : ℝ) : bose t ≤ radial := by
  rcases le_or_gt t 0 with ht | ht
  · rw [bose_of_nonpos ht]
    exact bot_le
  rw [bose_def ht, radial_eq_density]
  apply withDensity_mono
  have : ∀ᵐ p : Plane ∂volume, p ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with p hp
  rw [← one_div, ← vertical (norm_pos_iff.mpr hp)]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ((kernel_le ht (by positivity)).trans ?_)
  rw [show 4 = 2*2 from rfl, pow_mul, sq_sqrt (by positivity)]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hinge ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure
section
variable {p : Pair} {t : ℝ}
theorem eventually_hinge_eq_zero (hb : p.b < 0) : ∀ᶠ P in 𝓝 0, (p P)⁺ = 0 :=
  (p.lipschitz.continuous.continuousAt.eventually
    (gt_mem_nhds (by simpa using hb))).mono fun _ h => posPart_eq_zero.mpr (le_of_lt h)
theorem integrable_pair_bose (t : ℝ) (hb : p.b < 0) :
    Integrable (fun P => (p P)⁺) (bose t) := by
  simpa only [Pair.apply_def, sub_neg_eq_add] using
    integrable_hinge t p.site (neg_pos.mpr hb)
theorem integral_pair_bose (ht : 0 < t) (hb : p.b < 0) :
    ∫ P, (p P)⁺ ∂(bose t) = ‖p.site‖ * log (1 / (1 - exp (p.b / t / ‖p.site‖))) := by
  simpa only [Pair.apply_def, sub_neg_eq_add, potential, neg_div, neg_neg, one_div, log_inv,
    div_right_comm p.b t] using integral_hinge ht p.site (neg_pos.mpr hb)
def hinges (s : List Pair) : PL := (s.map fun p => p.pl⁺).sum
@[simp] theorem hinges_nil : hinges [] = 0 := by simp [hinges]
@[simp] theorem hinges_cons (p : Pair) (s : List Pair) :
    hinges (p :: s) = p.pl⁺ + hinges s := by simp [hinges]
@[simp] theorem hinges_append (s t : List Pair) :
    hinges (s ++ t) = hinges s + hinges t := by simp [hinges]
namespace BoseMeasure
inductive IsSum : PL → Prop
| zero : IsSum 0
| hinge {p : Pair} : p.b < 0 → IsSum p.pl⁺
| add {f g} : IsSum f → IsSum g → IsSum (f + g)
namespace IsSum
variable {f : PL}
theorem of_list {s : List Pair} (h : ∀ p ∈ s, p.b < 0) : IsSum (hinges s) := by
  induction s with
  | nil => rw [hinges_nil]; exact zero
  | cons p s ih =>
    simp only [List.forall_mem_cons] at h
    rw [hinges_cons]
    exact (hinge h.1).add (ih h.2)
theorem exists_list (hf : IsSum f) : ∃ s, (∀ p : Pair, p ∈ s → p.b < 0) ∧ f = hinges s := by
  induction hf with
  | zero => exact ⟨[], by simp⟩
  | @hinge p hp => exact ⟨[p], by simp [hp]⟩
  | add _ _ ih jh =>
    obtain ⟨s, hs, rfl⟩ := ih
    obtain ⟨t, ht, rfl⟩ := jh
    exact ⟨s ++ t, fun p h => (List.mem_append.mp h).elim (hs p) (ht p), (hinges_append ..).symm⟩
theorem smul (hf : IsSum f) {c : ℝ} (hc : 0 ≤ c) : IsSum (c • f) := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul]
    exact zero
  induction hf with
  | zero => rw [smul_zero]; exact zero
  | @hinge p hp =>
    convert hinge (p := c • p) (mul_neg_of_pos_of_neg hc hp) using 1
    apply PL.ext; intro P
    simp [posPart_def, mul_max_of_nonneg _ _ hc.le]
  | add _ _ ih jh => rw [smul_add]; exact ih.add jh
theorem nonneg (hf : IsSum f) : 0 ≤ f := by
  induction hf with
  | zero => exact le_rfl
  | hinge _ => exact posPart_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh
theorem eventually_eq_zero (hf : IsSum f) : ∀ᶠ P in 𝓝 0, f P = 0 := by
  induction hf with
  | zero => simp
  | hinge hp => exact eventually_hinge_eq_zero hp
  | add _ _ ih jh =>
    filter_upwards [ih, jh] with P h k
    simp [h, k]
theorem integrable (hf : IsSum f) (t : ℝ) : Integrable f (bose t) := by
  induction hf with
  | zero => exact integrable_zero _ _ _
  | hinge hp => exact integrable_pair_bose t hp
  | add _ _ ih jh => exact ih.add jh
end IsSum
def buffer (a : ℝ) : PL := ∑ i, ((Pair.mk ((EuclideanSpace.basisFun (Fin 2) ℝ) i) (-a)).pl⁺ + (Pair.mk (-(EuclideanSpace.basisFun (Fin 2) ℝ) i) (-a)).pl⁺)
private theorem buffer_apply (a : ℝ) (P : Plane) :
    buffer a P = ∑ i, ((⟪(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ - a)⁺ + (⟪-(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ - a)⁺) := by
  rw [buffer, PL.sum_apply]
  simp [posPart_def, sub_eq_add_neg]
variable {a : ℝ} {P : Plane}
theorem buffer_sum (ha : 0 < a) : IsSum (buffer a) := by
  rw [buffer, Fin.sum_univ_two]
  exact .add (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))
    (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))
theorem buffer_antitone : Antitone buffer := by
  intro a b hab P
  simp only [buffer_apply, posPart_def]
  gcongr
theorem buffer_zero (h : ‖P‖ ≤ a) : buffer a P = 0 := by
  have key (u : Plane) (hu : ‖u‖ = 1) : (⟪u, P⟫ - a)⁺ = 0 :=
    posPart_eq_zero.mpr (sub_nonpos.mpr ((real_inner_le_norm ..).trans (by rwa [hu, one_mul])))
  rw [buffer_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [key _ (((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one i), key _ (by rw [norm_neg, ((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one]), add_zero]
theorem buffer_bound (h : 4 * a ≤ ‖P‖) : ‖P‖ ≤ 2 * buffer a P := by
  have : ‖P‖ ≤ buffer a P + 2 * a := by
    nth_rw 1 [← ((EuclideanSpace.basisFun (Fin 2) ℝ)).sum_repr' P]
    refine (norm_sum_le ..).trans ?_
    rw [buffer_apply, show 2*a = ∑ _i : Fin 2, a by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, ((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one, mul_one, Real.norm_eq_abs, inner_neg_left]
    generalize ⟪(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ = x
    exact abs_le'.mpr ⟨by linarith [le_posPart (x-a), posPart_nonneg (-x-a)],
      by linarith [le_posPart (-x-a), posPart_nonneg (x-a)]⟩
  linarith
theorem integral_buffer (ht : 0 < t) (ha : 0 < a) :
    ∫ P, buffer a P ∂(bose t) = 4 * potential t a := by
  simp_rw [buffer_apply]
  rw [integral_finsetSum]
  swap
  · exact fun i _ => (integrable_hinge t _ ha).add (integrable_hinge t _ ha)
  calc
    _ = ∑ _i : Fin 2, (potential t a + potential t a) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_add (integrable_hinge t _ ha) (integrable_hinge t _ ha),
        integral_hinge ht _ ha, integral_hinge ht _ ha, norm_neg, ((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one, one_mul, div_one]
    _ = _ := by rw [Fin.sum_univ_two]; ring
theorem exists_buffer {f : Plane → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ a > 0, ∃ c ≥ 0, ∀ P, f P ≤ c * buffer a P := by
  obtain ⟨C, hC⟩ := hg
  have hC0 : 0 ≤ C := by simpa [hz.self_of_nhds] using hC 0
  obtain ⟨r, hr, hz⟩ := Metric.eventually_nhds_iff.mp hz
  have ha : 0 < r/4 := by positivity
  refine ⟨r/4, ha, C * (1/r + 1) * 2, by positivity, fun P => ?_⟩
  rcases lt_or_ge ‖P‖ r with h | h
  · rw [hz (by simpa using h)]
    exact mul_nonneg (by positivity) ((buffer_sum ha).nonneg P)
  calc
    f P ≤ C * (1 + ‖P‖) := hC _
    _ ≤ C * ((1/r + 1) * ‖P‖) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      field_simp
      linarith
    _ ≤ C * ((1/r + 1) * (2 * buffer (r/4) P)) := by
      gcongr
      exact buffer_bound (by linarith)
    _ = _ := by ring
theorem exists_sum {f : Plane → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ s, IsSum s ∧ f ≤ s := by
  obtain ⟨_, ha, _, hc, h⟩ := exists_buffer hz hg
  exact ⟨_, (buffer_sum ha).smul hc, h⟩
theorem norm_le (f : PL) (hz : f 0 = 0) :
    ∃ C ≥ 0, ∀ P, ‖f P‖ ≤ C * ‖P‖ := by
  obtain ⟨C, h⟩ := f.exists_lipschitz
  exact ⟨C, C.coe_nonneg, fun P => by simpa [hz] using h.dist_le_mul P 0⟩
theorem linear_growth (f : PL) (hz : f 0 = 0) :
    ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖) := by
  obtain ⟨C, hc, h⟩ := norm_le f hz
  exact ⟨C, fun P => (h P).trans (by gcongr; linarith)⟩
end BoseMeasure
theorem integrable_bose_of_le {f : Plane → ℝ} (hm : Measurable f)
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖)) (t : ℝ) :
    Integrable f (bose t) := by
  obtain ⟨_, hs, h⟩ := exists_sum (f := fun P => ‖f P‖)
    (hz.mono fun _ h => norm_eq_zero.mpr h) hg
  exact (hs.integrable t).mono' hm.aestronglyMeasurable (Eventually.of_forall h)
theorem PL.integrable_bose (h : PL) (h0 : ∀ᶠ P in 𝓝 0, h P = 0) (t : ℝ) :
    Integrable h (bose t) :=
  integrable_bose_of_le h.continuous.measurable h0 (linear_growth h h0.self_of_nhds) t
theorem integrable_hinges {s : List Pair} (hs : ∀ p ∈ s, p.b < 0) (t : ℝ) :
    Integrable (hinges s) (bose t) :=
  (IsSum.of_list hs).integrable t
end
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Affine ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
variable (M : Mask)
@[simp]
lemma shift_headProfile_apply (c : ℝ) (x : Plane) :
    (M.shift c).headProfile x = M.headProfile x + c := by
  simp only [headProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp
@[simp]
lemma scale_headProfile_apply (r : ℝ) (hr : 0 < r) (x : Plane) :
    (M.scale r hr).headProfile x = r * M.headProfile x := by
  simp only [headProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp
lemma shift_sideFacet (c : ℝ) (y : M.Y) (j : Option (M.J y)) :
    (M.shift c).sideFacet y j = M.sideFacet y j + ⟨0, c⟩ := by
  cases j <;> rfl
lemma scale_sideFacet (r : ℝ) (hr : 0 < r) (y : M.Y) (j : Option (M.J y)) :
    (M.scale r hr).sideFacet y j = r • M.sideFacet y j := by
  cases j <;> rfl
@[simp]
lemma shift_sideProfile_apply (c : ℝ) (y : M.Y) (x : Plane) :
    (M.shift c).sideProfile y x = M.sideProfile y x + c := by
  simp only [sideProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp [shift_sideFacet]
@[simp]
lemma shift_clause_apply (c : ℝ) (k : Option M.Y) (x : Plane) :
    (M.shift c).clause k x = M.clause k x + c := by
  cases k with
  | none => exact M.shift_headProfile_apply c x
  | some y => exact M.shift_sideProfile_apply c y x
@[simp]
lemma shift_profile_apply (c : ℝ) (x : Plane) :
    (M.shift c).profile x = M.profile x + c := by
  simp only [profile, PL.finInf_apply]
  rw [monotone_finInf (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp
lemma shift_row (c : ℝ) (y : M.Y) :
    (M.shift c).row y = M.row y + ⟨0, c⟩ := rfl
@[simp]
lemma scale_sideProfile_apply (r : ℝ) (hr : 0 < r) (y : M.Y) (x : Plane) :
    (M.scale r hr).sideProfile y x = r * M.sideProfile y x := by
  simp only [sideProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp [scale_sideFacet]
@[simp]
lemma scale_clause_apply (r : ℝ) (hr : 0 < r) (k : Option M.Y) (x : Plane) :
    (M.scale r hr).clause k x = r * M.clause k x := by
  cases k with
  | none => exact M.scale_headProfile_apply r hr x
  | some y => exact M.scale_sideProfile_apply r hr y x
@[simp]
lemma scale_profile_apply (r : ℝ) (hr : 0 < r) (x : Plane) :
    (M.scale r hr).profile x = r * M.profile x := by
  simp only [profile, PL.finInf_apply]
  rw [monotone_finInf (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp
lemma scale_row (r : ℝ) (hr : 0 < r) (y : M.Y) :
    (M.scale r hr).row y = r • M.row y := rfl
lemma dummyProfile_apply (x : Plane) :
    M.dummyProfile x =
      M.headProfile x - M.profile x + ∑ y, (M.sideProfile y x - M.row y x) := by
  simp [dummyProfile]
@[simp]
lemma shift_dummyProfile (c : ℝ) :
    (M.shift c).dummyProfile = M.dummyProfile := by
  apply PL.ext; intro x
  simp [dummyProfile_apply]
@[simp]
lemma scale_dummyProfile (r : ℝ) (hr : 0 < r) :
    (M.scale r hr).dummyProfile = r • M.dummyProfile := by
  apply PL.ext; intro x
  simp [dummyProfile_apply, mul_add, mul_sub, Finset.mul_sum]
lemma shift_tapLoc (c : ℝ) (k : M.Tap) :
    (M.shift c).tapLoc k = M.tapLoc k + ⟨0, c⟩ := by
  cases k <;> rfl
lemma scale_tapLoc (r : ℝ) (hr : 0 < r) (k : M.Tap) :
    (M.scale r hr).tapLoc k = r • M.tapLoc k := by
  cases k <;> rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Approx ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
variable {ι : Type} [Finite ι] [Nonempty ι] {ε : ℝ}
private theorem exists_approx_cvx (f : ι → PL) (hf : ∀ i, (f i).Cvx) (hε : 0 < ε) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x - ε ≤ M.clause c x) ∧
      ∀ i x, M.profile x < f i x := by
  choose p hp hzero using fun i => (hf i).exists_pair_le 0
  simp only [Pair.apply_zero] at hzero
  choose s hs heq using fun i => (hf i).sub_const ε
  have bound i (j : s i) : j.val.pl ≤ f i - PL.const ε := by
    rw [heq]
    exact Finset.le_sup' _ j.prop
  obtain ⟨a, ha⟩ := exists_eq_finInf (fun i => f i 0)
  let := Fintype.ofFinite ι
  let M : Mask :=
    { Y := ι
      I := s a
      J := fun y => s y
      nonemptyI := (hs a).to_subtype
      row := fun y => p y - ⟨0, ε / 2⟩
      head := fun j => j
      side := fun _ j => j
      head_lt := by
        intro j y
        have hj := bound a j 0
        simp only [Pair.pl_apply, Pair.apply_zero, PL.sub_apply, PL.const_apply] at hj
        simp only [Pair.sub_b, hzero]
        linarith [finInf_le (fun i => f i 0) y]
      side_lt := by
        intro y j
        have hj := bound y j 0
        simp only [Pair.pl_apply, Pair.apply_zero, PL.sub_apply, PL.const_apply] at hj
        simp only [Pair.sub_b, hzero]
        linarith }
  refine ⟨M, fun c => c.elim a id, ?_, ?_⟩
  · intro c
    suffices f (c.elim a id) - PL.const ε ≤ M.clause c by exact this
    cases c with
    | none =>
      change f a - PL.const ε ≤ M.headProfile
      rw [heq]
      exact Finset.sup'_le _ _ fun j hj => M.head_le ⟨j, hj⟩
    | some y =>
      change f y - PL.const ε ≤ M.sideProfile y
      rw [heq]
      exact Finset.sup'_le _ _ fun j hj => M.side_le y ⟨j, hj⟩
  · intro i x
    refine (M.profile_le_side i x).trans_lt ?_
    rw [sideProfile, PL.finSup_apply, finSup_lt_iff]
    rintro (_ | j)
    · change (p i - ⟨0, ε / 2⟩) x < f i x
      simpa using (sub_lt_self (p i x) (half_pos hε)).trans_le (hp i x)
    · exact (bound i j x).trans_lt (sub_lt_self _ hε)
theorem exists_approx (f : ι → PL) (hε : 0 < ε) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x - ε ≤ M.clause c x) ∧
      ∀ i x, M.profile x < f i x := by
  choose s hs hc heq using fun i => (f i).exists_inf'_cvx
  have : Nonempty (Σ i, s i) := by
    let i := Classical.arbitrary ι
    exact ⟨⟨i, (hs i).to_subtype.some⟩⟩
  let g : (Σ i, s i) → PL := fun j => j.2
  obtain ⟨M, π, hlo, hhi⟩ := exists_approx_cvx g (fun j => hc j.1 _ j.2.prop) hε
  refine ⟨M, fun c => (π c).1, ?_, ?_⟩
  · have h (j : Σ i, s i) : f j.1 ≤ g j := by
      rw [heq]
      exact Finset.inf'_le id j.2.prop
    exact fun c x => le_trans (sub_le_sub_right (h (π c) x) ε) (hlo c x)
  · intro i x
    rw [heq, PL.inf'_apply, Finset.lt_inf'_iff]
    exact fun k hk => hhi ⟨i, k, hk⟩ x
theorem exists_profile (f : PL) (hε : 0 < ε) :
    ∃ M : Mask, (∀ x, f x - ε ≤ M.profile x) ∧ (∀ x, M.profile x < f x) := by
  obtain ⟨M, _, hlo, hhi⟩ := exists_approx (fun _ : Unit => f) hε
  refine ⟨M, ?_, hhi ()⟩
  intro x
  rw [profile, PL.finInf_apply]
  exact le_finInf fun c => hlo c x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Integrable ===
section
section
open Filter MeasureTheory
open scoped Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma PL.eventually_lt {f g : PL} {x : OAI.NumberTheory.Transcendence.Tensor.Plane} (h : f x < g x) :
    ∀ᶠ p in 𝓝 x, f p < g p :=
  f.continuous.continuousAt.eventually_lt g.continuous.continuousAt h
lemma PL.integrable_excess {f g : PL} (h : f 0 < g 0) (t : ℝ) :
    Integrable (fun p => (f p - g p)⁺) (bose t) := by
  apply ((f - g) ⊔ 0).integrable_bose _ t
  filter_upwards [eventually_lt h] with p hp
  exact posPart_eq_zero.mpr (sub_nonpos.mpr hp.le)
namespace Mask
variable (M : Mask)
lemma eventually_sideProfile (y : M.Y) :
    ∀ᶠ p in 𝓝 0, M.sideProfile y p = M.row y p := by
  have h : ∀ᶠ p in 𝓝 0, ∀ j, (M.side y j).pl p < (M.row y).pl p :=
    eventually_all.mpr fun j => PL.eventually_lt (by simpa using M.side_lt y j)
  filter_upwards [h] with p hp
  refine le_antisymm ?_ (M.row_le y p)
  rw [sideProfile, PL.finSup_apply]
  apply finSup_le
  rintro (_|j)
  · exact le_rfl
  · exact (hp j).le
lemma eventually_profile : ∀ᶠ p in 𝓝 0, M.profile p = M.headProfile p := by
  have h : ∀ᶠ p in 𝓝 0, ∀ y, M.headProfile p < M.sideProfile y p :=
    eventually_all.mpr fun y => PL.eventually_lt (by simpa using M.headProfile_lt y)
  filter_upwards [h] with p hp
  refine le_antisymm (M.profile_le_head p) ?_
  rw [profile, PL.finInf_apply]
  apply le_finInf
  rintro (_|y)
  · exact le_rfl
  · exact (hp y).le
lemma integrable_dummyProfile (t : ℝ) : Integrable M.dummyProfile (bose t) := by
  apply M.dummyProfile.integrable_bose _ t
  filter_upwards [M.eventually_profile, eventually_all.mpr M.eventually_sideProfile]
    with p hp hs
  simp [dummyProfile_apply, hp, hs]
end Mask
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Match ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Motzkin
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
private lemma between (s t : Finset ℝ) (h : ∀ x ∈ s, ∀ y ∈ t, x ≤ y) :
    ∃ c, (∀ x ∈ s, x ≤ c) ∧ (∀ y ∈ t, c ≤ y) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · obtain ⟨c, hc⟩ := t.bddBelow
    exact ⟨c, by simp, fun _ hy => hc hy⟩
  · exact ⟨s.max' hs, s.le_max', h _ (s.max'_mem _)⟩
lemma one (s : Finset E) (D : E →ₗ[ℝ] ℝ) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ a, ∀ x ∈ s, L x + D x * a ≤ r := by
  classical
  let flat := s.filter (fun x => D x = 0)
  let lo := s.filter (fun x => D x < 0)
  let hi := s.filter (fun x => 0 < D x)
  let mix (x y : E) :=
    (D y / (D y - D x)) • x + (-D x / (D y - D x)) • y
  refine ⟨flat ∪ Finset.image₂ mix lo hi, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hz, hD⟩ := Finset.mem_filter.mp hz
      exact ⟨subset_convexHull ℝ _ hz, hD⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_image₂.mp hz
      obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
      have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
      dsimp [mix]
      constructor
      · apply convex_convexHull ℝ _ (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
        · exact div_nonneg hy'.le hd.le
        · exact div_nonneg (neg_nonneg.mpr hx'.le) hd.le
        · rw [← add_div, ← sub_eq_add_neg, div_self hd.ne']
      · simp only [map_add, map_smul, smul_eq_mul]
        ring
  · intro L r h
    let bound (x : E) := (r - L x) / D x
    have hb : ∀ u ∈ lo.image bound, ∀ v ∈ hi.image bound, u ≤ v := by
      intro _ hu _ hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      specialize h _ (Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨_, hx, _, hy, rfl⟩))
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
      simp only [mix, map_add, map_smul, smul_eq_mul] at h
      field_simp at h
      dsimp only [bound]
      rw [← neg_div_neg_eq (r - L x), div_le_div_iff₀ (neg_pos.mpr hx') hy']
      linarith only [h]
    obtain ⟨a, hlo, hhi⟩ := between _ _ hb
    refine ⟨a, fun x hx => ?_⟩
    rcases lt_trichotomy (D x) 0 with hD | hD | hD
    · have := hlo _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
      exact add_le_of_le_sub_left ((div_le_iff_of_neg' hD).mp this)
    · simpa [hD] using h x (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hD⟩))
    · have := hhi _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
      exact add_le_of_le_sub_left ((le_div_iff₀' hD).mp this)
lemma plane (s : Finset E) (D : E →ₗ[ℝ] Plane) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ P, ∀ x ∈ s, L x + ⟪D x, P⟫ ≤ r := by
  let d (i : Fin 2) := (EuclideanSpace.projₗ i).comp D
  obtain ⟨s', hs', elim₀⟩ := one s (d 0)
  obtain ⟨t, ht, elim₁⟩ := one s' (d 1)
  refine ⟨t, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx, h₁⟩ := ht x hx
    have h₀ : d 0 x = 0 :=
      convexHull_min (fun y hy => (hs' y hy).2)
        ((convex_singleton _).linear_preimage (d 0)) hx
    refine ⟨convexHull_min (fun y hy => (hs' y hy).1) (convex_convexHull ..) hx, ?_⟩
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
  · intro L r h
    obtain ⟨b, hb⟩ := elim₁ L r h
    obtain ⟨a, ha⟩ := elim₀ (L + b • d 1) r fun x hx => by
      simpa [mul_comm] using hb x hx
    refine ⟨!₂[a, b], fun x hx => ?_⟩
    specialize ha x hx
    change L x + b * D x 1 + D x 0 * a ≤ r at ha
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    linarith only [ha]
end Motzkin
namespace Pair
lemma matching (s t : Finset Pair) :
    ∃ u : Finset (Pair × Pair),
      (∀ x ∈ u, x.1 ∈ convexHull ℝ (s : Set Pair) ∧
        x.2 ∈ convexHull ℝ (t : Set Pair) ∧ x.1.site = x.2.site) ∧
      ∀ (X : Plane) (r : ℝ), (∀ x ∈ u, x.1 X + x.2.b ≤ r) →
        ∃ P Q, P + Q = X ∧ ∀ p ∈ s, ∀ q ∈ t, p P + q Q ≤ r := by
  let D := siteLinear.comp (LinearMap.snd ℝ Pair Pair) -
    siteLinear.comp (LinearMap.fst ℝ Pair Pair)
  obtain ⟨u, hu, elim⟩ := Motzkin.plane (s ×ˢ t) D
  refine ⟨u, ?_, ?_⟩
  · have h : convexHull ℝ ((s ×ˢ t : Finset _) : Set (Pair × Pair)) ⊆
        convexHull ℝ (s : Set Pair) ×ˢ convexHull ℝ (t : Set Pair) := by
      refine convexHull_min ?_ ((convex_convexHull ..).prod (convex_convexHull ..))
      rw [Finset.coe_product]
      apply Set.prod_mono (subset_convexHull ..) (subset_convexHull ..)
    intro x hx
    obtain ⟨hx, he⟩ := hu _ hx
    exact ⟨(h hx).1, (h hx).2, (sub_eq_zero.mp he).symm⟩
  · intro X r h
    obtain ⟨Q, hQ⟩ := elim ((evalLinear X).comp (LinearMap.fst ..) +
      bLinear.comp (LinearMap.snd ..)) r h
    refine ⟨X-Q, Q, sub_add_cancel .., fun p hp q hq => ?_⟩
    specialize hQ (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
    change p X + q.b + ⟪q.site - p.site, Q⟫ ≤ r at hQ
    simp only [apply_def, inner_sub_left, inner_sub_right] at hQ ⊢
    linarith only [hQ]
variable {s : Finset Pair}
lemma dominated_of_le {a : Pair} (hs : s.Nonempty) (ha : a.pl ≤ s.sup' hs Pair.pl) :
    ∃ p ∈ convexHull ℝ (s : Set Pair), p.site = a.site ∧ a.b ≤ p.b := by
  let q : Pair := ⟨a.site, -a.b⟩
  obtain ⟨u, hu, elim⟩ := matching s {q}
  have h (r) (hr : ∀ x ∈ u, x.1 0 + x.2.b ≤ r) : 0 ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim 0 r hr
    have he : Q = -P := by linear_combination (norm := abel) e
    subst Q
    have hp := ha P
    rw [PL.sup'_apply] at hp
    obtain ⟨p, hp', hp⟩ := (Finset.le_sup'_iff hs).mp hp
    specialize h p hp' q (Finset.mem_singleton_self _)
    have : q (-P) = -a P := by simp [q, apply_def]; ring
    rw [this] at h
    change a P ≤ p P at hp
    linarith only [h, hp]
  have hn : u.Nonempty := by
    by_contra hempty
    specialize h (-1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    linarith
  obtain ⟨x, hx, hmax⟩ := u.exists_max_image (fun x => x.1 0 + x.2.b) hn
  specialize h _ hmax
  obtain ⟨h₁, h₂, he⟩ := hu x hx
  have hq : x.2 = q := by simpa using h₂
  rw [hq] at h he
  exact ⟨_, h₁, he, sub_nonneg.mp (by simpa [q, sub_eq_add_neg] using h)⟩
lemma mem_of_le {A : Set Pair} (hA : Convex ℝ A)
    (down : ∀ x a b, b ≤ a → Pair.mk x a ∈ A → Pair.mk x b ∈ A)
    (hs : s.Nonempty) (h : (s : Set Pair) ⊆ A)
    {p : Pair} (hp : p.pl ≤ s.sup' hs Pair.pl) : p ∈ A := by
  obtain ⟨q, hq, e, hb⟩ := dominated_of_le hs hp
  apply down p.site q.b p.b hb
  rw [← e]
  exact convexHull_min h hA hq
lemma convex_setOf_pl_le (f : PL) : Convex ℝ {p : Pair | p.pl ≤ f} := by
  intro p hp q hq a b ha hb e P
  simp only [pl_apply, add_apply, smul_apply]
  calc
    _ ≤ a * f P + b * f P :=
      add_le_add (mul_le_mul_of_nonneg_left (hp P) ha)
        (mul_le_mul_of_nonneg_left (hq P) hb)
    _ = _ := by rw [← add_mul, e, one_mul]
lemma pl_le_of_mem_convexHull (hs : s.Nonempty) {p : Pair}
    (hp : p ∈ convexHull ℝ (s : Set Pair)) : p.pl ≤ s.sup' hs Pair.pl :=
  convexHull_min (fun _ h => Finset.le_sup' Pair.pl h) (convex_setOf_pl_le _) hp
lemma pl_le_iff (p q : Pair) :
    p.pl ≤ q.pl ↔ p.site = q.site ∧ p.b ≤ q.b := by
  constructor
  · intro h
    obtain ⟨r, hr, he, hb⟩ := dominated_of_le (a := p) (Finset.singleton_nonempty q) (by simpa)
    have : r = q := by simpa using hr
    subst r
    exact ⟨he.symm, hb⟩
  · rintro ⟨he, hb⟩ P
    simpa [apply_def, he]
end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Conv ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL
variable {f g h k l : PL}
lemma FiniteConv.symm (h : f.FiniteConv g) : g.FiniteConv f := by
  obtain ⟨M, h⟩ := h
  exact ⟨M, fun P => by simpa [add_comm] using h (-P)⟩
lemma FiniteConv.mono (hc : f.FiniteConv g) (hf : f ≤ h) (hg : g ≤ k) :
    h.FiniteConv k := by
  obtain ⟨M, h⟩ := hc
  exact ⟨M, fun P => (h P).trans (add_le_add (hf _) (hg _))⟩
lemma finiteConv_of_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : f.FiniteConv g :=
  ⟨0, fun _ => add_nonneg (hf _) (hg _)⟩
def IsConv (f g h : PL) : Prop :=
  (∀ P Q, h (P + Q) ≤ f P + g Q) ∧
  (∀ X, ∃ P Q, P + Q = X ∧ h X = f P + g Q)
lemma isConv_of_le (lower : ∀ P Q, h (P + Q) ≤ f P + g Q)
    (upper : ∀ X, ∃ P Q, P + Q = X ∧ f P + g Q ≤ h X) : IsConv f g h := by
  refine ⟨lower, fun X => ?_⟩
  obtain ⟨P, Q, rfl, e⟩ := upper X
  exact ⟨P, Q, rfl, (lower _ _).antisymm e⟩
lemma IsConv.finiteConv (hc : IsConv f g h) : f.FiniteConv g :=
  ⟨h 0, fun P => by simpa using hc.1 P (-P)⟩
lemma IsConv.le_iff (hc : IsConv f g h) :
    k ≤ h ↔ ∀ P Q, k (P + Q) ≤ f P + g Q := by
  refine ⟨fun e P Q => (e _).trans (hc.1 P Q), fun e X => ?_⟩
  obtain ⟨P, Q, rfl, he⟩ := hc.2 X
  rw [he]
  exact e _ _
lemma IsConv.unique (hc : IsConv f g h) (hc' : IsConv f g k) : h = k :=
  le_antisymm (hc'.le_iff.mpr hc.1) (hc.le_iff.mpr hc'.1)
lemma IsConv.symm (hc : IsConv f g h) : IsConv g f h := by
  constructor
  · intro P Q
    simpa [add_comm] using hc.1 Q P
  · intro X
    obtain ⟨P, Q, rfl, e⟩ := hc.2 X
    exact ⟨Q, P, add_comm .., e.trans (add_comm ..)⟩
lemma IsConv.inf_left (hf : IsConv f h k) (hg : IsConv g h l) :
    IsConv (f ⊓ g) h (k ⊓ l) := by
  apply isConv_of_le
  · intro P Q
    rw [inf_apply, inf_apply, min_add]
    exact min_le_min (hf.1 _ _) (hg.1 _ _)
  · intro X
    simp only [inf_apply]
    rcases le_total (k X) (l X) with h | h
    · rw [min_eq_left h]
      obtain ⟨P, Q, rfl, e⟩ := hf.2 X
      rw [e]
      exact ⟨P, Q, rfl, add_le_add (min_le_left ..) le_rfl⟩
    · rw [min_eq_right h]
      obtain ⟨P, Q, rfl, e⟩ := hg.2 X
      rw [e]
      exact ⟨P, Q, rfl, add_le_add (min_le_right ..) le_rfl⟩
lemma IsConv.inf_right (hf : IsConv h f k) (hg : IsConv h g l) :
    IsConv h (f ⊓ g) (k ⊓ l) :=
  (hf.symm.inf_left hg.symm).symm
lemma exists_cvx_isConv (hf : f.Cvx) (hg : g.Cvx) (hc : f.FiniteConv g) :
    ∃ h, h.Cvx ∧ IsConv f g h := by
  obtain ⟨s, hs, ef⟩ := hf
  obtain ⟨t, ht, eg⟩ := hg
  obtain ⟨u, hu, elim⟩ := Pair.matching s t
  let F (x : Pair × Pair) := x.1.pl + const x.2.b
  have upper (X r) (h : ∀ x ∈ u, F x X ≤ r) :
      ∃ P Q, P + Q = X ∧ f P + g Q ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim X r h
    refine ⟨P, Q, e, ?_⟩
    rw [ef, eg, sup'_apply, sup'_apply]
    obtain ⟨p, hp, ep⟩ := s.exists_mem_eq_sup' hs (fun p => p.pl P)
    obtain ⟨q, hq, eq⟩ := t.exists_mem_eq_sup' ht (fun q => q.pl Q)
    rw [ep, eq]
    exact h p hp q hq
  have hn : u.Nonempty := by
    by_contra hempty
    obtain ⟨M, hM⟩ := hc
    obtain ⟨P, Q, e, h⟩ := upper 0 (M - 1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    have : Q = -P := by linear_combination (norm := abel) e
    subst Q
    linarith [hM P]
  refine ⟨u.sup' hn F, cvx_sup' hn (fun x _ => x.1.cvx.add (cvx_const _)), ?_⟩
  apply isConv_of_le
  · intro P Q
    rw [sup'_apply]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨hsx, htx, e⟩ := hu _ hx
    calc
      _ = x.1.pl P + x.2.pl Q := by
        simp only [F, add_apply, const_apply, Pair.pl_apply, Pair.apply_def, e, inner_add_right]
        ring
      _ ≤ _ := by
        rw [ef, eg]
        exact add_le_add (Pair.pl_le_of_mem_convexHull hs hsx P)
          (Pair.pl_le_of_mem_convexHull ht htx Q)
  · exact fun X => upper _ _ (fun x hx => Finset.le_sup' F hx X)
lemma exists_isConv (hc : f.FiniteConv g) : ∃ h, IsConv f g h := by
  induction f using PL.inf_induction with
  | base f hf =>
    induction g using PL.inf_induction with
    | base g hg =>
      obtain ⟨_, _, h⟩ := exists_cvx_isConv hf hg hc
      exact ⟨_, h⟩
    | inf _ _ h k =>
      obtain ⟨_, h⟩ := h (hc.mono le_rfl inf_le_left)
      obtain ⟨_, k⟩ := k (hc.mono le_rfl inf_le_right)
      exact ⟨_, h.inf_right k⟩
  | inf _ _ h k =>
    obtain ⟨_, h⟩ := h (hc.mono inf_le_left le_rfl)
    obtain ⟨_, k⟩ := k (hc.mono inf_le_right le_rfl)
    exact ⟨_, h.inf_left k⟩
lemma FiniteConv.isConv (hc : f.FiniteConv g) : IsConv f g (f.conv g) :=
  Classical.epsilon_spec (exists_isConv hc)
lemma IsConv.conv_eq (hc : IsConv f g h) : f.conv g = h :=
  hc.finiteConv.isConv.unique hc
lemma Cvx.conv (hf : f.Cvx) (hg : g.Cvx) (hc : f.FiniteConv g) :
    (f.conv g).Cvx := by
  obtain ⟨_, h, h'⟩ := exists_cvx_isConv hf hg hc
  rwa [h'.conv_eq]
namespace FiniteConv
variable (hc : f.FiniteConv g)
include hc
lemma le_add (P Q) : f.conv g (P + Q) ≤ f P + g Q := hc.isConv.1 _ _
lemma attain (X) : ∃ P Q, P + Q = X ∧ f.conv g X = f P + g Q := hc.isConv.2 _
lemma le_iff : h ≤ f.conv g ↔ ∀ P Q, h (P + Q) ≤ f P + g Q := hc.isConv.le_iff
lemma le_apply_iff (X : Plane) (r : ℝ) :
    r ≤ f.conv g X ↔ ∀ P Q, P + Q = X → r ≤ f P + g Q := by
  constructor
  · rintro h P Q rfl
    exact h.trans (hc.le_add P Q)
  · intro h
    obtain ⟨P, Q, e, e'⟩ := hc.attain X
    exact (h _ _ e).trans e'.ge
lemma conv_comm : f.conv g = g.conv f := hc.isConv.symm.conv_eq.symm
lemma conv_mono (hf : f ≤ h) (hg : g ≤ k) : f.conv g ≤ h.conv k :=
  (hc.mono hf hg).le_iff.mpr (fun P Q => (hc.le_add P Q).trans (add_le_add (hf _) (hg _)))
end FiniteConv
lemma le_conv_iff :
    f.FiniteConv g ∧ h ≤ f.conv g ↔ ∀ P Q, h (P + Q) ≤ f P + g Q := by
  refine ⟨fun ⟨hc, h⟩ => hc.le_iff.mp h, fun H => ?_⟩
  have hc : f.FiniteConv g := ⟨h 0, fun P => by simpa using H P (-P)⟩
  exact ⟨hc, hc.le_iff.mpr H⟩
lemma conv_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ f.conv g :=
  (finiteConv_of_nonneg hf hg).le_iff.mpr (fun _ _ => add_nonneg (hf _) (hg _))
lemma finiteConv_of_bound (X : Plane) (b : ℝ)
    (H : ∀ P Q, P + Q = X → b ≤ f P + g Q) : f.FiniteConv g := by
  obtain ⟨K, hK⟩ := g.exists_lipschitz
  refine ⟨b - K * ‖X‖, fun P => ?_⟩
  have h : g (X + -P) - g (-P) ≤ K * ‖X‖ := by
    apply (le_abs_self _).trans
    simpa [Real.dist_eq, dist_eq_norm] using hK.dist_le_mul (X + -P) (-P)
  linarith [H P (X + -P) (by abel)]
lemma finiteConv_inf_left :
    (f ⊓ g).FiniteConv h ↔ f.FiniteConv h ∧ g.FiniteConv h :=
  ⟨fun hc => ⟨hc.mono inf_le_left le_rfl, hc.mono inf_le_right le_rfl⟩,
    fun ⟨hf, hg⟩ => (hf.isConv.inf_left hg.isConv).finiteConv⟩
lemma finiteConv_inf_right :
    h.FiniteConv (f ⊓ g) ↔ h.FiniteConv f ∧ h.FiniteConv g :=
  ⟨fun hc => ⟨hc.mono le_rfl inf_le_left, hc.mono le_rfl inf_le_right⟩,
    fun ⟨hf, hg⟩ => (hf.isConv.inf_right hg.isConv).finiteConv⟩
lemma conv_inf_left (hf : f.FiniteConv h) (hg : g.FiniteConv h) :
    (f ⊓ g).conv h = f.conv h ⊓ g.conv h :=
  (hf.isConv.inf_left hg.isConv).conv_eq
lemma conv_inf_right (hf : h.FiniteConv f) (hg : h.FiniteConv g) :
    h.conv (f ⊓ g) = h.conv f ⊓ h.conv g :=
  (hf.isConv.inf_right hg.isConv).conv_eq
section
variable {ι : Type*} {s : Finset ι}
lemma isConv_inf' (hs : s.Nonempty) {f g : ι → PL}
    (hc : ∀ i ∈ s, IsConv (f i) h (g i)) :
    IsConv (s.inf' hs f) h (s.inf' hs g) := by
  apply isConv_of_le
  · intro P Q
    rw [inf'_apply, inf'_apply]
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_inf' hs (fun i => f i P)
    rw [e]
    exact (Finset.inf'_le _ hi).trans ((hc _ hi).1 P Q)
  · intro X
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_inf' hs (fun i => g i X)
    obtain ⟨P, Q, hx, e'⟩ := (hc i hi).2 X
    refine ⟨P, Q, hx, ?_⟩
    rw [inf'_apply, inf'_apply, e, e']
    exact add_le_add (Finset.inf'_le (fun i => f i P) hi) le_rfl
lemma conv_inf'_left (hs : s.Nonempty) {f : ι → PL}
    (hc : ∀ i ∈ s, (f i).FiniteConv h) :
    (s.inf' hs f).conv h = s.inf' hs (fun i => (f i).conv h) :=
  (isConv_inf' hs (fun i hi => (hc i hi).isConv)).conv_eq
lemma conv_inf'_right (hs : s.Nonempty) {f : ι → PL}
    (hc : ∀ i ∈ s, h.FiniteConv (f i)) :
    h.conv (s.inf' hs f) = s.inf' hs (fun i => h.conv (f i)) :=
  (isConv_inf' hs (fun i hi => (hc i hi).isConv.symm)).symm.conv_eq
lemma finiteConv_inf'_left (hs : s.Nonempty) (f : ι → PL) :
    (s.inf' hs f).FiniteConv h ↔ ∀ i ∈ s, (f i).FiniteConv h :=
  ⟨fun hc _ hi => hc.mono (Finset.inf'_le _ hi) le_rfl,
    fun hc => (isConv_inf' hs (fun i hi => (hc i hi).isConv)).finiteConv⟩
lemma finiteConv_inf'_right (hs : s.Nonempty) (f : ι → PL) :
    h.FiniteConv (s.inf' hs f) ↔ ∀ i ∈ s, h.FiniteConv (f i) :=
  ⟨fun hc _ hi => hc.mono le_rfl (Finset.inf'_le _ hi),
    fun hc => (isConv_inf' hs (fun i hi => (hc i hi).isConv.symm)).symm.finiteConv⟩
end
lemma FiniteConv.split_iff (hc : f.FiniteConv g) (p : Pair) :
    p.pl ≤ f.conv g ↔ ∃ a b : ℝ, a + b = p.b ∧
      (Pair.mk p.site a).pl ≤ f ∧ (Pair.mk p.site b).pl ≤ g := by
  rw [hc.le_iff]
  constructor
  · intro H
    let F (P : Plane) := f P - ⟪p.site, P⟫
    let G (Q : Plane) := g Q - ⟪p.site, Q⟫
    have h (Q P) : p.b - G Q ≤ F P := by
      specialize H P Q
      rw [Pair.pl_apply, Pair.apply_def, inner_add_right] at H
      dsimp [F, G]
      linarith
    let a := ⨅ P, F P
    refine ⟨a, p.b - a, by ring, fun P => ?_, fun Q => ?_⟩
    · have ha : a ≤ F P := by
        apply ciInf_le
        exact ⟨_, Set.forall_mem_range.mpr (h 0)⟩
      exact add_le_of_le_sub_left ha
    · have ha : p.b - G Q ≤ a := le_ciInf (h Q)
      rw [Pair.pl_apply, Pair.mk_apply]
      dsimp [G] at ha
      linarith
  · rintro ⟨a, b, e, h, k⟩ P Q
    refine le_trans ?_ (add_le_add (h P) (k Q))
    simp only [Pair.pl_apply, Pair.apply_def, inner_add_right]
    linarith
lemma FiniteConv.split (hc : f.FiniteConv g) {p : Pair} (hp : p.pl ≤ f.conv g) :
    ∃ a b : ℝ, a + b = p.b ∧ (Pair.mk p.site a).pl ≤ f ∧ (Pair.mk p.site b).pl ≤ g :=
  (hc.split_iff p).mp hp
lemma IsConv.smul (hc : IsConv f g h) {a : ℝ} (ha : 0 ≤ a) :
    IsConv (a • f) (a • g) (a • h) := by
  constructor
  · intro P Q
    rw [smul_apply, smul_apply, smul_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hc.1 P Q) ha
  · intro X
    obtain ⟨P, Q, e, e'⟩ := hc.2 X
    exact ⟨P, Q, e, by simp only [smul_apply, e', mul_add]⟩
lemma IsConv.preScale (hc : IsConv f g h) {a : ℝ} (ha : a ≠ 0) :
    IsConv (f.preScale a) (g.preScale a) (h.preScale a) := by
  constructor
  · intro P Q
    rw [preScale_apply, smul_add]
    exact hc.1 _ _
  · intro X
    obtain ⟨P, Q, e, e'⟩ := hc.2 (a • X)
    refine ⟨a⁻¹ • P, a⁻¹ • Q, ?_, ?_⟩
    · rw [← smul_add, e, inv_smul_smul₀ ha]
    · simp only [preScale_apply, smul_inv_smul₀ ha, e']
lemma IsConv.rescale (hc : IsConv f g h) {a : ℝ} (ha : 0 < a) :
    IsConv (f.rescale a) (g.rescale a) (h.rescale a) :=
  (hc.preScale ha.ne').smul (inv_nonneg.mpr ha.le)
lemma FiniteConv.rescale (hc : f.FiniteConv g) {a : ℝ} (ha : 0 < a) :
    (f.rescale a).FiniteConv (g.rescale a) :=
  (hc.isConv.rescale ha).finiteConv
lemma FiniteConv.conv_rescale (hc : f.FiniteConv g) {a : ℝ} (ha : 0 < a) :
    (f.rescale a).conv (g.rescale a) = (f.conv g).rescale a :=
  (hc.isConv.rescale ha).conv_eq
lemma Homog.conv (hf : f.Homog) (hg : g.Homog) (hc : f.FiniteConv g) :
    (f.conv g).Homog := by
  have H (a : ℝ) (ha : 0 < a) (P) : f.conv g (a • P) = a * f.conv g P := by
    have h := hc.conv_rescale ha
    rw [hf.rescale_eq ha, hg.rescale_eq ha] at h
    have hp := DFunLike.congr_fun h P
    rw [rescale_apply, eq_div_iff_mul_eq ha.ne'] at hp
    rw [← hp, mul_comm]
  intro a ha P
  rcases ha.eq_or_lt with rfl | ha
  · have h := H 2 (by norm_num) 0
    simp only [smul_zero] at h
    rw [zero_smul, zero_mul]
    linarith
  · exact H a ha P
end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.Cover ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped InnerProductSpace
def FrobCover (q : ℕ) (f : Plane → ℝ) (v : Plane) (A : ℝ) : Prop :=
  ∀ P, A < ⟪v, P⟫_ℝ →
    ∃ n : ℕ, ⟪v, ((q : ℝ) ^ n)⁻¹ • P⟫_ℝ ≤ f (((q : ℝ) ^ n)⁻¹ • P)
lemma FrobCover.mono {q : ℕ} {f g : Plane → ℝ} {v : Plane} {A : ℝ}
    (h : FrobCover q f v A) (hfg : ∀ P, f P ≤ g P) :
    FrobCover q g v A := by
  intro P hP
  obtain ⟨n, hn⟩ := h P hP
  exact ⟨n, hn.trans (hfg _)⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.ComparisonTaper ===
section
open Filter MeasureTheory Set OAI.NumberTheory.Transcendence.Tensor
open scoped InnerProductSpace Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
noncomputable section
variable {ρ : Plane → ℝ}
private theorem exists_bound
    (hρ : ∀ (a : ℝ), 0 ≤ a → ∀ X, ρ (a • X) = a * ρ X)
    (hc : Continuous ρ) (hp : ∀ X, X ≠ 0 → 0 < ρ X) (v : Plane) :
    ∃ C > 0, ∀ X, ⟪v, X⟫_ℝ ≤ C * ρ X := by
  have h0 : ρ 0 = 0 := by simpa using hρ 0 le_rfl 0
  have hs (X) (hX : X ∈ Metric.sphere 0 1) : 0 < ρ X := by
    apply hp
    rintro rfl
    simp at hX
  obtain ⟨M, hM⟩ := (isCompact_sphere 0 1).bddAbove_image
    (f := fun X => ⟪v, X⟫_ℝ / ρ X)
    ((continuous_const.inner continuous_id).continuousOn.div
      hc.continuousOn (fun X hX => (hs X hX).ne'))
  refine ⟨max M 1, zero_lt_one.trans_le (le_max_right ..), fun X => ?_⟩
  by_cases h : X = 0
  · simp [h, h0]
  let a := ‖X‖⁻¹
  have ha : 0 < a := inv_pos_of_pos (norm_pos_iff.mpr h)
  have hX : a • X ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)
  have H : ⟪v, a • X⟫_ℝ / ρ (a • X) ≤ M := hM ⟨_, hX, rfl⟩
  have h' := (div_le_iff₀ (hs _ hX)).mp (H.trans (le_max_left M 1))
  rw [real_inner_smul_right, hρ a ha.le, mul_left_comm] at h'
  exact le_of_mul_le_mul_left h' ha
private theorem exists_on_shell
    (hρ : ∀ (a : ℝ), 0 ≤ a → ∀ X, ρ (a • X) = a * ρ X)
    {q : ℝ} (hq : 1 < q) (X) (hX : 1 ≤ ρ X) :
    ∃ n : ℕ, ρ ((q ^ n)⁻¹ • X) ∈ Icc 1 q := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hX hq
  have hp := pow_pos (zero_lt_one.trans hq) n
  use n
  rw [hρ _ (inv_nonneg.mpr hp.le)]
  constructor
  · rwa [le_inv_mul_iff₀ hp, mul_one]
  · rw [inv_mul_le_iff₀ hp, ← pow_succ]
    exact hhi.le
variable {M q : ℝ}
private def distShell (q y : ℝ) : ℝ := max 0 (max (1 - y) (y - q))
private theorem distShell_pos {y : ℝ} (hy : y ∉ Icc 1 q) :
    0 < distShell q y := by
  apply lt_max_of_lt_right
  contrapose! hy
  rw [max_le_iff, sub_nonpos, sub_nonpos] at hy
  exact hy
private def tapered (q M : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  max 0 (min (M - (2 * M + n) * distShell q y) (x + 1 / (n + 1)))
private theorem tapered_le (hM : 0 ≤ M) (n : ℕ) (x y : ℝ) :
    tapered q M n x y ≤ M :=
  max_le hM (min_le_of_left_le
    (sub_le_self _ (mul_nonneg (by positivity) (le_max_left ..))))
private theorem tapered_inside (n : ℕ) {x y : ℝ}
    (hy : y ∈ Icc 1 q) (hx : x ≤ M - 1) :
    tapered q M n x y = max 0 (x + 1 / (n + 1)) := by
  have hd : distShell q y = 0 :=
    max_eq_left (max_le (sub_nonpos.mpr hy.1) (sub_nonpos.mpr hy.2))
  rw [tapered, hd, mul_zero, sub_zero, min_eq_right]
  exact (add_le_add hx (div_le_self (by norm_num) (by simp))).trans (sub_add_cancel ..).le
private theorem tapered_small (hM : 0 ≤ M) (n : ℕ) {x y : ℝ} (hy : y ≤ 1 / 2) :
    tapered q M n x y = 0 := by
  apply max_eq_left
  apply min_le_of_left_le
  rw [sub_nonpos]
  calc
    M = 2 * M * (1 / 2) := by ring
    _ ≤ (2 * M + n) * distShell q y := by
      apply mul_le_mul _ _ (by norm_num) (by positivity)
      · simp
      · exact le_max_of_le_right (le_max_of_le_left (by linarith))
private theorem tapered_outside {x y : ℝ} (hy : y ∉ Icc 1 q) :
    ∀ᶠ n : ℕ in atTop, tapered q M n x y = 0 := by
  have ht : Tendsto (fun n : ℕ => 2 * M + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (M / distShell q y))] with n hn
  exact max_eq_left <| min_le_of_left_le <| sub_nonpos.mpr <|
    (div_le_iff₀ (distShell_pos hy)).mp hn
private theorem tendsto_deficit
    (v : Plane) (hρ : Measurable ρ) (hM : 0 ≤ M)
    (hb : ∀ X, ρ X ∈ Icc 1 q → ⟪v, X⟫_ℝ ≤ M - 1)
    {g : Plane → ℝ} (hgn : 0 ≤ g) (hg : Measurable g)
    {μ : Measure Plane} (hμ : μ (ρ ⁻¹' Ioi (1 / 2)) < ⊤)
    (f : ℕ → Plane → ℝ) (hf : ∀ n, Measurable (f n))
    (hf_eq : ∀ n X, f n X = tapered q M n ⟪v, X⟫_ℝ (ρ X)) :
    Tendsto (fun n => ∫ X, max 0 (f n X - g X) ∂μ) atTop
      (𝓝 (∫ X in ρ ⁻¹' Icc 1 q, max 0 (⟪v, X⟫_ℝ - g X) ∂μ)) := by
  rw [← integral_indicator (hρ measurableSet_Icc)]
  apply tendsto_integral_of_dominated_convergence
    ((ρ ⁻¹' Ioi (1 / 2)).indicator fun _ => M)
  · exact fun n => (measurable_const.max ((hf n).sub hg)).aestronglyMeasurable
  · rw [integrable_indicator_iff (hρ measurableSet_Ioi)]
    exact integrableOn_const hμ.ne
  · refine fun n => Eventually.of_forall fun X => ?_
    rw [Real.norm_of_nonneg (le_max_left ..), hf_eq]
    by_cases h : X ∈ ρ ⁻¹' Ioi (1 / 2)
    · rw [indicator_of_mem h]
      exact max_le hM ((sub_le_self _ (hgn X)).trans (tapered_le hM ..))
    · rw [indicator_of_notMem h, tapered_small hM _ (not_lt.mp h)]
      exact max_le le_rfl (sub_le_self 0 (hgn X))
  · refine Eventually.of_forall fun X => ?_
    by_cases h : X ∈ ρ ⁻¹' Icc 1 q
    · rw [indicator_of_mem h]
      have hx : Tendsto (fun n : ℕ => ⟪v, X⟫_ℝ + 1 / (n + 1)) atTop
          (𝓝 ⟪v, X⟫_ℝ) := by
        simpa only [add_zero] using
          tendsto_const_nhds (x := ⟪v, X⟫_ℝ) |>.add tendsto_one_div_add_atTop_nhds_zero_nat
      apply (tendsto_const_nhds.max (hx.sub tendsto_const_nhds)).congr
      intro n
      rw [hf_eq, tapered_inside _ h (hb X h), ← max_sub_sub_right, ← max_assoc,
        max_eq_left (sub_le_self 0 (hgn X))]
    · rw [indicator_of_notMem h]
      exact tendsto_const_nhds.congr' <| by
        filter_upwards [tapered_outside (M := M) (x := ⟪v, X⟫_ℝ) h] with n hn
        rw [hf_eq, hn, max_eq_left (sub_le_self 0 (hgn X))]
end
theorem le_shell_of_le_probe
    {q : ℕ} (hq : (1 : ℝ) < q)
    {ρ : PL} (hρ : ρ.Homog) (hp : ∀ X, X ≠ 0 → 0 < ρ X)
    {μ : Measure Plane} (hμ : ∀ U ∈ 𝓝 (0 : Plane), μ Uᶜ < ⊤)
    (v : Plane)
    {g : Plane → ℝ} (hgn : 0 ≤ g) (hg : Measurable g)
    {s t k : ℝ}
    (H : ∀ (f : PL), 0 ≤ f → (∀ᶠ X in 𝓝 0, f X = 0) → (∃ M, ∀ X, f X ≤ M) →
        ∀ δ > 0, ∀ A > 0, FrobCover q (fun X => f X - δ) v A →
        s ≤ t + k * ∫ X, max 0 (f X - g X) ∂μ) :
    s ≤ t + k * ∫ X in ρ ⁻¹' Icc 1 q, max 0 (⟪v, X⟫_ℝ - g X) ∂μ := by
  obtain ⟨A, hA, hAv⟩ := exists_bound hρ ρ.continuous hp v
  let M : ℝ := A * q + 1
  have hM : 0 ≤ M := by unfold M; positivity
  have hb (X) (hX : ρ X ∈ Icc 1 (q : ℝ)) : ⟪v, X⟫_ℝ ≤ M - 1 := by
    rw [show M - 1 = A * q from add_sub_cancel_right ..]
    exact (hAv X).trans (mul_le_mul_of_nonneg_left hX.2 hA.le)
  let d := 0 ⊔ ((PL.const 1 - ρ) ⊔ (ρ - PL.const q))
  let f (n : ℕ) : PL := 0 ⊔ ((PL.const M - (2 * M + n) • d) ⊓ Pair.pl ⟨v, 1 / (n + 1)⟩)
  have hf (n : ℕ) (X) : f n X = tapered q M n ⟪v, X⟫_ℝ (ρ X) := rfl
  have h0 : ρ 0 = 0 := by simpa using hρ 0 le_rfl 0
  have hsmall : ρ ⁻¹' Iic (1 / 2) ∈ 𝓝 (0 : Plane) :=
    ρ.continuous.continuousAt (Iic_mem_nhds (by rw [h0]; norm_num))
  have hfinite : μ (ρ ⁻¹' Ioi (1 / 2)) < ⊤ := by
    rw [← compl_Iic, preimage_compl]
    exact hμ _ hsmall
  have ht := tendsto_deficit v ρ.continuous.measurable hM hb hgn hg hfinite (fun n => f n)
    (fun n => (f n).continuous.measurable) hf
  refine ge_of_tendsto' ((ht.const_mul k).const_add t) fun n => ?_
  apply H (f n) le_sup_left _ _ (1 / (n + 1)) (by positivity) A hA
  · intro X hX
    have hl : 1 ≤ ρ X := le_of_mul_le_mul_left (by simpa using hX.le.trans (hAv X)) hA
    obtain ⟨i, hi⟩ := exists_on_shell hρ hq X hl
    refine ⟨i, ?_⟩
    rw [le_sub_iff_add_le, hf, tapered_inside _ hi (hb _ hi)]
    exact le_max_right ..
  · filter_upwards [hsmall] with X hX
    rw [hf]
    exact tapered_small hM _ hX
  · exact ⟨M, fun X => (hf n X).le.trans (tapered_le hM ..)⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Integrable ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
theorem IsProbe.integrable {f : PL} (hf : IsProbe f) : Integrable f radial := by
  obtain ⟨c, hc⟩ := hf.bounded
  refine (integrableOn_iff_integrable_of_support_subset Set.Subset.rfl).mp ?_
  refine .of_bound (radial_lt_top ?_) f.continuous.aestronglyMeasurable c
    (.of_forall fun P ↦ ?_)
  · exact hf.vanishes.mono fun _ h ↦ not_not.mpr h
  · simpa only [Real.norm_of_nonneg (hf.nonneg P)] using hc P
theorem IsProbe.integrable_deficit {f : PL} (hf : IsProbe f) {g : Plane → ℝ}
    (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P) :
    Integrable (fun P ↦ max (f P - g P) 0) radial :=
  hf.integrable.mono_nonneg
    ((f.continuous.measurable.sub hg).max measurable_const).aestronglyMeasurable
    (.of_forall fun _ ↦ le_max_right _ _)
    (.of_forall fun P ↦ max_le (sub_le_self _ (hg0 P)) (hf.nonneg P))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor
variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y}
  {x y : Signal R L X} {a : Pair} {f g : PL}
section transport
variable {V : Bose S L' Y}
lemma Taps.transport (hx : T.Taps x a) (F : Signal R L X →+* Signal S L' Y)
    (ht : ∀ i, V.Taps (F (T.tap i)) (T.loc i))
    (hr : ∀ x, V.Taps (F (Signal.var x)) (T.row x))
    (hc : ∀ {z : L → R} {s}, T.label.center.Has s z → V.Taps (F (Signal.C z)) ⟨s, 0⟩) :
    V.Taps (F x) a := by
  induction hx with
  | tap i => exact ht i
  | row x => exact hr x
  | has hz => exact hc hz
  | zero => rw [map_zero]; exact .zero _
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | mul _ _ ix iy => rw [map_mul]; exact .mul ix iy
  | convex _ _ hu hv huv ia ib => exact .convex ia ib hu hv huv
  | lower _ h ix => exact .lower ix h
lemma Read.transport (hx : T.Read x f) (F : Signal R L X →+ Signal S L' Y)
    (ht : ∀ {x a}, T.Taps x a → V.Taps (F x) a) :
    V.Read (F x) f := by
  induction hx with
  | tap h => exact .tap (ht h)
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | sup _ _ ix iy => exact .sup ix iy
  | mono _ h ix => exact .mono ix h
end transport
lemma Embeds.taps {e : X → Y} (h : T.Embeds U e) (hx : T.Taps x a) :
    U.Taps (Signal.rename e x) a := by
  refine hx.transport (Signal.rename e).toRingHom h.tap (fun u => ?_) (fun hz => ?_)
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_var, ← h.row]
    exact .row _
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_C]
    exact .has fun _ _ hr => hz (h.label hr)
lemma Embeds.read {e : X → Y} (h : T.Embeds U e) (hx : T.Read x f) :
    U.Read (Signal.rename e x) f :=
  hx.transport (Signal.rename e).toAddMonoidHom h.taps
lemma Embeds.tapped {e : X → Y} (h : T.Embeds U e) (hx : T.Tapped x f) :
    U.Tapped (Signal.rename e x) f :=
  ⟨hx.1, fun _ ha => h.taps (hx.2 _ ha)⟩
lemma Taps.map (hx : T.Taps x a) (φ : R →+* S) :
    (T.map φ).Taps (Signal.map φ x) a := by
  refine hx.transport _ (fun i => Taps.tap (T := T.map φ) i) (fun u => ?_) (fun hz => ?_)
  · rw [Signal.map_var]
    exact Taps.row (T := T.map φ) u
  · rw [Signal.map_C]
    exact .has fun _ _ hr => congrArg φ (hz hr)
lemma Read.map (hx : T.Read x f) (φ : R →+* S) :
    (T.map φ).Read (Signal.map φ x) f :=
  hx.transport (Signal.map φ).toAddMonoidHom fun h => h.map φ
lemma Taps.comap (hx : T.Taps x a) (c : L' → L) :
    (T.comap c).Taps (Signal.comap c x) a := by
  refine hx.transport (Signal.comap c).toRingHom
    (fun i => Taps.tap (T := T.comap c) i) (fun u => Taps.row (T := T.comap c) u)
    (fun {z s} hz => ?_)
  change (T.comap c).Taps (Signal.C (z ∘ c)) _
  exact .has fun _ _ hr => hz ⟨hr.1, fun e => congrArg c (hr.2 e)⟩
lemma Read.comap (hx : T.Read x f) (c : L' → L) :
    (T.comap c).Read (Signal.comap c x) f :=
  hx.transport (Signal.comap c).toAddMonoidHom fun h => h.comap c
lemma embeds_id {T' : Bose R L X}
    (hl : T.label.center ≤ T'.label.center) (hr : T'.row = T.row)
    (ht : ∀ i, T'.Taps (T.tap i) (T.loc i)) :
    T.Embeds T' id where
  inj := Function.injective_id
  label := hl
  row u := congrFun hr u
  tap i := by simpa only [Signal.rename_id] using ht i
lemma Embeds.refl (T : Bose R L X) : T.Embeds T id := embeds_id le_rfl rfl Taps.tap
lemma Embeds.trans {V : Bose R L Z} {e : X → Y} {d : Y → Z}
    (h : T.Embeds U e) (h' : U.Embeds V d) : T.Embeds V (d ∘ e) where
  inj := h'.inj.comp h.inj
  label := h.label.trans h'.label
  row u := (h'.row _).trans (h.row _)
  tap i := by rw [← Signal.rename_rename]; exact h'.taps (h.tap i)
lemma embeds_addRows (T : Bose R L X) (r : Y → Pair) :
    T.Embeds (T.addRows r) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := Taps.tap (T := T.addRows r) i
lemma Embeds.addRows {r : Z → Pair} {e : X ⊕ Z → Y}
    (h : T.Embeds U (e ∘ Sum.inl)) (hi : Function.Injective e)
    (hr : ∀ z, U.row (e (.inr z)) = r z) : (T.addRows r).Embeds U e where
  inj := hi
  label := h.label
  row := Sum.rec h.row hr
  tap i := by
    change U.Taps (Signal.rename e (Signal.rename Sum.inl (T.tap i))) (T.loc i)
    rw [Signal.rename_rename]
    exact h.tap i
section
variable {J : Type} [Finite J] (T : Bose R L X) (b : J → Pair) (z : J → Signal R L X)
lemma embeds_addTaps : T.Embeds (T.addTaps b z) id :=
  embeds_id le_rfl rfl fun i => Taps.tap (T := T.addTaps b z) (Sum.inl i)
lemma taps_addTaps (j : J) : (T.addTaps b z).Taps (z j) (b j) :=
  Taps.tap (T := T.addTaps b z) (Sum.inr j)
end
lemma Embeds.addTaps {J : Type} [Finite J] {b : J → Pair} {z : J → Signal R L X}
    {e : X → Y} (h : T.Embeds U e)
    (ht : ∀ j, U.Taps (Signal.rename e (z j)) (b j)) :
    (T.addTaps b z).Embeds U e where
  inj := h.inj
  label := h.label
  row := h.row
  tap := by
    rintro (i | j)
    · exact h.tap i
    · exact ht j
lemma embeds_setLabel {V : View Plane L} (h : T.label.center ≤ V.center) :
    T.Embeds (T.setLabel V) id :=
  embeds_id h rfl fun i => Taps.tap (T := T.setLabel V) i
lemma Taps.center (z : L → R) : T.Taps (Signal.C z) 0 :=
  .has fun _ _ hr => congrArg z (hr.2 rfl)
lemma Taps.smul (hx : T.Taps x a) (r : R) : T.Taps (r • x) a := by
  have h : T.Taps (algebraMap R (Signal R L X) r) ⟨a.site, 0⟩ :=
    Taps.has (z := fun _ => r) (fun _ _ _ => rfl)
  rw [Algebra.smul_def]
  simpa only [zero_add] using Taps.mul (b := a.b) h hx
lemma Taps.neg (hx : T.Taps x a) : T.Taps (-x) a := by
  simpa using hx.smul (-1 : R)
lemma Taps.sub (hx : T.Taps x a) (hy : T.Taps y a) : T.Taps (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
lemma Taps.sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Taps (z i) a) : T.Taps (∑ i ∈ s, z i) a :=
  Finset.sum_induction _ (fun x => T.Taps x a) (fun _ _ => Taps.add) (.zero _) h
lemma Taps.lin {ι : Type} [Fintype ι] (c : ι → R) {z : ι → Signal R L X}
    (h : ∀ i, T.Taps (z i) a) : T.Taps (Signal.lin c z) a :=
  Taps.sum fun _ _ => (h _).smul _
lemma Read.smul (hx : T.Read x f) (r : R) : T.Read (r • x) f :=
  hx.transport (DistribSMul.toAddMonoidHom _ r) fun h => h.smul r
lemma Read.neg (hx : T.Read x f) : T.Read (-x) f := by
  simpa using hx.smul (-1 : R)
lemma Read.sub (hx : T.Read x f) (hy : T.Read y g) : T.Read (x - y) (f ⊓ g) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Holds ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor Function
variable {R L X : Type} [CommRing R] [Finite L] {T : Bose R L X} {s : Plane}
theorem Taps.holds {z : L → R} (h : T.label.center.Holds s z) :
    T.Taps (Signal.C z) ⟨s, 0⟩ := by
  suffices ∀ {u : Plane} {A : Type} {x : L → A}, T.label.center.Holds u x →
      ∀ f : A → R, T.Taps (Signal.C (f ∘ x)) ⟨u, 0⟩ from this h id
  intro u A x hx
  induction hx with
  | actual h =>
      intro f
      exact .has (fun _ _ e => congrArg f (h e))
  | @segment u v _ _ _ _ a b ha hb hab ih₁ ih₂ =>
      intro f
      have : a • (⟨u, 0⟩ : Pair) + b • (⟨v, 0⟩ : Pair) = ⟨a • u + b • v, 0⟩ :=
        Pair.ext rfl (by simp)
      rw [← this]
      exact .convex (ih₁ f) (ih₂ f) ha hb hab
  | @combine _ A B _ x y z' _ _ h ihx ihy =>
      intro f
      classical
      have hfac : FactorsThrough (f ∘ z') (fun l => (x l, y l)) :=
        fun _ _ e => congrArg f (h _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2)
      obtain ⟨g, eq⟩ := (factorsThrough_iff _).mp hfac
      let δ (a b : A) : R := if a = b then 1 else 0
      let I := (Set.finite_range x).toFinset
      have : f ∘ z' = ∑ a ∈ I, (δ a ∘ x) * ((g ∘ Prod.mk a) ∘ y) := by
        rw [eq]
        funext l
        have : x l ∈ I := by simp [I]
        simp [Finset.sum_apply, δ, this]
      rw [this, map_sum]
      apply Taps.sum
      intro a _
      rw [map_mul]
      simpa only [zero_add] using (ihx (δ a)).mul (ihy (g ∘ Prod.mk a))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.TapPL ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor
variable {R L X : Type} [CommRing R] {T : Bose R L X}
  {x y : Signal R L X} {f g : PL} {ι : Type*}
lemma Read.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Read x (f i)) : T.Read x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h
lemma Read.zero (f : PL) : T.Read 0 f := by
  induction f using PL.induction with
  | pair a => exact .tap (.zero a)
  | sup _ _ h h' => exact h.sup h'
  | inf _ _ h _ => exact h.mono inf_le_left
lemma Read.add_same (hx : T.Read x f) (hy : T.Read y f) :
    T.Read (x + y) f :=
  (hx.add hy).mono (le_inf le_rfl le_rfl)
lemma Read.sum {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Read (z i) f) : T.Read (∑ i ∈ s, z i) f :=
  Finset.sum_induction _ (fun x => T.Read x f) (fun _ _ => Read.add_same) (.zero f) h
namespace Tapped
lemma zero (hf : f.Cvx) : T.Tapped 0 f :=
  ⟨hf, fun _ _ => .zero _⟩
lemma add (hx : T.Tapped x f) (hy : T.Tapped y f) :
    T.Tapped (x + y) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).add (hy.2 _ h)⟩
lemma smul (hx : T.Tapped x f) (r : R) : T.Tapped (r • x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).smul r⟩
lemma neg (hx : T.Tapped x f) : T.Tapped (-x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).neg⟩
lemma sum {s : Finset ι} {z : ι → Signal R L X} (hf : f.Cvx)
    (h : ∀ i ∈ s, T.Tapped (z i) f) : T.Tapped (∑ i ∈ s, z i) f :=
  ⟨hf, fun _ ha => .sum fun _ hi => (h _ hi).2 _ ha⟩
lemma mono (hx : T.Tapped x f) (hg : g.Cvx) (h : g ≤ f) : T.Tapped x g :=
  ⟨hg, fun _ ha => hx.2 _ (ha.trans h)⟩
lemma read (hx : T.Tapped x f) : T.Read x f := by
  obtain ⟨⟨s, hs, rfl⟩, h⟩ := hx
  exact .sup' hs fun _ ha => .tap (h _ (Finset.le_sup' _ ha))
end Tapped
lemma Taps.one (s : Plane) : T.Taps 1 ⟨s, 0⟩ := by
  rw [← map_one (Signal.C (R := R) (L := L) (X := X))]
  exact .has fun _ _ _ => rfl
lemma Taps.pow {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) ⟨a.site, n * a.b⟩ := by
  induction n with
  | zero => simpa using Taps.one (T := T) a.site
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx
lemma Taps.pow_rescale {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) (a.rescale (n : ℝ)⁻¹) := by
  simpa only [Pair.rescale, div_inv_eq_mul, mul_comm] using hx.pow n
lemma Tapped.pow (hx : T.Tapped x f) {n : ℕ} (hn : 0 < n) :
    T.Tapped (x ^ n) (f.rescale (n : ℝ)⁻¹) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hx.1.rescale (by positivity), fun a ha => ?_⟩
  have ha' := PL.rescale_mono _ h.le ha
  simp only [← Pair.pl_rescale _ h.ne', PL.rescale_rescale, inv_mul_cancel₀ h.ne',
    PL.rescale_one] at ha'
  simpa only [Pair.rescale_rescale, mul_inv_cancel₀ h.ne', Pair.rescale_one] using
    (hx.2 _ ha').pow_rescale n
lemma Read.frob (hx : T.Read x f) (p j : ℕ) [Fact p.Prime] [CharP R p] :
    T.Read (x ^ p ^ j) (f.rescale ((p : ℝ) ^ j)⁻¹) := by
  have hp := (Fact.out : p.Prime).pos
  rw [← Nat.cast_pow]
  have hn : 0 < ((p ^ j : ℕ) : ℝ)⁻¹ := by positivity
  induction hx with
  | tap h =>
    rw [← Pair.pl_rescale _ hn.ne']
    exact .tap (h.pow_rescale _)
  | @add x y f g _ _ hx hy =>
    have hadd : (x + y) ^ p ^ j = x ^ p ^ j + y ^ p ^ j :=
      funext fun l => add_pow_char_pow (x l) (y l) p j
    rw [hadd]
    refine (hx.add hy).mono ?_
    intro P
    simp only [PL.inf_apply, PL.rescale_apply, min_div_div_right hn.le, le_refl]
  | sup _ _ hx hy =>
    refine (hx.sup hy).mono ?_
    intro P
    simp only [PL.sup_apply, PL.rescale_apply, max_div_div_right hn.le, le_refl]
  | mono _ h hx => exact hx.mono (PL.rescale_mono _ hn.le h)
lemma Taps.tapped {a : Pair} (hx : T.Taps x a) : T.Tapped x a.pl := by
  refine ⟨a.cvx, fun b hb => ?_⟩
  obtain ⟨e, h⟩ := (b.pl_le_iff a).mp hb
  change T.Taps x ⟨b.site, b.b⟩
  rw [e]
  exact hx.lower h
lemma tapped_sup'_pl {s : Finset Pair} (hs : s.Nonempty) (h : ∀ a ∈ s, T.Taps x a) :
    T.Tapped x (s.sup' hs Pair.pl) :=
  ⟨PL.cvx_sup'_pl hs, fun _ ha =>
    Pair.mem_of_le (A := {a | T.Taps x a})
      (fun _ ha _ hb _ _ => Taps.convex ha hb)
      (fun _ _ _ hab ha => Taps.lower ha hab) hs (fun {_} => h _) ha⟩
lemma Tapped.sup (hf : T.Tapped x f) (hg : T.Tapped x g) :
    T.Tapped x (f ⊔ g) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf.1
  obtain ⟨u, hu, rfl⟩ := hg.1
  rw [← Finset.sup'_union hs hu]
  refine tapped_sup'_pl _ fun a ha => ?_
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hf.2 a (Finset.le_sup' _ ha)
  · exact hg.2 a (Finset.le_sup' _ ha)
lemma Tapped.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Tapped x (f i)) : T.Tapped x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h
lemma Tapped.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Tapped x (f i)) : T.Tapped x (finSup f) :=
  finSup_induction (fun _ _ => Tapped.sup) h
lemma Read.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Read x (f i)) : T.Read x (finSup f) :=
  finSup_induction (fun _ _ => Read.sup) h
lemma Tapped.mul (hx : T.Tapped x f) (hy : T.Tapped y g)
    (hc : f.FiniteConv g) : T.Tapped (x * y) (f.conv g) := by
  refine ⟨hx.1.conv hy.1 hc, fun a ha => ?_⟩
  obtain ⟨b, c, e, hb, hc⟩ := hc.split ha
  simpa only [e] using (hx.2 _ hb).mul (hy.2 _ hc)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Universal ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L X Y Z J : Type} [CommRing R] [Finite J]
  {T : Bose R L X} {U : Bose R L Y}
lemma addRows_embeds_iff {r : Z → Pair} {e : X ⊕ Z → Y} (he : Function.Injective e) :
    (T.addRows r).Embeds U e ↔
      T.Embeds U (e ∘ Sum.inl) ∧ ∀ z, U.row (e (.inr z)) = r z :=
  ⟨fun h => ⟨(T.embeds_addRows r).trans h, fun z => h.row (.inr z)⟩,
    fun h => h.1.addRows he h.2⟩
lemma addTaps_embeds_iff {b : J → Pair} {z : J → Signal R L X} {e : X → Y} :
    (T.addTaps b z).Embeds U e ↔
      T.Embeds U e ∧ ∀ j, U.Taps (Signal.rename e (z j)) (b j) :=
  ⟨fun h => ⟨(T.embeds_addTaps b z).trans h, fun j => h.tap (.inr j)⟩,
    fun h => h.1.addTaps h.2⟩
lemma addTap_embeds_iff {b : Pair} {z : Signal R L X} {e : X → Y} :
    (T.addTap b z).Embeds U e ↔
      T.Embeds U e ∧ U.Taps (Signal.rename e z) b := by
  simp [addTap, addTaps_embeds_iff]
theorem prod_embeds_iff {L' : Type} {U : Bose R L' Y} {V : Bose R (L × L') Z}
    {e : X ⊕ Y → Z} (he : Function.Injective e) :
    (T.prod U).Embeds V e ↔
      (T.comap Prod.fst).Embeds V (e ∘ Sum.inl) ∧
      (U.comap Prod.snd).Embeds V (e ∘ Sum.inr) := by
  constructor
  · intro h
    refine ⟨⟨he.comp Sum.inl_injective,
        fun _ _ _ k => ⟨(h.label k).1.1, (h.label k).2⟩,
        fun x => h.row (.inl x), ?_⟩,
      ⟨he.comp Sum.inr_injective,
        fun _ _ _ k => ⟨(h.label k).1.2, (h.label k).2⟩,
        fun y => h.row (.inr y), ?_⟩⟩
    · intro i
      rw [← Signal.rename_rename]
      exact h.tap (Sum.inl i)
    · intro i
      rw [← Signal.rename_rename]
      exact h.tap (Sum.inr i)
  · rintro ⟨h, g⟩
    refine ⟨he, fun _ _ _ k => ⟨⟨(h.label k).1, (g.label k).1⟩, (h.label k).2⟩,
      Sum.rec h.row g.row, ?_⟩
    rintro (i | j) <;> simp only [prod, Sum.elim_inl, Sum.elim_inr,
      Signal.comap_rename, Signal.rename_rename]
    · exact h.tap i
    · exact g.tap j
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Path ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L : Type} [CommRing R]
inductive Path : {X Y : Type} → (T : Bose R L X) → (U : Bose R L Y) → (e : X → Y) → (ε : ℝ) → Prop
  | refl {X} (T : Bose R L X) {ε} (h : 0 ≤ ε) : Path T T id ε
  | mask {X} {T : Bose R L X} (M : Mask) {z : Signal R L X} {g : PL} {ε}
      (hr : T.Read z g) (h : M.profile 0 < g 0)
      (bound : ∀ t : ℝ, 0 < t → ∫ x, (M.profile x - g x)⁺ ∂bose t ≤ ε) :
      Path T (T.mask M z) Sum.inl ε
  | trans {X Y Z} {T : Bose R L X} {U : Bose R L Y} {V : Bose R L Z} {e d ε δ}
      (h : Path T U e ε) (h' : Path U V d δ) : Path T V (d ∘ e) (ε + δ)
variable {X Y : Type} {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {ε δ : ℝ}
lemma Path.mono (h : T.Path U e ε) (hle : ε ≤ δ) : T.Path U e δ := by
  simpa using h.trans (.refl _ (sub_nonneg.mpr hle))
lemma Path.embeds (h : T.Path U e ε) : T.Embeds U e := by
  induction h with
  | refl => exact .refl _
  | mask M => exact (embeds_addRows _ M.row).trans (embeds_addTaps _ _ _)
  | trans _ _ ih ih' => exact ih.trans ih'
lemma Path.finite [hx : Finite X] (h : T.Path U e ε) : Finite Y := by
  revert hx
  induction h with
  | refl => intro hx; infer_instance
  | mask => intro hx; infer_instance
  | trans _ _ ih ih' =>
    intro hx
    have := ih
    exact ih'
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Embedding ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X Z α : Type} [CommRing R] [Finite α]
namespace Mask
variable (M : Mask)
lemma rename_share (f : X → Z) (j : M.Y → X) (z : Signal R L X) (c : Option M.Y) :
    Signal.rename f (M.share j z c) = M.share (f ∘ j) (Signal.rename f z) c := by
  cases c <;> simp
lemma rename_tapSig (f : X → Z) (j : M.Y → X) (z : Signal R L X) (i : M.Tap) :
    Signal.rename f (M.tapSig j z i) = M.tapSig (f ∘ j) (Signal.rename f z) i := by
  cases i
  · exact M.rename_share f j z none
  · exact Signal.rename_var f _
structure Applied (T : Bose R L X) (j : M.Y → X) (z : Signal R L X) : Prop where
  row (y : M.Y) : T.row (j y) = M.row y
  tap (i : M.Tap) : T.Taps (M.tapSig j z i) (M.tapLoc i)
namespace Applied
variable {M} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X} (h : M.Applied T j z)
include h
lemma head (i : M.I) : T.Taps (M.share j z none) (M.head i) :=
  h.tap (.inl i)
lemma side (y : M.Y) (i : M.J y) : T.Taps (Signal.var (j y)) (M.side y i) :=
  h.tap (.inr ⟨y, i⟩)
lemma sideFacet (y : M.Y) (i : Option (M.J y)) :
    T.Taps (Signal.var (j y)) (M.sideFacet y i) := by
  cases i with
  | none => rw [sideFacet_none, ← h.row]; exact .row _
  | some i => exact h.side y i
lemma rename {U : Bose R L Z} {f : X → Z} (hf : T.Embeds U f) :
    M.Applied U (f ∘ j) (Signal.rename f z) where
  row y := (hf.row _).trans (h.row y)
  tap i := by rw [← rename_tapSig]; exact hf.taps (h.tap i)
end Applied
end Mask
namespace Bose
lemma mask_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : Mask} {z : Signal R L X} {f : X ⊕ M.Y → Z}
    (hf : Function.Injective f) :
    (T.mask M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      M.Applied U (f ∘ Sum.inr) (Signal.rename (f ∘ Sum.inl) z) := by
  simp only [mask, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc]
  exact and_congr_right' ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩
lemma masks_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : α → Mask} {z : α → Signal R L X}
    {f : X ⊕ (Σ i, (M i).Y) → Z} (hf : Function.Injective f) :
    (T.masks M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      ∀ i, (M i).Applied U (fun y => f (.inr ⟨i, y⟩)) (Signal.rename (f ∘ Sum.inl) (z i)) := by
  simp only [masks, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc, Sigma.forall, ← forall_and]
  exact and_congr_right' (forall_congr' fun i => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩)
variable (T : Bose R L X)
lemma embeds_mask (M : Mask) (z : Signal R L X) :
    T.Embeds (T.mask M z) Sum.inl :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).1
lemma applied_mask (M : Mask) (z : Signal R L X) :
    M.Applied (T.mask M z) Sum.inr (Signal.rename Sum.inl z) :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).2
lemma embeds_masks (M : α → Mask) (z : α → Signal R L X) :
    T.Embeds (T.masks M z) Sum.inl :=
  ((masks_embeds_iff Function.injective_id).mp (.refl _)).1
lemma applied_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (M i).Applied (T.masks M z) (fun y => Sum.inr ⟨i, y⟩) (Signal.rename Sum.inl (z i)) :=
  ((masks_embeds_iff Function.injective_id).mp (.refl _)).2 i
variable {T} {U : Bose R L Z} {f : X → Z}
lemma Embeds.mask (h : T.Embeds U f) (M : Mask) (z : Signal R L X) :
    (T.mask M z).Embeds (U.mask M (Signal.rename f z)) (Sum.map f id) := by
  rw [mask_embeds_iff (h.inj.sumMap Function.injective_id)]
  refine ⟨h.trans (U.embeds_mask _ _), ?_⟩
  change M.Applied _ _ (Signal.rename (Sum.inl ∘ f) z)
  rw [← Signal.rename_rename]
  exact U.applied_mask _ _
lemma Embeds.masks (h : T.Embeds U f) (M : α → Mask) (z : α → Signal R L X) :
    (T.masks M z).Embeds (U.masks M (fun i => Signal.rename f (z i))) (Sum.map f id) := by
  rw [masks_embeds_iff (h.inj.sumMap Function.injective_id)]
  refine ⟨h.trans (U.embeds_masks _ _), fun i => ?_⟩
  change (M i).Applied _ _ (Signal.rename (Sum.inl ∘ f) (z i))
  rw [← Signal.rename_rename]
  exact U.applied_masks _ _ _
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Read ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X : Type} [CommRing R]
namespace Mask.Applied
variable {M : Mask} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X}
  (h : M.Applied T j z)
include h
lemma tappedShare (c : Option M.Y) :
    T.Tapped (M.share j z c) (M.clause c) := by
  cases c with
  | none => exact Bose.Tapped.finSup fun i => (h.head i).tapped
  | some y => exact Bose.Tapped.finSup fun i => (h.sideFacet y i).tapped
lemma read : T.Read z M.profile := by
  rw [← M.sum_share j z]
  exact .sum fun c _ => (h.tappedShare c).read.mono (finInf_le M.clause c)
end Mask.Applied
namespace Bose
variable {α : Type} [Finite α] (T : Bose R L X)
lemma read_mask (M : Mask) (z : Signal R L X) :
    (T.mask M z).Read (Signal.rename Sum.inl z) M.profile :=
  (T.applied_mask M z).read
lemma read_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (T.masks M z).Read (Signal.rename Sum.inl (z i)) (M i).profile :=
  (T.applied_masks M z i).read
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Coeff ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
theorem coe_map {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    ↑(MvPolynomial.map φ p) = MvPowerSeries.map φ (p : MvPowerSeries σ R) := by
  ext
  simp [MvPolynomial.coeff_map]
open Graded
variable {R S S' K L X : Type} [CommRing R] [CommRing S] [CommRing S'] [Field K]
  (T : Bose R L X)
theorem ext {T U : Bose R L X} (label : T.label = U.label) (row : T.row = U.row)
    (I : T.I = U.I) (loc : T.loc ≍ U.loc) (tap : T.tap ≍ U.tap) : T = U := by
  cases T; cases U; dsimp at *
  cases I
  cases loc; cases tap
  subst_vars
  rfl
lemma map_map (φ : R →+* S) (ψ : S →+* S') :
    (T.map φ).map ψ = T.map (ψ.comp φ) :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <|
    funext fun _ => funext fun _ => MvPolynomial.map_map ..)
lemma map_id : T.map (RingHom.id R) = T :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <|
    funext fun _ => funext fun _ => MvPolynomial.map_id ..)
@[simp] lemma powers_zero : T.powers 0 = 1 := by simp [powers]
lemma powers_single (i : T.I) (n : ℕ) :
    T.powers (Finsupp.single i n) = T.tap i ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma powers_add (d e : T.I →₀ ℕ) : T.powers (d + e) = T.powers d * T.powers e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)
lemma powers_map (φ : R →+* S) (d : T.I →₀ ℕ) :
    (T.map φ).powers d = Signal.map φ (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
lemma powers_comap {L' : Type} (f : L' → L) (d : T.I →₀ ℕ) :
    (T.comap f).powers d = Signal.comap f (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
lemma powers_addRows {Y : Type} (r : Y → Pair) (d : T.I →₀ ℕ) :
    (T.addRows r).powers d = Signal.rename Sum.inl (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
lemma map_addRows {Y : Type} (r : Y → Pair) (φ : R →+* S) :
    (T.addRows r).map φ = (T.map φ).addRows r :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <| funext fun _ => Signal.map_rename ..)
variable (t : ℝ)
lemma graded_coeff (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    (T.graded t w).coeff l d =
      MvPowerSeries.coeff d.1 (w l * (T.powers d.2 l : MvPowerSeries X R)) := rfl
lemma graded_map_coeff (φ : R →+* S) (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    ((T.map φ).graded t (BoseWeight.map φ w)).coeff l d = φ ((T.graded t w).coeff l d) := by
  erw [graded_coeff, BoseWeight.map_apply, powers_map, Signal.map_apply, coe_map,
    ← map_mul, MvPowerSeries.coeff_map]
variable [Finite L] [Finite X]
lemma press_map (T : Bose R L X) (φ : R →+* S) (P : Pricing S K) (t : ℝ)
    (w : BoseWeight K L X) :
    (T.map φ).press P t w = T.press (P.comp φ) t w :=
  congrArg (fun U : Bose K L X => (U.graded t w).pressure P.price) (T.map_map φ P.map)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Split ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Graded
variable {X I J : Type}
def splitTaps : Deg X (I ⊕ J) ≃+ Deg X I × (J →₀ ℕ) :=
  (AddEquiv.prodCongr (.refl _) Finsupp.sumFinsuppAddEquivProdFinsupp).trans
    AddEquiv.prodAssoc.symm
@[simp] lemma splitTaps_row (d : Deg X (I ⊕ J)) : (splitTaps d).1.1 = d.1 := rfl
@[simp] lemma splitTaps_tap (d : Deg X (I ⊕ J)) (i : I) :
    (splitTaps d).1.2 i = d.2 (.inl i) := rfl
@[simp] lemma splitTaps_new (d : Deg X (I ⊕ J)) (j : J) :
    (splitTaps d).2 j = d.2 (.inr j) := rfl
lemma splitTaps_symm (d : Deg X I × (J →₀ ℕ)) :
    splitTaps.symm d = (d.1.1, d.1.2.sumElim d.2) := rfl
def splitTap : Deg X (I ⊕ Unit) ≃+ Deg X I × ℕ :=
  splitTaps.trans (AddEquiv.prodCongr (.refl _) (Finsupp.uniqueAddEquiv ()))
@[simp] lemma splitTap_row (d : Deg X (I ⊕ Unit)) : (splitTap d).1.1 = d.1 := rfl
@[simp] lemma splitTap_tap (d : Deg X (I ⊕ Unit)) (i : I) :
    (splitTap d).1.2 i = d.2 (.inl i) := rfl
@[simp] lemma splitTap_new (d : Deg X (I ⊕ Unit)) :
    (splitTap d).2 = d.2 (.inr ()) := rfl
lemma splitTap_symm (d : Deg X I × ℕ) :
    splitTap.symm d = (d.1.1, d.1.2.sumElim (Finsupp.single () d.2)) := rfl
variable {Y : Type}
def splitRows : Deg (X ⊕ Y) I ≃+ Deg X I × (Y →₀ ℕ) :=
  (AddEquiv.prodComm.trans splitTaps).trans (.prodCongr .prodComm (.refl _))
@[simp] lemma splitRows_row (d : Deg (X ⊕ Y) I) (x : X) :
    (splitRows d).1.1 x = d.1 (.inl x) := rfl
@[simp] lemma splitRows_tap (d : Deg (X ⊕ Y) I) : (splitRows d).1.2 = d.2 := rfl
@[simp] lemma splitRows_new (d : Deg (X ⊕ Y) I) (y : Y) :
    (splitRows d).2 y = d.1 (.inr y) := rfl
lemma splitRows_symm (d : Deg X I × (Y →₀ ℕ)) :
    splitRows.symm d = (d.1.1.sumElim d.2, d.1.2) := rfl
end Graded
namespace Bose
open Graded
variable {R S L X : Type} [CommRing R] [CommRing S] (T : Bose R L X)
section
variable {J : Type} [Finite J] (a : J → Pair) (z : J → Signal R L X)
lemma map_addTaps (φ : R →+* S) :
    (T.addTaps a z).map φ = (T.map φ).addTaps a (fun j => Signal.map φ (z j)) := by
  simp only [map, addTaps]
  congr 1
  funext i
  cases i <;> rfl
lemma powers_addTaps (e : T.I →₀ ℕ) (n : J →₀ ℕ) :
    (T.addTaps a z).powers (e.sumElim n) =
      T.powers e * n.prod (fun j k => z j ^ k) :=
  Finsupp.prod_sumElim ..
lemma score_addTaps (t : ℝ) (d : Deg X T.I) (n : J →₀ ℕ) :
    (T.addTaps a z).score t (splitTaps.symm (d, n)) =
      T.score t d + n.sum (fun j k => k * (a j).b) / t := by
  change
    ((d.2.sumElim n).sum (fun i k => (k : ℝ) * (Sum.elim T.loc a i).b) -
      d.1.sum (fun x k => (k : ℝ) * (T.row x).b)) / t = _
  rw [Finsupp.sum_sumElim, add_sub_right_comm, add_div]
  rfl
end
section
variable (a : Pair) (z : Signal R L X)
lemma map_addTap (φ : R →+* S) :
    (T.addTap a z).map φ = (T.map φ).addTap a (Signal.map φ z) :=
  T.map_addTaps _ _ φ
lemma powers_addTap (e : T.I →₀ ℕ) (n : ℕ) :
    (T.addTap a z).powers (e.sumElim (Finsupp.single () n)) =
      T.powers e * z ^ n := by
  unfold addTap
  rw [powers_addTaps, Finsupp.prod_single_index (by simp)]
lemma score_addTap (t : ℝ) (d : Deg X T.I) (n : ℕ) :
    (T.addTap a z).score t (splitTap.symm (d, n)) =
      T.score t d + n * a.b / t := by
  refine (T.score_addTaps (fun _ => a) (fun _ => z) t d (Finsupp.single () n)).trans ?_
  rw [Finsupp.sum_single_index (by simp)]
end
lemma score_addRows {Y : Type} (r : Y → Pair) (t : ℝ) (d : Deg X T.I) (n : Y →₀ ℕ) :
    (T.addRows r).score t (splitRows.symm (d, n)) =
      T.score t d - n.sum (fun y k => k * (r y).b) / t := by
  change
    (d.2.sum (fun i k => (k : ℝ) * (T.loc i).b) -
      (d.1.sumElim n).sum (fun x k => (k : ℝ) * (Sum.elim T.row r x).b)) / t = _
  rw [Finsupp.sum_sumElim, sub_add_eq_sub_sub, sub_div]
  rfl
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {R K L α : Type} [CommRing R] [Field K] [Finite α]
abbrev View.maskBose (V : View Plane L) (M : α → Mask) (x : α → L → R) :=
  (Bose.empty R V).masks M (fun i => Signal.C (x i))
def Pricing.maskPrice [Finite L] (P : Pricing R K) (t : ℝ) (V : View Plane L)
    (M : α → Mask) (x : α → L → R) : ℝ :=
  ((Bose.empty R V).normPress P t M (fun i => Signal.C (x i))).toReal
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Read ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {R L α : Type} [CommRing R] [Finite α]
variable (V : View Plane L) (M : α → Mask) (x : α → L → R)
lemma applied_maskBose (i : α) :
    (M i).Applied (V.maskBose M x) (fun y => Sum.inr ⟨i, y⟩) (Signal.C (x i)) := by
  simpa only [Signal.rename_C] using
    (Bose.empty R V).applied_masks M (fun j => Signal.C (x j)) i
lemma read_maskBose (i : α) :
    (V.maskBose M x).Read (Signal.C (x i)) (M i).profile :=
  (V.applied_maskBose M x i).read
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Change ===
section
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R S L L' X α : Type} [CommRing R] [CommRing S]
namespace Mask
variable (M : Mask) (j : M.Y → X) (z : Signal R L X)
lemma map_tapSig (φ : R →+* S) (i : M.Tap) :
    Signal.map φ (M.tapSig j z i) = M.tapSig j (Signal.map φ z) i := by
  cases i <;> simp [tapSig]
lemma comap_tapSig (f : L' → L) (i : M.Tap) :
    Signal.comap f (M.tapSig j z i) = M.tapSig j (Signal.comap f z) i := by
  cases i <;> simp [tapSig]
end Mask
variable [Finite α]
namespace Bose
variable (T : Bose R L X) (M : α → Mask) (z : α → Signal R L X)
lemma map_masks (φ : R →+* S) :
    (T.masks M z).map φ = (T.map φ).masks M (fun i => Signal.map φ (z i)) := by
  dsimp [map, masks, addTaps, addRows]
  congr 1
  funext i
  cases i <;> simp [Mask.map_tapSig, Signal.map_rename]
lemma comap_masks (f : L' → L) :
    (T.masks M z).comap f = (T.comap f).masks M (fun i => Signal.comap f (z i)) := by
  dsimp [comap, masks, addTaps, addRows]
  congr 1
  funext i
  cases i <;> simp [Mask.comap_tapSig, Signal.comap_rename]
end Bose
namespace View
variable (V : View Plane L) (M : α → Mask) (x : α → L → R)
lemma map_maskBose (φ : R →+* S) :
    (V.maskBose M x).map φ = V.maskBose M (fun i => φ ∘ x i) := by
  have : (Bose.empty R V).map φ = Bose.empty S V := by
    dsimp [Bose.empty, Bose.map]
    congr 1
    exact Subsingleton.elim _ _
  simp [maskBose, Bose.map_masks, this]
lemma comap_maskBose (f : L' → L) :
    (V.maskBose M x).comap f = (V.comap f).maskBose M (fun i => x i ∘ f) := by
  have : (Bose.empty R V).comap f = Bose.empty R (V.comap f) := by
    dsimp [Bose.empty, Bose.comap]
    congr 1
    exact Subsingleton.elim _ _
  simp [maskBose, Bose.comap_masks, this]
end View
namespace Pricing
variable {K : Type} [Field K] [Finite L]
lemma maskPrice_eq (P : Pricing R K) (t : ℝ)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) :
    P.maskPrice t V M x =
      ((V.maskBose M x).press P t - (∑ᶠ i, (M i).dummy t : ℝ)).toReal := by
  simp [maskPrice, Bose.normPress, View.maskBose]
lemma maskPrice_comap [Bose.Law] [Finite L']
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) (e : L' ≃ L) :
    P.maskPrice t (V.comap e) M (fun i => x i ∘ e) = P.maskPrice t V M x := by
  have h := (Bose.Law.at_scale P ht).press_comap (V.maskBose M x) e 1
  rw [map_one] at h
  rw [maskPrice_eq, maskPrice_eq, ← View.comap_maskBose, h]
lemma maskPrice_map (P : Pricing S K) (t : ℝ)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) (φ : R →+* S) :
    P.maskPrice t V M (fun i => φ ∘ x i) = (P.comp φ).maskPrice t V M x := by
  rw [maskPrice_eq, maskPrice_eq, ← View.map_maskBose, Bose.press_map]
end Pricing
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Yoneda ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt
variable {R K L X Y : Type} [CommRing R] [Field K] [Finite L] [Finite X] [Finite Y]
  {P : Pricing R K} {t : ℝ} (law : LawAt P t)
  {T : Bose R L X} {U : Bose R L Y}
include law
lemma press_yoneda {w : BoseWeight K L X} {v : BoseWeight K L Y}
    (e : X ≃ Y) (hw : BoseWeight.rename e w = v)
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : Y → Z), Function.Injective f →
      (T.Embeds V (f ∘ e) ↔ U.Embeds V f)) :
    T.press P t w = U.press P t v := by
  subst v
  apply le_antisymm
  · exact law.press_mono ((h U id Function.injective_id).mpr (.refl _)) w
  · have ht : U.Embeds T e.symm := (h T e.symm e.symm.injective).mp (by
      simpa using Embeds.refl T)
    simpa [BoseWeight.rename_rename] using law.press_mono ht (BoseWeight.rename e w)
lemma press_yoneda_id {w : BoseWeight K L X} {T' : Bose R L X}
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : X → Z), Function.Injective f →
      (T.Embeds V f ↔ T'.Embeds V f)) :
    T.press P t w = T'.press P t w :=
  law.press_yoneda (.refl X) (BoseWeight.rename_id w) h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Reindex ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
private def sigmaOption {α : Type} (γ : Option α → Type) :
    (Σ i, γ i) ≃ γ none ⊕ (Σ i, γ (some i)) where
  toFun
    | ⟨none, x⟩ => Sum.inl x
    | ⟨some i, x⟩ => Sum.inr ⟨i, x⟩
  invFun := Sum.elim (Sigma.mk none) (fun p => ⟨some p.1, p.2⟩)
  left_inv := by rintro ⟨(_|_), _⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl
def swapRight (X Y Z : Type) : (X ⊕ Y) ⊕ Z ≃ (X ⊕ Z) ⊕ Y :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (.refl X) (.sumComm Y Z)).trans
    (.symm (.sumAssoc _ _ _)))
private lemma sub_sum (a : EReal) (b c : ℝ) : a - (↑(b + c) : EReal) = a - c - b := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, neg_add_rev, EReal.coe_add, ← add_assoc]
  rfl
section
variable {R K L X α β : Type} [CommRing R] [Field K]
  [Finite L] [Finite X] [Finite α] [Finite β]
  [Law] (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
include ht
lemma press_masks_empty [IsEmpty α] (M : α → Mask) (x : α → Signal R L X) :
    (T.masks M x).press P t (BoseWeight.rename Sum.inl w) = T.press P t w := by
  let e := Equiv.sumEmpty X (Σ i, (M i).Y)
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename]
    exact BoseWeight.rename_id w
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective)]
    exact ⟨And.left, fun h => ⟨h, isEmptyElim⟩⟩
lemma normPress_empty [IsEmpty α] (M : α → Mask) (x : α → Signal R L X) :
    T.normPress P t M x w = T.press P t w := by
  rw [normPress, finsum_of_isEmpty, EReal.coe_zero, sub_zero, press_masks_empty _ _ ht]
lemma normPress_equiv (e : α ≃ β)
    {M : α → Mask} {x : α → Signal R L X} {N : β → Mask} {y : β → Signal R L X}
    (hM : ∀ i, M i = N (e i)) (hx : ∀ i, x i = y (e i)) :
    T.normPress P t M x w = T.normPress P t N y w := by
  obtain rfl : M = (fun i => N (e i)) := funext hM
  obtain rfl : x = y ∘ e := funext hx
  unfold normPress
  congr 1
  · let d := Equiv.sumCongr (.refl X) (Equiv.sigmaCongrLeft (β := fun i => (N i).Y) e)
    apply (Law.at_scale P ht).press_yoneda d
    · rw [BoseWeight.rename_rename]; rfl
    · intro Z _ V f hf
      rw [masks_embeds_iff (hf.comp d.injective), masks_embeds_iff hf]
      rw [e.surjective.forall]
      rfl
  · exact congrArg _ (finsum_comp_equiv e (f := fun i => (N i).dummy t))
lemma normPress_option (M : Option α → Mask) (x : Option α → Signal R L X) :
    T.normPress P t M x w =
      (T.mask (M none) (x none)).normPress P t
        (fun i => M (some i)) (fun i => Signal.rename Sum.inl (x (some i)))
        (BoseWeight.rename Sum.inl w) -
      (↑((M none).dummy t) : EReal) := by
  let := Fintype.ofFinite α
  rw [normPress_eq, Fintype.sum_option, sub_sum, normPress_eq]
  congr 2
  let e := (Equiv.sumCongr (.refl X) (sigmaOption (fun i => (M i).Y))).trans
    (.symm (.sumAssoc _ _ _))
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename, BoseWeight.rename_rename]; rfl
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective), masks_embeds_iff hf,
      mask_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Option.forall, Signal.rename_rename, and_assoc]
    rfl
lemma normPress_split (M : α → Mask) (x : α → Signal R L X) (i : α) :
    T.normPress P t M x w =
      (T.mask (M i) (x i)).normPress P t
        (fun j : {j // j ≠ i} => M j) (fun j => Signal.rename Sum.inl (x j))
        (BoseWeight.rename Sum.inl w) -
      (↑((M i).dummy t) : EReal) := by
  classical
  let e := Equiv.optionSubtypeNe i
  rw [← T.normPress_equiv P ht w e (M := M ∘ e) (x := x ∘ e) (fun _ => rfl) (fun _ => rfl)]
  exact T.normPress_option P ht w (M ∘ e) (x ∘ e)
lemma press_masks_masks_comm
    (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X) :
    ((T.masks M x).masks N (fun j => Signal.rename Sum.inl (y j))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
      ((T.masks N y).masks M (fun i => Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  let e := swapRight X (Σ i, (M i).Y) (Σ j, (N j).Y)
  apply (Law.at_scale P ht).press_yoneda e
  · simp only [BoseWeight.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [masks_embeds_iff h, masks_embeds_iff (h.comp Sum.inl_injective),
      masks_embeds_iff hf, masks_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, and_assoc]
    exact and_congr_right' and_comm
lemma press_masks_mask_comm
    (M : α → Mask) (x : α → Signal R L X) (N : Mask) (y : Signal R L X) :
    ((T.masks M x).mask N (Signal.rename Sum.inl y)).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
      ((T.mask N y).masks M (fun i => Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  let e := swapRight X (Σ i, (M i).Y) N.Y
  apply (Law.at_scale P ht).press_yoneda e
  · simp only [BoseWeight.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [mask_embeds_iff h, masks_embeds_iff (h.comp Sum.inl_injective),
      masks_embeds_iff hf, mask_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, and_assoc]
    exact and_congr_right' and_comm
lemma press_masks_split (M : α → Mask) (x : α → Signal R L X) (i : α) :
    (T.masks M x).press P t (BoseWeight.rename Sum.inl w) =
      ((T.masks (fun j : {j // j ≠ i} => M j) (fun j => x j)).mask (M i)
        (Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  classical
  let := Fintype.ofFinite α
  rw [press_masks_mask_comm _ _ ht]
  have h := T.normPress_split P ht w M x i
  rw [normPress_eq, normPress_eq, ← sub_sum,
    ← Fintype.sum_eq_add_sum_subtype_ne (fun j => (M j).dummy t) i] at h
  simpa only [EReal.sub_add_cancel] using
    congrArg (· + (↑(∑ j, (M j).dummy t) : EReal)) h
lemma normPress_sum
    (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X) :
    T.normPress P t (Sum.elim M N) (Sum.elim x y) w =
      (T.masks M x).normPress P t N (fun j => Signal.rename Sum.inl (y j))
        (BoseWeight.rename Sum.inl w) -
      (↑(∑ᶠ i, (M i).dummy t) : EReal) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [normPress_eq, Fintype.sum_sum_type, sub_sum, normPress_eq, finsum_eq_sum_of_fintype]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 2
  let e : X ⊕ (Σ k, (Sum.elim M N k).Y) ≃ (X ⊕ (Σ i, (M i).Y)) ⊕ (Σ j, (N j).Y) :=
    (Equiv.sumCongr (.refl X) (Equiv.sumSigmaDistrib (fun k => (Sum.elim M N k).Y))).trans
      (.symm (.sumAssoc _ _ _))
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename, BoseWeight.rename_rename]; rfl
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective), masks_embeds_iff hf,
      masks_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Sum.forall, Signal.rename_rename, and_assoc]
    rfl
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.PathPressure ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Path
private def Gap (d ε : ℝ) (a b : EReal) : Prop :=
  a + ↑d ≤ b ∧ b ≤ a + ↑d + ↑ε
private lemma Gap.refl {ε : ℝ} (h : 0 ≤ ε) (a : EReal) : Gap 0 ε a a := by
  rw [Gap, EReal.coe_zero, add_zero]
  exact ⟨le_rfl, le_add_of_nonneg_right (by exact_mod_cast h)⟩
private lemma Gap.trans {d ε d' ε' : ℝ} {a b c : EReal}
    (h : Gap d ε a b) (h' : Gap d' ε' b c) :
    Gap (d + d') (ε + ε') a c := by
  rw [Gap, EReal.coe_add, EReal.coe_add, ← add_assoc]
  refine ⟨(add_le_add_left h.1 _).trans h'.1, h'.2.trans ?_⟩
  exact (add_le_add_left (add_le_add_left h.2 _) _).trans_eq (by ac_rfl)
private lemma Gap.sub {d ε : ℝ} {a b : EReal}
    (h : Gap d ε a b) (c : EReal) :
    Gap d ε (a - c) (b - c) := by
  rw [Gap, sub_eq_add_neg, sub_eq_add_neg, add_right_comm a, add_right_comm (a + _)]
  exact ⟨add_le_add_left h.1 _, add_le_add_left h.2 _⟩
private lemma Gap.compare {d ε : ℝ} {a b a' b' C : EReal}
    (h : Gap d ε a b) (h' : Gap d ε a' b') (hb : b ≤ b' + C) :
    a ≤ a' + (↑ε + C) := by
  have : a + (d : EReal) ≤ a' + (↑ε + C) + (d : EReal) :=
    h.1.trans (hb.trans ((add_le_add_left h'.2 _).trans_eq (by ac_rfl)))
  simpa only [EReal.add_sub_cancel_right] using EReal.sub_le_of_le_add this
variable {R L X Y : Type} [CommRing R] [Finite L]
variable {K : Type} [Field K]
private lemma mask_bound [Mask.Law] [Finite X] (T : Bose R L X) (P : Pricing R K)
    {t : ℝ} (ht : 0 < t) (M : Mask) {z : Signal R L X} {g : PL} {ε : ℝ}
    (hr : T.Read z g) (h : M.profile 0 < g 0)
    (bound : ∫ x, (M.profile x - g x)⁺ ∂bose t ≤ ε) :
    Gap (M.dummy t) ε (T.press P t) ((T.mask M z).press P t) := by
  have lo := Mask.Law.lower T P ht 1 M z
  have hi := Mask.Law.upper T P ht 1 M hr h
  rw [map_one] at lo hi
  exact ⟨lo, hi.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr bound) _)⟩
private lemma uniform [Mask.Law] [hx : Finite X] [hy : Finite Y]
    {t : ℝ} (ht : 0 < t) {T : Bose R L X} {U : Bose R L Y}
    {e : X → Y} {ε : ℝ} (path : T.Path U e ε) :
    ∃ d, ∀ {K : Type} [Field K] (P : Pricing R K),
      Gap d ε (T.press P t) (U.press P t) ∧
      ∀ {α : Type} [Finite α] (M : α → Mask) (x : α → Signal R L X),
        Gap d ε (T.normPress P t M x)
          (U.normPress P t M (fun i => Signal.rename e (x i))) := by
  revert hx hy
  induction path with
  | refl _ h =>
    intro _ _
    refine ⟨0, fun P => ⟨.refl h _, fun M x => ?_⟩⟩
    simp only [Signal.rename_id]
    exact .refl h _
  | @mask X T M z g ε hr h hb =>
    intro _ _
    refine ⟨M.dummy t, fun P => ⟨mask_bound T P ht M hr h (hb t ht), fun N x => ?_⟩⟩
    have hc := T.press_masks_mask_comm P ht 1 N x M z
    simp only [map_one] at hc
    simp only [normPress, map_one, ← hc]
    exact (mask_bound _ P ht M ((T.embeds_masks N x).read hr) h (hb t ht)).sub _
  | trans path _ ih ih' =>
    intro _ _
    have := path.finite
    obtain ⟨d, hd⟩ := ih
    obtain ⟨d', hd'⟩ := ih'
    refine ⟨d + d', fun P => ⟨(hd P).1.trans (hd' P).1, fun M x => ?_⟩⟩
    simp_rw [← Signal.rename_rename]
    exact ((hd P).2 M x).trans ((hd' P).2 M _)
variable [Mask.Law] [Finite X] [Finite Y] {α : Type} [Finite α]
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {ε t : ℝ}
lemma normPress_le (path : T.Path U e ε) (ht : 0 < t)
    {P : Pricing R K} {M : α → Mask} {x : α → Signal R L X} {C : EReal}
    (h : U.normPress P t M (fun i => Signal.rename e (x i)) ≤ U.press P t + C) :
    T.normPress P t M x ≤ T.press P t + (↑ε + C) := by
  obtain ⟨d, hd⟩ := uniform ht path
  exact ((hd P).2 M x).compare (hd P).1 h
lemma compare (path : T.Path U e ε) (ht : 0 < t)
    {P Q : Pricing R K} {M N : α → Mask} {x : α → Signal R L X} {C : EReal}
    (h : U.normPress P t M (fun i => Signal.rename e (x i)) ≤
      U.normPress Q t N (fun i => Signal.rename e (x i)) + C) :
    T.normPress P t M x ≤ T.normPress Q t N x + (↑ε + C) := by
  obtain ⟨d, hd⟩ := uniform ht path
  exact ((hd P).2 M x).compare ((hd Q).2 N x) h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Path
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Compare ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R K L X α β : Type} [CommRing R] [Field K]
  [Finite L] [Finite X] [Finite α] [Finite β]
  [Mask.Law] (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
  (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X)
include ht
lemma press_le_normPress : T.press P t w ≤ T.normPress P t M x w := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing X α with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ => exact le_of_eq (T.normPress_empty P ht w M x).symm
    | inr hα =>
      obtain ⟨i⟩ := hα
      rw [T.normPress_split P ht w M x i, EReal.le_sub_iff_add_le (by simp) (by simp)]
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      exact (Mask.Law.lower T P ht w _ _).trans (ih _ hlt _ _ _ _ rfl)
lemma normPress_add_le :
    T.normPress P t M x w + (↑(∑ᶠ j, (N j).dummy t) : EReal) ≤
      (T.masks N y).normPress P t M (fun i => Signal.rename Sum.inl (x i))
        (BoseWeight.rename Sum.inl w) := by
  rw [normPress, normPress, ← press_masks_masks_comm _ _ ht,
    sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]
  refine EReal.sub_le_sub ?_ le_rfl
  exact EReal.add_le_of_le_sub ((T.masks M x).press_le_normPress P ht _ N _)
lemma normPress_compare {C : EReal}
    (h : (T.masks N y).normPress P t M (fun i => Signal.rename Sum.inl (x i))
        (BoseWeight.rename Sum.inl w) ≤
      (T.masks N y).press P t (BoseWeight.rename Sum.inl w) + C) :
    T.normPress P t M x w ≤ T.normPress P t N y w + C := by
  conv_rhs => lhs; rw [normPress]
  rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg,
    EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact (T.normPress_add_le P ht w M x N y).trans h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Basic ===
section
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing
variable {R K L α : Type} [CommRing R] [Field K] [Finite L] [Nonempty L]
lemma maskPrice_empty [Bose.Law] [Finite α] [IsEmpty α]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t) (V : View Plane L)
    (M : α → Mask) (x : α → L → R) :
    P.maskPrice t V M x = P.price.center V := by
  rw [maskPrice, Bose.normPress_empty _ _ ht, (Bose.Law.at_scale P ht).press_empty,
    EReal.toReal_coe]
variable [Mask.Law] (P : Pricing R K) {t : ℝ} (ht : 0 < t)
  (V : View Plane L) {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)
include ht
private lemma lower [Finite α] (M : α → Mask) (x : α → L → R) :
    ↑(P.price.center V) ≤ (Bose.empty R V).normPress P t M (fun i => Signal.C (x i)) := by
  rw [← (Bose.Law.at_scale P ht).press_empty]
  exact Bose.press_le_normPress _ _ ht _ _ _
include hM
private lemma finite_aux [Finite α] :
    ((Bose.empty R V).masks M (fun i => Signal.C (x i))).press P t
      (BoseWeight.rename Sum.inl 1) ≠ ⊤ := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ =>
      rw [Bose.press_masks_empty _ _ ht, (Bose.Law.at_scale P ht).press_empty]
      simp
    | inr hα =>
      obtain ⟨i⟩ := hα
      rw [Bose.press_masks_split _ _ ht _ _ _ i, Signal.rename_C]
      apply ne_top_of_le_ne_top _ (Mask.Law.upper _ P ht _ _ (.tap (Bose.Taps.center _))
        (by simpa using hM i))
      refine EReal.add_ne_top (EReal.add_ne_top ?_ (by simp)) (by simp)
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      exact ih _ hlt (M := fun j : {j // j ≠ i} => M j) (fun j => hM j) (fun j => x j) rfl
lemma coe_maskPrice [Finite α] :
    (↑(P.maskPrice t V M x) : EReal) =
      (Bose.empty R V).normPress P t M (fun i => Signal.C (x i)) := by
  refine EReal.coe_toReal ?_ ((EReal.bot_lt_coe _).trans_le (lower P ht V M x)).ne'
  rw [Bose.normPress, sub_eq_add_neg]
  exact EReal.add_ne_top (finite_aux P ht V hM x) (by simp)
lemma center_le_maskPrice [Finite α] :
    P.price.center V ≤ P.maskPrice t V M x := by
  rw [← EReal.coe_le_coe_iff, coe_maskPrice P ht V hM]
  exact lower P ht V M x
lemma press_maskBose [Fintype α] :
    (V.maskBose M x).press P t = (↑(P.maskPrice t V M x + ∑ i, (M i).dummy t) : EReal) := by
  rw [EReal.coe_add, coe_maskPrice P ht V hM, Bose.normPress_eq, EReal.sub_add_cancel, map_one]
variable {V}
lemma maskPrice_mono [Finite α] {W : View Plane L} (h : V.center ≤ W.center) :
    P.maskPrice t V M x ≤ P.maskPrice t W M x := by
  let := Fintype.ofFinite α
  have he : (V.maskBose M x).Embeds (W.maskBose M x) id :=
    Bose.embeds_setLabel (T := V.maskBose M x) (V := W) h
  have hh := (Bose.Law.at_scale P ht).press_mono he 1
  rwa [map_one, press_maskBose P ht V hM, press_maskBose P ht W hM,
    EReal.coe_le_coe_iff, add_le_add_iff_right] at hh
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Convex ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R K L α : Type} [CommRing R] [Field K] [Finite L]
variable [Mask.Law]
private theorem place_le [Fintype α] {X : Type} [Finite X]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (W : Bose R L X)
    (r₁ r₂ : X → Pair) (a₁ a₂ : W.I → Pair)
    {p p₁ p₂ : ℝ} {d d₁ d₂ : α → ℝ}
    (h : W.press P t = ↑(p + ∑ i, d i))
    (h₁ : (W.place r₁ a₁).press P t = ↑(p₁ + ∑ i, d₁ i))
    (h₂ : (W.place r₂ a₂).press P t = ↑(p₂ + ∑ i, d₂ i))
    (hr : ∀ i, u • r₁ i + v • r₂ i = W.row i)
    (ha : ∀ i, u • a₁ i + v • a₂ i = W.loc i)
    (hd : ∀ i, d i = u * d₁ i + v * d₂ i) :
    p ≤ u * p₁ + v * p₂ := by
  have b := (Bose.Law.at_scale P ht).press_convex W r₁ r₂ a₁ a₂ hu hv hs 1
  rw [show u • r₁ + v • r₂ = W.row from funext hr,
      show u • a₁ + v • a₂ = W.loc from funext ha,
      show W.place W.row W.loc = W from rfl, h, h₁, h₂,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at b
  simp_rw [hd] at b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at b
  linarith
variable [Nonempty L] [Finite α]
theorem Pricing.maskPrice_le_scale
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) {m : α → Mask} (hm : ∀ i, (m i).profile 0 < 0)
    (x : α → L → R)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    {b c : α → ℝ} (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (h : ∀ i, u * b i + v * c i = 1) :
    P.maskPrice t V m x ≤
      u * P.maskPrice t V (fun i ↦ (m i).scale (b i) (hb i)) x +
      v * P.maskPrice t V (fun i ↦ (m i).scale (c i) (hc i)) x := by
  cases nonempty_fintype α
  let m₁ i := (m i).scale (b i) (hb i)
  let m₂ i := (m i).scale (c i) (hc i)
  have h₁ (i) : (m₁ i).profile 0 < 0 := by
    rw [Mask.scale_profile_apply]; exact mul_neg_of_pos_of_neg (hb i) (hm i)
  have h₂ (i) : (m₂ i).profile 0 < 0 := by
    rw [Mask.scale_profile_apply]; exact mul_neg_of_pos_of_neg (hc i) (hm i)
  let W₁ := V.maskBose m₁ x
  let W₂ := V.maskBose m₂ x
  refine place_le P ht hu hv hs (V.maskBose m x) W₁.row W₂.row W₁.loc W₂.loc
    (P.press_maskBose ht V hm x)
    (P.press_maskBose ht V h₁ x)
    (P.press_maskBose ht V h₂ x) ?_ ?_ ?_
  · rintro (_ | ⟨i, y⟩)
    · contradiction
    change u • (m₁ i).row y + v • (m₂ i).row y = (m i).row y
    rw [Mask.scale_row, Mask.scale_row, smul_smul, smul_smul, ← add_smul, h, one_smul]
  · rintro (_ | ⟨i, a⟩)
    · contradiction
    change u • (m₁ i).tapLoc a + v • (m₂ i).tapLoc a = (m i).tapLoc a
    rw [Mask.scale_tapLoc, Mask.scale_tapLoc, smul_smul, smul_smul, ← add_smul, h, one_smul]
  · intro i
    simp only [m₁, m₂, Mask.dummy, Mask.scale_dummyProfile, PL.smul_apply,
      MeasureTheory.integral_const_mul]
    rw [← mul_assoc, ← mul_assoc v, ← add_mul, h, one_mul]
theorem Pricing.maskPrice_shift
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) (m : α → Mask) (x : α → L → R) :
    ConvexOn ℝ {c : α → ℝ | ∀ i, (m i).profile 0 + c i < 0}
      (fun c ↦ P.maskPrice t V (fun i ↦ (m i).shift (c i)) x) := by
  cases nonempty_fintype α
  let ms (c : α → ℝ) i := (m i).shift (c i)
  let S := {c : α → ℝ | ∀ i, (m i).profile 0 + c i < 0}
  have hneg {c} (hc : c ∈ S) (i) : (ms c i).profile 0 < 0 := by
    rw [Mask.shift_profile_apply]
    exact hc i
  have hS : Convex ℝ S := by
    intro b hb c hc u v hu hv hs i
    exact lt_sub_iff_add_lt'.mp <| (convex_Iio _)
      (lt_sub_iff_add_lt'.mpr (hb i)) (lt_sub_iff_add_lt'.mpr (hc i)) hu hv hs
  refine ⟨hS, ?_⟩
  intro b hb c hc u v hu hv hs
  let d := u • b + v • c
  let W₁ := V.maskBose (ms b) x
  let W₂ := V.maskBose (ms c) x
  have eqn (i : α) (a : Pair) :
      u • (a + ⟨0, b i⟩) + v • (a + ⟨0, c i⟩) = a + ⟨0, d i⟩ := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hs, one_smul]
    refine congrArg (a + ·) ?_
    apply Pair.ext <;> simp [d]
  refine place_le P ht hu hv hs (V.maskBose (ms d) x) W₁.row W₂.row W₁.loc W₂.loc
    (P.press_maskBose ht V (hneg (hS hb hc hu hv hs)) x)
    (P.press_maskBose ht V (hneg hb) x)
    (P.press_maskBose ht V (hneg hc) x) ?_ ?_ ?_
  · rintro (_ | ⟨i, y⟩)
    · contradiction
    exact eqn i ((m i).row y)
  · rintro (_ | ⟨i, a⟩)
    · contradiction
    change u • (ms b i).tapLoc a + v • (ms c i).tapLoc a = (ms d i).tapLoc a
    rw [Mask.shift_tapLoc, Mask.shift_tapLoc, Mask.shift_tapLoc]
    exact eqn ..
  · intro i
    simp only [ms, Mask.dummy, Mask.shift_dummyProfile]
    rw [← add_mul, hs, one_mul]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Envelope ===
section
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R K L X α β γ : Type} [CommRing R] [Field K] [Fintype γ]
private lemma charge {μ : Measure Plane} {b : γ → Plane → ℝ} {d : Plane → ℝ}
    (can : γ → Prop) (hb : ∀ j, Integrable (b j) μ) (hpos : ∀ j p, 0 ≤ b j p)
    (hd : Integrable d μ) (h : d = 0 ∨ ∃ j, can j ∧ d ≤ b j) :
    ∃ b' : γ → Plane → ℝ, (∀ j, Integrable (b' j) μ) ∧ (∀ j p, 0 ≤ b' j p) ∧
      (∀ j, b' j = b j ∨ can j ∧ b' j = b j - d) ∧
      (∫ p, d p ∂μ) + ∑ j, ∫ p, b' j p ∂μ = ∑ j, ∫ p, b j p ∂μ := by
  classical
  rcases h with rfl | ⟨j, hj, hj'⟩
  · exact ⟨b, hb, hpos, fun _ => .inl rfl, by simp⟩
  refine ⟨fun k => if k = j then b k - d else b k, ?_, ?_, ?_, ?_⟩ <;> beta_reduce
  · intro k
    split
    · exact (hb k).sub hd
    · exact hb k
  · intro k
    split
    · subst k
      exact fun p => sub_nonneg.mpr (hj' p)
    · exact hpos k
  · intro k
    split
    · subst k
      exact .inr ⟨hj, rfl⟩
    · exact .inl rfl
  · conv_lhs => rhs; rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    conv_rhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    rw [if_pos rfl, integral_sub' (hb j) hd, ← add_assoc, add_sub_cancel]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [if_neg k.prop])
private def Covered (T : Bose R L X) (M : Mask) (x : Signal R L X)
    (b : γ → Plane → ℝ) (z : γ → Signal R L X) : Prop :=
  ∃ g, T.Read x g ∧ M.profile 0 < g 0 ∧
    (M.profile ≤ g ∨ ∃ j, x = z j ∧ ∀ p, M.profile p ≤ g p + b j p)
private lemma peel [Finite α] {t : ℝ} {b : γ → Plane → ℝ} {z : γ → Signal R L X}
    {T : Bose R L X} {M : α → Mask} {x : α → Signal R L X}
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ k, T.Covered (M k) (x k) b z) (i : α) :
    ∃ (G : PL) (b' : γ → Plane → ℝ), T.Read (x i) G ∧ (M i).profile 0 < G 0 ∧
      ((∫ p, ((M i).profile p - G p)⁺ ∂bose t) + ∑ j, ∫ p, b' j p ∂bose t =
        ∑ j, ∫ p, b j p ∂bose t) ∧
      (∀ j, Integrable (b' j) (bose t)) ∧ (∀ j p, 0 ≤ b' j p) ∧
      ∀ k, (T.mask (M i) (x i)).Covered (M k) (Signal.rename Sum.inl (x k)) b'
        (fun j => Signal.rename Sum.inl (z j)) := by
  unfold Covered at *
  choose g hg hlt hcover using hr
  have : Nonempty {k // x k = x i} := ⟨⟨i, rfl⟩⟩
  let G := finSup (fun k : {k // x k = x i} => g k)
  have hG : T.Read (x i) G := .finSup fun k => by
    have hh := hg k
    rw [k.prop] at hh
    exact hh
  have hle (k) (hk : x k = x i) : g k ≤ G :=
    le_finSup (fun k : {k // x k = x i} => g k) ⟨k, hk⟩
  have hzero := (hlt i).trans_le (hle i rfl 0)
  let d := fun p => ((M i).profile p - G p)⁺
  have hc : d = 0 ∨ ∃ j, x i = z j ∧ d ≤ b j := by
    rcases hcover i with h | ⟨j, hx, h⟩
    · left
      exact funext fun p => posPart_eq_zero.mpr (sub_nonpos.mpr ((h p).trans (hle i rfl p)))
    · right
      refine ⟨j, hx, fun p => max_le (sub_le_iff_le_add'.mpr ?_) (hpos j p)⟩
      exact (h p).trans (add_le_add_left (hle i rfl p) _)
  obtain ⟨b', hb', hpos', hupd, hsum⟩ := charge (fun j => x i = z j) hb hpos
    (PL.integrable_excess hzero t) hc
  refine ⟨G, b', hG, hzero, hsum, hb', hpos', fun k => ?_⟩
  have e := T.embeds_mask (M i) (x i)
  rcases hcover k with h | ⟨j, hx, h⟩
  · exact ⟨g k, e.read (hg k), hlt k, .inl h⟩
  rcases hupd j with hb | ⟨hj, hb⟩
  · exact ⟨g k, e.read (hg k), hlt k, .inr ⟨j, congrArg _ hx, hb.symm ▸ h⟩⟩
  have hk : x k = x i := hx.trans hj.symm
  refine ⟨G ⊔ (M i).profile, ?_, ?_, .inr ⟨j, congrArg _ hx, ?_⟩⟩
  · rw [hk]
    exact .sup (e.read hG) (T.read_mask _ _)
  · exact (hlt k).trans_le ((hle k hk 0).trans (le_max_left _ _))
  · intro p
    have hd : G p + d p = max (G p) ((M i).profile p) := by
      change _ + max _ 0 = _
      rw [add_max, add_zero, add_sub_cancel, max_comm]
    rw [PL.sup_apply, hb, Pi.sub_apply, ← hd, add_assoc, add_sub_cancel]
    exact (h p).trans (add_le_add_left (hle k hk p) _)
section
variable [Finite L] [Finite X] [Finite β] [Mask.Law]
  (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
  (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X)
include ht
lemma normPress_le_base_budget [Finite α] {b : γ → Plane → ℝ} (z : γ → Signal R L X)
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ i, ∃ g, T.Read (x i) g ∧ (M i).profile 0 < g 0 ∧
      ((M i).profile ≤ g ∨ ∃ j, x i = z j ∧ ∀ p, (M i).profile p ≤ g p + b j p)) :
    T.normPress P t M x w ≤ T.press P t w + (↑(∑ j, ∫ p, b j p ∂bose t) : EReal) := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing X α b with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ =>
      rw [normPress_empty _ _ ht]
      exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (Finset.sum_nonneg
        fun j _ => integral_nonneg (hpos j)))
    | inr hα =>
      obtain ⟨i⟩ := hα
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      obtain ⟨G, b', hG, hzero, hsum, hb', hpos', hcov⟩ :=
        peel (T := T) (M := M) (x := x) (z := z) hb hpos hr i
      rw [T.normPress_split P ht w M x i]
      apply EReal.sub_le_of_le_add
      refine (ih _ hlt (T.mask (M i) (x i)) (BoseWeight.rename Sum.inl w)
        (fun j : {j // j ≠ i} => M j) (fun j => Signal.rename Sum.inl (x j))
        (fun j => Signal.rename Sum.inl (z j)) hb' hpos' (fun j => hcov j) rfl).trans ?_
      rw [← hsum, EReal.coe_add, add_right_comm _ (_ + _), ← add_assoc]
      exact add_le_add_left (Mask.Law.upper T P ht w _ hG hzero) _
lemma normPress_le_budget [Finite α] {b : γ → Plane → ℝ} (z : γ → Signal R L X)
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ i, ∃ g, (T.masks N y).Read (Signal.rename Sum.inl (x i)) g ∧
      (M i).profile 0 < g 0 ∧
      ((M i).profile ≤ g ∨ ∃ j, x i = z j ∧ ∀ p, (M i).profile p ≤ g p + b j p)) :
    T.normPress P t M x w ≤
      T.normPress P t N y w + (↑(∑ j, ∫ p, b j p ∂bose t) : EReal) := by
  apply T.normPress_compare P ht
  apply normPress_le_base_budget _ _ ht _ _ _ (fun j => Signal.rename Sum.inl (z j)) hb hpos
  intro i
  obtain ⟨g, hg, h0, h⟩ := hr i
  refine ⟨g, hg, h0, h.imp_right ?_⟩
  rintro ⟨j, hj, hj'⟩
  exact ⟨j, congrArg _ hj, hj'⟩
lemma normPress_le_base_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, T.Read (x i) (g i)) (hg : ∀ i, (M i).profile 0 < g i 0) :
    T.normPress P t M x w ≤ T.press P t w +
      (↑(∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t) : EReal) := by
  refine T.normPress_le_base_budget P ht w M x x (fun i => PL.integrable_excess (hg i) t)
    (fun _ _ => posPart_nonneg _) ?_
  exact fun i => ⟨g i, hr i, hg i, .inr ⟨i, rfl, fun _ => sub_le_iff_le_add'.mp (le_max_left ..)⟩⟩
lemma normPress_le_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, (T.masks N y).Read (Signal.rename Sum.inl (x i)) (g i))
    (hg : ∀ i, (M i).profile 0 < g i 0) :
    T.normPress P t M x w ≤ T.normPress P t N y w +
      (↑(∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t) : EReal) :=
  T.normPress_compare P ht w M x N y (normPress_le_base_sum _ _ ht _ _ _ hr hg)
lemma normPress_le_base_of_read [Finite α]
    (hr : ∀ i, ∃ g, T.Read (x i) g ∧ (M i).profile 0 < g 0 ∧ (M i).profile ≤ g) :
    T.normPress P t M x w ≤ T.press P t w := by
  have h := T.normPress_le_base_budget P ht w M x (b := Empty.elim)
    Empty.elim isEmptyElim isEmptyElim
  rw [Fintype.sum_empty, EReal.coe_zero, add_zero] at h
  apply h
  intro i
  obtain ⟨g, hg, h0, hi⟩ := hr i
  exact ⟨g, hg, h0, .inl hi⟩
lemma normPress_le_of_read [Finite α]
    (hr : ∀ i, ∃ g, (T.masks N y).Read (Signal.rename Sum.inl (x i)) g ∧
      (M i).profile 0 < g 0 ∧ (M i).profile ≤ g) :
    T.normPress P t M x w ≤ T.normPress P t N y w := by
  rw [← add_zero (T.normPress P t N y w)]
  apply T.normPress_compare P ht
  rw [add_zero]
  exact normPress_le_base_of_read _ _ ht _ _ _ hr
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Rate ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K L X I : Type} [Field K] [Finite L] [Finite X] [Finite I]
    {v : AbsoluteValue K ℝ} {n : ℕ} {d : Deg X I}
section
variable (a : Graded K L X I) (p : PlanePrice v)
theorem cost_eq_bot :
    a.cost p n d = ⊥ ↔ a.sector n d = 0 :=
  p.cost_eq_bot_of_separates (a.sectorView_separates ..)
theorem cost_eq (hn : 0 < n) (h : a.sector n d ≠ 0) :
    a.cost p n d = ↑(n * a.rate p n d - a.score d) := by
  unfold rate
  rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel_right]
  cases hc : a.cost p n d with
  | bot => exact (h ((a.cost_eq_bot p).mp hc)).elim
  | coe => rfl
theorem cost_lower_iff (hn : 0 < n) (x : ℝ) :
    ↑(n * x - a.score d) ≤ a.cost p n d ↔ a.sector n d ≠ 0 ∧ x ≤ a.rate p n d := by
  by_cases h : a.sector n d = 0
  · simp [(a.cost_eq_bot p).mpr h, h]
  · rw [a.cost_eq p hn h, WithBot.coe_le_coe, sub_le_sub_iff_right,
      mul_le_mul_iff_right₀ (by positivity), and_iff_right h]
theorem le_pressure (hn : 0 < n) {x : ℝ}
    (h : ↑(n * x - a.score d) ≤ a.cost p n d) : (x : EReal) ≤ a.pressure p := by
  obtain ⟨hs, hr⟩ := (a.cost_lower_iff p hn x).mp h
  exact (EReal.coe_le_coe hr).trans (a.rate_le_pressure p hn hs)
end
variable {K' L' : Type} [Field K'] [Finite L']
    {a : Graded K L X I} {b : Graded K' L' X I}
    {p : PlanePrice v} {v' : AbsoluteValue K' ℝ} {q : PlanePrice v'} {β : ℝ}
theorem pressure_add_le (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d + ↑(n * β) ≤ b.cost q n d) :
    a.pressure p + β ≤ b.pressure q := by
  apply EReal.add_le_of_forall_lt
  intro x hx y hy
  obtain ⟨n, hn, d, hne, hr⟩ := (a.lt_pressure_iff).mp hx
  refine (add_le_add hr.le hy.le).trans ?_
  rw [← EReal.coe_add]
  apply b.le_pressure q hn (d := d)
  refine le_trans ?_ (h n hn d)
  rw [a.cost_eq p hn hne, hs, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_of_eq (by ring)
theorem pressure_le_add (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d ≤ b.cost q n d + ↑(n * β)) :
    a.pressure p ≤ b.pressure q + β := by
  rw [← EReal.sub_le_iff_le_add (by simp) (by simp), sub_eq_add_neg, ← EReal.coe_neg]
  refine pressure_add_le hs fun n hn d => le_trans (add_le_add_left (h n hn d) _) ?_
  rw [add_assoc, ← WithBot.coe_add, ← mul_add, add_neg_cancel, mul_zero,
    WithBot.coe_zero, add_zero]
theorem pressure_le_of_cost_le (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d ≤ b.cost q n d) :
    a.pressure p ≤ b.pressure q := by
  rw [← add_zero (a.pressure p), ← EReal.coe_zero]
  exact pressure_add_le hs (by simpa using h)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.Extraction ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor Finset Graded
private lemma vander (k : Type) [Field k] [Finite k] [DecidableEq k] :
    ∃ L : k → ℕ → k, (∀ j n, L j n ≠ 0 → n < Nat.card k) ∧
      ∀ j x, (∑ n ∈ range (Nat.card k), L j n * x ^ n) = if x = j then 1 else 0 := by
  let := Fintype.ofFinite k
  let p (j : k) := Lagrange.basis univ id j
  have hb (j : k) : (p j).natDegree < Nat.card k := by
    unfold p
    rw [Lagrange.natDegree_basis Function.injective_id.injOn (mem_univ j), card_univ,
      Nat.card_eq_fintype_card]
    exact Nat.sub_lt Fintype.card_pos Nat.zero_lt_one
  refine ⟨fun j => (p j).coeff, fun j n h =>
    (Polynomial.le_natDegree_of_ne_zero h).trans_lt (hb j), ?_⟩
  intro j x
  rw [← Polynomial.eval_eq_sum_range' (hb j)]
  split
  · subst x
    exact Lagrange.eval_basis_self Function.injective_id.injOn (mem_univ j)
  · exact Lagrange.eval_basis_of_ne (v := id) (Ne.symm ‹_›) (mem_univ x)
private lemma extract_graded [Graded.Law] {k : Type} [Field k] [Finite k]
    {K : Type} [Field K] (P : Pricing k K)
    {L X I Y J : Type} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
    (a : Graded K L X I) (b : Graded K L Y J)
    (z : L → k) (v : Plane)
    (r : Deg X I ≃ Deg Y J × ℕ)
    (hl : b.label = a.label ⊔ View.copy v z)
    (hd : (b.degreeView.prod (View.atom v ℕ)).comap r ≤ a.degreeView)
    (hc : ∀ l d, a.coeff l d = b.coeff l (r d).1 * P.map (z l) ^ (r d).2)
    {η : ℝ} (hs : ∀ d, (r d).2 < Nat.card k → b.score (r d).1 ≤ a.score d + η) :
    b.pressure P.price ≤ a.pressure P.price + η := by
  classical
  obtain ⟨w, hw, hw_eval⟩ := vander k
  let U (d : Deg X I) e j := if (r d).1 = e then w j (r d).2 else 0
  have hn (d e j) (h0 : P.map (U d e j) ≠ 0) : (r d).1 = e ∧ (r d).2 < Nat.card k := by
    have h : U d e j ≠ 0 := by intro hh; apply h0; rw [hh, map_zero]
    rcases eq_or_ne (r d).1 e with h' | h'
    · dsimp only [U] at h
      rw [if_pos h'] at h
      exact ⟨h', hw _ _ h⟩
    · exact (h (if_neg h')).elim
  let ext (e : Deg Y J) (n : ℕ) := r.symm (e, n)
  have hinj (e) : Function.Injective (ext e) :=
    fun _ _ h => congrArg Prod.snd (r.symm.injective h)
  have hf (l e j) :
      Function.support (fun d => a.coeff l d * P.map (U d e j)) ⊆
        (range (Nat.card k)).image (ext e) := by
    intro d h
    obtain ⟨rfl, hlt⟩ := hn d e j (right_ne_zero_of_mul h)
    exact mem_image.mpr ⟨_, mem_range.mpr hlt, r.symm_apply_apply d⟩
  refine (Graded.Law.press P.price).kernel_copy a b P.map P.integral
    id a.label.center (fun _ _ _ h => h) v z ?_ (fun _ => U) ?_
    (fun l e j => (finite_toSet _).subset (hf l e j)) ?_ ?_
  · rw [hl]
    intro _ _ _ h
    exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
  ·
    let W := a.label.center.prod
      (a.degreeView.prod (b.degreeView.prod (View.atom v k)))
    have hp : W.Pure (fun x => if (r x.2.1).1 = x.2.2.1 then (1 : k) else 0) :=
      View.pure_eq b.degreeView_separates
        (fun _ _ _ h => (hd h.2.1).1) (fun _ _ _ h => h.2.2.1)
    have hh : W.Has v (fun x => w x.2.2.2 (r x.2.1).2) :=
      fun _ _ h => congrArg₂ w (h.2.2.2 rfl) ((hd h.2.1).2 rfl)
    refine (hp.mul hh.pure).congr fun x => ?_
    simp only [U, ite_mul, one_mul, zero_mul]
  · intro l e j
    symm
    rw [finsum_eq_single _ (⟨l, rfl⟩ : {l' // id l' = l})
      (fun x hx => (hx (Subtype.ext x.property)).elim)]
    calc
      ∑ᶠ d, a.coeff l d * P.map (U d e j)
          = b.coeff l e * P.map (∑ n ∈ range (Nat.card k), w j n * z l ^ n) := by
        rw [finsum_eq_sum_of_support_subset _ (hf l e j), sum_image (hinj e).injOn,
          map_sum, mul_sum]
        refine sum_congr rfl fun n _ => ?_
        have he : r (ext e n) = (e, n) := r.apply_symm_apply _
        dsimp only [U]
        rw [hc, he, if_pos rfl, mul_assoc, map_mul, map_pow,
          mul_comm _ (P.map (w j n))]
      _ = _ := by rw [hw_eval]; split <;> simp
  · intro l d e j h
    obtain ⟨rfl, hlt⟩ := hn d e j (right_ne_zero_of_mul h)
    exact hs d hlt
variable {k K L X : Type} [Field K]
private lemma coeff_addTap_C (T : Bose K L X) (a : Pair) (z : L → K)
    (t : ℝ) (w : BoseWeight K L X)
    (l : L) (d : Deg X T.I) (n : ℕ) :
    ((T.addTap a (Signal.C z)).graded t w).coeff l (splitTap.symm (d, n)) =
      (T.graded t w).coeff l d * z l ^ n := by
  change MvPowerSeries.coeff d.1
      (w l * (↑((T.addTap a (Signal.C z)).powers
        (d.2.sumElim (Finsupp.single () n)) l) : MvPowerSeries X K)) = _
  rw [powers_addTap, Pi.mul_apply, Pi.pow_apply, Signal.C_apply, ← map_pow,
    MvPolynomial.coe_mul, MvPolynomial.coe_C, ← mul_assoc, MvPowerSeries.coeff_mul_C]
  rfl
variable [Graded.Law] [Field k] [Finite k] [Finite L] [Finite X]
lemma press_copy_le_tap (T : Bose k L X) (P : Pricing k K)
    {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
    (z : L → k) (v : Plane) {A : ℝ} (hA : 0 ≤ A) :
    (T.setLabel (T.label ⊔ View.copy v z)).press P t w ≤
      (T.addTap ⟨v, -A⟩ (Signal.C z)).press P t w +
        (A * Nat.card k / t : ℝ) := by
  let pressure (U : Bose K L X) := (U.graded t w).pressure P.price
  change pressure ((T.setLabel (T.label ⊔ View.copy v z)).map P.map) ≤
    pressure ((T.addTap ⟨v, -A⟩ (Signal.C z)).map P.map) + _
  rw [map_addTap, Signal.map_C]
  let r : Deg X (T.I ⊕ Unit) ≃ Deg X T.I × ℕ := splitTap.toEquiv
  refine extract_graded P _ _ z v r rfl ?_ ?_ ?_
  · intro s _ _ h
    exact ⟨⟨h.1, fun i => h.2 (.inl i)⟩, h.2 (.inr ())⟩
  · intro l d
    obtain ⟨⟨e, n⟩, rfl⟩ := r.symm.surjective d
    rw [Equiv.apply_symm_apply]
    exact coeff_addTap_C (T.map P.map) _ _ _ _ _ e n
  · intro d
    obtain ⟨⟨e, n⟩, rfl⟩ := r.symm.surjective d
    rw [Equiv.apply_symm_apply]
    intro hn
    change (T.map P.map).score t e ≤
      ((T.map P.map).addTap ⟨v, -A⟩ (Signal.C (P.map ∘ z))).score t
        (splitTap.symm (e, n)) + _
    erw [score_addTap, add_assoc, le_add_iff_nonneg_right]
    change 0 ≤ n * -A / t + _
    rw [mul_neg, neg_div, add_comm, ← sub_eq_add_neg, sub_nonneg, mul_comm (n : ℝ)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.le) hA) ht.le
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.Propagation ===
section
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
private lemma FrobCover.tendsto_deficit {q : ℕ} {f : Plane → ℝ} {v : Plane} {A : ℝ}
    (h : FrobCover q f v A) (hq : 0 < q) (hA : 0 ≤ A)
    (a : Pair) (ha : ∀ P, a P = ⟪v, P⟫_ℝ - A)
    {μ : Measure Plane} (hi : Integrable (fun P => (a P)⁺) μ)
    (g : ℕ → PL)
    (hg0 : ∀ n P, 0 ≤ g n P)
    (hg : ∀ n i : ℕ, i ≤ n → ∀ P, (q : ℝ) ^ i * f (((q : ℝ) ^ i)⁻¹ • P) ≤ g n P) :
    Tendsto (fun n => ∫ P, (a P - g n P)⁺ ∂μ) atTop (𝓝 0) := by
  conv_rhs => rw [← integral_zero Plane ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
  · exact fun n => ((a.pl.continuous.sub
      (g n).continuous).max continuous_const).aestronglyMeasurable
  · refine fun n => Eventually.of_forall fun P => ?_
    rw [Real.norm_of_nonneg (posPart_nonneg _)]
    exact max_le_max_right _ (sub_le_self _ (hg0 n P))
  · refine Eventually.of_forall fun P => tendsto_const_nhds.congr' ?_
    simp only [ha]
    rcases le_or_gt ⟪v, P⟫_ℝ A with hP | hP
    · exact Eventually.of_forall fun n =>
        (posPart_eq_zero.mpr (sub_nonpos.mpr ((sub_nonpos.mpr hP).trans (hg0 n P)))).symm
    obtain ⟨i, hip⟩ := h P hP
    rw [real_inner_smul_right, inv_mul_le_iff₀ (by positivity)] at hip
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (posPart_eq_zero.mpr (sub_nonpos.mpr
      ((sub_le_self _ hA).trans (hip.trans (hg n i hn P))))).symm
private lemma of_deficits {x y : EReal} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ n, x ≤ y + d n) : x ≤ y := by
  have ht : Tendsto (fun n => y + d n) atTop (𝓝 (y + (0 : ℝ))) :=
    (EReal.continuousAt_add (p := (y, (0 : ℝ))) (by simp) (by simp)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr hd))
  simpa using ge_of_tendsto' ht h
namespace Bose
variable [Mask.Law] {q : ℕ} [Fact q.Prime] {K L X : Type}
    [Field K] [Finite L] [Finite X]
theorem press_frob (T : Bose (ZMod q) L X) (P : Pricing (ZMod q) K)
    {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
    {z : L → ZMod q} {f : PL} (hz : T.Read (Signal.C z) f)
    {A : ℝ} (hA : 0 < A) {v : Plane} (h : FrobCover q f v A) :
    (T.setLabel (T.label ⊔ View.copy v z)).press P t w ≤
      T.press P t w + (A * q / t : ℝ) := by
  have hcopy := T.press_copy_le_tap P ht w z v hA.le
  rw [Nat.card_eq_fintype_card, ZMod.card] at hcopy
  refine hcopy.trans (add_le_add_left ?_ _)
  let G (i : ℕ) := f.rescale (((q : ℝ) ^ i)⁻¹)
  let g (n : ℕ) := 0 ⊔ finSup (fun i : Fin (n + 1) => G i)
  have h0 (n P') : 0 ≤ g n P' := le_max_left ..
  have hr (n) : T.Read (Signal.C z) (g n) := by
    refine .sup ?_ (.finSup fun i => ?_)
    · simpa only [Pair.pl_zero] using Read.tap (Taps.center (T := T) z)
    · have hzpow : z ^ q ^ (i : ℕ) = z := funext fun l => ZMod.pow_card_pow (z l)
      have hz' := hz.frob q i
      rwa [← map_pow, hzpow] at hz'
  let a : Pair := ⟨v, -A⟩
  have ha : a.b < 0 := neg_neg_of_pos hA
  refine of_deficits
    (h.tendsto_deficit (μ := bose t) (Fact.out : q.Prime).pos hA.le
      a (by intro X'; simp only [a, Pair.apply_def, sub_eq_add_neg])
      (integrable_pair_bose t ha) g h0 ?_)
    (fun n => Mask.Law.tap T P ht w a (hr n) (ha.trans_le (h0 n 0)))
  intro n i hi X'
  have hle : G i ≤ g n :=
    le_sup_of_le_right (le_finSup (fun j : Fin (n + 1) => G j) ⟨i, Nat.lt_succ_of_le hi⟩)
  simpa only [G, PL.rescale_apply, div_eq_inv_mul, inv_inv] using hle X'
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.MaskPrice ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable [Mask.Law] {q : ℕ} [Fact q.Prime]
    {K L α : Type} [Field K] [Finite L] [Nonempty L] [Finite α]
theorem Pricing.maskPrice_frob (P : Pricing (ZMod q) K)
    {t : ℝ} (ht : 0 < t)
    {V : View Plane L} {M : α → Mask} {x : α → L → ZMod q}
    (hM : ∀ i, (M i).profile 0 < 0)
    {z : L → ZMod q} {f : PL} (hz : (V.maskBose M x).Read (Signal.C z) f)
    {A : ℝ} (hA : 0 < A) {v : Plane} (h : FrobCover q f v A) :
    P.maskPrice t (V ⊔ View.copy v z) M x ≤ P.maskPrice t V M x + A * q / t := by
  let := Fintype.ofFinite α
  have hf : ((V ⊔ View.copy v z).maskBose M x).press P t ≤
      (V.maskBose M x).press P t + (A * q / t : ℝ) :=
    Bose.press_frob _ P ht 1 hz hA h
  rwa [P.press_maskBose ht _ hM, P.press_maskBose ht _ hM, ← EReal.coe_add, EReal.coe_le_coe_iff,
    add_right_comm _ _ (A * q / t), add_le_add_iff_right] at hf
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.ComparisonSector ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
variable {K L X I G ι : Type} [AddCommGroup G] [Finite ι]
def read (a : Graded K L X I) (z : L → G)
    (s : ι → Finset Plane) : Graded K (Shares ι z) X I where
  label := a.label.read z s
  row := a.row
  tap := a.tap
  score := a.score
  coeff l := a.coeff l.base
private abbrev batch (z : L → G) {n : ℕ} {D : Type} (l : (Fin n → L) × D) : Fin n → G :=
  z ∘ l.1
private def interleave (ι : Type) [Finite ι] (z : L → G) (n : ℕ) (D : Type) :
    ((Fin n → Shares ι z) × D) ≃ Shares ι (batch (n := n) (D := D) z) where
  toFun x :=
    ⟨(fun j => (x.1 j).base, x.2), fun i j => (x.1 j).part i, by
      funext j
      rw [finsum_apply (Set.toFinite _) j]
      exact (x.1 j).sum_part⟩
  invFun y :=
    (fun j => ⟨y.base.1 j, fun i => y.part i j, by
      rw [← finsum_apply (Set.toFinite _) j, y.sum_part]; rfl⟩, y.base.2)
  left_inv _ := rfl
  right_inv _ := rfl
variable [Finite X] [Finite I]
variable (a : Graded K L X I) (z : L → G) (s : ι → Finset Plane)
private lemma sectorView_read (n : ℕ) (d : Deg X I) :
    (a.read z s).sectorView n d =
      ((a.sectorView n d).read (batch z) s).comap (interleave ι z n _) := by
  unfold sectorView
  rw [show (a.read z s).label = a.label.read z s from rfl, View.center_read]
  apply View.ext; intro v x y
  constructor
  · rintro ⟨hl, hd⟩
    exact ⟨⟨fun j => (hl j).1, hd⟩,
      fun h => funext fun i => funext fun j => congrFun ((hl j).2.1 h) i,
      fun i h => funext fun j => (hl j).2.2 i h⟩
  · rintro ⟨⟨hl, hd⟩, hc, hs⟩
    refine ⟨fun j => ⟨hl j, ?_, ?_⟩, hd⟩
    · exact fun h => funext fun i => congrFun (congrFun (hc h) i) j
    · exact fun i h => congrFun (hs i h) j
lemma pressure_add_baseline_le [FiniteRead] [Field K]
    [Finite L] [Finite G] [Nonempty ι] (p : ColdPrice K) :
    a.pressure p.toPrice + p.baseline G s ≤ (a.read z s).pressure p.toPrice := by
  refine pressure_add_le rfl fun n _ d => ?_
  have hb : p.baseline (Fin n → G) s = n * p.baseline G s := by
    rw [p.baseline_eq, p.baseline_eq, Nat.card_fun, Nat.card_fin, Nat.cast_pow,
      Real.log_pow, mul_assoc]
  rw [← hb]
  refine (p.le_cost_read (a.sectorView n d) (a.sector n d) (batch z) s).trans_eq ?_
  exact (p.cost_equiv (interleave ι z n _) (sectorView_read a z s n d).symm
    (fun _ => rfl)).symm
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor
variable {K L X G ι : Type} [Field K] [AddCommGroup G] [Finite ι]
    (T : Bose K L X) (z : L → G) (s : ι → Finset Plane)
private lemma graded_read (t : ℝ) :
    ((T.comap Shares.base).setLabel (T.label.read z s)).graded t 1 =
      (T.graded t 1).read z s := by
  refine Graded.ext rfl rfl rfl rfl ?_
  funext l d
  change ((T.comap Shares.base).graded t 1).coeff l d = (T.graded t 1).coeff l.base d
  erw [graded_coeff, powers_comap]
  rfl
lemma press_add_baseline_le [FiniteRead] [Finite L] [Finite X]
    [Finite G] [Nonempty ι] (p : ColdPrice K) (t : ℝ) :
    T.press p.pricing t + p.baseline G s ≤
      ((T.comap Shares.base).setLabel (T.label.read z s)).press p.pricing t := by
  let U := T.map p.pricing.map
  change (U.graded t 1).pressure p.toPrice + _ ≤
    (((U.comap Shares.base).setLabel (U.label.read z s)).graded t 1).pressure p.toPrice
  rw [graded_read]
  exact Graded.pressure_add_baseline_le _ z s p
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Implementation ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ} {E α : Type}
def Implements (X : Batch q E) (m : α → Mask) (x : α → E → ZMod q) : Prop :=
  ∀ i, ∃ f : PL, (x i, f) ∈ X ∧ ∃ δ > 0, ∀ P, (m i).profile P ≤ f P - δ
variable {X : Batch q E} {m : α → Mask} {x : α → E → ZMod q}
theorem Implements.mono (h : Implements X m x) {Y : Batch q E}
    (hXY : X ⊆ Y) : Implements Y m x := by
  intro i
  obtain ⟨f, hf, hδ⟩ := h i
  exact ⟨f, hXY hf, hδ⟩
theorem Implements.neg (h : Implements X m x) (hX : Good X) (i : α) :
    (m i).profile 0 < 0 := by
  obtain ⟨f, hf, δ, hδ, hb⟩ := h i
  exact (hb 0).trans_lt ((sub_lt_self _ hδ).trans_eq (hX.probes _ hf).zero)
open Filter Topology in
theorem Implements.margin [Finite α] (h : Implements X m x) :
    ∃ δ > 0, ∀ i, ∃ f : PL, (x i, f) ∈ X ∧ ∀ P, (m i).profile P ≤ f P - δ := by
  refine ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from eventually_mem_nhdsWithin).and
    (eventually_all.mpr ?_)).exists
  intro i
  obtain ⟨f, hf, δ, hδ, hb⟩ := h i
  filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
  exact ⟨f, hf, fun P ↦ (hb P).trans (sub_le_sub_left hε.2 _)⟩
theorem exists_mask (f : PL) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : Mask, (∀ P, f P - ε ≤ m.profile P) ∧ ∃ δ > 0, ∀ P, m.profile P ≤ f P - δ := by
  obtain ⟨m, hlo, hhi⟩ := Mask.exists_profile (f - PL.const (ε / 2)) (half_pos hε)
  refine ⟨m, fun P ↦ ?_, ε / 2, half_pos hε, fun P ↦ (hhi P).le⟩
  simpa only [PL.sub_apply, PL.const_apply, sub_sub, add_halves] using hlo P
variable [Fact q.Prime] [Finite E]
def rates (J : ColdPrice (ZMod q)) (T : View Plane E) (X : Batch q E) : Set ℝ :=
  {v | ∃ t > 0, ∃ α : Type, ∃ _ : Finite α, ∃ m : α → Mask, ∃ x : α → E → ZMod q,
    Implements X m x ∧ v = J.pricing.maskPrice t T m x - J.center T}
variable {J : ColdPrice (ZMod q)} {T : View Plane E}
theorem rate_mem [Finite α] (J : ColdPrice (ZMod q)) (T : View Plane E)
    {t : ℝ} (ht : 0 < t) (h : Implements X m x) :
    J.pricing.maskPrice t T m x - J.center T ∈ rates J T X :=
  ⟨t, ht, α, inferInstance, m, x, h, rfl⟩
theorem rates_mono : Monotone (rates J T) := by
  rintro X Y hXY _ ⟨t, ht, α, _, m, x, h, rfl⟩
  exact rate_mem J T ht (h.mono hXY)
def Tariff.Realizes (D : Tariff q T) (J : ColdPrice (ZMod q)) : Prop :=
  ∀ X, Good X → IsLUB (rates J T X) (D.cost X)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.ComparisonMain ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Bose
variable {R E κ ι : Type} [CommRing R]
private lemma read_span {X} (T : Bose R E X) {s : Finset Plane} {z : E → R}
    (h : ∀ v ∈ s, T.label.center.Has v z) :
    T.Read (Signal.C z) (Profile.span s).toPL := by
  classical
  let u := insert (0 : Plane) s
  let f (v : Plane) := Pair.pl ⟨v, 0⟩
  refine (Read.sup' (s := u) (Finset.insert_nonempty ..) (f := f) ?_).mono ?_
  · refine fun v hv => .tap (.has ?_)
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact fun _ _ e => congrArg z (e.2 rfl)
    · exact h v hv
  · intro P
    rw [PL.sup'_apply]
    have hv (v) (hv : v ∈ u) := Finset.le_sup' (f := fun v => f v P) hv
    refine (Cell.support_hull_le s).mpr ⟨?_, ?_⟩
    · simpa only [f, Pair.pl_apply, Pair.mk_apply, inner_zero_left, add_zero, zero_add]
        using hv _ (Finset.mem_insert_self ..)
    · intro v hv'
      simpa only [f, Pair.pl_apply, Pair.mk_apply, add_zero, zero_add]
        using hv _ (Finset.mem_insert_of_mem hv')
private lemma read_lane [Finite ι] [Nonempty ι] (V : View Plane E)
    (z : E → κ → R) (s : ι → Finset Plane) (k : κ) :
    (Bose.empty R (V.read z s)).Read
      (Signal.C ((fun e => z e k) ∘ Shares.base)) (Profile.mask s).toPL := by
  let := Fintype.ofFinite ι
  have e : (fun e => z e k) ∘ Shares.base =
      ∑ i, fun l : Shares ι z => l.part i k := by
    funext l
    rw [Function.comp_apply, ← l.sum_part, finsum_eq_sum_of_fintype,
      Finset.sum_apply, Finset.sum_apply]
  rw [e, map_sum]
  refine .sum fun i _ => (read_span _ ?_).mono (Profile.mask_le s i)
  intro v hv _ _ h
  exact congrFun (V.has_read_part z s i v hv h.1) k
end Bose
namespace Probes.Tariff
variable [FiniteRead] [Mask.Law]
    {K E κ : Type} [Field K] [Finite E] [Nonempty E] [Finite κ]
    {T : View Plane E}
private lemma add_baseline_le_maskPrice
    {G α ι : Type} [AddCommGroup G] [Finite G] [Finite α] [Finite ι] [Nonempty ι]
    (J : ColdPrice K) {t : ℝ} (ht : 0 < t)
    {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0)
    (x : α → E → K) (z : E → G) (s : ι → Finset Plane) :
    J.pricing.maskPrice t T M x + J.baseline G s ≤
      J.pricing.maskPrice t (T.read z s) M (fun i => x i ∘ Shares.base) := by
  let := Fintype.ofFinite α
  have h := (T.maskBose M x).press_add_baseline_le z s J t
  rw [View.comap_maskBose] at h
  change _ ≤ ((T.read z s).maskBose M (fun i => x i ∘ Shares.base)).press _ _ at h
  rwa [J.pricing.press_maskBose ht _ hM, J.pricing.press_maskBose ht _ hM,
    ← EReal.coe_add, EReal.coe_le_coe_iff, add_right_comm, add_le_add_iff_right] at h
theorem cost_le_readCost
    {q : ℕ} [Fact q.Prime] {D : Tariff q T} {J : ColdPrice (ZMod q)}
    (h : D.Realizes J)
    (z : E → κ → ZMod q) {f : PL} {F : Profile}
    (hf : IsProbe f) (hF : ∀ P, f P ≤ F P) :
    D.cost (singleBand z f) ≤ J.readCost T z F := by
  obtain ⟨ι, _, _, s, rfl⟩ := F.exists_mask
  rw [J.readCost_mask]
  have hg := Good.singleBand z hf
  apply (h _ hg).2
  rintro _ ⟨t, ht, α, _, M, x, himpl, rfl⟩
  have hM := himpl.neg hg
  rw [Price.maskCost, sub_right_comm, sub_le_sub_iff_right, le_sub_iff_add_le]
  refine (add_baseline_le_maskPrice J ht hM x z s).trans ?_
  rw [← EReal.coe_le_coe_iff, J.pricing.coe_maskPrice ht _ hM]
  refine (Bose.normPress_le_base_of_read _ _ ht _ _ _ ?_).trans_eq
    ((Bose.Law.at_scale J.pricing ht).press_empty _)
  intro a
  obtain ⟨g, ⟨i, hi⟩, δ, hδ, he⟩ := himpl a
  obtain ⟨hx, rfl⟩ := Prod.mk.inj hi
  rw [← hx]
  exact ⟨_, Bose.read_lane T z s i, (hM a).trans_le ((Profile.mask s).nonneg 0), fun P =>
    (he P).trans ((sub_le_self _ hδ.le).trans (hF P))⟩
end Probes.Tariff
end OAI.NumberTheory.ExtendedRiemannHypothesis
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Tariff
variable [Mask.Law] {q : ℕ} [Fact q.Prime] {E κ : Type}
    [Finite E] [Nonempty E] [Finite κ] {T : View Plane E}
    {J : ColdPrice (ZMod q)} {D : Tariff q T}
    {v : Plane} {f : PL} {δ A : ℝ}
private theorem le_of_cover (h : D.Realizes J)
    (hf : IsProbe f) (hδ : 0 < δ) (hA : 0 < A)
    (hc : FrobCover q (fun P => f P - δ) v A)
    (x : E → κ → ZMod q) :
    J.center (T ⊔ View.copy v x) - J.center T ≤ D.cost (singleBand x f) := by
  let := Fintype.ofFinite κ
  let z (i) (e) := x e i
  obtain ⟨m, hlo, hhi⟩ := exists_mask f hδ
  have hcm := hc.mono hlo
  let M (_ : κ) := m
  have himpl : Implements (singleBand x f) M z := fun i =>
    ⟨f, singleBand_mem _ _ i, hhi⟩
  have hg := Good.singleBand x hf
  have hM := himpl.neg hg
  have htend : Tendsto (fun t : ℝ => Fintype.card κ * (A * q / t)) atTop (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      (tendsto_const_nhds.div_atTop (a := A * q) tendsto_id).const_mul (Fintype.card κ : ℝ)
  rw [sub_le_iff_le_add', ← add_zero (J.center T + _)]
  refine ge_of_tendsto (htend.const_add _) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  let g (V) := J.pricing.maskPrice t V M z
  have he : View.copy v x = View.join (fun i => View.copy v (z i)) :=
    View.ext fun _ _ _ => ⟨fun h i e => congrFun (h e) i,
      fun h e => funext fun i => h i e⟩
  calc
    J.center (T ⊔ View.copy v x)
        ≤ g (T ⊔ View.copy v x) := J.pricing.center_le_maskPrice ht _ hM z
    _ ≤ g T + ∑ _i : κ, (A * q / t) := by
      rw [he]
      refine View.price_join_le_add _ _ _ _ fun W _ i => ?_
      exact J.pricing.maskPrice_frob ht hM (W.read_maskBose M z i) hA hcm
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine add_le_add_left (sub_le_iff_le_add'.mp ?_) _
      exact (h _ hg).1 (rate_mem J T ht himpl)
theorem completion (h : D.Realizes J)
    {X} (hX : Good X)
    (x : E → κ → ZMod q) (v : Plane)
    {g : Plane → ℝ} (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hd : ∀ i, (D.depth X).Has ((D.depth X).ι (fun e => x e i)) g)
    {ρ : PL} (hρ : ρ.Homog) (hp : ∀ P, P ≠ 0 → 0 < ρ P) :
    J.center (T ⊔ View.copy v x) - J.center T ≤ D.cost X +
      Nat.card κ * ∫ P in ρ ⁻¹' Set.Icc 1 q, max (⟪v, P⟫ - g P) 0 ∂radial := by
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  simp_rw [max_comm _ (0 : ℝ)]
  refine le_shell_of_le_probe hq hρ hp
    (fun _ hU => radial_lt_top (by rwa [compl_compl])) v hg0 hg ?_
  intro f h0 hz hb δ hδ A hA hc
  simp_rw [max_comm (0 : ℝ)]
  have hf : IsProbe f := ⟨h0, hb, hz⟩
  exact (le_of_cover h hf hδ hA hc x).trans
    ((D.mono (hX.union (Good.singleBand x hf)) Set.subset_union_right).trans
      (D.inc_band hX hf x hg hg0 hd))
theorem extend [FiniteRead] (D : Tariff q T) (h : D.Realizes J) :
    Nonempty (Rules J T) :=
  ⟨{ toTariff := D
     compare := fun x _ hf _ hF => cost_le_readCost h x hf hF
     complete := fun hX _ _ x _ hg hg0 hd v _ hρ hp =>
       completion h hX x v hg hg0 hd hρ hp }⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Tariff
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Convex ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
variable [Mask.Law] {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] [Nonempty E]
variable {J : ColdPrice (ZMod q)} {T : View Plane E}
theorem cost_le_convex {Z X Y : Batch q E} {cZ cX cY u v : ℝ}
    (hz : Good Z)
    (hZ : IsLUB (rates J T Z) cZ)
    (hX : IsLUB (rates J T X) cX)
    (hY : IsLUB (rates J T Y) cY)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (h : ∀ z ∈ Z, ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ u * b + v * c = 1 ∧
      (z.1, b • z.2) ∈ X ∧ (z.1, c • z.2) ∈ Y) :
    cZ ≤ u * cX + v * cY := by
  apply hZ.2
  rintro _ ⟨t, ht, α, _, m, x, hm, rfl⟩
  obtain ⟨δ, hδ, hmargin⟩ := hm.margin
  choose f hf hmf using hmargin
  choose b c hb hc he hbX hcY using fun i ↦ h _ (hf i)
  have mem {S : Batch q E} {r : α → ℝ} (hr : ∀ i, 0 < r i)
      (hS : ∀ i, (x i, r i • f i) ∈ S) :
      J.pricing.maskPrice t T (fun i ↦ (m i).scale (r i) (hr i)) x - J.center T ∈ rates J T S := by
    refine rate_mem J T ht fun i ↦ ⟨_, hS i, _, mul_pos (hr i) hδ, fun P ↦ ?_⟩
    rw [Mask.scale_profile_apply, PL.smul_apply, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hmf i P) (hr i).le
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (hX.1 (mem hb hbX)) hu)
    (mul_le_mul_of_nonneg_left (hY.1 (mem hc hcY)) hv))
  rw [mul_sub, mul_sub, sub_add_sub_comm, ← add_mul, hs, one_mul]
  exact sub_le_sub_right (Pricing.maskPrice_le_scale J.pricing ht T (hm.neg hz) x
    hu hv hs hb hc he) _
theorem cost_convex_band {cost : Batch q E → ℝ}
    (hc : ∀ X, Good X → IsLUB (rates J T X) (cost X))
    {X} (hX : Good X) {f : PL} (hf : IsProbe f)
    {i : Type} [Finite i] (x : E → i → ZMod q) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ cost (X ∪ singleBand x (t • f))) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro b hb c hc' u v hu hv hs
  let a := u * b + v * c
  have ha : 0 < a := convex_Ioi _ hb hc' hu hv hs
  have good {t : ℝ} (ht : 0 < t) := hX.union (Good.singleBand x (hf.smul ht.le))
  refine cost_le_convex (good ha) (hc _ (good ha)) (hc _ (good hb)) (hc _ (good hc'))
    hu hv hs ?_
  rintro z (hz | ⟨j, rfl⟩)
  · refine ⟨1, 1, one_pos, one_pos, by simpa, ?_, ?_⟩
    all_goals rw [one_smul]; exact Or.inl hz
  · refine ⟨b / a, c / a, div_pos hb ha, div_pos hc' ha, ?_, Or.inr ?_, Or.inr ?_⟩
    · rw [← mul_div_assoc, ← mul_div_assoc v, ← add_div, div_self ha.ne']
    all_goals
      simp only [smul_smul, div_mul_cancel₀ _ ha.ne']
      exact singleBand_mem _ _ _
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Reach ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
variable {R E I J : Type} [CommRing R]
def Reach (W : Bose R E I) (x : Signal R E I) (f : Plane → ℝ) (ε : ℝ) : Prop :=
  x = 0 ∨ ∃ v : PL, W.Read x v ∧ ∀ P, max (f P) 0 ≤ v P + ε
namespace Reach
variable {W : Bose R E I} {x y : Signal R E I} {f g : Plane → ℝ} {ε δ : ℝ}
theorem zero : Reach W 0 f ε := .inl rfl
theorem rename (hx : Reach W x f ε)
    {V : Bose R E J} {e : I → J} (h : W.Embeds V e) :
    Reach V (Signal.rename e x) f ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rw [map_zero]; exact zero
  · exact .inr ⟨v, h.read hr, hv⟩
theorem relax (hx : Reach W x f ε) (h : ε ≤ δ) : Reach W x f δ := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · exact zero
  · exact .inr ⟨v, hr, fun P ↦ (hv P).trans (add_le_add_right h _)⟩
theorem lower (hx : Reach W x f ε) (h : ∀ P, g P ≤ max (f P) 0) : Reach W x g ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · exact zero
  · exact .inr ⟨v, hr, fun P ↦ (max_le (h P) (le_max_right _ _)).trans (hv P)⟩
theorem sup (hf : Reach W x f ε) (hg : Reach W x g ε) :
    Reach W x (f ⊔ g) ε := by
  rcases hf with rfl | ⟨v, hr, hv⟩
  · exact zero
  rcases hg with rfl | ⟨u, hs, hu⟩
  · exact zero
  refine .inr ⟨_, hr.sup hs, fun P ↦ ?_⟩
  rw [PL.sup_apply, ← max_add_add_right]
  exact max_le
    (max_le_max ((le_max_left _ _).trans (hv P)) ((le_max_left _ _).trans (hu P)))
    (le_max_of_le_left ((le_max_right _ _).trans (hv P)))
theorem smul (hx : Reach W x f ε) (c : R) : Reach W (c • x) f ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rw [smul_zero]; exact zero
  · exact .inr ⟨v, hr.smul c, hv⟩
theorem add_same (hx : Reach W x f ε) (hy : Reach W y f ε) :
    Reach W (x + y) f ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rwa [zero_add]
  rcases hy with rfl | ⟨u, hs, hu⟩
  · rw [add_zero]
    exact .inr ⟨v, hr, hv⟩
  refine .inr ⟨_, hr.add hs, fun P ↦ ?_⟩
  rw [PL.inf_apply, ← min_add_add_right]
  exact le_min (hv P) (hu P)
theorem sum {α : Type*} [Fintype α] {z : α → Signal R E I}
    (h : ∀ a, Reach W (z a) f ε) : Reach W (∑ a, z a) f ε :=
  Finset.sum_induction _ (fun x ↦ Reach W x f ε)
    (fun _ _ ↦ add_same) zero (fun a _ ↦ h a)
theorem genuine {z : E → R} {v : PL} (hr : W.Read (Signal.C z) v)
    (hε : 0 ≤ ε) (hf : ∀ P, f P ≤ v P + ε) :
    Reach W (Signal.C z) f ε := by
  have h₀ : W.Read (Signal.C z) 0 := by
    rw [← Pair.pl_zero]; exact .tap (.center z)
  refine .inr ⟨_, hr.sup h₀, fun P ↦ ?_⟩
  rw [PL.sup_apply, PL.zero_apply, ← max_add_add_right]
  exact max_le_max (hf P) (by simpa)
theorem read (hx : Reach W x f ε) (u : PL) :
    ∃ v : PL, W.Read x v ∧ ∀ P, min (f P) (u P) ≤ v P + ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · refine ⟨u - PL.const ε, .zero _, fun P ↦ ?_⟩
    simp
  · exact ⟨v, hr, fun P ↦
      ((min_le_left _ _).trans (le_max_left _ _)).trans (hv P)⟩
theorem frob (hx : Reach W x f ε) (q j : ℕ) [Fact q.Prime] [CharP R q] :
    Reach W (x ^ q ^ j) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P))
      ((q : ℝ) ^ j * ε) := by
  have hq := (Fact.out : q.Prime).pos
  have h : 0 ≤ (q : ℝ) ^ j := by positivity
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rw [zero_pow (by positivity)]; exact zero
  · refine .inr ⟨_, hr.frob q j, fun P ↦ ?_⟩
    rw [PL.rescale_apply, div_inv_eq_mul, mul_comm (v _), ← mul_add]
    simpa only [mul_max_of_nonneg _ _ h, mul_zero] using
      mul_le_mul_of_nonneg_left (hv (((q : ℝ) ^ j)⁻¹ • P)) h
end Reach
def TapReach (W : Bose R E I) (x : Signal R E I) (f : Plane → ℝ) (ε : ℝ) : Prop :=
  ∃ v : PL, W.Tapped x v ∧ ∀ P, max (f P) 0 ≤ v P + ε
namespace TapReach
variable {W : Bose R E I} {x y : Signal R E I} {f g : Plane → ℝ} {ε δ : ℝ}
theorem reach (hx : TapReach W x f ε) : Reach W x f ε := by
  obtain ⟨v, hr, hv⟩ := hx
  exact .inr ⟨v, hr.read, hv⟩
theorem rename (hx : TapReach W x f ε)
    {V : Bose R E J} {e : I → J} (h : W.Embeds V e) :
    TapReach V (Signal.rename e x) f ε := by
  obtain ⟨v, hr, hv⟩ := hx
  exact ⟨v, h.tapped hr, hv⟩
theorem mul (hx : TapReach W x f ε) (hy : TapReach W y g δ) {k : Plane → ℝ}
    (hk : ∀ P Q, k (P + Q) ≤ f P + g Q) :
    TapReach W (x * y) k (ε + δ) := by
  obtain ⟨v, hr, hv⟩ := hx
  obtain ⟨u, hs, hu⟩ := hy
  have h (P Q) : max (k (P + Q)) 0 ≤ v P + u Q + (ε + δ) := by
    rw [add_add_add_comm]
    exact le_trans (max_le
      ((hk P Q).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))) (add_le_add (hv P) (hu Q))
  have hc : v.FiniteConv u := ⟨-(ε + δ), fun P ↦
    neg_le_iff_add_nonneg.mpr ((le_max_right _ _).trans (h P (-P)))⟩
  refine ⟨_, hr.mul hs hc, fun R ↦ ?_⟩
  obtain ⟨P, Q, rfl, e⟩ := hc.attain R
  rw [e]
  exact h P Q
end TapReach
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Future ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
variable {R E I J K : Type} [CommRing R]
variable {W : Bose R E I} {V : Bose R E J} {U : Bose R E K}
abbrev Future (W : Bose R E I) (V : Bose R E J) (e : I → J) : Prop :=
  W.Path V e 0
namespace Future
theorem refl (W : Bose R E I) : Future W W id := Bose.Path.refl W le_rfl
theorem trans {e : I → J} {d : J → K}
    (h : Future W V e) (g : Future V U d) : Future W U (d ∘ e) := by
  simpa only [add_zero] using Bose.Path.trans h g
private theorem mask {x : Signal R E I} {v : PL} (hr : W.Read x v) (m : Mask)
    (hm : ∀ P, m.profile P < v P) : Future W (W.mask m x) Sum.inl := by
  have hz (P) : (m.profile P - v P)⁺ = 0 := posPart_eq_zero.mpr (sub_nonpos.mpr (hm P).le)
  exact Bose.Path.mask m hr (hm 0) fun t _ ↦ by simp [hz]
end Future
namespace Reach
variable {x y : Signal R E I} {f g : Plane → ℝ} {ε δ : ℝ}
private theorem decompose (hx : Reach W x f ε) (h : ε < δ)
    {α : Type} [Finite α] [Nonempty α] (p : α → PL) (hp : ∀ P, ∃ i, p i P ≤ 0) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      ∃ β : Type, ∃ _ : Fintype β, ∃ z : β → Signal R E J,
        (∑ b, z b) = Signal.rename e x ∧
        ∀ b, ∃ i, TapReach V (z b) (fun P ↦ f P + p i P) δ := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · exact ⟨_, W, id, .refl W, Empty, inferInstance, Empty.elim, by simp, by simp⟩
  obtain ⟨m, group, hlo, hhi⟩ := Mask.exists_approx (fun i ↦ v + (p i ⊔ 0)) (sub_pos.mpr h)
  have hm (P) : m.profile P < v P := by
    obtain ⟨i, hi⟩ := hp P
    simpa [hi] using hhi i P
  refine ⟨_, W.mask m x, _, .mask hr m hm, _, inferInstance, m.share Sum.inr _,
    m.sum_share .., fun b ↦ ⟨group b, m.clause b, ?_, fun P ↦ ?_⟩⟩
  · exact (W.applied_mask m x).tappedShare b
  · calc
      _ ≤ max (f P) 0 + max (p (group b) P) 0 :=
        max_le (add_le_add (le_max_left ..) (le_max_left ..))
          (add_nonneg (le_max_right ..) (le_max_right ..))
      _ ≤ _ := by
        have hb := hlo b P
        rw [PL.add_apply, PL.sup_apply, PL.zero_apply] at hb
        linarith only [hv P, hb]
theorem split (hx : Reach W x f ε) (h : ε < δ)
    (p q : PL) (hp : ∀ P, min (p P) (q P) ≤ 0) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      ∃ y, Reach V y (fun P ↦ f P + p P) δ ∧
        Reach V (Signal.rename e x - y) (fun P ↦ f P + q P) δ := by
  let r : Bool → PL := fun b ↦ if b then p else q
  have hr (P) : ∃ i, r i P ≤ 0 := (min_le_iff.mp (hp P)).elim
    (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
  obtain ⟨J, V, e, he, β, _, z, hsum, hz⟩ := hx.decompose h r hr
  choose i hi using hz
  refine ⟨_, V, e, he, ∑ b, if i b then z b else 0, sum fun b ↦ ?_, ?_⟩
  · cases hb : i b
    · exact zero
    · exact (hb ▸ hi b).reach
  rw [← hsum, ← Finset.sum_sub_distrib]
  refine sum fun b ↦ ?_
  cases hb : i b
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    exact (hb ▸ hi b).reach
  · simpa only [↓reduceIte, sub_self] using zero
theorem mul (hx : Reach W x f ε) (hy : Reach W y g ε)
    (h : ε < δ / 2) {k : Plane → ℝ}
    (hk : ∀ P Q, k (P + Q) ≤ f P + g Q) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      Reach V (Signal.rename e (x * y)) k δ := by
  have hp : ∀ P, ∃ _ : Unit, (0 : PL) P ≤ 0 := fun _ ↦ ⟨(), le_rfl⟩
  obtain ⟨J, V, e, he, β, _, a, ea, ha⟩ := hx.decompose h (fun _ ↦ 0) hp
  obtain ⟨K, U, d, hd, γ, _, b, eb, hb⟩ :=
    (hy.rename he.embeds).decompose h (fun _ ↦ 0) hp
  simp only [exists_const, PL.zero_apply, add_zero] at ha hb
  refine ⟨_, U, _, he.trans hd, ?_⟩
  rw [map_mul, ← Signal.rename_rename, ← ea, map_sum,
      ← Signal.rename_rename, ← eb, Finset.sum_mul]
  apply sum
  intro i
  rw [Finset.mul_sum]
  refine sum fun j ↦ ?_
  simpa only [add_halves] using (((ha i).rename hd.embeds).mul (hb j) hk).reach
end Reach
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Forced ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
variable {q : ℕ} {E I J : Type}
structure Based (T : View Plane E) (X : Batch q E)
    (W : Bose (ZMod q) E I) (ε : ℝ) : Prop where
  label : T.center ≤ W.label.center
  reach : ∀ z ∈ X, Reach W (Signal.C z.1) z.2 ε
def Forced (T : View Plane E) (X : Batch q E) (x : E → ZMod q) (f : Plane → ℝ) : Prop :=
  ∀ δ > 0, ∃ ε > 0,
    ∀ {I : Type} (W : Bose (ZMod q) E I), Based T X W ε →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ Reach V (Signal.C x) f δ
variable {T : View Plane E} {X : Batch q E} {ε δ : ℝ}
  {W : Bose (ZMod q) E I} {V : Bose (ZMod q) E J}
  {x : E → ZMod q}
theorem Based.relax (h : Based T X W ε) (hle : ε ≤ δ) : Based T X W δ :=
  ⟨h.label, fun z hz ↦ (h.reach z hz).relax hle⟩
theorem Based.future (h : Based T X W ε) {e : I → J} (he : Future W V e) :
    Based T X V ε := by
  refine ⟨h.label.trans he.embeds.label, fun z hz ↦ ?_⟩
  simpa only [Signal.rename_C] using (h.reach z hz).rename he.embeds
theorem Forced.mono {f : Plane → ℝ} (h : Forced T X x f)
    {Y} (hXY : X ⊆ Y) : Forced T Y x f := by
  intro δ hδ
  obtain ⟨ε, hε, hf⟩ := h δ hδ
  exact ⟨ε, hε, fun W hW ↦ hf W ⟨hW.label, fun z hz ↦ hW.reach z (hXY hz)⟩⟩
theorem Forced.request {f : PL} (h : (x, f) ∈ X) : Forced T X x f :=
  fun δ hδ ↦ ⟨δ, hδ, fun W hW ↦ ⟨_, W, _, .refl _, hW.reach _ h⟩⟩
theorem Forced.holds [Finite E] {s : Plane} (h : T.center.Holds s x) :
    Forced T X x (fun P ↦ ⟪s, P⟫) := by
  intro δ hδ
  refine ⟨δ, hδ, fun W hW ↦ ⟨_, W, _, .refl _, ?_⟩⟩
  refine .genuine (.tap (.holds (h.mono hW.label))) hδ.le ?_
  simpa using hδ.le
theorem Forced.bottom [Finite E] (T : View Plane E) (X : Batch q E) (x : E → ZMod q) :
    Forced T X x 0 := by
  change Forced T X x (fun _ ↦ 0)
  simpa using (holds (X := X) (T.holds_zero x))
structure Slot (T : View Plane E) (X : Batch q E) where
  x : E → ZMod q
  f : Plane → ℝ
  forced : Forced T X x f
  left : PL
  right : PL
  disj : ∀ P, min (left P) (right P) ≤ 0
def Slot.Filled (s : Slot T X) (W : Bose (ZMod q) E I)
    (y : Signal (ZMod q) E I) (ε : ℝ) : Prop :=
  Reach W y (fun P ↦ s.f P + s.left P) ε ∧
    Reach W (Signal.C s.x - y) (fun P ↦ s.f P + s.right P) ε
variable {s : Slot T X} {y : Signal (ZMod q) E I}
theorem Slot.Filled.relax (h : s.Filled W y ε) (hle : ε ≤ δ) : s.Filled W y δ :=
  ⟨h.1.relax hle, h.2.relax hle⟩
theorem Slot.Filled.rename (h : s.Filled W y ε) {e : I → J} (he : Future W V e) :
    s.Filled V (Signal.rename e y) ε := by
  refine ⟨h.1.rename he.embeds, ?_⟩
  simpa only [map_sub, Signal.rename_C] using h.2.rename he.embeds
theorem fill_many (σ : Finset (Slot T X)) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ {I : Type} (W : Bose (ZMod q) E I), Based T X W ε →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ ∀ s ∈ σ, ∃ y, s.Filled V y δ := by
  classical
  induction σ using Finset.induction_on with
  | empty =>
    exact ⟨δ, hδ, fun W _ ↦ ⟨_, W, _, .refl _, by simp⟩⟩
  | @insert s σ _ ih =>
    obtain ⟨ε, hε, hf⟩ := s.forced (δ / 2) (half_pos hδ)
    obtain ⟨η, hη, hall⟩ := ih
    refine ⟨min ε η, lt_min hε hη, ?_⟩
    intro I W hW
    obtain ⟨J, V, e, he, hr⟩ := hf W (hW.relax (min_le_left ..))
    obtain ⟨K, U, d, hd, y, h₁, h₂⟩ := hr.split (half_lt_self hδ) s.left s.right s.disj
    rw [Signal.rename_C] at h₂
    have hy : s.Filled U y δ := ⟨h₁, h₂⟩
    obtain ⟨L, Z, g, hg, hσ⟩ := hall U ((hW.future (he.trans hd)).relax (min_le_right ..))
    refine ⟨_, Z, _, (he.trans hd).trans hg, ?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨⟨_, hy.rename hg⟩, hσ⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Increment ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
variable {q : ℕ} {E : Type}
private theorem exists_based {X : Batch q E} (hX : X.Finite)
    (T : View Plane E) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : Type, ∃ _ : Finite α, ∃ m : α → Mask, ∃ y : α → E → ZMod q,
      Implements X m y ∧ Based T X (T.maskBose m y) ε := by
  have : Finite X := hX
  choose m lo hi using fun i : X ↦ exists_mask i.1.2 hε
  let y := fun i : X ↦ i.1.1
  refine ⟨_, inferInstance, m, y, fun i ↦ ⟨_, i.2, hi i⟩, le_rfl, fun z hz ↦
    Reach.genuine (T.read_maskBose m y ⟨z, hz⟩) hε.le ?_⟩
  exact fun P ↦ sub_le_iff_le_add.mp (lo ⟨z, hz⟩ P)
variable [Fact q.Prime] [Finite E] [Mask.Law]
variable {T : View Plane E} {X : Batch q E} {x : E → ZMod q} {f : PL} {g : Plane → ℝ}
private theorem normPress_bound (J : ColdPrice (ZMod q)) {t : ℝ} (ht : 0 < t)
    {I α : Type} [Finite I] [Finite α]
    {V : Bose (ZMod q) E I} {m : α → Mask} {y : α → E → ZMod q}
    {δ ε : ℝ} (h : ε < δ)
    (hf : IsProbe f) (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hV : Based T X V ε)
    (hx : Reach V (Signal.C x) g ε)
    (hm : ∀ i, ∃ v : PL, (y i, v) ∈ insert (x, f) X ∧ ∀ P, (m i).profile P ≤ v P - δ) :
    V.normPress J.pricing t m (fun i ↦ Signal.C (y i)) ≤
      V.press J.pricing t + (↑(∫ P, max (f P - g P) 0 ∂radial) : EReal) := by
  let b (P : Plane) := max (f P - g P) 0
  have hb : Integrable b radial := hf.integrable_deficit hg hg0
  have hb0 (P) : 0 ≤ b P := le_max_right ..
  have hb' : Integrable b (bose t) := hb.mono_measure (bose_le_radial t)
  have hi : ∑ _ : Unit, ∫ P, b P ∂bose t ≤ ∫ P, b P ∂radial := by
    simpa using integral_mono_measure (bose_le_radial t) (.of_forall hb0) hb
  apply le_trans _ (add_le_add_right (EReal.coe_le_coe hi) _)
  refine V.normPress_le_base_budget J.pricing ht _ m _ (fun _ : Unit ↦ Signal.C x)
    (fun _ ↦ hb') (fun _ ↦ hb0) ?_
  intro i
  obtain ⟨v, hv, hlow⟩ := hm i
  rcases Set.mem_insert_iff.mp hv with heq | hvX
  · obtain ⟨hy, hvf⟩ := Prod.mk.inj heq
    subst f
    obtain ⟨u, hr, hu⟩ := hx.read v
    have hpay (P) : (m i).profile P < u P + b P := by
      have hbP : v P - b P ≤ min (g P) (v P) :=
        le_min (sub_le_comm.mpr (le_max_left ..)) (sub_le_self _ (hb0 P))
      linarith only [hbP, hlow P, hu P, h]
    rw [hy]
    refine ⟨u, hr, ?_, Or.inr ⟨(), rfl, fun P ↦ (hpay P).le⟩⟩
    simpa [b, hf.zero, hg0] using hpay 0
  · obtain ⟨u, hr, hu⟩ := (hV.reach _ hvX).read v
    change ∀ P, min (v P) (v P) ≤ _ at hu
    simp only [min_self] at hu
    have hfree (P) : (m i).profile P < u P := by linarith only [hu P, hlow P, h]
    exact ⟨u, hr, hfree 0, .inl fun P ↦ (hfree P).le⟩
theorem insert_bound [Nonempty E] {J : ColdPrice (ZMod q)} (hX : Good X)
    (hf : IsProbe f) (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hx : Forced T X x g)
    {c : ℝ} (hc : c ∈ upperBounds (rates J T X)) :
    c + ∫ P, max (f P - g P) 0 ∂radial ∈ upperBounds (rates J T (insert (x, f) X)) := by
  let d := ∫ P, max (f P - g P) 0 ∂radial
  rintro _ ⟨t, ht, α, _, m, y, hm, rfl⟩
  obtain ⟨δ, hδ, hmargin⟩ := hm.margin
  obtain ⟨ε, hε, hforce⟩ := hx _ (half_pos hδ)
  obtain ⟨β, _, n, z, hn, hW⟩ := exists_based hX.finite T (lt_min hε (half_pos hδ))
  let W := T.maskBose n z
  obtain ⟨I, V, e, he, hr⟩ := hforce W (hW.relax (min_le_left ..))
  have hV := (hW.future he).relax (min_le_right ..)
  have : Finite I := he.finite
  have hw : W.normPress J.pricing t m (fun i ↦ Signal.C (y i)) ≤ W.press J.pricing t + ↑d := by
    rw [← zero_add (d : EReal), ← EReal.coe_zero]
    apply he.normPress_le ht
    simp only [Signal.rename_C]
    exact normPress_bound J ht (half_lt_self hδ) hf hg hg0 hV hr hmargin
  have hp : J.pricing.maskPrice t T m y ≤ J.pricing.maskPrice t T n z + d := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add,
      Pricing.coe_maskPrice _ ht T (hm.neg (hX.insert _ hf)),
      Pricing.coe_maskPrice _ ht T (hn.neg hX)]
    apply Bose.normPress_compare _ _ ht
    simpa only [Signal.rename_C, map_one] using hw
  change _ ≤ c + d
  linarith only [hp, hc (rate_mem J T ht hn)]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Model ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ} {E I J : Type} {T : View Plane E} {X : Batch q E}
namespace Model
abbrev Poly (T : View Plane E) (X : Batch q E) :=
  MvPolynomial (Slot T X) (E → ZMod q)
abbrev Eval (T : View Plane E) (X : Batch q E) (I : Type) :=
  Poly T X →ₐ[ZMod q] Signal (ZMod q) E I
structure Valid (W : Bose (ZMod q) E I) (φ : Eval T X I)
    (σ : Finset (Slot T X)) (ε : ℝ) : Prop where
  based : Based T X W ε
  constant (x) : φ (MvPolynomial.C x) = Signal.C x
  fill (s) : s ∈ σ → s.Filled W (φ (MvPolynomial.X s)) ε
variable {W : Bose (ZMod q) E I} {V : Bose (ZMod q) E J}
  {φ : Eval T X I} {σ τ : Finset (Slot T X)} {ε δ : ℝ}
theorem Valid.relax (h : Valid W φ σ ε) (hσ : τ ⊆ σ) (hle : ε ≤ δ) :
    Valid W φ τ δ :=
  ⟨h.based.relax hle, h.constant, fun s hs ↦ (h.fill s (hσ hs)).relax hle⟩
theorem Valid.future (h : Valid W φ σ ε) {e : I → J} (he : Future W V e) :
    Valid V ((Signal.rename e).comp φ) σ ε := by
  refine ⟨h.based.future he, fun x ↦ ?_, fun s hs ↦ (h.fill s hs).rename he⟩
  rw [AlgHom.comp_apply, h.constant, Signal.rename_C]
theorem valid_of_filled (h : Based T X W ε) (hσ : ∀ s ∈ σ, ∃ y, s.Filled W y ε) :
    ∃ φ, Valid W φ σ ε := by
  choose! z hz using hσ
  refine ⟨MvPolynomial.aevalTower Signal.C z, h, MvPolynomial.aevalTower_C _ _,
    fun s hs ↦ ?_⟩
  rw [MvPolynomial.aevalTower_X]
  exact hz s hs
abbrev Claim (T : View Plane E) (X : Batch q E) :=
  {I : Type} → Bose (ZMod q) E I → Eval T X I → Prop
def Can (P : Claim T X) : Prop :=
  ∃ σ, ∃ ε > 0, ∀ {I : Type} (W : Bose (ZMod q) E I) (φ : Eval T X I),
    Valid W φ σ ε →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ P V ((Signal.rename e).comp φ)
variable {P Q : Claim T X}
theorem comp_comp {K : Type} (φ : Eval T X I) (e : I → J) (d : J → K) :
    (Signal.rename (d ∘ e)).comp φ = (Signal.rename d).comp ((Signal.rename e).comp φ) :=
  AlgHom.ext fun _ ↦ (Signal.rename_rename ..).symm
theorem Can.now (σ : Finset (Slot T X)) (hε : 0 < ε)
    (h : ∀ {I} (W : Bose (ZMod q) E I) (φ : Eval T X I), Valid W φ σ ε → P W φ) :
    Can P :=
  ⟨σ, ε, hε, fun W _ hv ↦ ⟨_, W, id, .refl W, h W _ (hv.future (.refl W))⟩⟩
theorem Can.imp (hp : Can P)
    (h : ∀ {I} (W : Bose (ZMod q) E I) (φ : Eval T X I), P W φ → Q W φ) :
    Can Q := by
  obtain ⟨σ, ε, hε, hp⟩ := hp
  refine ⟨σ, ε, hε, ?_⟩
  intro I W φ hv
  obtain ⟨J, V, e, he, hP⟩ := hp W φ hv
  exact ⟨J, V, e, he, h V _ hP⟩
variable {p r : Poly T X} {f g k : Plane → ℝ}
def Deep (p : Poly T X) (f : Plane → ℝ) : Prop :=
  ∀ δ > 0, Can (fun W φ ↦ Reach W (φ p) f δ)
theorem Deep.both (hp : Deep p f) (hr : Deep r g) (hδ : 0 < δ) :
    Can (fun W φ ↦ Reach W (φ p) f δ ∧ Reach W (φ r) g δ) := by
  classical
  obtain ⟨σ, ε, hε, hp⟩ := hp δ hδ
  obtain ⟨τ, η, hη, hr⟩ := hr δ hδ
  refine ⟨σ ∪ τ, min ε η, lt_min hε hη, ?_⟩
  intro I W φ hv
  obtain ⟨J, V, e, he, h₁⟩ := hp W φ
    (hv.relax Finset.subset_union_left (min_le_left ..))
  obtain ⟨K, U, d, hd, h₂⟩ := hr V _
    ((hv.future he).relax Finset.subset_union_right (min_le_right ..))
  refine ⟨K, U, _, he.trans hd, ?_⟩
  rw [comp_comp]
  exact ⟨h₁.rename hd.embeds, h₂⟩
theorem deep_C_iff {x : E → ZMod q} :
    Deep (T := T) (X := X) (MvPolynomial.C x) f ↔ Forced T X x f := by
  constructor
  · intro h δ hδ
    obtain ⟨σ, ε, hε, hc⟩ := h δ hδ
    obtain ⟨η, hη, hfill⟩ := fill_many σ hε
    refine ⟨min ε η, lt_min hε hη, ?_⟩
    intro I W hW
    obtain ⟨J, V, e, he, hσ⟩ := hfill W (hW.relax (min_le_right ..))
    obtain ⟨φ, hv⟩ := valid_of_filled ((hW.future he).relax (min_le_left ..)) hσ
    obtain ⟨K, U, d, hd, hr⟩ := hc V φ hv
    rw [(hv.future hd).constant] at hr
    exact ⟨K, U, _, he.trans hd, hr⟩
  · intro h δ hδ
    obtain ⟨ε, hε, hx⟩ := h δ hδ
    refine ⟨∅, ε, hε, ?_⟩
    intro I W φ hv
    obtain ⟨J, V, e, he, hr⟩ := hx W hv.based
    refine ⟨J, V, e, he, ?_⟩
    dsimp only
    rwa [(hv.future he).constant]
theorem Deep.zero : Deep (0 : Poly T X) f := by
  intro δ hδ
  refine Can.now ∅ hδ fun W φ _ ↦ ?_
  rw [map_zero]
  exact Reach.zero
theorem Deep.lower (hp : Deep p f) (h : ∀ P, g P ≤ max (f P) 0) : Deep p g :=
  fun δ hδ ↦ (hp δ hδ).imp fun _ _ h₁ ↦ h₁.lower h
theorem Deep.mono (hp : Deep p f) (h : ∀ P, g P ≤ f P) : Deep p g :=
  hp.lower fun P ↦ le_max_of_le_left (h P)
theorem Deep.sup (hf : Deep p f) (hg : Deep p g) : Deep p (f ⊔ g) :=
  fun _ hδ ↦ (hf.both hg hδ).imp fun _ _ h ↦ h.1.sup h.2
theorem Deep.smul (hp : Deep p f) (c : ZMod q) : Deep (c • p) f := by
  intro δ hδ
  refine (hp δ hδ).imp fun W φ h ↦ ?_
  rw [map_smul]
  exact h.smul c
theorem Deep.add_same (hp : Deep p f) (hr : Deep r f) : Deep (p + r) f := by
  intro δ hδ
  refine (hp.both hr hδ).imp fun W φ h ↦ ?_
  rw [map_add]
  exact h.1.add_same h.2
theorem Deep.add (hp : Deep p f) (hr : Deep r g) : Deep (p + r) (f ⊓ g) :=
  (hp.mono (fun _ ↦ inf_le_left)).add_same (hr.mono (fun _ ↦ inf_le_right))
theorem Deep.frob [Fact q.Prime] (hp : Deep p f) (j : ℕ) :
    Deep (p ^ q ^ j) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P)) := by
  have hq := (Fact.out : q.Prime).pos
  have h : 0 < (q : ℝ) ^ j := by positivity
  intro δ hδ
  refine (hp _ (div_pos hδ h)).imp fun W φ hr ↦ ?_
  rw [map_pow]
  simpa only [mul_div_cancel₀ _ h.ne'] using hr.frob q j
theorem Deep.mul (hp : Deep p f) (hr : Deep r g)
    (h : ∀ P Q, k (P + Q) ≤ f P + g Q) : Deep (p * r) k := by
  intro δ hδ
  obtain ⟨η, hη, hηδ⟩ := exists_between (half_pos hδ)
  obtain ⟨σ, ε, hε, hc⟩ := hp.both hr hη
  refine ⟨σ, ε, hε, ?_⟩
  intro I W φ hv
  obtain ⟨J, V, e, he, h₁, h₂⟩ := hc W φ hv
  obtain ⟨K, U, d, hd, h₃⟩ := h₁.mul h₂ hηδ h
  refine ⟨K, U, _, he.trans hd, ?_⟩
  dsimp only
  rw [comp_comp, AlgHom.comp_apply, map_mul ((Signal.rename e).comp φ)]
  exact h₃
theorem deep_X (s : Slot T X) :
    Deep (MvPolynomial.X s) (fun P ↦ s.f P + s.left P) ∧
    Deep (MvPolynomial.C s.x - MvPolynomial.X s) (fun P ↦ s.f P + s.right P) := by
  constructor
  · exact fun _ hδ ↦ Can.now {s} hδ fun _ _ hv ↦ (hv.fill _ (by simp)).1
  · intro δ hδ
    refine Can.now {s} hδ fun W φ hv ↦ ?_
    rw [map_sub, hv.constant]
    exact (hv.fill _ (by simp)).2
theorem Deep.split {x : E → ZMod q} (h : Deep (T := T) (X := X) (MvPolynomial.C x) f)
    (l r : PL) (hd : ∀ P, min (l P) (r P) ≤ 0) :
    ∃ y : Poly T X, Deep y (fun P ↦ f P + l P) ∧
      Deep (MvPolynomial.C x - y) (fun P ↦ f P + r P) :=
  ⟨_, deep_X ⟨x, f, deep_C_iff.mp h, l, r, hd⟩⟩
theorem Deep.bottom [Finite E] (p : Poly T X) : Deep p 0 := by
  induction p using MvPolynomial.induction_on with
  | C x => exact deep_C_iff.mpr (Forced.bottom T X x)
  | add _ _ hp hr => exact hp.add_same hr
  | mul_X p s hp =>
    have hs : Deep (MvPolynomial.X s) 0 :=
      (deep_X s).1.lower fun _ ↦ le_max_right ..
    exact hp.mul hs (by simp)
end Model
open Model
theorem exists_depth [Fact q.Prime] [Finite E] [Nonempty E]
    (T : View Plane E) (X : Batch q E) :
    ∃ D : Depth q E, ∀ x f, D.Has (D.ι x) f ↔ Forced T X x f :=
  ⟨{ A := Poly T X
     ι := IsScalarTower.toAlgHom _ _ _
     Has := Deep
     zero _ := Deep.zero
     bottom := Deep.bottom
     mono := Deep.mono
     sup := Deep.sup
     add := Deep.add
     smul := Deep.smul
     mul := Deep.mul
     pow := Deep.frob
     split := Deep.split }, fun _ _ ↦ deep_C_iff⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Cost ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
variable [Mask.Law] {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] [Nonempty E]
  {J : ColdPrice (ZMod q)} {T : View Plane E} {X : Batch q E}
private theorem rates_empty : rates J T ∅ = {0} := by
  ext
  constructor
  · rintro ⟨t, ht, α, _, m, x, h, rfl⟩
    have : IsEmpty α := ⟨fun i ↦ (h i).elim fun _ hx ↦ hx.1⟩
    rw [Pricing.maskPrice_empty _ ht]
    exact Set.mem_singleton_iff.mpr (sub_self _)
  · rintro rfl
    refine ⟨1, one_pos, Empty, inferInstance, Empty.elim, Empty.elim, fun i ↦ i.elim, ?_⟩
    rw [Pricing.maskPrice_empty _ one_pos]
    exact (sub_self _).symm
private theorem rates_bdd (hX : Good X) : BddAbove (rates J T X) := by
  classical
  induction X, hX.finite using Set.Finite.induction_on with
  | empty =>
    rw [rates_empty]
    exact bddAbove_singleton
  | @insert p X _ _ ih =>
    obtain ⟨x, f⟩ := p
    have h := hX.subset (Set.subset_insert _ _)
    have hf : IsProbe f := hX.probes _ (Set.mem_insert _ _)
    obtain ⟨c, hc⟩ := ih h
    exact ⟨_, insert_bound h hf measurable_const (fun _ ↦ le_rfl) (Forced.bottom T X x) hc⟩
theorem exists_tariff (J : ColdPrice (ZMod q)) (T : View Plane E) :
    ∃ D : Tariff q T, D.Realizes J := by
  choose A hA using exists_depth (q := q) T
  let c (X) := sSup (rates J T X)
  have hc (X) (hX : Good X) : IsLUB (rates J T X) (c X) :=
    isLUB_csSup ⟨0, rates_mono (Set.empty_subset X) (by rw [rates_empty]; rfl)⟩ (rates_bdd hX)
  exact ⟨{
    depth := A
    request h := (hA ..).mpr (Forced.request h)
    holds _ _ _ h := (hA ..).mpr (Forced.holds h)
    persist h hx := (hA ..).mpr (((hA ..).mp hx).mono h)
    cost := c
    empty := by simp [c, rates_empty]
    mono hY h := (hc _ (hY.subset h)).mono (hc _ hY) (rates_mono h)
    inc hX hf hg hg0 hx := (hc _ (hX.insert _ hf)).2
      (insert_bound hX hf hg hg0 ((hA ..).mp hx) (hc _ hX).1)
    convex hX hf _ _ x := cost_convex_band hc hX hf x
  }, hc⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Main ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
theorem rulebook [FiniteRead] [Mask.Law] : Rulebook := by
  intro q hq J E hE hne T
  obtain ⟨D, hD⟩ := exists_tariff J T
  exact D.extend hD
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end


theorem OMAFold.N611298374511.sol_H1 : OMAFold.N611298374511.H1 := by
  intro hFR hMask
  haveI := hFR
  haveI := hMask
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.rulebook
end


-- === FOLDED CHILD H2 ===
section

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
structure Params (q : ℕ) where
  k : ℕ
  B : ℝ
  q_ge : 2 ≤ q
  k_ge : 2 ≤ k
  k_pow : ∃ a : ℕ, k = q ^ a
  k_le : (k : ℝ) ≤ B
  q_bound : 100 * (q : ℝ) ≤ B
  B_ge : 10 ^ 4 ≤ B
namespace Params
variable {q : ℕ} (p : Params q)
theorem B_pos : 0 < p.B := lt_of_lt_of_le (by positivity) p.B_ge
theorem k_pos : 0 < p.k := lt_of_lt_of_le (by decide) p.k_ge
theorem q_le : (q : ℝ) ≤ p.B := by
  linarith [p.q_bound, show 0 ≤ (q : ℝ) by positivity]
def chi : ℝ := (p.B ^ 12)⁻¹
def T : ℝ := p.B ^ 120
def U : ℝ := p.B ^ 130
def g : ℝ := (p.B ^ 200)⁻¹
def wf : ℝ := (p.B ^ 250)⁻¹
def W : ℝ := p.B ^ 5000
def eta : ℝ := (p.B ^ 2)⁻¹
def c : ℝ := (p.B ^ 60)⁻¹
def sigma : ℝ := (p.B ^ 45)⁻¹
def zeta : ℝ := (p.B ^ 40)⁻¹
def w0 : ℝ := (p.B ^ 15)⁻¹
def kappa : ℝ := p.sigma / p.T
theorem chi_pos : 0 < p.chi := inv_pos.mpr (pow_pos p.B_pos _)
theorem T_pos : 0 < p.T := pow_pos p.B_pos _
theorem U_pos : 0 < p.U := pow_pos p.B_pos _
theorem g_pos : 0 < p.g := inv_pos.mpr (pow_pos p.B_pos _)
theorem wf_pos : 0 < p.wf := inv_pos.mpr (pow_pos p.B_pos _)
theorem W_pos : 0 < p.W := pow_pos p.B_pos _
theorem eta_pos : 0 < p.eta := inv_pos.mpr (pow_pos p.B_pos _)
theorem c_pos : 0 < p.c := inv_pos.mpr (pow_pos p.B_pos _)
theorem sigma_pos : 0 < p.sigma := inv_pos.mpr (pow_pos p.B_pos _)
theorem zeta_pos : 0 < p.zeta := inv_pos.mpr (pow_pos p.B_pos _)
theorem w0_pos : 0 < p.w0 := inv_pos.mpr (pow_pos p.B_pos _)
theorem kappa_pos : 0 < p.kappa := div_pos p.sigma_pos p.T_pos
end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Defs ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
variable {q : ℕ}
structure Tangent (p : Params q) (ψ : ℝ → ℝ) where
  A : ℝ
  C : ℝ
  t0 : ℝ
  t0_mem : t0 ∈ Set.Icc (1 + p.eta) (q - p.eta)
  A_mem : A ∈ Set.Icc 0 1
  C_nonpos : C ≤ 0
  support : ∀ t ∈ Set.Icc 1 (q : ℝ), A * t + C ≤ ψ t
  gap : ∀ t ∈ Set.Icc 1 (q : ℝ), p.w0 ≤ |t - t0| → A * t + C + p.zeta ≤ ψ t
def TangentCover (p : Params q) (ψ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 1 (q : ℝ), ψ t ≤ q) ∧
    ∃ S : Finset (Tangent p ψ),
      ∀ t ∈ Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta), ∃ l ∈ S, l.A * t + l.C = ψ t
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Psi ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
variable {q : ℕ} (p : Params q)
private theorem exists_samples : ∃ s : Finset ℝ,
    (∀ a ∈ s, a ∈ Set.Icc 1 (q : ℝ)) ∧
    (∀ t ∈ Set.Icc 1 (q : ℝ), ∃ a ∈ s, |t - a| < p.w0 / 2) := by
  obtain ⟨s, hs, hfin, hcov⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := (q : ℝ))).finite_cover_balls
      (half_pos p.w0_pos)
  refine ⟨hfin.toFinset, fun a ha => hs (hfin.mem_toFinset.mp ha), fun t ht => ?_⟩
  obtain ⟨a, ha, hd⟩ := Set.mem_iUnion₂.mp (hcov ht)
  exact ⟨a, hfin.mem_toFinset.mpr ha, (Real.dist_eq t a) ▸ Metric.mem_ball.mp hd⟩
private def samples : Finset ℝ := p.exists_samples.choose
private theorem samples_sub {a : ℝ} (ha : a ∈ p.samples) : a ∈ Set.Icc 1 (q : ℝ) :=
  p.exists_samples.choose_spec.1 a ha
private theorem samples_cover {t : ℝ} (ht : t ∈ Set.Icc 1 (q : ℝ)) :
    ∃ a ∈ p.samples, |t - a| < p.w0 / 2 := p.exists_samples.choose_spec.2 t ht
private theorem samples_nonempty : p.samples.Nonempty := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast le_trans (by decide) p.q_ge
  obtain ⟨a, ha, -⟩ := p.samples_cover ⟨le_rfl, hq⟩
  exact ⟨a, ha⟩
private def slopeAt (a : ℝ) := 1 - 3 * q * p.eta + 2 * p.eta * a
private def intercept (a : ℝ) := -(p.eta * a ^ 2)
private def line (a t : ℝ) := p.slopeAt a * t + p.intercept a
def psi (t : ℝ) := p.samples.sup' p.samples_nonempty (fun a => p.line a t)
theorem psi_isMax :
    ∃ (s : Finset ℝ) (h : s.Nonempty) (a b : ℝ → ℝ),
      ∀ t, p.psi t = s.sup' h (fun i => a i * t + b i) :=
  ⟨p.samples, p.samples_nonempty, p.slopeAt, p.intercept, fun _ => rfl⟩
private theorem line_le {a : ℝ} (ha : a ∈ p.samples) (t : ℝ) : p.line a t ≤ p.psi t :=
  Finset.le_sup' (fun a => p.line a t) ha
private theorem active (t : ℝ) : ∃ a ∈ p.samples, p.psi t = p.line a t :=
  Finset.exists_mem_eq_sup' p.samples_nonempty (fun a => p.line a t)
private theorem line_formula (a t : ℝ) :
    p.line a t = (1 - 3 * q * p.eta) * t + p.eta * (t ^ 2 - (t - a) ^ 2) := by
  unfold line slopeAt intercept
  ring
private theorem slope_base_nonneg : 0 ≤ 1 - 3 * q * p.eta := by
  apply sub_nonneg.mpr
  have hB := p.B_pos
  unfold eta
  field_simp
  nlinarith [p.B_ge, p.q_bound]
private theorem w0_small : p.w0 ≤ p.eta ∧ p.w0 ≤ 1 := by
  have hB : 1 ≤ p.B := le_trans (by norm_num) p.B_ge
  exact ⟨inv_anti₀ (by positivity)
      (pow_le_pow_right₀ hB (by decide)),
    inv_le_one_of_one_le₀ (one_le_pow₀ hB)⟩
private theorem slope_mem {a : ℝ} (ha : a ∈ p.samples) :
    p.slopeAt a ∈ Set.Icc 0 1 := by
  obtain ⟨ha0, haq⟩ := p.samples_sub ha
  unfold slopeAt
  constructor
  · exact add_nonneg p.slope_base_nonneg (by have := p.eta_pos; positivity)
  · have hη := p.eta_pos
    have h : 2 * a ≤ 3 * q := by linarith
    linear_combination p.eta * h
private theorem intercept_nonpos (a : ℝ) : p.intercept a ≤ 0 := by
  have hη := p.eta_pos
  exact neg_nonpos.mpr (by positivity)
theorem psi_upper {t : ℝ} (ht : 0 ≤ t) : p.psi t ≤ t := by
  obtain ⟨a, ha, eq⟩ := p.active t
  rw [eq]
  unfold line
  linear_combination t * (p.slope_mem ha).2 + p.intercept_nonpos a
theorem psi_lower {t : ℝ} (ht : 1 ≤ t) (htq : t ≤ q) :
    (1 - 3 * q * p.eta) * t ≤ p.psi t := by
  obtain ⟨a, ha, hd⟩ := p.samples_cover ⟨ht, htq⟩
  apply le_trans _ (p.line_le ha t)
  rw [p.line_formula]
  apply le_add_of_nonneg_right
  apply mul_nonneg p.eta_pos.le
  apply sub_nonneg.mpr
  exact sq_le_sq.mpr (le_trans (by linarith [p.w0_small.2]) (le_abs_self t))
theorem psi_nonneg {t : ℝ} (ht : 1 ≤ t) (htq : t ≤ q) : 0 ≤ p.psi t :=
  le_trans (mul_nonneg p.slope_base_nonneg (by positivity)) (p.psi_lower ht htq)
theorem psi_convex : ConvexOn ℝ Set.univ p.psi := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv huv
  simp only [smul_eq_mul]
  obtain ⟨a, ha, eq⟩ := p.active (u * x + v * y)
  calc
    _ = _ := eq
    _ = u * p.line a x + v * p.line a y := by
      unfold line
      linear_combination -p.intercept a * huv
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (p.line_le ha _) hu)
      (mul_le_mul_of_nonneg_left (p.line_le ha _) hv)
theorem psi_lipschitz : LipschitzWith 1 p.psi := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have aux (x y : ℝ) : p.psi x - p.psi y ≤ |x - y| := by
    obtain ⟨a, ha, eq⟩ := p.active x
    rw [eq]
    calc
      _ ≤ p.line a x - p.line a y := sub_le_sub_left (p.line_le ha _) _
      _ = p.slopeAt a * (x - y) := by unfold line; ring
      _ ≤ 1 * |x - y| := (mul_le_mul_of_nonneg_left
        (le_abs_self _) (p.slope_mem ha).1).trans
        (mul_le_mul_of_nonneg_right (p.slope_mem ha).2 (abs_nonneg _))
      _ = _ := one_mul _
  exact abs_le.mpr ⟨by linarith [aux y x, abs_sub_comm x y], aux x y⟩
private theorem zeta_budget :
    p.zeta ≤ p.eta * (p.w0 ^ 2 - (p.w0 / 2) ^ 2) := by
  have hB := p.B_pos
  unfold zeta eta w0
  field_simp
  have : (2 : ℝ) ≤ p.B ^ 8 := by
    have h := p.B_ge
    exact le_trans (by linarith : (2 : ℝ) ≤ p.B)
      (le_self_pow₀ (by linarith) (by decide))
  linarith
private theorem gap {t a : ℝ} (ht : t ∈ Set.Icc 1 (q : ℝ)) (hd : p.w0 ≤ |t - a|) :
    p.line a t + p.zeta ≤ p.psi t := by
  obtain ⟨b, hb, hd'⟩ := p.samples_cover ht
  apply le_trans _ (p.line_le hb t)
  rw [line_formula, line_formula]
  have hη := p.eta_pos
  have h₁ := sq_le_sq.mpr (le_trans hd'.le (le_abs_self _))
  have h₂ := sq_le_sq.mpr (le_trans (abs_of_pos p.w0_pos).le hd)
  linear_combination p.zeta_budget + p.eta * h₁ + p.eta * h₂
theorem psi_cover : TangentCover p p.psi := by
  classical
  let s := p.samples.filter (· ∈ Set.Icc (1 + p.eta) (q - p.eta))
  let tan (a : s) : Tangent p p.psi :=
    have ha := (Finset.mem_filter.mp a.property).1
    { A := p.slopeAt a
      C := p.intercept a
      t0 := a
      t0_mem := (Finset.mem_filter.mp a.property).2
      A_mem := p.slope_mem ha
      C_nonpos := p.intercept_nonpos _
      support := fun t _ => p.line_le ha t
      gap := fun _ ht hd => p.gap ht hd }
  refine ⟨fun t ht => le_trans (p.psi_upper (by linarith [ht.1])) ht.2,
    s.attach.image tan, ?_⟩
  rintro t ⟨ht₁, ht₂⟩
  obtain ⟨a, ha, eq⟩ := p.active t
  have hη := p.eta_pos
  have hd : |t - a| < p.w0 := by
    by_contra! h
    have ht : t ∈ Set.Icc 1 (q : ℝ) := ⟨by linarith, by linarith⟩
    linarith [p.gap ht h, p.zeta_pos]
  have has : a ∈ s := by
    obtain ⟨_, _⟩ := abs_lt.mp (hd.trans_le p.w0_small.1)
    exact Finset.mem_filter.mpr ⟨ha, by constructor <;> linarith⟩
  exact ⟨tan ⟨a, has⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), eq.symm⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Transform ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable (f : Plane → ℝ)
lemma integral_radial_eq_volume :
    (∫ x, f x ∂radial) = ∫ x, (2 * ‖x‖ ^ 3)⁻¹ * f x := by
  rw [radial_eq_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
lemma integral_comp_radial (g : Plane ≃ₗᵢ[ℝ] Plane) :
    (∫ x, f (g x) ∂radial) = ∫ x, f x ∂radial := by
  rw [integral_radial_eq_volume, integral_radial_eq_volume]
  conv_rhs =>
    rw [← g.measurePreserving.integral_comp g.toHomeomorph.measurableEmbedding]
  simp
lemma integral_rescale_radial {r : ℝ} (hr : 0 < r) :
    (∫ x, r * f (r⁻¹ • x) ∂radial) = ∫ x, f x ∂radial := by
  rw [integral_radial_eq_volume, integral_radial_eq_volume]
  apply mul_left_cancel₀ (pow_pos hr (Module.finrank ℝ Plane)).ne'
  rw [← integral_const_mul, ← smul_eq_mul,
    ← Measure.integral_comp_inv_smul_of_nonneg _ _ hr.le,
    show Module.finrank ℝ Plane = 2 by simp [Plane]]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  field_simp
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Bins ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
def slope (P : Plane) : ℝ := P 1 / P 0
namespace Params
variable {q : ℕ} (p : Params q)
private theorem exists_count_fn (q : ℕ) :
    ∃ f : Params q → ℕ, ∀ p : Params q, f p = ⌈2 * p.U / p.wf⌉₊ :=
  ⟨fun p => ⌈2 * p.U / p.wf⌉₊, fun _ => rfl⟩
def count : ℕ := (exists_count_fn q).choose p
theorem count_eq : p.count = ⌈2 * p.U / p.wf⌉₊ :=
  (exists_count_fn q).choose_spec p
def mesh : ℝ := 2 * p.U / p.count
def fan : Fan p.count where
  x := !₂[1, 0]
  y := !₂[0, 1]
  cut i := -p.U + p.mesh * (i : ℝ)
  mono _ _ h := by
    have : 0 ≤ p.mesh := div_nonneg (mul_nonneg (by norm_num) p.U_pos.le) (Nat.cast_nonneg _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) this)
  x_ne_zero := by
    intro h
    simpa using congrArg (fun P : Plane => P 0) h
  diff_ne r := by
    intro h
    simpa using congrArg (fun P : Plane => P 1) h
def Bin := Fan.Bin p.count
instance : Inhabited p.Bin := inferInstanceAs (Inhabited (Fan.Bin _))
instance : Fintype p.Bin := inferInstanceAs (Fintype (Fan.Bin _))
variable {p}
namespace Bin
variable (i : p.Bin)
def reg : Prop :=
  match i with
  | .mid _ => True
  | _ => False
def lo : ℝ :=
  match i with
  | .mid j => p.fan.cut j.castSucc
  | _ => 0
def hi : ℝ :=
  match i with
  | .mid j => p.fan.cut j.succ
  | _ => 0
def I : Set ℝ := Set.Icc i.lo i.hi
def sector : Set Plane := p.fan.inside i
def AcceptX : Prop := i.reg ∧ i.hi ≤ -p.g
def AcceptY : Prop := i.reg ∧ p.g ≤ i.lo
def Retain (x y w : p.Bin) (n : ℕ) : Prop :=
  x.AcceptX ∧ y.AcceptY ∧ w.reg ∧
    ∃ a ∈ x.I, ∃ b ∈ y.I, ∃ c ∈ w.I, |(b - c) / (b - a) - 1 / n| ≤ p.chi
end Bin
end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.BinGeometry ===
section
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
variable {q : ℕ} (p : Params q)
theorem count_pos : 0 < p.count := by
  rw [count_eq]
  exact Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) p.U_pos) p.wf_pos)
theorem mesh_pos : 0 < p.mesh :=
  div_pos (mul_pos (by norm_num) p.U_pos) (Nat.cast_pos.mpr p.count_pos)
theorem mesh_le : p.mesh ≤ p.wf := by
  rw [mesh, div_le_iff₀ (Nat.cast_pos.mpr p.count_pos), mul_comm p.wf,
    ← div_le_iff₀ p.wf_pos]
  rw [count_eq]
  exact Nat.le_ceil _
theorem card_bin : Fintype.card p.Bin = p.count + 3 := Fan.Bin.card
theorem card_bin_le : (Fintype.card p.Bin : ℝ) ≤ p.B ^ 381 := by
  rw [p.card_bin, count_eq]
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h1 : (1 : ℝ) ≤ p.B ^ 380 := one_le_pow₀ hB1
  have hx : 2 * p.U / p.wf = 2 * p.B ^ 380 := by
    rw [U, wf, div_inv_eq_mul, mul_assoc, ← pow_add]
  have hceil : (⌈2 * p.U / p.wf⌉₊ : ℝ) ≤ 2 * p.B ^ 380 + 1 := by
    rw [hx]
    exact (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (pow_nonneg p.B_pos.le _))).le
  have hmul : 6 * p.B ^ 380 ≤ p.B ^ 381 := by
    rw [show (381 : ℕ) = 1 + 380 by rfl, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) (pow_nonneg p.B_pos.le _)
  push_cast
  linarith
theorem wf_lt_g : p.wf < p.g := by
  rw [wf, g]
  exact (inv_lt_inv₀ (pow_pos p.B_pos _) (pow_pos p.B_pos _)).mpr
    (pow_lt_pow_right₀ (lt_of_lt_of_le (by norm_num) p.B_ge) (by decide))
theorem cut_zero : p.fan.cut 0 = -p.U := by simp [fan]
theorem cut_last : p.fan.cut (Fin.last _) = p.U := by
  change -p.U + p.mesh * (p.count : ℝ) = _
  rw [mesh, div_mul_cancel₀ _ (Nat.cast_pos.mpr p.count_pos).ne']
  ring
variable {p} {P : Plane}
namespace Bin
variable {i : p.Bin}
private theorem reg_iff : i.reg ↔ ∃ j, i = Fan.Bin.mid j := by
  cases i <;> simp [reg]
  exact ⟨_, rfl⟩
theorem reg.length (h : i.reg) : i.hi - i.lo = p.mesh := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp [hi, lo, fan]
  ring
theorem reg.lo_lt_hi (h : i.reg) : i.lo < i.hi :=
  sub_pos.mp <| h.length.symm ▸ p.mesh_pos
theorem reg.neg_U_le_lo (h : i.reg) : -p.U ≤ i.lo := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  rw [← cut_zero]
  exact p.fan.mono (Fin.zero_le _)
theorem reg.hi_le_U (h : i.reg) : i.hi ≤ p.U := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  rw [← cut_last]
  exact p.fan.mono (Fin.le_last _)
theorem reg.abs_le (h : i.reg) {t : ℝ} (ht : t ∈ i.I) : |t| ≤ p.U :=
  _root_.abs_le.mpr ⟨h.neg_U_le_lo.trans ht.1, ht.2.trans h.hi_le_U⟩
theorem reg.dist_le (h : i.reg) {t u : ℝ} (ht : t ∈ i.I) (hu : u ∈ i.I) :
    |t - u| ≤ p.wf := by
  refine le_trans ?_ p.mesh_le
  rw [← h.length, abs_sub_le_iff]
  exact ⟨sub_le_sub ht.2 hu.1, sub_le_sub hu.2 ht.1⟩
private theorem inner_x : ⟪p.fan.x, P⟫ = P 0 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]
private theorem inner_y : ⟪p.fan.y, P⟫ = P 1 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]
theorem reg.sector_iff (h : i.reg) :
    P ∈ i.sector ↔ 0 < P 0 ∧ slope P ∈ Ioo i.lo i.hi := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y,
    slope, mem_Ioo, lo, hi]
  refine and_congr_right fun h => ?_
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
theorem reg.sector (h : i.reg) (hP : P ∈ i.sector) :
    0 < P 0 ∧ slope P ∈ i.I :=
  (h.sector_iff.mp hP).imp_right fun h => ⟨h.1.le, h.2.le⟩
theorem reg.cover (h : i.reg) (hP : 0 < P 0) (hs : slope P ∈ i.I) :
    P ∈ p.fan.cover i := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [Fan.cover, mem_ofPred_eq, inner_x, inner_y]
  exact ⟨hP.le, (le_div_iff₀ hP).mp hs.1, (div_le_iff₀ hP).mp hs.2⟩
theorem reg_of_mem (h : P ∈ i.sector) (hs : 0 < P 0) (hb : |slope P| ≤ p.U) :
    i.reg := by
  cases i with
  | back =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x] at h
    exact (not_lt_of_ge hs.le h).elim
  | low =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y, cut_zero] at h
    exact (not_lt_of_ge ((le_div_iff₀ hs).mp (abs_le.mp hb).1) h.2).elim
  | mid => trivial
  | high =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y, cut_last] at h
    exact (not_lt_of_ge ((div_le_iff₀ hs).mp (abs_le.mp hb).2) h.2).elim
theorem acceptX (h : i.reg) {t : ℝ} (ht : t ∈ i.I) (ht' : t ≤ -(2 * p.g)) : i.AcceptX := by
  refine ⟨h, ?_⟩
  linarith only [ht.1, ht', h.length, p.mesh_le, p.wf_lt_g]
theorem acceptY (h : i.reg) {t : ℝ} (ht : t ∈ i.I) (ht' : 2 * p.g ≤ t) : i.AcceptY := by
  refine ⟨h, ?_⟩
  linarith only [ht.2, ht', h.length, p.mesh_le, p.wf_lt_g]
end Bin
theorem exists_reg_bin (p : Params q) {t : ℝ} (h : |t| ≤ p.U) :
    ∃ i : p.Bin, i.reg ∧ t ∈ i.I := by
  by_contra! hall
  have step (j : Fin p.count) (hj : p.fan.cut j.castSucc ≤ t) : p.fan.cut j.succ < t :=
    lt_of_not_ge fun h' => hall (.mid j) trivial ⟨hj, h'⟩
  have all (j : Fin (p.count + 1)) : p.fan.cut j ≤ t := by
    induction j using Fin.induction with
    | zero => rw [cut_zero]; exact (abs_le.mp h).1
    | succ i hi => exact (step i hi).le
  let j : Fin p.count := ⟨p.count - 1, Nat.sub_lt p.count_pos (by decide)⟩
  have heq : j.succ = Fin.last _ := Fin.ext (Nat.sub_add_cancel p.count_pos)
  have := step j (all _)
  rw [heq, cut_last] at this
  exact not_lt_of_ge (abs_le.mp h).2 this
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Fraction ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin
variable {q : ℕ} {p : Params q} {x y w : p.Bin} {n : ℕ} {a b c : ℝ}
theorem gap (hx : x.AcceptX) (hy : y.AcceptY) (ha : a ∈ x.I) (hb : b ∈ y.I) :
    p.g ≤ b - a := by
  linarith only [ha.2, hx.2, hy.2, hb.1, p.g_pos]
theorem Retain.regX (h : x.Retain y w n) : x.reg := h.1.1
theorem Retain.regY (h : x.Retain y w n) : y.reg := h.2.1.1
theorem Retain.regW (h : x.Retain y w n) : w.reg := h.2.2.1
theorem Retain.stable (h : x.Retain y w n)
    (ha : a ∈ x.I) (hb : b ∈ y.I) (hc : c ∈ w.I) :
    |(b - c) / (b - a) - 1 / n| ≤ 2 * p.chi := by
  obtain ⟨a', ha', b', hb', c', hc', hfrac⟩ := h.2.2.2
  have hab := gap h.1 h.2.1 ha hb
  have hab_pos := lt_of_lt_of_le p.g_pos hab
  let r := (b' - c') / (b' - a')
  change |r - 1 / n| ≤ _ at hfrac
  have hr : |r| ≤ 2 := by
    have hn : |(1 : ℝ) / n| ≤ 1 := by
      rcases n with _ | n
      · simp
      rw [abs_of_nonneg (by positivity)]
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have := abs_sub_le r (1 / n) 0
    rw [sub_zero, sub_zero] at this
    have hchi : p.chi ≤ 1 := by
      rw [Params.chi]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [p.B_ge]))
    linarith only [this, hfrac, hn, hchi]
  have hr_eq : r * (b' - a') = b' - c' :=
    div_mul_cancel₀ _ (lt_of_lt_of_le p.g_pos (gap h.1 h.2.1 ha' hb')).ne'
  have hm : |(b - c) / (b - a) - r| ≤ p.chi := by
    rw [div_sub' hab_pos.ne',
      show b - c - (b - a) * r = (b - b') - (c - c') - r * ((b - b') - (a - a')) by
        linarith only [hr_eq]]
    rw [abs_div, abs_of_pos hab_pos]
    have hnum : |(b - b') - (c - c') - r * ((b - b') - (a - a'))| ≤
        (p.wf + p.wf) + 2 * (p.wf + p.wf) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact (abs_sub _ _).trans (add_le_add (h.regY.dist_le hb hb') (h.regW.dist_le hc hc'))
      rw [abs_mul]
      exact mul_le_mul hr ((abs_sub _ _).trans
        (add_le_add (h.regY.dist_le hb hb') (h.regX.dist_le ha ha')))
        (abs_nonneg _) (by norm_num)
    refine (div_le_div₀ ((abs_nonneg _).trans hnum) hnum p.g_pos hab).trans ?_
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hB : p.B ≠ 0 := p.B_pos.ne'
    have heq : (p.wf + p.wf + 2 * (p.wf + p.wf)) / p.g = 6 * (p.B ^ 50)⁻¹ := by
      rw [Params.wf, Params.g]
      field_simp
      ring
    rw [heq, Params.chi, show (50 : ℕ) = 38 + 12 by rfl, pow_add, mul_inv, ← mul_assoc]
    have h6 : 6 * (p.B ^ 38)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (pow_pos p.B_pos _), one_mul]
      exact (by linarith [p.B_ge] : (6 : ℝ) ≤ p.B).trans (le_self_pow₀ hB1 (by decide))
    simpa using mul_le_mul_of_nonneg_right h6 (inv_nonneg.mpr (pow_nonneg p.B_pos.le 12))
  rw [two_mul]
  exact (abs_sub_le _ r _).trans (add_le_add hm hfrac)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {P X Y : Plane}
private theorem near_sector (hx : x.reg)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4) :
    ∃ a ∈ x.I, |X 1 - a * X 0| ≤ (p.B ^ 300)⁻¹ := by
  rcases hX with h | h
  · obtain ⟨hX, hs⟩ := hx.sector h
    refine ⟨_, hs, ?_⟩
    rw [slope, div_mul_cancel₀ _ hX.ne', sub_self, abs_zero]
    exact inv_nonneg.mpr (pow_nonneg p.B_pos.le _)
  · have hlo : x.lo ∈ x.I := ⟨le_rfl, hx.lo_lt_hi.le⟩
    refine ⟨_, hlo, ?_⟩
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖X 1‖ + ‖x.lo * X 0‖ := norm_sub_le _ _
      _ ≤ ‖X‖ + p.U * ‖X‖ := by
        rw [norm_mul]
        gcongr
        · exact PiLp.norm_apply_le X 1
        · exact p.U_pos.le
        · exact hx.abs_le hlo
        · exact PiLp.norm_apply_le X 0
      _ ≤ _ := by
        have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
        have hU : 1 + p.U ≤ p.B ^ 131 := by
          rw [Params.U, show (131 : ℕ) = 1 + 130 by rfl, pow_add, pow_one]
          have h1 : (1 : ℝ) ≤ p.B ^ 130 := one_le_pow₀ hB1
          have h2 : 2 * p.B ^ 130 ≤ p.B * p.B ^ 130 :=
            mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) (pow_nonneg p.B_pos.le _)
          linarith
        have hXle : ‖X‖ ≤ p.B ^ 4 / p.W := (le_div_iff₀' p.W_pos).mpr h
        calc ‖X‖ + p.U * ‖X‖ = (1 + p.U) * ‖X‖ := by ring
          _ ≤ p.B ^ 131 * (p.B ^ 4 / p.W) :=
            mul_le_mul hU hXle (norm_nonneg X) (pow_nonneg p.B_pos.le _)
          _ ≤ (p.B ^ 300)⁻¹ := by
            rw [Params.W, mul_div_assoc', div_le_iff₀ (pow_pos p.B_pos _),
              inv_mul_eq_div, le_div_iff₀ (pow_pos p.B_pos _)]
            calc p.B ^ 131 * p.B ^ 4 * p.B ^ 300 = p.B ^ 435 := by ring
              _ ≤ p.B ^ 5000 := pow_le_pow_right₀ hB1 (by decide)
private theorem Retain.near_horizontal (h : x.Retain y w n)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4)
    (hY : Y ∈ y.sector ∨ p.W * ‖Y‖ ≤ p.B ^ 4)
    (e : X + Y = P) (hP : 0 < P 0) (hB : P 0 ≤ p.B ^ 2)
    (hs : slope P ∈ w.I) :
    |X 0 - P 0 / n| ≤ (p.B ^ 8)⁻¹ := by
  obtain ⟨a, ha, haX⟩ := near_sector h.regX hX
  obtain ⟨b, hb, hbY⟩ := near_sector h.regY hY
  have hg := gap h.1 h.2.1 ha hb
  have hab := lt_of_lt_of_le p.g_pos hg
  have eqn :
      X 0 - P 0 / n =
      ((b - slope P) / (b - a) - 1 / n) * P 0 +
      ((X 1 - a * X 0) + (Y 1 - b * Y 0)) / (b - a) := by
    rw [sub_mul, one_div_mul_eq_div, div_mul_eq_mul_div, sub_mul,
      slope, div_mul_cancel₀ _ hP.ne', sub_add_eq_add_sub, ← add_div]
    congr 1
    rw [eq_div_iff hab.ne', ← e]
    simp only [PiLp.add_apply]
    ring
  rw [eqn]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div, abs_of_pos hab, abs_of_pos hP]
  calc
    _ ≤ (2 * p.chi) * p.B ^ 2 + ((p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹) / p.g := by
      exact add_le_add
        (mul_le_mul (h.stable ha hb hs) hB hP.le (mul_nonneg (by norm_num) p.chi_pos.le))
        (div_le_div₀ (by have := p.B_pos; positivity)
          ((abs_add_le _ _).trans (add_le_add haX hbY)) p.g_pos hg)
    _ ≤ _ := by
      have hB : p.B ≠ 0 := p.B_pos.ne'
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      have h1 : 2 * p.chi * p.B ^ 2 = 2 * (p.B ^ 10)⁻¹ := by
        rw [Params.chi]; field_simp
      have h2 : ((p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹) / p.g = 2 * (p.B ^ 100)⁻¹ := by
        rw [Params.g]; field_simp; ring
      have h3 : (p.B ^ 100)⁻¹ ≤ (p.B ^ 10)⁻¹ :=
        inv_anti₀ (pow_pos p.B_pos _) (pow_le_pow_right₀ hB1 (by decide))
      have h4 : 4 * (p.B ^ 10)⁻¹ ≤ (p.B ^ 8)⁻¹ := by
        rw [show (10 : ℕ) = 2 + 8 by rfl, pow_add, mul_inv, ← mul_assoc]
        have h42 : 4 * (p.B ^ 2)⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ (pow_pos p.B_pos _), one_mul]
          exact (by linarith [p.B_ge] : (4 : ℝ) ≤ p.B).trans (le_self_pow₀ hB1 (by decide))
        simpa using mul_le_mul_of_nonneg_right h42 (inv_nonneg.mpr (pow_nonneg p.B_pos.le 8))
      linarith
theorem Retain.pin_of_near {d : ℕ} (h : x.Retain y w (d + 1)) (hd : 0 < d)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4)
    (hY : Y ∈ y.sector ∨ p.W * ‖Y‖ ≤ p.B ^ 4)
    (e : X + Y = P) (hP : 0 < P 0) (hB : P 0 ≤ p.B ^ 2)
    (hs : slope P ∈ w.I) :
    |X 0 - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ ∧
      |Y 0 / d - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ := by
  have hx := h.near_horizontal hX hY e hP hB hs
  refine ⟨hx, ?_⟩
  have hsum : X 0 + Y 0 = P 0 := congrArg (fun Q : Plane => Q 0) e
  have eqn : Y 0 / d - P 0 / (d + 1 : ℕ) = -(X 0 - P 0 / (d + 1 : ℕ)) / d := by
    rw [← hsum]
    push_cast
    field_simp
    ring
  rw [eqn, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (d : ℝ))]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  exact (div_le_self (abs_nonneg _) hd1).trans hx
theorem retain (hx : x.AcceptX) (hy : y.AcceptY) (hw : w.reg)
    (hX : 0 < X 0) (hY : 0 < Y 0) (e : X + Y = P)
    (hX' : slope X ∈ x.I) (hY' : slope Y ∈ y.I) (hs : slope P ∈ w.I)
    (hfrac : |X 0 / P 0 - 1 / n| ≤ p.chi) :
    x.Retain y w n := by
  have hP : 0 < P 0 := e ▸ (show 0 < (X + Y) 0 from add_pos hX hY)
  have hg := lt_of_lt_of_le p.g_pos (gap hx hy hX' hY')
  have efrac : (slope Y - slope P) / (slope Y - slope X) = X 0 / P 0 := by
    rw [div_eq_div_iff hg.ne' hP.ne', ← e]
    simp only [slope, PiLp.add_apply]
    field_simp
    ring
  exact ⟨hx, hy, hw, _, hX', _, hY', _, hs, by rwa [efrac]⟩
theorem exists_retain (hx : x.AcceptX) (hy : y.AcceptY)
    (hX : 0 < X 0) (hY : 0 < Y 0) (e : X + Y = P)
    (hX' : slope X ∈ x.I) (hY' : slope Y ∈ y.I)
    (hfrac : |X 0 / P 0 - 1 / n| ≤ p.chi) :
    ∃ w : p.Bin, x.Retain y w n ∧ slope P ∈ w.I := by
  have hs : |slope P| ≤ p.U := by
    have hx := hx.1.abs_le hX'
    have hy := hy.1.abs_le hY'
    rw [slope, abs_div, abs_of_pos hX, div_le_iff₀ hX] at hx
    rw [slope, abs_div, abs_of_pos hY, div_le_iff₀ hY] at hy
    rw [← e, slope, abs_div, PiLp.add_apply, PiLp.add_apply, abs_of_pos (add_pos hX hY),
      div_le_iff₀ (add_pos hX hY), mul_add]
    exact (abs_add_le _ _).trans (add_le_add hx hy)
  obtain ⟨w, hw, hs⟩ := p.exists_reg_bin hs
  exact ⟨w, retain hx hy hw hX hY e hX' hY' hs hfrac, hs⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Band ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}
namespace Propagate
structure Window (p : Params q) where
  left : ℝ
  right : ℝ
  left_bound : p.eta ≤ left
  right_bound : right ≤ q
namespace Window
variable {p : Params q}
def trims (w : Window p) (h : ℕ) : Set ℝ :=
  Set.Icc (w.left + h * (p.B ^ 8)⁻¹) (w.right - h * (p.B ^ 8)⁻¹)
def band (w : Window p) (i h : ℕ) : Set Plane :=
  {P | P 0 / i ∈ w.trims h}
@[simp] lemma trims_zero (w : Window p) : w.trims 0 = Set.Icc w.left w.right := by
  simp [trims]
variable (w : Window p) {h h' i : ℕ} {P : Plane}
lemma trims_antitone : Antitone w.trims := by
  intro h h' hle
  have ht : (h : ℝ) * (p.B ^ 8)⁻¹ ≤ h' * (p.B ^ 8)⁻¹ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by have := p.B_pos; positivity)
  exact Set.Icc_subset_Icc (add_le_add le_rfl ht) (sub_le_sub le_rfl ht)
lemma band_antitone : Antitone (w.band i) :=
  fun _ _ h _ hP => w.trims_antitone h hP
lemma band_bounds (hP : P ∈ w.band i h) :
    w.left ≤ P 0 / i ∧ P 0 / i ≤ w.right := by
  change P 0 / i ∈ Set.Icc _ _
  rw [← trims_zero]
  exact w.trims_antitone (Nat.zero_le h) hP
lemma div_le (hP : P ∈ w.band i h) : P 0 / i ≤ q :=
  (w.band_bounds hP).2.trans w.right_bound
lemma eta_le (hi : 0 < i) (hP : P ∈ w.band i h) : p.eta ≤ P 0 := by
  have a := w.left_bound.trans (w.band_bounds hP).1
  have b : (1 : ℝ) ≤ i := by exact_mod_cast hi
  exact le_trans (le_mul_of_one_le_right p.eta_pos.le b) ((le_div_iff₀ (by positivity)).mp a)
lemma backstep {s t : ℝ} (ht : t ∈ w.trims (h + 1))
    (hst : |s - t| ≤ (p.B ^ 8)⁻¹) : s ∈ w.trims h := by
  simp only [trims, Set.mem_Icc, Nat.cast_add, Nat.cast_one] at ht ⊢
  obtain ⟨l, u⟩ := abs_le.mp hst
  constructor <;> linarith
lemma step_controller (hi : 0 < i)
    {Px Py : Plane} (hP : Px + Py ∈ w.band i (h + 1))
    (hctrl : p.B ^ 6000 * |Px 0| ≤ p.B ^ 4) :
    Py ∈ w.band i h := by
  refine w.backstep hP ?_
  change |Py 0 / i - (Px 0 + Py 0) / i| ≤ (p.B ^ 8)⁻¹
  rw [← sub_div, show Py 0 - (Px 0 + Py 0) = -Px 0 by ring,
    abs_div, abs_neg, Nat.abs_cast]
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  calc |Px 0| / i ≤ |Px 0| := div_le_self (abs_nonneg _) hi1
    _ ≤ p.B ^ 4 / p.B ^ 6000 := (le_div_iff₀' (pow_pos p.B_pos _)).mpr hctrl
    _ ≤ (p.B ^ 8)⁻¹ := by
      rw [div_le_iff₀ (pow_pos p.B_pos _), inv_mul_eq_div, le_div_iff₀ (pow_pos p.B_pos _)]
      calc p.B ^ 4 * p.B ^ 8 = p.B ^ 12 := by ring
        _ ≤ p.B ^ 6000 := pow_le_pow_right₀ hB1 (by decide)
end Window
end Propagate
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.LowBand ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {q : ℕ}
def lowWindow (p : Params q) : Window p where
  left := 1 / p.k - (p.B ^ 4)⁻¹
  right := 1 / p.k + (p.B ^ 4)⁻¹
  left_bound := by
    rw [Params.eta]
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hkB : 1 / p.B ≤ 1 / (p.k : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast p.k_pos) p.k_le
    have h42 : (p.B ^ 4)⁻¹ ≤ (p.B ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos p.B_pos _) (pow_le_pow_right₀ hB1 (by decide))
    have h2 : 2 * (p.B ^ 2)⁻¹ ≤ 1 / p.B := by
      rw [one_div, sq, mul_inv, ← mul_assoc]
      have h2B : 2 * p.B⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ p.B_pos, one_mul]
        linarith [p.B_ge]
      simpa using mul_le_mul_of_nonneg_right h2B (inv_nonneg.mpr p.B_pos.le)
    linarith
  right_bound := by
    have hk1 : (1 : ℝ) ≤ p.k := by exact_mod_cast p.k_pos
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast p.q_ge
    have h1 : 1 / (p.k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
    have h2 : (p.B ^ 4)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [p.B_ge]))
    linarith
variable (p : Params q) {f : ℝ}
lemma lowWindow_dest (hf : f ∈ (lowWindow p).trims 0) :
    1 ≤ 10 * p.k * f := by
  rw [Window.trims_zero] at hf
  have hlo : 1 / p.k - (p.B ^ 4)⁻¹ ≤ f := hf.1
  have hkpos : (0 : ℝ) < p.k := by exact_mod_cast p.k_pos
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hmul := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 10 * p.k by positivity)
  have h1 : 10 * (p.k : ℝ) * (1 / p.k - (p.B ^ 4)⁻¹) = 10 - 10 * p.k * (p.B ^ 4)⁻¹ := by
    rw [mul_sub, mul_one_div, mul_div_cancel_right₀ _ hkpos.ne']
  have h2 : 10 * (p.k : ℝ) * (p.B ^ 4)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (pow_pos p.B_pos _), one_mul]
    calc 10 * (p.k : ℝ) ≤ 10 * p.B := by linarith [p.k_le]
      _ ≤ p.B * p.B := mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) p.B_pos.le
      _ = p.B ^ 2 := by ring
      _ ≤ p.B ^ 4 := pow_le_pow_right₀ hB1 (by decide)
  linarith
lemma lowWindow_out {h : ℕ} (hh : h ≤ 4 * p.k) :
    1 / (p.k : ℝ) ∈ (lowWindow p).trims h := by
  have ht : h * (p.B ^ 8)⁻¹ ≤ (p.B ^ 4)⁻¹ := by
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hh' : (h : ℝ) ≤ p.B ^ 4 := calc
      (h : ℝ) ≤ 4 * p.k := by exact_mod_cast hh
      _ ≤ 4 * p.B := by linarith [p.k_le]
      _ ≤ p.B * p.B := mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) p.B_pos.le
      _ = p.B ^ 2 := by ring
      _ ≤ p.B ^ 4 := pow_le_pow_right₀ hB1 (by decide)
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, mul_inv, ← mul_assoc]
    have h1 : (h : ℝ) * (p.B ^ 4)⁻¹ ≤ 1 := by
      rwa [mul_inv_le_iff₀ (pow_pos p.B_pos _), one_mul]
    simpa using mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg p.B_pos.le 4))
  simp only [Window.trims, lowWindow, Set.mem_Icc]
  constructor <;> linarith
lemma lowWindow_low {sa : ScaleParams} (s : Scale q sa)
    (hB : (s.m : ℝ) ^ 100 ≤ p.B)
    {l : ℝ} (hl : l ∈ s.core.carrier)
    (hf : f ∈ (lowWindow p).trims 0) :
    l * f * p.k ∈ s.L.carrier := by
  rw [Window.trims_zero] at hf
  have herr : |f - 1 / p.k| ≤ (p.B ^ 4)⁻¹ := by
    obtain ⟨ha, hb⟩ := hf
    simp only [lowWindow] at ha hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply interior_subset
  apply s.regL.buffer l hl
  have e : l * f * p.k - l = l * p.k * (f - 1 / p.k) := by
    have : 0 < (p.k : ℝ) := by exact_mod_cast p.k_pos
    field_simp
  rw [e, abs_mul]
  have hlpos := s.core.pos_of_mem hl
  have hlm : l ≤ s.m :=
    (s.regL.subset (s.regL.core_subset hl)).2.trans (by exact_mod_cast s.b_le_m)
  generalize |f - 1 / p.k| = δ at *
  have hmpos : (0 : ℝ) < s.m := by exact_mod_cast s.m_pos
  have hm1 : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hlB : l ≤ p.B := hlm.trans ((le_self_pow₀ hm1 (by decide)).trans hB)
  have hlk : |l * (p.k : ℝ)| ≤ p.B ^ 2 := by
    rw [abs_of_pos (mul_pos hlpos (by exact_mod_cast p.k_pos)), sq]
    exact mul_le_mul hlB p.k_le (by positivity) p.B_pos.le
  calc |l * (p.k : ℝ)| * δ ≤ |l * (p.k : ℝ)| * (p.B ^ 4)⁻¹ :=
      mul_le_mul_of_nonneg_left herr (abs_nonneg _)
    _ ≤ p.B ^ 2 * (p.B ^ 4)⁻¹ :=
      mul_le_mul_of_nonneg_right hlk (inv_nonneg.mpr (pow_nonneg p.B_pos.le _))
    _ ≤ 1 / p.B := by
      rw [one_div, show (4 : ℕ) = 2 + 2 by rfl, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ p.B_pos.ne'), one_mul]
      exact inv_anti₀ p.B_pos (le_self_pow₀ hB1 (by decide))
    _ ≤ 1 / (s.m : ℝ) ^ 100 := one_div_le_one_div_of_le (pow_pos hmpos 100) hB
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Tagged ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open Filter Set
open OAI.NumberTheory.Transcendence.Tensor
variable {k : Type} [Field k] {m : ℕ}
def Tagged (A : SpectralAlgebra k m) (i : ℕ) (x : A) (U : Set Plane) : Prop :=
  ∀ P : Momentum, ∀ᶠ p in P.rigid, p ∈ U → A.Pass i x P
def Tracks (U : Set Plane) (u : Momentum → Prop) : Prop :=
  ∀ P : Momentum, ∀ᶠ p in P.rigid, p ∈ U ↔ u P
variable {A : SpectralAlgebra k m} {i j : ℕ} {x y : A} {U V W : Set Plane} {u v : Momentum → Prop}
lemma Tracks.of_stable (hu : Momentum.Stable u)
    (h : ∀ p, p ∈ U ↔ u (Momentum.of p)) : Tracks U u :=
  fun P => (hu P).mono fun p hp => (h p).trans hp
lemma Tracks.inter (hu : Tracks U u) (hv : Tracks V v) :
    Tracks (U ∩ V) (fun P => u P ∧ v P) :=
  fun P => ((hu P).and (hv P)).mono fun _ hp => and_congr hp.1 hp.2
lemma Tracks.tagged_iff (h : Tracks U u) :
    Tagged A i x U ↔ ∀ P, u P → A.Pass i x P := by
  constructor
  · intro ht P hu
    obtain ⟨_, hp, hp'⟩ := ((h P).and (ht P)).exists
    exact hp' (hp.mpr hu)
  · intro ht P
    exact (h P).mono fun _ hp hmem => ht P (hp.mp hmem)
lemma Tagged.subset (h : Tagged A i x U) (hv : V ⊆ U) :
    Tagged A i x V :=
  fun P => (h P).mono fun _ hp hmem => hp (hv hmem)
lemma Tagged.union (h : Tagged A i x U) (h' : Tagged A i x V) :
    Tagged A i x (U ∪ V) :=
  fun P => ((h P).and (h' P)).mono fun _ hp hmem => Or.elim hmem hp.1 hp.2
lemma Tagged.mul {X Y : Set Plane} {w : Momentum → Prop}
    (hx : Tagged A i x U) (hy : Tagged A j y V)
    (hx' : Tagged A m x Xᶜ) (hy' : Tagged A m y Yᶜ)
    (hw : Tracks W w) (hne : (0 : Plane) ∉ W)
    (hgeom : ∀ p q : Plane, p + q ∈ W → p ∈ X → q ∈ Y → p ∈ U ∧ q ∈ V) :
    Tagged A (i + j) (x * y) W := by
  rw [hw.tagged_iff]
  intro P hp hfail
  obtain ⟨Px, Py, a, b, hadd, ha, hb, _, _, hab⟩ := A.product hfail
  have hwP := (hw P).mono fun _ h => h.mpr hp
  have hn : Px ≠ 0 ∨ Py ≠ 0 := by
    by_contra! h
    rw [h.1, h.2, Momentum.sumsTo_zero_right] at hadd
    rw [hadd, ← Momentum.of_zero, Momentum.rigid_of, eventually_pure] at hwP
    exact hne hwP
  obtain ⟨p, q, ⟨hX, hU⟩, ⟨hY, hV⟩, hW⟩ :=
    hadd.realize ((hx' Px).and (hx Px)) ((hy' Py).and (hy Py)) hwP
  obtain ⟨hp', hq'⟩ := hgeom p q hW
    (of_not_not fun h => hX h (A.spec_subset_last _ ha))
    (of_not_not fun h => hY h (A.spec_subset_last _ hb))
  have hi : i ≤ a := le_of_not_gt fun h => hU hp' (A.spec_mono h ha)
  have hj : j ≤ b := le_of_not_gt fun h => hV hq' (A.spec_mono h hb)
  exact (add_le_add hi hj).not_gt (hab hn)
lemma Window.tracks_band {q : ℕ} {p : Params q} (w : Window p)
    {i : ℕ} (hi : 0 < i) (h : ℕ) :
    Tracks (w.band i h) (fun P => ∃ s : ℝ, P.s = s ∧ s / i ∈ w.trims h) := by
  let L := (w.left + h * (p.B ^ 8)⁻¹) * i
  let R := (w.right - h * (p.B ^ 8)⁻¹) * i
  have hreal (s : ℝ) :
      s / i ∈ w.trims h ↔ ((L : EReal) ≤ s ∧ (s : EReal) ≤ R) := by
    simp only [EReal.coe_le_coe_iff]
    exact and_congr (le_div_iff₀ (by positivity)) (div_le_iff₀ (by positivity))
  intro P
  filter_upwards [Momentum.stableObs_s.ge L P, Momentum.stableObs_s.le R P] with z hl hr
  change ((L : EReal) ≤ (Momentum.of z).s ↔ _) at hl
  change ((Momentum.of z).s ≤ (R : EReal) ↔ _) at hr
  change z 0 / i ∈ w.trims h ↔ _
  rw [hreal, ← Momentum.of_s, hl, hr]
  constructor
  · rintro ⟨hl, hr⟩
    have e : (P.s.toReal : EReal) = P.s :=
      EReal.coe_toReal
        (lt_of_le_of_lt hr (EReal.coe_lt_top _)).ne
        (lt_of_lt_of_le (EReal.bot_lt_coe _) hl).ne'
    exact ⟨_, e.symm, (hreal _).mpr (e.symm ▸ ⟨hl, hr⟩)⟩
  · rintro ⟨s, hs, hb⟩
    rw [hs]
    exact (hreal s).mp hb
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Budget ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
variable {q : ℕ} (p : Params q)
section
lemma kpos : (0 : ℝ) < p.k := Nat.cast_pos.mpr p.k_pos
include p in
lemma qtwo : (2 : ℝ) ≤ q := by exact_mod_cast p.q_ge
include p in
lemma qone : (1 : ℝ) ≤ q := le_trans (by norm_num) (qtwo p)
def taper (a s : ℝ) : ℝ :=
  max (min (p.psi s) (p.B ^ 4 * min (s - (1 + a)) (q - a - s))) 0
variable {a s : ℝ}
lemma taper_nonneg : 0 ≤ taper p a s := le_max_right _ _
lemma taper_pos (h : 0 < taper p a s) :
    1 + a < s ∧ s < q - a ∧ taper p a s ≤ p.psi s := by
  have ht := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  have hm := pos_of_mul_pos_right (lt_min_iff.mp ht).2 (pow_nonneg p.B_pos.le _)
  exact ⟨sub_pos.mp (lt_min_iff.mp hm).1, sub_pos.mp (lt_min_iff.mp hm).2,
    (max_eq_left ht.le).le.trans (min_le_left _ _)⟩
lemma taper_eq (ha : 0 ≤ a) (hs : 1 + a + p.eta / 4 ≤ s)
    (hs' : s ≤ q - a - p.eta / 4) :
    taper p a s = p.psi s := by
  have heta := p.eta_pos
  have hs₁ : 1 ≤ s := by linarith
  have hs₂ : s ≤ q := by linarith
  have hm : p.psi s ≤ p.B ^ 4 * min (s - (1 + a)) (q - a - s) := by
    calc
      _ ≤ (q : ℝ) := (p.psi_upper (by positivity)).trans hs₂
      _ ≤ p.B ^ 4 * (p.eta / 4) := by
        have hB := p.B_ge
        have hBpos := p.B_pos
        rw [Params.eta, show p.B ^ 4 * ((p.B ^ 2)⁻¹ / 4) = p.B ^ 2 / 4 by field_simp]
        nlinarith [p.q_bound]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_min (by linarith) (by linarith))
        (pow_nonneg p.B_pos.le _)
  rw [taper, min_eq_left hm, max_eq_left (p.psi_nonneg hs₁ hs₂)]
lemma taper_bdd (ha : 0 ≤ a) : taper p a s ≤ q := by
  rcases le_or_gt (taper p a s) 0 with h | h
  · exact h.trans (by positivity)
  obtain ⟨hs₁, hs₂, hle⟩ := taper_pos p h
  exact hle.trans ((p.psi_upper (by linarith)).trans (by linarith))
lemma taper_lipschitz (a : ℝ) :
    LipschitzWith ⟨p.B ^ 4, pow_nonneg p.B_pos.le _⟩ (taper p a) := by
  have left := LipschitzWith.id.sub (.const (1 + a))
  have right := (LipschitzWith.const (q - a)).sub .id
  have edge := (lipschitzWith_smul (p.B ^ 4)).comp (left.min right)
  refine ((p.psi_lipschitz.min edge).max (.const 0)).weaken ?_
  rw [add_zero, zero_add, max_self, mul_one]
  refine max_le (max_le ?_ ?_) bot_le
  · change (1 : ℝ) ≤ p.B ^ 4
    exact one_le_pow₀ (le_trans (by norm_num) p.B_ge)
  · change ‖p.B ^ 4‖ ≤ p.B ^ 4
    rw [Real.norm_of_nonneg (pow_nonneg p.B_pos.le _)]
lemma continuous_taper (a : ℝ) : Continuous (taper p a) :=
  (taper_lipschitz p a).continuous
end
def seed (P : Plane) := p.c * taper p 0 (P 0)
def yWall (P : Plane) := max (max (P 0 + P 1) (-p.T * P 0 - P 1)) 0
def bill (P : Plane) := max (seed p P - yWall p P) 0
def rho (P : Plane) :=
  max |P 0| (|P 1| / (p.T + 1)) / p.k
def shell : Set Plane := rho p ⁻¹' Set.Icc 1 q
def baseline (P : Plane) := p.c * p.k * taper p 0 (P 0 / p.k)
def reclaim (P : Plane) :=
  max (baseline p P - max (max (P 0 - P 1) (P 1 - p.T * P 0)) 0) 0
def beta := 1 - 3 * q * p.eta
def band : Set ℝ := Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta)
def target : Set Plane := (rho p ⁻¹' band p) ∩ aperture
def gain : Plane → ℝ :=
  (target p).indicator (fun P => p.c * p.sigma * beta p * P 0)
def wall (P : Plane) := max (-p.W * P 0) 0
def depth (P : Plane) := wall p P + reclaim p P + gain p P
def deficit (P : Plane) := max (P 1 - P 0 - depth p P) 0
def major (P : Plane) :=
  max (P 1 - P 0 - wall p P)
    (max (2 * p.c * P 0 - max (P 0 - P 1) 0) 0)
private lemma B_ge : 1 ≤ p.B := le_trans (by norm_num) p.B_ge
lemma T_ge : 3 ≤ p.T :=
  (le_trans (by norm_num) p.B_ge).trans (le_self_pow₀ (B_ge p) (by decide))
lemma W_ge : 1 ≤ p.W := one_le_pow₀ (B_ge p)
lemma sigma_le : p.sigma ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (B_ge p))
lemma c_le : p.c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (B_ge p))
lemma beta_nonneg : 0 ≤ beta p := by
  rw [beta, Params.eta, sub_nonneg, ← div_eq_mul_inv, div_le_one (pow_pos p.B_pos _)]
  exact le_trans (by linarith [p.q_bound, qtwo p]) (le_self_pow₀ (B_ge p) (by decide))
lemma beta_le : beta p ≤ 1 :=
  sub_le_self _ (mul_nonneg (by positivity) p.eta_pos.le)
lemma endpoints : 1 + 2 * p.eta ≤ q - 2 * p.eta := by
  have : p.eta ≤ 4⁻¹ := inv_anti₀ (by norm_num)
    (le_trans (le_trans (by norm_num) p.B_ge) (le_self_pow₀ (B_ge p) (by decide)))
  linarith [qtwo p]
variable {P : Plane}
lemma band_subset : band p ⊆ Set.Icc 1 q :=
  Set.Icc_subset_Icc (by linarith [p.eta_pos]) (by linarith [p.eta_pos])
lemma rho_pos (h : P ≠ 0) : 0 < rho p P := by
  suffices 0 < max |P 0| (|P 1| / (p.T + 1)) from div_pos this (kpos p)
  rw [lt_max_iff, abs_pos, div_pos_iff_of_pos_right (by linarith [T_ge p]), abs_pos]
  contrapose! h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2
private lemma rho_eq (hs : 0 ≤ P 0) (hr : 0 ≤ P 1)
    (h : P 1 ≤ P 0 * (p.T + 1)) :
    rho p P = P 0 / p.k := by
  rw [rho, abs_of_nonneg hs, abs_of_nonneg hr,
    max_eq_left ((div_le_iff₀ (by linarith [T_ge p])).mpr h)]
lemma rho_smul (a : ℝ) (ha : 0 ≤ a) (P : Plane) : rho p (a • P) = a * rho p P := by
  simp only [rho, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
    mul_div_assoc, ← mul_max_of_nonneg _ _ ha]
lemma target_band (h : P ∈ target p) : P 0 / p.k ∈ band p := by
  obtain ⟨hs, hr, hle⟩ := h.2
  rw [← rho_eq p hs.le (by linarith) (hle.trans (by
    rw [mul_comm (P 0)]
    exact mul_le_mul_of_nonneg_right (by linarith [T_ge p]) hs.le))]
  exact h.1
lemma gain_nonneg : 0 ≤ gain p P :=
  Set.indicator_nonneg (fun _ h =>
    mul_nonneg (mul_nonneg (mul_nonneg p.c_pos.le p.sigma_pos.le) (beta_nonneg p))
      h.2.1.le) _
lemma wall_nonneg : 0 ≤ wall p P := le_max_right _ _
lemma reclaim_nonneg : 0 ≤ reclaim p P := le_max_right _ _
lemma depth_nonneg (P : Plane) : 0 ≤ depth p P :=
  add_nonneg (add_nonneg (wall_nonneg p) (reclaim_nonneg p)) (gain_nonneg p)
lemma reclaim_le : reclaim p P ≤ baseline p P :=
  max_le (sub_le_self _ (le_max_right _ _))
    (mul_nonneg (mul_nonneg p.c_pos.le (kpos p).le) (taper_nonneg p))
private lemma reclaim_pos (h : 0 < reclaim p P) :
    0 < P 0 ∧ P ∈ shell p ∧ reclaim p P ≤ p.c * P 0 - max (P 0 - P 1) 0 := by
  have ht := pos_of_mul_pos_right (h.trans_le (reclaim_le p))
    (mul_nonneg p.c_pos.le (kpos p).le)
  obtain ⟨hs₁, hs₂, hle⟩ := taper_pos p ht
  rw [add_zero] at hs₁
  rw [sub_zero] at hs₂
  have ht₀ : 0 < P 0 / p.k := by positivity
  have hs := (div_pos_iff_of_pos_right (kpos p)).mp ht₀
  have hbase : baseline p P ≤ p.c * P 0 := by
    rw [baseline, mul_assoc, mul_comm (p.k : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (kpos p)).mp (hle.trans (p.psi_upper ht₀.le))) p.c_pos.le
  have hx := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  refine ⟨hs, ?_, ?_⟩
  · have hb := hbase.trans (mul_le_of_le_one_left hs.le (c_le p))
    obtain ⟨hlo, hhi⟩ := max_lt_iff.mp (max_lt_iff.mp ((sub_pos.mp hx).trans_le hb)).1
    change rho p P ∈ Set.Icc 1 (q : ℝ)
    rw [rho_eq p hs.le (by linarith only [hlo]) (by linarith only [hhi])]
    exact ⟨hs₁.le, hs₂.le⟩
  · rw [reclaim, max_eq_left hx.le]
    exact sub_le_sub hbase (max_le_max (le_max_left _ _) le_rfl)
lemma reclaim_support : Function.support (reclaim p) ⊆ shell p :=
  fun _ h => (reclaim_pos p (lt_of_le_of_ne (reclaim_nonneg p) (Ne.symm h))).2.1
lemma reclaim_zero (hs : P 0 ≤ 0) : reclaim p P = 0 :=
  le_antisymm (le_of_not_gt fun h => (reclaim_pos p h).1.not_ge hs) (reclaim_nonneg p)
lemma reclaim_gain_le : reclaim p P + gain p P ≤ major p P := by
  apply le_max_of_le_right
  by_cases ht : P ∈ target p
  · obtain ⟨hs, hr, -⟩ := ht.2
    have hc := mul_nonneg p.c_pos.le hs.le
    have d : max (P 0 - P 1) 0 = 0 := max_eq_right (by linarith)
    have hgain : gain p P ≤ p.c * P 0 := by
      rw [gain, Set.indicator_of_mem ht, mul_assoc p.c]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.c_pos.le
        ((mul_le_of_le_one_left (beta_nonneg p) (sigma_le p)).trans (beta_le p))) hs.le
    apply le_max_of_le_left
    rcases le_or_gt (reclaim p P) 0 with h | h
    · linarith
    · linarith [(reclaim_pos p h).2.2]
  · rw [gain, Set.indicator_of_notMem ht, add_zero]
    rcases le_or_gt (reclaim p P) 0 with h | h
    · exact le_max_of_le_right h
    obtain ⟨hs, -, hb⟩ := reclaim_pos p h
    apply le_max_of_le_left
    linarith [mul_nonneg p.c_pos.le hs.le]
lemma deficit_le (P : Plane) : deficit p P ≤ major p P - (reclaim p P + gain p P) := by
  refine max_le ?_ (sub_nonneg.mpr (reclaim_gain_le p))
  rw [depth, add_assoc, ← sub_sub]
  exact sub_le_sub (le_max_left _ _) le_rfl
lemma depth_wall (hs : P 0 ≤ 0) : depth p P = wall p P := by
  have ht : P ∉ target p := fun h => h.2.1.not_ge hs
  rw [depth, gain, Set.indicator_of_notMem ht, reclaim_zero p hs, add_zero, add_zero]
private lemma wall_zero (hs : 0 ≤ P 0) : wall p P = 0 :=
  max_eq_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.W_pos.le) hs)
lemma depth_baseline (hs : 0 ≤ P 0) (ht : P ∉ target p) : depth p P ≤ baseline p P := by
  rw [depth, gain, Set.indicator_of_notMem ht, wall_zero p hs, add_zero, zero_add]
  exact reclaim_le p
lemma taper_band (hs : P ∈ target p) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ p.eta) :
    taper p a (P 0 / p.k) = p.psi (P 0 / p.k) := by
  obtain ⟨hs₁, hs₂⟩ := target_band p hs
  exact taper_eq p ha (by linarith) (by linarith)
lemma depth_boosted (ht : P ∈ target p) :
    depth p P ≤ p.c * (1 + p.sigma) * p.k * p.psi (P 0 / p.k) := by
  rw [depth, wall_zero p ht.2.1.le, zero_add]
  calc
    _ ≤ baseline p P + p.c * p.sigma * (p.psi (P 0 / p.k) * p.k) := by
      refine add_le_add (reclaim_le p) ?_
      rw [gain, Set.indicator_of_mem ht, mul_assoc (p.c * _)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.c_pos.le p.sigma_pos.le)
      obtain ⟨hl, hu⟩ := band_subset p (target_band p ht)
      rw [← div_le_iff₀ (kpos p), mul_div_assoc]
      exact p.psi_lower hl hu
    _ = _ := by rw [baseline, taper_band p ht le_rfl p.eta_pos.le]; ring
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Cone ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
def coneIntegral : ℝ :=
  ∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Locate ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)
def aff (i : ℕ) (P : Plane) : ℝ :=
  l.A * P 0 + i * l.C - p.kappa * (2 * p.T * P 0 + P 1)
def dev (i : ℕ) (P : Plane) : ℝ := |P 0 / i - l.t0|
def zone (i : ℕ) : Set Plane :=
  {P | l.dev i P < p.w0 ∧ -(2 * p.T) * P 0 ≤ P 1 ∧ P 1 < p.U * P 0}
def strip (i : ℕ) : Set Plane :=
  {P | l.dev i P ≤ (p.B ^ 3)⁻¹ / 2}
def penalty (i : ℕ) (P : Plane) : ℝ :=
  p.B ^ 20 * (l.dev i P - (p.B ^ 3)⁻¹)
theorem aff_add (i j : ℕ) (P Q : Plane) :
    l.aff (i + j) (P + Q) = l.aff i P + l.aff j Q := by
  unfold aff
  push_cast
  simp only [PiLp.add_apply]
  ring
variable {l} {i j : ℕ} {P Q : Plane}
private theorem dev_eq (hi : 1 ≤ i) :
    l.dev i P = |P 0 - i * l.t0| / i := by
  have h : 0 < (i : ℝ) := by positivity
  unfold dev
  rw [← abs_of_pos h, ← abs_div]
  rw [abs_of_pos h, sub_div, mul_div_cancel_left₀ _ h.ne']
theorem add_mem_zone (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hP : P ∈ l.zone i) (hQ : Q ∈ l.zone j) :
    P + Q ∈ l.zone (i + j) := by
  rcases hP with ⟨hP, h₁, h₂⟩
  rcases hQ with ⟨hQ, h₃, h₄⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [dev_eq (by omega), div_lt_iff₀ (by positivity)]
    rw [dev_eq hi, div_lt_iff₀ (by positivity)] at hP
    rw [dev_eq hj, div_lt_iff₀ (by positivity)] at hQ
    rw [PiLp.add_apply, Nat.cast_add, add_mul, add_sub_add_comm, mul_add]
    exact (abs_add_le ..).trans_lt (add_lt_add hP hQ)
  · simp only [PiLp.add_apply]; linarith
  · simp only [PiLp.add_apply]; linarith
private theorem three_w0_le : 3 * p.w0 ≤ (p.B ^ 3)⁻¹ / 2 := by
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  rw [Params.w0, ← div_eq_mul_inv, inv_eq_one_div, div_div,
    div_le_div_iff₀ (pow_pos p.B_pos _) (by positivity), one_mul]
  calc 3 * (p.B ^ 3 * 2) = 6 * p.B ^ 3 := by ring
    _ ≤ p.B ^ 12 * p.B ^ 3 :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
    _ = p.B ^ 15 := by rw [← pow_add]
private theorem in_band (h : l.dev i P < 2 * (p.B ^ 3)⁻¹) :
    P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) := by
  have hle : 2 * (p.B ^ 3)⁻¹ ≤ p.eta / 2 := by
    rw [Params.eta, ← div_eq_mul_inv, inv_eq_one_div, div_div,
      div_le_div_iff₀ (pow_pos p.B_pos _) (mul_pos (pow_pos p.B_pos _) two_pos)]
    calc 2 * (p.B ^ 2 * 2) = 4 * p.B ^ 2 := by ring
      _ ≤ p.B * p.B ^ 2 := mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) (by positivity)
      _ = 1 * p.B ^ 3 := by ring
  have hd : |P 0 / i - l.t0| < p.eta / 2 := h.trans_le hle
  obtain ⟨lo, hi⟩ := abs_lt.mp hd
  exact ⟨by linarith [l.t0_mem.1], by linarith [l.t0_mem.2]⟩
theorem zone_strip : l.zone i ⊆ l.strip i := by
  rintro P ⟨h, -⟩
  exact le_trans h.le (by linarith [three_w0_le (p := p), p.w0_pos])
theorem zone_band (h : P ∈ l.zone i) : P 0 / i ∈ Set.Icc 1 (q : ℝ) := by
  obtain ⟨_, _⟩ := in_band (h.1.trans_le
    (by linarith [three_w0_le (p := p), p.w0_pos, inv_pos.mpr (pow_pos p.B_pos 3)]))
  exact ⟨by linarith [p.eta_pos], by linarith [p.eta_pos]⟩
theorem strip_penalty (h : P ∈ l.strip i) : p.B ^ 4 ≤ -l.penalty i P := by
  unfold penalty
  change l.dev i P ≤ _ at h
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h1 : (p.B ^ 3)⁻¹ / 2 ≤ -(l.dev i P - (p.B ^ 3)⁻¹) := by linarith
  have h2 : p.B ^ 20 * (p.B ^ 3)⁻¹ = p.B ^ 17 := by
    rw [show p.B ^ 20 = p.B ^ 17 * p.B ^ 3 by ring,
      mul_inv_cancel_right₀ (pow_ne_zero _ p.B_pos.ne')]
  have h3 : 2 * p.B ^ 4 ≤ p.B ^ 17 := calc
    2 * p.B ^ 4 ≤ p.B ^ 13 * p.B ^ 4 :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
    _ = p.B ^ 17 := by rw [← pow_add]
  have h4 : p.B ^ 20 * ((p.B ^ 3)⁻¹ / 2) ≤ p.B ^ 20 * -(l.dev i P - (p.B ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith [show p.B ^ 20 * ((p.B ^ 3)⁻¹ / 2) = p.B ^ 17 / 2 by rw [← mul_div_assoc, h2],
    show -(p.B ^ 20 * (l.dev i P - (p.B ^ 3)⁻¹)) = p.B ^ 20 * -(l.dev i P - (p.B ^ 3)⁻¹) by ring]
theorem hz_one {x : ℝ} (hi : 1 ≤ i) (hx : 1 ≤ x / i) : 1 ≤ x :=
  le_trans (by simpa using (show (1 : ℝ) ≤ i from by exact_mod_cast hi))
    ((le_div_iff₀ (by positivity)).mp hx)
theorem zone_one (hi : 1 ≤ i) (h : P ∈ l.zone i) : 1 ≤ P 0 :=
  hz_one hi (zone_band h).1
theorem slope_decomp (hi : 1 ≤ i) :
    l.aff i P = i * (l.A * (P 0 / i) + l.C) -
      p.kappa * (2 * p.T * P 0 + P 1) := by
  have h : 0 < (i : ℝ) := by positivity
  unfold aff
  field_simp
private theorem aff_support (hi : 1 ≤ i) (hin : P 0 / i ∈ Set.Icc 1 (q : ℝ)) :
    l.aff i P + p.kappa * (2 * p.T * P 0 + P 1) ≤ i * p.psi (P 0 / i) := by
  rw [slope_decomp hi, sub_add_cancel]
  exact mul_le_mul_of_nonneg_left (l.support _ hin) (by positivity)
theorem zone_aff (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) :
    l.aff i P ≤ p.B ^ 2 := by
  have hin := zone_band h
  have htilt : 0 ≤ p.kappa * (2 * p.T * P 0 + P 1) :=
    mul_nonneg p.kappa_pos.le (by linarith [h.2.1])
  apply le_trans ((le_add_of_nonneg_right htilt).trans (aff_support hi hin))
  have hψ : p.psi (P 0 / i) ≤ q := p.psi_cover.1 _ hin
  calc (i : ℝ) * p.psi (P 0 / i)
      ≤ i * q := mul_le_mul_of_nonneg_left hψ (by positivity)
    _ ≤ p.B * p.B :=
      mul_le_mul (le_trans (by exact_mod_cast hik) p.k_le) p.q_le (by positivity) p.B_pos.le
    _ = p.B ^ 2 := by ring
private theorem tilt_horiz : p.kappa * p.T = p.sigma :=
  div_mul_cancel₀ _ p.T_pos.ne'
private theorem aff_global :
    l.aff i P ≤ |P 0| + p.kappa * max 0 (-p.T * P 0 - P 1) := by
  have hs : |l.A - p.sigma| ≤ 1 := by
    have : p.sigma ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [p.B_ge]))
    rw [abs_le]
    exact ⟨by linarith [l.A_mem.1], by linarith [l.A_mem.2, p.sigma_pos]⟩
  calc
    _ = (l.A - p.sigma) * P 0 + i * l.C + p.kappa * (-p.T * P 0 - P 1) := by
      unfold aff
      rw [← tilt_horiz]
      ring
    _ ≤ _ := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left (le_max_right ..) p.kappa_pos.le)
      apply le_trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) l.C_nonpos))
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hs
private theorem penalty_far (hi : 1 ≤ i) (hik : i ≤ p.k)
    (h : 2 * (p.B ^ 3)⁻¹ ≤ l.dev i P) :
    |P 0| + p.zeta ≤ l.penalty i P := by
  have hx : |P 0| ≤ i * (l.dev i P + q) := by
    have ht : |l.t0| ≤ q := by
      rw [abs_of_pos (by linarith [l.t0_mem.1, p.eta_pos])]
      linarith [l.t0_mem.2, p.eta_pos]
    rw [dev_eq hi, mul_add, mul_div_cancel₀ _ (by positivity)]
    have := abs_add_le (P 0 - i * l.t0) (i * l.t0)
    rw [sub_add_cancel, abs_mul, Nat.abs_cast] at this
    exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))
  unfold penalty
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hi_le : (i : ℝ) ≤ p.B := le_trans (by exact_mod_cast hik) p.k_le
  have hdev0 : 0 ≤ l.dev i P := abs_nonneg _
  have hx' : |P 0| ≤ p.B * l.dev i P + p.B ^ 2 := calc
    |P 0| ≤ i * (l.dev i P + q) := hx
    _ = i * l.dev i P + i * q := mul_add _ _ _
    _ ≤ p.B * l.dev i P + p.B * p.B :=
      add_le_add (mul_le_mul_of_nonneg_right hi_le hdev0)
        (mul_le_mul hi_le p.q_le (by positivity) p.B_pos.le)
    _ = p.B * l.dev i P + p.B ^ 2 := by ring
  have hz : p.zeta ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
  have h4B : 4 * p.B ≤ p.B ^ 20 := calc
    4 * p.B ≤ p.B ^ 19 * p.B :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) p.B_pos.le
    _ = p.B ^ 20 := by ring
  have hB20 : p.B ^ 20 * (p.B ^ 3)⁻¹ = p.B ^ 17 := by
    rw [show p.B ^ 20 = p.B ^ 17 * p.B ^ 3 by ring,
      mul_inv_cancel_right₀ (pow_ne_zero _ p.B_pos.ne')]
  have hconst : 2 * (p.B ^ 2 + 1) ≤ p.B ^ 17 := by
    have h2le : 2 ≤ p.B ^ 2 := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
    have h4 : 4 * p.B ^ 2 ≤ p.B ^ 17 := calc
      4 * p.B ^ 2 ≤ p.B ^ 15 * p.B ^ 2 :=
        mul_le_mul_of_nonneg_right
          (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
      _ = p.B ^ 17 := by rw [← pow_add]
    linarith
  have hd1 : p.B ^ 20 / 2 * (l.dev i P / 2) ≤ p.B ^ 20 / 2 * (l.dev i P - (p.B ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hd2 : p.B ^ 20 / 2 * (p.B ^ 3)⁻¹ ≤ p.B ^ 20 / 2 * (l.dev i P - (p.B ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hd3 : p.B * l.dev i P ≤ p.B ^ 20 / 2 * (l.dev i P / 2) := by
    have := mul_le_mul_of_nonneg_right h4B hdev0
    linarith
  linarith [show p.B ^ 20 / 2 * (p.B ^ 3)⁻¹ = p.B ^ 17 / 2 by rw [div_mul_eq_mul_div, hB20]]
theorem locate (hi : 1 ≤ i) (hik : i ≤ p.k) {d : ℝ}
    (hwall : p.W * max 0 (-p.T * P 0 - P 1) ≤ d)
    (hband : P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) →
      i * p.psi (P 0 / i) ≤ d)
    (hshallow : d + max 0 (l.penalty i P) < l.aff i P + p.zeta) :
    l.aff i P ≤ d + max 0 (l.penalty i P) ∧ P ∈ l.zone i := by
  have hnear : l.dev i P < 2 * (p.B ^ 3)⁻¹ := by
    by_contra! h
    have hpaid := (penalty_far hi hik h).trans (le_max_right 0 _)
    have hpaid' : p.kappa * max 0 (-p.T * P 0 - P 1) ≤ d := by
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      have hkW : p.kappa ≤ p.W :=
        ((div_le_one p.T_pos).mpr
          ((inv_le_one_of_one_le₀ (one_le_pow₀ hB1)).trans (one_le_pow₀ hB1))).trans
          (one_le_pow₀ hB1)
      exact le_trans (mul_le_mul_of_nonneg_right hkW (le_max_left ..)) hwall
    linarith [aff_global (l := l) (i := i) (P := P)]
  have hs : d < l.aff i P + p.zeta :=
    lt_of_le_of_lt (le_add_of_nonneg_right (le_max_left ..)) hshallow
  have hin := in_band hnear
  specialize hband hin
  have hin' : P 0 / i ∈ Set.Icc 1 (q : ℝ) :=
    ⟨by linarith [hin.1, p.eta_pos], by linarith [hin.2, p.eta_pos]⟩
  have hone := hz_one hi hin'.1
  have hlo : -(2 * p.T) * P 0 ≤ P 1 := by
    by_contra! h
    have hwall' : p.T * P 0 ≤ max 0 (-p.T * P 0 - P 1) :=
      le_trans (by linarith) (le_max_right ..)
    refine (not_le_of_gt hs) (le_trans ?_ hwall)
    refine le_trans (add_le_add aff_global le_rfl) ?_
    rw [abs_of_pos (by linarith : 0 < P 0)]
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hM : 0 ≤ max 0 (-p.T * P 0 - P 1) := le_max_left ..
    have hP : P 0 ≤ max 0 (-p.T * P 0 - P 1) :=
      (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hB1)).trans hwall'
    have hz : p.zeta ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
    have hk : p.kappa ≤ 1 :=
      (div_le_one p.T_pos).mpr ((inv_le_one_of_one_le₀ (one_le_pow₀ hB1)).trans (one_le_pow₀ hB1))
    have h3W : 3 ≤ p.W := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
    linarith [mul_le_mul_of_nonneg_right hk hM, mul_le_mul_of_nonneg_right h3W hM]
  have htn : 0 ≤ p.kappa * (2 * p.T * P 0 + P 1) :=
    mul_nonneg p.kappa_pos.le (by linarith)
  have htilt := (aff_support (l := l) hi hin').trans hband
  constructor
  · linarith [le_max_left (0 : ℝ) (l.penalty i P)]
  refine ⟨?_, hlo, ?_⟩
  · by_contra! h
    have hgap := l.gap _ hin' h
    have hbad : l.aff i P + p.zeta ≤ i * p.psi (P 0 / i) := by
      have hζ := p.zeta_pos
      have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
      rw [slope_decomp hi]
      linear_combination (i : ℝ) * hgap + p.zeta * hi' + htn
    exact (not_le_of_gt hs) (hbad.trans hband)
  · have hr : P 1 < p.zeta / p.kappa := by
      rw [lt_div_iff₀ p.kappa_pos]
      have : 0 ≤ p.kappa * (2 * p.T * P 0) := by
        have := p.kappa_pos
        have := p.T_pos
        positivity
      linarith
    refine hr.trans_le ?_
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hzk : p.zeta / p.kappa = p.B ^ 125 := by
      rw [Params.zeta, Params.kappa, Params.sigma, Params.T]
      have hB0 : p.B ≠ 0 := p.B_pos.ne'
      field_simp
    rw [hzk]
    exact (pow_le_pow_right₀ hB1 (by decide) : p.B ^ 125 ≤ p.U).trans
      (le_mul_of_one_le_right p.U_pos.le hone)
def ctrl (p : Params q) (P : Plane) := p.B ^ 6000 * (|P 0| + max (-P 1) 0)
def ctrlZone (p : Params q) : Set Plane :=
  {P | ctrl p P < p.B ^ 4}
private theorem aff_ctrl :
    l.aff 0 P ≤ 2 * (|P 0| + max (-P 1) 0) := by
  calc
    _ ≤ _ := aff_global
    _ ≤ |P 0| + p.kappa * (p.T * |P 0| + max (-P 1) 0) := by
      apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ p.kappa_pos.le)
      have hT := p.T_pos
      refine max_le (add_nonneg (mul_nonneg hT.le (abs_nonneg _)) (le_max_right ..)) ?_
      rw [neg_mul, ← mul_neg, sub_eq_add_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left (neg_le_abs _) hT.le) (le_max_left ..)
    _ ≤ _ := by
      rw [mul_add, ← mul_assoc, tilt_horiz]
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      have hσ : p.sigma ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
      have hκ : p.kappa ≤ 2 :=
        ((div_le_one p.T_pos).mpr (hσ.trans (one_le_pow₀ hB1))).trans (by norm_num)
      linear_combination |P 0| * hσ + (max (-P 1) 0) * hκ
theorem ctrl_dominates : l.aff 0 P ≤ ctrl p P :=
  le_trans aff_ctrl (mul_le_mul_of_nonneg_right
    (le_trans (by linarith [p.B_ge]) (le_self_pow₀ (by linarith [p.B_ge]) (by decide)))
    (by positivity))
theorem ctrl_dominates' (h : P ∉ ctrlZone p) :
    l.aff 0 P + p.zeta ≤ ctrl p P := by
  apply le_trans (add_le_add aff_ctrl le_rfl)
  have hc : p.B ^ 4 ≤ ctrl p P := le_of_not_gt h
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hnn : 0 ≤ |P 0| + max (-P 1) 0 := by positivity
  have h1 : 4 ≤ p.B ^ 6000 := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
  have h2 : 2 * (|P 0| + max (-P 1) 0) ≤ ctrl p P / 2 := by
    have := mul_le_mul_of_nonneg_right h1 hnn
    unfold ctrl
    linarith
  have hz : p.zeta ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
  have h4 : 2 ≤ p.B ^ 4 := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
  linarith
private theorem ctrl_small (h : P ∈ ctrlZone p) : |P 0| ≤ p.w0 := by
  change ctrl p P < _ at h
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h1 : p.B ^ 19 * |P 0| ≤ p.B ^ 4 := calc
    p.B ^ 19 * |P 0| ≤ p.B ^ 6000 * |P 0| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by decide)) (abs_nonneg _)
    _ ≤ p.B ^ 6000 * (|P 0| + max (-P 1) 0) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right ..)) (by positivity)
    _ ≤ p.B ^ 4 := h.le
  rw [Params.w0, ← one_div, le_div_iff₀ (pow_pos p.B_pos _)]
  have hmul : |P 0| * p.B ^ 15 * p.B ^ 4 ≤ 1 * p.B ^ 4 := by
    linarith [show p.B ^ 19 * |P 0| = |P 0| * p.B ^ 15 * p.B ^ 4 by ring]
  exact le_of_mul_le_mul_right hmul (pow_pos p.B_pos 4)
private theorem ctrl_aff (h : P ∈ ctrlZone p) : l.aff 0 P ≤ 1 := by
  apply le_trans aff_ctrl
  change ctrl p P < _ at h
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h2 : 2 * p.B ^ 4 ≤ p.B ^ 6000 := calc
    2 * p.B ^ 4 ≤ p.B ^ 5996 * p.B ^ 4 :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
    _ = p.B ^ 6000 := by rw [← pow_add]
  have hmul : 2 * (|P 0| + max (-P 1) 0) * p.B ^ 4 ≤ 1 * p.B ^ 4 := calc
    2 * (|P 0| + max (-P 1) 0) * p.B ^ 4 = 2 * p.B ^ 4 * (|P 0| + max (-P 1) 0) := by ring
    _ ≤ p.B ^ 6000 * (|P 0| + max (-P 1) 0) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ 1 * p.B ^ 4 := by simpa [ctrl] using h.le
  exact le_of_mul_le_mul_right hmul (pow_pos p.B_pos 4)
def buffer (l : Tangent p p.psi) (i : ℕ) : Set Plane :=
  {P | l.dev i P ≤ 2 * p.w0 ∧ l.aff i P ≤ 1 + p.B ^ 2}
private theorem dev_shift (hi : 1 ≤ i) :
    |l.dev i (P + Q) - l.dev i Q| ≤ |P 0| := by
  apply (abs_abs_sub_abs_le_abs_sub ..).trans
  rw [sub_sub_sub_cancel_right, PiLp.add_apply, add_div, add_sub_cancel_right, abs_div,
    Nat.abs_cast]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast hi)
theorem ctrl_add_buffer (hi : 1 ≤ i) (hik : i ≤ p.k)
    (hc : P ∈ ctrlZone p) (hQ : Q ∈ l.zone i) : P + Q ∈ l.buffer i := by
  constructor
  · have := (dev_shift (l := l) (Q := Q) hi).trans (ctrl_small hc)
    linarith [hQ.1, (abs_le.mp this).2]
  · have he := aff_add l 0 i P Q
    rw [zero_add] at he
    rw [he]
    exact add_le_add (ctrl_aff hc) (zone_aff hi hik hQ)
private theorem zero_ctrlZone : (0 : Plane) ∈ ctrlZone p := by
  have := p.B_pos
  simp [ctrlZone, ctrl, pow_pos this]
theorem zone_buffer (hi : 1 ≤ i) (hik : i ≤ p.k) : l.zone i ⊆ l.buffer i :=
  fun P h => zero_add P ▸ ctrl_add_buffer hi hik zero_ctrlZone h
theorem buffer_shift (hi : 1 ≤ i) (hc : P ∈ ctrlZone p)
    (h : P + Q ∈ l.buffer i) : Q ∈ l.strip i := by
  have := (dev_shift (l := l) (Q := Q) hi).trans (ctrl_small hc)
  have hQ : l.dev i Q ≤ 3 * p.w0 := by
    linarith [h.1, (abs_le.mp this).1]
  exact hQ.trans three_w0_le
theorem buffer_strip : l.buffer i ⊆ l.strip i :=
  fun _ h => h.1.trans (by linarith [three_w0_le (p := p), p.w0_pos])
theorem buffer_paid (h : P ∈ l.buffer i) : l.aff i P + p.zeta ≤ p.B ^ 4 := by
  refine le_trans (add_le_add h.2 le_rfl) ?_
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hz : p.zeta ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
  have h2 : 2 ≤ p.B ^ 2 := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
  have h4 : 2 * p.B ^ 2 ≤ p.B ^ 4 := calc
    2 * p.B ^ 2 ≤ p.B ^ 2 * p.B ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = p.B ^ 4 := by ring
  linarith
theorem zone_paid (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) :
    l.aff i P + p.zeta ≤ p.B ^ 4 :=
  buffer_paid (zone_buffer hi hik h)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Grades ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}
abbrev Vec (D : Depth q E) (n : ℕ) := Fin n → D.A
def Deep (p : Params q) (x : Vec D n) (f : Plane → ℝ) : Prop :=
  ∀ a, D.Has (x a) (fun P => p.c * f P)
variable {x y z : Vec D n} {f g : Plane → ℝ}
namespace Deep
theorem zero : Deep p (0 : Vec D n) f :=
  fun _ => D.zero _
theorem bot : Deep p x 0 := by
  simpa only [Deep, Pi.zero_apply, mul_zero] using! fun a => D.bottom (x a)
theorem mono (hx : Deep p x f) (h : ∀ P, g P ≤ f P) : Deep p x g :=
  fun a => (hx a).mono fun P => mul_le_mul_of_nonneg_left (h P) p.c_pos.le
theorem sup (hx : Deep p x f) (hx' : Deep p x g) :
    Deep p x (fun P => max (f P) (g P)) :=
  fun a => ((hx a).sup (hx' a)).mono fun _ =>
    (mul_max_of_nonneg _ _ p.c_pos.le).le
theorem neg (hx : Deep p x f) : Deep p (-x) f :=
  fun a => (hx a).neg
theorem add (hx : Deep p x f) (hy : Deep p y f) : Deep p (x + y) f :=
  fun a => (hx a).add_same (hy a)
theorem sub (hx : Deep p x f) (hy : Deep p y f) : Deep p (x - y) f :=
  fun a => (hx a).sub_same (hy a)
theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ i ∈ s, Deep p (x i) f) : Deep p (∑ i ∈ s, x i) f := by
  intro a
  rw [Finset.sum_apply]
  exact Depth.sum fun i hi => h i hi a
theorem conv {e : Plane → ℝ} (hx : Deep p x f) (hy : Deep p y g)
    (h : ∀ P Q, e (P + Q) ≤ f P + g Q) : Deep p (x * y) e := by
  intro a
  refine (hx a).mul (hy a) fun P Q => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h P Q) p.c_pos.le
end Deep
def cap (p : Params q) (S : Set Plane) : Plane → ℝ :=
  S.indicator fun _ => p.B ^ 4
abbrev High (p : Params q) (x : Vec D n) (S : Set Plane) : Prop :=
  Deep p x (cap p S)
variable {S T U : Set Plane} {P : Plane}
theorem cap_on (h : P ∈ S) : cap p S P = p.B ^ 4 :=
  Set.indicator_of_mem h _
theorem cap_off (h : P ∉ S) : cap p S P = 0 :=
  Set.indicator_of_notMem h _
theorem cap_nonneg : 0 ≤ cap p S P := by
  by_cases h : P ∈ S
  · rw [cap_on h]; positivity
  · exact (cap_off h).ge
theorem Deep.high (hx : Deep p x f) (h : ∀ P ∈ S, p.B ^ 4 ≤ f P) : High p x S := by
  refine (hx.sup bot).mono fun P => ?_
  by_cases hs : P ∈ S
  · rw [cap_on hs]
    exact le_max_of_le_left (h P hs)
  · rw [cap_off hs]
    exact le_max_right _ _
namespace High
theorem restrict (hx : High p x S) (h : T ⊆ S) : High p x T :=
  hx.high fun _ ht => (cap_on (h ht)).ge
theorem union (hx : High p x S) (hx' : High p x T) : High p x (S ∪ T) :=
  (hx.sup hx').high fun _ h =>
    h.elim (fun hs => le_max_of_le_left (cap_on hs).ge)
      (fun ht => le_max_of_le_right (cap_on ht).ge)
theorem mul (hx : High p x S) (hy : High p y T)
    (h : ∀ P Q, P + Q ∈ U → P ∈ S ∨ Q ∈ T) : High p (x * y) U := by
  refine hx.conv hy fun P Q => ?_
  by_cases hu : P + Q ∈ U
  · rw [cap_on hu]
    rcases h P Q hu with hs | ht
    · rw [cap_on hs]
      exact le_add_of_nonneg_right cap_nonneg
    · rw [cap_on ht]
      exact le_add_of_nonneg_left cap_nonneg
  · rw [cap_off hu]
    exact add_nonneg cap_nonneg cap_nonneg
end High
open scoped Classical in
def ask (l : Tangent p p.psi) (i : ℕ) (S : Set Plane) (P : Plane) : ℝ :=
  if P ∈ S then l.aff i P else l.aff i P + p.zeta
abbrev Tight (l : Tangent p p.psi) (i : ℕ) (x : Vec D n) (S : Set Plane) : Prop :=
  Deep p x (l.ask i S)
variable {i j : ℕ}
theorem ask_on (h : P ∈ S) : l.ask i S P = l.aff i P := if_pos h
theorem ask_off (h : P ∉ S) : l.ask i S P = l.aff i P + p.zeta := if_neg h
theorem aff_le_ask : l.aff i P ≤ l.ask i S P := by
  unfold ask
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right p.zeta_pos.le
theorem ask_le : l.ask i S P ≤ l.aff i P + p.zeta := by
  unfold ask
  split
  · exact le_add_of_nonneg_right p.zeta_pos.le
  · exact le_rfl
namespace Tight
theorem enlarge (hx : l.Tight i x S) (h : S ⊆ T) : l.Tight i x T := by
  refine hx.mono fun P => ?_
  by_cases ht : P ∈ T
  · rw [ask_on ht]
    exact aff_le_ask
  · rw [ask_off (mt (@h P) ht)]
    exact ask_le
theorem univ (hx : l.Tight i x S) : l.Tight i x Set.univ :=
  hx.enlarge (Set.subset_univ _)
theorem inter (hx : l.Tight i x S) (hx' : l.Tight i x T) : l.Tight i x (S ∩ T) := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · apply le_max_of_le_right
    by_cases ht : P ∈ T
    · rw [ask_on (Set.mem_inter hs ht)]
      exact aff_le_ask
    · rw [ask_off ht]
      exact ask_le
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le
theorem add (hx : l.Tight i x S) (hy : l.Tight i y S) : l.Tight i (x + y) S :=
  Deep.add hx hy
theorem sub (hx : l.Tight i x S) (hy : l.Tight i y S) : l.Tight i (x - y) S :=
  Deep.sub hx hy
theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ a ∈ s, l.Tight i (x a) S) : l.Tight i (∑ a ∈ s, x a) S :=
  Deep.sum h
theorem mul (hx : l.Tight i x S) (hy : l.Tight j y T)
    (h : ∀ P ∈ S, ∀ Q ∈ T, P + Q ∈ U) : l.Tight (i + j) (x * y) U := by
  refine hx.conv hy fun P Q => ?_
  by_cases hs : P ∈ S
  · by_cases ht : Q ∈ T
    · rw [ask_on (h _ hs _ ht), aff_add]
      exact add_le_add aff_le_ask aff_le_ask
    · refine ask_le.trans ?_
      rw [ask_off ht, aff_add, add_assoc]
      exact add_le_add aff_le_ask le_rfl
  · refine ask_le.trans ?_
    rw [ask_off hs, aff_add, add_right_comm]
    exact add_le_add le_rfl aff_le_ask
theorem cut (hx : l.Tight i x S) (hx' : High p x T)
    (h : ∀ P ∈ S, P ∉ U → P ∈ T ∧ l.aff i P + p.zeta ≤ p.B ^ 4) :
    l.Tight i x U := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · by_cases hu : P ∈ U
    · rw [ask_on hu]
      exact le_max_of_le_left aff_le_ask
    obtain ⟨ht, hle⟩ := h P hs hu
    rw [cap_on ht]
    exact le_max_of_le_right (ask_le.trans hle)
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le
end Tight
structure Cong (l : Tangent p p.psi) (i : ℕ) (x y : Vec D n) : Prop where
  grade : l.Tight i x Set.univ
  err : l.Tight i (x - y) ∅
theorem Tight.reflCong (hx : l.Tight i x S) : l.Cong i x x :=
  ⟨hx.univ, by rw [sub_self]; exact Deep.zero⟩
theorem Tight.patch (hx : l.Tight i x S) (hy : l.Tight i y S)
    (h : ∀ P ∈ S, l.aff i P + p.zeta ≤ p.B ^ 4) (hdiff : High p (x - y) S) :
    l.Cong i x y :=
  ⟨hx.univ, (hx.sub hy).cut hdiff fun P hs _ => ⟨hs, h P hs⟩⟩
namespace Cong
theorem tight (h : l.Cong i x y) (hx : l.Tight i x S) : l.Tight i y S := by
  simpa only [sub_sub_cancel] using hx.sub (h.err.enlarge (Set.empty_subset S))
theorem symm (h : l.Cong i x y) : l.Cong i y x :=
  ⟨h.tight h.grade, by simpa only [neg_sub] using h.err.neg⟩
theorem trans (h : l.Cong i x y) (h' : l.Cong i y z) : l.Cong i x z :=
  ⟨h.grade, by simpa only [sub_add_sub_cancel] using h.err.add h'.err⟩
variable {x' y' : Vec D n}
theorem sub (h : l.Cong i x x') (h' : l.Cong i y y') : l.Cong i (x - y) (x' - y') :=
  ⟨h.grade.sub h'.grade, by rw [sub_sub_sub_comm]; exact h.err.sub h'.err⟩
theorem mul (h : l.Cong i x x') (h' : l.Cong j y y') :
    l.Cong (i + j) (x * y) (x' * y') := by
  refine ⟨h.grade.mul h'.grade (by simp), ?_⟩
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  exact Tight.add (h.err.mul h'.grade (by simp)) (h.symm.grade.mul h'.err (by simp))
theorem sum {ι : Type*} {s : Finset ι} {x y : ι → Vec D n}
    (h : ∀ a ∈ s, l.Cong i (x a) (y a)) :
    l.Cong i (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  refine ⟨Tight.sum fun a ha => (h a ha).grade, ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Tight.sum fun a ha => (h a ha).err
end Cong
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.PsiPL ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {q : ℕ} (p : Params q)
lemma psi_isPL {f : Plane → ℝ} (hf : IsPL f) :
    IsPL (fun P => p.psi (f P)) := by
  obtain ⟨s, hs, a, b, eq⟩ := p.psi_isMax
  let F : PL := ⟨f, hf⟩
  let g := s.sup' hs (fun i => a i • F + PL.const (b i))
  convert g.isPL using 1
  ext
  simp [g, eq, F]
def psiPL (f : PL) : PL :=
  ⟨fun P => p.psi (f P), p.psi_isPL f.isPL⟩
@[simp] lemma psiPL_apply (f : PL) (P : Plane) :
    p.psiPL f P = p.psi (f P) := rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Split ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}
def lift (D : Depth q E) : Sig n E (ZMod q) →+* Vec D n :=
  D.ι.toRingHom.compLeft (Fin n)
structure Ready (p : Params q) (D : Depth q E) (i : ℕ) (x : Sig n E (ZMod q)) : Prop where
  pos : 1 ≤ i
  le : i ≤ p.k
  profile : ∃ f, Deep p (lift D x) f ∧
    (∀ P : Plane, p.W * max 0 (-p.T * P 0 - P 1) ≤ f P) ∧
    ∀ P : Plane, P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) →
      i * p.psi (P 0 / i) ≤ f P
def off (b : p.Bin) : Set Plane :=
  {P | P ∉ b.sector ∧ p.B ^ 4 ≤ p.W * ‖P‖}
variable (l) {i : ℕ} {x : Sig n E (ZMod q)}
theorem penalty_isPL (i : ℕ) : IsPL (l.penalty i) := by
  have hx : IsPL (fun P => P 0) := by
    convert IsPL.pair ⟨PiLp.single 2 0 1, 0⟩ using 1
    ext
    simp [EuclideanSpace.inner_single_left]
  let t := (i : ℝ)⁻¹ • PL.mk _ hx - PL.const l.t0
  let f := (p.B ^ 20) • ((t ⊔ -t) - PL.const ((p.B ^ 3)⁻¹))
  convert f.isPL using 1
  ext
  simp [f, t, penalty, dev, div_eq_inv_mul, abs_eq_max_neg]
private theorem split {f : Plane → ℝ} (hx : Deep p (lift D x) f) (i : ℕ) :
    ∃ y, Deep p y (fun P => f P + max 0 (l.penalty i P)) ∧
         Deep p (lift D x - y) (fun P => f P + max 0 (-l.penalty i P)) := by
  let g := PL.mk _ (l.penalty_isPL i)
  let L := p.c • (0 ⊔ g)
  let R := p.c • (0 ⊔ -g)
  have h : ∀ P : Plane, min (L P) (R P) ≤ 0 := by
    intro P
    rcases le_total (g P) 0 with h | h
    · exact min_le_of_left_le (by simp [L, h])
    · exact min_le_of_right_le (by simp [R, h])
  choose y hy hy' using fun a => D.split (x := x a) (hx a) L R h
  exact ⟨y, fun a => (hy a).mono fun _ => (mul_add ..).le,
    fun a => (hy' a).mono fun _ => (mul_add ..).le⟩
private theorem combine (p : Params q) (x : Vec D n) :
    ∃ S, High p x S ∧ ∀ b : p.Bin, High p x (off b) → off b ⊆ S := by
  classical
  suffices ∀ s : Finset p.Bin, ∃ S, High p x S ∧ ∀ b ∈ s, High p x (off b) → off b ⊆ S from
    by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Deep.bot.high (by simp), by simp⟩
  | @insert b s _ ih =>
    obtain ⟨S, hS, hb⟩ := ih
    by_cases h : High p x (off b)
    · refine ⟨_, h.union hS, fun b' hb' h' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact Set.subset_union_left
      · exact (hb b' hb' h').trans Set.subset_union_right
    · refine ⟨S, hS, fun b' hb' h' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact (h h').elim
      · exact hb b' hb' h'
private theorem exists_rep (D : Depth q E) (i : ℕ) (x : Sig n E (ZMod q)) :
    ∃ y, Ready p D i x →
      l.Tight i y (l.zone i) ∧
      High p (lift D x - y) (l.strip i) ∧
      ∀ b : p.Bin, High p (lift D x) (off b) → High p y (off b) := by
  by_cases hx : Ready p D i x
  swap
  · exact ⟨0, fun h => (hx h).elim⟩
  obtain ⟨f, hf, hwall, hband⟩ := hx.profile
  obtain ⟨S, hS, hall⟩ := combine p (lift D x)
  obtain ⟨y, hy, hy'⟩ := split l (hf.sup hS) i
  refine ⟨y, fun _ => ⟨hy.mono fun P => ?_, hy'.high fun P hP => ?_, fun b hb => ?_⟩⟩
  · refine le_trans ?_ (add_le_add (le_max_left ..) le_rfl)
    rcases lt_or_ge (f P + max 0 (l.penalty i P)) (l.aff i P + p.zeta) with h | h
    · obtain ⟨ha, hP⟩ := locate hx.pos hx.le (hwall P) (hband P) h
      exact (ask_on hP).le.trans ha
    · exact ask_le.trans h
  · apply (le_max_of_le_right (strip_penalty hP)).trans
    exact le_add_of_nonneg_left (le_max_of_le_right cap_nonneg)
  · exact hy.high fun P hP =>
      (le_max_of_le_right (cap_on (hall b hb hP)).ge).trans
        (le_add_of_nonneg_right (le_max_left ..))
variable (D)
def rep (i : ℕ) (x : Sig n E (ZMod q)) : Vec D n :=
  (exists_rep l D i x).choose
def rem (i : ℕ) (x : Sig n E (ZMod q)) : Vec D n :=
  lift D x - l.rep D i x
variable {D}
namespace Ready
theorem tight (hx : Ready p D i x) : l.Tight i (l.rep D i x) (l.zone i) :=
  ((exists_rep l D i x).choose_spec hx).1
theorem rem_high (hx : Ready p D i x) : High p (l.rem D i x) (l.strip i) :=
  ((exists_rep l D i x).choose_spec hx).2.1
theorem high_off (hx : Ready p D i x) {b : p.Bin} (hoff : High p (lift D x) (off b)) :
    High p (l.rep D i x) (off b) :=
  ((exists_rep l D i x).choose_spec hx).2.2 b hoff
theorem rem_off (hx : Ready p D i x) {b : p.Bin} (hoff : High p (lift D x) (off b)) :
    High p (l.rem D i x) (off b) :=
  hoff.sub (hx.high_off l hoff)
theorem tighten (hx : Ready p D i x) {S : Set Plane}
    (h : High p (lift D x) (l.zone i \ S)) : l.Tight i (l.rep D i x) (l.zone i ∩ S) := by
  have hr := (hx.rem_high l).restrict (show l.zone i \ S ⊆ l.strip i from
    Set.sdiff_subset.trans zone_strip)
  have hs : High p (l.rep D i x) (l.zone i \ S) := by
    simpa only [rem, sub_sub_cancel] using h.sub hr
  exact (hx.tight l).cut hs fun P hP hne =>
    ⟨⟨hP, fun hm => hne ⟨hP, hm⟩⟩, zone_paid hx.pos hx.le hP⟩
end Ready
structure Models (i : ℕ) (x : Sig n E (ZMod q)) (y : Vec D n) : Prop where
  tight : l.Tight i y (l.zone i)
  high : High p (lift D x - y) (l.zone i)
theorem Ready.models (hx : Ready p D i x) : l.Models i x (l.rep D i x) :=
  ⟨hx.tight l, (hx.rem_high l).restrict zone_strip⟩
variable {l} {y : Vec D n}
theorem Models.sub {x' : Sig n E (ZMod q)} {y' : Vec D n}
    (h : l.Models i x y) (h' : l.Models i x' y') : l.Models i (x - x') (y - y') := by
  refine ⟨h.tight.sub h'.tight, ?_⟩
  rw [map_sub, sub_sub_sub_comm]
  exact h.high.sub h'.high
theorem Models.sum {ι : Type*} {s : Finset ι} {x : ι → Sig n E (ZMod q)}
    {y : ι → Vec D n} (h : ∀ a ∈ s, l.Models i (x a) (y a)) :
    l.Models i (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  refine ⟨Tight.sum fun a ha => (h a ha).tight, ?_⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  exact Deep.sum fun a ha => (h a ha).high
theorem Ready.cong (hx : Ready p D i x) (h : l.Models i x y) :
    l.Cong i (l.rep D i x) y := by
  refine (hx.tight l).patch h.tight (fun _ => zone_paid hx.pos hx.le) ?_
  simpa only [sub_sub_sub_cancel_left] using h.high.sub (hx.models l).high
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Action ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}
def act (D : Depth q E) (π : E → Equiv.Perm (Fin n)) : Vec D n ≃+* Vec D n :=
  scrambleOver D.ι.toRingHom π
theorem act_inv (D : Depth q E) (π : E → Equiv.Perm (Fin n)) :
    act D π⁻¹ = (act D π).symm := scrambleOver_inv ..
theorem act_lift (π : E → Equiv.Perm (Fin n)) (x : Sig n E (ZMod q)) :
    act D π (lift D x) = lift D (scramble π x) :=
  (map_scramble ..).symm
def col (D : Depth q E) (π : E → Equiv.Perm (Fin n)) (j : Fin n) : Vec D n :=
  fun a => D.ι (permEntry (ZMod q) π a j)
def PermWall (p : Params q) (D : Depth q E) (π : E → Equiv.Perm (Fin n)) : Prop :=
  ∀ j, Deep p (col D π j) (ctrl p)
variable {π : E → Equiv.Perm (Fin n)} {i : ℕ} {x y : Vec D n}
namespace PermWall
theorem inv (h : PermWall p D π) : PermWall p D π⁻¹ := by
  intro j a
  unfold col
  rw [permEntry_inv]
  exact h a j
theorem tight (h : PermWall p D π) (j : Fin n) :
    l.Tight 0 (col D π j) (ctrlZone p) := by
  refine (h j).mono fun P => ?_
  by_cases hc : P ∈ ctrlZone p
  · rw [ask_on hc]
    exact ctrl_dominates
  · rw [ask_off hc]
    exact ctrl_dominates' hc
theorem high (h : PermWall p D π) (j : Fin n) : High p (col D π j) (ctrlZone p)ᶜ :=
  (h j).high fun _ hP => le_of_not_gt hP
end PermWall
private theorem act_eq :
    act D π x = ∑ j, col D π j * (fun _ => x j) := by
  funext a
  rw [Finset.sum_apply]
  exact scrambleOver_apply ..
theorem Tight.action {S T : Set Plane} (hx : l.Tight i x S)
    (h : PermWall p D π) (hadd : ∀ P ∈ ctrlZone p, ∀ Q ∈ S, P + Q ∈ T) :
    l.Tight i (act D π x) T := by
  rw [act_eq, ← zero_add i]
  exact Tight.sum fun j _ => (h.tight j).mul (fun _ => hx j) hadd
theorem Cong.action (hxy : l.Cong i x y) (h : PermWall p D π) :
    l.Cong i (act D π x) (act D π y) := by
  refine ⟨hxy.grade.action h (by simp), ?_⟩
  rw [← map_sub]
  exact hxy.err.action h (by simp)
private theorem high_buffer (hi : 1 ≤ i) (hx : High p x (l.strip i))
    (h : PermWall p D π) : High p (act D π x) (l.buffer i) := by
  rw [act_eq]
  refine Deep.sum fun j _ =>
    (h.high j).mul (T := l.strip i) (fun _ => hx j) fun P Q hm => ?_
  by_cases hc : P ∈ ctrlZone p
  · exact Or.inr (buffer_shift hi hc hm)
  · exact Or.inl hc
theorem Ready.action (l : Tangent p p.psi) {x : Sig n E (ZMod q)}
    (hx : Ready p D i x) (hy : Ready p D i (scramble π x)) (h : PermWall p D π) :
    l.Cong i (l.rep D i (scramble π x)) (act D π (l.rep D i x)) := by
  refine ((hy.tight l).enlarge (zone_buffer hx.pos hx.le)).patch
    ((hx.tight l).action h fun _ hc _ => ctrl_add_buffer hx.pos hx.le hc)
    (fun _ => buffer_paid) ?_
  simpa only [rem, map_sub, act_lift, sub_sub_sub_cancel_left] using
    (high_buffer hx.pos (hx.rem_high l) h).sub ((hy.rem_high l).restrict buffer_strip)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Target ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {q : ℕ} (p : Params q)
def boostRegion : Set Plane :=
  {P | P 0 / p.k ∈ Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta) ∧
       slope P ∈ Set.Icc 1 p.T}
def boostDep : Plane → ℝ :=
  p.boostRegion.indicator fun P => p.c * (1 + p.sigma) * p.k * p.psi (P 0 / p.k)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Zones ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)
variable {l} {i j : ℕ} {P Q : Plane}
theorem zone_pos (hi : 1 ≤ i) (h : P ∈ l.zone i) : 0 < P 0 :=
  lt_of_lt_of_le zero_lt_one (zone_one hi h)
theorem zone_upper (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) : P 0 ≤ p.B ^ 2 := by
  have := (div_le_iff₀ (by positivity : 0 < (i : ℝ))).mp (zone_band h).2
  exact this.trans <| by
    rw [sq]
    exact mul_le_mul p.q_le (le_trans (by exact_mod_cast hik) p.k_le) (by positivity) p.B_pos.le
theorem zone_slope (hi : 1 ≤ i) (h : P ∈ l.zone i) : |slope P| < p.U := by
  have hp := zone_pos hi h
  rw [abs_lt, slope, lt_div_iff₀ hp, div_lt_iff₀ hp]
  have h2T : 2 * p.T < p.U := by
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have h2 : (2 : ℝ) < p.B ^ 10 :=
      lt_of_lt_of_le (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
    calc 2 * p.T < p.B ^ 10 * p.B ^ 120 := mul_lt_mul_of_pos_right h2 p.T_pos
      _ = p.U := by rw [Params.U, ← pow_add]
  exact ⟨lt_of_lt_of_le
    (mul_lt_mul_of_pos_right (neg_lt_neg h2T) hp)
    h.2.1, h.2.2⟩
theorem zone_ratio (hi : 1 ≤ i) (hP : P ∈ l.zone i) (hQ : Q ∈ l.zone 1) :
    |Q 0 / P 0 - 1 / i| ≤ p.chi := by
  have hp := zone_pos hi hP
  have hp' := zone_one hi hP
  have ht : |Q 0 - P 0 / i| ≤ 2 * p.w0 := by
    have hq : |Q 0 - l.t0| ≤ p.w0 := by simpa [dev] using hQ.1.le
    have hpp : |l.t0 - P 0 / i| ≤ p.w0 := by rw [abs_sub_comm]; exact hP.1.le
    rw [two_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add hq hpp)
  calc
    _ = |(Q 0 - P 0 / i) / P 0| := by congr 1; field_simp
    _ ≤ 2 * p.w0 := by
      rw [abs_div, abs_of_pos hp]
      exact (div_le_self (abs_nonneg _) hp').trans ht
    _ ≤ _ := by
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      rw [Params.w0, Params.chi, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos p.B_pos _) (pow_pos p.B_pos _), one_mul]
      calc 2 * p.B ^ 12 ≤ p.B ^ 3 * p.B ^ 12 :=
          mul_le_mul_of_nonneg_right
            (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
        _ = p.B ^ 15 := by rw [← pow_add]
theorem strip_of_pin (hP : P ∈ l.zone i)
    (h : |Q 0 / j - P 0 / i| ≤ (p.B ^ 8)⁻¹) : Q ∈ l.strip j := by
  apply le_trans (abs_sub_le _ (P 0 / i) _)
  refine le_trans (add_le_add h hP.1.le) ?_
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hw : p.w0 ≤ (p.B ^ 8)⁻¹ :=
    inv_anti₀ (pow_pos p.B_pos _) (pow_le_pow_right₀ hB1 (by decide))
  have h4 : 4 * p.B ^ 3 ≤ p.B ^ 8 := calc
    4 * p.B ^ 3 ≤ p.B ^ 5 * p.B ^ 3 :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
    _ = p.B ^ 8 := by rw [← pow_add]
  have h2 : 2 * (p.B ^ 8)⁻¹ ≤ (p.B ^ 3)⁻¹ / 2 := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_div,
      div_le_div_iff₀ (pow_pos p.B_pos _) (by positivity)]
    linarith
  linarith
def contact (l : Tangent p p.psi) : Set Plane :=
  {P ∈ p.boostRegion | l.A * (P 0 / p.k) + l.C = p.psi (P 0 / p.k)}
theorem cover (p : Params q) :
    ∃ S : Finset (Tangent p p.psi), ∀ P ∈ p.boostRegion, ∃ l ∈ S, P ∈ l.contact := by
  obtain ⟨S, hS⟩ := p.psi_cover.2
  refine ⟨S, fun P hP => ?_⟩
  obtain ⟨l, hl, h⟩ := hS _ hP.1
  exact ⟨l, hl, hP, h⟩
theorem contact_zone : l.contact ⊆ l.zone p.k := by
  rintro P ⟨⟨⟨hl, hu⟩, hs⟩, he⟩
  have hin : P 0 / p.k ∈ Set.Icc 1 (q : ℝ) :=
    ⟨by linarith [p.eta_pos], by linarith [p.eta_pos]⟩
  have hp : 0 < P 0 := lt_of_lt_of_le zero_lt_one (hz_one p.k_pos hin.1)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    linarith [l.gap _ hin h, p.zeta_pos]
  · rw [← le_div_iff₀ hp]
    exact le_trans (by linarith [p.T_pos]) hs.1
  · rw [← div_lt_iff₀ hp]
    exact hs.2.trans_lt (pow_lt_pow_right₀ (by linarith [p.B_ge]) (by decide))
theorem contact_strip_unit (h : P ∈ l.contact) : (p.k : ℝ)⁻¹ • P ∈ l.strip 1 := by
  have hs := zone_strip (contact_zone h)
  change |P 0 / p.k - l.t0| ≤ _ at hs
  simpa [strip, dev, div_eq_inv_mul] using hs
def goal (p : Params q) (P : Plane) : ℝ := (1 + p.sigma) * p.k * p.psi (P 0 / p.k)
theorem goal_bound (h : P ∈ l.contact) : goal p P ≤ l.aff p.k P + p.zeta := by
  rw [slope_decomp p.k_pos, h.2]
  have hZ := contact_zone h
  have hx := zone_upper p.k_pos le_rfl hZ
  have hy : P 1 ≤ p.T * P 0 :=
    (div_le_iff₀ (zone_pos p.k_pos hZ)).mp h.1.2.2
  have hz : p.psi (P 0 / p.k) ≤ q := p.psi_cover.1 _ (zone_band hZ)
  have hsum :
      p.sigma * p.k * p.psi (P 0 / p.k) +
        p.kappa * (2 * p.T * P 0 + P 1) ≤ p.zeta := by
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have h1 : p.sigma * p.k * p.psi (P 0 / p.k) ≤ p.sigma * p.B ^ 2 := calc
      p.sigma * p.k * p.psi (P 0 / p.k)
          ≤ p.sigma * p.k * q := mul_le_mul_of_nonneg_left hz (mul_nonneg p.sigma_pos.le (Nat.cast_nonneg _))
      _ ≤ p.sigma * p.B * p.B := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul p.k_le p.q_le (by positivity) p.B_pos.le) p.sigma_pos.le
      _ = p.sigma * p.B ^ 2 := by ring
    have h2 : p.kappa * (2 * p.T * P 0 + P 1) ≤ 3 * p.sigma * p.B ^ 2 := calc
      p.kappa * (2 * p.T * P 0 + P 1)
          ≤ p.kappa * (3 * p.T * P 0) :=
            mul_le_mul_of_nonneg_left (by linarith) p.kappa_pos.le
      _ = 3 * p.sigma * P 0 := by rw [Params.kappa]; field_simp [p.T_pos.ne']
      _ ≤ 3 * p.sigma * p.B ^ 2 := mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) p.sigma_pos.le)
    have h4 : 4 * p.sigma * p.B ^ 2 ≤ p.zeta := by
      rw [Params.sigma, Params.zeta, ← div_eq_mul_inv, div_mul_eq_mul_div, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos p.B_pos _) (pow_pos p.B_pos _), one_mul]
      calc 4 * p.B ^ 2 * p.B ^ 40 = 4 * p.B ^ 42 := by ring
        _ ≤ p.B ^ 3 * p.B ^ 42 :=
          mul_le_mul_of_nonneg_right
            (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
        _ = p.B ^ 45 := by ring
    linarith
  unfold goal
  linear_combination hsum
theorem goal_small (h : P ∈ l.contact) : goal p P ≤ p.B ^ 4 :=
  (goal_bound h).trans (zone_paid p.k_pos le_rfl (contact_zone h))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Multiply ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}
def down (p : Params q) : Set Plane := {P | slope P ≤ -(2 * p.g)}
def up (p : Params q) : Set Plane := {P | 2 * p.g ≤ slope P}
def routed (l : Tangent p p.psi) (i : ℕ) (b c : p.Bin) : Set Plane :=
  {P ∈ l.zone (i + 1) | ∃ w, b.Retain c w (i + 1) ∧ slope P ∈ w.I}
open Params (Bin)
variable {i : ℕ} {b c w : p.Bin} {P Q : Plane}
theorem off_zone (hi : 1 ≤ i) (hz : P ∈ l.zone i) (h : P ∉ b.sector) : P ∈ off b := by
  have : 1 ≤ ‖P‖ :=
    (zone_one hi hz).trans ((le_abs_self _).trans (PiLp.norm_apply_le P 0))
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  exact ⟨h, (pow_le_pow_right₀ hB1 (by decide) : p.B ^ 4 ≤ p.W).trans
    (le_mul_of_one_le_right p.W_pos.le this)⟩
theorem Ready.sector (l : Tangent p p.psi) {x : Sig n E (ZMod q)}
    (hx : Ready p D i x) (ho : High p (lift D x) (off b)) :
    l.Tight i (l.rep D i x) (l.zone i ∩ b.sector) :=
  hx.tighten l (ho.restrict fun _ h => off_zone hx.pos h.1 h.2)
private theorem add_routed (hi : 1 ≤ i)
    (hP : P ∈ (l.zone 1 ∩ b.sector) ∩ down p)
    (hQ : Q ∈ (l.zone i ∩ c.sector) ∩ up p) : P + Q ∈ l.routed i b c := by
  rcases hP with ⟨⟨hzP, hsP⟩, hd⟩
  rcases hQ with ⟨⟨hzQ, hsQ⟩, hu⟩
  have hz : P + Q ∈ l.zone (i + 1) := add_comm 1 i ▸ add_mem_zone le_rfl hi hzP hzQ
  have hp := zone_pos le_rfl hzP
  have hq := zone_pos hi hzQ
  have rb := Bin.reg_of_mem hsP hp (zone_slope le_rfl hzP).le
  have rc := Bin.reg_of_mem hsQ hq (zone_slope hi hzQ).le
  have hb := (rb.sector hsP).2
  have hc := (rc.sector hsQ).2
  exact ⟨hz, Bin.exists_retain (Bin.acceptX rb hb hd) (Bin.acceptY rc hc hu)
    hp hq rfl hb hc (zone_ratio (Nat.succ_pos _) hz hzP)⟩
private theorem sector_routed (h : b.Retain c w (i + 1)) :
    l.zone (i + 1) ∩ w.sector ⊆ l.routed i b c :=
  fun _ hp => ⟨hp.1, w, h, (h.regW.sector hp.2).2⟩
private theorem off_routed (h : ¬b.Retain c w (i + 1)) :
    l.routed i b c ⊆ off w := by
  rintro P ⟨hz, w', h', hs⟩
  have hi := Nat.succ_pos i
  refine off_zone hi hz fun hw => ?_
  have e : w = w' := p.fan.unique hw (h'.regW.cover (zone_pos hi hz) hs)
  exact h (e.symm ▸ h')
private theorem pin (hi : 1 ≤ i) (hik : i + 1 ≤ p.k)
    (h : P + Q ∈ l.routed i b c) (hp : P ∉ off b) (hq : Q ∉ off c) :
    P ∈ l.strip 1 ∧ Q ∈ l.strip i := by
  have near {u : p.Bin} {X : Plane} (hx : X ∉ off u) :
      X ∈ u.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4 :=
    or_iff_not_imp_left.mpr fun hn => le_of_not_ge fun h' => hx ⟨hn, h'⟩
  rcases h with ⟨hz, w, hr, hs⟩
  have hi' := Nat.succ_pos i
  obtain ⟨hP, hQ⟩ := hr.pin_of_near hi (near hp) (near hq) rfl
    (zone_pos hi' hz) (zone_upper hi' hik hz) hs
  exact ⟨strip_of_pin hz (by simpa using hP), strip_of_pin hz hQ⟩
variable {x y : Sig n E (ZMod q)} {z : p.Bin → Sig n E (ZMod q)} {s : Finset p.Bin}
private theorem product_high
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c)) :
    High p (lift D (x * y) - l.rep D 1 x * l.rep D i y) (l.routed i b c) := by
  rw [map_mul, show lift D x * lift D y - l.rep D 1 x * l.rep D i y =
    l.rem D 1 x * lift D y + l.rep D 1 x * l.rem D i y by
      unfold rem; rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  refine Deep.add
    (((hx.rem_off l hb).union (hx.rem_high l)).mul hc fun P Q h => ?_)
    ((hx.high_off l hb).mul ((hy.rem_off l hc).union (hy.rem_high l)) fun P Q h => ?_)
  · by_cases hp : P ∈ off b
    · exact Or.inl (Or.inl hp)
    by_cases hq : Q ∈ off c
    · exact Or.inr hq
    exact Or.inl (Or.inr (pin hy.pos hik h hp hq).1)
  · by_cases hp : P ∈ off b
    · exact Or.inl hp
    by_cases hq : Q ∈ off c
    · exact Or.inr (Or.inl hq)
    exact Or.inr (Or.inr (pin hy.pos hik h hp hq).2)
private theorem sum_high
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) :
    High p (lift D (∑ w, z w) - ∑ w ∈ s, l.rep D (i + 1) (z w)) (l.routed i b c) := by
  classical
  rw [map_sum, ← Finset.sum_sdiff (Finset.subset_univ s), add_sub_assoc,
    ← Finset.sum_sub_distrib]
  exact Deep.add
    (Deep.sum fun w h => (hw w).restrict (off_routed fun hr =>
      (Finset.mem_sdiff.mp h).2 ((hs w).mpr hr)))
    (Deep.sum fun w h => ((hz w h).rem_high l).restrict fun _ hp => zone_strip hp.1)
theorem multiply
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c))
    (hd : l.Tight 1 (l.rep D 1 x) (down p)) (hu : l.Tight i (l.rep D i y) (up p))
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) (he : ∑ w, z w = x * y) :
    l.Cong (i + 1) (∑ w ∈ s, l.rep D (i + 1) (z w)) (l.rep D 1 x * l.rep D i y) := by
  refine Tight.patch (S := l.routed i b c) ?_ ?_
    (fun _ hp => zone_paid (Nat.succ_pos _) hik hp.1) ?_
  · exact Tight.sum fun w h =>
      ((hz w h).sector l (hw w)).enlarge (sector_routed ((hs w).mp h))
  · rw [add_comm i 1]
    exact ((hx.sector l hb).inter hd).mul ((hy.sector l hc).inter hu) fun _ hp _ =>
      add_routed hy.pos hp
  · simpa only [he, sub_sub_sub_cancel_left] using
      (product_high (l := l) hik hx hy hb hc).sub (sum_high hs hz hw)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Defs ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Params
open scoped Classical
variable {q : ℕ} (p : Params q)
def K0sites : Finset Plane := {0, !₂[-p.W, 0], !₂[p.W, p.W]}
def lowerSite : Plane := !₂[-p.W * p.T, -p.W]
def Kinsites : Finset Plane := insert p.lowerSite p.K0sites
def Kin : Cell := Cell.hull p.Kinsites
def common : Finset Plane := {0, !₂[-p.W, 0], p.lowerSite}
def Kcom : Cell := Cell.hull p.common
def upTip : Plane := !₂[3 * p.B ^ 10, -(p.B ^ 210)]
def downTip : Plane := !₂[3 * p.B ^ 10, p.B ^ 210]
def Kup : Cell := p.Kcom ⊔ Cell.seg p.upTip
def Kdown : Cell := p.Kcom ⊔ Cell.seg p.downTip
def extent : ℝ := p.B ^ 6000
def Ssites : Finset Plane :=
  p.common ∪ {p.upTip, (1000 : ℝ) • axis, (-1000 : ℝ) • axis,
              !₂[-p.extent, 0], !₂[p.extent, 0],
              !₂[-p.extent, -p.extent], !₂[p.extent, -p.extent]}
def S : Cell := Cell.hull p.Ssites
theorem zero_mem_Kinsites : 0 ∈ p.Kinsites := by simp [Kinsites, K0sites]
theorem zero_mem_Ssites : 0 ∈ p.Ssites := by simp [Ssites, common]
theorem Kcom_le_Kin : p.Kcom ≤ p.Kin := by
  suffices h : p.common ⊆ p.Kinsites from
    Cell.hull_le.mpr fun _ hx => Cell.mem_hull (h hx)
  simp [Finset.subset_iff, common, Kinsites, K0sites]
theorem Kcom_le_Kup : p.Kcom ≤ p.Kup := le_sup_left
theorem Kcom_le_Kdown : p.Kcom ≤ p.Kdown := le_sup_left
theorem Kcom_le_S : p.Kcom ≤ p.S :=
  Cell.hull_le.mpr fun _ hx => Cell.mem_hull (Finset.mem_union_left _ hx)
theorem Kup_le_S : p.Kup ≤ p.S := by
  refine sup_le p.Kcom_le_S (Cell.seg_le.mpr ?_)
  exact Cell.mem_hull (by simp [Ssites])
theorem smul_axis_mem_S : (1000 : ℝ) • axis ∈ p.S :=
  Cell.mem_hull (by simp [Ssites])
theorem neg_smul_axis_mem_S : (-1000 : ℝ) • axis ∈ p.S :=
  Cell.mem_hull (by simp [Ssites])
variable {p}
def Bin.Wall (i : p.Bin) (U : Cell) : Prop :=
  ∀ P ∉ i.sector, p.W * ‖P‖ ≤ U.support P
end Params
structure Walls {q : ℕ} (p : Params q) where
  poly : p.Bin → Cell
  wall (i : p.Bin) : i.Wall (poly i)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Circuit ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
def Held (V : View Plane E) (U : Cell) (x : Sig n E R) : Prop :=
  ∀ l, V.center.HoldsOn U (x l)
structure Setup (p : Params q) (V : View Plane E) (n : ℕ) (R : Type) where
  walls : Walls p
  ctrl : E → Equiv.Perm (Fin n)
  Y : Sig n E R
  hctrl : V.center.HoldsOn p.S ctrl
  hY : Held V p.Kin Y
def Setup.b (s : Setup p V n R) : Sig n E R :=
  scramble s.ctrl s.Y
structure Branch (p : Params q) (n : ℕ) (E R : Type) where
  x : p.Bin → Sig n E R
  y : p.Bin → Sig n E R
  w : p.Bin → p.Bin → p.Bin → Sig n E R
structure Fork (p : Params q) (n : ℕ) (E R : Type) where
  fst : Branch p n E R
  snd : Branch p n E R
variable [CommRing R]
open scoped Classical in
def retained (d : ℕ) (i j : p.Bin) : Finset p.Bin :=
  {l | i.Retain j l d}
@[simp]
theorem mem_retained {d : ℕ} {i j l : p.Bin} :
    l ∈ retained d i j ↔ i.Retain j l d := by
  classical
  simp [retained]
def Branch.out (g : Branch p n E R) (d : ℕ) : Sig n E R :=
  ∑ i, ∑ j, ∑ l ∈ retained d i j, g.w i j l
def Fork.raw (f : Fork p n E R) (ctrl : E → Equiv.Perm (Fin n)) (d : ℕ) :
    Sig n E R :=
  scramble ctrl (f.fst.out d) - f.snd.out d
structure Branch.Valid (g : Branch p n E R) (V : View Plane E) (W : Walls p)
    (U : Cell) (X Y : Sig n E R) : Prop where
  sum_x : ∑ i, g.x i = X
  sum_y : ∑ j, g.y j = Y
  sum_w (i j) : ∑ l, g.w i j l = g.x i * g.y j
  held_x (i) : Held V (U ⊔ W.poly i) (g.x i)
  held_y (j) : Held V (p.Kup ⊔ W.poly j) (g.y j)
  held_w (i j l) : Held V (p.Kcom ⊔ W.poly l) (g.w i j l)
structure Fork.Valid (f : Fork p n E R) (s : Setup p V n R)
    (a v : Sig n E R) : Prop where
  fst : f.fst.Valid V s.walls p.Kin s.Y (scramble s.ctrl⁻¹ v)
  snd : f.snd.Valid V s.walls p.Kdown a v
structure Gap (p : Params q) (V : View Plane E) (x u a : Sig n E R) : Prop where
  add_eq : u + a = x
  held_up : Held V p.Kup u
  held_down : Held V p.Kdown a
inductive Run (s : Setup p V n R) (u a : Sig n E R) : ℕ → Sig n E R → Prop
| start (split : Gap p V s.b u a) : Run s u a 1 u
| step {d : ℕ} {v v' a' : Sig n E R} {f : Fork p n E R}
    (prev : Run s u a d v) (valid : f.Valid s a v)
    (split : Gap p V (f.raw s.ctrl (d + 1)) v' a') :
    Run s u a (d + 1) v'
def Fork.Final (f : Fork p n E R) (s : Setup p V n R) : Prop :=
  ∃ u a v, Run s u a (p.k - 1) v ∧ f.Valid s a v
def Pulse (s : Setup p V n R) (o : Sig n E R) : Prop :=
  ∃ f : Fork p n E R, f.Final s ∧ f.raw s.ctrl p.k = o
inductive Derived (s : Setup p V n R) : ℕ → ℕ → Sig n E R → Prop
| input : Derived s 1 0 s.Y
| mono {d h h' x} (dx : Derived s d h x) (le : h ≤ h') : Derived s d h' x
| zero {d h} (hd : 0 < d) : Derived s d h 0
| sub {d h x y} (dx : Derived s d h x) (dy : Derived s d h y) :
    Derived s d h (x - y)
| perm {d h x π} (dx : Derived s d h x) (hπ : V.center.HoldsOn p.S π) :
    Derived s d (h + 1) (scramble π x)
| gap {d h x u a} (dx : Derived s d h x) (split : Gap p V x u a) :
    Derived s d h u
| fan {d h} {z : p.Bin → Sig n E R} (dz : Derived s d h (∑ i, z i))
    (held : ∀ i, Held V (p.Kcom ⊔ s.walls.poly i) (z i))
    (i : p.Bin) :
    Derived s d h (z i)
| filtered {d h x y} {z : p.Bin → Sig n E R} {i j l : p.Bin}
    (dx : Derived s 1 h x) (dy : Derived s d h y)
    (hx : Held V (p.Kcom ⊔ s.walls.poly i) x)
    (hy : Held V (p.Kcom ⊔ s.walls.poly j) y)
    (sum : ∑ l, z l = x * y)
    (held : ∀ l, Held V (p.Kcom ⊔ s.walls.poly l) (z l))
    (retain : i.Retain j l (d + 1)) :
    Derived s (d + 1) (h + 1) (z l)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CircuitOps ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable {U : Cell} {x y : Sig n E R}
theorem Held.mono (hx : Held V U x) {W : Cell} (h : W ≤ U) :
    Held V W x :=
  fun i z hz ↦ hx i z (h hz)
theorem Held.mono_view (hx : Held V U x) {V' : View Plane E} (h : V.center ≤ V'.center) :
    Held V' U x :=
  fun i ↦ (hx i).mono h
theorem Held.postcomp (hx : Held V U x) {S : Type} (f : R → S) :
    Held V U (fun i e ↦ f (x i e)) :=
  fun i ↦ (hx i).map f
theorem Held.scramble (hx : Held V U x) {π : E → Equiv.Perm (Fin n)}
    (hπ : V.center.HoldsOn U π) :
    Held V U (scramble π x) :=
  fun i ↦ hπ.map₂ (.pi hx) (fun σ y ↦ y (σ.symm i))
variable [CommRing R]
theorem Held.zero : Held V U (0 : Sig n E R) :=
  fun _ _ _ ↦ V.center.holds_const _ _
theorem Held.add (hx : Held V U x) (hy : Held V U y) : Held V U (x + y) :=
  fun i ↦ (hx i).map₂ (hy i) (· + ·)
theorem Held.sub (hx : Held V U x) (hy : Held V U y) : Held V U (x - y) :=
  fun i ↦ (hx i).map₂ (hy i) (· - ·)
theorem Held.mul (hx : Held V U x) (hy : Held V U y) : Held V U (x * y) :=
  fun i ↦ (hx i).map₂ (hy i) (· * ·)
theorem Held.sigMap (hx : Held V U x) {S : Type} [CommRing S] (φ : R →+* S) :
    Held V U (sigMap φ x) :=
  hx.postcomp φ
theorem Held.lead {x : Sig n E (R × R)} (hx : Held V U x) :
    Held V U (lead x) :=
  hx.postcomp Prod.fst
theorem Held.full {x : Sig n E (R × R)} (hx : Held V U x) :
    Held V U (full x) :=
  hx.postcomp Prod.snd
theorem Held.sum {I : Type} {t : Finset I} {z : I → Sig n E R}
    (hz : ∀ i ∈ t, Held V U (z i)) :
    Held V U (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Held.add) .zero hz
omit [CommRing R] in
theorem Setup.hctrl_inv (s : Setup p V n R) : V.center.HoldsOn p.S (s.ctrl⁻¹) :=
  s.hctrl.map (·⁻¹)
omit [CommRing R] in
theorem Setup.hctrl_com (s : Setup p V n R) : V.center.HoldsOn p.Kcom s.ctrl :=
  fun z hz ↦ s.hctrl z (p.Kcom_le_S hz)
omit [CommRing R] in
theorem Setup.held_b (s : Setup p V n R) : Held V p.Kcom s.b :=
  (s.hY.mono p.Kcom_le_Kin).scramble s.hctrl_com
theorem Branch.Valid.held_out {g : Branch p n E R} {W X Y}
    (hg : g.Valid V W U X Y) (d : ℕ) :
    Held V p.Kcom (g.out d) := by
  unfold Branch.out
  exact .sum fun i _ ↦ .sum fun j _ ↦ .sum fun l _ ↦ (hg.held_w i j l).mono le_sup_left
variable {s : Setup p V n R} {u a v : Sig n E R} {d : ℕ}
theorem Fork.Valid.held_raw {f : Fork p n E R} (hf : f.Valid s a v) (d : ℕ) :
    Held V p.Kcom (f.raw s.ctrl d) :=
  ((hf.fst.held_out d).scramble s.hctrl_com).sub (hf.snd.held_out d)
theorem Run.initial (hr : Run s u a d v) : Gap p V s.b u a := by
  induction hr with
  | start sp => exact sp
  | step _ _ _ ih => exact ih
theorem Run.held (hr : Run s u a d v) : Held V p.Kup v := by
  cases hr with
  | start sp => exact sp.held_up
  | step _ _ sp => exact sp.held_up
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CircuitMap ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable [CommRing R] {S : Type} [CommRing S] {V' : View Plane E}
variable (φ : R →+* S) (hv : V.center ≤ V'.center)
def Setup.map (s : Setup p V n R) : Setup p V' n S where
  walls := s.walls
  ctrl := s.ctrl
  Y := sigMap φ s.Y
  hctrl := s.hctrl.mono hv
  hY := (s.hY.sigMap φ).mono_view hv
def Branch.map (g : Branch p n E R) : Branch p n E S where
  x i := sigMap φ (g.x i)
  y j := sigMap φ (g.y j)
  w i j l := sigMap φ (g.w i j l)
def Fork.map (f : Fork p n E R) : Fork p n E S where
  fst := f.fst.map φ
  snd := f.snd.map φ
theorem Branch.map_out (g : Branch p n E R) (d : ℕ) :
    (g.map φ).out d = sigMap φ (g.out d) := by
  simp [out, map]
theorem Fork.map_raw (f : Fork p n E R) (ctrl) (d : ℕ) :
    (f.map φ).raw ctrl d = sigMap φ (f.raw ctrl d) := by
  simp [raw, map, Branch.map_out, sigMap_scramble]
include hv
theorem Branch.Valid.map {g : Branch p n E R} {W U X Y} (hg : g.Valid V W U X Y) :
    (g.map φ).Valid V' W U (sigMap φ X) (sigMap φ Y) where
  sum_x := by rw [← hg.sum_x, map_sum]; rfl
  sum_y := by rw [← hg.sum_y, map_sum]; rfl
  sum_w i j := by
    change (∑ l, sigMap φ (g.w i j l)) = sigMap φ (g.x i) * sigMap φ (g.y j)
    rw [← map_sum, hg.sum_w, map_mul]
  held_x i := ((hg.held_x i).sigMap φ).mono_view hv
  held_y j := ((hg.held_y j).sigMap φ).mono_view hv
  held_w i j l := ((hg.held_w i j l).sigMap φ).mono_view hv
variable {s : Setup p V n R} {f : Fork p n E R} {x u a v : Sig n E R}
theorem Fork.Valid.map (hf : f.Valid s a v) :
    (f.map φ).Valid (s.map φ hv) (sigMap φ a) (sigMap φ v) :=
  ⟨hf.fst.map φ hv, hf.snd.map φ hv⟩
theorem Gap.map (sp : Gap p V x u a) :
    Gap p V' (sigMap φ x) (sigMap φ u) (sigMap φ a) where
  add_eq := by rw [← sp.add_eq, map_add]
  held_up := (sp.held_up.sigMap φ).mono_view hv
  held_down := (sp.held_down.sigMap φ).mono_view hv
theorem Run.map {d : ℕ} (hr : Run s u a d v) :
    Run (s.map φ hv) (sigMap φ u) (sigMap φ a) d (sigMap φ v) := by
  induction hr with
  | start sp => exact .start (sp.map φ hv)
  | @step d v v' a' f _ hf sp ih =>
    refine .step (a' := sigMap φ a') ih (hf.map φ hv) ?_
    rw [Fork.map_raw]
    exact sp.map φ hv
theorem Fork.Final.map (hf : f.Final s) : (f.map φ).Final (s.map φ hv) := by
  obtain ⟨_, _, _, hr, hf⟩ := hf
  exact ⟨_, _, _, hr.map φ hv, hf.map φ hv⟩
theorem Pulse.map {o : Sig n E R} (ho : Pulse s o) :
    Pulse (s.map φ hv) (sigMap φ o) := by
  obtain ⟨f, hf, rfl⟩ := ho
  exact ⟨_, hf.map φ hv, f.map_raw φ _ _⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Spec ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Birth NumberField
def Narrow {n : ℕ} {E R : Type} [Semiring R] (x : Sig n E (R × R)) (h : ℝ) : Prop :=
  ∀ i e, WidthLE (x i e).1 h ∧ WidthLE (x i e).2 h
def BranchNarrow {q n : ℕ} {p : Params q} {E R : Type} [Semiring R]
    (b : Branch p n E (R × R)) (h : ℝ) : Prop :=
  (∀ i, Narrow (b.x i) h) ∧ (∀ j, Narrow (b.y j) h)
abbrev Construction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ, ∀ {q} (p : Params q), C ≤ p.B →
    ∀ {n} (S : State) (ctrl : S.E → Equiv.Perm (Fin n)) (Y : Sig n S.E (𝓞 K × 𝓞 K)),
      S.center.HoldsOn p.S ctrl → Held S.view p.Kin Y → Narrow Y (Real.log p.B) →
      ∃ (T : State) (f : Hom S T), Born f (n / p.B ^ 120 : ℝ) ∧
        ∃ s : Setup p T.view n (𝓞 K × 𝓞 K),
          s.ctrl = ctrl ∘ f ∧ s.Y = (fun i => Y i ∘ f) ∧
          ∃ g : Fork p n T.E (𝓞 K × 𝓞 K), g.Final s ∧
            Narrow (g.raw s.ctrl p.k) (p.k * Real.log p.B ^ 4) ∧
            BranchNarrow g.fst (p.k * Real.log p.B ^ 4) ∧
            BranchNarrow g.snd (p.k * Real.log p.B ^ 4)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Pulse ===
section
noncomputable section
open NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Build
section
variable {q : ℕ} (p : Params q)
def step : ℝ := Real.log p.B ^ 4 / 10
def fanFee (n : ℕ) : ℝ := n * (1 / p.W + 1 / p.W)
def fee (n : ℕ) : ℝ := n * (1 / p.B ^ 160 + 1 / p.B ^ 160)
def Room : Prop := 10 ^ 8 ≤ Real.log p.B
theorem step_nonneg : 0 ≤ step p := by
  unfold step
  positivity
variable {p}
namespace Room
variable (h : Room p)
include h
theorem log : Real.log p.B ≤ step p := by
  unfold step
  have hL : (10 ^ 8 : ℝ) ≤ Real.log p.B := h
  have hL1 : 1 ≤ Real.log p.B := by linarith
  have hL3 : 10 ≤ Real.log p.B ^ 3 :=
    (by linarith : (10 : ℝ) ≤ Real.log p.B).trans (le_self_pow₀ hL1 (by decide))
  have hmul : 10 * Real.log p.B ≤ Real.log p.B ^ 4 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right hL3 (by linarith)
  linarith
theorem fan : 10000 * Real.log p.W ^ 2 ≤ step p := by
  unfold step
  have hL : (10 ^ 8 : ℝ) ≤ Real.log p.B := h
  have hW : Real.log p.W = 5000 * Real.log p.B := by
    rw [Params.W, Real.log_pow]
    push_cast
    rfl
  have hsq : (10 ^ 16 : ℝ) ≤ Real.log p.B ^ 2 := by
    have hmul := mul_le_mul hL hL (by positivity) (by linarith)
    rw [← sq] at hmul
    linarith
  have h4 : (25 * 10 ^ 11 : ℝ) * Real.log p.B ^ 2 ≤ Real.log p.B ^ 4 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [hW]
  linarith
theorem gap : 1000 * Real.log p.B ≤ step p := by
  unfold step
  have hL : (10 ^ 8 : ℝ) ≤ Real.log p.B := h
  have hL1 : 1 ≤ Real.log p.B := by linarith
  have hL3 : 10000 ≤ Real.log p.B ^ 3 :=
    (by linarith : (10000 : ℝ) ≤ Real.log p.B).trans (le_self_pow₀ hL1 (by decide))
  have hmul : 10000 * Real.log p.B ≤ Real.log p.B ^ 4 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right hL3 (by linarith)
  linarith
theorem two : Real.log 2 ≤ step p := by
  exact le_trans (Real.log_le_log (by positivity) (by linarith [p.B_ge])) h.log
theorem bins : Fintype.card p.Bin ≤ Real.exp (step p) := by
  refine p.card_bin_le.trans ?_
  rw [← Real.exp_log (pow_pos p.B_pos 381), Real.log_pow]
  apply Real.exp_le_exp.mpr
  have hL : (10 ^ 8 : ℝ) ≤ Real.log p.B := h
  have hgap := h.gap
  push_cast
  linarith
theorem fits {d : ℕ} (hd : d ≤ 10 * p.k) : d * step p ≤ p.B ^ 4 := by
  unfold step
  have hL : (10 ^ 8 : ℝ) ≤ Real.log p.B := h
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h1 : Real.log p.B / 5 ≤ Real.exp (Real.log p.B / 5) := by
    linarith [Real.add_one_le_exp (Real.log p.B / 5)]
  have h2 : (Real.log p.B / 5) ^ 5 ≤ p.B := calc
    (Real.log p.B / 5) ^ 5 ≤ Real.exp (Real.log p.B / 5) ^ 5 :=
      pow_le_pow_left₀ (by linarith) h1 5
    _ = Real.exp (5 * (Real.log p.B / 5)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
    _ = p.B := by rw [show (5 : ℝ) * (Real.log p.B / 5) = Real.log p.B by ring, Real.exp_log p.B_pos]
  have hL4 : Real.log p.B ^ 4 ≤ p.B := by
    have h3125 : 3125 * Real.log p.B ^ 4 ≤ Real.log p.B ^ 5 := by
      rw [show (5 : ℕ) = 1 + 4 by rfl, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) 4)
    rw [div_pow] at h2
    linarith
  have hd' : (d : ℝ) ≤ 10 * p.k := by exact_mod_cast hd
  calc (d : ℝ) * (Real.log p.B ^ 4 / 10)
      ≤ 10 * p.k * (Real.log p.B ^ 4 / 10) :=
        mul_le_mul_of_nonneg_right hd' (by positivity)
    _ = p.k * Real.log p.B ^ 4 := by ring
    _ ≤ p.B * p.B := mul_le_mul p.k_le hL4 (pow_nonneg (by linarith) 4) p.B_pos.le
    _ = p.B ^ 2 := by ring
    _ ≤ p.B ^ 4 := pow_le_pow_right₀ hB1 (by decide)
end Room
variable (p)
theorem fee_nonneg (n : ℕ) : 0 ≤ fee p n := by
  have := p.B_pos
  unfold fee
  positivity
theorem fee_branch (n : ℕ) :
    (Fintype.card p.Bin : ℝ) * Fintype.card p.Bin * fanFee p n ≤
      fee p n - (fanFee p n + fanFee p n) := by
  unfold fanFee fee
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hcard : (Fintype.card p.Bin : ℝ) * Fintype.card p.Bin + 2 ≤ p.B ^ 763 := by
    have hc := p.card_bin_le
    have hc2 : (Fintype.card p.Bin : ℝ) * Fintype.card p.Bin ≤ p.B ^ 762 := calc
      _ ≤ p.B ^ 381 * p.B ^ 381 :=
        mul_le_mul hc hc (Nat.cast_nonneg _) (pow_nonneg p.B_pos.le _)
      _ = p.B ^ 762 := by ring
    have h1 : (1 : ℝ) ≤ p.B ^ 762 := one_le_pow₀ hB1
    have h3 : 3 * p.B ^ 762 ≤ p.B ^ 763 := by
      rw [show (763 : ℕ) = 1 + 762 by rfl, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) (pow_nonneg p.B_pos.le _)
    linarith
  have hratio : ((Fintype.card p.Bin : ℝ) * Fintype.card p.Bin + 2) * (1 / p.W + 1 / p.W) ≤
      1 / p.B ^ 160 + 1 / p.B ^ 160 := by
    rw [show 1 / p.W + 1 / p.W = 2 / p.W by ring,
      show 1 / p.B ^ 160 + 1 / p.B ^ 160 = 2 / p.B ^ 160 by ring,
      mul_div_assoc', div_le_div_iff₀ p.W_pos (pow_pos p.B_pos 160), Params.W]
    calc ((Fintype.card p.Bin : ℝ) * Fintype.card p.Bin + 2) * 2 * p.B ^ 160
        ≤ p.B ^ 763 * 2 * p.B ^ 160 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity))
            (pow_nonneg p.B_pos.le 160)
      _ = 2 * p.B ^ 923 := by ring
      _ ≤ 2 * p.B ^ 5000 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by decide)) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg n)
  linarith
theorem fee_total (n : ℕ) : p.k * (3 * fee p n) ≤ n / p.B ^ 120 := by
  unfold fee
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h1 : (p.k : ℝ) * (3 * (1 / p.B ^ 160 + 1 / p.B ^ 160)) ≤ 1 / p.B ^ 120 := by
    rw [show (p.k : ℝ) * (3 * (1 / p.B ^ 160 + 1 / p.B ^ 160)) = 6 * p.k / p.B ^ 160 by ring,
      div_le_div_iff₀ (pow_pos p.B_pos 160) (pow_pos p.B_pos 120), one_mul]
    calc 6 * (p.k : ℝ) * p.B ^ 120 ≤ 6 * p.B * p.B ^ 120 :=
        mul_le_mul_of_nonneg_right (by linarith [p.k_le]) (pow_nonneg p.B_pos.le _)
      _ ≤ p.B * p.B * p.B ^ 120 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) p.B_pos.le) (pow_nonneg p.B_pos.le _)
      _ = p.B ^ 122 := by ring
      _ ≤ p.B ^ 160 := pow_le_pow_right₀ hB1 (by decide)
  calc (p.k : ℝ) * (3 * (n * (1 / p.B ^ 160 + 1 / p.B ^ 160)))
      = n * (p.k * (3 * (1 / p.B ^ 160 + 1 / p.B ^ 160))) := by ring
    _ ≤ n * (1 / p.B ^ 120) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    _ = n / p.B ^ 120 := by ring
def allowance (d : ℕ) : ℝ := d * step p
theorem allowance_nonneg (d : ℕ) : 0 ≤ allowance p d :=
  mul_nonneg (Nat.cast_nonneg _) (step_nonneg _)
theorem allowance_mono : Monotone (allowance p) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (step_nonneg _)
theorem allowance_succ (d : ℕ) : allowance p (d + 1) = allowance p d + step p := by
  simp [allowance, add_mul]
variable {n : ℕ} {E R : Type} [Ring R]
def Width (x : Sig n E (R × R)) (d : ℕ) : Prop :=
  Narrow x (allowance p d)
namespace Width
variable {p} {x y : Sig n E (R × R)} {a b : ℕ}
theorem mono (hx : Width p x a) (hab : a ≤ b) : Width p x b := by
  have e := allowance_mono p hab
  exact fun i j => ⟨(hx i j).1.mono e, (hx i j).2.mono e⟩
theorem start (h : Room p) (hx : Narrow x (Real.log p.B)) : Width p x 1 := by
  have e : Real.log p.B ≤ allowance p 1 := by simpa [allowance] using h.log
  exact fun i j => ⟨(hx i j).1.mono e, (hx i j).2.mono e⟩
theorem finish (hx : Width p x (10 * p.k)) : Narrow x (p.k * Real.log p.B ^ 4) := by
  have e : allowance p (10 * p.k) = p.k * Real.log p.B ^ 4 := by
    unfold allowance step
    push_cast
    ring
  rwa [← e]
theorem scramble (hx : Width p x a) (π : E → Equiv.Perm (Fin n)) :
    Width p (scramble π x) a :=
  fun i j => hx ((π j).symm i) j
theorem sub (hx : Width p x a) (hy : Width p y a) (h : Room p) :
    Width p (x - y) (a + 1) := by
  have e := add_le_add_right h.two (allowance p a)
  intro i j
  rw [allowance_succ]
  exact ⟨((hx i j).1.sub_same (hy i j).1).mono e,
    ((hx i j).2.sub_same (hy i j).2).mono e⟩
theorem mul (hx : Width p x a) (hy : Width p y b) :
    Width p (x * y) (a + b) := by
  have e : allowance p (a + b) = allowance p a + allowance p b := by simp [allowance, add_mul]
  intro i j
  rw [e]
  exact ⟨(hx i j).1.mul (hy i j).1, (hx i j).2.mul (hy i j).2⟩
theorem sum {ι : Type} {s : Finset ι} {f : ι → Sig n E (R × R)}
    (hf : ∀ k ∈ s, Width p (f k) a) (hs : s.card ≤ Real.exp (step p)) :
    Width p (∑ k ∈ s, f k) (a + 1) := by
  intro i j
  simp only [allowance_succ, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
  exact ⟨.sum_of_card (fun k hk => (hf k hk i j).1) hs,
    .sum_of_card (fun k hk => (hf k hk i j).2) hs⟩
end Width
end
open Birth
variable {q : ℕ} {p : Params q} {K : Type} [Field K]
variable {n : ℕ} {E : Type} {S T : State}
abbrev Duo (K : Type) [Field K] := 𝓞 K × 𝓞 K
abbrev Vec (K : Type) [Field K] (n : ℕ) := Fin n → Duo K
def packet {I : Type} (y : E → I → Vec K n) (i : I) : Sig n E (Duo K) :=
  fun l e => y e i l
def vec₁ (y : E → Vec K n × Vec K n) : Sig n E (Duo K) := fun l e => (y e).1 l
def vec₂ (y : E → Vec K n × Vec K n) : Sig n E (Duo K) := fun l e => (y e).2 l
def pull (f : Hom S T) (x : Sig n S.E (Duo K)) : Sig n T.E (Duo K) := fun l => x l ∘ f
structure Packets (W : Walls p) (S : State) (U : Cell) (x : Sig n S.E (Duo K))
    (d : ℕ) (y : S.E → p.Bin → Vec K n) : Prop where
  total : ∑ i, packet y i = x
  held (i) : Held S.view (U ⊔ W.poly i) (packet y i)
  width (i) : Width p (packet y i) d
structure Toolkit (K : Type) [Field K] (W : Walls p) : Prop where
  room : Room p
  fan {S : State} {U n x d} : Held S.view U x → Width p x d → d ≤ 10 * p.k →
    Can S (fanFee p n) fun T f (y : T.E → p.Bin → Vec K n) =>
      Packets W T U (pull f x) (d + 1) y
  gap {S : State} {n x d} : Held S.view p.Kcom x → Width p x d → d ≤ 10 * p.k →
    Can S (fee p n) fun T f (y : T.E → Vec K n × Vec K n) =>
      Gap p T.view (pull f x) (vec₁ y) (vec₂ y) ∧
        Width p (vec₁ y) (d + 1) ∧ Width p (vec₂ y) (d + 1)
theorem toolkit [NumberField K] (hr : Room p)
    (hf : Fan.Splitting K p.W) (hg : Fan.Splitting K p.B) :
    ∃ W : Walls p, Toolkit K W := by
  have hc : p.count ≤ p.W := calc
    (p.count : ℝ) ≤ Fintype.card p.Bin := by rw [p.card_bin]; push_cast; linarith
    _ ≤ p.B ^ 381 := p.card_bin_le
    _ ≤ p.W := by rw [Params.W]; exact pow_le_pow_right₀ (by linarith [p.B_ge]) (by decide)
  obtain ⟨wall, hwall, split⟩ := hf.split p.fan hc
  refine ⟨⟨wall, hwall⟩, hr, ?_, ?_⟩
  · intro S U n x d hx wx hd
    have hl := allowance_nonneg p d
    have hu : allowance p d ≤ p.W := (hr.fits hd).trans
      (by rw [Params.W]; exact pow_le_pow_right₀ (by linarith [p.B_ge]) (by decide))
    have inc : allowance p d + 10000 * Real.log p.W ^ 2 ≤ allowance p (d + 1) := by
      rw [allowance_succ]
      exact add_le_add_right hr.fan _
    have pair (i) :=
      (split S U (lead x i) hl hu (fun e => (wx i e).1) (hx.lead i)).prod
        (split S U (full x i) hl hu (fun e => (wx i e).2) (hx.full i))
    refine ((Can.pi pair).mono (by simp [fanFee, mul_add])).map
      (fun _ z j i => ((z i).1 j, (z i).2 j)) ?_
    intro T f z hz
    constructor
    · funext i e
      simp only [Finset.sum_apply]
      apply Prod.ext
      · rw [Prod.fst_sum]
        exact (hz i).1.1 e
      · rw [Prod.snd_sum]
        exact (hz i).2.1 e
    · exact fun j i => ((hz i).1.2.1 j).pair ((hz i).2.2.1 j)
    · exact fun j i e => ⟨((hz i).1.2.2 e j).mono inc, ((hz i).2.2.2 e j).mono inc⟩
  · intro S n x d hx wx hd
    have hl := allowance_nonneg p d
    have hu : allowance p d ≤ p.B ^ 4 := hr.fits hd
    have inc : allowance p d + 1000 * Real.log p.B ≤ allowance p (d + 1) := by
      rw [allowance_succ]
      exact add_le_add_right hr.gap _
    have pair (i) :=
      (hg.gap S p.Kcom (lead x i) hl hu (fun e => (wx i e).1) (hx.lead i)).prod
        (hg.gap S p.Kcom (full x i) hl hu (fun e => (wx i e).2) (hx.full i))
    refine ((Can.pi pair).mono (by simp [fee, mul_add])).map
      (fun _ z => (fun i => ((z i).1.1, (z i).2.1), fun i => ((z i).1.2, (z i).2.2))) ?_
    intro T f z hz
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · funext i e
      exact Prod.ext ((hz i).1.1 e) ((hz i).2.1 e)
    · exact fun i => (hz i).1.2.1.pair (hz i).2.2.1
    · exact fun i => (hz i).1.2.2.1.pair (hz i).2.2.2.1
    · exact fun i e => ⟨((hz i).1.2.2.2.1 e).mono inc, ((hz i).2.2.2.2.1 e).mono inc⟩
    · exact fun i e => ⟨((hz i).1.2.2.2.2 e).mono inc, ((hz i).2.2.2.2.2 e).mono inc⟩
variable {W : Walls p} {d : ℕ}
def target (p : Params q) : ℝ := p.k * Real.log p.B ^ 4
theorem Room.sum (h : Room p) {s : Finset p.Bin} {x : p.Bin → Sig n E (Duo K)}
    (hx : ∀ i, Width p (x i) d) :
    Width p (∑ i ∈ s, x i) (d + 1) :=
  .sum (fun i _ => hx i)
    ((Nat.cast_le.mpr (Finset.card_le_univ _)).trans h.bins)
theorem Toolkit.branch (tk : Toolkit K W) (hd : d < p.k)
    {X Y : Sig n S.E (Duo K)} {U : Cell} (hU : p.Kcom ≤ U)
    (hX : Held S.view U X) (hY : Held S.view p.Kup Y)
    (wX : Width p X 2) (wY : Width p Y (10 * d)) :
    Can S (fee p n) fun T f (z : T.E → Vec K n) =>
      Width p (Function.swap z) (10 * d + 8) ∧
      ∃ b : Branch p n T.E (Duo K),
        b.Valid T.view W U (pull f X) (pull f Y) ∧
        b.out (d + 1) = Function.swap z ∧ BranchNarrow b (target p) := by
  refine ((tk.fan hX wX (by omega)).prod (tk.fan hY wY (by omega))).thenDo ?_
  intro T f xy hxy
  obtain ⟨hx, hy⟩ := hxy T (.id T)
  have prod (ij : p.Bin × p.Bin) := tk.fan
    (((hx.held ij.1).mono (hU.trans le_sup_left)).mul
      ((hy.held ij.2).mono (p.Kcom_le_Kup.trans le_sup_left)))
    (((hx.width ij.1).mul (hy.width ij.2)).mono
      (show _ ≤ 10 * d + 4 by omega))
    (by omega)
  refine ((Can.pi prod).mono ?_).map
    (fun _ w => ∑ i, ∑ j, ∑ l ∈ retained (d + 1) i j, w (i, j) l) ?_
  · simpa using fee_branch p n
  intro T' g z hz
  obtain ⟨hx', hy'⟩ := hxy T' g
  let b : Branch p n T'.E (Duo K) :=
    ⟨packet (fun e => (xy (g e)).1), packet (fun e => (xy (g e)).2),
      fun i j => packet (fun e => z e (i, j))⟩
  have v : b.Valid T'.view W U (pull (f.trans g) X) (pull (f.trans g) Y) :=
    ⟨hx'.total, hy'.total, fun i j => (hz (i, j)).total,
      hx'.held, hy'.held, fun i j => (hz (i, j)).held⟩
  have out : b.out (d + 1) = Function.swap
      (fun e => ∑ i, ∑ j, ∑ l ∈ retained (d + 1) i j, z e (i, j) l) := by
    funext k e
    simp [b, Branch.out, packet, Function.swap]
  refine ⟨?_, b, v, out, ?_, ?_⟩
  · rw [← out, Branch.out]
    exact tk.room.sum fun i => tk.room.sum fun j => tk.room.sum (hz (i, j)).width
  · exact fun i => ((hx'.width i).mono (by omega)).finish
  · exact fun j => ((hy'.width j).mono (by omega)).finish
def later (s : Setup p S.view n (Duo K)) (f : Hom S T) : Setup p T.view n (Duo K) :=
  ⟨s.walls, s.ctrl ∘ f, pull f s.Y, s.hctrl.pull f.map, fun i => (s.hY i).pull f.map⟩
def CanRun (s : Setup p S.view n (Duo K)) (d : ℕ) : Prop :=
  Can S (d * (3 * fee p n)) fun T f (av : T.E → Vec K n × Vec K n) =>
    Width p (vec₁ av) 2 ∧ Width p (vec₂ av) (10 * d) ∧
      ∃ u, Run (later s f) u (vec₁ av) d (vec₂ av)
def CanEnd (s : Setup p S.view n (Duo K)) (d : ℕ) : Prop :=
  Can S (d * (3 * fee p n) + 2 * fee p n) fun T f (ar : T.E → Vec K n × Vec K n) =>
    Width p (vec₁ ar) 2 ∧ Width p (vec₂ ar) (10 * d + 9) ∧
      ∃ (u v : Sig n T.E (Duo K)) (b : Fork p n T.E (Duo K)),
        Run (later s f) u (vec₁ ar) d v ∧ b.Valid (later s f) (vec₁ ar) v ∧
        b.raw (later s f).ctrl (d + 1) = vec₂ ar ∧
        BranchNarrow b.fst (target p) ∧ BranchNarrow b.snd (target p)
namespace Toolkit
variable {s : Setup p S.view n (Duo K)}
theorem start (tk : Toolkit K s.walls) (w : Width p s.Y 1) :
    CanRun s 1 := by
  refine ((tk.gap s.held_b (w.scramble _) (by have := p.k_pos; omega)).mono ?_).map
    (fun _ z => (z.2, z.1)) ?_
  · push_cast
    linarith [fee_nonneg p n]
  · rintro T f z ⟨hz, w₁, w₂⟩
    exact ⟨w₂, w₁.mono (by decide), _, .start hz⟩
theorem fork (tk : Toolkit K s.walls) (w : Width p s.Y 1) (hd : d < p.k)
    (h : CanRun s d) : CanEnd s d := by
  refine Can.bind h (2 * fee p n) le_rfl ?_
  intro T f av hav
  obtain ⟨wa, wv, _, hr⟩ := hav T (.id T)
  let t := later s f
  have wy : Width p t.Y 1 := fun i e => w i (f e)
  have hc : T.center.HoldsOn p.Kup t.ctrl⁻¹ :=
    fun z hz => t.hctrl_inv z (p.Kup_le_S hz)
  have first := tk.branch hd p.Kcom_le_Kin t.hY
    (hr.held.scramble hc) (wy.mono (by decide)) (wv.scramble _)
  have second := tk.branch hd p.Kcom_le_Kdown hr.initial.held_down hr.held wa wv
  rw [two_mul]
  refine (first.prod second).map
    (fun e z => ((av e).1, fun i => z.1 ((t.ctrl e).symm i) - z.2 i)) ?_
  rintro U g z ⟨⟨w₁, b₁, h₁, e₁, n₁⟩, w₂, b₂, h₂, e₂, n₂⟩
  obtain ⟨wa', -, u, hr'⟩ := hav U g
  let π := (later s (f.trans g)).ctrl
  refine ⟨wa', (w₁.scramble π).sub w₂ tk.room, u, _, ⟨b₁, b₂⟩, hr', ⟨h₁, h₂⟩, ?_, n₁, n₂⟩
  change scramble π (b₁.out _) - b₂.out _ = _
  rw [e₁, e₂]
  rfl
theorem split_raw (tk : Toolkit K s.walls) (hd : d < p.k)
    (h : CanEnd s d) : CanRun s (d + 1) := by
  refine Can.bind h (fee p n) (by push_cast; exact le_of_eq (by ring)) ?_
  intro T f ar har
  obtain ⟨-, wr, _, _, _, -, hb, e, -⟩ := har T (.id T)
  have held : Held T.view p.Kcom (vec₂ ar) := e ▸ hb.held_raw (d + 1)
  refine (tk.gap held wr (by omega)).map (fun t z => ((ar t).1, z.1)) ?_
  rintro U g z ⟨hz, w, -⟩
  obtain ⟨wa, -, u, v, b, hr, hb', e', -⟩ := har U g
  refine ⟨wa, w.mono (by omega), u, .step (a' := vec₂ z) hr hb' ?_⟩
  rw [e']
  exact hz
theorem run (tk : Toolkit K s.walls) (w : Width p s.Y 1) (ld : 1 ≤ d) (hd : d ≤ p.k) :
    CanRun s d := by
  induction d, ld using Nat.le_induction with
  | base => exact tk.start w
  | succ d _ ih => exact tk.split_raw hd (tk.fork w hd (ih (by omega)))
end Toolkit
end Build
open Build Birth
theorem construct (split : Fan.SplittingThm) : Construction := by
  intro K _ _
  obtain ⟨C, splitK⟩ := split K
  refine ⟨max C (Real.exp (10 ^ 8)), ?_⟩
  intro q p hp n S ctrl Y hc hy wy
  have hr : Room p := (Real.le_log_iff_exp_le p.B_pos).mpr ((le_max_right ..).trans hp)
  have hB : C ≤ p.B := (le_max_left ..).trans hp
  have hW : C ≤ p.W := hB.trans
    (by rw [Params.W]; exact le_self_pow₀ (by linarith [p.B_ge]) (by decide))
  obtain ⟨W, tk⟩ := toolkit hr (splitK _ hW) (splitK _ hB)
  let s : Setup p S.view n (Duo K) := ⟨W, ctrl, Y, hc, hy⟩
  have w : Width p s.Y 1 := .start hr wy
  let d := p.k - 1
  have hk := p.k_ge
  have hd : d < p.k := by omega
  have de : d + 1 = p.k := by omega
  have run : CanRun s d := Toolkit.run tk w (by omega) hd.le
  have ending : CanEnd s d := Toolkit.fork tk w hd run
  obtain ⟨T, f, hf, ar, har⟩ := ending
  obtain ⟨-, wr, u, v, b, run', hb, e, n₁, n₂⟩ := har T (.id T)
  refine ⟨T, f, hf.mono ?_, later s f, rfl, rfl, b, ⟨u, _, v, run', hb⟩, ?_, n₁, n₂⟩
  · refine le_trans ?_ (fee_total p n)
    rw [← de]
    push_cast
    linarith only [fee_nonneg p n]
  · rw [de] at e
    rw [← e] at wr
    exact (wr.mono (by omega)).finish
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Derived ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable [CommRing R] {s : Setup p V n R} {d h : ℕ} {x y : Sig n E R}
namespace Derived
theorem pos (hx : Derived s d h x) : 0 < d := by
  induction hx <;> omega
theorem held (hx : Derived s d h x) : Held V p.Kcom x := by
  induction hx with
  | input => exact s.hY.mono p.Kcom_le_Kin
  | mono _ _ ih => exact ih
  | zero => exact .zero
  | sub _ _ ix iy => exact ix.sub iy
  | perm _ hπ ih => exact ih.scramble (fun z hz ↦ hπ z (p.Kcom_le_S hz))
  | gap _ sp => exact sp.held_up.mono p.Kcom_le_Kup
  | fan _ hw i => exact (hw i).mono le_sup_left
  | filtered _ _ _ _ _ hw => exact (hw _).mono le_sup_left
theorem neg (hx : Derived s d h x) : Derived s d h (-x) := by
  simpa using (Derived.zero hx.pos).sub hx
theorem add (hx : Derived s d h x) (hy : Derived s d h y) :
    Derived s d h (x + y) := by
  simpa using hx.sub hy.neg
theorem sum {I : Type} {t : Finset I} {z : I → Sig n E R} (hd : 0 < d)
    (hz : ∀ i ∈ t, Derived s d h (z i)) :
    Derived s d h (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ add) (zero hd) hz
theorem gap_down (hx : Derived s d h x) {u a : Sig n E R}
    (sp : Gap p V x u a) : Derived s d h a := by
  simpa [← sp.add_eq] using hx.sub (hx.gap sp)
end Derived
theorem Setup.derived_b (s : Setup p V n R) :
    Derived s 1 1 s.b :=
  Derived.input.perm s.hctrl
namespace Branch.Valid
variable {g : Branch p n E R} {U : Cell} {X Y : Sig n E R}
theorem derived_x (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (i : p.Bin) :
    Derived s 1 h (g.x i) :=
  .fan (hg.sum_x.symm ▸ hX)
    (fun _ ↦ (hg.held_x _).mono (sup_le_sup_right hU _)) i
theorem derived_y (hg : g.Valid V s.walls U X Y)
    (hY : Derived s d h Y) (j : p.Bin) :
    Derived s d h (g.y j) :=
  .fan (hg.sum_y.symm ▸ hY)
    (fun _ ↦ (hg.held_y _).mono (sup_le_sup_right p.Kcom_le_Kup _)) j
theorem derived_w (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (hY : Derived s d h Y)
    {i j l : p.Bin} (hr : i.Retain j l (d + 1)) :
    Derived s (d + 1) (h + 1) (g.w i j l) :=
  .filtered (hg.derived_x hU hX i) (hg.derived_y hY j)
    ((hg.held_x i).mono (sup_le_sup_right hU _))
    ((hg.held_y j).mono (sup_le_sup_right p.Kcom_le_Kup _))
    (hg.sum_w i j) (hg.held_w i j) hr
theorem derived_out (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (hY : Derived s d h Y) :
    Derived s (d + 1) (h + 1) (g.out (d + 1)) := by
  have hd : 0 < d + 1 := Nat.succ_pos _
  exact .sum hd (fun _ _ ↦ .sum hd (fun _ _ ↦ .sum hd fun _ hl ↦
    hg.derived_w hU hX hY (mem_retained.mp hl)))
end Branch.Valid
variable {u a v : Sig n E R} {f : Fork p n E R}
theorem Fork.Valid.derived_raw (hf : f.Valid s a v) (ha : Derived s 1 (h + 1) a)
    (hv : Derived s d h v) :
    Derived s (d + 1) (h + 3) (f.raw s.ctrl (d + 1)) := by
  have hv' : Derived s d (h + 1) (scramble s.ctrl⁻¹ v) := hv.perm s.hctrl_inv
  have hY : Derived s 1 (h + 1) s.Y := Derived.input.mono (Nat.zero_le _)
  have hf₁ := hf.fst.derived_out p.Kcom_le_Kin hY hv'
  have hf₂ := hf.snd.derived_out p.Kcom_le_Kdown ha (hv.mono (Nat.le_succ h))
  exact (hf₁.perm s.hctrl).sub (hf₂.mono (Nat.le_succ _))
theorem Run.derived_u (hr : Run s u a d v) : Derived s 1 1 u :=
  s.derived_b.gap hr.initial
theorem Run.derived_a (hr : Run s u a d v) : Derived s 1 1 a :=
  s.derived_b.gap_down hr.initial
theorem Run.derived (hr : Run s u a d v) : Derived s d (3 * d) v := by
  induction hr with
  | start sp =>
    exact (s.derived_b.gap sp).mono (by decide)
  | step prev hf sp ih =>
    rw [Nat.mul_succ]
    exact (hf.derived_raw (prev.derived_a.mono (Nat.succ_pos _)) ih).gap sp
theorem Run.derived_raw (hr : Run s u a d v) (hf : f.Valid s a v) :
    Derived s (d + 1) (3 * (d + 1)) (f.raw s.ctrl (d + 1)) := by
  rw [Nat.mul_succ]
  exact hf.derived_raw (hr.derived_a.mono (Nat.succ_pos _)) hr.derived
theorem Pulse.derived {o : Sig n E R} (ho : Pulse s o) : Derived s p.k (3 * p.k) o := by
  rcases ho with ⟨f, ⟨u, a, v, hr, hf⟩, rfl⟩
  simpa only [Nat.sub_add_cancel p.k_pos] using hr.derived_raw hf
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Mirror ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
open scoped Classical
open Reflection.Mirror
theorem mirrorData {q : ℕ} (p : Params q) :
    MirrorData p.T p.K0sites p.Kinsites p.Ssites where
  one_le := by
    rw [T]
    exact one_le_pow₀ (by linarith [p.B_ge])
  origin := by simp [K0sites]
  subset := Finset.subset_insert _ _
  upper := by simp [K0sites, p.W_pos.le]
  zero_cone P hP hcone := by
    intro x hx
    simp only [K0sites, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp
    · simpa [plane_inner] using (mul_nonneg hP.le p.W_pos.le)
    · simpa [plane_inner, ← add_mul] using
        mul_nonpos_of_nonpos_of_nonneg (show P 0 + P 1 ≤ 0 by linarith) p.W_pos.le
  same_support P _ hcone x hx := by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · refine ⟨0, by simp [K0sites], ?_⟩
      simp [plane_inner, lowerSite]
      linarith only [mul_le_mul_of_nonneg_left hcone p.W_pos.le]
    · exact ⟨x, hx', le_rfl⟩
  shared := p.zero_mem_Ssites
  lower := by
    have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
    intro x hx
    simp only [Ssites, common, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals simp [upTip, lowerSite, p.W_pos.le, pow_nonneg p.B_pos.le, he]
  axis := by
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have ht : p.T ≤ p.extent := by rw [T, extent]; exact pow_le_pow_right₀ hB1 (by decide)
    refine ⟨-p.extent, p.extent, neg_le_neg ht, ht, by simp [Ssites], by simp [Ssites], ?_⟩
    have hw : p.W ≤ p.extent := by rw [W, extent]; exact pow_le_pow_right₀ hB1 (by decide)
    have he : 0 ≤ p.extent := p.W_pos.le.trans hw
    simp [K0sites, he, hw, (neg_nonpos.mpr he).trans p.W_pos.le,
      (neg_nonpos.mpr p.W_pos.le).trans he]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Support ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical
variable {q : ℕ} (p : Params q) (P : Plane)
private theorem coords {K : Cell} (x y : ℝ) (h : !₂[x, y] ∈ K) :
    P 0 * x + P 1 * y ≤ K.support P := by
  simpa [plane_inner, mul_comm] using K.inner_le_support h P
theorem Kcom_horizontal :
    -p.W * P 0 ≤ p.Kcom.support P := by
  rw [mul_comm]
  simpa using (coords P (K := p.Kcom) (-p.W) 0 (Cell.mem_hull (by simp [common])))
theorem Kcom_lower :
    p.W * (-p.T * P 0 - P 1) ≤ p.Kcom.support P := by
  rw [show p.W * (-p.T * P 0 - P 1) =
    P 0 * (-p.W * p.T) + P 1 * (-p.W) by ring]
  exact coords P _ _ (Cell.mem_hull (by simp [common, lowerSite]))
theorem Kin_diagonal :
    p.W * (P 0 + P 1) ≤ p.Kin.support P := by
  rw [mul_comm, add_mul]
  exact coords P _ _ (Cell.mem_hull (by simp [Kinsites, K0sites]))
theorem S_lower :
    p.B ^ 6000 * (|P 0| + max (-P 1) 0) ≤ p.S.support P := by
  change p.extent * _ ≤ _
  have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
  rw [mul_comm, add_mul, abs_eq_max_neg, max_mul_of_nonneg _ _ he, max_mul_of_nonneg _ _ he,
    neg_mul, ← mul_neg, neg_mul, ← mul_neg, show 0 * p.extent = P 1 * 0 by simp]
  simp only [max_def]; split_ifs
  all_goals exact coords P _ _ (Cell.mem_hull (by simp [Ssites]))
theorem S_horizontal :
    p.B ^ 6000 * |P 0| ≤ p.S.support P :=
  le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right _ _))
    (pow_nonneg p.B_pos.le _)) (p.S_lower P)
private theorem gap_scale : p.g * p.B ^ 210 = p.B ^ 10 := by
  rw [show 210 = 200 + 10 by rfl, pow_add, ← mul_assoc, g,
    inv_mul_cancel₀ (pow_ne_zero _ p.B_pos.ne'), one_mul]
variable {P}
theorem Kup_lower (h : 0 < P 0) (hs : slope P ≤ 2 * p.g) :
    p.B ^ 10 * P 0 ≤ p.Kup.support P := by
  have hm : p.upTip ∈ p.Kup := Cell.seg_le.mp le_sup_right
  apply le_trans _ (coords P _ _ hm)
  have := mul_le_mul_of_nonneg_right ((div_le_iff₀ h).mp hs) (pow_nonneg p.B_pos.le 210)
  linarith only [this, congrArg (· * P 0) p.gap_scale]
theorem Kdown_lower (h : 0 < P 0) (hs : -(2 * p.g) ≤ slope P) :
    p.B ^ 10 * P 0 ≤ p.Kdown.support P := by
  have hm : p.downTip ∈ p.Kdown := Cell.seg_le.mp le_sup_right
  apply le_trans _ (coords P _ _ hm)
  have := mul_le_mul_of_nonneg_right ((le_div_iff₀ h).mp hs) (pow_nonneg p.B_pos.le 210)
  linarith only [this, congrArg (· * P 0) p.gap_scale]
private theorem gap_cost (h : p.eta ≤ P 0) : p.B ^ 4 < p.B ^ 10 * P 0 := by
  have hB1 : 1 < p.B := lt_of_lt_of_le (by norm_num) p.B_ge
  calc p.B ^ 4 < p.B ^ 8 := pow_lt_pow_right₀ hB1 (by decide)
    _ = p.B ^ 10 * p.eta := by
      rw [eta, show (10 : ℕ) = 8 + 2 by rfl, pow_add, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ p.B_pos.ne'), mul_one]
    _ ≤ p.B ^ 10 * P 0 := mul_le_mul_of_nonneg_left h (pow_nonneg p.B_pos.le _)
theorem Kup_slope (h : p.eta ≤ P 0) (hU : p.Kup.support P ≤ p.B ^ 4) :
    2 * p.g < slope P := by
  by_contra! hs
  exact (p.gap_cost h).not_ge ((p.Kup_lower (p.eta_pos.trans_le h) hs).trans hU)
theorem Kdown_slope (h : p.eta ≤ P 0) (hD : p.Kdown.support P ≤ p.B ^ 4) :
    slope P < -(2 * p.g) := by
  by_contra! hs
  exact (p.gap_cost h).not_ge ((p.Kdown_lower (p.eta_pos.trans_le h) hs).trans hD)
theorem Kin_slope (h : p.eta ≤ P 0) (hI : p.Kin.support P ≤ p.B ^ 4) :
    slope P < -(2 * p.g) := by
  by_contra! hs
  have hp := p.eta_pos.trans_le h
  have hl : P 0 / 2 ≤ P 0 + P 1 := by
    have hsmall : 2 * p.g ≤ 1 / 2 := by
      rw [g, mul_inv_le_iff₀ (pow_pos p.B_pos _)]
      have h4 : (4 : ℝ) ≤ p.B ^ 200 :=
        (by linarith [p.B_ge] : (4 : ℝ) ≤ p.B).trans
          (le_self_pow₀ (by linarith [p.B_ge]) (by decide))
      linarith
    linarith only [(le_div_iff₀ hp).mp hs, mul_le_mul_of_nonneg_right hsmall hp.le]
  have := (mul_le_mul_of_nonneg_left hl p.W_pos.le).trans ((p.Kin_diagonal P).trans hI)
  have hbig : p.B ^ 4 < p.W * (P 0 / 2) := by
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hB2 : 2 < p.B := by linarith [p.B_ge]
    have h1 : 2 * p.B ^ 4 < p.B ^ 4998 := calc
      2 * p.B ^ 4 < p.B * p.B ^ 4 := mul_lt_mul_of_pos_right hB2 (pow_pos p.B_pos _)
      _ = p.B ^ 5 := by ring
      _ ≤ p.B ^ 4998 := pow_le_pow_right₀ hB1 (by decide)
    have h2 : p.B ^ 4998 / 2 = p.W * (p.eta / 2) := by
      rw [W, eta, show (5000 : ℕ) = 4998 + 2 by rfl, pow_add, ← mul_div_assoc, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ p.B_pos.ne'), mul_one]
    exact (by linarith : p.B ^ 4 < p.B ^ 4998 / 2).trans_le
      (h2 ▸ mul_le_mul_of_nonneg_left (by linarith) p.W_pos.le)
  exact (not_le_of_gt hbig) this
theorem gap_unique (h : p.eta ≤ P 0) :
    p.B ^ 4 < p.Kup.support P ∨ p.B ^ 4 < p.Kdown.support P := by
  by_contra! hh
  linarith only [p.Kup_slope h hh.1, p.Kdown_slope h hh.2, p.g_pos]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Wall ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {q : ℕ} (p : Params q) {P : Plane}
theorem wall_large (h : p.eta ≤ P 0) : p.B ^ 4 < p.W * ‖P‖ := by
  have h' : p.eta ≤ ‖P‖ :=
    h.trans ((le_abs_self _).trans (PiLp.norm_apply_le P 0))
  have hB1 : 1 < p.B := lt_of_lt_of_le (by norm_num) p.B_ge
  have h1 : p.B ^ 4 < p.B ^ 4998 := pow_lt_pow_right₀ hB1 (by decide)
  have h2 : p.B ^ 4998 = p.W * p.eta := by
    rw [W, eta, show (5000 : ℕ) = 4998 + 2 by rfl, pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ p.B_pos.ne'), mul_one]
  exact h1.trans_le (h2 ▸ mul_le_mul_of_nonneg_left h' p.W_pos.le)
variable {p}
namespace Bin
variable {i j : p.Bin} {U V : Cell}
theorem eq_of_sector_cover (hi : P ∈ i.sector) (hj : P ∈ p.fan.cover j) : i = j :=
  p.fan.unique hi hj
theorem eq_of_sector (hi : P ∈ i.sector) (hj : P ∈ j.sector) : i = j :=
  eq_of_sector_cover hi (p.fan.inside_subset_cover j hj)
theorem reg.notMem_sector (hi : i.reg)
    (hP : 0 < P 0) (hs : slope P ∈ i.I) (hj : j ≠ i) : P ∉ j.sector :=
  fun h => hj (eq_of_sector_cover h (hi.cover hP hs))
theorem Wall.mono (h : i.Wall U) (hle : U ≤ V) : i.Wall V :=
  fun P hp => (h P hp).trans (Cell.support_mono hle P)
theorem Wall.sector (h : i.Wall U)
    (hP : p.eta ≤ P 0) (hs : U.support P ≤ p.B ^ 4) :
    P ∈ i.sector := by
  by_contra ho
  exact (p.wall_large hP).not_ge ((h P ho).trans hs)
theorem Wall.unique (hi : i.Wall U) (hj : j.Wall V)
    (hP : p.eta ≤ P 0) (hU : U.support P ≤ p.B ^ 4) (hV : V.support P ≤ p.B ^ 4) :
    i = j :=
  eq_of_sector (hi.sector hP hU) (hj.sector hP hV)
theorem Wall.near (h : i.Wall U) (hs : U.support P ≤ p.B ^ 4) :
    P ∈ i.sector ∨ p.W * ‖P‖ ≤ p.B ^ 4 :=
  or_iff_not_imp_left.mpr fun hp => (h P hp).trans hs
theorem Retain.pin {x y w : p.Bin} {d : ℕ} {X Y : Plane}
    (h : x.Retain y w (d + 1)) (hd : 0 < d)
    (hx : x.Wall U) (hy : y.Wall V)
    (hX : U.support X ≤ p.B ^ 4) (hY : V.support Y ≤ p.B ^ 4)
    (e : X + Y = P) (hP : 0 < P 0) (hB : P 0 ≤ p.B ^ 2)
    (hs : slope P ∈ w.I) :
    |X 0 - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ ∧
      |Y 0 / d - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ :=
  h.pin_of_near hd (hx.near hX) (hy.near hY) e hP hB hs
end Bin
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Foundation ===
section
noncomputable section
open Filter NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
abbrev Labels (q n : ℕ) :=
  ((Fin n → ZMod q) × Equiv.Perm (Fin n)) × (Fin n → ZMod q)
namespace Initial
variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {q n : ℕ}
def ctrl (e : Labels q n) : Equiv.Perm (Fin n) :=
  e.1.2
def input : Sig n (Labels Q.q n) (𝓞 K × 𝓞 K) :=
  fun l e ↦ (Q.repOne (e.1.1 l), Q.repOne (e.2 l) + Q.α * Q.repOne (e.1.1 l))
def height : ℝ :=
  2 * (Q.c + Q.C) + Real.log 2
lemma height_ge : Q.c + Q.C ≤ height Q := by
  unfold height
  linarith [Q.c_pos, Q.C_pos, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
lemma height_pos : 0 < height Q :=
  (add_pos Q.c_pos Q.C_pos).trans_le (height_ge Q)
variable (l : Fin n) (e : Labels Q.q n)
lemma width_fst : WidthLE (input Q l e).1 (height Q) :=
  (Q.width_repOne _).mono (height_ge Q)
lemma width_snd : WidthLE (input Q l e).2 (height Q) := by
  rw [height, two_mul]
  refine .add_same ((Q.width_repOne _).mono ?_) (Q.width_α.mul (Q.width_repOne _))
  exact le_add_of_nonneg_right (add_pos Q.c_pos Q.C_pos).le
lemma res_fst : Q.res (input Q l e).1 = e.1.1 l :=
  Q.res_repOne _
lemma res_snd : Q.res (input Q l e).2 = e.2 l := by
  simp [input]
lemma residual :
    (input Q l e).2 - Q.α * (input Q l e).1 = Q.repOne (Q.res (input Q l e).2) := by
  rw [res_snd]
  exact add_sub_cancel_right _ _
end Initial
namespace Initial
open Reflection.Mirror
variable {q : ℕ} (p : Params q) (n : ℕ)
abbrev start [Fact q.Prime] : Birth.State where
  E := Labels q n
  view := (baseView q n p.Ssites p.Kinsites).prod (View.copies p.Kinsites id)
variable {n}
def extra (D : Finset Plane) : View Plane (Labels q n) :=
  View.copies D Prod.snd
def toll (D : Finset Plane) : ℝ :=
  Real.log q * ((p.Kin ⊔ Cell.hull D).width - p.Kin.width)
def reveal : View Plane (Labels q n) :=
  View.copy !₂[-1, 1] (permuted ∘ Prod.fst)
lemma extra_empty : extra (q := q) (n := n) ∅ = ⊥ := by
  apply View.ext; intro _ _ _
  simp [extra]
lemma toll_empty : toll p ∅ = 0 := by
  rw [toll, Cell.hull_empty, show (0 : Cell) = ⊥ from rfl, sup_bot_eq, sub_self, mul_zero]
variable (n)
lemma holds_ctrl [Fact q.Prime] : (start p n).center.HoldsOn p.S ctrl := by
  rw [Params.S, Cell.coe_hull]
  exact .convexHull (.insert_zero fun _ hx ↦ .actual fun _ _ h ↦ h.1.1.2 hx)
lemma held_input {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
    (p : Params Q.q) : Held (start p n).view p.Kin (input Q) := by
  intro i
  rw [Params.Kin, Cell.coe_hull]
  refine .convexHull (.insert_zero fun _ hx ↦ .actual ?_)
  intro e e' h
  have hy : e.1.1 = e'.1.1 := h.1.1.1 hx
  have ha : e.2 = e'.2 := h.1.2 hx
  simp only [input, hy, ha]
variable [Fact q.Prime]
open scoped Classical
lemma start_extra (D : Finset Plane) :
    ((start p n).view ⊔ extra D : View Plane (Labels q n)) =
      (baseView q n p.Ssites p.Kinsites).prod (View.copies (p.Kinsites ∪ D) id) := by
  apply View.ext; intro _ _ _
  simp only [extra, View.rel_sup, View.rel_prod, View.rel_copies, Finset.mem_union,
    or_imp, and_assoc, id_eq]
lemma start_extra_reveal (D : Finset Plane) :
    ((start p n).view ⊔ extra D ⊔ reveal : View Plane (Labels q n)) =
      (baseView q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted).prod
        (View.copies (p.Kinsites ∪ D) id) := by
  rw [start_extra]
  apply View.ext; intro _ _ _
  simp only [reveal, View.rel_sup, View.rel_prod, View.rel_copy, Function.comp_apply]
  exact and_right_comm
end Initial
open Primes
def exponent : ℕ := 200000
lemma exponent_pos : 0 < exponent := by decide
variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {sa : ScaleParams} {s : Scale Q.q sa}
structure Tuned (p : Params Q.q) (d : Digit s) : Prop where
  prime_large : 10 ^ 6 ≤ Q.q
  B : p.B = d.R
  k : p.k = if d.low then s.m else Q.q
  input : Initial.height Q ≤ Real.log p.B
  input_le : Initial.height Q ≤ s.b
  prime_le : (Q.q : ℝ) ≤ Real.log p.B
  secant : 1000 * (Q.q : ℝ) ^ 2 ≤ p.B
lemma exists_tuned (sa : ScaleParams) (hq : 10 ^ 6 ≤ Q.q) (x : ℝ) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ d : Digit s, ∃ p : Params Q.q, Tuned Q p d ∧ x ≤ p.B := by
  filter_upwards [Digit.eventually_R_ge (1000 * (Q.q : ℝ) ^ 2),
    Digit.eventually_R_ge (Real.exp Q.q),
    Digit.eventually_R_ge (Real.exp (Initial.height Q)), Digit.eventually_R_ge x,
    Scale.tendsto_b_real.eventually (eventually_ge_atTop (Initial.height Q))]
    with s h₁ h₂ h₃ h₄ h₅ d
  have hq' : (10 : ℝ) ^ 6 ≤ Q.q := by exact_mod_cast hq
  have hR : 100 * (Q.q : ℝ) ≤ d.R := by nlinarith [h₁ d]
  let p : Params Q.q :=
    { k := if d.low then s.m else Q.q
      B := d.R
      q_ge := Q.q_one_lt
      k_ge := by split; exact s.m_ge; exact Q.q_one_lt
      k_pow := by
        split
        · exact ⟨_, s.m_pow⟩
        · exact ⟨1, (pow_one _).symm⟩
      k_le := by
        split
        · next h =>
            rw [d.R_low h]
            exact le_self_pow₀ (by exact_mod_cast s.m_pos) (by decide)
        · linarith
      q_bound := hR
      B_ge := by linarith }
  exact ⟨p,
    { prime_large := hq
      B := rfl
      k := rfl
      input := (Real.le_log_iff_exp_le p.B_pos).mpr (h₃ d)
      input_le := h₅
      prime_le := (Real.le_log_iff_exp_le p.B_pos).mpr (h₂ d)
      secant := h₁ d },
    h₄ d⟩
variable {Q} {p : Params Q.q} {d : Digit s}
namespace Tuned
lemma k_low (h : Tuned Q p d) (hl : d.low) : p.k = s.m :=
  h.k.trans (if_pos hl)
lemma k_high (h : Tuned Q p d) (hl : ¬ d.low) : p.k = Q.q :=
  h.k.trans (if_neg hl)
lemma B_low (h : Tuned Q p d) (hl : d.low) : p.B = (s.m : ℝ) ^ 100 :=
  h.B.trans (d.R_low hl)
lemma τ (h : Tuned Q p d) : p.B⁻¹ ≤ d.τ := by
  rw [h.B, ← d.τ_sq]
  exact pow_le_of_le_one d.τ_pos.le d.τ_le_one (by decide)
lemma accuracy (h : Tuned Q p d) : p.B⁻¹ ≤ exponent / d.R := by
  rw [h.B, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast exponent_pos) d.R_pos.le
lemma raw_size (h : Tuned Q p d) :
    p.B ^ 2000 ≤ (s.m : ℝ) ^ exponent := by
  rw [h.B, show exponent = 100 * 2000 from rfl, pow_mul]
  exact pow_le_pow_left₀ d.R_pos.le d.R_upper _
private lemma raw_width_aux (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log d.R ^ 5 := by
  rw [h.k_high hl]
  calc
    _ ≤ Real.log p.B * Real.log p.B ^ 4 :=
      mul_le_mul_of_nonneg_right h.prime_le (by positivity)
    _ = _ := by rw [← pow_succ', h.B]
lemma raw_width (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log d.R ^ exponent :=
  (h.raw_width_aux hl).trans (pow_le_pow_right₀ d.one_le_log_R (by decide))
lemma raw_bank_width (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log s.m ^ exponent := by
  have hlower : 10 ^ 6 ≤ Real.log d.R :=
    le_trans (by exact_mod_cast h.prime_large) (h.B ▸ h.prime_le)
  have hupper : Real.log d.R ≤ 100 * Real.log s.m := by
    convert Real.log_le_log d.R_pos d.R_upper using 1
    rw [Real.log_pow]
    norm_num
  have hm : 100 ≤ Real.log s.m := by linarith
  calc
    _ ≤ Real.log d.R ^ 5 := h.raw_width_aux hl
    _ ≤ (Real.log s.m ^ 2) ^ 5 := by
      refine pow_le_pow_left₀ (by linarith) (hupper.trans ?_) _
      rw [sq]
      exact mul_le_mul_of_nonneg_right hm (by linarith)
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)
lemma low_width (h : Tuned Q p d) (hl : d.low) {x : 𝓞 K}
    (hx : WidthLE x (p.k * Real.log p.B ^ 4)) :
    WidthLE (Q.quotPow d.j 1 p.k * x)
      (d.j * Q.c + s.m * Real.log d.R ^ exponent) := by
  refine ((Q.width_quotPow _ _ _).mul hx).mono ?_
  rw [← h.k_low hl, Nat.cast_one, one_mul]
  rw [add_assoc]
  refine add_le_add (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le)) ?_
  have hC := (Initial.height_ge Q).trans h.input
  have hC' : Q.C ≤ Real.log p.B := by linarith [Q.c_pos]
  have hl3 : 3 ≤ Real.log p.B :=
    le_trans (by exact_mod_cast (show 3 ≤ Q.q from le_trans (by decide) h.prime_large)) h.prime_le
  have hl1 : 1 ≤ Real.log p.B := by linarith
  have hk : (1 : ℝ) ≤ p.k := by exact_mod_cast p.k_pos
  calc
    _ ≤ (2 * p.k) * Real.log p.B ^ 4 + p.k * Real.log p.B ^ 4 := by
      have := Q.C_pos
      gcongr
      · linarith
      · exact hC'.trans (le_self_pow₀ hl1 (by decide))
    _ = p.k * (Real.log p.B ^ 4 * 3) := by ring
    _ ≤ p.k * (Real.log p.B ^ 4 * Real.log p.B) := by gcongr
    _ ≤ _ := by
      rw [← pow_succ, ← h.B]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by decide)) (Nat.cast_nonneg _)
end Tuned
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Engine ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}
def thin (p : Params q) (K : Cell) : Set Plane :=
  {P | K.support P ≤ p.B ^ 4}
def Wide (p : Params q) (K : Cell) : Prop :=
  ∀ P : Plane, p.B ^ 6000 * |P 0| ≤ K.support P
variable {p : Params q}
lemma Wide.step {K : Cell} (hK : Wide p K) {w : Window p}
    {i h : ℕ} (hi : 0 < i)
    {X Y : Plane} (hP : X + Y ∈ w.band i (h + 1))
    (hX : X ∈ thin p K) : Y ∈ w.band i h :=
  w.step_controller hi hP ((hK X).trans hX)
variable {E : Type}
structure Propagator (w : Window p) (V : View Plane E) (R : Type) [CommRing R] where
  Good : ℕ → (E → R) → Set Plane → Prop
  subset {i x U W} : Good i x U → W ⊆ U → Good i x W
  union {i x U W} : Good i x U → Good i x W → Good i x (U ∪ W)
  zero {i U} : Good i 0 U
  sub {i x y U} : Good i x U → Good i y U → Good i (x - y) U
  wall {K : Cell} {x : E → R} {i h : ℕ} :
    V.center.HoldsOn K x → i ≤ p.k →
    Good i x (w.band i h ∩ (thin p K)ᶜ)
  mul {A B K : Cell} {x y : E → R} {i h : ℕ} :
    V.center.HoldsOn A x → V.center.HoldsOn B y →
    Good 1 x (w.band 1 h) → Good i y (w.band i h) →
    0 < i → i + 1 ≤ p.k →
    (∀ X Y : Plane, X + Y ∈ w.band (i + 1) (h + 1) ∩ thin p K →
      X ∈ thin p A → Y ∈ thin p B → X ∈ w.band 1 h ∧ Y ∈ w.band i h) →
    Good (i + 1) (x * y) (w.band (i + 1) (h + 1) ∩ thin p K)
  bit {K : Cell} {z x : E → R} {i h : ℕ} :
    V.center.HoldsOn K z → Wide p K → (∀ e, z e = 0 ∨ z e = 1) →
    Good i x (w.band i h) → 0 < i → i ≤ p.k →
    Good i (z * x) (w.band i (h + 1))
namespace Propagator
variable {w : Window p} {V : View Plane E} {R : Type} [CommRing R]
  (T : Propagator w V R)
variable {i h : ℕ} {U : Set Plane}
lemma add {x y : E → R} (hx : T.Good i x U) (hy : T.Good i y U) :
    T.Good i (x + y) U := by
  simpa only [zero_sub, sub_neg_eq_add] using T.sub hx (T.sub T.zero hy)
lemma sum {ι : Type} (s : Finset ι) (x : ι → E → R)
    (h : ∀ a ∈ s, T.Good i (x a) U) : T.Good i (∑ a ∈ s, x a) U :=
  Finset.sum_induction x (fun y => T.Good i y U) (fun _ _ => T.add) T.zero h
lemma split {ι : Type} [Fintype ι] {x : ι → E → R}
    (K : ι → Cell) (hc : ∀ a, V.center.HoldsOn (K a) (x a))
    (hik : i ≤ p.k)
    (hd : ∀ P ∈ w.band i h, ∀ a b, P ∈ thin p (K a) → P ∈ thin p (K b) → a = b)
    (a : ι)
    (hx : T.Good i (∑ b, x b) (w.band i h ∩ thin p (K a))) :
    T.Good i (x a) (w.band i h) := by
  classical
  suffices hh : T.Good i (x a) (w.band i h ∩ thin p (K a)) by
    simpa only [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      using T.union hh (T.wall (h := h) (hc a) hik)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hx
  rw [← add_sub_cancel_right (x a) (∑ b ∈ Finset.univ.erase a, x b)]
  refine T.sub hx (T.sum _ _ fun b hb => ?_)
  exact T.subset (T.wall (h := h) (hc b) hik) fun P hP =>
    ⟨hP.1, fun hbad => (Finset.mem_erase.mp hb).1 (hd P hP.1 b a hbad hP.2)⟩
lemma perm {n : ℕ} {x : Sig n E R} {π : E → Equiv.Perm (Fin n)} {K : Cell}
    (hc : V.center.HoldsOn K π) (hw : Wide p K)
    (hi : 0 < i) (hik : i ≤ p.k)
    (hx : ∀ j, T.Good i (x j) (w.band i h)) :
    ∀ j, T.Good i (scramble π x j) (w.band i (h + 1)) := by
  intro j
  rw [scramble_apply_eq_sum]
  refine T.sum _ _ fun l _ => T.bit ?_ hw ?_ (hx l) hi hik
  · exact hc.map (fun π' => if l = π'.symm j then 1 else 0)
  · intro e
    simp only [permEntry]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
end Propagator
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ} {p : Params q} {E : Type} {V : View Plane E}
  {R : Type} [CommRing R] {w : Window p}
private lemma retained_step (W : Walls p)
    {i j l : p.Bin} {d h : ℕ}
    (hr : i.Retain j l (d + 1)) (hd : 0 < d) (hdk : d + 1 ≤ p.k)
    (X Y : Plane) (hp : X + Y ∈ w.band (d + 1) (h + 1) ∩ thin p (W.poly l))
    (hX : X ∈ thin p (W.poly i)) (hY : Y ∈ thin p (W.poly j)) :
    X ∈ w.band 1 h ∧ Y ∈ w.band d h := by
  obtain ⟨hpos, hs⟩ := hr.regW.sector
    ((W.wall l).sector (w.eta_le (Nat.succ_pos _) hp.1) hp.2)
  have hB : (X + Y) 0 ≤ p.B ^ 2 := by
    rw [sq]
    exact ((div_le_iff₀ (by positivity)).mp (w.div_le hp.1)).trans
      (mul_le_mul p.q_le ((Nat.cast_le.mpr hdk).trans p.k_le) (by positivity) p.B_pos.le)
  obtain ⟨hx, hy⟩ := hr.pin hd (W.wall i) (W.wall j) hX hY rfl hpos hB hs
  exact ⟨w.backstep hp.1 (by simpa using hx), w.backstep hp.1 hy⟩
namespace Propagator
variable (T : Propagator w V R) {n : ℕ} {s : Setup p V n R}
  {d h : ℕ}
private lemma gap {x u a : Sig n E R}
    (sp : Gap p V x u a) (hd : 0 < d) (hdk : d ≤ p.k) (r : Fin n)
    (hx : T.Good d (x r) (w.band d h)) :
    T.Good d (u r) (w.band d h) := by
  refine T.split (x := fun b => cond b (u r) (a r))
    (fun b => cond b p.Kup p.Kdown) ?_ hdk ?_ true ?_
  · rintro (_|_)
    · exact sp.held_down r
    · exact sp.held_up r
  · intro P hp
    have hne (hu : P ∈ thin p p.Kup) (hdn : P ∈ thin p p.Kdown) : False :=
      (p.gap_unique (w.eta_le hd hp)).elim (fun h => h.not_ge hu) (fun h => h.not_ge hdn)
    rintro (_|_) (_|_) hi hj
    exacts [rfl, (hne hj hi).elim, (hne hi hj).elim, rfl]
  · rw [Fintype.sum_bool]
    rw [← sp.add_eq] at hx
    exact T.subset hx Set.inter_subset_left
private lemma fan {z : p.Bin → Sig n E R} (W : Walls p)
    (held : ∀ i, Held V (p.Kcom ⊔ W.poly i) (z i))
    (hd : 0 < d) (hdk : d ≤ p.k) (i : p.Bin) (r : Fin n)
    (hx : T.Good d ((∑ j, z j) r) (w.band d h ∩ thin p (W.poly i))) :
    T.Good d (z i r) (w.band d h) := by
  rw [Finset.sum_apply] at hx
  exact T.split W.poly (fun j => (held j).mono le_sup_right r) hdk
    (fun _ hp i j => (W.wall i).unique (W.wall j) (w.eta_le hd hp)) i hx
theorem propagate {x : Sig n E R} (hx : Derived s d h x) (hdk : d ≤ p.k)
    (hY : ∀ r, T.Good 1 (s.Y r) (w.band 1 0)) :
    ∀ r, T.Good d (x r) (w.band d h) := by
  induction hx with
  | input => exact hY
  | mono _ le ih => exact fun r => T.subset (ih hdk r) (w.band_antitone le)
  | zero => exact fun _ => T.zero
  | sub _ _ ix iy => exact fun r => T.sub (ix hdk r) (iy hdk r)
  | perm dx hπ ih => exact T.perm hπ p.S_horizontal dx.pos hdk (ih hdk)
  | gap dx sp ih => exact fun r => T.gap sp dx.pos hdk r (ih hdk r)
  | fan dz held i ih =>
    intro r
    apply T.fan s.walls held dz.pos hdk
    exact T.subset (ih hdk r) Set.inter_subset_left
  | filtered _ dy hx hy sum held retain ix iy =>
    intro r
    apply T.fan s.walls held (Nat.succ_pos _) hdk
    rw [sum, Pi.mul_apply]
    exact T.mul (hx.mono le_sup_right r) (hy.mono le_sup_right r)
      (ix p.k_pos r) (iy (Nat.le_of_succ_le hdk) r) dy.pos hdk
      (retained_step s.walls retain dy.pos hdk)
end Propagator
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open Set OAI.NumberTheory.Transcendence.Tensor
variable {U W : Set Plane} {f : Plane → ℝ} {P : Plane}
lemma indicator_union_le (P : Plane) :
    (U ∪ W).indicator f P ≤ max (U.indicator f P) (W.indicator f P) := by
  by_cases hp : P ∈ U ∪ W
  · rw [indicator_of_mem hp]
    rcases hp with hp | hp
    · rw [indicator_of_mem hp]
      exact le_max_left ..
    · rw [indicator_of_mem hp]
      exact le_max_right ..
  · rw [indicator_of_notMem hp,
      indicator_of_notMem (show P ∉ U from fun h => hp (.inl h))]
    exact le_max_left ..
variable {q : ℕ} {p : Params q}
lemma indicator_wall {K : Cell} (hf : ∀ P ∈ U, f P ≤ p.B ^ 4) (P : Plane) :
    (U ∩ (thin p K)ᶜ).indicator f P ≤ K.support P :=
  indicator_apply_le' (fun hp => (hf _ hp.1).trans (le_of_not_ge hp.2))
    (fun _ => K.support_nonneg_apply _)
lemma via_small (p : Params q) {x y : ℝ}
    (hf : P ∈ U → f P ≤ p.B ^ 4) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : P ∈ U → x ≤ p.B ^ 4 → y ≤ p.B ^ 4 → f P ≤ x + y) :
    U.indicator f P ≤ x + y := by
  refine indicator_apply_le' (fun hp => ?_) (fun _ => add_nonneg hx hy)
  rcases le_total (p.B ^ 4) x with h1 | h1
  · exact (hf hp).trans (h1.trans (le_add_of_nonneg_right hy))
  rcases le_total (p.B ^ 4) y with h2 | h2
  · exact (hf hp).trans (h2.trans (le_add_of_nonneg_left hx))
  exact h hp h1 h2
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.LowSpec ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor Primes NumberField
structure LowPropagation : Prop where
  tag {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
      {sa : ScaleParams} {s : Scale Q.q sa} {p : Params Q.q}
      {E : Type} {V : View Plane E} {n : ℕ}
      {setup : Setup p V n (𝓞 K × 𝓞 K)} {o} :
    Pulse setup o → p.k = s.m → (s.m : ℝ) ^ 100 ≤ p.B →
    ∀ {lows : Fin n → Low Q E},
      (∀ i, (lows i).x = full setup.Y i) →
      (∀ i, (lows i).v = 10 * p.k) →
      (∀ i (r : ℝ), r * p.k ∈ s.L.carrier → r ∈ (lows i).S.carrier) →
      ∀ {k : Type} [Field k] {A : SpectralAlgebra k s.m} (t : TagTest Q s A E), t.Good V lows →
        ∀ (γ : 𝓞 K) i (P : Momentum), P.s = 1 →
          A.Pass s.m (t.eval (fun e => γ * full o i e)) P
  peel {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {p : Params Q.q}
      {E : Type} {V : View Plane E} {n : ℕ}
      {setup : Setup p V n (𝓞 K × 𝓞 K)} {o} :
    Pulse setup o →
    ∀ {lows : Fin n → Low Q E},
      (∀ i, (lows i).v = 10 * p.k) →
      (∀ i, ∃ f : ZMod Q.q → 𝓞 K, ∀ e,
        f ((lows i).res e) = full setup.Y i e - Q.α * lead setup.Y i e) →
      ∀ {γ : 𝓞 K} {j}, γ * Q.α ^ p.k = Q.β j →
        ∀ N i, (V.withLows lows).Knows Q.q
          (fun e => Q.red N (γ * full o i e - Q.β j * lead o i e))
          (fun P => max (P 0) 0)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Potential ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ} (p : Params q)
def depthWindow : Window p where
  left := 1 + p.eta / 4
  right := q - p.eta / 4
  left_bound := by
    have h1 : p.eta ≤ 1 := by
      rw [Params.eta]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [p.B_ge]))
    linarith [p.eta_pos]
  right_bound := sub_le_self _ (by have := p.eta_pos; positivity)
lemma depthWindow_trims {h : ℕ} (hh : h ≤ 4 * p.k) :
    Set.Icc (1 + p.eta / 2) (q - p.eta / 2) ⊆ (depthWindow p).trims h := by
  have hloss : h * (p.B ^ 8)⁻¹ ≤ p.eta / 4 := by
    rw [Params.eta]
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hh' : (h : ℝ) ≤ 4 * p.k := by exact_mod_cast hh
    have h4h : 4 * (h : ℝ) ≤ p.B ^ 6 := calc
      4 * (h : ℝ) ≤ 16 * p.B := by linarith [p.k_le]
      _ ≤ p.B * p.B := mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) p.B_pos.le
      _ = p.B ^ 2 := by ring
      _ ≤ p.B ^ 6 := pow_le_pow_right₀ hB1 (by decide)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4),
      show (h : ℝ) * (p.B ^ 8)⁻¹ * 4 = 4 * h * (p.B ^ 6)⁻¹ * (p.B ^ 2)⁻¹ by
        rw [show (8 : ℕ) = 6 + 2 by rfl, pow_add, mul_inv]; ring]
    have h1 : 4 * (h : ℝ) * (p.B ^ 6)⁻¹ ≤ 1 := by
      rwa [mul_inv_le_iff₀ (pow_pos p.B_pos _), one_mul]
    simpa using mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg p.B_pos.le 2))
  simp only [Window.trims, depthWindow]
  apply Set.Icc_subset_Icc <;> linarith
def potential (i : ℕ) (P : Plane) : ℝ :=
  p.c * i * p.psi (P 0 / i)
lemma potential_le {i h : ℕ} (hi : i ≤ p.k)
    {P : Plane} (hP : P ∈ (depthWindow p).band i h) :
    potential p i P ≤ p.B ^ 4 := by
  have hc := p.c_pos
  calc
    _ ≤ p.c * i * q := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (p.psi_upper ?_).trans ((depthWindow p).div_le hP)
      apply le_trans _ ((depthWindow p).band_bounds hP).1
      exact p.eta_pos.le.trans (depthWindow p).left_bound
    _ ≤ _ := by
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      have hc1 : p.c ≤ 1 := by
        rw [Params.c]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
      have hiB : (i : ℝ) ≤ p.B := (by exact_mod_cast hi : (i : ℝ) ≤ p.k).trans p.k_le
      calc p.c * i * q ≤ 1 * p.B * p.B :=
          mul_le_mul (mul_le_mul hc1 hiB (by positivity) zero_le_one)
            p.q_le (by positivity) (by positivity)
        _ = p.B ^ 2 := by ring
        _ ≤ p.B ^ 4 := pow_le_pow_right₀ hB1 (by decide)
lemma potential_succ (X Y : Plane) {i : ℕ} (hi : 0 < i) :
    potential p (i + 1) (X + Y) ≤ potential p 1 X + potential p i Y := by
  have hi' : 0 < (i : ℝ) := by positivity
  have h := p.psi_convex.2 (Set.mem_univ (X 0)) (Set.mem_univ (Y 0 / i))
    (show 0 ≤ 1 / ((i : ℝ) + 1) by positivity)
    (show 0 ≤ i / ((i : ℝ) + 1) by positivity) (by field_simp; ring)
  simp only [smul_eq_mul] at h
  rw [show 1 / (i + 1) * X 0 + i / (i + 1) * (Y 0 / i) = (X 0 + Y 0) / (i + 1) by
    field_simp] at h
  simp only [potential, Nat.cast_add, Nat.cast_one, mul_one, div_one]
  refine (mul_le_mul_of_nonneg_left h
    (show 0 ≤ p.c * (i + 1) from mul_nonneg p.c_pos.le (by positivity))).trans ?_
  exact le_of_eq (by field_simp)
lemma lipschitz_shift {g : ℝ → ℝ} (hg : ∀ t u, g t - g u ≤ p.B ^ 4 * |t - u|)
    {K : Cell} (hw : Wide p K) (X Y : Plane) {d : ℝ} (hd : 0 < d) :
    p.c * d * g ((X + Y) 0 / d) ≤ K.support X + p.c * d * g (Y 0 / d) := by
  rw [← sub_le_iff_le_add, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left (hg _ _) (mul_nonneg p.c_pos.le hd.le)).trans ?_
  rw [← sub_div, show (X + Y) 0 - Y 0 = X 0 from add_sub_cancel_right _ _,
    abs_div, abs_of_pos hd]
  calc
    _ = p.c * p.B ^ 4 * |X 0| := by field_simp
    _ ≤ _ := by
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      have hc1 : p.c ≤ 1 := by
        rw [Params.c]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
      have hpc : p.c * p.B ^ 4 ≤ p.B ^ 6000 := calc
        p.c * p.B ^ 4 ≤ 1 * p.B ^ 4 := mul_le_mul_of_nonneg_right hc1 (pow_nonneg p.B_pos.le _)
        _ = p.B ^ 4 := one_mul _
        _ ≤ p.B ^ 6000 := pow_le_pow_right₀ hB1 (by decide)
      exact (mul_le_mul_of_nonneg_right hpc (abs_nonneg _)).trans (hw X)
lemma potential_shift {K : Cell} (hw : Wide p K) (X Y : Plane) {i : ℕ} (hi : 0 < i) :
    potential p i (X + Y) ≤ K.support X + potential p i Y := by
  refine lipschitz_shift p ?_ hw X Y (by positivity)
  intro t u
  have h := p.psi_lipschitz.dist_le_mul t u
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one] at h
  exact ((le_abs_self _).trans h).trans
    (mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith [p.B_ge])) (abs_nonneg _))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.SeedDepth ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}
def Probes.Depth.Supports {E : Type} (d : Probes.Depth q E) (V : View Plane E) : Prop :=
  ∀ {K : Cell} {x}, V.center.HoldsOn K x → d.Has (d.ι x) K.support
namespace Resonance.Params
variable (p : Params q)
def seedBase (P : Plane) : ℝ :=
  if 1 + p.eta / 4 ≤ P 0 ∧ P 0 ≤ q - p.eta / 4 then p.c * p.psi (P 0)
  else 0
def seedDep (i : ℕ) (P : Plane) : ℝ :=
  if 1 + p.eta / 2 ≤ P 0 / i ∧ P 0 / i ≤ q - p.eta / 2 then p.c * i * p.psi (P 0 / i)
  else 0
end Resonance.Params
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ProbeSpec ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor Probes
def Setup.Seeded {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
    (s : Setup p V n (ZMod q)) (d : Depth q E) : Prop :=
  ∀ {i h x}, Derived s i h x → i ≤ p.k → h ≤ 4 * p.k →
    ∀ j, d.Has (d.ι (x j)) (p.seedDep i)
structure ProbePropagation : Prop where
  base {q : ℕ} [Fact q.Prime] {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
      (s : Setup p V n (ZMod q)) {d : Depth q E} :
    d.Supports V → ∀ {X : ℝ → ℝ}, (∀ t u, X t - X u ≤ p.B ^ 4 * |t - u|) →
    (∀ j, d.Has (d.ι (s.Y j)) (fun P => p.c * X (P 0))) →
    ∀ j, d.Has (d.ι (s.b j)) (fun P => p.c * p.k * X (P 0 / p.k))
  seed {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
      (s : Setup p V n (ZMod q)) {d : Depth q E} :
    d.Supports V → (∀ j, d.Has (d.ι (s.Y j)) p.seedBase) → s.Seeded d
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Probe ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor Probes Set Propagate
variable {q : ℕ} (p : Params q) {E : Type} {V : View Plane E} {d : Depth q E}
private def probing (hs : d.Supports V) : Propagator (depthWindow p) V (ZMod q) where
  Good i x U := d.Has (d.ι x) (U.indicator (potential p i))
  subset hx hsub := by
    refine hx.nonneg.mono fun P => indicator_apply_le' (fun hp => ?_)
      (fun _ => le_max_right ..)
    rw [indicator_of_mem (hsub hp)]
    exact le_max_left ..
  union hx hy := (hx.sup hy).mono indicator_union_le
  zero := by rw [map_zero]; exact d.zero _
  sub hx hy := by rw [map_sub]; exact hx.sub_same hy
  wall hx hi := (hs hx).mono (indicator_wall (fun _ => potential_le p hi))
  mul {A B _ _ _ _ _} ha hb hx hy hi hik hgeom := by
    rw [map_mul]
    refine (hx.sup (hs ha)).mul (hy.sup (hs hb)) fun X Y => ?_
    refine via_small p (fun hp => potential_le p hik hp.1)
      (le_max_of_le_right (A.support_nonneg X))
      (le_max_of_le_right (B.support_nonneg Y)) ?_
    intro hp hX hY
    obtain ⟨hXb, hYb⟩ := hgeom X Y hp (max_le_iff.mp hX).2 (max_le_iff.mp hY).2
    rw [indicator_of_mem hXb, indicator_of_mem hYb]
    exact (potential_succ p X Y hi).trans (add_le_add (le_max_left ..) (le_max_left ..))
  bit {K _ _ _ _} hz hw _ hx hi hik := by
    rw [map_mul]
    refine (hs hz).mul hx.nonneg fun X Y => ?_
    refine via_small p (potential_le p hik) (K.support_nonneg X) (le_max_right ..) ?_
    intro hp hX _
    rw [indicator_of_mem (hw.step hi hp hX)]
    exact (potential_shift p hw X Y hi).trans (add_le_add le_rfl (le_max_left ..))
private theorem seedBase_eq :
    p.seedBase = ((depthWindow p).band 1 0).indicator (potential p 1) := by
  funext P
  simp [Params.seedBase, indicator, Window.band, potential, depthWindow]
theorem probePropagation : ProbePropagation where
  seed {q p E V n} s {d} hs hY := by
    rw [seedBase_eq] at hY
    intro i h x dx hi hh j
    have hx := (probing p hs).propagate dx hi hY j
    change d.Has _ _ at hx
    refine hx.nonneg.mono fun P => ?_
    unfold Params.seedDep
    split
    · rename_i hgood
      have hb : P ∈ (depthWindow p).band i h := depthWindow_trims p hh hgood
      rw [indicator_of_mem hb]
      exact le_max_left ..
    · exact le_max_right ..
  base {q _ p E V n} s {d} hs X hX hY j := by
    have hb : d.Has (d.ι (s.b j)) (fun P => p.c * X (P 0)) := by
      rw [Setup.b, scramble_apply_eq_sum, map_sum]
      refine Depth.sum fun l _ => ?_
      have hp : V.center.HoldsOn p.S (permEntry (ZMod q) s.ctrl j l) :=
        s.hctrl.map (fun π => if l = π.symm j then 1 else 0)
      rw [map_mul]
      refine (hs hp).mul (hY l) fun U W => ?_
      simpa only [mul_one, div_one] using lipschitz_shift p hX p.S_horizontal U W zero_lt_one
    obtain ⟨a, hk⟩ := p.k_pow
    have hpow : (s.b j) ^ (q ^ a) = s.b j := by
      funext e
      exact ZMod.pow_card_pow _
    have hb' := hb.pow a
    rw [← map_pow, hpow] at hb'
    refine hb'.mono fun P => ?_
    rw [hk, Nat.cast_pow]
    change _ ≤ _ * (_ * X (((q : ℝ) ^ a)⁻¹ * P 0))
    rw [div_eq_inv_mul]
    exact le_of_eq (by ring)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Supports ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
variable {q : ℕ} {E : Type} {V : View Plane E}
theorem Tariff.supports (D : Tariff q V) (X : Batch q E) :
    (D.depth X).Supports V := by
  intro K x hx
  refine Depth.cover_finset (s := K.vertices) (g := fun a P ↦ ⟪a, P⟫)
    (fun _ ha ↦ D.holds X (hx _ (K.vertices_subset ha))) ?_
  intro P _
  rw [K.support_eq]
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' K.vertices_nonempty (fun z ↦ ⟪z, P⟫)
  exact ⟨a, ha, he.le⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Spec ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
def Setup.MirrorBudget {q n : ℕ} [Fact q.Prime] {p : Params q} {E : Type} [Finite E]
    {V : View Plane E} (s : Setup p V n (ZMod q)) (J : ColdPrice (ZMod q)) : Prop :=
  n * (Real.log q * coneIntegral - (p.B ^ 110)⁻¹) ≤
    J.center (V ⊔ View.copy !₂[-1, 1] (Function.swap s.b)) - J.center V
def PulseSaturation : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] {p : Params q}, 1000 * (q : ℝ) ^ 2 ≤ p.B →
  ∀ {τ : ℝ}, p.B⁻¹ ≤ τ → τ ≤ 1 →
  ∀ {n : ℕ} {E : Type} [Finite E] [Nonempty E] {V : View Plane E}
    {s : Setup p V n (ZMod q)} {o}, Pulse s o →
  ∀ {J}, s.MirrorBudget J →
  ∀ {F : Profile}, ApertureProfile F →
    n * (τ * apertureMass * Real.log q - p.B⁻¹) ≤
      J.readCost V (Function.swap o) (F.scale τ)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Low ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor NumberField Propagate Set Filter
variable {K : Type} [Field K] [NumberField K] {E : Type} {V : View Plane E}
  {q : ℕ} {p : Params q}
private lemma threshold (p : Params q) : 1 ≤ p.B ^ 4 :=
  one_le_pow₀ ((show (1 : ℝ) ≤ 10 ^ 4 by norm_num).trans p.B_ge)
section Tag
private lemma band_ne (w : Window p) {i h : ℕ} (hi : 0 < i) :
    (0 : Plane) ∉ w.band i h :=
  fun hb => p.eta_pos.not_ge (w.eta_le hi hb)
private lemma tracks_thin (p : Params q) (U : Cell) :
    Tracks (thin p U) (fun P => ∀ u ∈ U.vertices, P.coord u ≤ ((p.B ^ 4 : ℝ) : EReal)) := by
  apply Tracks.of_stable
  · exact .ball _ (fun _ _ => (Momentum.stableObs_coord _).le _)
  · intro z
    change U.support z ≤ p.B ^ 4 ↔ _
    simp only [U.support_eq, Finset.sup'_le_iff, Momentum.of_coord, EReal.coe_le_coe_iff]
variable {k : Type} [Field k] {m : ℕ} {A : SpectralAlgebra k m} {t : CoreTest K A E}
private def test (t : CoreTest K A E) : (E → 𝓞 K × 𝓞 K) →+* A :=
  t.eval.comp ((RingHom.snd _ _).compLeft E)
private lemma tagged_wall (p : Params q) (hav : t.Available V) {U : Cell} {x} {i : ℕ}
    (hx : V.center.HoldsOn U x) :
    Tagged A i (test t x) (thin p U)ᶜ := by
  intro P
  by_cases hp : P ∈ A.spec i (test t x)
  · filter_upwards [hav.eventually_support_le (hx.map Prod.snd) hp] with _ h hz
    exact (hz (h.trans (le_trans (by norm_num) (threshold p)))).elim
  · exact .of_forall (fun _ _ => hp)
private def tagging (w : Window p) (hav : t.Available V) :
    Propagator w V (𝓞 K × 𝓞 K) where
  Good i x := Tagged A i (test t x)
  subset := Tagged.subset
  union := Tagged.union
  zero := by
    rw [map_zero]
    exact fun _ => .of_forall fun _ _ => A.pass_zero _ _
  sub hx hy := by
    rw [map_sub]
    intro P
    filter_upwards [hx P, hy P] with _ hp hq h using (hp h).sub (hq h)
  wall hx _ := (tagged_wall p hav hx).subset inter_subset_right
  mul {_ _ U _ _ i _} ha hb hx hy _ _ hgeom := by
    rw [map_mul]
    simpa only [Nat.add_comm 1 i] using
      hx.mul hy (tagged_wall p hav ha) (tagged_wall p hav hb)
        ((w.tracks_band (Nat.succ_pos i) _).inter (tracks_thin p U))
        (fun hz => band_ne w (Nat.succ_pos _) hz.1) hgeom
  bit {_ z _ i h} hz hw _ hx hi _ := by
    rw [map_mul]
    have hbot : Tagged A 0 (test t z) univ := fun _ => .of_forall fun _ _ => A.pass_bot _ _
    simpa only [Nat.zero_add] using
      hbot.mul (Y := univ) hx (tagged_wall p hav hz)
        (fun _ => .of_forall fun _ hh => (hh trivial).elim)
        (w.tracks_band hi (h + 1)) (band_ne w hi)
        (fun _ _ hp hpz _ => ⟨trivial, hw.step hi hp hpz⟩)
end Tag
section Peel
private lemma knows_product (p : Params q) [NeZero q] {N : ℕ}
    {A B : Cell} {U S : Set Plane} {x y : E → ZMod (q ^ N)}
    (ha : V.Knows q x A.support)
    (hb : V.Knows q y B.support) (hy : V.Knows q y (S.indicator 1))
    (hgeom : ∀ X Y, X + Y ∈ U → X ∈ thin p A → Y ∈ thin p B → Y ∈ S) :
    V.Knows q (x * y) (U.indicator 1) := by
  refine ha.mul (hy.sup hb) fun X Y => ?_
  refine via_small p (fun _ => threshold p) (A.support_nonneg X)
    (le_max_of_le_right (B.support_nonneg Y)) ?_
  intro hp hX hY
  refine le_add_of_nonneg_of_le (A.support_nonneg X) (le_max_of_le_left ?_)
  rw [indicator_of_mem (hgeom X Y hp hX (max_le_iff.mp hY).2)]
  exact le_rfl
variable (Q : DigitPrime K) (N : ℕ)
private def resid (i : ℕ) (x : 𝓞 K × 𝓞 K) : ZMod (Q.q ^ N) :=
  Q.red N (x.2 - Q.α ^ i * x.1)
private def peeling {p : Params Q.q} (w : Window p) {W : View Plane E} (hw : V ≤ W) :
    Propagator w V (𝓞 K × 𝓞 K) where
  Good i x U := W.Knows Q.q (fun e => resid Q N i (x e)) (U.indicator 1)
  subset hx hsub := hx.weaken (indicator_le_indicator_of_subset hsub (fun _ => zero_le_one))
  union hx hy := (hx.sup hy).weaken indicator_union_le
  zero := View.Knows.zero.congr (fun _ => by simp [resid])
  sub hx hy := (hx.sub hy).congr fun e => by simp [resid]; ring
  wall {_ _ i _} hx _ :=
    ((hx.map (resid Q N i)).knows.mono hw).weaken (indicator_wall (fun _ _ => threshold p))
  mul {_ _ _ x y i _} ha hb hx hy _ _ hgeom := by
    refine (View.Knows.add
      (knows_product p ((ha.map (fun z => Q.red N z.2)).knows.mono hw)
        ((hb.map (resid Q N i)).knows.mono hw) hy
        (fun X Y hp hX hY => (hgeom X Y hp hX hY).2))
      (knows_product p ((hb.map (fun z => Q.red N (Q.α ^ i * z.1))).knows.mono hw)
        ((ha.map (resid Q N 1)).knows.mono hw) hx
        (fun Y X hp hY hX => (hgeom X Y (add_comm Y X ▸ hp) hX hY).1))).congr ?_
    intro e
    simp [resid, pow_succ]
    ring
  bit hz hwide hbit hx hi _ := by
    refine (knows_product p ((hz.map (fun z => Q.red N z.2)).knows.mono hw)
      (B := 0) ?_ hx (fun _ _ hp hX _ => hwide.step hi hp hX)).congr ?_
    · rw [Cell.support_zero]
      exact .at_zero
    · intro e
      rcases hbit e with h | h <;> simp [resid, h]
end Peel
private lemma coord_axis (P : Momentum) : P.coord axis = P.s := by
  have : axis = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp
  exact congrArg P.coord this
theorem lowPropagation : LowPropagation where
  tag {K _ _ Q _ s p E V n setup o} ho hk hB lows hx hv hS k _ A t ht γ i P hP := by
    let T := tagging (lowWindow p) ht.available
    have hY (l : Fin n) : T.Good 1 (setup.Y l) ((lowWindow p).band 1 0) := by
      change Tagged A 1 (t.eval (full setup.Y l)) _
      rw [← hx, ((lowWindow p).tracks_band Nat.zero_lt_one 0).tagged_iff]
      rintro P' ⟨f, hs, hf⟩
      rw [Nat.cast_one, div_one] at hf
      apply ht.low l hs
      · exact hS l _ (lowWindow_low p s hB t.mem hf)
      · rw [Low.dest, P'.coord_smul, coord_axis, hs, hv, ← EReal.coe_mul]
        exact EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (by norm_num) (lowWindow_dest p hf))
    have h := T.propagate ho.derived le_rfl hY i
    change Tagged A p.k (t.eval (full o i)) _ at h
    rw [((lowWindow p).tracks_band p.k_pos _).tagged_iff] at h
    change A.Pass _ (t.eval (γ • full o i)) P
    rw [t.eval_smul]
    have hp := h P ⟨1, by simpa, lowWindow_out p (by omega)⟩
    rw [hk] at hp
    exact hp.smul _
  peel {K _ _ Q p E V n setup o} ho lows hv hf γ j hγ N i := by
    let T := peeling Q N (lowWindow p) (V.le_withLows lows)
    have hY (l : Fin n) : T.Good 1 (setup.Y l) ((lowWindow p).band 1 0) := by
      obtain ⟨f, hf⟩ := hf l
      have hd : (V.withLows lows).center.Holds (lows l).dest
          (fun e => resid Q N 1 (setup.Y l e)) := by
        refine (((V.has_withLows lows l).holds.map (Q.red N ∘ f)).mono le_sup_left).congr ?_
        intro e
        rw [Function.comp_apply, hf, resid, pow_one]
        rfl
      refine (View.Knows.of_holds_single hd).weaken fun P =>
        indicator_apply_le' (fun hb => le_max_of_le_left ?_) (fun _ => le_max_right ..)
      rw [Low.dest, real_inner_smul_left, axis_inner, hv]
      exact lowWindow_dest p (by simpa [Window.band] using hb)
    have h := T.propagate ho.derived le_rfl hY i
    change (V.withLows lows).Knows Q.q _ _ at h
    refine ((h.const_mul (Q.red N γ)).congr ?_).weaken_homogeneous ?_
    · intro e
      rw [← hγ, resid, ← map_mul, mul_sub, ← mul_assoc]
      rfl
    · intro P
      rcases le_or_gt (P 0) 0 with hp | hp
      · exact .inl (max_le hp le_rfl)
      refine .inr ⟨(P 0)⁻¹, inv_pos.mpr hp, ?_⟩
      have hb : (P 0)⁻¹ • P ∈ (lowWindow p).band p.k (3 * p.k) := by
        change (P 0)⁻¹ * P 0 / p.k ∈ (lowWindow p).trims _
        rw [inv_mul_cancel₀ hp.ne']
        exact lowWindow_out p (by omega)
      rw [indicator_of_mem hb, max_eq_left hp.le, inv_mul_cancel₀ hp.ne']
      exact le_rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Extract ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ} (p : Params q)
def seedM := p.B ^ 210
theorem seedM_lower : 1000 * (q : ℝ) ≤ p.seedM := by
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  calc 1000 * (q : ℝ) = 10 * (100 * q) := by ring
    _ ≤ 10 * p.B := by linarith [p.q_bound]
    _ ≤ p.B * p.B := mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) p.B_pos.le
    _ = p.B ^ 2 := by ring
    _ ≤ p.B ^ 210 := pow_le_pow_right₀ hB1 (by decide)
theorem seedM_le : p.seedM ≤ p.B ^ 2000 :=
  pow_le_pow_right₀ (by linarith [p.B_ge]) (by decide)
theorem seedM_pow_le : p.seedM ^ 10 ≤ p.W := by
  rw [seedM, W, ← pow_mul]
  exact pow_le_pow_right₀ (by linarith [p.B_ge]) (by decide)
theorem ratio {u v a : ℝ} (hg : p.g ≤ v - u)
    (h : |(v - a) / (v - u) - 1 / q| ≤ 2 * p.chi) :
    (a - u) / (v - u) ∈ Set.Icc (1 - 2 / (q : ℝ)) (1 - 1 / (2 * q)) := by
  have hsum : (a - u) / (v - u) = 1 - (v - a) / (v - u) := by
    field_simp [(p.g_pos.trans_le hg).ne']
    ring
  rw [hsum]
  rw [abs_le] at h
  rw [Set.mem_Icc]
  have hq : 0 < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide) p.q_ge : 0 < q)
  have hchi : 2 * p.chi ≤ 1 / (2 * (q : ℝ)) := by
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    rw [Params.chi, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos p.B_pos _) (by positivity), one_mul]
    calc 2 * (2 * (q : ℝ)) = 4 * q := by ring
      _ ≤ p.B := by linarith [p.q_bound]
      _ ≤ p.B ^ 12 := le_self_pow₀ hB1 (by decide)
  have hhalf : 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) = 1 / q := by field_simp; ring
  have htwo : 1 / (q : ℝ) + 1 / (q : ℝ) = 2 / q := by ring
  constructor <;> linarith [h.1, h.2, div_pos one_pos hq]
variable {p}
namespace Bin
def reg.clockSector {i : p.Bin} (hi : i.reg) : ClockSector where
  lo := i.lo
  hi := i.hi
  sep := hi.lo_lt_hi
theorem reg.clockSector_iff {i : p.Bin} (hi : i.reg) {P : Plane} :
    hi.clockSector.interior P ↔ P ∈ i.sector :=
  hi.sector_iff.symm
theorem reg.seedBound {i : p.Bin} (hi : i.reg) :
    hi.clockSector.MBound p.seedM := by
  have hU : p.U ≤ p.seedM := pow_le_pow_right₀ (by linarith [p.B_ge]) (by decide)
  exact ⟨(neg_le_neg hU).trans hi.neg_U_le_lo, hi.hi_le_U.trans hU⟩
theorem Retain.toClock {x y w : p.Bin} (h : x.Retain y w p.k) (hk : p.k = q) :
    ClockTriple q p.seedM h.regX.clockSector h.regY.clockSector h.regW.clockSector := by
  have hx : x.hi ∈ x.I := ⟨h.regX.lo_lt_hi.le, le_rfl⟩
  have hy : y.lo ∈ y.I := ⟨le_rfl, h.regY.lo_lt_hi.le⟩
  have hg : p.g ≤ y.lo - x.hi := gap h.1 h.2.1 hx hy
  have hlen : p.mesh ≤ (y.lo - x.hi) / (q : ℝ) ^ 2 := by
    have hq : 0 < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide) p.q_ge : 0 < q)
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    refine p.mesh_le.trans (le_trans ?_ (div_le_div_of_nonneg_right hg (by positivity)))
    rw [Params.wf, Params.g, inv_eq_one_div, inv_eq_one_div, div_div,
      div_le_div_iff₀ (pow_pos p.B_pos _) (by positivity), one_mul, one_mul]
    calc p.B ^ 200 * (q : ℝ) ^ 2 ≤ p.B ^ 200 * p.B ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) p.q_le 2) (by positivity)
      _ = p.B ^ 202 := by rw [← pow_add]
      _ ≤ p.B ^ 250 := pow_le_pow_right₀ hB1 (by decide)
  refine ⟨h.regX.seedBound, h.regY.seedBound, h.regW.seedBound, ?_,
    h.regX.length.le.trans hlen, h.regY.length.le.trans hlen, fun a ha ↦ ?_⟩
  · apply le_trans _ hg
    rw [one_div, Params.seedM, Params.g]
    exact inv_anti₀ (pow_pos p.B_pos _) (pow_le_pow_right₀ (by linarith [p.B_ge]) (by decide))
  · have hr := h.stable hx hy ha
    rw [hk] at hr
    exact ratio p hg hr
end Bin
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {p : Params q}
variable {E : Type} {V : View Plane E}
namespace Extract
abbrev Keys (p : Params q) := Bool × {i : p.Bin // i.reg}
noncomputable def sector (a : Keys p) : ClockSector :=
  a.2.2.clockSector
theorem overlap (P : Plane) :
    Nat.card {a : Keys p // (sector a).interior P} ≤ 2 := by
  let f (a : {a : Keys p // (sector a).interior P}) := a.val.1
  have inj : Function.Injective f := by
    rintro ⟨⟨b, i, hi⟩, hiP⟩ ⟨⟨c, j, hj⟩, hjP⟩ h
    refine Subtype.ext (Prod.ext h (Subtype.ext ?_))
    exact Params.Bin.eq_of_sector (hi.clockSector_iff.mp hiP) (hj.clockSector_iff.mp hjP)
  simpa using Nat.card_le_card_of_injective f inj
abbrev Triples (p : Params q) :=
  {t : p.Bin × p.Bin × p.Bin // t.1.Retain t.2.1 t.2.2 p.k}
open scoped Classical in
theorem card_le (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C) :
    Fintype.card (Keys p) ≤ m ^ C ∧ Fintype.card (Bool × Triples p) ≤ m ^ C := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
  constructor
  · apply le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    rw [← @Nat.cast_le ℝ]
    push_cast
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    calc 2 * (Fintype.card p.Bin : ℝ) ≤ 2 * p.B ^ 381 := by linarith [p.card_bin_le]
      _ ≤ p.B * p.B ^ 381 := mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) (by positivity)
      _ = p.B ^ 382 := by ring
      _ ≤ p.B ^ 2000 := pow_le_pow_right₀ hB1 (by decide)
      _ ≤ (m : ℝ) ^ C := hsize
  · apply le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    rw [Fintype.card_prod, Fintype.card_prod, ← @Nat.cast_le ℝ]
    push_cast
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hc3 : (Fintype.card p.Bin : ℝ) ^ 3 ≤ (p.B ^ 381) ^ 3 :=
      pow_le_pow_left₀ (by positivity) p.card_bin_le 3
    calc 2 * ((Fintype.card p.Bin : ℝ) * ((Fintype.card p.Bin : ℝ) * (Fintype.card p.Bin : ℝ)))
        = 2 * (Fintype.card p.Bin : ℝ) ^ 3 := by ring
      _ ≤ 2 * (p.B ^ 381) ^ 3 := by linarith
      _ ≤ p.B * p.B ^ 1143 := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) (by positivity)
      _ = p.B ^ 1144 := by ring
      _ ≤ p.B ^ 2000 := pow_le_pow_right₀ hB1 (by decide)
      _ ≤ (m : ℝ) ^ C := hsize
variable {walls : Walls p}
theorem wall (walls : Walls p) {i : p.Bin} (hi : i.reg)
    (P : Plane) (hp : ¬ hi.clockSector.interior P) :
    p.seedM ^ 10 * ‖P‖ ≤ (walls.poly i).support P :=
  (mul_le_mul_of_nonneg_right p.seedM_pow_le (norm_nonneg _)).trans
    (walls.wall i P (hp <| hi.clockSector_iff.mpr ·))
section Projection
open Filter
variable {k : Type} [Field k] {A : SpectralAlgebra k m} {t : CoreTest K A E} {P : Momentum}
theorem pass (ht : t.Available V)
    {i : p.Bin} {z : E → 𝓞 K} (hz : V.center.HoldsOn (walls.poly i) z)
    (hh : P.ClockHoriz)
    (hout : ∀ᶠ r in P.rigid, r ∉ i.sector) :
    A.Pass m (t.eval z) P := by
  intro hp
  obtain ⟨r, hsup, hr, hr'⟩ :=
    ((ht.eventually_support_le hz hp).and
      ((Momentum.stable_clockHoriz.eventually hh).and hout)).exists
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have heta : p.eta ≤ 0.9 := by
    have h2 : (2 : ℝ) ≤ p.B ^ 2 := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
    rw [Params.eta, inv_le_iff_one_le_mul₀ (pow_pos p.B_pos 2)]
    linarith
  exact hr' <| (walls.wall i).sector
    (heta.trans (Momentum.clockHoriz_of.mp hr).1)
    (hsup.trans (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))))
theorem localize (ht : t.Available V)
    {i : p.Bin} {z : E → 𝓞 K} (hz : V.center.HoldsOn (walls.poly i) z)
    (hi : i.reg) (hh : P.ClockHoriz)
    (hp : ¬ hi.clockSector.Endpoint P) :
    A.Pass m (t.eval z) P := by
  apply pass ht hz hh
  filter_upwards [Momentum.stable_clockHoriz.eventually hh,
    hi.clockSector.stable_endpoint.not.eventually hp] with r hr hr' hr''
  exact hr' (ClockSector.endpoint_of.mpr
    ⟨Momentum.clockHoriz_of.mp hr, hi.clockSector_iff.mpr hr''⟩)
theorem agree (ht : t.Available V)
    {z : p.Bin → Sig n E (𝓞 K)} {x y : Sig n E (𝓞 K)}
    (hs : ∑ i, z i = x * y) (hz : ∀ i, Held V (walls.poly i) (z i))
    {i : p.Bin} (hi : i.reg)
    (j : Fin n) (hp : hi.clockSector.Endpoint P) :
    A.Pass m (t.eval (z i j - x j * y j)) P := by
  classical
  have he : z i j - x j * y j = -(∑ l ∈ Finset.univ.erase i, z l j) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), neg_sub, ← Finset.sum_apply, hs]
    rfl
  rw [he, map_neg, map_sum]
  refine SpectralAlgebra.Pass.neg (A.pass_sum (fun l hl ↦ pass ht (hz l j) hp.1 ?_))
  filter_upwards [hi.clockSector.stable_endpoint.eventually hp] with r hr hr'
  exact (Finset.mem_erase.mp hl).1 (Params.Bin.eq_of_sector hr'
    (hi.clockSector_iff.mp (ClockSector.endpoint_of.mp hr).2))
end Projection
open scoped Classical in
theorem out_eq {R : Type} [CommRing R] (g : Branch p n E R) :
    g.out p.k = ∑ a : Triples p, g.w a.val.1 a.val.2.1 a.val.2.2 := by
  let s : Finset (p.Bin × p.Bin × p.Bin) := {a | a.1.Retain a.2.1 a.2.2 p.k}
  refine Eq.trans ?_ (Finset.sum_subtype s (by simp [s]) (fun a ↦ g.w a.1 a.2.1 a.2.2))
  simp only [s, Branch.out, retained, Finset.sum_filter, Fintype.sum_prod_type]
theorem of_packets
    (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C)
    (walls : Walls p)
    (g : Bool → Branch p n E (𝓞 K))
    (π : Bool → E → Equiv.Perm (Fin n))
    (hx : ∀ b i, Held V (walls.poly i) ((g b).x i))
    (hy : ∀ b i, Held V (walls.poly i) ((g b).y i))
    (hw : ∀ b i i' i'', Held V (walls.poly i'') ((g b).w i i' i''))
    (hπ : ∀ b, V.center.HoldsOn p.S (π b))
    (hs : ∀ b i i', ∑ i'', (g b).w i i' i'' = (g b).x i * (g b).y i')
    (width_x : ∀ b i j e, WidthLE ((g b).x i j e) (Real.log m ^ C))
    (width_y : ∀ b i j e, WidthLE ((g b).y i j e) (Real.log m ^ C))
    {o : Sig n E (𝓞 K)}
    (heq : o = ∑ b, scramble (π b) ((g b).out p.k)) :
    ∃ bank : SeedBank K n E, bank.Raw q m C V o := by
  classical
  let bank : SeedBank K n E := {
    M := p.seedM
    X := Keys p
    W := Bool × Triples p
    key a := (a.1, ⟨a.2.val.1, a.2.prop.regX⟩)
    Ix := sector
    Iy a := a.2.prop.regY.clockSector
    Iw a := a.2.prop.regW.clockSector
    Ux a := walls.poly a.2.val
    Uy a := walls.poly a.2.val.2.1
    x a := (g a.1).x a.2.val
    y a := (g a.1).y a.2.val.2.1
    w a := (g a.1).w a.2.val.1 a.2.val.2.1 a.2.val.2.2
    perm a := π a.1 }
  refine ⟨bank, {
    M_lower := p.seedM_lower
    M_upper := p.seedM_le.trans hsize
    card_X := (card_le hsize).1
    card_W := (card_le hsize).2
    sectors a := a.2.prop.toClock hk
    ix_bound a := a.2.prop.seedBound
    overlap := overlap
    width_x a := width_x _ _
    width_y a := width_y _ _
    holds_x a := hx _ _
    holds_y a := hy _ _
    x_wall a := wall walls a.2.prop
    y_wall a := wall walls a.2.prop.regY
    perm_pos a := hπ _ _ p.smul_axis_mem_S
    perm_neg a := hπ _ _ p.neg_smul_axis_mem_S
    eq := ?_
    agree t ht a j P hp :=
      agree ht (hs _ _ _) (hw _ _ _) a.2.prop.regW j hp
    localize t ht a j P hh hp :=
      localize ht (hw _ _ _ _ j) a.2.prop.regW hh hp }⟩
  rw [heq]
  dsimp only [bank]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  rw [out_eq]
  funext j e
  simp only [scramble_apply, Finset.sum_apply]
variable {R : Type} [CommRing R]
def flipY (g : Branch p n E R) : Branch p n E R where
  x := g.x
  y i := -g.y i
  w i j l := -g.w i j l
theorem flipY_out (g : Branch p n E R) :
    (flipY g).out p.k = -g.out p.k := by
  simp [flipY, Branch.out, Finset.sum_neg_distrib]
end Extract
open Extract
theorem Fork.Final.seed
    {s : Setup p V n (𝓞 K × 𝓞 K)} {f : Fork p n E (𝓞 K × 𝓞 K)} (hf : f.Final s)
    {H : ℝ} (hfst : BranchNarrow f.fst H) (hsnd : BranchNarrow f.snd H)
    (hwidth : H ≤ Real.log m ^ C) (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C) :
    ∃ bank : SeedBank K n E, bank.Raw q m C V (lead (f.raw s.ctrl p.k)) := by
  let φ := RingHom.fst (𝓞 K) (𝓞 K)
  let F := f.map φ
  rw [show lead = sigMap φ from rfl, ← Fork.map_raw]
  obtain ⟨_, _, _, _, hv⟩ := hf.map φ (V' := V) le_rfl
  let g : Bool → Branch p n E (𝓞 K) := fun b ↦ cond b F.fst (flipY F.snd)
  refine of_packets hk hsize s.walls g (fun b ↦ cond b s.ctrl 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_|_) i
    · exact (hv.snd.held_x i).mono le_sup_right
    · exact (hv.fst.held_x i).mono le_sup_right
  · rintro (_|_) i
    · exact ((hv.snd.held_y i).mono le_sup_right).postcomp (-·)
    · exact (hv.fst.held_y i).mono le_sup_right
  · rintro (_|_) i j l
    · exact ((hv.snd.held_w i j l).mono le_sup_right).postcomp (-·)
    · exact (hv.fst.held_w i j l).mono le_sup_right
  · rintro (_|_)
    · exact fun z _ ↦ V.center.holds_const z 1
    · exact s.hctrl
  · rintro (_|_) i j
    · change ∑ l, -(f.map φ).snd.w i j l = _ * -_
      rw [Finset.sum_neg_distrib, hv.snd.sum_w, mul_neg]
      rfl
    · exact hv.fst.sum_w _ _
  · rintro (_|_) i j e
    · exact (hsnd.1 i j e).1.mono hwidth
    · exact (hfst.1 i j e).1.mono hwidth
  · rintro (_|_) i j e
    · exact (hsnd.2 i j e).1.neg.mono hwidth
    · exact (hfst.2 i j e).1.mono hwidth
  · rw [Fintype.sum_bool, Fork.raw, sub_eq_add_neg]
    exact congrArg (_ + ·) (flipY_out F.snd).symm
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Localize ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector
open OAI.NumberTheory.Transcendence.Tensor (Plane)
def fan (I : ClockSector) : Fan 1 where
  x := EuclideanSpace.single 0 1
  y := EuclideanSpace.single 1 1
  x_ne_zero := by
    intro h
    simpa using congrArg (fun p : Plane ↦ p 0) h
  diff_ne r := by
    intro h
    simpa using congrArg (fun p : Plane ↦ p 1) h
  cut := ![I.lo, I.hi]
  mono i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [I.sep.le]
theorem mem_inside_fan_mid {I : ClockSector} {p : Plane} :
    p ∈ I.fan.inside (.mid 0) ↔ I.interior p := by
  by_cases h : 0 < p 0
  · simp [fan, Fan.inside, EuclideanSpace.inner_single_left, interior, h,
      lt_div_iff₀ h, div_lt_iff₀ h]
  · simp [fan, Fan.inside, EuclideanSpace.inner_single_left, interior, h]
end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple
open OAI.NumberTheory.Transcendence.Tensor
variable {q M : ℝ} {Ix Iy Iw : ClockSector}
theorem gap (t : ClockTriple q M Ix Iy Iw)
    (hq : 1 ≤ q) (hM : 1000 * q ≤ M)
    {a : ℝ} (ha : a ∈ Set.Icc Iw.lo Iw.hi) :
    500 ≤ M ^ 2 * (Iy.lo - a) := by
  have mp : 0 < M := by linarith
  have gp : 0 < Iy.lo - Ix.hi := lt_of_lt_of_le (by positivity) t.mg
  have h : (1 / (2 * q)) * (Iy.lo - Ix.hi) ≤ Iy.lo - a := by
    linarith [(div_le_iff₀ gp).mp (t.fw a ha).2]
  have hq0 : 0 < q := by linarith
  calc (500 : ℝ) = 1000 * q / (2 * q) := by field_simp; ring
    _ ≤ M / (2 * q) := div_le_div_of_nonneg_right hM (by positivity)
    _ = M ^ 2 * (1 / (2 * q) * (1 / M)) := by field_simp
    _ ≤ M ^ 2 * (1 / (2 * q) * (Iy.lo - Ix.hi)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t.mg (by positivity)) (by positivity)
    _ ≤ M ^ 2 * (Iy.lo - a) := mul_le_mul_of_nonneg_left h (by positivity)
theorem small (h : Iy.MBound M) (hm : 1000 ≤ M) (A : Plane) :
    M ^ 2 * (Iy.lo * A 0 - A 1) ≤ 2 * (M ^ 10 * ‖A‖) := by
  have ha (i : Fin 2) : |A i| ≤ ‖A‖ := by
    simpa using PiLp.norm_apply_le A i
  have hy : |Iy.lo| ≤ M := abs_le.mpr ⟨h.1, Iy.sep.le.trans h.2⟩
  have hM1 : 1 ≤ M := by linarith
  have h0 : Iy.lo * A 0 ≤ M * ‖A‖ := calc
    Iy.lo * A 0 ≤ |Iy.lo * A 0| := le_abs_self _
    _ = |Iy.lo| * |A 0| := abs_mul _ _
    _ ≤ M * ‖A‖ := mul_le_mul hy (ha 0) (abs_nonneg _) (by linarith)
  have h1 : -A 1 ≤ M * ‖A‖ := calc
    -A 1 ≤ |A 1| := neg_le_abs _
    _ ≤ ‖A‖ := ha 1
    _ ≤ M * ‖A‖ := le_mul_of_one_le_left (norm_nonneg A) hM1
  calc M ^ 2 * (Iy.lo * A 0 - A 1)
      ≤ M ^ 2 * (2 * (M * ‖A‖)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * (M ^ 3 * ‖A‖) := by ring
    _ ≤ 2 * (M ^ 10 * ‖A‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 (by decide)) (norm_nonneg A))
        (by norm_num)
theorem separate (t : ClockTriple q M Ix Iy Iw)
    (hq : 1 ≤ q) (hM : 1000 * q ≤ M)
    {A B : Plane} (hA : M ^ 10 * ‖A‖ ≤ 1)
    (hB : ¬ Iy.interior B → M ^ 10 * ‖B‖ ≤ 1)
    (hs : 0.9 ≤ (A + B) 0) :
    ¬ Iw.interior (A + B) := by
  intro hi
  have m1 : 1000 ≤ M := by linarith
  have ha : M ^ 2 * (Iy.lo * A 0 - A 1) ≤ 2 := by
    linarith only [small t.My m1 A, hA]
  have hb : M ^ 2 * (Iy.lo * B 0 - B 1) ≤ 2 := by
    by_cases hy : Iy.interior B
    · have : Iy.lo * B 0 - B 1 ≤ 0 := sub_nonpos.mpr ((lt_div_iff₀ hy.1).mp hy.2.1).le
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) this).trans (by norm_num)
    · linarith only [small t.My m1 B, hB hy]
  have gap := t.gap hq hM (Set.Ioo_subset_Icc_self hi.2)
  have : 450 ≤ M ^ 2 * (Iy.lo * (A + B) 0 - (A + B) 1) := calc
    450 = 500 * (0.9 : ℝ) := by norm_num
    _ ≤ _ * _ := mul_le_mul gap hs (by norm_num) ((by norm_num : (0 : ℝ) ≤ 500).trans gap)
    _ = _ := by rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hi.1.ne']
  simp only [PiLp.add_apply] at this
  linarith only [ha, hb, this]
end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
open NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ}
variable {E : Type} {V : View Plane E} {o : Sig n E (𝓞 K)} {S : SeedBank K n E}
theorem pass_mul_y
    (h : S.Raw q m C V o) (hq : 1 ≤ (q : ℝ)) {x : E → 𝓞 K}
    {U : Cell} (hx : V.center.HoldsOn U x)
    (hw : ∀ p : Plane, S.M ^ 10 * ‖p‖ ≤ U.support p)
    {k : Type} [Field k] {A : SpectralAlgebra k m} {t : CoreTest K A E} (ht : t.Available V)
    (i : S.W) (j : Fin n) {P : Momentum} (hp : (S.Iw i).Endpoint P) :
    A.Pass m (t.eval (x * S.y i j)) P := by
  rw [map_mul]
  intro hprod
  obtain ⟨X, Y, _, _, hs, hx', hy, _⟩ := A.product hprod
  obtain ⟨p, r, hu, hv, hi⟩ := hs.realize
    (ht.eventually_support_le hx hx')
    (ht.eventually_support_le (h.holds_y i j) hy)
    ((S.Iw i).stable_endpoint.eventually hp)
  obtain ⟨⟨h₀, _⟩, hinter⟩ := ClockSector.endpoint_of.mp hi
  have h₁ : (3 : ℝ) / 4 ≤ 1 := by norm_num
  exact (h.sectors i).separate hq h.M_lower
    ((hw p).trans (hu.trans h₁))
    (fun no ↦ (h.y_wall i r no).trans (hv.trans h₁)) h₀ hinter
theorem raw_le_split (hM : 1 ≤ S.M) (hm : 1 ≤ (m : ℝ)) :
    S.M ^ 10 ≤ splitZ m S.M := by
  calc
    S.M ^ 10 ≤ S.M ^ 60 := pow_le_pow_right₀ hM (by decide)
    _ ≤ _ := pow_le_pow_left₀ (by linarith)
      (le_mul_of_one_le_left (by linarith) hm) _
theorem resplit (h : S.Raw q m C V o) (hq : 1 ≤ (q : ℝ)) (hm : 1 ≤ (m : ℝ))
    (U : S.X → Fan.Bin 1 → Cell)
    (hU : ∀ i b (p : Plane), p ∉ (S.Ix i).fan.inside b →
      splitZ m S.M * ‖p‖ ≤ (U i b).support p)
    (z : S.X → Fin n → Fan.Bin 1 → E → 𝓞 K)
    (sum : ∀ i j, ∑ b, z i j b = S.x i j)
    (holds : ∀ i j b, V.center.HoldsOn (S.Ux i ⊔ U i b : Cell) (z i j b))
    (width : ∀ i j b e, WidthLE (z i j b e) (Real.log m ^ C)) :
    ∃ S' : SeedBank K n E, S'.Valid q m C V o := by
  classical
  let c : Fan.Bin 1 := .mid 0
  have large (i : S.X) (b) (hb : b ≠ c) (p : Plane) :
      S.M ^ 10 * ‖p‖ ≤ (S.Ux i ⊔ U i b : Cell).support p := by
    by_cases hi : (S.Ix i).interior p
    · have hc : p ∈ (S.Ix i).fan.inside c := ClockSector.mem_inside_fan_mid.mpr hi
      have hZ := raw_le_split (show 1 ≤ S.M by linarith [h.M_lower]) hm
      apply (mul_le_mul_of_nonneg_right hZ (norm_nonneg p)).trans
      apply (hU i b p ?_).trans (Cell.support_mono le_sup_right p)
      exact fun h' ↦ hb (Fan.unique _ h' (Fan.inside_subset_cover _ _ hc))
    · exact (h.x_wall i p hi).trans (Cell.support_mono le_sup_left p)
  let S' : SeedBank K n E :=
    { S with
      x i j := z i j c
      Ux i := S.Ux i ⊔ U i c }
  refine ⟨S', { h with
    width_x i j := width i j c
    holds_x i j := holds i j c
    x_wall i p hp := ?_
    agree := ?_ }⟩
  · exact (hU i c p (hp <| ClockSector.mem_inside_fan_mid.mp ·)).trans
      (Cell.support_mono le_sup_right p)
  · intro k _ A t ht i j P hp
    have hd : ∑ b ∈ Finset.univ.erase c, z (S.key i) j b = S.x (S.key i) j - z (S.key i) j c := by
      rw [← sum]
      exact Finset.sum_erase_eq_sub (Finset.mem_univ _)
    have hw :
        S'.w i j - S'.x (S'.key i) j * S'.y i j =
        (S.w i j - S.x (S.key i) j * S.y i j) +
          ∑ b ∈ Finset.univ.erase c, z (S.key i) j b * S.y i j := by
      rw [← Finset.sum_mul, hd, sub_mul, ← add_sub_assoc, sub_add_cancel]
    rw [hw, map_add, map_sum]
    refine (h.agree t ht i j P hp).add (A.pass_sum (fun b hb ↦ ?_))
    exact pass_mul_y h hq (holds _ j b) (large _ b (Finset.mem_erase.mp hb).1) ht i j hp
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
open Filter
theorem eventually_settings (C : ℕ) (threshold : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      1 ≤ m ∧ 1 ≤ Real.log m ∧
      ∃ B : ℝ,
        1 ≤ B ∧ threshold ≤ B ∧
        ((m : ℝ) * (m : ℝ) ^ C) ^ 60 ≤ B ∧
        Real.log m ^ C ≤ B ∧
        Real.log m ^ C + 10000 * Real.log B ^ 2 ≤ Real.log m ^ (C + 5) ∧
        (m : ℝ) ^ C * (1 / B) ≤ 1 / (m : ℝ) ^ 100 := by
  have h1 : ∀ᶠ m : ℕ in atTop, 1 ≤ m := eventually_ge_atTop 1
  have h2 : ∀ᶠ m : ℕ in atTop, Real.exp 1 ≤ (m : ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1)))
  have h3 : ∀ᶠ m : ℕ in atTop, max 1 threshold ≤ (m : ℝ) ^ 100 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max 1 threshold))] with m hm
    have hm1 : (1 : ℝ) ≤ m := le_trans (le_max_left _ _) hm
    exact le_trans hm (le_self_pow₀ hm1 (by norm_num))
  have h4 : ∀ᶠ m : ℕ in atTop, (Real.log (m : ℝ)) ^ C ≤ (m : ℝ) ^ 100 := by
    by_cases hC0 : C = 0
    · subst hC0
      filter_upwards [eventually_ge_atTop 1] with m hm
      simpa using one_le_pow₀ (show (1 : ℝ) ≤ m by exact_mod_cast hm)
    · have hCpos : 0 < C := Nat.pos_of_ne_zero hC0
      have hpow :=
        (isLittleO_log_rpow_atTop (show (0 : ℝ) < (100 : ℝ) / C by positivity)).pow hCpos
      have hev := tendsto_natCast_atTop_atTop.eventually (hpow.bound zero_lt_one)
      filter_upwards [hev, eventually_ge_atTop 1] with m hm hm1
      have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have hmpos : (0 : ℝ) ≤ m := by positivity
      have hr : ((m : ℝ) ^ ((100 : ℝ) / C)) ^ C = (m : ℝ) ^ 100 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos,
          div_mul_cancel₀ _ (by positivity : (C : ℝ) ≠ 0),
          show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simpa [Real.norm_of_nonneg (pow_nonneg hlog C),
        Real.norm_of_nonneg (pow_nonneg (Real.rpow_nonneg hmpos _) C), hr] using hm
  have h5 : ∀ᶠ m : ℕ in atTop,
      (10000 : ℝ) * (((160 + 60 * C : ℕ) : ℝ) * Real.log (m : ℝ)) ^ 2 + 1 ≤
        (Real.log (m : ℝ)) ^ 5 := by
    have hlim : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    let K : ℝ := 10000 * ((160 + 60 * C : ℕ) : ℝ) ^ 2 + 1
    filter_upwards [hlim.eventually (eventually_ge_atTop (max 2 K))] with m hm
    have hm2 : 2 ≤ Real.log (m : ℝ) := le_trans (le_max_left _ _) hm
    have hmK : K ≤ Real.log (m : ℝ) := le_trans (le_max_right _ _) hm
    have h1l : (1 : ℝ) ≤ Real.log (m : ℝ) ^ 2 := by nlinarith
    have h2l : (Real.log (m : ℝ)) ^ 2 * K ≤ (Real.log (m : ℝ)) ^ 5 := by
      have : (Real.log (m : ℝ)) ^ 2 * K ≤ (Real.log (m : ℝ)) ^ 2 * (Real.log (m : ℝ)) ^ 3 := by
        gcongr
        calc K ≤ Real.log (m : ℝ) := hmK
          _ ≤ Real.log (m : ℝ) ^ 3 := by nlinarith
      linarith [show (Real.log (m : ℝ)) ^ 2 * (Real.log (m : ℝ)) ^ 3 = (Real.log (m : ℝ)) ^ 5 by ring]
    dsimp only [K] at h2l
    nlinarith [sq_nonneg (Real.log (m : ℝ))]
  filter_upwards [h1, h2, h3, h4, h5] with m hm1 hm2 hm3 hm4 hm5
  have hlog1 : 1 ≤ Real.log (m : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hm2
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < m := by linarith
  let B : ℝ := (m : ℝ) ^ 100 * ((m : ℝ) * (m : ℝ) ^ C) ^ 60
  have hpow60 : (1 : ℝ) ≤ ((m : ℝ) * (m : ℝ) ^ C) ^ 60 := by
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hm_ge1 (one_le_pow₀ hm_ge1))
  have hpow100 : (1 : ℝ) ≤ (m : ℝ) ^ 100 := one_le_pow₀ hm_ge1
  have hB_eq : B = (m : ℝ) ^ (160 + 60 * C) := by
    dsimp only [B]
    rw [mul_pow, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; ring
  have hB_ge_m100 : (m : ℝ) ^ 100 ≤ B := le_mul_of_one_le_right (by positivity) hpow60
  have hB_ge_60 : ((m : ℝ) * (m : ℝ) ^ C) ^ 60 ≤ B := le_mul_of_one_le_left (by positivity) hpow100
  refine ⟨hm1, hlog1, B, le_trans hpow100 hB_ge_m100, le_trans (le_trans (le_max_right 1 threshold) hm3) hB_ge_m100,
    hB_ge_60, le_trans hm4 hB_ge_m100, ?_, ?_⟩
  · have hlogB : Real.log B = ((160 + 60 * C : ℕ) : ℝ) * Real.log (m : ℝ) := by
      rw [hB_eq, Real.log_pow]
    rw [hlogB]
    have hlogC : (1 : ℝ) ≤ Real.log (m : ℝ) ^ C := one_le_pow₀ hlog1
    have hpowC5 : Real.log (m : ℝ) ^ (C + 5) = Real.log (m : ℝ) ^ C * Real.log (m : ℝ) ^ 5 := pow_add _ _ _
    rw [hpowC5]
    nlinarith [sq_nonneg (((160 + 60 * C : ℕ) : ℝ) * Real.log (m : ℝ))]
  · have hBpos : 0 < B := by positivity
    rw [mul_one_div, div_le_div_iff₀ hBpos (by positivity), one_mul]
    have : (m : ℝ) ^ C * (m : ℝ) ^ 100 ≤ (m : ℝ) ^ 100 * ((m : ℝ) * (m : ℝ) ^ C) ^ 60 := by
      rw [mul_comm ((m : ℝ) ^ C)]
      gcongr
      calc (m : ℝ) ^ C ≤ (m : ℝ) * (m : ℝ) ^ C := le_mul_of_one_le_left (by positivity) hm_ge1
        _ ≤ ((m : ℝ) * (m : ℝ) ^ C) ^ 60 := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hm_ge1 (one_le_pow₀ hm_ge1)) (by norm_num)
    exact this
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Birth NumberField Primes
variable {K : Type} [Field K] [NumberField K] {n C : ℕ}
namespace SeedBank
theorem exists_split {S : State} {q m : ℕ}
    {o : Sig n S.E (𝓞 K)} {bank : SeedBank K n S.E}
    (h : bank.Raw q m C S.view o)
    (hq : 1 ≤ (q : ℝ)) (hm : 1 ≤ m) (hl : 1 ≤ Real.log m)
    {B : ℝ} (sp : Fan.Splitting K B) (hB : 1 ≤ B)
    (hz : ((m : ℝ) * (m : ℝ) ^ C) ^ 60 ≤ B) (hw : Real.log m ^ C ≤ B)
    (hc : Real.log m ^ C + 10000 * Real.log B ^ 2 ≤ Real.log m ^ (C + 5)) :
    ∃ (T : State) (f : Hom S T), Born f (n * ((m : ℝ) ^ C * (1 / B))) ∧
      ∃ b : SeedBank K n T.E, b.Valid q m (C + 5) T.view (fun i ↦ o i ∘ f) := by
  have hl0 : 0 ≤ Real.log m ^ C := pow_nonneg (by linarith) _
  choose U wall split using
    fun i : bank.X ↦ sp.split (bank.Ix i).fan (by simpa using hB)
  obtain ⟨T, f, hf, z, hsplit⟩ := Can.pi fun k : bank.X × Fin n ↦
    split k.1 S _ _ hl0 hw (h.width_x k.1 k.2) (h.holds_x k.1 k.2)
  specialize hsplit T (.id T)
  refine ⟨T, f, hf.mono ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rw [mul_comm _ (n : ℝ), mul_assoc]
    have hb : 0 < B := by linarith
    gcongr
    exact_mod_cast h.card_X
  have hr : (bank.pull f).Raw q m (C + 5) T.view (fun i ↦ o i ∘ f) :=
    (h.mono hm hl (Nat.le_add_right ..)).pull f.map
  apply resplit hr hq (by exact_mod_cast hm) U _ (fun i j b e ↦ z e (i, j) b)
  · intro i j
    funext e
    rw [Finset.sum_apply]
    exact (hsplit (i, j)).1 e
  · exact fun i j ↦ (hsplit (i, j)).2.1
  · exact fun i j b e ↦ ((hsplit (i, j)).2.2 e b).mono hc
  · intro i b p hp
    apply le_trans _ (wall i b p hp)
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hz) (norm_nonneg _)
    change ((m : ℝ) * bank.M) ^ 60 ≤ _
    have : 0 ≤ bank.M := by linarith [h.M_lower]
    gcongr
    exact h.M_upper
end SeedBank
variable {Q : DigitPrime K} {sa : ScaleParams}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
theorem CanRawSeed.toCanSeed [FiniteRead]
    (h : CanRawSeed Q sa H J) (split : Fan.SplittingThm) :
    CanSeed Q sa H J := by
  obtain ⟨C, h⟩ := h
  obtain ⟨threshold, hsp⟩ := split K
  refine ⟨C + 5, ?_⟩
  filter_upwards [h, Scale.tendsto_m.eventually (SeedBank.eventually_settings C threshold)]
    with s hs hsettings
  obtain ⟨hm, hl, B, hB, hB', hz, hw, hc, herr⟩ := hsettings
  intro d hd F hF
  filter_upwards [hs d hd F hF] with n hn
  obtain ⟨E, _, _, V, o, ho⟩ := hn
  let S : State := ⟨E, V⟩
  obtain ⟨bank, hb⟩ := ho.bank
  have hq : 1 ≤ (Q.q : ℝ) := by exact_mod_cast Q.prime_q.one_lt.le
  obtain ⟨T, f, hf, bank', hb'⟩ := SeedBank.exists_split (S := S) hb hq hm hl
    (hsp B hB') hB hz hw hc
  have he : n * ((s.m : ℝ) ^ C * (1 / B)) + n * (C / d.R) ≤ n * (↑(C + 5 : ℕ) / d.R) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc
      _ ≤ 1 / d.R + C / d.R := by
        gcongr
        exact herr.trans (one_div_le_one_div_of_le d.R_pos d.R_upper)
      _ ≤ _ := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ d.R_pos.le
        push_cast
        linarith only
  refine ⟨T.E, inferInstance, inferInstance, T.view, (fun i ↦ o i ∘ f), ?_⟩
  refine ⟨?_, ho.standalone.pull hf he, ?_, bank', hb'⟩
  · obtain ⟨b, hb⟩ := hf.nominal
    linarith only [he, ho.birth, (hb.interval H).2, (hb.interval J).1]
  · intro i e
    exact (ho.height i (f e)).mono (pow_le_pow_right₀ d.one_le_log_R (Nat.le_add_right ..))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.API ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
def DepthTransfer : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
    {s : Setup p V n (ZMod q)} {D : Depth q E} {o : Sig n E (ZMod q)},
    Pulse s o → D.Supports V → s.Seeded D →
      ∀ j, D.Has (D.ι ((o - s.b) j)) p.boostDep
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Power ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}
structure Context (s : Setup p V n (ZMod q)) (D : Depth q E) : Prop where
  cell : ∀ {U : Cell} {x : Sig n E (ZMod q)}, Held V U x → Deep p (lift D x) U.support
  ready : ∀ {i h : ℕ} {x}, Derived s i h x → i ≤ p.k → h ≤ 4 * p.k → Ready p D i x
variable {i h : ℕ} {x y : Sig n E (ZMod q)} {U : Cell}
namespace Context
variable (t : Context s D)
include t
theorem permWall : PermWall p D s.ctrl := by
  intro j
  let z := fun a => permEntry (ZMod q) s.ctrl a j
  have hz : Held V p.S z := fun a =>
    s.hctrl.map fun π => if j = π.symm a then 1 else 0
  exact (t.cell hz).mono p.S_lower
theorem wall_off {b : p.Bin} (hx : Held V (U ⊔ s.walls.poly b) x) :
    High p (lift D x) (off b) :=
  (t.cell (hx.mono le_sup_right)).high fun P h => h.2.trans (s.walls.wall b P h.1)
private theorem slope_tight (l : Tangent p p.psi) (hx : Ready p D i x)
    (hw : Held V U x) {S : Set Plane}
    (h : ∀ {P : Plane}, p.eta ≤ P 0 → U.support P ≤ p.B ^ 4 → P ∈ S) :
    l.Tight i (l.rep D i x) S := by
  refine (hx.tighten l ?_).enlarge Set.inter_subset_right
  refine (t.cell hw).high fun P hp => le_of_not_ge fun hs => hp.2 (h ?_ hs)
  exact le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [p.B_ge])))
    (zone_one hx.pos hp.1)
theorem slope_up (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kup x) :
    l.Tight i (l.rep D i x) (up p) :=
  t.slope_tight l hx hw fun h hs => (p.Kup_slope h hs).le
theorem slope_down (l : Tangent p p.psi) (hx : Ready p D i x) (hU : U = p.Kin ∨ U = p.Kdown)
    (hw : Held V U x) : l.Tight i (l.rep D i x) (down p) := by
  refine t.slope_tight l hx hw ?_
  rcases hU with rfl | rfl
  · exact fun h hs => (p.Kin_slope h hs).le
  · exact fun h hs => (p.Kdown_slope h hs).le
theorem upper (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kup x) :
    l.Tight i (l.rep D i x) {P | 0 ≤ P 1} := by
  refine ((hx.tight l).inter (t.slope_up l hx hw)).enlarge ?_
  rintro P ⟨hz, hs⟩
  have := (le_div_iff₀ (zone_pos hx.pos hz)).mp
    (show 0 ≤ slope P from le_trans (by linarith [p.g_pos]) hs)
  rwa [zero_mul] at this
theorem lower (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kdown x) :
    l.Tight i (l.rep D i x) {P | P 1 < 0} := by
  refine ((hx.tight l).inter (t.slope_down l hx (.inr rfl) hw)).enlarge ?_
  rintro P ⟨hz, hs⟩
  have hn : slope P < 0 := lt_of_le_of_lt hs (by linarith [p.g_pos])
  have := (div_lt_iff₀ (zone_pos hx.pos hz)).mp hn
  rwa [zero_mul] at this
theorem branch (l : Tangent p p.psi) (hik : i + 1 ≤ p.k) (hh : h + 1 ≤ 4 * p.k)
    (hU : U = p.Kin ∨ U = p.Kdown) {g : Branch p n E (ZMod q)}
    (hg : g.Valid V s.walls U x y) (dx : Derived s 1 h x) (dy : Derived s i h y) :
    l.Cong (i + 1) (l.rep D (i + 1) (g.out (i + 1))) (l.rep D 1 x * l.rep D i y) := by
  have hcom : p.Kcom ≤ U := by
    rcases hU with rfl | rfl
    · exact p.Kcom_le_Kin
    · exact p.Kcom_le_Kdown
  have rx := t.ready dx (by omega) (by omega)
  have ry := t.ready dy (by omega) (by omega)
  have rout := t.ready (hg.derived_out hcom dx dy) hik hh
  have rb b := t.ready (hg.derived_x hcom dx b) rx.le (by omega)
  have rc c := t.ready (hg.derived_y dy c) ry.le (by omega)
  have rw' b c w (hw : w ∈ retained (i + 1) b c) :=
    t.ready (hg.derived_w hcom dx dy (mem_retained.mp hw)) hik hh
  have mx : l.Cong 1 (l.rep D 1 x) (∑ b, l.rep D 1 (g.x b)) := by
    apply rx.cong
    rw [← hg.sum_x]
    exact Models.sum fun b _ => (rb b).models l
  have my : l.Cong i (l.rep D i y) (∑ c, l.rep D i (g.y c)) := by
    apply ry.cong
    rw [← hg.sum_y]
    exact Models.sum fun c _ => (rc c).models l
  refine (rout.cong (Models.sum fun b _ =>
    Models.sum fun c _ => Models.sum fun w hw => (rw' b c w hw).models l)).trans ?_
  have hm := mx.mul my
  rw [add_comm 1 i] at hm
  simp_rw [Finset.sum_mul, Finset.mul_sum] at hm
  refine (Cong.sum fun b _ => Cong.sum fun c _ => ?_).trans hm.symm
  exact multiply hik (rb b) (rc c)
    (t.wall_off (hg.held_x b)) (t.wall_off (hg.held_y c))
    (t.slope_down l (rb b) hU ((hg.held_x b).mono le_sup_left))
    (t.slope_up l (rc c) ((hg.held_y c).mono le_sup_left))
    (fun _ => mem_retained) (rw' b c)
    (fun w => t.wall_off (hg.held_w b c w)) (hg.sum_w b c)
variable {u a v : Sig n E (ZMod q)} {f : Fork p n E (ZMod q)}
theorem ready_u (hr : Run s u a i v) : Ready p D 1 u :=
  t.ready hr.derived_u p.k_pos (by have := p.k_pos; omega)
theorem ready_v (hr : Run s u a i v) (hik : i ≤ p.k) : Ready p D i v :=
  t.ready hr.derived hik (by omega)
theorem fork (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k) :
    l.Cong (i + 1) (l.rep D (i + 1) (f.raw s.ctrl (i + 1))) (l.rep D 1 u * l.rep D i v) := by
  have dY : Derived s 1 (3 * i + 1) s.Y := Derived.input.mono (by omega)
  have dinv := hr.derived.perm s.hctrl_inv
  have da := hr.derived_a.mono (show 1 ≤ 3 * i + 1 by omega)
  have dv := hr.derived.mono (Nat.le_succ _)
  have rY := t.ready dY p.k_pos (by omega)
  have rb := t.ready s.derived_b p.k_pos (by omega)
  have ra := t.ready da p.k_pos (by omega)
  have rv := t.ready_v hr (by omega)
  have rinv := t.ready dinv rv.le (by omega)
  have df := hf.fst.derived_out p.Kcom_le_Kin dY dinv
  have rf := t.ready df hik (by omega)
  have rp := t.ready (df.perm s.hctrl) hik (by omega)
  have first : l.Cong (i + 1) (l.rep D (i + 1) (scramble s.ctrl (f.fst.out (i + 1))))
      (l.rep D 1 s.b * l.rep D i v) := by
    refine (rf.action l rp t.permWall).trans ?_
    have br := t.branch l hik (by omega) (.inl rfl) hf.fst dY dinv
    refine (br.action t.permWall).trans ?_
    rw [map_mul, add_comm i 1]
    refine (rY.action l rb t.permWall).symm.mul ?_
    simpa only [act_inv, RingEquiv.apply_symm_apply] using
      (rv.action l rinv t.permWall.inv).action t.permWall
  have rs := t.ready (hf.snd.derived_out p.Kcom_le_Kdown da dv) hik (by omega)
  have second := t.branch l hik (by omega) (.inr rfl) hf.snd da dv
  have rr := t.ready (hr.derived_raw hf) hik (by omega)
  refine (rr.cong ((rp.models l).sub (rs.models l))).trans ((first.sub second).trans ?_)
  rw [← sub_mul, add_comm i 1]
  refine Cong.mul ?_ (rv.tight l).reflCong
  apply Cong.symm
  apply (t.ready_u hr).cong
  rw [← show s.b - a = u by rw [← hr.initial.add_eq, add_sub_cancel_right]]
  exact (rb.models l).sub (ra.models l)
theorem gap {z : Sig n E (ZMod q)}
    (hz : Ready p D i z) (hx : Ready p D i x) (hy : Ready p D i y)
    (sp : Gap p V z x y) (h : l.Tight i (l.rep D i z) {P | 0 ≤ P 1}) :
    l.Cong i (l.rep D i x) (l.rep D i z) := by
  have hc : l.Cong i (l.rep D i y) (l.rep D i z - l.rep D i x) := by
    apply hy.cong
    rw [← show z - x = y by rw [← sp.add_eq, add_sub_cancel_left]]
    exact (hz.models l).sub (hx.models l)
  apply Cong.symm
  refine ⟨h.univ, ?_⟩
  exact ((hc.tight (t.lower l hy sp.held_down)).inter (h.sub (t.upper l hx sp.held_up))).enlarge
    (fun P hp => not_lt_of_ge (show 0 ≤ P 1 from hp.2) hp.1)
theorem step (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k)
    (sp : Gap p V (f.raw s.ctrl (i + 1)) x y) :
    l.Cong (i + 1) (l.rep D (i + 1) x) (l.rep D 1 u * l.rep D i v) := by
  have dz := hr.derived_raw hf
  have rz := t.ready dz hik (by omega)
  have rx := t.ready (dz.gap sp) hik (by omega)
  have ry := t.ready (dz.gap_down sp) hik (by omega)
  have hf' := t.fork l hr hf hik
  refine (t.gap rz rx ry sp (hf'.symm.tight ?_)).trans hf'
  rw [add_comm i 1]
  exact (t.upper l (t.ready_u hr) hr.initial.held_up).mul
    (t.upper l (t.ready_v hr (by omega)) hr.held) fun P hp Q hq =>
      show 0 ≤ P 1 + Q 1 from add_nonneg hp hq
theorem run (l : Tangent p p.psi) (hr : Run s u a i v) (hik : i ≤ p.k) :
    l.Cong i (l.rep D i v) ((l.rep D 1 u) ^ i) := by
  induction hr with
  | start sp =>
    rw [pow_one]
    exact ((t.ready_u (.start sp)).tight l).reflCong
  | step prev hf sp ih =>
    refine (t.step l prev hf hik sp).trans ?_
    rw [pow_succ', Nat.add_comm _ 1]
    exact ((t.ready_u prev).tight l).reflCong.mul (ih (by omega))
theorem raw (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k) :
    l.Cong (i + 1) (l.rep D (i + 1) (f.raw s.ctrl (i + 1))) ((l.rep D 1 u) ^ (i + 1)) := by
  refine (t.fork l hr hf hik).trans ?_
  rw [pow_succ', Nat.add_comm i 1]
  exact ((t.ready_u hr).tight l).reflCong.mul (t.run l hr (by omega))
theorem power (l : Tangent p p.psi) {o : Sig n E (ZMod q)} (ho : Pulse s o) :
    Ready p D p.k o ∧ ∃ u a, Gap p V s.b u a ∧ Ready p D 1 u ∧
      l.Cong p.k (l.rep D p.k o) ((l.rep D 1 u) ^ p.k) := by
  refine ⟨t.ready ho.derived le_rfl (by omega), ?_⟩
  rcases ho with ⟨_, ⟨u, a, _, hr, hf⟩, rfl⟩
  refine ⟨u, a, hr.initial, t.ready_u hr, ?_⟩
  have e := Nat.sub_add_cancel p.k_pos
  simpa only [e] using t.raw l hr hf e.le
end Context
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Boost ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}
variable {o u a : Sig n E (ZMod q)}
theorem Deep.pow_k {x : Vec D n} {f : Plane → ℝ} (hx : Deep p x f) :
    Deep p (x ^ p.k) (fun P => p.k * f ((p.k : ℝ)⁻¹ • P)) := by
  obtain ⟨j, hj⟩ := p.k_pow
  intro a
  simp only [hj, Pi.pow_apply, Nat.cast_pow]
  exact ((hx a).pow j).mono fun _ => (mul_left_comm ..).le
private theorem high_unit (l : Tangent p p.psi) (hu : Ready p D 1 u) :
    High p ((l.rem D 1 u) ^ p.k) l.contact := by
  refine (hu.rem_high l).pow_k.high fun _ hp => ?_
  rw [cap_on (contact_strip_unit hp)]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.k_pos)
private theorem high_lower (l : Tangent p p.psi) (t : Context s D)
    (ha : Held V p.Kdown a) : High p (lift D a) l.contact := by
  refine (t.cell ha).high fun P hp => ?_
  have hz := contact_zone hp
  have h1 := zone_one p.k_pos hz
  refine le_trans ?_ (p.Kdown_lower (zone_pos p.k_pos hz)
    (le_trans (by linarith [p.g_pos]) hp.1.2.1))
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  calc p.B ^ 4 ≤ p.B ^ 10 := pow_le_pow_right₀ hB1 (by decide)
    _ ≤ p.B ^ 10 * P 0 := le_mul_of_one_le_right (by positivity) h1
variable [Fact q.Prime]
theorem pow_fix (p : Params q) (D : Depth q E) (u : Sig n E (ZMod q)) :
    (lift D u) ^ p.k = lift D u := by
  obtain ⟨j, hj⟩ := p.k_pow
  rw [← map_pow, hj]
  congr 1
  funext i e
  exact ZMod.pow_card_pow _
private theorem rem_pow :
    (l.rem D 1 u) ^ p.k = lift D u - (l.rep D 1 u) ^ p.k := by
  have hh (x y : Vec D n) : (x - y) ^ p.k = x ^ p.k - y ^ p.k := by
    obtain ⟨j, hj⟩ := p.k_pow
    rw [hj]
    funext i
    simp only [Pi.pow_apply, Pi.sub_apply]
    exact sub_pow_char_pow ..
  rw [rem, hh, pow_fix]
theorem Context.local_boost (t : Context s D) (l : Tangent p p.psi) (ho : Pulse s o) :
    Deep p (lift D (o - s.b)) (l.contact.indicator (goal p)) := by
  obtain ⟨ro, u, a, sp, ru, hc⟩ := t.power l ho
  have h :
      lift D (o - s.b) = (l.rep D p.k o - (l.rep D 1 u) ^ p.k) +
        (l.rem D p.k o - (l.rem D 1 u) ^ p.k - lift D a) := by
    rw [rem_pow, rem, ← sp.add_eq, map_sub, map_add]
    abel
  rw [h]
  apply Deep.add
  · refine (hc.err.sup Deep.bot).mono fun P => ?_
    by_cases hp : P ∈ l.contact
    · rw [Set.indicator_of_mem hp, ask_off (Set.notMem_empty _)]
      exact le_max_of_le_left (goal_bound hp)
    · rw [Set.indicator_of_notMem hp]
      exact le_max_right _ _
  · have hout : High p (l.rem D p.k o) l.contact :=
      (ro.rem_high l).restrict (contact_zone.trans zone_strip)
    refine ((hout.sub (high_unit l ru)).sub (high_lower l t sp.held_down)).mono fun P => ?_
    by_cases hp : P ∈ l.contact
    · rw [Set.indicator_of_mem hp, cap_on hp]
      exact goal_small hp
    · rw [Set.indicator_of_notMem hp]
      exact cap_nonneg
theorem Context.boost (t : Context s D) (ho : Pulse s o) (j : Fin n) :
    D.Has (D.ι ((o - s.b) j)) p.boostDep := by
  obtain ⟨S, hS⟩ := cover p
  refine Depth.cover_finset (fun l (_ : l ∈ S) => t.local_boost l ho j) fun P h => ?_
  have hp : P ∈ p.boostRegion := by
    by_contra hn
    rw [Params.boostDep, Set.indicator_of_notMem hn] at h
    exact lt_irrefl _ h
  obtain ⟨l, hl, hm⟩ := hS P hp
  refine ⟨l, hl, ?_⟩
  rw [Params.boostDep, Set.indicator_of_mem hp, Set.indicator_of_mem hm]
  simp only [goal, mul_assoc, le_refl]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Transfer ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
namespace Tangent
variable {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {D : Depth q E}
  {n : ℕ} {s : Setup p V n (ZMod q)}
private theorem cell_depth (hsup : D.Supports V) {U : Cell} {x : Sig n E (ZMod q)}
    (hx : Held V U x) : Deep p (lift D x) U.support :=
  fun j => (hsup (hx j)).mono fun P =>
    mul_le_of_le_one_left (U.support_nonneg P)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (le_trans (by norm_num) p.B_ge)))
private theorem context (hsup : D.Supports V) (hseed : s.Seeded D) : Context s D := by
  refine ⟨fun hx => cell_depth hsup hx, ?_⟩
  intro i h x hx hi hh
  have hband : Deep p (lift D x) (fun P => p.seedDep i P / p.c) :=
    fun j => (hseed hx hi hh j).mono fun _ => (mul_div_cancel₀ _ p.c_pos.ne').le
  refine ⟨hx.pos, hi, _, (cell_depth hsup hx.held).sup hband, ?_, ?_⟩
  · intro P
    apply le_max_of_le_left
    rw [mul_max_of_nonneg _ _ p.W_pos.le, mul_zero]
    exact max_le (p.Kcom.support_nonneg P) (p.Kcom_lower P)
  · intro P hp
    apply le_max_of_le_right
    rw [Params.seedDep, if_pos ⟨hp.1, hp.2⟩, mul_assoc, mul_div_cancel_left₀ _ p.c_pos.ne']
end Tangent
theorem depthTransfer : DepthTransfer := by
  intro q hq p E V n s D o ho hsup hseed
  exact (Tangent.context hsup hseed).boost ho
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Realization ===
section
noncomputable section
open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Primes Birth Filter
variable {K : Type} [Field K]
section
variable [NumberField K] (Q : DigitPrime K)
structure Realization (p : Params Q.q) (n : ℕ) where
  T : State
  f : Hom (Initial.start p n) T
  born : Born f (n / p.B ^ 120)
  setup : Setup p T.view n (𝓞 K × 𝓞 K)
  ctrl : setup.ctrl = Initial.ctrl ∘ f
  input : setup.Y = fun l ↦ Initial.input Q l ∘ f
  fork : Fork p n T.E (𝓞 K × 𝓞 K)
  final : fork.Final setup
  narrow : Narrow (fork.raw setup.ctrl p.k) (p.k * Real.log p.B ^ 4)
  narrow_fst : BranchNarrow fork.fst (p.k * Real.log p.B ^ 4)
  narrow_snd : BranchNarrow fork.snd (p.k * Real.log p.B ^ 4)
namespace Realization
variable {Q} {n : ℕ} {p : Params Q.q} (r : Realization Q p n)
def out : Sig n r.T.E (𝓞 K × 𝓞 K) :=
  r.fork.raw r.setup.ctrl p.k
lemma pulse : Pulse r.setup r.out :=
  ⟨_, r.final, rfl⟩
def o : Sig n r.T.E (𝓞 K) :=
  lead r.out
def star (D : Finset Plane) : View Plane r.T.E :=
  r.T.view ⊔ (Initial.extra D).comap r.f
lemma star_empty : r.star ∅ = r.T.view := by
  rw [star, Initial.extra_empty]
  change r.T.view ⊔ ⊥ = _
  rw [sup_bot_eq]
variable (D : Finset Plane)
lemma le_star : r.T.center ≤ (r.star D).center :=
  sup_le_sup le_sup_left le_rfl
def reduced : Setup p (r.star D) n (ZMod Q.q) :=
  r.setup.map (Q.res.comp (RingHom.fst _ _)) (r.le_star D)
lemma reduced_pulse : Pulse (r.reduced D) (sigMap Q.res r.o) := by
  have hp := Pulse.map (V' := r.star D)
    (Q.res.comp (RingHom.fst (𝓞 K) (𝓞 K))) (r.le_star D) r.pulse
  exact hp
lemma copy_b :
    View.copy !₂[-1, 1] (Function.swap (r.reduced D).b) = Initial.reveal.comap r.f := by
  have hb : Function.swap (r.reduced D).b =
      (Reflection.Mirror.permuted ∘ Prod.fst) ∘ r.f := by
    funext e l
    change Q.res (r.setup.Y ((r.setup.ctrl e).symm l) e).1 = _
    rw [r.ctrl, r.input]
    exact Initial.res_fst _ _ _
  rw [hb]
  rfl
variable {sa : ScaleParams} {s : Scale Q.q sa}
structure Priced (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (d : Digit s) : Prop where
  birth (D : Finset Plane) :
    H.center r.T.view + n * Initial.toll p D ≤
      J.center (r.star D) + n * (exponent / d.R)
  saturation (D : Finset Plane) {F : Profile} :
    ApertureProfile F → Saturation Q J exponent d F (r.star D) r.o
end Realization
theorem realize (hc : Construction) (hq : 10 ^ 6 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ d : Digit s,
      ∃ p : Params Q.q, Tuned Q p d ∧ ∀ n, Nonempty (Realization Q p n) := by
  obtain ⟨b, hb⟩ := hc K
  filter_upwards [exists_tuned Q sa hq b] with s hs d
  obtain ⟨p, hp, hpb⟩ := hs d
  refine ⟨p, hp, fun n ↦ ?_⟩
  have hn : Narrow (Initial.input (n := n) Q) (Real.log p.B) :=
    fun l e ↦ ⟨(Initial.width_fst Q l e).mono hp.input, (Initial.width_snd Q l e).mono hp.input⟩
  obtain ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩ :=
    hb p hpb (Initial.start p n) Initial.ctrl (Initial.input Q)
      (Initial.holds_ctrl p n) (Initial.held_input n Q p) hn
  exact ⟨⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩⟩
end
open Reflection.Mirror
namespace Initial
variable {q : ℕ} [Fact q.Prime] (p : Params q) (n : ℕ)
variable (J : ColdPrice (ZMod q))
open scoped Classical
private lemma copies {F : Type} [Field F] (P : ColdPrice F)
    {X : Type} [Finite X] (s : Finset Plane) :
    P.center (View.copies s (id : X → X)) = (Cell.hull s).width * Real.log (Nat.card X) := by
  rw [Price.center_copies, Cell.width_hull]
private lemma base_eq (H : ColdPrice K) :
    H.center (baseView q n p.Ssites p.Kinsites) = J.center (baseView q n p.Ssites p.Kinsites) := by
  change H.center ((View.copies _ id).prod (View.copies _ id)) =
    J.center ((View.copies _ id).prod (View.copies _ id))
  rw [Price.center_prod, Price.center_prod, copies, copies, copies, copies]
private lemma cost_extra (H : ColdPrice K) (D : Finset Plane) :
    J.center ((start p n).view ⊔ extra D) = H.center (start p n).view + n * toll p D := by
  have hx : Cell.hull (p.Kinsites ∪ D) = p.Kin ⊔ Cell.hull D := by
    simp [Params.Kin, Cell.hull_eq_sup, Finset.sup_union]
  have hn : Real.log (Nat.card (Fin n → ZMod q)) = n * Real.log q := by
    simp [Nat.card_eq_fintype_card, ZMod.card, Real.log_pow]
  rw [start_extra]
  unfold start
  rw [Price.center_prod, Price.center_prod, copies, copies, hn, hx, base_eq p n J H]
  unfold toll Params.Kin
  ring
private lemma cost_reveal (D : Finset Plane) :
    J.center ((start p n).view ⊔ extra D ⊔ reveal) - J.center ((start p n).view ⊔ extra D) =
    J.center (baseView q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted) -
      J.center (baseView q n p.Ssites p.Kinsites) := by
  rw [start_extra_reveal, start_extra, Price.center_prod, Price.center_prod,
    add_sub_add_right_eq_sub]
end Initial
namespace Realization
open Initial
variable [NumberField K] {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable (r : Realization Q p n)
variable (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
variable (D : Finset Plane)
private lemma birth :
    H.center r.T.view + n * Initial.toll p D ≤ J.center (r.star D) + n / p.B ^ 120 := by
  obtain ⟨_, hb⟩ := r.born.nominal
  have h := (hb.interval_more (extra D) J).1
  rw [cost_extra p n J H] at h
  unfold star
  linarith only [h, (hb.interval H).2]
private lemma reveal_lb :
    J.center (baseView Q.q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted) -
      J.center (baseView Q.q n p.Ssites p.Kinsites) - n / p.B ^ 120 ≤
    J.center (r.star D ⊔ View.copy !₂[-1, 1] (Function.swap (r.reduced D).b)) -
      J.center (r.star D) := by
  rw [← cost_reveal p n J D, r.copy_b]
  obtain ⟨b, hb⟩ := r.born.nominal
  have h₁ : b ≤ J.center (r.star D ⊔ reveal.comap r.f) -
      J.center ((start p n).view ⊔ extra D ⊔ reveal) := by
    rw [star, sup_assoc, sup_assoc]
    exact (hb.interval_more (extra D ⊔ reveal) J).1
  have h₂ : J.center (r.star D) - J.center ((start p n).view ⊔ extra D) ≤ b + n / p.B ^ 120 :=
    (hb.interval_more (extra D) J).2
  linarith only [h₁, h₂]
private lemma mirror_error (p : Params Q.q) (n : ℕ) (I : ℝ) :
    n * (Real.log Q.q * I - (p.B ^ 110)⁻¹) ≤
      n * (Real.log Q.q * (I - 5 / p.T)) - n / p.B ^ 120 := by
  have hb : 1 ≤ p.B := by linarith [p.B_ge]
  have hq := Real.log_le_sub_one_of_pos (by exact_mod_cast Q.q_pos : (0 : ℝ) < Q.q)
  have h : (Real.log Q.q * 5 + 1) / p.T ≤ (p.B ^ 110)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ p.T_pos (pow_pos p.B_pos _), one_mul,
      Params.T, show 120 = 10 + 110 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by linarith [p.q_bound]) (le_self_pow₀ hb (by decide)))
      (pow_nonneg p.B_pos.le _)
  calc
    _ ≤ n * (Real.log Q.q * I - (Real.log Q.q * 5 + 1) / p.T) := by gcongr
    _ = _ := by unfold Params.T; ring
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s}
theorem priced (hm : MirrorBound) (hs : PulseSaturation)
    (h : Tuned Q p d) :
    ∀ᶠ n in atTop, ∀ r : Realization Q p n, r.Priced H J d := by
  filter_upwards [hm J.toPrice p.mirrorData] with n hn r
  constructor
  · intro D
    apply (r.birth H J D).trans
    rw [div_eq_mul_inv]
    have h₁ : 1 ≤ p.B := by linarith [p.B_ge]
    have h₂ : (p.B ^ 120)⁻¹ ≤ p.B⁻¹ :=
      inv_anti₀ p.B_pos (le_self_pow₀ h₁ (by decide))
    gcongr
    exact h₂.trans h.accuracy
  · intro D F hf
    have hb : (r.reduced D).MirrorBudget J :=
      (mirror_error p n _).trans ((sub_le_sub hn le_rfl).trans (r.reveal_lb J D))
    have hsat := hs h.secant h.τ d.τ_le_one (r.reduced_pulse D) hb hf
    unfold Saturation
    exact le_trans (by gcongr; exact h.accuracy) hsat
end Realization
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Digits ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Primes
variable {K : Type} [Field K] [NumberField K]
section
variable (Q : DigitPrime K) (p : Params Q.q)
variable {sa : ScaleParams} (s : Scale Q.q sa) {n : ℕ}
namespace Initial
def lows (l : Fin n) : Low Q (Labels Q.q n) where
  x := full (input Q) l
  h := height Q
  cell := p.Kin
  S := s.L.div (by exact_mod_cast p.k_pos : (0 : ℝ) < p.k)
  s := 1 / s.b / p.k
  v := 10 * p.k
  h_nonneg := (height_pos Q).le
  width := width_snd Q l
  fundamental := s.regL.fundamental.div _
  s_pos := by have := s.b_pos; have := p.k_pos; positivity
  s_le := by
    intro f hf
    rw [Band.mem_carrier_div] at hf
    exact (div_le_iff₀' (by exact_mod_cast p.k_pos)).mpr (s.regL.subset hf).1
  v_pos := by have := p.k_pos; positivity
lemma lows_res (l : Fin n) (e : Labels Q.q n) :
    (lows Q p s l).res e = e.2 l :=
  res_snd Q l e
def destinations {q : ℕ} (p : Params q) : Finset Plane :=
  {(10 * p.k : ℝ) • axis}
lemma lows_view {E : Type} (V : View Plane E) (f : E → Labels Q.q n) :
    V.withLows (fun l ↦ (lows Q p s l).comap f) = V ⊔ (extra (destinations p)).comap f := by
  apply View.ext; intro r e e'
  simp only [View.rel_withLows, Low.dest_comap, Low.res_comap, Function.comp_apply, lows_res,
    View.rel_sup, View.rel_comap, extra, destinations, View.rel_copies, Finset.mem_singleton]
  exact and_congr_right fun _ ↦
    ⟨fun h hr ↦ funext fun l ↦ h l hr, fun h l hr ↦ congrFun (h hr) l⟩
variable {Q p s} {d : Digit s}
private lemma budget_bound (h : Tuned Q p d) (hl : d.low) (l : Fin n) :
    (lows Q p s l).budget ≤ s.m * (s.b : ℝ) ^ 10 := by
  have hb : (2 : ℝ) ≤ s.b := by exact_mod_cast s.b_ge
  have h₁ : 1 + height Q ≤ (s.b : ℝ) ^ 2 := by nlinarith [h.input_le]
  refine (lows Q p s l).budget_le.trans ?_
  change (1 + height Q) / (1 / s.b / p.k) * 2 ≤ _
  rw [h.k_low hl, div_div_eq_mul_div, div_div_eq_mul_div, div_one]
  calc
    _ ≤ (s.b : ℝ) ^ 2 * s.m * s.b * s.b := by gcongr
    _ = s.m * (s.b : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr <;> linarith
variable (n)
lemma lowsOK (h : Tuned Q p d) (hl : d.low) :
    LowOK (start p n).view n (lows Q p s)
      (s.m * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ exponent) := by
  have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have bound (i : ℕ) (hi : i ≤ exponent) : (s.m : ℝ) ^ i ≤ (s.m : ℝ) ^ exponent :=
    pow_le_pow_right₀ (by linarith) hi
  constructor
  · exact fun l ↦ (held_input n Q p l).map Prod.snd
  · simpa [nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ budget_bound h hl l
  · rw [Fintype.card_fin]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))
  · intro _
    change 10 * (p.k : ℝ) ≤ _
    rw [h.k_low hl]
    refine le_trans ?_ (bound 5 (by decide))
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact (by norm_num : (10 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hm _)
  · intro _
    change (1 / s.b / (p.k : ℝ))⁻¹ ≤ _
    rw [h.k_low hl, div_div, one_div, inv_inv]
    refine le_trans ?_ (bound 2 (by decide))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.b_le_m) (Nat.cast_nonneg _)
  · intro l
    refine le_trans ?_ (bound 100 (by decide))
    simp only [lows, Band.card_div]
    exact_mod_cast s.regL.card_le
end Initial
namespace Realization
open NumberField
variable {Q p} (r : Realization Q p n)
def lows (l : Fin n) : Low Q r.T.E :=
  (Initial.lows Q p s l).comap r.f
lemma lows_view :
    r.T.view.withLows (r.lows s) = r.star (Initial.destinations p) :=
  Initial.lows_view Q p s r.T.view r.f
lemma lows_charge :
    charge (r.lows s) = n * Initial.toll p (Initial.destinations p) := by
  have per (l : Fin n) : (r.lows s l).charge = Initial.toll p (Initial.destinations p) :=
    (r.lows s l).charge_eq
  simp only [charge, per, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
lemma lows_copy (l : Fin n) :
    (r.lows s l).x = full r.setup.Y l := by
  rw [r.input]
  rfl
lemma lows_residual (l : Fin n) (e : r.T.E) :
    Q.repOne ((r.lows s l).res e) = full r.setup.Y l e - Q.α * lead r.setup.Y l e := by
  rw [r.input]
  exact (Initial.residual Q l _).symm
variable {s}
def z (d : Digit s) : Sig n r.T.E (𝓞 K) :=
  fun l e ↦ Q.quotPow d.j 1 p.k * full r.out l e
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {d : Digit s} {F : Profile}
theorem fullDigit (lowProp : LowPropagation) (h : Tuned Q p d)
    (hl : d.low) (hf : ApertureProfile F) (hp : r.Priced H J d) :
    FullDigit Q H J exponent d F r.T.view (r.lows s) r.o (r.z d) where
  low := by
    refine (Initial.lowsOK n h hl).pull (f := r.f) ?_
    exact fun _ _ _ hx ↦ (r.f.map hx).1
  height l e := by
    rw [if_pos hl]
    exact h.low_width hl (r.narrow l e).2
  tag t ht l P _ hs := by
    refine lowProp.tag r.pulse (h.k_low hl) (h.B_low hl).ge (r.lows_copy s)
      (fun _ ↦ rfl) ?_ t ht _ l (Momentum.of P) ?_
    · intro _ f hf'
      exact (Band.mem_carrier_div _ (by exact_mod_cast p.k_pos)).mpr (by rw [mul_comm]; exact hf')
    · simp [EuclideanSpace.inner_single_left, hs]
  birth := by rw [r.lows_charge, r.lows_view]; exact hp.birth _
  peel l := by
    have hq : Q.quotPow d.j 1 p.k * Q.α ^ p.k = Q.β d.j :=
      Q.quotPow_mul (by rw [one_mul, h.k_low hl]; exact d.ge)
    exact (lowProp.peel r.pulse (lows := r.lows s)
      (fun _ ↦ rfl) (fun i ↦ ⟨_, r.lows_residual s i⟩) hq s.N l).weaken hf.le
  standalone := by rw [r.lows_view]; exact hp.saturation _ hf
end Realization
end
namespace Realization
variable {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
theorem rawSeed (r : Realization Q p n) (h : Tuned Q p d)
    (hl : ¬ d.low) (hf : ApertureProfile F) (hp : r.Priced H J d) :
    IsRawSeed Q H J exponent d F r.T.view r.o where
  birth := by
    simpa only [star_empty, Initial.toll_empty, mul_zero, add_zero] using hp.birth ∅
  standalone := by simpa only [star_empty] using hp.saturation ∅ hf
  height l e := (r.narrow l e).1.mono (h.raw_width hl)
  bank :=
    r.final.seed r.narrow_fst r.narrow_snd (h.raw_bank_width hl) (h.k_high hl) h.raw_size
end Realization
open Reflection.Mirror
theorem digits (hm : MirrorBound) (hc : Construction)
    (lowProp : LowPropagation) (hs : PulseSaturation)
    (Q : DigitPrime K) (hq : 10 ^ 6 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    CanLowDigit Q sa H J ∧ CanRawSeed Q sa H J := by
  constructor
  · refine ⟨exponent, ?_⟩
    filter_upwards [realize Q hc hq sa] with s h₀ d F hl hf
    obtain ⟨p, h, hp⟩ := h₀ d
    filter_upwards [Realization.priced H J hm hs h] with n hn
    obtain ⟨r⟩ := hp n
    exact ⟨r.T.E, inferInstance, inferInstance, Fin n, inferInstance, _, _, _, _,
      r.fullDigit lowProp h hl hf (hn r)⟩
  · refine ⟨exponent, ?_⟩
    filter_upwards [realize Q hc hq sa] with s h₀ d hl F hf
    obtain ⟨p, h, hp⟩ := h₀ d
    filter_upwards [Realization.priced H J hm hs h] with n hn
    obtain ⟨r⟩ := hp n
    exact ⟨r.T.E, inferInstance, inferInstance, _, _, r.rawSeed h hl hf (hn r)⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Pages ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
abbrev Pages (S : Finset Plane) := Plane ⊕ {x : Plane // x ∉ S}
def page1 (S : Finset Plane) (x : Plane) : Pages S := .inl x
def page2 (S : Finset Plane) (x : Plane) : Pages S :=
  if h : x ∈ S then .inl x else .inr ⟨x, h⟩
def foldPages {S : Finset Plane} : Pages S → Plane := Sum.elim id Subtype.val
variable {S : Finset Plane} {x : Plane}
lemma page_eq (hx : x ∈ S) : page1 S x = page2 S x := by simp [page1, page2, hx]
lemma page2_of_notMem (hx : x ∉ S) : page2 S x = .inr ⟨x, hx⟩ := by simp [page2, hx]
@[simp] lemma fold_page1 : foldPages (page1 S x) = x := rfl
@[simp] lemma fold_page2 : foldPages (page2 S x) = x := by
  unfold page2; split <;> rfl
def tip : Plane := !₂[0,1]
@[simp] lemma tip_zero : tip 0 = 0 := by simp [tip]
@[simp] lemma tip_one : tip 1 = 1 := by simp [tip]
@[simp] lemma norm_tip : ‖tip‖ = 1 := by
  simp [tip, EuclideanSpace.norm_eq, Fin.sum_univ_two]
structure Controls (S : Finset Plane) : Prop where
  origin : 0 ∈ S
  lower : ∀ x ∈ S, x 1 ≤ 0
  nontrivial : (S : Set Plane).Nontrivial
lemma Controls.tip_notMem (h : Controls S) : tip ∉ S := by
  intro ht; have := h.lower _ ht; norm_num at this
def wid {K X : Type} [Field K] (p : TensorPrice.Price K X) (A : Finset X) :=
  p.width (fun i : A => i.val)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Strip ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel CAT
open AffineMap Set Filter Topology
open scoped unitInterval
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
section Propagate
variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace X] [Space X]
private lemma map_line {f : E → X} (hf : Isometry f) (x y : E) (t : I) :
    f (lineMap x y (t : ℝ)) = chord (f x) (f y) t := by
  apply eq_chord
  · rw [hf.dist_eq, hf.dist_eq, dist_lineMap_left, Real.norm_of_nonneg t.2.1]
  · rw [hf.dist_eq, hf.dist_eq, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
private lemma propagate {f : E → X} (hf : Isometry f)
    {A : Set E} {z : X} {v x₀ : E} (hx₀ : A ∈ 𝓝 x₀)
    (hle : ∀ x ∈ A, dist z (f x) ≤ dist v x) (h₀ : dist z (f x₀) = dist v x₀) :
    ∀ x ∈ A, dist z (f x) = dist v x := by
  intro x hx
  have hex : ∃ y ∈ A, ∃ t ∈ Ioo (0 : ℝ) 1, lineMap y x t = x₀ := by
    have he : ∀ᶠ r in 𝓝 (1 : ℝ), lineMap x x₀ r ∈ A :=
      lineMap_continuous.continuousAt (by simpa)
    obtain ⟨r, hr, hy⟩ := he.exists_gt
    have hp : 0 < r := zero_lt_one.trans hr
    refine ⟨_, hy, 1 - r⁻¹, ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hr), by simp [hp]⟩, ?_⟩
    rw [lineMap_apply_one_sub, lineMap_lineMap_right, inv_mul_cancel₀ hp.ne', lineMap_apply_one]
  obtain ⟨y, hy, t, ht, rfl⟩ := hex
  have h := cn (f y) (f x) ⟨t, ht.1.le, ht.2.le⟩ z
  rw [← map_line hf, h₀, hf.dist_eq] at h
  have iden : dist v (lineMap y x t) ^ 2 =
      (1 - t) * dist v y ^ 2 + t * dist v x ^ 2 - (1 - t) * t * dist y x ^ 2 := by
    rw [lineMap_apply_module]
    simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  refine le_antisymm (hle _ hx) (le_of_sq_le_sq ?_ dist_nonneg)
  apply le_of_mul_le_mul_left _ ht.1
  linear_combination h - iden + mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg (hle _ hy) 2) (sub_nonneg.mpr ht.2.le)
end Propagate
def reflY : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := !₂[x 0, -x 1]
  invFun x := !₂[x 0, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    change ‖!₂[x 0, -x 1]‖ = _
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
@[simp] lemma reflY_zero (x : Plane) : reflY x 0 = x 0 := rfl
@[simp] lemma reflY_one (x : Plane) : reflY x 1 = -x 1 := rfl
@[simp] lemma reflY_symm : reflY.symm = reflY := rfl
@[simp] lemma reflY_reflY (x : Plane) : reflY (reflY x) = x := reflY.left_inv _
lemma reflY_eq {x : Plane} (hx : x 1 = 0) : reflY x = x := by ext i; fin_cases i <;> simp [hx]
def vertical (a b : ℝ) : Set Plane := {x | x 0 ∈ Icc a b}
lemma convex_vertical (a b : ℝ) : Convex ℝ (vertical a b) :=
  (convex_Icc a b).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
section Strip
variable {X : Type} [MetricSpace X] [Space X] {f g : Plane → X}
  {a b : ℝ}
theorem strip_chart (hf : Isometry f) (hg : Isometry g)
    (ha : a < 0) (hb : 0 < b)
    (e₁ : f !₂[a, 0] = g !₂[a, 0]) (e₂ : f !₂[b, 0] = g !₂[b, 0])
    (htip : dist (f tip) (g tip) = 2) :
    ∃ chart : Plane → X,
      (∀ x ∈ vertical a b, ∀ y ∈ vertical a b, dist (chart x) (chart y) = dist x y) ∧
      (∀ x ∈ vertical a b, 0 ≤ x 1 → chart x = f x) ∧
      (∀ x ∈ vertical a b, x 1 ≤ 0 → chart x = g (reflY x)) := by
  let g' := g ∘ reflY
  have hg' : Isometry g' := hg.comp reflY.isometry
  have agree (x : Plane) (hx : x ∈ vertical a b) (h : x 1 = 0) : f x = g' x := by
    simp only [g', Function.comp, reflY_eq h]
    change x 0 ∈ Icc a b at hx
    rw [← segment_eq_Icc (ha.trans hb).le, segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, heq⟩ := hx
    have he : x = lineMap !₂[a, 0] !₂[b, 0] t := by
      rw [lineMap_apply_module] at heq ⊢
      ext i; fin_cases i
      · simpa using heq.symm
      · simp [h]
    rw [he, map_line hf _ _ ⟨t, ht⟩, map_line hg _ _ ⟨t, ht⟩, e₁, e₂]
  let A := vertical a b ∩ {x | 0 ≤ x 1}
  let B := vertical a b ∩ {x | x 1 ≤ 0}
  have short (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ B) :
      dist (f x) (g' y) ≤ dist x y := by
    have hc : ContinuousOn (fun t : ℝ => lineMap x y t 1) (Icc 0 1) := by
      simp only [lineMap_apply_module]
      fun_prop
    obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' zero_le_one hc (a := 0) (b := 1)
      (show 0 ∈ Icc _ _ from ⟨by simpa using hy.2, by simpa using hx.2⟩)
    apply (dist_triangle _ (f (lineMap x y t)) _).trans
    rw [hf.dist_eq, agree _ ((convex_vertical _ _).lineMap_mem hx.1 hy.1 ht) hz, hg'.dist_eq,
      dist_left_lineMap, dist_lineMap_right, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact le_of_eq (by ring)
  have coord (i : Fin 2) : Continuous (fun x : Plane => x i) := by fun_prop
  have hA : A ∈ 𝓝 tip := inter_mem
    ((coord 0).continuousAt (Icc_mem_nhds (by simpa) (by simpa)))
    ((coord 1).continuousAt (Ici_mem_nhds (by simp)))
  have hB : B ∈ 𝓝 (reflY tip) := inter_mem
    ((coord 0).continuousAt (Icc_mem_nhds (by simpa) (by simpa)))
    ((coord 1).continuousAt (Iic_mem_nhds (by simp)))
  have cross₁ : ∀ y ∈ B, dist (f tip) (g' y) = dist tip y := by
    refine propagate hg' hB (short _ (mem_of_mem_nhds hA)) ?_
    have neg : reflY tip = -tip := by ext i; fin_cases i <;> simp
    simp only [g', Function.comp, reflY_reflY, htip]
    rw [neg, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul]
    simp
  have cross (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ B) :
      dist (f x) (g' y) = dist x y := by
    rw [dist_comm, dist_comm x y]
    exact propagate hf hA (fun x hx => by rw [dist_comm, dist_comm y]; exact short x hx y hy)
      (by rw [dist_comm, dist_comm y]; exact cross₁ y hy) x hx
  refine ⟨fun x => if 0 ≤ x 1 then f x else g' x, ?_, fun _ _ h => if_pos h, ?_⟩
  · intro x hx y hy
    dsimp only
    split_ifs with hx' hy' hy'
    · exact hf.dist_eq _ _
    · exact cross x ⟨hx, hx'⟩ y ⟨hy, le_of_not_ge hy'⟩
    · rw [dist_comm, cross y ⟨hy, hy'⟩ x ⟨hx, le_of_not_ge hx'⟩, dist_comm]
    · exact hg'.dist_eq _ _
  · intro x hx h
    dsimp only
    split
    · exact agree x hx (le_antisymm h ‹_›)
    · rfl
end Strip
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Accounting ===
section
noncomputable section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
variable {q : ℕ} (p : Params q)
private lemma continuous_major : Continuous (major p) := by
  unfold major wall
  fun_prop
private lemma major_smul (r : ℝ) (hr : 0 < r) (P : Plane) :
    major p (r • P) = r * major p P := by
  simp only [major, wall, PiLp.smul_apply, smul_eq_mul,
    mul_max_of_nonneg _ _ hr.le, mul_sub, mul_zero]
  rw [mul_left_comm (-p.W), mul_left_comm (2 * p.c)]
private def cone : Set Plane := {P | 0 < P 0} ∩ {P | P 0 < P 1}
private def mirrorTerm := cone.indicator (fun P => P 1 - P 0)
private def vert : Set Plane := {P | |P 0| ≤ 2 / p.W}
private def diag : Set Plane := {P | |P 0 - P 1| ≤ 2 * p.c}
private lemma strip_est {P : Plane} (hP : ‖P‖ = 1) :
    major p P ≤ mirrorTerm P + ((vert p).indicator (fun _ => 2) P +
      (diag p).indicator (fun _ => 2 * p.c) P) := by
  have hs := abs_le.mp ((P.norm_apply_le 0).trans_eq hP)
  have hr := abs_le.mp ((P.norm_apply_le 1).trans_eq hP)
  have hm : 0 ≤ mirrorTerm P :=
    Set.indicator_nonneg (fun _ h => sub_nonneg.mpr h.2.le) _
  have hm' (h : 0 < P 0) : P 1 - P 0 ≤ mirrorTerm P := by
    rcases le_or_gt (P 1) (P 0) with e | e
    · exact le_trans (sub_nonpos.mpr e) hm
    · rw [mirrorTerm, Set.indicator_of_mem (show P ∈ cone from ⟨h, e⟩)]
  have hc : 0 ≤ 2 * p.c := by have := p.c_pos; positivity
  have hv : 0 ≤ (vert p).indicator (fun _ => (2 : ℝ)) P :=
    Set.indicator_nonneg (fun _ _ => by norm_num) _
  have hd : 0 ≤ (diag p).indicator (fun _ => 2 * p.c) P :=
    Set.indicator_nonneg (fun _ _ => hc) _
  refine max_le ?_ (max_le ?_ (add_nonneg hm (add_nonneg hv hd)))
  ·
    rcases le_or_gt (P 1 - P 0 - wall p P) (mirrorTerm P) with h | h
    · exact h.trans (le_add_of_nonneg_right (add_nonneg hv hd))
    have hw := wall_nonneg p (P := P)
    have hx : P ∈ vert p := by
      have hn : P 0 ≤ 0 := le_of_not_gt fun he =>
        h.not_ge ((sub_le_self _ hw).trans (hm' he))
      rw [vert, Set.mem_ofPred, abs_of_nonpos hn, le_div_iff₀ p.W_pos]
      have : -p.W * P 0 ≤ wall p P := le_max_left _ _
      linarith only [this, h, hm, hr.2, hs.1]
    rw [Set.indicator_of_mem hx]
    linarith only [hm, hr.2, hs.1, hw, hd]
  ·
    rcases le_or_gt (2 * p.c * P 0 - max (P 0 - P 1) 0) (mirrorTerm P) with h | h
    · exact h.trans (le_add_of_nonneg_right (add_nonneg hv hd))
    have hn := le_max_right (P 0 - P 1) 0
    have hb := mul_le_of_le_one_right hc hs.2
    have hx : P ∈ diag p := by
      have hs0 : 0 < P 0 := pos_of_mul_pos_right (by linarith only [h, hm, hn]) hc
      rw [diag, Set.mem_ofPred]
      exact abs_le.mpr ⟨by linarith only [h, hb, hn, hm' hs0],
        by linarith only [h, hb, hm, le_max_left (P 0 - P 1) 0]⟩
    rw [Set.indicator_of_mem hx]
    linarith only [hm, hb, hn, hv]
private lemma major_est :
    (∫ P, major p P ∂angular) ≤ coneIntegral + (16 / p.W + 16 * p.c ^ 2) := by
  have mv : MeasurableSet (vert p) := measurableSet_le (by fun_prop) measurable_const
  have md : MeasurableSet (diag p) := measurableSet_le (by fun_prop) measurable_const
  have mc : MeasurableSet cone := (measurableSet_lt measurable_const (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))
  have im : Integrable mirrorTerm angular :=
    (Continuous.integrable_angular (by fun_prop)).indicator mc
  have iv := (integrable_const (μ := angular) (2 : ℝ)).indicator mv
  have idg := (integrable_const (μ := angular) (2 * p.c)).indicator md
  refine (integral_mono_ae (continuous_major p).integrable_angular
    (im.add (iv.add idg)) (ae_norm_angular.mono fun _ h => strip_est p h)).trans ?_
  rw [integral_add' im (iv.add idg), integral_add' iv idg, mirrorTerm,
    integral_indicator mc, integral_indicator mv, integral_indicator md,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · have hw := p.W_pos
    have : angular.real (vert p) ≤ 4 * (2 / p.W) := by
      simpa [vert] using angular_real_strip_le (v := axis) (by simp)
        (a := 2 / p.W) (by positivity)
    rw [div_eq_mul_inv] at this ⊢
    linarith only [this]
  · have hc : 0 ≤ 2 * p.c := by have := p.c_pos; positivity
    have : angular.real (diag p) ≤ 4 * (2 * p.c) := by
      let v : Plane := !₂[1, -1]
      have hv : 1 ≤ ‖v‖ := by simpa [v] using v.norm_apply_le 0
      simpa [diag, plane_inner, v, sub_eq_add_neg] using angular_real_strip_le hv hc
    linarith only [mul_le_mul_of_nonneg_right this hc]
lemma measurable_yWall : Measurable (yWall p) := by
  unfold yWall
  fun_prop
private lemma measurable_reclaim : Measurable (reclaim p) := by
  apply Continuous.measurable
  unfold reclaim baseline
  have := continuous_taper p 0
  fun_prop
private lemma continuous_rho : Continuous (rho p) := by
  unfold rho
  fun_prop
private lemma measurable_target : MeasurableSet (target p) :=
  ((continuous_rho p).measurable measurableSet_Icc).inter measurableSet_aperture
lemma measurable_depth : Measurable (depth p) :=
  .add (.add (by unfold wall; fun_prop) (measurable_reclaim p))
    (.indicator (by fun_prop) (measurable_target p))
open Reflection.Mirror in
private lemma cancellation :
    (∫ P in shell p, reclaim p P ∂radial) = ∫ P, bill p P ∂radial := by
  have h := kpos p
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun P hn =>
    by_contradiction fun ne => hn (reclaim_support p ne)),
    ← integral_rescale_radial (bill p) h, ← integral_comp_radial
      (fun x => p.k * bill p ((p.k : ℝ)⁻¹ • x)) reflY]
  refine integral_congr_ae (.of_forall fun P => ?_)
  simp only [bill, seed, yWall, PiLp.smul_apply, reflY_zero, reflY_one, smul_eq_mul,
    mul_max_of_nonneg _ _ h.le, mul_sub, mul_add, mul_zero, mul_inv_cancel_left₀ h.ne']
  rw [mul_left_comm (p.k : ℝ) (-p.T), mul_inv_cancel_left₀ h.ne',
    reclaim, baseline, div_eq_inv_mul, mul_comm p.c (p.k : ℝ), mul_assoc,
    neg_mul, sub_neg_eq_add, add_comm (-(p.T * _))]
  simp only [sub_eq_add_neg]
private def slope : ℝ :=
  beta p * (Real.log (q - 2 * p.eta) - Real.log (1 + 2 * p.eta))
private lemma rho_zero {P : Plane} (h : rho p P ≤ 0) : P = 0 :=
  by_contradiction fun ne => (rho_pos p ne).not_ge h
private lemma gain_integral :
    IntegrableOn (gain p) (shell p) radial ∧
    (∫ P in shell p, gain p P ∂radial) = p.c * p.sigma * (apertureMass * slope p) := by
  have ma := measurableSet_aperture
  let f := aperture.indicator (fun P => p.c * p.sigma * beta p * P 0)
  have gain_eq : gain p = (rho p ⁻¹' band p).indicator f :=
    (Set.indicator_indicator ..).symm
  have mf : Measurable f := .indicator (by fun_prop) ma
  have ii : Integrable f angular :=
    (Continuous.integrable_angular (by fun_prop)).indicator ma
  have hh (r : ℝ) (hr : 0 < r) (P : Plane) : f (r • P) = r * f P := by
    classical
    have hap : r • P ∈ aperture ↔ P ∈ aperture := by
      simp only [aperture, Set.mem_ofPred, PiLp.smul_apply, smul_eq_mul]
      rw [mul_pos_iff_of_pos_left hr, mul_left_comm 2, mul_left_comm 3,
        mul_le_mul_iff_right₀ hr, mul_le_mul_iff_right₀ hr]
    simp [f, Set.indicator_apply, hap, mul_ite, mul_left_comm r]
  have hz (P : Plane) (h : rho p P ≤ 0) : f P = 0 := by
    rw [rho_zero p h]
    exact Set.indicator_of_notMem (fun h => (lt_irrefl 0) h.1) _
  have ms : MeasurableSet (rho p ⁻¹' band p) := (continuous_rho p).measurable measurableSet_Icc
  obtain ⟨hi, he⟩ := shell_integral_of_integrable (by linarith [p.eta_pos]) (endpoints p)
    (continuous_rho p).measurable mf ii (fun r hr => rho_smul p r hr.le) hh hz
  rw [gain_eq]
  constructor
  · exact ((integrable_indicator_iff ms).mpr hi).integrableOn
  · rw [setIntegral_indicator ms, shell, Set.inter_eq_right.mpr
      (Set.preimage_mono (band_subset p)), band, he]
    unfold f slope apertureMass
    rw [integral_indicator ma, integral_const_mul]
    ring
def charge : ℝ := ∫ P, bill p P ∂radial
def finish : ℝ := ∫ P in shell p, deficit p P ∂radial
private lemma account :
    finish p ≤ Real.log q * (coneIntegral + (16 / p.W + 16 * p.c ^ 2)) -
      (charge p + p.c * p.sigma * (apertureMass * slope p)) := by
  have hz (P : Plane) (h : rho p P ≤ 0) : major p P = 0 := by
    rw [rho_zero p h]
    simp [major, wall]
  obtain ⟨im, hm⟩ := shell_integral zero_lt_one (qone p)
    (continuous_rho p) (continuous_major p) (fun r hr => rho_smul p r hr.le) (major_smul p) hz
  change Integrable (major p) (radial.restrict (shell p)) at im
  obtain ⟨ig, hg⟩ := gain_integral p
  have ir : Integrable (reclaim p) (radial.restrict (shell p)) :=
    im.mono_nonneg (measurable_reclaim p).aestronglyMeasurable
      (.of_forall fun _ => reclaim_nonneg p)
      (.of_forall fun _ => (le_add_of_nonneg_right (gain_nonneg p)).trans (reclaim_gain_le p))
  refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    (im.sub (ir.add ig)) (.of_forall (deficit_le p))).trans ?_
  rw [integral_sub' im (ir.add ig), integral_add' ir ig, cancellation p, hg, shell, hm,
    Real.log_one, sub_zero]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (major_est p) (Real.log_nonneg (qone p))) le_rfl
private lemma slope_est (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B) :
    Real.log q - slope p ≤ p.B⁻¹ / 4 := by
  have e := endpoints p
  have he := p.eta_pos
  have hp : 0 < (q : ℝ) - 2 * p.eta := by linarith
  have h₁ : Real.log q - Real.log (q - 2 * p.eta) ≤ 2 * p.eta := by
    have hq : 0 < (q : ℝ) := by linarith
    rw [← Real.log_div hq.ne' hp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith
  have h₂ : Real.log (1 + 2 * p.eta) ≤ 2 * p.eta := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * p.eta by positivity)
  calc
    _ = 3 * q * p.eta * Real.log q + beta p *
        (Real.log q - Real.log (q - 2 * p.eta) + Real.log (1 + 2 * p.eta)) := by
      unfold slope beta; ring
    _ ≤ 3 * q * p.eta * Real.log q + 1 * (4 * p.eta) := add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (by linarith) (beta_nonneg p)).trans
        (mul_le_mul_of_nonneg_right (beta_le p) (by positivity)))
    _ ≤ _ := by
      have hq : (2 : ℝ) ≤ q := qtwo p
      have hlog : Real.log q ≤ q := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < q by positivity)]
      have hBpos := p.B_pos
      have h1 : 3 * (q : ℝ) * p.eta * Real.log q ≤ 3 * (q : ℝ) * p.eta * q :=
        mul_le_mul_of_nonneg_left hlog (by have := p.eta_pos; positivity)
      refine (add_le_add h1 le_rfl).trans ?_
      rw [Params.eta, show p.B⁻¹ / 4 = (p.B / 4) * (p.B ^ 2)⁻¹ by field_simp,
        show 3 * (q : ℝ) * (p.B ^ 2)⁻¹ * q + 1 * (4 * (p.B ^ 2)⁻¹) =
          (3 * (q : ℝ) ^ 2 + 4) * (p.B ^ 2)⁻¹ by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
private lemma strip_cost :
    Real.log q * (16 / p.W + 16 * p.c ^ 2) + (p.B ^ 110)⁻¹ ≤
      p.c * p.sigma * (p.B⁻¹ / 4) := by
  have hB1 : 1 ≤ p.B := le_trans (by norm_num) p.B_ge
  have hBpos := p.B_pos
  have hq : (1 : ℝ) ≤ q := qone p
  have hlog : Real.log q ≤ p.B := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hq), p.q_bound]
  have hW : 16 / p.W ≤ 16 * (p.B ^ 120)⁻¹ := by
    rw [Params.W, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hBpos 120) (pow_le_pow_right₀ hB1 (by omega))) (by norm_num)
  have hc2 : 16 * p.c ^ 2 = 16 * (p.B ^ 120)⁻¹ := by
    rw [Params.c, inv_pow, ← pow_mul]
  have h1 : Real.log q * (16 / p.W + 16 * p.c ^ 2) ≤ 32 * (p.B ^ 110)⁻¹ := by
    have hB10 : p.B ≤ p.B ^ 10 := le_self_pow₀ hB1 (by decide)
    calc
      Real.log q * (16 / p.W + 16 * p.c ^ 2)
          ≤ p.B * (16 * (p.B ^ 120)⁻¹ + 16 * (p.B ^ 120)⁻¹) := by
        have hpos : 0 ≤ 16 / p.W + 16 * p.c ^ 2 := by
          have := p.W_pos; have := p.c_pos; positivity
        exact (mul_le_mul_of_nonneg_right hlog hpos).trans
          (mul_le_mul_of_nonneg_left (by linarith) hBpos.le)
      _ ≤ p.B ^ 10 * (32 * (p.B ^ 120)⁻¹) := by
        rw [show 16 * (p.B ^ 120)⁻¹ + 16 * (p.B ^ 120)⁻¹ = 32 * (p.B ^ 120)⁻¹ by ring]
        gcongr
      _ = 32 * (p.B ^ 110)⁻¹ := by
        rw [show (120 : ℕ) = 10 + 110 from rfl, pow_add, mul_inv]
        field_simp
  calc
    Real.log q * (16 / p.W + 16 * p.c ^ 2) + (p.B ^ 110)⁻¹
        ≤ 33 * (p.B ^ 110)⁻¹ := by linarith
    _ ≤ (p.B ^ 106)⁻¹ / 4 := by
      rw [div_eq_mul_inv, show (110 : ℕ) = 4 + 106 from rfl, pow_add, mul_inv,
        ← mul_assoc, mul_comm (p.B ^ 106)⁻¹ 4⁻¹]
      gcongr
      rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hBpos 4)]
      have : (132 : ℝ) ≤ p.B ^ 4 :=
        (by linarith [p.B_ge] : (132 : ℝ) ≤ p.B).trans (le_self_pow₀ hB1 (by decide))
      linarith
    _ = p.c * p.sigma * (p.B⁻¹ / 4) := by
      rw [Params.c, Params.sigma]
      field_simp
private def linearGain := apertureMass * Real.log q - p.B⁻¹ / 2
private lemma offset (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B) :
    charge p + (p.c * (1 + p.sigma) - p.c) * linearGain p + finish p ≤
      Real.log q * coneIntegral - (p.B ^ 110)⁻¹ := by
  have h : apertureMass * (Real.log q - slope p) ≤ p.B⁻¹ / 4 :=
    (mul_le_mul_of_nonneg_left (slope_est p hB) apertureMass_pos.le).trans
      (mul_le_of_le_one_left (by have := p.B_pos; positivity) apertureMass_le_one)
  unfold linearGain
  linear_combination account p + strip_cost p +
    mul_le_mul_of_nonneg_left h (mul_pos p.c_pos p.sigma_pos).le
private lemma output {τ : ℝ} (ht : τ ≤ 1) :
    τ * apertureMass * Real.log q - p.B⁻¹ ≤ (τ - p.c) * linearGain p := by
  have h : p.c * apertureMass * Real.log q ≤ p.B⁻¹ / 2 := by
    have hB1 : 1 ≤ p.B := le_trans (by norm_num) p.B_ge
    have hBpos := p.B_pos
    have hq : (1 : ℝ) ≤ q := qone p
    have hlog0 : 0 ≤ Real.log q := Real.log_nonneg hq
    have hlog : Real.log q ≤ p.B := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hq), p.q_bound]
    calc
      p.c * apertureMass * Real.log q ≤ p.c * 1 * p.B :=
        mul_le_mul (mul_le_mul_of_nonneg_left apertureMass_le_one p.c_pos.le)
          hlog hlog0 (by have := p.c_pos; positivity)
      _ = (p.B ^ 59)⁻¹ := by
        rw [Params.c, mul_one, show (60 : ℕ) = 59 + 1 from rfl, pow_succ, mul_inv]
        field_simp
      _ ≤ p.B⁻¹ / 2 := by
        rw [div_eq_mul_inv, ← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        have h2 : (2 : ℝ) ≤ p.B ^ 58 :=
          (by linarith [p.B_ge] : (2 : ℝ) ≤ p.B).trans (le_self_pow₀ hB1 (by decide))
        calc p.B * 2 ≤ p.B * p.B ^ 58 := by gcongr
          _ = p.B ^ 59 := by ring
  unfold linearGain
  have := p.B_pos
  linear_combination h +
    mul_le_mul_of_nonneg_right (le_trans (sub_le_self τ p.c_pos.le) ht)
      (show 0 ≤ p.B⁻¹ / 2 by positivity)
private lemma extrapolate {E : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Ioi 0) E)
    {a b t k m : ℝ} (ha : 0 < a) (hab : a < b) (hbt : b < t)
    (hu : E a ≤ k) (hl : k + (b - a) * m ≤ E b) :
    k + (t - a) * m ≤ E t := by
  have h : m ≤ (E b - E a) / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  have h' := (le_div_iff₀ (sub_pos.mpr hbt)).mp (h.trans
    (hc.slope_mono_adjacent ha ((ha.trans hab).trans hbt) hab hbt))
  linarith
lemma price_secant (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B)
    {τ : ℝ} (ht : p.B⁻¹ ≤ τ) (ht' : τ ≤ 1)
    {E : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Ioi 0) E)
    {n : ℕ} {read : ℝ}
    (hu : E p.c ≤ n * charge p)
    (hl : n * (Real.log q * coneIntegral - (p.B ^ 110)⁻¹) ≤
      E (p.c * (1 + p.sigma)) + n * finish p)
    (he : E τ ≤ read + n * charge p) :
    n * (τ * apertureMass * Real.log q - p.B⁻¹) ≤ read := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hb : p.c < p.c * (1 + p.sigma) := lt_mul_of_one_lt_right p.c_pos
    (lt_add_of_pos_right _ p.sigma_pos)
  have hbt : p.c * (1 + p.sigma) < τ := by
    have hB1 : 1 ≤ p.B := le_trans (by norm_num) p.B_ge
    have hBpos := p.B_pos
    calc
      p.c * (1 + p.sigma) ≤ p.c * 2 :=
        mul_le_mul_of_nonneg_left (by linarith [sigma_le p] : 1 + p.sigma ≤ 2) p.c_pos.le
      _ < p.B⁻¹ := by
        rw [Params.c, show (60 : ℕ) = 59 + 1 from rfl, pow_succ, mul_inv, mul_assoc,
          mul_comm p.B⁻¹, ← mul_assoc]
        refine mul_lt_of_lt_one_left (inv_pos.mpr hBpos) ?_
        rw [inv_mul_lt_iff₀ (pow_pos hBpos 59), mul_one]
        exact (by linarith [p.B_ge] : (2 : ℝ) < p.B).trans_le (le_self_pow₀ hB1 (by decide))
      _ ≤ τ := ht
  have hex : n * charge p + (τ - p.c) * (n * linearGain p) ≤ E τ := by
    apply extrapolate hc p.c_pos hb hbt hu
    linear_combination hl + mul_le_mul_of_nonneg_left (offset p hB) hn
  linear_combination hex + he + mul_le_mul_of_nonneg_left (output p ht') hn
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Proof ===
section
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Probes
namespace Secant
variable {q : ℕ} (p : Params q)
private def coord (i : Fin 2) : PL := ⟨fun P => P i, by
  convert IsPL.pair ⟨PiLp.single 2 i (1 : ℝ), 0⟩ using 1
  ext; simp [EuclideanSpace.inner_single_left]⟩
private def divPL (f : PL) (r : ℝ) : PL := ⟨fun P => f P / r, by
  simp only [div_eq_inv_mul]
  exact f.isPL.smul r⁻¹⟩
private def taperPL (a : ℝ) (f : PL) : PL :=
  p.psiPL f ⊓ (p.B ^ 4 • ((f - PL.const (1 + a)) ⊓ (PL.const (q - a) - f))) ⊔ 0
private lemma probe_taper {a : ℝ} (ha : 0 ≤ a) {f : PL} (hf : f 0 = 0) :
    IsProbe (taperPL p a f) where
  nonneg _ := taper_nonneg p
  bounded := ⟨q, fun _ => taper_bdd p ha⟩
  vanishes := by
    change ∀ᶠ P in 𝓝 0, taper p a (f P) = 0
    filter_upwards [f.continuous.continuousAt (x := 0) |>.eventually
      (gt_mem_nhds (show f 0 < 1 + a by rw [hf]; positivity))] with P h
    exact le_antisymm (le_of_not_gt fun e => h.not_ge (taper_pos p e).1.le) (taper_nonneg p)
private def xProfile : PL := p.c • taperPL p 0 (coord 0)
private lemma probe_x : IsProbe (xProfile p) :=
  (probe_taper p le_rfl rfl).smul p.c_pos.le
private def wave (F : Profile) : PL :=
  F.toPL ⊓ ((p.k : ℝ) • taperPL p p.eta (divPL (coord 0) p.k))
private lemma wave_apply (F : Profile) (P : Plane) :
    wave p F P = min (F P) (p.k * taper p p.eta (P 0 / p.k)) := rfl
private lemma probe_wave (F : Profile) : IsProbe (wave p F) := by
  have h : divPL (coord 0) p.k 0 = 0 := zero_div _
  have ht := (probe_taper p p.eta_pos.le h).smul (kpos p).le
  refine ⟨fun P => le_min (F.nonneg P) (ht.nonneg P), ?_, ?_⟩
  · obtain ⟨b, hb⟩ := ht.bounded
    exact ⟨b, fun P => min_le_of_right_le (hb P)⟩
  · filter_upwards [ht.vanishes] with P hP
    rw [wave, PL.inf_apply, hP]
    exact min_eq_right (F.nonneg P)
private def rhoPL : PL :=
  divPL (|coord 0| ⊔ divPL |coord 1| (p.T + 1)) p.k
private lemma x_ge_base (P : Plane) : p.seedBase P ≤ xProfile p P := by
  rw [Params.seedBase]
  split
  · rename_i h
    change _ ≤ p.c * taper p 0 (P 0)
    rw [taper_eq p le_rfl (by simpa using h.1) (by simpa using h.2)]
  · exact (probe_x p).nonneg P
private lemma wave_le_seed (F : Profile) (P : Plane) :
    (p.c • wave p F) P ≤ max (p.seedDep p.k P) 0 := by
  rw [PL.smul_apply, wave_apply]
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) p.c_pos.le).trans
  obtain h | h := le_or_gt (taper p p.eta (P 0 / p.k)) 0
  · rw [le_antisymm h (taper_nonneg p), mul_zero, mul_zero]
    exact le_max_right _ _
  obtain ⟨h₁, h₂, h₃⟩ := taper_pos p h
  have := p.eta_pos
  apply le_max_of_le_left
  rw [Params.seedDep, if_pos ⟨by linarith, by linarith⟩, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (mul_nonneg p.c_pos.le (kpos p).le)
private def plus := p.c * (1 + p.sigma)
private lemma plus_nonneg : 0 ≤ plus p :=
  mul_nonneg p.c_pos.le (add_nonneg zero_le_one p.sigma_pos.le)
private lemma target_le {F : Profile} (hap : ApertureProfile F) {P : Plane}
    (ht : P ∈ target p) :
    depth p P ≤ min ((plus p • wave p F) P) (p.boostDep P) := by
  have hb : P ∈ p.boostRegion := by
    obtain ⟨hs, h₁, h₂⟩ := ht.2
    exact ⟨target_band p ht, (le_div_iff₀ hs).mpr (by linarith),
      le_trans ((div_le_iff₀ hs).mpr h₂) (T_ge p)⟩
  have hw : (p.k : ℝ) * p.psi (P 0 / p.k) ≤ P 0 :=
    (mul_comm _ _).le.trans ((le_div_iff₀ (kpos p)).mp
      (p.psi_upper (div_nonneg ht.2.1.le (kpos p).le)))
  rw [PL.smul_apply, wave_apply, taper_band p ht p.eta_pos.le le_rfl,
    hap.eqOn ht.2, min_eq_right hw, Params.boostDep, Set.indicator_of_mem hb,
    plus, ← mul_assoc, min_self]
  exact depth_boosted p ht
private lemma yWall_le (P : Plane) : yWall p P ≤ p.Kin.support P := by
  suffices p.W * yWall p P ≤ p.Kin.support P from
    (le_mul_of_one_le_left (le_max_right _ _) (W_ge p)).trans this
  simp only [yWall, mul_max_of_nonneg _ _ p.W_pos.le, mul_zero]
  exact max_le (max_le (p.Kin_diagonal P) ((p.Kcom_lower P).trans
    (Cell.support_mono p.Kcom_le_Kin P))) (p.Kin.support_nonneg P)
variable {p} {n : ℕ} {E : Type} {V : View Plane E}
  {s : Setup p V n (ZMod q)} {o : Sig n E (ZMod q)}
section
variable (prop : ProbePropagation)
variable {D : Depth q E} (hs : D.Supports V)
variable (hx : ∀ j, D.Has (D.ι (s.Y j)) (xProfile p))
include prop hs hx
private lemma seeded : s.Seeded D :=
  prop.seed s hs (fun j => (hx j).mono (x_ge_base p))
private lemma output_depth (ho : Pulse s o) (F : Profile) (j) :
    D.Has (D.ι (o j)) (p.c • wave p F : PL) :=
  (seeded prop hs hx ho.derived le_rfl (by omega) j).nonneg.mono (wave_le_seed p F)
private lemma transmitted [Fact q.Prime] (transfer : DepthTransfer) (ho : Pulse s o)
    {F : Profile} (hap : ApertureProfile F) (j)
    (hw : D.Has (D.ι (o j)) (plus p • wave p F : PL)) :
    D.Has (D.ι (s.b j)) (depth p) := by
  have dw : D.Has (D.ι (s.b j)) (wall p) :=
    (hs (s.held_b j)).mono (fun P => max_le (p.Kcom_horizontal P) (p.Kcom.support_nonneg P))
  have db : D.Has (D.ι (s.b j)) (baseline p) :=
    prop.base s hs (fun t u => (le_abs_self _).trans
      ((taper_lipschitz p 0).dist_le_mul t u)) hx j
  have dt := hw.sub (transfer ho hs (seeded prop hs hx) j)
  rw [Pi.sub_apply, ← map_sub, sub_sub_cancel] at dt
  refine ((dw.sup db).sup dt).mono fun P => ?_
  by_cases ht : P ∈ target p
  · exact le_max_of_le_right (target_le p hap ht)
  apply le_max_of_le_left
  rcases le_total (P 0) 0 with h | h
  · exact le_max_of_le_left (depth_wall p h).le
  · exact le_max_of_le_right (depth_baseline p h ht)
end
end Secant
open Secant
open Function (swap)
theorem pulseSaturation (prop : ProbePropagation) (transfer : DepthTransfer)
    (rules : Rulebook) : PulseSaturation := by
  intro q _ p hB τ ht ht' n E _ _ V s o ho J mirror F hap
  obtain ⟨R⟩ := rules q J E V
  let X := singleBand (swap s.Y) (xProfile p)
  let O (t : ℝ) := singleBand (swap o) (t • wave p F)
  have hX : Good X := .singleBand _ (probe_x p)
  have hw := probe_wave p F
  have hO {t : ℝ} (h : 0 ≤ t) : Good (O t) := .singleBand _ (hw.smul h)
  have addX {B} (h : Good B) : R.cost (X ∪ B) ≤ R.cost B + n * Secant.charge p := by
    have hinc := R.inc_band h (probe_x p) (swap s.Y) (measurable_yWall p)
      (fun _ => le_max_right _ _) (fun j => (R.supports B (s.hY j)).mono (yWall_le p))
    rwa [Nat.card_fin, Set.union_comm] at hinc
  refine price_secant p hB ht ht' (E := fun t => R.cost (X ∪ O t))
    (R.convex hX hw (swap o)) ?_ ?_ ?_
  ·
    have hu : R.cost X ≤ n * Secant.charge p := by
      simpa only [Set.union_empty, R.empty, zero_add] using addX Good.empty
    have hf := hw.smul p.c_pos.le
    have hinc := R.inc_band hX hf (swap o) (PL.continuous _).measurable hf.nonneg
      (output_depth prop (R.supports X) (R.request_band _ (Set.Subset.refl X)) ho F)
    apply le_trans _ hu
    simpa using hinc
  ·
    have hb := hX.union (hO (plus_nonneg p))
    have hc := R.complete hb (swap s.b) (measurable_depth p) (depth_nonneg p)
      (fun j => transmitted prop (R.supports _) (R.request_band _ Set.subset_union_left)
        transfer ho hap j (R.request_band _ Set.subset_union_right j))
      !₂[-1, 1] (rhoPL p) (rho_smul p) (fun _ => rho_pos p)
    have hi (P : Plane) : inner ℝ !₂[-1, 1] P = P 1 - P 0 := by
      simp [plane_inner, sub_eq_add_neg, add_comm]
    apply le_trans mirror
    simpa only [hi, Nat.card_fin] using! hc
  ·
    have ht0 : 0 ≤ τ := (inv_nonneg.mpr p.B_pos.le).trans ht
    refine (addX (hO ht0)).trans (add_le_add (R.compare _ (hw.smul ht0) _ ?_) le_rfl)
    intro P
    rw [F.scale_apply ht0]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) ht0
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end


section
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
theorem OMAFold.N611298374511.sol_H2 : OMAFold.N611298374511.H2 := by
  intro hM hFR hF hMask hRB K _ _ Q hq sa H J
  haveI := hFR
  haveI := hMask
  have hc : Construction := construct hF
  have hs : PulseSaturation := pulseSaturation probePropagation depthTransfer hRB
  obtain ⟨low, high⟩ := digits hM hc lowPropagation hs Q hq sa H J
  exact ⟨low, high.toCanSeed hF⟩
end
end


theorem OMA.solution : OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H4_R1_H4_R1.H3 := OMAFold.N611298374511.main OMAFold.N611298374511.sol_H1 OMAFold.N611298374511.sol_H2
