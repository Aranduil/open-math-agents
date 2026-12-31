import OMAStatements.S_mo_426454_c2

namespace OMA.S_mo_426454_c2

open MeasureTheory Measure Filter Metric Set
open scoped Topology NNReal

namespace LocalProof

noncomputable section

abbrev E (k : ℕ) := EuclideanSpace ℂ (Fin k)

variable {k : ℕ}

abbrev angles : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))

def rot (θ : ℝ) : ℂ := circleMap 0 1 θ

lemma rot_norm (θ : ℝ) : ‖rot θ‖ = 1 := by
  rw [rot, norm_circleMap_zero, abs_one]

lemma rot_cont : Continuous rot := continuous_circleMap 0 1

lemma int_angles_const (a : ℝ) : (∫ _ : ℝ, a ∂angles) = 2 * Real.pi * a := by
  unfold angles
  rw [setIntegral_const, Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero, smul_eq_mul]

/-- A truncation and a cutoff with room for all small discs at points of the cutoff. -/
structure Patch (k : ℕ) where
  f : E k → ℝ
  c : ContDiffBump (0 : E k)
  B : ℝ
  L : ℝ≥0
  δ : ℝ
  pos : 0 < δ
  lip : LipschitzWith L c
  meas : Measurable f
  bound : ∀ x, ‖f x‖ ≤ B
  nn : ∀ x, 0 ≤ f x
  sq : MemLp f 2 volume
  disc : ∀ x, c x ≠ 0 → ∀ w : E k, ‖w‖ ≤ δ →
    f x ≤ Real.circleAverage (fun z : ℂ => f (x + z • w)) 0 1

namespace Patch

variable (P : Patch k)

def v (x : E k) := P.c x * P.f x

def weight (x : E k) := P.c x ^ 2 * P.f x

def loss (h x : E k) := P.weight x * (P.f x - P.f (x + h))

def D (h : E k) := ∫ x, P.loss h x

lemma c_sq : MemLp (fun x => P.c x) 2 volume :=
  P.c.continuous.memLp_of_hasCompactSupport P.c.hasCompactSupport

lemma v_sq : MemLp P.v 2 volume :=
  (memLp_top_of_bound (μ := volume) P.meas.aestronglyMeasurable P.B
    (Eventually.of_forall P.bound)).mul' P.c_sq

lemma v_int : Integrable P.v volume :=
  P.c_sq.integrable_mul P.sq

lemma weight_int : Integrable P.weight volume :=
  P.c_sq.integrable_sq.mul_bdd P.meas.aestronglyMeasurable (Eventually.of_forall P.bound)

lemma diff_bound (x y : E k) : ‖P.f x - P.f y‖ ≤ P.B + P.B :=
  (norm_sub_le _ _).trans (add_le_add (P.bound x) (P.bound y))

lemma loss_int (h : E k) : Integrable (P.loss h) volume := by
  have hm : Measurable (fun x => P.f x - P.f (x + h)) :=
    P.meas.sub (P.meas.comp (continuous_add_const h).measurable)
  exact P.weight_int.mul_bdd hm.aestronglyMeasurable
    (Eventually.of_forall fun x => P.diff_bound x (x + h))

set_option maxHeartbeats 400000 in
lemma loss_prod (w : E k) :
    Integrable (Function.uncurry fun (θ : ℝ) (x : E k) => P.loss (rot θ • w) x)
      (angles.prod volume) := by
  have hc : Continuous (fun p : ℝ × E k => p.2 + rot p.1 • w) :=
    continuous_snd.add ((rot_cont.comp continuous_fst).smul
      (show Continuous (fun _ : ℝ × E k => w) from continuous_const))
  have hm : Measurable (fun p : ℝ × E k => P.f p.2 - P.f (p.2 + rot p.1 • w)) :=
    (P.meas.comp measurable_snd).sub (P.meas.comp hc.measurable)
  exact (P.weight_int.comp_snd angles).mul_bdd hm.aestronglyMeasurable
    (Eventually.of_forall fun p => P.diff_bound p.2 (p.2 + rot p.1 • w))

lemma loss_mean (x w : E k) (hw : ‖w‖ ≤ P.δ) :
    (∫ θ, P.loss (rot θ • w) x ∂angles) ≤ 0 := by
  by_cases hx : P.c x = 0
  · simp only [loss, weight, hx, pow_two, zero_mul, integral_zero, le_refl]
  have h := P.disc x hx w hw
  rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    le_inv_mul_iff₀ Real.two_pi_pos] at h
  have hc : Continuous (fun θ => x + rot θ • w) :=
    (show Continuous (fun _ : ℝ => x) from continuous_const).add
      (rot_cont.smul (show Continuous (fun _ : ℝ => w) from continuous_const))
  have hi : Integrable (fun θ => P.f (x + rot θ • w)) angles :=
    Integrable.of_bound (P.meas.comp hc.measurable).aestronglyMeasurable P.B
      (Eventually.of_forall fun θ => P.bound (x + rot θ • w))
  unfold loss
  rw [integral_const_mul, integral_sub (integrable_const (P.f x)) hi, int_angles_const]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg (P.c x)) (P.nn x))
    (sub_nonpos.mpr h)

lemma D_mean (w : E k) (hw : ‖w‖ ≤ P.δ) :
    Integrable (fun θ => P.D (rot θ • w)) angles ∧
    (∫ θ, P.D (rot θ • w) ∂angles) ≤ 0 := by
  refine ⟨(P.loss_prod w).integral_prod_left, ?_⟩
  unfold D
  rw [integral_integral_swap (P.loss_prod w)]
  exact integral_nonpos fun x => P.loss_mean x w hw

end Patch

/-- The error in the two weighted differences only involves the increment of the cutoff. -/
lemma cutoff_algebra (a b x y R : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (b - a) ^ 2 ≤ R ^ 2) :
    (b * y - a * x) ^ 2 ≤
      a ^ 2 * x * (x - y) + b ^ 2 * y * (y - x) + R ^ 2 * (x ^ 2 + y ^ 2) := by
  have h₁ := mul_le_mul_of_nonneg_right h (mul_nonneg hx hy)
  have h₂ := mul_le_mul_of_nonneg_left
    (show x * y ≤ x ^ 2 + y ^ 2 by nlinarith [sq_nonneg (x - y)]) (sq_nonneg R)
  linarith only [h₁, h₂]

def dq (v : E k → ℝ) (e : E k) (t : ℝ) (x : E k) : ℝ :=
  t⁻¹ * (v (x + t • e) - v x)

lemma shift_sq {v : E k → ℝ} (hv : MemLp v 2 volume) (h : E k) :
    MemLp (fun x => v (x + h)) 2 volume :=
  hv.comp_measurePreserving (measurePreserving_add_right volume h)

lemma product_int {v φ : E k → ℝ} (hv : MemLp v 2 volume) (hφ : MemLp φ 2 volume) :
    Integrable (fun x => v x * φ x) volume :=
  hv.integrable_mul hφ

lemma dq_sq {v : E k → ℝ} (hv : MemLp v 2 volume) (e : E k) (t : ℝ) :
    MemLp (dq v e t) 2 volume :=
  ((shift_sq hv (t • e)).sub hv).const_mul t⁻¹

def energy (v : E k → ℝ) (e : E k) (t : ℝ) : ℝ :=
  ∫ x, (dq v e t x) ^ 2

lemma energy_nn (v : E k → ℝ) (e : E k) (t : ℝ) : 0 ≤ energy v e t :=
  integral_nonneg fun _ => sq_nonneg _

namespace Patch

variable (P : Patch k)

lemma point_bound (h x : E k) :
    (P.v (x + h) - P.v x) ^ 2 ≤
      P.loss h x + P.loss (-h) (x + h) +
        ((P.L : ℝ) * ‖h‖) ^ 2 * (P.f x ^ 2 + P.f (x + h) ^ 2) := by
  have hl := P.lip.norm_sub_le (x + h) x
  rw [Real.norm_eq_abs, add_sub_cancel_left] at hl
  unfold v loss weight
  rw [add_neg_cancel_right]
  apply cutoff_algebra (P.c x) (P.c (x + h)) (P.f x) (P.f (x + h)) ((P.L : ℝ) * ‖h‖)
    (P.nn x) (P.nn (x + h))
  exact sq_le_sq.mpr (hl.trans (le_abs_self _))

def C : ℝ := (P.L : ℝ) ^ 2 * ((∫ x, P.f x ^ 2) + (∫ x, P.f x ^ 2))

set_option maxHeartbeats 400000 in
lemma increment (h : E k) :
    (∫ x, (P.v (x + h) - P.v x) ^ 2) ≤ P.D h + P.D (-h) + ‖h‖ ^ 2 * P.C := by
  have ha := P.loss_int h
  have hb : Integrable (fun x => P.loss (-h) (x + h)) volume :=
    (measurePreserving_add_right volume h).integrable_comp_of_integrable (P.loss_int (-h))
  have hc := P.sq.integrable_sq
  have hd := (shift_sq P.sq h).integrable_sq
  have hab : Integrable (fun x => P.loss h x + P.loss (-h) (x + h)) volume := ha.add hb
  have hcd : Integrable (fun x => P.f x ^ 2 + P.f (x + h) ^ 2) volume := hc.add hd
  have herr := hcd.const_mul (((P.L : ℝ) * ‖h‖) ^ 2)
  calc
    _ ≤ ∫ x, P.loss h x + P.loss (-h) (x + h) +
        ((P.L : ℝ) * ‖h‖) ^ 2 * (P.f x ^ 2 + P.f (x + h) ^ 2) :=
      integral_mono ((shift_sq P.v_sq h).sub P.v_sq).integrable_sq
        (hab.add herr) (P.point_bound h)
    _ = _ := by
      rw [integral_add hab herr, integral_add ha hb,
        integral_const_mul, integral_add hc hd,
        integral_add_right_eq_self (P.loss (-h)) h,
        integral_add_right_eq_self (fun x => P.f x ^ 2) h]
      unfold D C
      ring

def cost (e : E k) (t θ : ℝ) : ℝ :=
  (t ^ 2)⁻¹ * (P.D (rot θ • (t • e)) + P.D (rot θ • (t • (-e))))

lemma cost_mean {e : E k} (he : ‖e‖ = 1) {t : ℝ} (ht : t ∈ Ioc 0 P.δ) :
    Integrable (P.cost e t) angles ∧ (∫ θ, P.cost e t θ ∂angles) ≤ 0 := by
  have h₁ := P.D_mean (t • e) (by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2)
  have h₂ := P.D_mean (t • (-e)) (by
    rw [norm_smul, norm_neg, he, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2)
  refine ⟨(h₁.1.add h₂.1).const_mul (t ^ 2)⁻¹, ?_⟩
  unfold cost
  rw [integral_const_mul, integral_add h₁.1 h₂.1]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [h₁.2, h₂.2])

lemma energy_le {e : E k} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    energy P.v (rot θ • e) t ≤ P.cost e t θ + P.C := by
  have h := P.increment (t • (rot θ • e))
  have hn : ‖t • (rot θ • e)‖ = t := by
    rw [norm_smul, norm_smul, he, rot_norm, mul_one, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  rw [hn] at h
  unfold energy dq cost
  rw [smul_neg t e, smul_neg (rot θ) (t • e), ← smul_comm t (rot θ) e]
  simp only [mul_pow, inv_pow, integral_const_mul]
  rw [inv_mul_le_iff₀ (by positivity : 0 < t ^ 2), mul_add,
    mul_inv_cancel_left₀ (by positivity : t ^ 2 ≠ 0)]
  exact h

end Patch

set_option maxHeartbeats 400000 in
/-- With a common lower bound and nonpositive integrals, the functions cannot
eventually exceed one at every angle. Capping at one gives a constant dominator. -/
lemma frequent_angle (F : ℝ → ℝ → ℝ) (A : ℝ)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable (F t) angles ∧
      (∫ θ, F t θ ∂angles) ≤ 0 ∧ ∀ θ, -A ≤ F t θ) :
    ∃ θ, ∃ᶠ t in 𝓝[>] (0 : ℝ), F t θ ≤ 1 := by
  by_contra hn
  let G : ℝ → ℝ → ℝ := fun t θ => min (F t θ) 1
  have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable (G t) angles := by
    filter_upwards [h] with t ht
    exact ht.1.inf (integrable_const (1 : ℝ))
  have hl : Tendsto (fun t => ∫ θ, G t θ ∂angles) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ _ : ℝ, (1 : ℝ) ∂angles)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => |A| + 1)
    · filter_upwards [hi] with t ht using ht.aestronglyMeasurable
    · filter_upwards [h] with t ht
      filter_upwards with θ
      rw [Real.norm_eq_abs]
      change |min (F t θ) 1| ≤ |A| + 1
      apply abs_le.mpr
      constructor
      · apply le_min
        · linarith only [le_abs_self A, ht.2.2 θ]
        · linarith only [abs_nonneg A]
      · exact (min_le_right (F t θ) 1).trans (by linarith only [abs_nonneg A])
    · exact integrable_const _
    · filter_upwards with θ
      have hb : ¬ ∃ᶠ t in 𝓝[>] (0 : ℝ), F t θ ≤ 1 := fun hθ => hn ⟨θ, hθ⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [not_frequently.mp hb] with t ht
      exact (min_eq_right (le_of_not_ge ht)).symm
  have he : (∫ _ : ℝ, (1 : ℝ) ∂angles) ≤ 0 := by
    apply le_of_tendsto hl
    filter_upwards [h, hi] with t ht hit
    exact (integral_mono hit ht.1 (fun θ => min_le_left (F t θ) 1)).trans ht.2.1
  rw [int_angles_const, mul_one] at he
  exact (not_le.mpr Real.two_pi_pos) he

set_option maxHeartbeats 400000 in
lemma Patch.two_directions (P : Patch k) {e d : E k} (he : ‖e‖ = 1) (hd : ‖d‖ = 1) :
    ∃ θ, (∃ᶠ t in 𝓝[>] (0 : ℝ), energy P.v (rot θ • e) t ≤ 1 + 2 * P.C) ∧
      (∃ᶠ t in 𝓝[>] (0 : ℝ), energy P.v (rot θ • d) t ≤ 1 + 2 * P.C) := by
  let F := fun t θ => P.cost e t θ + P.cost d t θ
  have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable (F t) angles ∧
      (∫ θ, F t θ ∂angles) ≤ 0 ∧ ∀ θ, -(2 * P.C) ≤ F t θ := by
    filter_upwards [Ioc_mem_nhdsGT P.pos] with t ht
    obtain ⟨ha, ha'⟩ := P.cost_mean he ht
    obtain ⟨hb, hb'⟩ := P.cost_mean hd ht
    refine ⟨ha.add hb, ?_, ?_⟩
    · dsimp only [F]
      rw [integral_add ha hb]
      linarith
    · intro θ
      dsimp only [F]
      have h₁ := (energy_nn P.v (rot θ • e) t).trans (P.energy_le he ht.1 θ)
      have h₂ := (energy_nn P.v (rot θ • d) t).trans (P.energy_le hd ht.1 θ)
      linarith only [h₁, h₂]
  obtain ⟨θ, hθ⟩ := frequent_angle F (2 * P.C) hi
  have hboth : ∃ᶠ t in 𝓝[>] (0 : ℝ),
      energy P.v (rot θ • e) t ≤ 1 + 2 * P.C ∧ energy P.v (rot θ • d) t ≤ 1 + 2 * P.C := by
    refine (hθ.and_eventually (Ioc_mem_nhdsGT P.pos)).mono fun t ht => ?_
    have h₁ := P.energy_le he ht.2.1 θ
    have h₂ := P.energy_le hd ht.2.1 θ
    have h₃ := energy_nn P.v (rot θ • e) t
    have h₄ := energy_nn P.v (rot θ • d) t
    have h₅ : P.cost e t θ + P.cost d t θ ≤ 1 := ht.1
    constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅]
  exact ⟨θ, hboth.mono fun _ ht => ht.1, hboth.mono fun _ ht => ht.2⟩

set_option maxHeartbeats 400000 in
/-- A single weak cluster point realizes all pairings that have a limit. -/
lemma weak_witness {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u : ℝ → H) {M : ℝ} (hu : ∃ᶠ t in 𝓝[>] (0 : ℝ), ‖u t‖ ^ 2 ≤ M) :
    ∃ g : H, ∀ x : H, ∀ a : ℝ,
      Tendsto (fun t => inner ℝ (u t) x) (𝓝[>] (0 : ℝ)) (𝓝 a) → inner ℝ g x = a := by
  let W : ℝ → WeakDual ℝ H := fun t => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u t))
  have hw : ∃ᶠ t in 𝓝[>] (0 : ℝ),
      W t ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) (M + 1) := by
    refine hu.mono fun t ht => ?_
    change dist (InnerProductSpace.toDual ℝ H (u t)) 0 ≤ M + 1
    rw [dist_zero_right, (InnerProductSpace.toDual ℝ H).norm_map]
    nlinarith only [ht, sq_nonneg (‖u t‖ - 1 / 2)]
  obtain ⟨l, _, hl⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H)
    (M + 1)).exists_mapClusterPt_of_frequently (f := W) hw
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hl
  refine ⟨(InnerProductSpace.toDual ℝ H).symm l.toStrongDual, ?_⟩
  intro x a ha
  rw [InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply]
  have hx : Tendsto (fun t => inner ℝ (u t) x) (U : Filter ℝ) (𝓝 (l x)) :=
    ((WeakDual.eval_continuous (𝕜 := ℝ) x).tendsto l).comp hlim
  exact tendsto_nhds_unique hx (ha.mono_left hU)

abbrev H₂ (k : ℕ) := Lp ℝ 2 (volume : Measure (E k))

lemma pair_test (g : H₂ k) {φ : E k → ℝ} (hφ : MemLp φ 2 volume) :
    inner ℝ g (hφ.toLp φ) = ∫ x, g x * φ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp] with x hx
  rw [Real.inner_apply, hx]

lemma pair_both {v φ : E k → ℝ} (hv : MemLp v 2 volume) (hφ : MemLp φ 2 volume) :
    inner ℝ (hv.toLp v) (hφ.toLp φ) = ∫ x, v x * φ x := by
  rw [pair_test _ hφ]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

lemma norm_sq_eq {v : E k → ℝ} (hv : MemLp v 2 volume) :
    ‖hv.toLp v‖ ^ 2 = ∫ x, v x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, pair_both hv hv]
  simp only [pow_two]

lemma translate_pair {v φ : E k → ℝ} (hv : MemLp v 2 volume) (hφ : MemLp φ 2 volume)
    (h : E k) :
    (∫ x, (v (x + h) - v x) * φ x) = ∫ x, (φ (x + -h) - φ x) * v x := by
  have hs : (∫ x, v (x + h) * φ x) = ∫ x, φ (x + -h) * v x := by
    rw [← integral_add_right_eq_self (fun x => φ (x + -h) * v x) h]
    simp only [add_neg_cancel_right, mul_comm]
  simp only [sub_mul]
  rw [integral_sub (product_int (shift_sq hv h) hφ) (product_int hv hφ),
    integral_sub (product_int (shift_sq hφ (-h)) hv) (product_int hφ hv), hs]
  simp only [mul_comm]

lemma dq_pair {v φ : E k → ℝ} (hv : MemLp v 2 volume) (hφ : MemLp φ 2 volume)
    (e : E k) (t : ℝ) :
    (∫ x, dq v e t x * φ x) =
      ∫ x, (t⁻¹ • (φ (x + t • (-e)) - φ x)) * v x := by
  unfold dq
  simp only [smul_neg, smul_eq_mul, mul_assoc, integral_const_mul, translate_pair hv hφ]

set_option maxHeartbeats 400000 in
lemma dq_limit {v φ : E k → ℝ} (hv : MemLp v 2 volume) (hi : Integrable v volume)
    (hs : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (e : E k) :
    Tendsto (fun t => ∫ x, dq v e t x * φ x) (𝓝[>] (0 : ℝ))
      (𝓝 (-(∫ x, lineDeriv ℝ φ x e * v x))) := by
  obtain ⟨L, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  have hφ : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  have h := hl.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul hi (-e)
  simp_rw [dq_pair hv hφ]
  simp_rw [(hs.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv] at h ⊢
  simp only [map_neg, neg_mul, integral_neg] at h
  exact h

def Represents (v : E k → ℝ) (e : E k) (g : E k → ℝ) : Prop :=
  MemLp g 2 volume ∧ ∀ φ : E k → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    (∫ x, lineDeriv ℝ φ x e * v x) = - ∫ x, g x * φ x

set_option maxHeartbeats 400000 in
lemma represents_of_energy {v : E k → ℝ} (hv : MemLp v 2 volume) (hi : Integrable v volume)
    (e : E k) {M : ℝ} (hb : ∃ᶠ t in 𝓝[>] (0 : ℝ), energy v e t ≤ M) :
    ∃ g, Represents v e g := by
  let Q : ℝ → H₂ k := fun t => (dq_sq hv e t).toLp (dq v e t)
  have hQ : ∃ᶠ t in 𝓝[>] (0 : ℝ), ‖Q t‖ ^ 2 ≤ M := by
    refine hb.mono fun t ht => ?_
    dsimp only [Q]
    rw [norm_sq_eq]
    exact ht
  obtain ⟨g, hg⟩ := weak_witness Q hQ
  refine ⟨fun x => g x, Lp.memLp g, ?_⟩
  intro φ hs hc
  have hφ : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  have hlim : Tendsto (fun t => inner ℝ (Q t) (hφ.toLp φ)) (𝓝[>] (0 : ℝ))
      (𝓝 (-(∫ x, lineDeriv ℝ φ x e * v x))) := by
    apply (dq_limit hv hi hs hc e).congr
    intro t
    exact (pair_both (dq_sq hv e t) hφ).symm
  have he := hg (hφ.toLp φ) _ hlim
  rw [pair_test _ hφ] at he
  linarith only [he]

set_option maxHeartbeats 400000 in
lemma Represents.combine {v g j : E k → ℝ} {e d : E k}
    (hg : Represents v e g) (hj : Represents v d j) (hi : Integrable v volume) (a b : ℝ) :
    Represents v (a • e + b • d) (fun x => a * g x + b * j x) := by
  refine ⟨(hg.1.const_mul a).add (hj.1.const_mul b), ?_⟩
  intro φ hs hc
  obtain ⟨L, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  have hφ : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  have hv (w : E k) : Integrable (fun x => lineDeriv ℝ φ x w * v x) volume :=
    hi.mul_of_top_right (hl.memLp_lineDeriv w)
  have hlin (x : E k) : lineDeriv ℝ φ x (a • e + b • d) =
      a * lineDeriv ℝ φ x e + b * lineDeriv ℝ φ x d := by
    simp only [(hs.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
      map_add, map_smul, smul_eq_mul]
  simp only [hlin, add_mul, mul_assoc]
  rw [integral_add ((hv e).const_mul a) ((hv d).const_mul b),
    integral_add ((product_int hg.1 hφ).const_mul a) ((product_int hj.1 hφ).const_mul b)]
  simp only [integral_const_mul, hg.2 φ hs hc, hj.2 φ hs hc]
  ring

lemma undo_rotation (θ : ℝ) (e : E k) :
    ((rot θ)⁻¹).re • (rot θ • e) + ((rot θ)⁻¹).im • (rot θ • (Complex.I • e)) = e := by
  have hn : rot θ ≠ 0 := by
    intro h
    have := rot_norm θ
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hcoe (a : ℝ) (x : E k) : (a : ℂ) • x = a • x := algebraMap_smul ℂ a x
  rw [smul_comm (rot θ) Complex.I]
  calc
    _ = ((((rot θ)⁻¹).re : ℂ) + (((rot θ)⁻¹).im : ℂ) * Complex.I) • (rot θ • e) := by
      simp only [add_smul, mul_smul, hcoe]
    _ = e := by rw [Complex.re_add_im, inv_smul_smul₀ hn]

lemma Patch.represents (P : Patch k) {e : E k} (he : ‖e‖ = 1) :
    ∃ g, Represents P.v e g := by
  have hd : ‖Complex.I • e‖ = 1 := by rw [norm_smul, Complex.norm_I, he, one_mul]
  obtain ⟨θ, h₁, h₂⟩ := P.two_directions he hd
  obtain ⟨g, hg⟩ := represents_of_energy P.v_sq P.v_int _ h₁
  obtain ⟨j, hj⟩ := represents_of_energy P.v_sq P.v_int _ h₂
  have h := hg.combine hj P.v_int ((rot θ)⁻¹).re ((rot θ)⁻¹).im
  rw [undo_rotation θ e] at h
  exact ⟨_, h⟩

lemma trunc_meas {u : E k → ℝ} {K : Set (E k)} (hc : IsClosed K)
    (hu : UpperSemicontinuousOn u K) (hn : ∀ x ∈ K, 0 ≤ u x) :
    Measurable (K.indicator u) := by
  apply UpperSemicontinuous.measurable
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases hy : y ≤ 0
  · have h : K.indicator u ⁻¹' Ici y = univ := by
      apply eq_univ_of_forall
      intro x
      change y ≤ K.indicator u x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact hy.trans (hn x hx)
      · rw [indicator_of_notMem hx]
        exact hy
    rw [h]
    exact isClosed_univ
  · obtain ⟨s, hs, h⟩ := upperSemicontinuousOn_iff_preimage_Ici.mp hu y
    have he : K.indicator u ⁻¹' Ici y = K ∩ u ⁻¹' Ici y := by
      ext x
      change y ≤ K.indicator u x ↔ x ∈ K ∧ y ≤ u x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact ⟨fun hxy => ⟨hx, hxy⟩, fun hxy => hxy.2⟩
      · rw [indicator_of_notMem hx]
        exact ⟨fun hxy => (hy hxy).elim, fun hxy => (hx hxy.1).elim⟩
    rw [he, h]
    exact hc.inter hs

lemma trunc_data {u : E k → ℝ} {K : Set (E k)} (hc : IsCompact K)
    (hu : UpperSemicontinuousOn u K) (hn : ∀ x ∈ K, 0 ≤ u x) :
    ∃ B : ℝ, Measurable (K.indicator u) ∧ (∀ x, ‖K.indicator u x‖ ≤ B) ∧
      (∀ x, 0 ≤ K.indicator u x) ∧ MemLp (K.indicator u) 2 volume := by
  have hm := trunc_meas hc.isClosed hu hn
  obtain ⟨b, hb⟩ := hu.bddAbove_of_isCompact hc
  have hB : ∀ x, ‖K.indicator u x‖ ≤ |b| := by
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hn x hx)]
      exact (show u x ≤ b from hb ⟨x, hx, rfl⟩).trans (le_abs_self _)
    · rw [indicator_of_notMem hx, norm_zero]
      exact abs_nonneg _
  have hs : HasCompactSupport (K.indicator u) :=
    HasCompactSupport.intro hc fun _ hx => indicator_of_notMem hx u
  refine ⟨|b|, hm, hB, ?_, hs.memLp_of_bound hm.aestronglyMeasurable |b|
    (Eventually.of_forall hB)⟩
  intro x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact hn x hx
  · exact (indicator_of_notMem hx u).ge

lemma disc_subset {s R : ℝ} {x w : E k} (hx : ‖x‖ < s) (hw : ‖w‖ ≤ R - s)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : x + z • w ∈ closedBall (0 : E k) R := by
  rw [mem_closedBall, dist_zero_right]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  linarith [mul_le_of_le_one_left (norm_nonneg w) hz]

lemma trunc_disc {u : E k → ℝ} (hu : IsPSHOn u (ball 0 1))
    {s R : ℝ} (hs : s < R) (hR : R < 1) {x w : E k} (hx : ‖x‖ < s)
    (hw : ‖w‖ ≤ R - s) :
    (closedBall 0 R).indicator u x ≤
      Real.circleAverage (fun z : ℂ => (closedBall 0 R).indicator u (x + z • w)) 0 1 := by
  have hxR : x ∈ closedBall (0 : E k) R := by
    rw [mem_closedBall, dist_zero_right]
    exact (hx.trans hs).le
  rw [indicator_of_mem hxR]
  refine (hu.2 x w fun z hz => closedBall_subset_ball hR (disc_subset hx hw z hz)).trans_eq ?_
  apply Real.circleAverage_congr_sphere
  intro z hz
  rw [mem_sphere, dist_zero_right, abs_one] at hz
  exact (indicator_of_mem (disc_subset hx hw z hz.le) u).symm

set_option maxHeartbeats 400000 in
lemma make_patch {u : E k → ℝ} (hu : IsPSHOn u (ball 0 1))
    (hp : ∀ x ∈ ball (0 : E k) 1, 1 ≤ u x) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ P : Patch k, EqOn P.v u (ball 0 r) := by
  obtain ⟨s, hrs, hs⟩ := exists_between hr.2
  obtain ⟨R, hsR, hR⟩ := exists_between hs
  let c : ContDiffBump (0 : E k) := ⟨r, s, hr.1, hrs⟩
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport c.hasCompactSupport
    (show ContDiff ℝ 1 c from c.contDiff) one_ne_zero
  have hK : closedBall (0 : E k) R ⊆ ball 0 1 := closedBall_subset_ball hR
  obtain ⟨B, hm, hb, hn, h₂⟩ := trunc_data (isCompact_closedBall (0 : E k) R)
    (hu.1.mono hK) (fun x hx => zero_le_one.trans (hp x (hK hx)))
  let f := (closedBall (0 : E k) R).indicator u
  have hd : ∀ x, c x ≠ 0 → ∀ w : E k, ‖w‖ ≤ R - s →
      f x ≤ Real.circleAverage (fun z : ℂ => f (x + z • w)) 0 1 := by
    intro x hx w hw
    have hxs : ‖x‖ < s := by
      by_contra! hn'
      apply hx
      apply c.zero_of_le_dist
      rw [dist_zero_right]
      exact hn'
    exact trunc_disc hu hsR hR hxs hw
  let P : Patch k := ⟨f, c, B, L, R - s, sub_pos.mpr hsR, hL, hm, hb, hn, h₂, hd⟩
  refine ⟨P, ?_⟩
  intro x hx
  have hxr : x ∈ closedBall (0 : E k) r := ball_subset_closedBall hx
  have hxR : x ∈ closedBall (0 : E k) R :=
    ball_subset_closedBall (ball_subset_ball (hrs.trans hsR).le hx)
  change c x * (closedBall 0 R).indicator u x = u x
  rw [c.one_of_mem_closedBall hxr, one_mul, indicator_of_mem hxR]

lemma line_zero {φ : E k → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) φ)
    {x : E k} (hx : x ∉ tsupport φ) (e : E k) :
    lineDeriv ℝ φ x e = 0 := by
  rw [(hs.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
    fderiv_of_notMem_tsupport ℝ hx] <;> rfl

/-- Use whole-space integrals for tests supported in a smaller open set. -/
def Stage (u : E k → ℝ) (e : E k) (S : Set (E k)) (g : E k → ℝ) : Prop :=
  MemLp g 2 volume ∧ ∀ φ : E k → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ S → (∫ x, u x * lineDeriv ℝ φ x e) = - ∫ x, g x * φ x

lemma stage_exists {u : E k → ℝ} (hu : IsPSHOn u (ball 0 1))
    (hp : ∀ x ∈ ball (0 : E k) 1, 1 ≤ u x) {e : E k} (he : ‖e‖ = 1)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ g, Stage u e (ball 0 r) g := by
  obtain ⟨P, hP⟩ := make_patch hu hp hr
  obtain ⟨g, hg⟩ := P.represents he
  refine ⟨g, hg.1, ?_⟩
  intro φ hs hc ht
  rw [← hg.2 φ hs hc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport φ
  · rw [hP (ht hx), mul_comm]
  · rw [line_zero hs hx, mul_zero, zero_mul]

set_option maxHeartbeats 400000 in
lemma Stage.agree {u g j : E k → ℝ} {e : E k} {S T : Set (E k)}
    (hg : Stage u e S g) (hj : Stage u e T j) (hS : IsOpen S) (hT : IsOpen T) :
    ∀ᵐ x ∂volume, x ∈ S → x ∈ T → g x = j x := by
  have hi := ((hg.1.sub hj.1).locallyIntegrable one_le_two).locallyIntegrableOn (S ∩ T)
  have hz : ∀ᵐ x ∂volume, x ∈ S ∩ T → (g - j) x = 0 := by
    apply (hS.inter hT).ae_eq_zero_of_integral_contDiff_smul_eq_zero hi
    intro φ hs hc ht
    have hφ : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
    have h₁ := hg.2 φ hs hc (fun _ hx => (ht hx).1)
    have h₂ := hj.2 φ hs hc (fun _ hx => (ht hx).2)
    simp only [Pi.sub_apply, smul_eq_mul, mul_comm (φ _), sub_mul]
    rw [integral_sub (product_int hg.1 hφ) (product_int hj.1 hφ)]
    linarith only [h₁, h₂]
  filter_upwards [hz] with x hx
  intro hs ht
  exact sub_eq_zero.mp (hx ⟨hs, ht⟩)

lemma glue {u : E k → ℝ} {e : E k} (S : ℕ → Set (E k)) (ho : ∀ n, IsOpen (S n))
    (g : ℕ → E k → ℝ) (hg : ∀ n, Stage u e (S n) (g n)) :
    ∃ f : E k → ℝ, ∀ n, ∀ᵐ x ∂volume, x ∈ S n → f x = g n x := by
  classical
  have hpick : ∀ x : E k, ∃ m : ℕ, (∃ n, x ∈ S n) → x ∈ S m := by
    intro x
    by_cases h : ∃ n, x ∈ S n
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose m hm using hpick
  refine ⟨fun x => g (m x) x, ?_⟩
  intro n
  have ha : ∀ᵐ x ∂volume, ∀ i, x ∈ S i → x ∈ S n → g i x = g n x :=
    ae_all_iff.mpr fun i => (hg i).agree (hg n) (ho i) (ho n)
  filter_upwards [ha] with x hx
  intro h
  exact hx (m x) (hm x ⟨n, h⟩) h

lemma compact_stage {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1))
    {K : Set (E k)} (hk : IsCompact K) (hsub : K ⊆ ball 0 1) :
    ∃ n, K ⊆ ball 0 (r n) := by
  obtain ⟨s, hs, hks⟩ := exists_lt_subset_ball hk.isClosed hsub
  obtain ⟨n, hn⟩ := (hr.eventually_const_lt hs).exists
  exact ⟨n, hks.trans (ball_subset_ball hn.le)⟩

lemma weak_from_stages {u f : E k → ℝ} {e : E k} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 1)) {g : ℕ → E k → ℝ}
    (hg : ∀ n, Stage u e (ball 0 (r n)) (g n))
    (hf : ∀ n, ∀ᵐ x ∂volume, x ∈ ball (0 : E k) (r n) → f x = g n x) :
    IsWeakDerivOn u f e (ball 0 1) := by
  intro φ hs hc ht
  obtain ⟨n, hn⟩ := compact_stage hr hc.isCompact ht
  have h₁ : (∫ x in ball (0 : E k) 1, u x * lineDeriv ℝ φ x e) =
      ∫ x, u x * lineDeriv ℝ φ x e := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hx' : x ∉ tsupport φ := fun h => hx (ht h)
    rw [line_zero hs hx', mul_zero]
  have h₂ : (∫ x in ball (0 : E k) 1, f x * φ x) = ∫ x, f x * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hx' : x ∉ tsupport φ := fun h => hx (ht h)
    rw [image_eq_zero_of_notMem_tsupport hx', mul_zero]
  have h₃ : (∫ x, f x * φ x) = ∫ x, g n x * φ x := by
    apply integral_congr_ae
    filter_upwards [hf n] with x hx
    by_cases h : x ∈ tsupport φ
    · rw [hx (hn h)]
    · rw [image_eq_zero_of_notMem_tsupport h, mul_zero, mul_zero]
  rw [h₁, h₂, h₃]
  exact (hg n).2 φ hs hc hn

lemma unit_direction {u : E k → ℝ} (hu : IsPSHOn u (ball 0 1))
    (hp : ∀ x ∈ ball (0 : E k) 1, 1 ≤ u x) {e : E k} (he : ‖e‖ = 1) :
    ∃ g, LocL2 g (ball 0 1) ∧ IsWeakDerivOn u g e (ball 0 1) := by
  obtain ⟨r, _, hr, ht⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  choose g hg using fun n => stage_exists hu hp he (hr n)
  obtain ⟨f, hf⟩ := glue (fun n => ball (0 : E k) (r n)) (fun _ => isOpen_ball) g hg
  refine ⟨f, ?_, weak_from_stages ht hg hf⟩
  intro K hK hc
  obtain ⟨n, hn⟩ := compact_stage ht hc hK
  have ha : f =ᵐ[volume.restrict K] g n := by
    change ∀ᵐ x ∂volume.restrict K, f x = g n x
    apply (ae_restrict_iff' hc.measurableSet).mpr
    filter_upwards [hf n] with x hx using fun h => hx (hn h)
  exact (memLp_congr_ae ha).mpr ((hg n).1.restrict K)

end

end LocalProof

theorem main_proof : ∀ (k : ℕ) (u : EuclideanSpace ℂ (Fin k) → ℝ), IsPSHOn u (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin k)) 1, 1 ≤ u z) → ∀ i : Fin k,
    (∃ g, LocL2 g (Metric.ball 0 1) ∧
      IsWeakDerivOn u g (EuclideanSpace.single i 1) (Metric.ball 0 1)) ∧
    (∃ g, LocL2 g (Metric.ball 0 1) ∧
      IsWeakDerivOn u g (EuclideanSpace.single i Complex.I) (Metric.ball 0 1)) := by
  intro k u hu hp i
  constructor
  · exact LocalProof.unit_direction hu hp (e := EuclideanSpace.single i 1)
      (by simp only [EuclideanSpace.single, PiLp.norm_single, norm_one])
  · exact LocalProof.unit_direction hu hp (e := EuclideanSpace.single i Complex.I)
      (by simp only [EuclideanSpace.single, PiLp.norm_single, Complex.norm_I])

end OMA.S_mo_426454_c2

theorem OMA.solution : type_of% @OMA.S_mo_426454_c2.main := OMA.S_mo_426454_c2.main_proof
