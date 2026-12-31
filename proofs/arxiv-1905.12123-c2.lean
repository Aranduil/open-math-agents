import OMAStatements.S_arxiv_1905_12123_c2

-- Credit: @pankajarm
-- Jeffrey C. Lagarias and Brad Rodgers, Higher Correlations and the Alternative
-- Hypothesis, arXiv:1905.12123 (2019), Theorem 3.1. The result is theirs.
-- The determinant and Fourier arguments follow Sections 4.3 to 4.5 and
-- Appendix A. The deterministic limit follows the aim of Section 5.2.
-- Here finite determinant weights and a weighted square discrepancy argument
-- replace the appeal to the infinite process and the ergodic theorem.
-- Terence Tao independently discussed the circular ensemble case in 2019.
-- The parent was stated by @unbowedgod in PR 144112 (2026-11-30) and proved
-- by @faddat in PR 210737 (2026-12-06). @CydeWeys identified the difference
-- in scope in issue 197149 (2026-12-05). No parent proof or reduction is used.
-- Only this Lean proof is claimed.

namespace OMA.S_arxiv_1905_12123_c2

open Filter MeasureTheory
open scoped Topology

noncomputable section

def grid {n : ℕ} (k : Fin n → ℤ) : Fin n → ℝ := fun i => (k i : ℝ)

def scaled {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ) (x : Fin n → ℝ) : ℂ :=
  η (x / 2) * (density (x / 2) : ℂ)

theorem product_summable (f : ℤ → ℝ) (hf : Summable f) (hp : 0 ≤ f) (n : ℕ) :
    Summable (fun k : Fin n → ℤ => ∏ i, f (k i)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
    apply e.summable_iff.mp
    simpa [Function.comp_def, e, Fin.consEquiv, Fin.prod_univ_succ] using
      hf.mul_of_nonneg ih hp (fun k => Finset.prod_nonneg fun i _ => hp (k i))

theorem shifted_decay (k : ℤ) :
    0 ≤ (1 + |(k : ℝ)|)⁻¹ ^ 2 := sq_nonneg _

theorem summable_decay :
    Summable (fun k : ℤ => (1 + |(k : ℝ)|)⁻¹ ^ 2) := by
  have h : Summable (fun k : ℕ => (1 + (k : ℝ))⁻¹ ^ 2) := by
    have hp := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
    simpa [Nat.cast_add, add_comm, inv_pow] using (summable_nat_add_iff 1).mpr hp
  apply Summable.of_nat_of_neg
  · simpa using h
  · simpa using h

theorem decay_bound {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ) (x : Fin n → ℝ) :
    (max 1 ‖x‖) ^ (2 * n) * ‖η x‖ ≤
      SchwartzMap.seminorm ℝ 0 0 η + SchwartzMap.seminorm ℝ (2 * n) 0 η := by
  rcases le_total 1 ‖x‖ with h | h
  · rw [max_eq_right h]
    exact (SchwartzMap.norm_pow_mul_le_seminorm ℝ η _ x).trans
      (le_add_of_nonneg_left (apply_nonneg _ _))
  · rw [max_eq_left h, one_pow, one_mul]
    exact (SchwartzMap.norm_le_seminorm ℝ η x).trans
      (le_add_of_nonneg_right (apply_nonneg _ _))

theorem grid_bound {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ) :
    ∃ b : (Fin n → ℤ) → ℝ, Summable b ∧
      ∀ k u, ‖u‖ ≤ 1 → ‖η ((grid k + u) / 2)‖ ≤ b k := by
  let C := SchwartzMap.seminorm ℝ 0 0 η + SchwartzMap.seminorm ℝ (2 * n) 0 η
  refine ⟨fun k => (4 : ℝ) ^ (2 * n) * C * ∏ i, (1 + |(k i : ℝ)|)⁻¹ ^ 2,
    (product_summable _ summable_decay shifted_decay n).mul_left _, ?_⟩
  intro k u hu
  let x := (grid k + u) / 2
  have hi (i : Fin n) : 1 + |(k i : ℝ)| ≤ 4 * max 1 ‖x‖ := by
    have hx : (k i : ℝ) = 2 * x i - u i := by
      simp [x, grid]
      ring
    have hu' : |u i| ≤ 1 := (norm_le_pi_norm u i).trans hu
    have hx' : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
    rw [hx]
    have ht := abs_sub (2 * x i) (u i)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
    linarith [le_max_left 1 ‖x‖, le_max_right 1 ‖x‖]
  have hp : 0 < ∏ i, (1 + |(k i : ℝ)|) ^ 2 := by positivity
  simp only [inv_pow, Finset.prod_inv_distrib, ← div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  calc
    ‖η x‖ * ∏ i, (1 + |(k i : ℝ)|) ^ 2 ≤
        ‖η x‖ * ∏ _i : Fin n, (4 * max 1 ‖x‖) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun i _ =>
        pow_le_pow_left₀ (by positivity) (hi i) _
    _ = (4 : ℝ) ^ (2 * n) * ((max 1 ‖x‖) ^ (2 * n) * ‖η x‖) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_pow]
      ring
    _ ≤ (4 : ℝ) ^ (2 * n) * C :=
      mul_le_mul_of_nonneg_left (decay_bound η x) (by positivity)

theorem continuous_density {n : ℕ} : Continuous (density (n := n)) := by
  unfold density
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact Real.continuous_sinc.comp (by fun_prop)

theorem density_bound {n : ℕ} (x : Fin n → ℝ) : |density x| ≤ (n.factorial : ℝ) := by
  unfold density
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, Finset.abs_prod]
      have hs : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, one_mul]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_sinc_le_one _
    _ = (n.factorial : ℝ) := by simp [Fintype.card_perm]

theorem scaled_integrable {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ) :
    Integrable (scaled η) := by
  have hi : Integrable (fun x => η (x / 2)) := by
    convert (integrable_comp_smul_iff volume η (R := (2 : ℝ)⁻¹) (by norm_num)).mpr
      η.integrable using 1
    apply funext
    intro x
    congr 1
    ext i
    simp [div_eq_mul_inv, mul_comm]
  refine (hi.norm.mul_const (n.factorial : ℝ)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    exact (η.continuous.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp (continuous_density.comp (by fun_prop)))
  · filter_upwards with x
    rw [scaled, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (density_bound _) (norm_nonneg _)

def project {n : ℕ} (x : Fin n → ℝ) : UnitAddTorus (Fin n) := fun i => x i

def periodSum {n : ℕ} (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑' k : Fin n → ℤ, f (grid k + x)

theorem projection_quotient {n : ℕ} : Topology.IsQuotientMap (project (n := n)) := by
  let q : ℝ → AddCircle (1 : ℝ) := fun x => x
  have hq : IsOpenQuotientMap q := QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.piMap (fun _ : Fin n => hq)).isQuotientMap

theorem grid_add {n : ℕ} (k l : Fin n → ℤ) :
    grid (k + l) = grid k + grid l := by
  ext i
  simp [grid]

theorem period_eq {n : ℕ} (f : (Fin n → ℝ) → ℂ) {x y : Fin n → ℝ}
    (h : project x = project y) : periodSum f x = periodSum f y := by
  have he (i : Fin n) : ∃ l : ℤ, (l : ℝ) = x i - y i := by
    have hi : ((x i - y i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr (congrFun h i)
    simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp hi
  choose l hl using he
  have hx : grid l + y = x := by
    ext i
    simp [grid, hl]
  unfold periodSum
  rw [← (Equiv.addRight l).tsum_eq (fun k => f (grid k + y))]
  apply tsum_congr
  intro k
  change f (grid k + x) = f (grid (k + l) + y)
  rw [grid_add, add_assoc, hx]

theorem grid_project {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℝ) :
    project (x - grid k) = project x := by
  ext i
  change ((x i - (k i : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x i : AddCircle (1 : ℝ))
  rw [AddCircle.coe_sub, sub_eq_self]
  exact (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mpr ⟨k i, by simp⟩

theorem continuous_period {n : ℕ} (f : (Fin n → ℝ) → ℂ) (hf : Continuous f)
    (h : ∃ b : (Fin n → ℤ) → ℝ, Summable b ∧
      ∀ k u, ‖u‖ ≤ 1 → ‖f (grid k + u)‖ ≤ b k) :
    Continuous (periodSum f) := by
  obtain ⟨b, hb, hbd⟩ := h
  have hp : ContinuousOn (periodSum f) (Metric.ball 0 1) := by
    apply continuousOn_tsum (f := fun k x => f (grid k + x)) _ hb
    · intro k x hx
      exact hbd k x (by simpa using (Metric.mem_ball.mp hx).le)
    · intro k
      exact (hf.comp (continuous_const.add continuous_id)).continuousOn
  rw [continuous_iff_continuousAt]
  intro x
  let k := fun i => ⌊x i⌋
  have hx : x - grid k ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)]
    intro i
    change ‖x i - (⌊x i⌋ : ℝ)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one (x i)]
  have hc : ContinuousAt (fun y => y - grid k) x :=
    continuousAt_id.sub continuousAt_const
  have he : periodSum f = periodSum f ∘ (fun y => y - grid k) :=
    funext fun y => period_eq f (grid_project k y).symm
  rw [he]
  exact ContinuousAt.comp (f := fun y => y - grid k)
    (hp.continuousAt (Metric.isOpen_ball.mem_nhds hx)) hc

theorem period_lift {n : ℕ} (f : (Fin n → ℝ) → ℂ) (hf : Continuous f)
    (h : ∃ b : (Fin n → ℤ) → ℝ, Summable b ∧
      ∀ k u, ‖u‖ ≤ 1 → ‖f (grid k + u)‖ ≤ b k) :
    ∃ P : C(UnitAddTorus (Fin n), ℂ), ∀ x, P (project x) = periodSum f x := by
  let q := projection_quotient (n := n)
  let g := periodSum f ∘ Function.surjInv q.surjective
  have he : ∀ x, g (project x) = periodSum f x := fun x =>
    period_eq f (Function.surjInv_eq q.surjective (project x))
  have hg : Continuous g := by
    rw [q.continuous_iff, show g ∘ project = periodSum f from funext he]
    exact continuous_period f hf h
  exact ⟨⟨g, hg⟩, he⟩

def cube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ Set.Ioc 0 1}

def tile {n : ℕ} (k : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {x | x - grid k ∈ cube n}

theorem tile_measurable {n : ℕ} (k : Fin n → ℤ) : MeasurableSet (tile k) := by
  have hc : MeasurableSet (cube n) := by
    rw [show cube n = ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Set.Ioc 0 1 by
      ext x
      simp [cube]]
    exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (measurable_pi_apply i)
  exact hc.preimage (measurable_id.sub measurable_const)

theorem tile_cover (n : ℕ) : (⋃ k : Fin n → ℤ, tile k) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine Set.mem_iUnion.mpr ⟨fun i => ⌈x i⌉ - 1, ?_⟩
  intro i
  change x i - ((⌈x i⌉ - 1 : ℤ) : ℝ) ∈ Set.Ioc 0 1
  rw [Int.cast_sub, Int.cast_one]
  exact ⟨by linarith [Int.ceil_lt_add_one (x i)], by linarith [Int.le_ceil (x i)]⟩

theorem tile_disjoint (n : ℕ) : Pairwise (fun k l : Fin n → ℤ => Disjoint (tile k) (tile l)) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro x hk hl
  apply hkl
  funext i
  have hki : x i - (k i : ℝ) ∈ Set.Ioc 0 1 := hk i
  have hli : x i - (l i : ℝ) ∈ Set.Ioc 0 1 := hl i
  have h₁ : (k i : ℝ) < (l i : ℝ) + 1 := by linarith [hki.1, hli.2]
  have h₂ : (l i : ℝ) < (k i : ℝ) + 1 := by linarith [hli.1, hki.2]
  have h₃ : k i < l i + 1 := by exact_mod_cast h₁
  have h₄ : l i < k i + 1 := by exact_mod_cast h₂
  omega

theorem tile_integral {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin n → ℝ) → E) (k : Fin n → ℤ) :
    (∫ x in tile k, g x) = ∫ x in cube n, g (grid k + x) := by
  have hc : MeasurableSet (cube n) := by
    have h0 : grid (0 : Fin n → ℤ) = 0 := by ext i; simp [grid]
    have h : tile (0 : Fin n → ℤ) = cube n := by ext x; simp [tile, h0]
    rw [← h]
    exact tile_measurable _
  rw [← integral_indicator (tile_measurable k), ← integral_indicator hc]
  rw [← integral_add_left_eq_self (Set.indicator (tile k) g) (grid k)]
  apply integral_congr_ae
  filter_upwards with x
  have hx : grid k + x ∈ tile k ↔ x ∈ cube n := by simp [tile]
  by_cases h : x ∈ cube n
  · rw [Set.indicator_of_mem (hx.mpr h), Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (mt hx.mp h), Set.indicator_of_notMem h]

theorem period_integral {n : ℕ} (g : (Fin n → ℝ) → ℂ) (hg : Integrable g) :
    (∫ x in cube n, periodSum g x) = ∫ x, g x := by
  have hs := hasSum_integral_iUnion (fun k : Fin n → ℤ => tile_measurable k)
    (tile_disjoint n) hg.norm.integrableOn
  have hi : ∀ k : Fin n → ℤ, Integrable (fun x => g (grid k + x)) (volume.restrict (cube n)) :=
    fun k => (hg.comp_add_left (grid k)).integrableOn
  have hsum : Summable (fun k : Fin n → ℤ => ∫ x in cube n, ‖g (grid k + x)‖) := by
    exact hs.summable.congr (tile_integral (fun x => ‖g x‖))
  unfold periodSum
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  conv_rhs => rw [← setIntegral_univ, ← tile_cover n,
    integral_iUnion tile_measurable (tile_disjoint n) hg.integrableOn]
  exact tsum_congr fun k => (tile_integral g k).symm

theorem character_formula {n : ℕ} (m : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier (-m) (project x) = phase (-(∑ i, x i * (m i : ℝ))) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, project, fourier_coe_apply,
    Pi.neg_apply, Int.cast_neg, Complex.ofReal_one, div_one, phase, Complex.ofReal_neg,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, ← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem coeff_period {n : ℕ} (f : (Fin n → ℝ) → ℂ) (hf : Integrable f)
    (P : C(UnitAddTorus (Fin n), ℂ)) (hP : ∀ x, P (project x) = periodSum f x)
    (m : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff P m =
      ∫ x, f x * phase (-(∑ i, x i * (m i : ℝ))) := by
  let g := fun x => f x * UnitAddTorus.mFourier (-m) (project x)
  have hg : Integrable g := by
    refine hf.norm.mono' (hf.aestronglyMeasurable.mul
      ((UnitAddTorus.mFourier (-m)).continuous.comp projection_quotient.continuous).aestronglyMeasurable) ?_
    filter_upwards with x
    dsimp only [g]
    rw [norm_mul]
    have h := (UnitAddTorus.mFourier (-m)).norm_coe_le_norm (project x)
    rw [UnitAddTorus.mFourier_norm] at h
    exact mul_le_of_le_one_right (norm_nonneg _) h
  simp_rw [← character_formula]
  rw [UnitAddTorus.mFourierCoeff_eq_integral P m 0, ← period_integral g hg]
  simp only [Pi.zero_apply, zero_add]
  apply integral_congr_ae
  filter_upwards with x
  change UnitAddTorus.mFourier (-m) (project x) • P (project x) = periodSum g x
  rw [hP, smul_eq_mul, mul_comm, periodSum, ← tsum_mul_right]
  apply tsum_congr
  intro k
  have h : project (grid k + x) = project x := by
    simpa [add_comm] using (grid_project k (grid k + x)).symm
  rw [show g (grid k + x) = f (grid k + x) * UnitAddTorus.mFourier (-m) (project (grid k + x)) from rfl, h]

def diagonal {n : ℕ} (s : ℝ) : UnitAddTorus (Fin n) := project (fun _ => s)

def meanShift {n : ℕ} (P : C(UnitAddTorus (Fin n), ℂ)) : C(UnitAddTorus (Fin n), ℂ) :=
  ⟨fun x => ∫ s in Set.Icc (0:ℝ) 1, P (x - diagonal s), by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    unfold diagonal
    exact P.continuous.comp (continuous_fst.sub
      (projection_quotient.continuous.comp (continuous_pi fun _ => continuous_snd)))⟩

-- The Fourier series uses probability Haar measure. On the unit circle
-- this agrees with the standard measure, which is defined with a scale factor.
def torusMeasure (n : ℕ) : Measure (UnitAddTorus (Fin n)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

theorem torusMeasure_eq (n : ℕ) : torusMeasure n = volume := by
  change torusMeasure n = Measure.pi (fun _ : Fin n => (volume : Measure (AddCircle (1:ℝ))))
  simp [AddCircle.volume_eq_smul_haarAddCircle, torusMeasure]

theorem shift_coeff {n : ℕ} (P : C(UnitAddTorus (Fin n), ℂ)) (m : Fin n → ℤ)
    (z : UnitAddTorus (Fin n)) :
    (∫ x, UnitAddTorus.mFourier (-m) x * P (x - z)) =
      UnitAddTorus.mFourier (-m) z * UnitAddTorus.mFourierCoeff P m := by
  let F := UnitAddTorus.mFourier (-m)
  have h : ∀ x, F (x + z) = F z * F x := by
    intro x
    simp only [F, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    -- The character of a sum of arguments is the product of their characters.
    simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
    exact mul_comm _ _
  rw [← integral_add_right_eq_self (fun x => F x * P (x - z)) z]
  simp only [add_sub_cancel_right, h, mul_assoc, integral_const_mul]
  simp only [UnitAddTorus.mFourierCoeff, F, smul_eq_mul]
  rw [← torusMeasure_eq n]
  rfl

theorem diagonal_char {n : ℕ} (m : Fin n → ℤ) :
    (∫ s in Set.Icc (0:ℝ) 1, UnitAddTorus.mFourier (-m) (diagonal s)) =
      if ∑ i, m i = 0 then 1 else 0 := by
  let k := ∑ i, m i
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have h (s : ℝ) : UnitAddTorus.mFourier (-m) (diagonal s) =
      Complex.exp ((-(2 * Real.pi * Complex.I * (k : ℂ))) * s) := by
    rw [diagonal, character_formula, phase, ← Finset.mul_sum]
    simp only [k, Int.cast_sum, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_intCast]
    congr 1
    ring
  simp_rw [h]
  change _ = if k = 0 then 1 else 0
  by_cases hk : k = 0
  · simp [hk]
  rw [if_neg hk, integral_exp_mul_complex (by
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero) this))]
  have he : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ))) = 1 := by
    rw [Complex.exp_neg, mul_comm, Complex.exp_int_mul]
    simp [Complex.exp_two_pi_mul_I]
  simp [he]

theorem mean_coeff {n : ℕ} (P : C(UnitAddTorus (Fin n), ℂ)) (m : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (meanShift P) m =
      if ∑ i, m i = 0 then UnitAddTorus.mFourierCoeff P m else 0 := by
  let f := fun (x : UnitAddTorus (Fin n)) (s : ℝ) =>
    UnitAddTorus.mFourier (-m) x * P (x - diagonal s)
  have hf : Integrable (Function.uncurry f) (volume.prod (volume.restrict (Set.Icc 0 1))) := by
    rw [show (volume : Measure (UnitAddTorus (Fin n))) = volume.restrict Set.univ from
      Measure.restrict_univ.symm, Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (isCompact_univ.prod isCompact_Icc)
    apply Continuous.continuousOn
    exact ((UnitAddTorus.mFourier (-m)).continuous.comp continuous_fst).mul
      (P.continuous.comp (continuous_fst.sub
        (projection_quotient.continuous.comp (continuous_pi fun _ => continuous_snd))))
  calc
    _ = ∫ x, ∫ s in Set.Icc (0:ℝ) 1, f x s := by
      simp only [UnitAddTorus.mFourierCoeff, meanShift, ContinuousMap.coe_mk, smul_eq_mul,
        f, integral_const_mul]
      rw [← torusMeasure_eq n]
      rfl
    _ = ∫ s in Set.Icc (0:ℝ) 1, ∫ x, f x s := integral_integral_swap hf
    _ = (∫ s in Set.Icc (0:ℝ) 1, UnitAddTorus.mFourier (-m) (diagonal s)) *
        UnitAddTorus.mFourierCoeff P m := by simp_rw [f, shift_coeff, integral_mul_const]
    _ = _ := by rw [diagonal_char]; split <;> simp

theorem mean_value {n : ℕ} (P : C(UnitAddTorus (Fin n), ℂ))
    (h : ∀ m : Fin n → ℤ, m ≠ 0 → (∑ i, m i) = 0 → UnitAddTorus.mFourierCoeff P m = 0) :
    meanShift P 0 = UnitAddTorus.mFourierCoeff P 0 := by
  have he : UnitAddTorus.mFourierCoeff (meanShift P) =
      fun m => if m = 0 then UnitAddTorus.mFourierCoeff P 0 else 0 := by
    funext m
    rw [mean_coeff]
    by_cases hm : m = 0
    · simp [hm]
    rw [if_neg hm]
    split
    · exact h m hm ‹_›
    · rfl
  have hs : Summable (UnitAddTorus.mFourierCoeff (meanShift P)) := by
    rw [he]
    exact (hasSum_ite_eq 0 _).summable
  have ht := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs 0).tsum_eq
  rw [← ht, he]
  simp [UnitAddTorus.mFourier_zero]

theorem diagonal_sampling {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ)
    (h : ∀ m : Fin n → ℤ, m ≠ 0 → (∑ i, m i) = 0 →
      (∫ x, scaled η x * phase (-(∑ i, x i * (m i : ℝ)))) = 0) :
    (∫ s in (0:ℝ)..1, ∑' k : Fin n → ℤ, scaled η (grid k - fun _ => s)) =
      ∫ x, scaled η x := by
  have hc : Continuous (scaled η) :=
    (η.continuous.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp (continuous_density.comp (by fun_prop)))
  obtain ⟨b, hb, hb'⟩ := grid_bound η
  obtain ⟨P, hP⟩ := period_lift (scaled η) hc
    ⟨fun k => b k * n.factorial, hb.mul_right _, fun k u hu => by
      rw [scaled, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hb' k u hu) (density_bound _) (abs_nonneg _)
        ((norm_nonneg _).trans (hb' k u hu))⟩
  have hm := mean_value P (fun m hm hs => (coeff_period _ (scaled_integrable η) P hP m).trans
    (h m hm hs))
  rw [coeff_period _ (scaled_integrable η) P hP] at hm
  simp [phase] at hm
  rw [← hm, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards with s
  rw [zero_sub, diagonal, ← show project (-(fun _ : Fin n => s)) = -project (fun _ => s) by
    funext i
    exact AddCircle.coe_neg (p := (1:ℝ)) (x := s), hP]
  simp [periodSum, sub_eq_add_neg]

theorem phase_norm (r : ℝ) : ‖phase r‖ = 1 := by
  convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi * r) using 1
  simp [phase]

theorem phase_add (r s : ℝ) : phase (r+s) = phase r * phase s := by
  unfold phase
  rw [← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

theorem phase_sum {n : ℕ} (r : Fin n → ℝ) : phase (∑ i, r i) = ∏ i, phase (r i) := by
  unfold phase
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]

theorem phase_sinc (r : ℝ) :
    (∫ t in Set.Ioc (-(1/2:ℝ)) (1/2), phase (r * t)) =
      (Real.sinc (Real.pi * r) : ℂ) := by
  rw [← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
  by_cases hr : r = 0
  · norm_num [hr, phase]
  let c := 2 * Real.pi * r
  have hc : c ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' hr
  have he : (fun t : ℝ => phase (r * t)) = fun t => Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) := by
    funext t
    simp [phase, c, mul_assoc]
  rw [he, intervalIntegral.integral_comp_mul_left (f := fun t : ℝ => Complex.exp (t * Complex.I)) hc]
  rw [show c * -(1/2) = -(Real.pi * r) by unfold c; ring,
      show c * (1/2) = Real.pi * r by unfold c; ring, integral_exp_mul_I_eq_sinc]
  rw [Complex.real_smul, Complex.ofReal_inv]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  apply (inv_mul_eq_iff_eq_mul₀ hc').mpr
  unfold c
  push_cast
  ring

def band (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Ioc (-(1/2:ℝ)) (1/2))

def frequency {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Fin n → ℤ)
    (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => 2 * (m i : ℝ) + u i - u (σ.symm i)

theorem zero_frequency {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ) (hη : Allowed η)
    (σ : Equiv.Perm (Fin n)) (m : Fin n → ℤ) (hm : m ≠ 0)
    (hs : (∑ i, m i) = 0) (u : Fin n → ℝ) (hu : ∀ i, |u i| ≤ 1/2) :
    spectrum η (frequency σ m u) = 0 := by
  rcases hη with h | ⟨_, h⟩
  · subst n
    apply (hm (funext fun i => ?_)).elim
    rw [Subsingleton.elim i (0 : Fin 1)]
    simpa using hs
  by_contra hn
  have hsum : (∑ i, frequency σ m u i) = 0 := by
    simp only [frequency, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Int.cast_sum, hs, Int.cast_zero, mul_zero, zero_add, Equiv.sum_comp, sub_self]
  have hl := (h _ (subset_closure hn)).resolve_left (not_not.mpr hsum)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  let v := frequency σ m u
  have hi' : 1 ≤ |v i| := by
    have he : 1 ≤ |(m i : ℝ)| := by
      have : 1 ≤ |m i| := by
        change m i ≠ 0 at hi
        exact Int.add_one_le_of_lt (abs_pos.mpr hi)
      exact_mod_cast this
    have hx := abs_le.mp (hu i)
    have hy := abs_le.mp (hu (σ.symm i))
    change 1 ≤ |2 * (m i : ℝ) + u i - u (σ.symm i)|
    rcases le_total 0 (m i : ℝ) with hpos | hneg
    · rw [abs_of_nonneg hpos] at he
      exact (le_abs_self _).trans' (by linarith)
    · rw [abs_of_nonpos hneg] at he
      exact (neg_le_abs _).trans' (by linarith)
  have he : (∑ j ∈ Finset.univ.erase i, v j) = -v i := by
    have ht := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
    change (∑ i, v i) = 0 at hsum
    linarith
  have ha := Finset.abs_sum_le_sum_abs v (Finset.univ.erase i)
  rw [he, abs_neg] at ha
  have ht := Finset.add_sum_erase Finset.univ (fun j => |v j|) (Finset.mem_univ i)
  change (∑ j, |v j|) < 2 at hl
  linarith

theorem perm_integral {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (∏ i, (Real.sinc (Real.pi * (x (σ i) - x i)) : ℂ)) =
      ∫ u, phase (∑ i, (x (σ i) - x i) * u i) ∂band n := by
  simp_rw [phase_sum, ← phase_sinc]
  exact (integral_fintype_prod_eq_prod (fun i t => phase ((x (σ i) - x i) * t))).symm

theorem perm_frequency {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Fin n → ℤ)
    (x u : Fin n → ℝ) :
    phase (-(∑ i, x i * (frequency σ m u i))) =
      phase (-(∑ i, x i * (2 * (m i : ℝ)))) * phase (∑ i, (x (σ i) - x i) * u i) := by
  rw [← phase_add]
  congr 1
  have h : (∑ i, x i * u (σ.symm i)) = ∑ i, x (σ i) * u i := by
    rw [← Equiv.sum_comp σ (fun i => x i * u (σ.symm i))]
    simp
  simp only [frequency, mul_sub, mul_add, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, h]
  ring

theorem term_zero {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ) (hη : Allowed η)
    (σ : Equiv.Perm (Fin n)) (m : Fin n → ℤ) (hm : m ≠ 0) (hs : (∑ i, m i) = 0) :
    (∫ x : Fin n → ℝ, η x * phase (-(∑ i, x i * (2 * (m i : ℝ)))) *
      ∏ i, (Real.sinc (Real.pi * (x (σ i) - x i)) : ℂ)) = 0 := by
  have : IsFiniteMeasure (band n) := by unfold band; infer_instance
  let f := fun (x u : Fin n → ℝ) => η x * phase (-(∑ i, x i * frequency σ m u i))
  have hc : Continuous (Function.uncurry f) := by
    unfold f frequency phase
    fun_prop
  have hf : Integrable (Function.uncurry f) (volume.prod (band n)) := by
    have h : Integrable (fun _ : Fin n → ℝ => (1:ℝ)) (band n) := by
      unfold band
      exact integrable_const _
    refine (η.integrable.norm.mul_prod h).mono' hc.aestronglyMeasurable ?_
    filter_upwards with p
    simp [Function.uncurry, f, phase_norm]
  have hu : ∀ᵐ u ∂band n, ∀ i, |u i| ≤ 1/2 := by
    rw [ae_all_iff]
    intro i
    have h : ∀ᵐ t ∂volume.restrict (Set.Ioc (-(1/2:ℝ)) (1/2)), |t| ≤ 1/2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact abs_le.mpr ⟨ht.1.le, ht.2⟩
    exact (Measure.tendsto_eval_ae_ae (i := i)
      (μ := fun _ : Fin n => volume.restrict (Set.Ioc (-(1/2:ℝ)) (1/2)))).eventually h
  calc
    _ = ∫ x, ∫ u, f x u ∂band n := by
      apply integral_congr_ae
      filter_upwards with x
      simp_rw [f, perm_frequency, perm_integral, ← mul_assoc, integral_const_mul]
    _ = ∫ u, (∫ x, f x u) ∂band n := integral_integral_swap hf
    _ = 0 := by
      apply integral_eq_zero_of_ae (μ := band n)
      filter_upwards [hu] with u h
      exact zero_frequency η hη σ m hm hs u h

theorem no_alias {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ) (hη : Allowed η)
    (m : Fin n → ℤ) (hm : m ≠ 0) (hs : (∑ i, m i) = 0) :
    (∫ x, scaled η x * phase (-(∑ i, x i * (m i : ℝ)))) = 0 := by
  let g := fun x : Fin n → ℝ => η x * phase (-(∑ i, x i * (2 * (m i : ℝ)))) * (density x : ℂ)
  have he : (fun x => scaled η x * phase (-(∑ i, x i * (m i : ℝ)))) =
      fun x => g ((2 : ℝ)⁻¹ • x) := by
    funext x
    have h : (2:ℝ)⁻¹ • x = x / 2 := by ext i; simp [div_eq_mul_inv, mul_comm]
    rw [h]
    dsimp only [scaled, g]
    rw [mul_right_comm]
    congr 4
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.div_apply]
    ring
  rw [he, Measure.integral_comp_smul]
  suffices (∫ x, g x) = 0 by rw [this, smul_zero]
  let term := fun (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) =>
    (Equiv.Perm.sign σ : ℂ) * (η x * phase (-(∑ i, x i * (2 * (m i : ℝ)))) *
      ∏ i, (Real.sinc (Real.pi * (x (σ i) - x i)) : ℂ))
  have hi : ∀ σ, Integrable (term σ) := by
    intro σ
    have hc : Continuous (fun x : Fin n → ℝ =>
        phase (-(∑ i, x i * (2 * (m i : ℝ)))) *
          ∏ i, (Real.sinc (Real.pi * (x (σ i) - x i)) : ℂ)) := by
      unfold phase
      fun_prop
    refine Integrable.const_mul ?_ _
    simp_rw [mul_assoc]
    refine η.integrable.norm.mono' (η.continuous.mul hc).aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_mul, norm_mul, phase_norm, one_mul, norm_prod]
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sinc_le_one _
  have ht : g = fun x => ∑ σ, term σ x := by
    funext x
    simp only [g, density, Matrix.det_apply', Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_prod, Complex.ofReal_intCast, Finset.mul_sum, term, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  rw [ht, integral_finsetSum _ (fun σ _ => hi σ)]
  apply Finset.sum_eq_zero
  intro σ _
  dsimp only [term]
  rw [integral_const_mul, term_zero η hη σ m hm hs, mul_zero]

theorem sampling {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ) (hη : Allowed η) :
    (∫ s in (0:ℝ)..1, ∑' k : Fin n → ℤ, (2 : ℂ)⁻¹ ^ n *
      (density (grid k / 2) : ℂ) * η ((grid k - fun _ => s) / 2)) =
      ∫ x, η x * (density x : ℂ) := by
  let g := fun x => η x * (density x : ℂ)
  have he : scaled η = fun x => g ((2 : ℝ)⁻¹ • x) := by
    funext x
    have h : (2:ℝ)⁻¹ • x = x / 2 := by ext i; simp [div_eq_mul_inv, mul_comm]
    rw [h]
    rfl
  have h := diagonal_sampling η (no_alias η hη)
  rw [he, Measure.integral_comp_smul] at h
  calc
    _ = (2 : ℂ)⁻¹ ^ n * (∫ s in (0:ℝ)..1,
          ∑' k : Fin n → ℤ, g ((2 : ℝ)⁻¹ • (grid k - fun _ => s))) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      have hh : (2:ℝ)⁻¹ • (grid k - fun _ => s) = (grid k - fun _ => s) / 2 := by
        ext i
        simp [div_eq_mul_inv, mul_comm]
      have hd : density ((grid k - fun _ => s) / 2) = density (grid k / 2) := by
        unfold density
        congr 1
        ext i j
        simp [sub_div]
      rw [hh]
      dsimp only [g]
      rw [hd]
      ring
    _ = _ := by
      rw [h]
      simp [Complex.real_smul, inv_pow, abs_pow, g]

theorem phase_diff (a b : ℝ) : phase (a - b) = phase a * star (phase b) := by
  rw [sub_eq_add_neg, phase_add]
  congr 1
  rw [phase, phase, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, map_ofNat]
  congr 1
  ring

theorem phase_integral (r : ℝ) (d : ℝ) (hd : 0 < d) :
    (∫ t in Set.Ioc (-d) d, phase (r * t)) =
      (2 * d : ℝ) • (Real.sinc (Real.pi * (2*d*r)) : ℂ) := by
  rw [← intervalIntegral.integral_of_le (by linarith : -d ≤ d)]
  by_cases hr : r = 0
  · simp [hr, phase, Complex.real_smul, two_mul]
  let c := 2 * Real.pi * r
  have hc : c ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' hr
  have he : (fun t : ℝ => phase (r * t)) = fun t => Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) := by
    funext t
    simp [phase, c, mul_assoc]
  rw [he, intervalIntegral.integral_comp_mul_left (f := fun t : ℝ => Complex.exp (t * Complex.I)) hc,
    mul_neg, integral_exp_mul_I_eq_sinc, show c*d = Real.pi * (2*d*r) by unfold c; ring]
  rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_inv]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  apply (inv_mul_eq_iff_eq_mul₀ hc').mpr
  unfold c
  push_cast
  ring

def quadratic {ι : Type*} [Fintype ι] (x : ι → ℤ) (v : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, v i * v j * (phase (((x i : ℝ) - (x j : ℝ)) * t)).re

theorem quadratic_nonneg {ι : Type*} [Fintype ι] (x : ι → ℤ) (v : ι → ℝ) (t : ℝ) :
    0 ≤ quadratic x v t := by
  let z := fun i => (v i : ℂ) * phase ((x i : ℝ) * t)
  have he : quadratic x v t = Complex.normSq (∑ i, z i) := by
    rw [← Complex.ofReal_re (Complex.normSq (∑ i, z i)), ← Complex.mul_conj]
    simp only [quadratic, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [sub_mul, phase_diff]
    simp only [z, Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [← Complex.re_ofReal_mul]
    congr 1
    push_cast
    ring
  rw [he]
  exact Complex.normSq_nonneg _

theorem quadratic_integral {ι : Type*} [Fintype ι] (x : ι → ℤ) (v : ι → ℝ)
    (d : ℝ) (hd : 0 < d) :
    (∫ t in Set.Ioc (-d) d, quadratic x v t) =
      ∑ i, ∑ j, v i * v j * (2*d * Real.sinc (Real.pi * (2*d*((x i : ℝ) - (x j : ℝ))))) := by
  unfold quadratic
  rw [integral_finsetSum _ (fun i _ => Continuous.integrableOn_Ioc (by unfold phase; fun_prop))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => Continuous.integrableOn_Ioc (by unfold phase; fun_prop))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]
  have h : IntegrableOn (fun t => phase (((x i : ℝ) - (x j : ℝ)) * t)) (Set.Ioc (-d) d) :=
    Continuous.integrableOn_Ioc (by unfold phase; fun_prop)
  have hi : (∫ t in Set.Ioc (-d) d, (phase (((x i : ℝ) - (x j : ℝ)) * t)).re) =
      (∫ t in Set.Ioc (-d) d, phase (((x i : ℝ) - (x j : ℝ)) * t)).re := integral_re h
  rw [hi, phase_integral _ d hd]
  simp [Complex.real_smul]

def kernel {ι : Type*} (x : ι → ℤ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Real.sinc (Real.pi * ((x i : ℝ) - (x j : ℝ)) / 2) / 2

theorem kernel_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℤ)
    (hx : Function.Injective x) :
    (kernel x).PosSemidef ∧ (1 - kernel x).PosSemidef := by
  have hK : (kernel x).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, kernel, Matrix.of_apply]
    rw [show (x j : ℝ) - x i = -((x i : ℝ) - x j) by ring, mul_neg, neg_div, Real.sinc_neg]
  have ha (v : ι → ℝ) :
      (∫ t in Set.Ioc (-(1/4:ℝ)) (1/4), quadratic x v t) = dotProduct v (Matrix.mulVec (kernel x) v) := by
    rw [quadratic_integral x v _ (by norm_num), dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [kernel, Matrix.of_apply]
    rw [show Real.pi * (2 * (1/4) * ((x i : ℝ) - x j)) =
      Real.pi * ((x i : ℝ) - x j) / 2 by ring]
    ring
  have hb (v : ι → ℝ) :
      (∫ t in Set.Ioc (-(1/2:ℝ)) (1/2), quadratic x v t) = dotProduct v v := by
    rw [quadratic_integral x v _ (by norm_num), dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · norm_num
    · intro j _ hji
      have h : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hji.symm)
      have h' : Real.pi * ((x i : ℝ) - x j) ≠ 0 :=
        mul_ne_zero Real.pi_ne_zero (by exact_mod_cast h)
      norm_num only [mul_one, one_mul, show (2:ℝ) * (1/2) = 1 by norm_num]
      rw [Real.sinc_of_ne_zero h', ← Int.cast_sub, mul_comm Real.pi, Real.sin_int_mul_pi]
      simp
    · simp
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hK fun v => ?_
    rw [star_trivial, ← ha]
    exact integral_nonneg (quadratic_nonneg x v)
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub hK) fun v => ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg, ← ha, ← hb]
    apply setIntegral_mono_set (Continuous.integrableOn_Ioc (by unfold quadratic phase; fun_prop))
      (Eventually.of_forall (quadratic_nonneg x v))
    exact Filter.Eventually.of_forall fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

open Matrix

theorem contraction {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (h : K.PosSemidef) (h' : (1-K).PosSemidef) (x : ι → ℝ) :
    let y := ((2:ℝ) • K - 1) *ᵥ x
    y ⬝ᵥ y ≤ x ⬝ᵥ x := by
  let A := (2:ℝ) • K - 1
  let y := A *ᵥ x
  have hA : Aᵀ = A := by
    have ht : Kᵀ = K := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
    simp [A, ht]
  have hmin (v : ι → ℝ) : -(v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
    have ht := h.dotProduct_mulVec_nonneg v
    rw [star_trivial] at ht
    rw [show A = (2:ℝ) • K - 1 from rfl, sub_mulVec, one_mulVec, smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  have hmax (v : ι → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ v := by
    have ht := h'.dotProduct_mulVec_nonneg v
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at ht
    rw [show A = (2:ℝ) • K - 1 from rfl, sub_mulVec, one_mulVec, smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  have ht : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ y := by
    rw [← hA, dotProduct_transpose_mulVec]
  have h₁ := hmax (x+y)
  have h₂ := hmin (x-y)
  simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub, show A *ᵥ x = y from rfl, ht] at h₁ h₂
  change y ⬝ᵥ y ≤ x ⬝ᵥ x
  linarith

theorem det_contract {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h : ∀ x, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ x) :
    0 ≤ (1 + A).det := by
  let f := fun t : ℝ => (1 + t • A).det
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = 1 := by simp [f]
  have h1 : f 1 = (1+A).det := by simp [f]
  by_contra hn
  have hp : f 1 < 0 := by rw [h1]; exact lt_of_not_ge hn
  obtain ⟨t, ht, htz⟩ := isPreconnected_Icc.intermediate_value
    (Set.right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))
    (Set.left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨hp.le, by rw [h0]; norm_num⟩)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun he => by rw [he] at htz; exact hp.ne htz)
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htz
  rw [add_mulVec, one_mulVec, smul_mulVec] at hz
  have hv' : v = -(t • (A *ᵥ v)) := eq_neg_of_add_eq_zero_left hz
  have hd : 0 < v ⬝ᵥ v := by simpa using dotProduct_self_star_pos_iff.mpr hv
  have he : v ⬝ᵥ v = t^2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
    calc
      v ⬝ᵥ v = (-(t • (A *ᵥ v))) ⬝ᵥ (-(t • (A *ᵥ v))) := by rw [← hv']
      _ = _ := by simp [smul_dotProduct, dotProduct_smul, pow_two, mul_assoc]
  have hw := mul_le_mul_of_nonneg_left (h v) (sq_nonneg t)
  have ht' : t^2 < 1 := by nlinarith [ht.1]
  nlinarith [mul_lt_mul_of_pos_right ht' hd]

def weight {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (b : ι → Bool) : ℝ :=
  (Matrix.of fun i j => if b i then K i j else (1 - K) i j).det

theorem weight_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (h : K.PosSemidef) (h' : (1 - K).PosSemidef) (b : ι → Bool) :
    0 ≤ weight K b := by
  let d := fun i => if b i then (1:ℝ) else -1
  let A := (2:ℝ) • K - 1
  have hs (x : ι → ℝ) : ((Matrix.diagonal d * A) *ᵥ x) ⬝ᵥ ((Matrix.diagonal d * A) *ᵥ x) ≤ x ⬝ᵥ x := by
    rw [← mulVec_mulVec]
    refine le_trans (le_of_eq ?_) (contraction K h h' x)
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_diagonal]
    cases hi : b i <;> simp [d, hi, A]
  have he : (Matrix.of fun i j => if b i then K i j else (1 - K) i j) =
      (1/2:ℝ) • (1 + Matrix.diagonal d * A) := by
    ext i j
    cases hi : b i <;> simp [A, d, hi, Matrix.diagonal_mul] <;> ring
  rw [weight, he, det_smul]
  exact mul_nonneg (by positivity) (det_contract _ hs)

def rowChoice {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℝ) (i j : ι) (b : Bool) : ℝ :=
  if b then K i j else (1 - K) i j

theorem choice_det {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (p : ι → Prop)
    [DecidablePred p] :
    ∑ b : ι → Bool, weight K b * (if ∀ i, p i → b i = true then 1 else 0) =
      (Matrix.of fun i j => if p i then K i j else (1 : Matrix ι ι ℝ) i j).det := by
  let F := fun i j b => rowChoice K i j b * (if p i → b = true then 1 else 0)
  have he (b : ι → Bool) (σ : Equiv.Perm ι) :
      (∏ i, rowChoice K (σ i) i (b (σ i))) * (if ∀ i, p i → b i = true then 1 else 0) =
        ∏ i, F (σ i) i (b (σ i)) := by
    simp only [F, Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ i, p i → b i = true
    · rw [if_pos h]
      exact (Finset.prod_eq_one fun i _ => if_pos (h (σ i))).symm
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hi, hb⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) (by simp [hi, hb])).symm
  simp only [weight, det_apply', Matrix.of_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [show ∀ b : ι → Bool, (∏ i, if b (σ i) then K (σ i) i else (1-K) (σ i) i) *
    (if ∀ i, p i → b i = true then 1 else 0) = ∏ i, F (σ i) i (b (σ i)) from fun b => he b σ]
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl Bool))]
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, Equiv.symm_apply_apply]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : p (σ i) <;> simp [F, rowChoice, h]

theorem choice_minor {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    {n : ℕ} (e : Fin n → ι) (he : Function.Injective e) :
    (Matrix.of fun i j => if i ∈ Set.range e then K i j else (1 : Matrix ι ι ℝ) i j).det =
      (K.submatrix e e).det := by
  let M := Matrix.of fun i j => if i ∈ Set.range e then K i j else (1 : Matrix ι ι ℝ) i j
  have h : ∀ i, i ∉ Set.range e → ∀ j, j ∈ Set.range e → M i j = 0 := by
    intro i hi j hj
    have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp only [M, Matrix.of_apply, if_neg hi, Matrix.one_apply, if_neg hne]
  rw [M.twoBlockTriangular_det (fun i => i ∈ Set.range e) h]
  have h0 : M.toSquareBlockProp (fun i => i ∉ Set.range e) = 1 := by
    ext i j
    simp only [Matrix.toSquareBlockProp, Matrix.toBlock, Matrix.submatrix_apply, M,
      Matrix.of_apply, if_neg i.property, Matrix.one_apply, Subtype.ext_iff]
  rw [h0, det_one, mul_one]
  let r : Fin n ≃ {i : ι // i ∈ Set.range e} := Equiv.ofInjective e he
  letI : Fintype {i : ι // i ∈ Set.range e} := Subtype.fintype (fun i => i ∈ Set.range e)
  refine (det_submatrix_equiv_self (m := {i : ι // i ∈ Set.range e}) r
    (M.toSquareBlockProp (fun i => i ∈ Set.range e))).symm.trans ?_
  congr 1
  ext i j
  simp only [M, Matrix.toSquareBlockProp, Matrix.toBlock, Matrix.submatrix_apply,
    Matrix.of_apply, if_pos (r i).property]
  rfl

theorem weight_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) :
    ∑ b, weight K b = 1 := by
  have h := choice_det K (fun _ => False)
  simp only [false_implies, implies_true, if_true, mul_one, if_false] at h
  exact h.trans (det_one)

theorem weight_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    {n : ℕ} (e : Fin n → ι) (he : Function.Injective e) :
    ∑ b, weight K b * (if ∀ i, b (e i) = true then 1 else 0) =
      (K.submatrix e e).det := by
  rw [← choice_minor K e he, ← choice_det]
  apply Finset.sum_congr rfl
  intro b _
  have h : (∀ i, b (e i) = true) ↔ (∀ i, i ∈ Set.range e → b i = true) := by
    constructor
    · rintro h _ ⟨i, rfl⟩
      exact h i
    · exact fun h i => h _ ⟨i, rfl⟩
  simp only [h]

def energy (m : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, (1/2:ℝ)^i * (x i)^2

theorem energy_bound (m i : ℕ) (x : ℕ → ℝ) (hi : i < m) :
    (1/2:ℝ)^i * (x i)^2 ≤ energy m x :=
  Finset.single_le_sum (f := fun j => (1/2:ℝ)^j * (x j)^2)
    (fun j _ => by positivity) (Finset.mem_range.mpr hi)

theorem step_choice {B : Type} [Fintype B] (w : B → ℝ)
    (hw : ∀ b, 0 ≤ w b) (hs : ∑ b, w b = 1) (d : B → ℕ → ℝ)
    (hc : ∀ i, ∑ b, w b * d b i = 0) (m : ℕ) (x : ℕ → ℝ) (R : ℝ)
    (hb : ∀ b i, |d b i| ≤ R) :
    ∃ b, energy m (x + d b) ≤ energy m x + 2 * R^2 := by
  have hcoord (i : ℕ) : (∑ b, w b * (x i + d b i)^2) ≤ (x i)^2 + R^2 := by
    calc
      _ ≤ ∑ b, w b * ((x i)^2 + 2 * x i * d b i + R^2) := by
        apply Finset.sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_left _ (hw b)
        have h := pow_le_pow_left₀ (abs_nonneg _) (hb b i) 2
        rw [sq_abs] at h
        nlinarith
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        have he : (∑ b, w b * (2 * x i * d b i)) = 0 := by
          rw [← show (2 * x i) * ∑ b, w b * d b i = ∑ b, w b * (2 * x i * d b i) by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            ring, hc, mul_zero]
        rw [he, hs]
        ring
  have hsum : (∑ i ∈ Finset.range m, (1/2:ℝ)^i) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    have h : 0 ≤ (1/2:ℝ)^m := by positivity
    norm_num [div_eq_mul_inv]
    linarith
  have h : (∑ b, w b * energy m (x + d b)) ≤ energy m x + 2 * R^2 := by
    unfold energy
    simp only [Pi.add_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ i ∈ Finset.range m, (1/2:ℝ)^i * ((x i)^2 + R^2) := by
        apply Finset.sum_le_sum
        intro i _
        simp_rw [mul_left_comm (w _) ((1/2:ℝ)^i), ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hcoord i) (by positivity)
      _ ≤ _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))
  by_contra hn
  push Not at hn
  obtain ⟨b, hb'⟩ : ∃ b, 0 < w b := by
    by_contra h0
    push Not at h0
    have he : ∑ b, w b ≤ 0 := Finset.sum_nonpos fun b _ => h0 b
    linarith
  have ht := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun b => w b * (energy m x + 2 * R^2)) (g := fun b => w b * energy m (x+d b))
    (fun b _ => mul_le_mul_of_nonneg_left (hn b).le (hw b))
    ⟨b, Finset.mem_univ b, mul_lt_mul_of_pos_left (hn b) hb'⟩
  rw [← Finset.sum_mul, hs, one_mul] at ht
  exact ht.not_ge h

theorem choose_blocks (B : ℕ → Type) [∀ m, Fintype (B m)]
    (w : ∀ m, B m → ℝ) (hw : ∀ m b, 0 ≤ w m b) (hs : ∀ m, ∑ b, w m b = 1)
    (d : ∀ m, B m → ℕ → ℝ) (hc : ∀ m i, ∑ b, w m b * d m b i = 0)
    (hb : ∀ m b i, |d m b i| ≤ 3 * (m + 1 : ℝ)^2) :
    ∃ b : ∀ m, B m, ∀ i, Tendsto
      (fun M : ℕ => (∑ m ∈ Finset.range M, d m (b m) i) / (M : ℝ)^3) atTop (𝓝 0) := by
  let g := fun m b i => if i ≤ m then d m b i else 0
  have hg (m i : ℕ) : ∑ b, w m b * g m b i = 0 := by
    by_cases h : i ≤ m <;> simp [g, h, hc]
  have hg' (m : ℕ) (b : B m) (i : ℕ) : |g m b i| ≤ 3 * (m + 1 : ℝ)^2 := by
    by_cases h : i ≤ m
    · simpa [g, h] using hb m b i
    · simp [g, h]; positivity
  choose pick hp using fun m x => step_choice (w m) (hw m) (hs m) (g m) (hg m)
    (m+1) x (3 * (m + 1 : ℝ)^2) (hg' m)
  let X : ℕ → ℕ → ℝ := fun m => Nat.rec 0 (fun r y => y + g r (pick r y)) m
  let b := fun m => pick m (X m)
  have hX (M : ℕ) : X M = ∑ m ∈ Finset.range M, g m (b m) := by
    induction M with
    | zero => simp [X]
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih]
  have hE (M : ℕ) : energy M (X M) ≤ 18 * (M : ℝ)^5 := by
    induction M with
    | zero => simp [energy]
    | succ M ih =>
      have hzero : X M M = 0 := by
        rw [hX, Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro m hm
        exact if_neg (not_le.mpr (Finset.mem_range.mp hm))
      have hh : energy (M+1) (X M) = energy M (X M) := by
        simp [energy, Finset.sum_range_succ, hzero]
      have hstep : energy (M+1) (X (M+1)) ≤ energy (M+1) (X M) + 2 * (3 * (M+1:ℝ)^2)^2 :=
        hp M (X M)
      rw [hh] at hstep
      push_cast
      refine hstep.trans ((add_le_add_left ih _).trans ?_)
      have hl : (M:ℝ)^4 ≤ ((M:ℝ)+1)^4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have hm := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) M)
      linarith
  refine ⟨b, ?_⟩
  intro i
  have hlim : Tendsto (fun M : ℕ => X M i / (M : ℝ)^3) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    have hu := (tendsto_const_div_atTop_nhds_zero_nat (18 * (2 : ℝ)^i)).sqrt
    rw [Real.sqrt_zero] at hu
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hu
    filter_upwards [eventually_gt_atTop i] with M hm
    have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hm
    have h := (energy_bound M i (X M) hm).trans (hE M)
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    apply Real.sqrt_le_sqrt
    rw [div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) hM]
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (2^i : ℝ) by positivity)
    rw [← mul_assoc, ← mul_pow] at h'
    norm_num at h'
    exact (mul_le_mul_of_nonneg_right h' hM.le).trans (le_of_eq (by ring))
  let c := ∑ m ∈ Finset.range i, (d m (b m) i - g m (b m) i)
  have hc' : Tendsto (fun M : ℕ => c / (M : ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n := 3) (by decide)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [← zero_add (0:ℝ)]
  apply (hlim.add hc').congr'
  filter_upwards [eventually_ge_atTop i] with M hm
  have he : ∑ m ∈ Finset.range M, (d m (b m) i - g m (b m) i) = c := by
    symm
    apply Finset.sum_subset (Finset.range_mono hm)
    intro m _ hmi
    simp [g, Nat.le_of_not_gt (fun h => hmi (Finset.mem_range.mpr h))]
  rw [Finset.sum_sub_distrib] at he
  have hx := congrFun (hX M) i
  rw [Finset.sum_apply] at hx
  rw [← add_div]
  congr 1
  linarith

def width (m : ℕ) : ℕ := (m+1)^3 - m^3

def stage (N : ℕ) : ℕ := Nat.find (show ∃ m : ℕ, N < (m+1)^3 from
  ⟨N, by nlinarith [Nat.zero_le (N^2), Nat.zero_le (N^3)]⟩)

theorem stage_bounds (N : ℕ) : stage N ^ 3 ≤ N ∧ N < (stage N + 1)^3 := by
  have H : ∃ m : ℕ, N < (m+1)^3 :=
    ⟨N, by nlinarith [Nat.zero_le (N^2), Nat.zero_le (N^3)]⟩
  have h : N < (stage N + 1)^3 := Nat.find_spec H
  refine ⟨?_, h⟩
  by_cases hz : stage N = 0
  · simp [hz]
  have he : ¬N < ((stage N - 1) + 1)^3 :=
    Nat.find_min H (show stage N - 1 < stage N by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ stage N), not_lt] at he

theorem stage_tendsto : Tendsto stage atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (m^3)] with N hN
  by_contra! h
  have h' : (stage N + 1)^3 ≤ m^3 := Nat.pow_le_pow_left (by omega) _
  exact (stage_bounds N).2.not_ge (h'.trans hN)

theorem width_bound (m : ℕ) : (width m : ℝ) ≤ 3 * (m+1:ℝ)^2 := by
  unfold width
  rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) _)]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem transfer_error (v d : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ l, |v l| ≤ 1)
    (hd : ∀ m, |(∑ l ∈ Finset.range (width m), v (m^3 + l)) - d m| ≤ C)
    (h : Tendsto (fun M : ℕ => (∑ m ∈ Finset.range M, d m) / (M : ℝ)^3) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ l ∈ Finset.range N, v l) / (N : ℝ)) atTop (𝓝 0) := by
  let V := fun M => ∑ l ∈ Finset.range M, v l
  let D := fun M => ∑ m ∈ Finset.range M, d m
  have hs (m l : ℕ) : V (m + l) = V m + ∑ j ∈ Finset.range l, v (m + j) :=
    Finset.sum_range_add v m l
  have hinitial (M : ℕ) : |V (M^3) - D M| ≤ M * C := by
    induction M with
    | zero => simp [V, D]
    | succ M ih =>
      have he : (M+1)^3 = M^3 + width M :=
        (Nat.add_sub_of_le (Nat.pow_le_pow_left (by omega) _)).symm
      rw [he, hs, show D (M+1) = D M + d M from Finset.sum_range_succ _ _, Nat.cast_add, Nat.cast_one]
      rw [show V (M^3) + (∑ j ∈ Finset.range (width M), v (M^3 + j)) - (D M + d M) =
        (V (M^3) - D M) + ((∑ j ∈ Finset.range (width M), v (M^3 + j)) - d M) by ring]
      exact (abs_add_le _ _).trans ((add_le_add ih (hd M)).trans (by linarith))
  have ht (N : ℕ) : |V N - V (stage N ^ 3)| ≤ (width (stage N) : ℝ) := by
    let m := stage N
    have hn : m^3 ≤ N := (stage_bounds N).1
    have hm : N < (m+1)^3 := (stage_bounds N).2
    have he := hs (m^3) (N-m^3)
    rw [Nat.add_sub_of_le hn] at he
    rw [show stage N = m from rfl, he, add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range (N-m^3), (1:ℝ) := Finset.sum_le_sum fun j _ => hv _
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        exact_mod_cast (show N - m^3 ≤ width m by unfold width; omega)
  have ha : Tendsto (fun M : ℕ => |D M / (M:ℝ)^3|) atTop (𝓝 0) := by
    simpa [D] using h.abs
  have hb := tendsto_const_div_atTop_nhds_zero_nat (C + 12)
  have hu := (ha.add hb).comp stage_tendsto
  rw [zero_add] at hu
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
  filter_upwards [stage_tendsto.eventually (eventually_ge_atTop 1)] with N hN
  let M := stage N
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast hN
  have hp : 0 < (M:ℝ) := by linarith
  have hMN : (M:ℝ)^3 ≤ N := by exact_mod_cast (stage_bounds N).1
  have hNp : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hMN
  have hw : (width M : ℝ) ≤ 12 * (M:ℝ)^2 := by
    have h' : (M:ℝ) + 1 ≤ 2 * (M:ℝ) := by linarith
    have h'' := pow_le_pow_left₀ (by positivity) h' 2
    linarith [width_bound M]
  change ‖V N / (N:ℝ)‖ ≤ |D M / (M:ℝ)^3| + (C+12)/(M:ℝ)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hNp, abs_div, abs_of_pos (by positivity : 0 < (M:ℝ)^3)]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hMN).trans ?_
  have hv' : |V N| ≤ |D M| + (C+12) * (M:ℝ)^2 := by
    have h₁ := abs_add_le (V N - V (M^3)) (V (M^3) - D M)
    have h₂ := abs_add_le (V N - D M) (D M)
    rw [sub_add_sub_cancel] at h₁
    rw [sub_add_cancel] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (show (M:ℝ) ≤ (M:ℝ)^2 by nlinarith) hC
    linarith [hinitial M, ht N]
  refine (div_le_div_of_nonneg_right hv' (by positivity)).trans ?_
  apply le_of_eq
  field_simp

theorem stage_eq (m N : ℕ) (ha : m^3 ≤ N) (hb : N < (m+1)^3) : stage N = m := by
  have h := stage_bounds N
  by_contra hn
  rcases lt_or_gt_of_ne hn with h₁ | h₂
  · exact h.2.not_ge ((Nat.pow_le_pow_left h₁ 3).trans ha)
  · exact hb.not_ge ((Nat.pow_le_pow_left h₂ 3).trans h.1)

def assemble (b : ∀ m, Fin (width m) → Bool) (z : ℤ) : Bool :=
  if z < 0 then true else b (stage z.toNat)
    ⟨z.toNat - stage z.toNat ^ 3, by
      have h := stage_bounds z.toNat
      unfold width
      omega⟩

theorem assemble_eq (b : ∀ m, Fin (width m) → Bool) (m : ℕ) (i : Fin (width m)) :
    assemble b ((m^3 : ℕ) + (i : ℕ) : ℤ) = b m i := by
  have hi : m^3 + i.val < (m+1)^3 := by
    have h := i.isLt
    unfold width at h
    omega
  have he : stage (m^3 + i.val) = m := stage_eq _ _ (by omega) hi
  rw [assemble, if_neg (by omega : ¬((m^3:ℕ) + (i:ℕ) : ℤ) < 0)]
  have he' : stage ((m^3:ℕ) + (i:ℕ) : ℤ).toNat = m := by
    simpa only [← Nat.cast_add, Int.toNat_natCast] using he
  let F := fun p : Σ m, Fin (width m) => b p.1 p.2
  let z := ((m^3:ℕ) + (i:ℕ) : ℤ).toNat
  let j : Fin (width (stage z)) := ⟨z - stage z ^ 3, by
    have h := stage_bounds z
    unfold width
    omega⟩
  change F ⟨stage z, j⟩ = F ⟨m, i⟩
  apply congrArg F
  apply Sigma.ext he'
  apply (Fin.heq_ext_iff (congrArg width he')).mpr
  change z - stage z ^ 3 = i.val
  rw [show stage z = m from he']
  simp only [z, ← Nat.cast_add, Int.toNat_natCast, Nat.add_sub_cancel_left]

def hit {n : ℕ} (a : ℤ → Bool) (k : Fin n → ℤ) (l : ℕ) : ℝ :=
  if Function.Injective k ∧ ∀ i, a (k i + l) = true then 1 else 0

def moment {n : ℕ} (k : Fin n → ℤ) : ℝ := (2:ℝ)⁻¹^n * density (grid k / 2)

theorem finite_moment {n : ℕ} (k : Fin n → ℤ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℤ) (hx : Function.Injective x) (e : Fin n → ι) (l : ℤ)
    (he : ∀ i, x (e i) = k i + l) :
    ∑ b, weight (kernel x) b * (if Function.Injective k ∧ ∀ i, b (e i) = true then 1 else 0) =
      moment k := by
  have h : (kernel x).submatrix e e =
      (2:ℝ)⁻¹ • (Matrix.of fun i j =>
        Real.sinc (Real.pi * ((grid k / 2) i - (grid k / 2) j))) := by
    ext i j
    simp only [Matrix.submatrix_apply, kernel, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      he, Int.cast_add, grid, Pi.div_apply, Pi.ofNat_apply]
    rw [show Real.pi * (((k i : ℝ) + l) - ((k j : ℝ) + l)) / 2 =
      Real.pi * ((k i : ℝ) / 2 - (k j : ℝ) / 2) by ring]
    ring
  by_cases hk : Function.Injective k
  · have hinj : Function.Injective e := by
      intro i j hij
      apply hk
      exact add_right_cancel ((he i).symm.trans ((congrArg x hij).trans (he j)))
    simp only [hk, true_and]
    rw [weight_moment _ e hinj, h, det_smul, Fintype.card_fin]
    rfl
  · obtain ⟨i,j,heq,hij⟩ := Function.not_injective_iff.mp hk
    have he' : e i = e j := hx (by rw [he, he, heq])
    have hz : ((kernel x).submatrix e e).det = 0 :=
      Matrix.det_zero_of_row_eq hij (by ext a; simp [he'])
    rw [h, det_smul, Fintype.card_fin] at hz
    simpa [hk, moment, density] using hz.symm

theorem moment_bounds {n : ℕ} (k : Fin n → ℤ) : 0 ≤ moment k ∧ moment k ≤ 1 := by
  let x : Set.range k → ℤ := Subtype.val
  let e : Fin n → Set.range k := fun i => ⟨k i, i, rfl⟩
  have hx : Function.Injective x := Subtype.val_injective
  have h := finite_moment k x hx e 0 (by simp [x, e])
  have hp := kernel_bounds x hx
  rw [← h]
  constructor
  · apply Finset.sum_nonneg
    intro b _
    exact mul_nonneg (weight_nonneg _ hp.1 hp.2 b) (by split <;> norm_num)
  · conv_rhs => rw [← weight_sum (kernel x)]
    apply Finset.sum_le_sum
    intro b _
    exact mul_le_of_le_one_right (weight_nonneg _ hp.1 hp.2 b) (by split <;> norm_num)

def blockError {n : ℕ} (k : Fin n → ℤ) (m : ℕ) (b : Fin (width m) → Bool) : ℝ :=
  ∑ l ∈ Finset.range (width m),
    if h : ∀ i, 0 ≤ k i + l ∧ k i + l < (width m : ℤ) then
      (if Function.Injective k ∧ ∀ i, b ⟨(k i + l).toNat, by have := h i; omega⟩ = true
       then 1 else 0) - moment k
    else 0

theorem block_mean {n : ℕ} (k : Fin n → ℤ) (m : ℕ) :
    ∑ b, weight (kernel (fun i : Fin (width m) => (i : ℕ))) b * blockError k m b = 0 := by
  let x := fun i : Fin (width m) => ((i : ℕ) : ℤ)
  have hx : Function.Injective x := fun i j h => Fin.ext (by simp [x] at h; exact h)
  unfold blockError
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  by_cases h : ∀ i, 0 ≤ k i + l ∧ k i + l < (width m : ℤ)
  · let e : Fin n → Fin (width m) := fun i => ⟨(k i + l).toNat, by have := h i; omega⟩
    have he : ∀ i, x (e i) = k i + l := fun i => Int.toNat_of_nonneg (h i).1
    simp only [dif_pos h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weight_sum,
      one_mul]
    exact sub_eq_zero.mpr (finite_moment k x hx e l he)
  · simp [h]

theorem block_bound {n : ℕ} (k : Fin n → ℤ) (m : ℕ) (b : Fin (width m) → Bool) :
    |blockError k m b| ≤ 3 * (m+1:ℝ)^2 := by
  unfold blockError
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) ?_) ?_
  · intro l _
    have h := moment_bounds k
    split
    · split <;> rw [abs_le] <;> constructor <;> linarith
    · norm_num
  · simpa using width_bound m

theorem block_compare {n : ℕ} (k : Fin n → ℤ) (b : ∀ m, Fin (width m) → Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, |(∑ l ∈ Finset.range (width m),
      (hit (assemble b) k (m^3 + l) - moment k)) - blockError k m (b m)| ≤ C := by
  let D := ∑ i, (k i).natAbs
  refine ⟨2 * D, by positivity, ?_⟩
  intro m
  let s := Finset.range (width m)
  let t := Finset.range D ∪ Finset.Ico (width m - D) (width m)
  have hcard : t.card ≤ 2*D := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_range, Nat.card_Ico]
    omega
  unfold blockError
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun l => if l ∈ t then (1:ℝ) else 0) ?_) ?_
  · intro l hl
    have eq (h : ∀ i, 0 ≤ k i + l ∧ k i + l < (width m : ℤ)) :
        (∀ i, assemble b (k i + ↑(m^3+l)) = true) ↔
          (∀ i, b m ⟨(k i+l).toNat, by have := h i; omega⟩ = true) := by
      apply forall_congr'
      intro i
      have hi := h i
      let j : Fin (width m) := ⟨(k i+l).toNat, by omega⟩
      have he : k i + ↑(m^3+l) = ((m^3 : ℕ) + (j:ℕ) : ℤ) := by
        change k i + ↑(m^3+l) = ↑(m^3) + ((k i+l).toNat : ℤ)
        omega
      rw [he, assemble_eq]
    by_cases ht : l ∈ t
    · rw [if_pos ht]
      by_cases h : ∀ i, 0 ≤ k i + l ∧ k i + l < (width m : ℤ)
      · rw [dif_pos h]
        simp only [hit, eq h, sub_self, abs_zero, zero_le_one]
      · rw [dif_neg h, sub_zero]
        have hm := moment_bounds k
        unfold hit
        split <;> rw [abs_le] <;> constructor <;> linarith
    · rw [if_neg ht]
      have h : ∀ i, 0 ≤ k i + l ∧ k i + l < (width m : ℤ) := by
        intro i
        have hi : (k i).natAbs ≤ D := Finset.single_le_sum (f := fun i => (k i).natAbs)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [t, Finset.mem_union, Finset.mem_range, Finset.mem_Ico, not_or] at ht
        have hl' := Finset.mem_range.mp hl
        omega
      rw [dif_pos h]
      simp only [hit, eq h, sub_self, abs_zero, le_refl]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have he : (s.filter (· ∈ t)).card ≤ t.card := Finset.card_le_card fun i hi =>
      (Finset.mem_filter.mp hi).2
    exact_mod_cast he.trans hcard

theorem realize :
    ∃ a : ℤ → Bool, (∀ z : ℤ, z < 0 → a z = true) ∧
      ∀ (n : ℕ) (k : Fin n → ℤ), Tendsto
        (fun N : ℕ => (∑ l ∈ Finset.range N, hit a k l) / (N : ℝ)) atTop
        (𝓝 ((2 : ℝ)⁻¹ ^ n * density (grid k / 2))) := by
  classical
  let I := Σ n : ℕ, Fin n → ℤ
  letI : Encodable I := Encodable.ofCountable I
  let f := fun i => (Encodable.decode (α := I) i).getD ⟨0, fun _ => 0⟩
  have hf : Function.Surjective f := Encodable.surjective_decode_getD _ _
  let B := fun m => Fin (width m) → Bool
  let x := fun m (i : Fin (width m)) => ((i : ℕ) : ℤ)
  have hx (m : ℕ) : Function.Injective (x m) := fun i j h => Fin.ext (by simp [x] at h; exact h)
  let w := fun m => weight (kernel (x m))
  let d := fun m (b : B m) (i : ℕ) => blockError (f i).2 m b
  obtain ⟨b, hb⟩ := choose_blocks B w
    (fun m => weight_nonneg _ (kernel_bounds _ (hx m)).1 (kernel_bounds _ (hx m)).2)
    (fun m => weight_sum _) d (fun m i => block_mean (f i).2 m)
    (fun m c i => block_bound (f i).2 m c)
  refine ⟨assemble b, fun z hz => if_pos hz, ?_⟩
  intro n k
  obtain ⟨i, hi⟩ := hf ⟨n, k⟩
  have h := hb i
  dsimp only [d] at h
  rw [hi] at h
  obtain ⟨C, hC, he⟩ := block_compare k b
  have ha := transfer_error (fun l => hit (assemble b) k l - moment k)
    (fun m => blockError k m (b m)) C hC (fun l => by
      have hm := moment_bounds k
      unfold hit
      split <;> rw [abs_le] <;> constructor <;> linarith) he h
  have ht := ha.add (tendsto_const_nhds (x := moment k))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  <;> ring

theorem unbounded_sites (a : ℤ → Bool)
    (h : ∀ (n : ℕ) (k : Fin n → ℤ), Tendsto
      (fun N : ℕ => (∑ l ∈ Finset.range N, hit a k l) / (N : ℝ)) atTop (𝓝 (moment k))) :
    ∀ z : ℤ, ∃ y > z, a y = true := by
  intro z
  by_contra hn
  push Not at hn
  let k := fun _ : Fin 1 => (0:ℤ)
  have h0 : moment k = 1/2 := by simp [moment, density]
  have ht := h 1 k
  rw [h0] at ht
  let m := z.toNat + 1
  let C := ∑ l ∈ Finset.range m, hit a k l
  have hl := tendsto_const_div_atTop_nhds_zero_nat C
  have he : Tendsto (fun N : ℕ => (∑ l ∈ Finset.range N, hit a k l) / (N : ℝ)) atTop (𝓝 0) := by
    apply hl.congr'
    filter_upwards [eventually_ge_atTop m] with N hN
    congr 1
    apply Finset.sum_subset (Finset.range_mono hN)
    intro l _ hl
    have hs : z < (l : ℤ) := by
      have hm : m ≤ l := Nat.le_of_not_gt (fun h => hl (Finset.mem_range.mpr h))
      unfold m at hm
      omega
    apply if_neg
    intro h
    exact hn l hs (by simpa [k] using h.2 0)
  exact (by norm_num : (1/2:ℝ) ≠ 0) (tendsto_nhds_unique ht he)

theorem enumerate_sites (a : ℤ → Bool) (h₁ : ∀ z : ℤ, z < 0 → a z = true)
    (h₂ : ∀ z : ℤ, ∃ y > z, a y = true) :
    ∃ e : ℤ → ℤ, StrictMono e ∧ ∀ z, a z = true ↔ z ∈ Set.range e := by
  let X := {z : ℤ // a z = true}
  letI : Nonempty X := ⟨⟨-1, h₁ _ (by norm_num)⟩⟩
  letI : NoMaxOrder X := ⟨fun x => by
    obtain ⟨y, hy, hy'⟩ := h₂ x.val
    exact ⟨⟨y, hy'⟩, hy⟩⟩
  letI : NoMinOrder X := ⟨fun x => by
    let y := min x.val 0 - 1
    have h : y < 0 := by unfold y; linarith [min_le_right x.val 0]
    exact ⟨⟨y, h₁ _ h⟩, show y < x.val by unfold y; linarith [min_le_left x.val 0]⟩⟩
  letI : SuccOrder X := LinearLocallyFiniteOrder.succOrder X
  letI : PredOrder X := LinearLocallyFiniteOrder.predOrder X
  let r : ℤ ≃o X := (orderIsoIntOfLinearSuccPredArch (ι := X)).symm
  refine ⟨fun j => (r j).val, fun i j h => r.strictMono h, fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨j,hj⟩ := r.surjective ⟨z,hz⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  · rintro ⟨j,rfl⟩
    exact (r j).property

def shiftedHit {n : ℕ} (a : ℤ → Bool) (k : Fin n → ℤ) (l : ℤ) : ℝ :=
  if Function.Injective k ∧ ∀ i, a (k i + l) = true then 1 else 0

theorem shifted_count {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ)
    (a : ℤ → Bool) (e : ℤ → ℤ) (he : StrictMono e)
    (hr : ∀ z, a z = true ↔ z ∈ Set.range e) (l : ℤ) (s : ℝ) :
    countAt (fun j => (e j : ℝ) / 2) η ((l + s) / 2) =
      ∑' k : Fin n → ℤ, (shiftedHit a k l : ℂ) * η ((grid k - fun _ => s) / 2) := by
  let g := fun (j : Fin n → ℤ) i => e (j i) - l
  let F := fun k : Fin n → ℤ => (shiftedHit a k l : ℂ) * η ((grid k - fun _ => s) / 2)
  have hg : Function.Injective g := by
    intro j k h
    funext i
    exact he.injective (sub_left_inj.mp (congrFun h i))
  have hs : Function.support F ⊆ Set.range g := by
    intro k hk
    have hh : Function.Injective k ∧ ∀ i, a (k i + l) = true := by
      by_contra hn
      exact hk (by simp [F, shiftedHit, hn])
    choose j hj using fun i => (hr _).mp (hh.2 i)
    exact ⟨j, funext fun i => by simp [g, hj]⟩
  rw [← hg.tsum_eq hs]
  apply tsum_congr
  intro j
  have hi : Function.Injective (g j) ↔ Function.Injective j := by
    constructor
    · intro h i r hij
      exact h (by simp [g, hij])
    · intro h i r hij
      exact h (he.injective (sub_left_inj.mp hij))
  have ha : ∀ i, a (g j i + l) = true := fun i =>
    (hr _).mpr ⟨j i, by simp [g]⟩
  by_cases hj : Function.Injective j
  · have hgj : Function.Injective (g j) := hi.mpr hj
    rw [if_pos hj]
    dsimp only [F, shiftedHit]
    rw [if_pos (And.intro hgj ha), Complex.ofReal_one, one_mul]
    apply congrArg η
    funext i
    simp [grid, g]
    ring
  · simp [F, shiftedHit, hi, hj]

theorem hit_bound {n : ℕ} (a : ℤ → Bool) (k : Fin n → ℤ) (l : ℤ) :
    ‖(shiftedHit a k l : ℂ)‖ ≤ 1 := by
  unfold shiftedHit
  split <;> simp

theorem average_bound {n : ℕ} (a : ℤ → Bool) (k : Fin n → ℤ) (N : ℕ) :
    0 ≤ (∑ l ∈ Finset.range N, hit a k l) / (N:ℝ) ∧
      (∑ l ∈ Finset.range N, hit a k l) / (N:ℝ) ≤ 1 := by
  constructor
  · apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun l _ => by unfold hit; split <;> norm_num
  · by_cases h : N = 0
    · simp [h]
    apply (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    rw [one_mul]
    calc
      _ ≤ ∑ _l ∈ Finset.range N, (1:ℝ) :=
        Finset.sum_le_sum fun l _ => by unfold hit; split <;> norm_num
      _ = _ := by simp

theorem count_bounds {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ)
    (a : ℤ → Bool) (e : ℤ → ℤ) (he : StrictMono e) (hr : ∀ z, a z = true ↔ z ∈ Set.range e) :
    Continuous (countAt (fun j => (e j : ℝ) / 2) η) ∧
      ∃ C : ℝ, ∀ t, ‖countAt (fun j => (e j : ℝ) / 2) η t‖ ≤ C := by
  obtain ⟨b, hb, hb'⟩ := grid_bound η
  let F := fun (l : ℤ) (k : Fin n → ℤ) (s : ℝ) =>
    (shiftedHit a k l : ℂ) * η ((grid k - fun _ => s) / 2)
  have hF (l : ℤ) (k : Fin n → ℤ) (s : ℝ) (hs : |s| ≤ 1) : ‖F l k s‖ ≤ b k := by
    dsimp only [F]
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hit_bound _ _ _)).trans ?_
    rw [sub_eq_add_neg]
    exact hb' k _ (by rw [norm_neg]; exact (pi_norm_const_le s).trans hs)
  let g := countAt (fun j => (e j : ℝ) / 2) η
  have hshift (l : ℤ) (t : ℝ) : g t = ∑' k, F l k (2*t-l) := by
    simpa only [g, F, show (l + (2*t-l))/2 = t by ring] using
      shifted_count η a e he hr l (2*t-l)
  have hfloor (t : ℝ) : |2*t - (⌊2*t⌋:ℝ)| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one (2*t)]
  constructor
  · rw [continuous_iff_continuousAt]
    intro t
    let l := ⌊2*t⌋
    have hc : ContinuousOn (fun s => ∑' k, F l k s) (Metric.ball 0 1) :=
      continuousOn_tsum (fun k => (show Continuous (F l k) by
        unfold F
        fun_prop).continuousOn) hb fun k s hs =>
          hF l k s (by simpa using (Metric.mem_ball.mp hs).le)
    have ht : 2*t-l ∈ Metric.ball (0:ℝ) 1 := by
      simpa [Metric.mem_ball, Real.norm_eq_abs, l] using hfloor t
    change ContinuousAt g t
    rw [show g = (fun s => ∑' k, F l k s) ∘ (fun t => 2*t-l) from funext (hshift l)]
    exact ContinuousAt.comp (f := fun t : ℝ => 2*t-l) (hc.continuousAt (Metric.isOpen_ball.mem_nhds ht))
      (by fun_prop)
  · refine ⟨∑' k, b k, fun t => ?_⟩
    change ‖g t‖ ≤ _
    rw [hshift ⌊2*t⌋]
    exact tsum_of_norm_bounded hb.hasSum fun k => hF _ k _ (hfloor t).le

theorem discrete_limit {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ)
    (a : ℤ → Bool) (e : ℤ → ℤ) (he : StrictMono e) (hr : ∀ z, a z = true ↔ z ∈ Set.range e)
    (h : ∀ k : Fin n → ℤ, Tendsto
      (fun N : ℕ => (∑ l ∈ Finset.range N, hit a k l) / (N : ℝ)) atTop (𝓝 (moment k)))
    (s : ℝ) (hs : |s| ≤ 1) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ l ∈ Finset.range N,
      countAt (fun j => (e j : ℝ) / 2) η ((l+s)/2)) atTop
      (𝓝 (∑' k : Fin n → ℤ, (moment k : ℂ) * η ((grid k - fun _ => s) / 2))) := by
  obtain ⟨b, hb, hb'⟩ := grid_bound η
  let v := fun k => η ((grid k - fun _ => s) / 2)
  have hv (k : Fin n → ℤ) : ‖v k‖ ≤ b k := by
    dsimp only [v]
    rw [sub_eq_add_neg]
    exact hb' k _ (by rw [norm_neg]; exact (pi_norm_const_le s).trans hs)
  let F := fun N k => (((∑ l ∈ Finset.range N, hit a k l) / (N:ℝ) : ℝ) : ℂ) * v k
  have ht : Tendsto (fun N => ∑' k, F N k) atTop (𝓝 (∑' k, (moment k : ℂ) * v k)) := by
    apply tendsto_tsum_of_dominated_convergence (f := F) hb
    · intro k
      exact (tendsto_ofReal_iff.mpr (h k)).mul_const _
    · filter_upwards with N k
      dsimp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (average_bound a k N).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (average_bound a k N).2).trans (hv k)
  apply ht.congr'
  filter_upwards with N
  have hi (l : ℕ) : Summable (fun k => (hit a k l : ℂ) * v k) := by
    apply hb.of_norm_bounded
    intro k
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hit_bound a k l)).trans (hv k)
  simp_rw [show ∀ l : ℕ, countAt (fun j => (e j : ℝ) / 2) η ((l+s)/2) =
      ∑' k, (hit a k l : ℂ) * v k from fun l => by
    simpa [hit, shiftedHit, v] using shifted_count η a e he hr l s]
  rw [← Summable.tsum_finsetSum (fun l _ => hi l), ← tsum_mul_left]
  apply tsum_congr
  intro k
  simp [F, Finset.sum_mul, div_eq_mul_inv, mul_assoc, mul_comm]

theorem cell_limit {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ) (hη : Allowed η)
    (a : ℤ → Bool) (e : ℤ → ℤ) (he : StrictMono e) (hr : ∀ z, a z = true ↔ z ∈ Set.range e)
    (h : ∀ k : Fin n → ℤ, Tendsto
      (fun N : ℕ => (∑ l ∈ Finset.range N, hit a k l) / (N : ℝ)) atTop (𝓝 (moment k))) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ l ∈ Finset.range N,
      ∫ s in (0:ℝ)..1, countAt (fun j => (e j : ℝ) / 2) η ((l + s) / 2)) atTop
      (𝓝 (∫ x, η x * (density x : ℂ))) := by
  let g := countAt (fun j => (e j : ℝ) / 2) η
  obtain ⟨hc, C, hC⟩ := count_bounds η a e he hr
  let F := fun (N : ℕ) (s : ℝ) => (N : ℂ)⁻¹ *
    ∑ l ∈ Finset.range N, g ((l+s)/2)
  let G := fun s => ∑' k : Fin n → ℤ, (moment k : ℂ) * η ((grid k - fun _ => s) / 2)
  have hm : ∀ N, AEStronglyMeasurable (F N) (volume.restrict (Set.Ioc 0 1)) := by
    intro N
    apply Continuous.aestronglyMeasurable
    unfold F
    fun_prop
  have hb : ∀ N, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 1), ‖F N s‖ ≤ C := by
    intro N
    filter_upwards with s
    by_cases h0 : N = 0
    · simpa [F,h0] using (norm_nonneg _).trans (hC 0)
    dsimp only [F]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    apply (inv_mul_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _l ∈ Finset.range N, C := Finset.sum_le_sum fun l _ => hC ((l+s)/2)
      _ = _ := by simp
  have hl : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 1), Tendsto (fun N => F N s) atTop (𝓝 (G s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact discrete_limit η a e he hr h s (abs_le.mpr ⟨by linarith [hs.1],hs.2⟩)
  have ht := tendsto_integral_of_dominated_convergence _ hm (integrable_const C) hb hl
  have hG : (∫ s in Set.Ioc (0:ℝ) 1, G s) = ∫ x, η x * (density x : ℂ) := by
    rw [← intervalIntegral.integral_of_le zero_le_one, ← sampling η hη]
    simp [G, moment]
  rw [hG] at ht
  apply ht.congr'
  filter_upwards with N
  dsimp only [F]
  have hi (l : ℕ) : IntegrableOn (fun s : ℝ => g ((l+s)/2)) (Set.Ioc 0 1) :=
    Continuous.integrableOn_Ioc (hc.comp (by fun_prop))
  rw [integral_const_mul, integral_finsetSum _ (fun l _ => hi l)]
  simp [intervalIntegral.integral_of_le zero_le_one, g]

theorem initial_cells (f : ℝ → ℂ) (hf : Continuous f) (N : ℕ) :
    (∑ l ∈ Finset.range N, ∫ s in (0:ℝ)..1, f ((l+s)/2)) =
      2 * ∫ t in (0:ℝ)..(N:ℝ)/2, f t := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    rw [show (fun s : ℝ => f ((N+s)/2)) = fun s => f ((N:ℝ)/2 + s/2) by
      ext s; rw [add_div]]
    rw [intervalIntegral.integral_comp_add_div f (by norm_num : (2:ℝ) ≠ 0)]
    rw [Complex.real_smul, Complex.ofReal_ofNat, zero_div, add_zero, ← add_div,
      ← mul_add, intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

theorem initial_limit (f : ℝ → ℂ) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ t, 0 ≤ t → ‖f t‖ ≤ C) (L : ℂ)
    (h : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ l ∈ Finset.range N, ∫ s in (0:ℝ)..1, f ((l + s) / 2)) atTop (𝓝 L)) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ t in (0:ℝ)..T, f t) atTop (𝓝 L) := by
  obtain ⟨C, hC⟩ := hb
  have hC' : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
  let N := fun T : ℝ => ⌊2*T⌋₊
  have hN : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hr : Tendsto (fun T : ℝ => (N T : ℝ) / T) atTop (𝓝 2) :=
    tendsto_nat_floor_mul_div_atTop (by norm_num)
  have hr' : Tendsto (fun T : ℝ => (N T : ℂ) / (2*(T:ℂ))) atTop (𝓝 1) := by
    have ht := (tendsto_ofReal_iff.mpr hr).div_const (2:ℂ)
    norm_num at ht
    apply ht.congr'
    filter_upwards with T
    ring
  have hp := hr'.mul (h.comp hN)
  rw [one_mul] at hp
  have herr : Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ t in (N T : ℝ)/2..T, f t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (tendsto_id.const_div_atTop C)
    filter_upwards [eventually_gt_atTop 0] with T hT
    have h₁ : (N T : ℝ)/2 ≤ T := by
      have h' := Nat.floor_le (show 0 ≤ 2*T by positivity)
      change (⌊2*T⌋₊:ℝ)/2 ≤ T
      linarith
    have h₂ : T - (N T : ℝ)/2 ≤ 1 := by
      have h' := Nat.lt_floor_add_one (2*T)
      change T - (⌊2*T⌋₊:ℝ)/2 ≤ 1
      linarith
    simp only [id_eq]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le, div_eq_inv_mul C T]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := (N T : ℝ)/2) (b := T) (C := C) (fun x hx => by
        rw [Set.uIoc_of_le h₁] at hx
        exact hC x ((by positivity : 0 ≤ (N T:ℝ)/2).trans hx.1.le))
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at ht
    exact ht.trans (mul_le_of_le_one_right hC' h₂)
  have ht := hp.add herr
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0, hN.eventually (eventually_gt_atTop 0)] with T hT hNT
  simp only [Function.comp_apply, initial_cells f hf]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 ((N T:ℝ)/2))
    (hf.intervalIntegrable ((N T:ℝ)/2) T)]
  have hn : (N T : ℂ) ≠ 0 := by exact_mod_cast hNT.ne'
  have ht' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

theorem pass_to_real (f : ℝ → ℂ) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ t, 0 ≤ t → ‖f t‖ ≤ C) (L : ℂ)
    (h : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ l ∈ Finset.range N, ∫ s in (0:ℝ)..1, f ((l + s) / 2)) atTop (𝓝 L)) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ t in T..2*T, f t) atTop (𝓝 L) := by
  have hp := initial_limit f hf hb L h
  have ht := ((hp.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))).const_mul
    (2:ℂ)).sub hp
  rw [two_mul, add_sub_cancel_right] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [Function.comp_apply, id_eq, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 T) (hf.intervalIntegrable T (2*T))]
  have ht' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
  <;> ring

end
end OMA.S_arxiv_1905_12123_c2

open OMA.S_arxiv_1905_12123_c2 Filter MeasureTheory in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12123_c2.main := by
  obtain ⟨a, ha, h⟩ := realize
  obtain ⟨e, he, hr⟩ := enumerate_sites a ha (unbounded_sites a h)
  refine ⟨fun j => (e j : ℝ) / 2, fun j => ⟨e j, rfl⟩, ?_, ?_⟩
  · intro j
    have hpos : 0 < e (j+1) - e j := sub_pos.mpr (he (by omega))
    refine ⟨(e (j+1) - e j).toNat, by omega, ?_⟩
    rw [← sub_div, ← Int.cast_sub, ← Int.cast_natCast,
      Int.toNat_of_nonneg hpos.le]
  · intro n _ η hη
    obtain ⟨hc, C, hC⟩ := count_bounds η a e he hr
    exact pass_to_real _ hc ⟨C, fun t _ => hC t⟩ _
      (cell_limit η hη a e he hr (h n))
