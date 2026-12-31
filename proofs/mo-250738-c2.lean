import OMAStatements.S_mo_250738_c2

namespace OMA.P_mo_250738_c2

open OMA.S_mo_250738_c2 MeasureTheory Set Filter

private lemma phi_nonneg {phi : ℝ → ℝ} (hphi : IsPhiFunc phi) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ phi u := by
  rw [← hphi.2.2.1]
  exact hphi.2.1 (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hu) hu

private lemma measurable_phi_abs {Ω : Type*} [MeasurableSpace Ω] {phi : ℝ → ℝ}
    (hphi : IsPhiFunc phi) {x : Ω → ℝ} (hx : Measurable x) :
    Measurable (fun t => phi |x t|) := by
  have hcont : Continuous ((Ici (0 : ℝ)).domRestrict phi) :=
    continuousOn_iff_continuous_domRestrict.mp hphi.1
  have habs : Measurable ((Ici (0 : ℝ)).codRestrict (fun t => |x t|)
      (fun t => mem_Ici.mpr (abs_nonneg (x t)))) :=
    hx.abs.codRestrict (fun t => mem_Ici.mpr (abs_nonneg (x t)))
  exact hcont.measurable.comp habs

-- Part (1)

private lemma part1_jump_kernel (u : ℝ) :
    (∫ z, min 1 ((u * z) ^ 2) ∂(Measure.dirac (1 : ℝ) + Measure.dirac (-1))) = 2 * phiRR u := by
  rw [integral_add_measure (integrable_dirac enorm_lt_top) (integrable_dirac enorm_lt_top)]
  rw [integral_dirac, integral_dirac]
  simp only [phiRR]
  ring_nf

private lemma part1_isPhiFunc : IsPhiFunc phiRR := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (continuous_const.min (continuous_pow 2)).continuousOn
  · intro a ha b hb hab
    exact min_le_min le_rfl (pow_le_pow_left₀ ha hab 2)
  · norm_num [phiRR]
  · intro u hu
    exact lt_min zero_lt_one (sq_pos_of_pos hu)

private lemma part1_le_one (u : ℝ) : phiRR u ≤ 1 :=
  min_le_left _ _

private lemma part1_delta2 (u : ℝ) (_ : 0 ≤ u) : phiRR (2 * u) ≤ 4 * phiRR u := by
  simp only [phiRR, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  refine min_le_min (by norm_num) ?_
  linarith [sq_nonneg u]

private lemma phiRR_pow_two_mul (k : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    phiRR ((2 : ℝ) ^ k * u) ≤ (4 : ℝ) ^ k * phiRR u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (2 : ℝ) ^ (k + 1) * u = 2 * ((2 : ℝ) ^ k * u) := by ring
    rw [h1]
    have hnn : 0 ≤ (2 : ℝ) ^ k * u := mul_nonneg (by positivity) hu
    calc
      phiRR (2 * ((2 : ℝ) ^ k * u)) ≤ 4 * phiRR ((2 : ℝ) ^ k * u) := part1_delta2 _ hnn
      _ ≤ 4 * ((4 : ℝ) ^ k * phiRR u) := by linarith [ih]
      _ = (4 : ℝ) ^ (k + 1) * phiRR u := by ring

private lemma part1_modular_split (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → ℝ) (hx : Measurable x) :
    modular phiRR μ x =
      (∫⁻ t in {t | |x t| ≤ 1}, ENNReal.ofReal (x t ^ 2) ∂μ) + μ {t | 1 < |x t|} := by
  let S : Set Ω := {t | |x t| ≤ 1}
  have hS : MeasurableSet S := measurableSet_le hx.abs measurable_const
  have hSc : Sᶜ = {t | 1 < |x t|} := by
    ext t
    simp [S]
  unfold modular
  rw [← lintegral_add_compl (fun t => ENNReal.ofReal (phiRR |x t|)) hS, hSc]
  congr 1
  · refine setLIntegral_congr_fun hS (fun t ht => ?_)
    have hsq : x t ^ 2 ≤ 1 := by
      have h1 : |x t| ≤ 1 := ht
      rw [← sq_abs (x t)]
      nlinarith [abs_nonneg (x t)]
    simp only [phiRR, sq_abs, min_eq_right hsq]
  · have h1 : ∫⁻ t in {t | 1 < |x t|}, ENNReal.ofReal (phiRR |x t|) ∂μ =
        ∫⁻ _ in {t | 1 < |x t|}, (1 : ENNReal) ∂μ := by
      refine setLIntegral_congr_fun (hSc ▸ hS.compl) (fun t ht => ?_)
      have hgt : 1 < |x t| := ht
      have hsq : 1 ≤ x t ^ 2 := by
        rw [← sq_abs (x t)]
        nlinarith
      simp only [phiRR, sq_abs, min_eq_left hsq, ENNReal.ofReal_one]
    rw [h1, setLIntegral_one]

private lemma modular_phiRR_lt_top_of_inOrlicz {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {x : Ω → ℝ} (hx : inOrliczSpace phiRR μ x) :
    modular phiRR μ x < ⊤ := by
  rcases hx with ⟨_, c, hc, hfin⟩
  obtain ⟨k, hk⟩ := exists_nat_gt c⁻¹
  have hk_pow : c⁻¹ ≤ (2 : ℝ) ^ k := by
    have h1 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
    linarith
  have h1c : 1 ≤ (2 : ℝ) ^ k * c := by
    have hmul := mul_le_mul_of_nonneg_right hk_pow (le_of_lt hc)
    rwa [inv_mul_cancel₀ (ne_of_gt hc)] at hmul
  have hle : modular phiRR μ x ≤
      ENNReal.ofReal ((4 : ℝ) ^ k) * modular phiRR μ (fun t => c * x t) := by
    unfold modular
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono (fun t => ?_)
    have habs : |x t| ≤ (2 : ℝ) ^ k * |c * x t| := by
      rw [abs_mul, abs_of_pos hc]
      calc
        |x t| = 1 * |x t| := (one_mul _).symm
        _ ≤ ((2 : ℝ) ^ k * c) * |x t| := mul_le_mul_of_nonneg_right h1c (abs_nonneg _)
        _ = (2 : ℝ) ^ k * (c * |x t|) := by ring
    have hphi_le : phiRR |x t| ≤ (4 : ℝ) ^ k * phiRR |c * x t| := by
      calc
        phiRR |x t| ≤ phiRR ((2 : ℝ) ^ k * |c * x t|) :=
          part1_isPhiFunc.2.1 (mem_Ici.mpr (abs_nonneg _))
            (mem_Ici.mpr (mul_nonneg (by positivity) (abs_nonneg _))) habs
        _ ≤ (4 : ℝ) ^ k * phiRR |c * x t| := phiRR_pow_two_mul k _ (abs_nonneg _)
    calc
      ENNReal.ofReal (phiRR |x t|) ≤ ENNReal.ofReal ((4 : ℝ) ^ k * phiRR |c * x t|) :=
        ENNReal.ofReal_le_ofReal hphi_le
      _ = ENNReal.ofReal ((4 : ℝ) ^ k) * ENNReal.ofReal (phiRR |c * x t|) :=
        ENNReal.ofReal_mul (by positivity)
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

private lemma part1_char (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (x : Ω → ℝ) :
    inOrliczSpace phiRR μ x ↔
      Measurable x ∧
        μ {t | 1 < |x t|} < ⊤ ∧
        (∫⁻ t in {t | |x t| ≤ 1}, ENNReal.ofReal (x t ^ 2) ∂μ) < ⊤ := by
  constructor
  · intro hx
    have hfin := modular_phiRR_lt_top_of_inOrlicz hx
    rw [part1_modular_split Ω μ x hx.1, ENNReal.add_lt_top] at hfin
    exact ⟨hx.1, hfin.2, hfin.1⟩
  · rintro ⟨hx, hμ, hint⟩
    refine ⟨hx, 1, zero_lt_one, ?_⟩
    have h1 : (fun t => (1 : ℝ) * x t) = x := by
      ext t
      simp
    rw [h1, part1_modular_split Ω μ x hx]
    exact ENNReal.add_lt_top.mpr ⟨hint, hμ⟩

private lemma part1_linear (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (x y : Ω → ℝ) (a b : ℝ)
    (hx : inOrliczSpace phiRR μ x) (hy : inOrliczSpace phiRR μ y) :
    inOrliczSpace phiRR μ (fun t => a * x t + b * y t) := by
  have hmx : Measurable x := hx.1
  have hmy : Measurable y := hy.1
  have hmxy : Measurable (fun t => a * x t + b * y t) :=
    (hmx.const_mul a).add (hmy.const_mul b)
  have hfx : modular phiRR μ x < ⊤ := modular_phiRR_lt_top_of_inOrlicz hx
  have hfy : modular phiRR μ y < ⊤ := modular_phiRR_lt_top_of_inOrlicz hy
  obtain ⟨k, hk⟩ := exists_nat_gt (max |a| |b|)
  have hk_pow : max |a| |b| ≤ (2 : ℝ) ^ k := by
    have h1 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
    linarith
  have ha_le : |a| ≤ (2 : ℝ) ^ k := le_trans (le_max_left _ _) hk_pow
  have hb_le : |b| ≤ (2 : ℝ) ^ k := le_trans (le_max_right _ _) hk_pow
  refine ⟨hmxy, 1, zero_lt_one, ?_⟩
  have h1 : (fun t => (1 : ℝ) * (a * x t + b * y t)) = fun t => a * x t + b * y t := by
    ext t
    simp
  rw [h1]
  have hpt : ∀ t, ENNReal.ofReal (phiRR |a * x t + b * y t|) ≤
      ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) * ENNReal.ofReal (phiRR |x t|) +
      ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) * ENNReal.ofReal (phiRR |y t|) := by
    intro t
    have htri : |a * x t + b * y t| ≤ 2 * max ((2 : ℝ) ^ k * |x t|) ((2 : ℝ) ^ k * |y t|) := by
      have hax : |a * x t| ≤ (2 : ℝ) ^ k * |x t| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ha_le (abs_nonneg _)
      have hby : |b * y t| ≤ (2 : ℝ) ^ k * |y t| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hb_le (abs_nonneg _)
      calc
        |a * x t + b * y t| ≤ |a * x t| + |b * y t| := abs_add_le _ _
        _ ≤ (2 : ℝ) ^ k * |x t| + (2 : ℝ) ^ k * |y t| := add_le_add hax hby
        _ ≤ max ((2 : ℝ) ^ k * |x t|) ((2 : ℝ) ^ k * |y t|) +
            max ((2 : ℝ) ^ k * |x t|) ((2 : ℝ) ^ k * |y t|) :=
          add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max ((2 : ℝ) ^ k * |x t|) ((2 : ℝ) ^ k * |y t|) := by ring
    have hmax_nn : 0 ≤ max ((2 : ℝ) ^ k * |x t|) ((2 : ℝ) ^ k * |y t|) :=
      le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (le_max_left _ _)
    have hphi_max : phiRR (max ((2 : ℝ) ^ k * |x t|) ((2 : ℝ) ^ k * |y t|)) ≤
        phiRR ((2 : ℝ) ^ k * |x t|) + phiRR ((2 : ℝ) ^ k * |y t|) := by
      rcases le_total ((2 : ℝ) ^ k * |x t|) ((2 : ℝ) ^ k * |y t|) with hle | hle
      · rw [max_eq_right hle]
        linarith [phi_nonneg part1_isPhiFunc (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) (abs_nonneg (x t)))]
      · rw [max_eq_left hle]
        linarith [phi_nonneg part1_isPhiFunc (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) (abs_nonneg (y t)))]
    have hreal : phiRR |a * x t + b * y t| ≤
        (4 : ℝ) ^ (k + 1) * phiRR |x t| + (4 : ℝ) ^ (k + 1) * phiRR |y t| := by
      calc
        phiRR |a * x t + b * y t|
            ≤ phiRR (2 * max ((2 : ℝ) ^ k * |x t|) ((2 : ℝ) ^ k * |y t|)) :=
          part1_isPhiFunc.2.1 (mem_Ici.mpr (abs_nonneg _))
            (mem_Ici.mpr (mul_nonneg (by norm_num) hmax_nn)) htri
        _ ≤ 4 * phiRR (max ((2 : ℝ) ^ k * |x t|) ((2 : ℝ) ^ k * |y t|)) :=
          part1_delta2 _ hmax_nn
        _ ≤ 4 * (phiRR ((2 : ℝ) ^ k * |x t|) + phiRR ((2 : ℝ) ^ k * |y t|)) := by
          linarith [hphi_max]
        _ ≤ 4 * ((4 : ℝ) ^ k * phiRR |x t| + (4 : ℝ) ^ k * phiRR |y t|) := by
          linarith [phiRR_pow_two_mul k |x t| (abs_nonneg _), phiRR_pow_two_mul k |y t| (abs_nonneg _)]
        _ = (4 : ℝ) ^ (k + 1) * phiRR |x t| + (4 : ℝ) ^ (k + 1) * phiRR |y t| := by ring
    calc
      ENNReal.ofReal (phiRR |a * x t + b * y t|)
          ≤ ENNReal.ofReal ((4 : ℝ) ^ (k + 1) * phiRR |x t| + (4 : ℝ) ^ (k + 1) * phiRR |y t|) :=
        ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (k + 1) * phiRR |x t|) +
          ENNReal.ofReal ((4 : ℝ) ^ (k + 1) * phiRR |y t|) := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) * ENNReal.ofReal (phiRR |x t|) +
          ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) * ENNReal.ofReal (phiRR |y t|) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  have hmeas_x : Measurable (fun t => ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) * ENNReal.ofReal (phiRR |x t|)) :=
    ((measurable_phi_abs part1_isPhiFunc hmx).ennreal_ofReal).const_mul _
  have hle : modular phiRR μ (fun t => a * x t + b * y t) ≤
      ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) * modular phiRR μ x +
      ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) * modular phiRR μ y := by
    unfold modular
    calc
      ∫⁻ t, ENNReal.ofReal (phiRR |a * x t + b * y t|) ∂μ
          ≤ ∫⁻ t, (ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) * ENNReal.ofReal (phiRR |x t|) +
              ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) * ENNReal.ofReal (phiRR |y t|)) ∂μ :=
        lintegral_mono hpt
      _ = (∫⁻ t, ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) * ENNReal.ofReal (phiRR |x t|) ∂μ) +
          (∫⁻ t, ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) * ENNReal.ofReal (phiRR |y t|) ∂μ) :=
        lintegral_add_left hmeas_x _
      _ = ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) * (∫⁻ t, ENNReal.ofReal (phiRR |x t|) ∂μ) +
          ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) * (∫⁻ t, ENNReal.ofReal (phiRR |y t|) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lt_of_le_of_lt hle
    (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfx, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfy⟩)

-- Part (2)

private lemma part2_finite_collapse (phi : ℝ → ℝ) (M : ℝ) (hphi : IsPhiFunc phi)
    (hbound : ∀ u : ℝ, 0 ≤ u → phi u ≤ M)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (x : Ω → ℝ) (hx : Measurable x) :
    inOrliczSpace phi μ x ∧
    Tendsto (fun c : ℝ => modular phi μ (fun t => c * x t)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hbound_int : ∫⁻ _ : Ω, ENNReal.ofReal M ∂μ ≠ ⊤ := by
    rw [lintegral_const]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)).ne
  constructor
  · refine ⟨hx, 1, zero_lt_one, ?_⟩
    unfold modular
    calc
      ∫⁻ t, ENNReal.ofReal (phi |1 * x t|) ∂μ ≤ ∫⁻ _, ENNReal.ofReal M ∂μ :=
        lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (hbound _ (abs_nonneg _)))
      _ < ⊤ := lt_top_iff_ne_top.mpr hbound_int
  · have hlim : Tendsto (fun c : ℝ => ∫⁻ t, ENNReal.ofReal (phi |c * x t|) ∂μ)
        (nhdsWithin 0 (Ioi 0)) (nhds (∫⁻ _ : Ω, (0 : ENNReal) ∂μ)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal M) ?_ ?_ hbound_int ?_
      · exact Eventually.of_forall (fun c =>
          (measurable_phi_abs hphi (hx.const_mul c)).ennreal_ofReal)
      · exact Eventually.of_forall (fun c => Eventually.of_forall (fun t =>
          ENNReal.ofReal_le_ofReal (hbound _ (abs_nonneg _))))
      · refine Eventually.of_forall (fun t => ?_)
        have h1 : Tendsto (fun c : ℝ => |c * x t|) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ici 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall (fun c => mem_Ici.mpr (abs_nonneg _))⟩
          have hc0 : Tendsto (fun c : ℝ => |c * x t|) (nhds (0 : ℝ)) (nhds |(0 : ℝ) * x t|) :=
            ((continuous_id.mul continuous_const).abs).tendsto 0
          simp only [zero_mul, abs_zero] at hc0
          exact hc0.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto phi (nhdsWithin 0 (Ici 0)) (nhds 0) := by
          have hc : Tendsto phi (nhdsWithin 0 (Ici 0)) (nhds (phi 0)) :=
            hphi.1.continuousWithinAt (mem_Ici.mpr (le_refl 0))
          rwa [hphi.2.2.1] at hc
        have h3 : Tendsto (fun c : ℝ => ENNReal.ofReal (phi |c * x t|))
            (nhdsWithin 0 (Ioi 0)) (nhds (ENNReal.ofReal 0)) :=
          (ENNReal.continuous_ofReal.tendsto 0).comp (h2.comp h1)
        simpa only [ENNReal.ofReal_zero] using h3
    unfold modular
    simpa only [lintegral_zero] using hlim

-- Reusable dyadic intervals and step function on (0, 1)

private def dyadicI (n : ℕ) : Set ℝ :=
  Ioo ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n)

private lemma dyadicI_measurable (n : ℕ) : MeasurableSet (dyadicI n) :=
  measurableSet_Ioo

private lemma dyadicI_subset_Ioo (n : ℕ) : dyadicI n ⊆ Ioo (0 : ℝ) 1 := by
  intro t ht
  refine ⟨lt_trans (by positivity) ht.1, lt_of_lt_of_le ht.2 ?_⟩
  exact pow_le_one₀ (by positivity) (by norm_num)

private lemma dyadicI_pairwise_disjoint : Pairwise (fun m n => Disjoint (dyadicI m) (dyadicI n)) := by
  intro m n hmn
  wlog hlt : m < n generalizing m n
  · exact (this (Ne.symm hmn) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hmn))).symm
  rw [Set.disjoint_left]
  intro t htm htn
  have hle : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
  linarith [htm.1, htn.2]

private lemma volume_dyadicI (n : ℕ) :
    volume (dyadicI n) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) := by
  unfold dyadicI
  rw [Real.volume_Ioo]
  congr 1
  ring

private noncomputable def dyadicStep (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (dyadicI n).indicator (fun _ => a n) t

private lemma dyadicStep_apply_of_mem (a : ℕ → ℝ) {m : ℕ} {t : ℝ} (ht : t ∈ dyadicI m) :
    dyadicStep a t = a m := by
  unfold dyadicStep
  rw [tsum_eq_single m]
  · simp [ht]
  · intro n hnm
    have hdisj := dyadicI_pairwise_disjoint hnm
    have hnot : t ∉ dyadicI n := Set.disjoint_right.mp hdisj ht
    simp [hnot]

private lemma dyadicStep_apply_of_not_mem (a : ℕ → ℝ) {t : ℝ} (ht : ∀ n : ℕ, t ∉ dyadicI n) :
    dyadicStep a t = 0 := by
  unfold dyadicStep
  simp [ht]

private lemma dyadicStep_measurable (a : ℕ → ℝ) : Measurable (dyadicStep a) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N t => ∑ n ∈ Finset.range N, (dyadicI n).indicator (fun _ => a n) t) ?_ ?_
  · intro N
    exact Finset.measurable_sum _ (fun n _ =>
      measurable_const.indicator (dyadicI_measurable n))
  · rw [tendsto_pi_nhds]
    intro t
    by_cases h : ∃ m : ℕ, t ∈ dyadicI m
    · rcases h with ⟨m, hm⟩
      rw [dyadicStep_apply_of_mem a hm]
      refine tendsto_atTop_of_eventually_const (i₀ := m + 1) (fun N hN => ?_)
      rw [Finset.sum_eq_single m]
      · simp [hm]
      · intro n _ hnm
        have hnot : t ∉ dyadicI n := Set.disjoint_right.mp (dyadicI_pairwise_disjoint hnm) hm
        simp [hnot]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hN) hnot
    · push Not at h
      rw [dyadicStep_apply_of_not_mem a h]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) (fun N _ => ?_)
      simp [h]

private lemma tsum_const_pos_eq_top {c : ENNReal} (hc : c ≠ 0) :
    (∑' _ : ℕ, c) = ⊤ :=
  ENNReal.tsum_const_eq_top_of_ne_zero hc

private lemma part2_unbounded_counterexample (phi : ℝ → ℝ) (hphi : IsPhiFunc phi)
    (hinf : Tendsto phi atTop atTop) :
    ∃ x : ℝ → ℝ, Measurable x ∧
      ∀ c : ℝ, 0 < c → modular phi (volume.restrict (Ioo (0 : ℝ) 1)) (fun t => c * x t) = ⊤ := by
  have hex : ∀ n : ℕ, ∃ u : ℝ, 0 ≤ u ∧ (2 : ℝ) ^ (n + 1) ≤ phi u := by
    intro n
    have hev : ∀ᶠ u in atTop, (2 : ℝ) ^ (n + 1) ≤ phi u :=
      hinf.eventually (Filter.eventually_ge_atTop ((2 : ℝ) ^ (n + 1)))
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨M, hM⟩
    exact ⟨max M 0, le_max_right _ _, hM _ (le_max_left _ _)⟩
  let u : ℕ → ℝ := fun n => Classical.choose (hex n)
  have hu_nn : ∀ n, 0 ≤ u n := fun n => (Classical.choose_spec (hex n)).1
  have hu_phi : ∀ n, (2 : ℝ) ^ (n + 1) ≤ phi (u n) := fun n => (Classical.choose_spec (hex n)).2
  let a : ℕ → ℝ := fun n => (n + 1 : ℝ) * u n
  refine ⟨dyadicStep a, dyadicStep_measurable a, ?_⟩
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt c⁻¹
  have hdisj : Pairwise (fun i j : ℕ => Disjoint (dyadicI (i + N)) (dyadicI (j + N))) :=
    fun i j hij => dyadicI_pairwise_disjoint (fun heq => hij (Nat.add_right_cancel heq))
  have hsub : (⋃ k : ℕ, dyadicI (k + N)) ⊆ Ioo (0 : ℝ) 1 :=
    iUnion_subset (fun k => dyadicI_subset_Ioo (k + N))
  refine eq_top_iff.mpr ?_
  calc
    (⊤ : ENNReal) = ∑' _ : ℕ, (1 : ENNReal) := (tsum_const_pos_eq_top one_ne_zero).symm
    _ ≤ ∑' k : ℕ, ∫⁻ t in dyadicI (k + N), ENNReal.ofReal (phi |c * dyadicStep a t|) ∂volume := by
      refine ENNReal.tsum_le_tsum (fun k => ?_)
      have hc_mul : 1 ≤ c * ((k + N : ℕ) + 1 : ℝ) := by
        have h1 : c⁻¹ ≤ ((k + N : ℕ) + 1 : ℝ) := by
          have hkN : (N : ℝ) ≤ ((k + N : ℕ) + 1 : ℝ) := by
            exact_mod_cast (show N ≤ k + N + 1 by omega)
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
        rwa [mul_inv_cancel₀ (ne_of_gt hc)] at h2
      have hterm : (1 : ENNReal) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (k + N + 1)) * volume (dyadicI (k + N)) := by
        rw [volume_dyadicI, ← ENNReal.ofReal_mul (by positivity)]
        have hprod : (2 : ℝ) ^ (k + N + 1) * (2 : ℝ)⁻¹ ^ (k + N + 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
        rw [hprod, ENNReal.ofReal_one]
      calc
        (1 : ENNReal) ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + N + 1)) * volume (dyadicI (k + N)) := hterm
        _ = ∫⁻ _ in dyadicI (k + N), ENNReal.ofReal ((2 : ℝ) ^ (k + N + 1)) ∂volume := by
          rw [setLIntegral_const]
        _ ≤ ∫⁻ t in dyadicI (k + N), ENNReal.ofReal (phi |c * dyadicStep a t|) ∂volume := by
          refine setLIntegral_mono' (dyadicI_measurable (k + N)) (fun t ht => ?_)
          rw [dyadicStep_apply_of_mem a ht]
          have harg_le : u (k + N) ≤ |c * a (k + N)| := by
            have hnn : 0 ≤ c * a (k + N) := mul_nonneg (le_of_lt hc) (mul_nonneg (by positivity) (hu_nn _))
            rw [abs_of_nonneg hnn]
            calc
              u (k + N) = 1 * u (k + N) := (one_mul _).symm
              _ ≤ (c * ((k + N : ℕ) + 1 : ℝ)) * u (k + N) :=
                mul_le_mul_of_nonneg_right hc_mul (hu_nn _)
              _ = c * a (k + N) := by simp only [a]; ring
          refine ENNReal.ofReal_le_ofReal (le_trans (hu_phi (k + N)) ?_)
          exact hphi.2.1 (mem_Ici.mpr (hu_nn _)) (mem_Ici.mpr (abs_nonneg _)) harg_le
    _ = ∫⁻ t in (⋃ k : ℕ, dyadicI (k + N)), ENNReal.ofReal (phi |c * dyadicStep a t|) ∂volume :=
      (lintegral_iUnion (fun k => dyadicI_measurable (k + N)) hdisj _).symm
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (phi |c * dyadicStep a t|) ∂volume :=
      lintegral_mono_set hsub
    _ = modular phi (volume.restrict (Ioo (0 : ℝ) 1)) (fun t => c * dyadicStep a t) := rfl

-- Part (3)

private lemma part3_L2_sub (x : ℝ → ℝ) (hx : Measurable x)
    (hfin : (∫⁻ t, ENNReal.ofReal (x t ^ 2) ∂volume) < ⊤) :
    inOrliczSpace phiRR volume x := by
  refine ⟨hx, 1, zero_lt_one, ?_⟩
  refine lt_of_le_of_lt ?_ hfin
  unfold modular
  refine lintegral_mono (fun t => ENNReal.ofReal_le_ofReal ?_)
  simp only [one_mul, phiRR, sq_abs]
  exact min_le_right _ _

private lemma part3_strict_L2 :
    ∃ x : ℝ → ℝ, inOrliczSpace phiRR volume x ∧
      (∫⁻ t, ENNReal.ofReal (x t ^ 2) ∂volume) = ⊤ := by
  let a : ℕ → ℝ := fun n => (2 : ℝ) ^ n
  let x : ℝ → ℝ := dyadicStep a
  refine ⟨x, ?_, ?_⟩
  · refine ⟨dyadicStep_measurable a, 1, zero_lt_one, ?_⟩
    have hpt : ∀ t, ENNReal.ofReal (phiRR |1 * x t|) ≤
        (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ENNReal)) t := by
      intro t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · simp only [indicator_of_mem ht]
        exact le_trans (ENNReal.ofReal_le_ofReal (part1_le_one _)) (by simp)
      · simp only [indicator_of_notMem ht]
        have hnot : ∀ n : ℕ, t ∉ dyadicI n := fun n hn => ht (dyadicI_subset_Ioo n hn)
        have hxt : x t = 0 := dyadicStep_apply_of_not_mem a hnot
        simp [hxt, phiRR]
    unfold modular
    calc
      ∫⁻ t, ENNReal.ofReal (phiRR |1 * x t|) ∂volume
          ≤ ∫⁻ t, (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ENNReal)) t ∂volume :=
        lintegral_mono hpt
      _ = volume (Ioo (0 : ℝ) 1) := by
        rw [lintegral_indicator_const measurableSet_Ioo, one_mul]
      _ < ⊤ := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top
  · refine eq_top_iff.mpr ?_
    have hhalf_ne : ENNReal.ofReal ((2 : ℝ)⁻¹) ≠ 0 := by
      exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    calc
      (⊤ : ENNReal) = ∑' _ : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹) :=
        (tsum_const_pos_eq_top hhalf_ne).symm
      _ ≤ ∑' n : ℕ, ∫⁻ t in dyadicI n, ENNReal.ofReal (x t ^ 2) ∂volume := by
        refine ENNReal.tsum_le_tsum (fun n => ?_)
        have heq : ∫⁻ t in dyadicI n, ENNReal.ofReal (x t ^ 2) ∂volume =
            ENNReal.ofReal (((2 : ℝ) ^ n) ^ 2) * volume (dyadicI n) := by
          rw [← setLIntegral_const]
          refine setLIntegral_congr_fun (dyadicI_measurable n) (fun t ht => ?_)
          simp only [x, dyadicStep_apply_of_mem a ht, a]
        rw [heq, volume_dyadicI, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcalc : ((2 : ℝ) ^ n) ^ 2 * (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ) ^ n * (2 : ℝ)⁻¹ := by
          rw [sq, pow_succ, mul_assoc ((2 : ℝ) ^ n)]
          have h1 : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
          calc
            (2 : ℝ) ^ n * ((2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹))
                = (2 : ℝ) ^ n * (((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n) * (2 : ℝ)⁻¹) := by ring
            _ = (2 : ℝ) ^ n * (1 * (2 : ℝ)⁻¹) := by rw [h1]
            _ = (2 : ℝ) ^ n * (2 : ℝ)⁻¹ := by ring
        rw [hcalc]
        have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      _ = ∫⁻ t in (⋃ n : ℕ, dyadicI n), ENNReal.ofReal (x t ^ 2) ∂volume :=
        (lintegral_iUnion dyadicI_measurable dyadicI_pairwise_disjoint _).symm
      _ ≤ ∫⁻ t, ENNReal.ofReal (x t ^ 2) ∂volume := setLIntegral_le_lintegral _ _

private lemma part3_strict_L0 :
    ∃ x : ℝ → ℝ, Measurable x ∧ ¬ inOrliczSpace phiRR volume x := by
  refine ⟨fun _ => (1 : ℝ), measurable_const, ?_⟩
  rintro ⟨_, c, hc, hfin⟩
  have hpos : 0 < ENNReal.ofReal (phiRR |c * 1|) :=
    ENNReal.ofReal_pos.mpr (part1_isPhiFunc.2.2.2 _ (by simpa [abs_of_pos hc] using hc))
  have htop : modular phiRR volume (fun _ : ℝ => c * (1 : ℝ)) = ⊤ := by
    unfold modular
    rw [lintegral_const, Real.volume_univ, ENNReal.mul_top hpos.ne']
  exact (lt_top_iff_ne_top.mp hfin) htop

private lemma part3_count (x : ℕ → ℝ) :
    inOrliczSpace phiRR Measure.count x ↔
      (∫⁻ n, ENNReal.ofReal (x n ^ 2) ∂Measure.count) < ⊤ := by
  constructor
  · intro hx
    rw [part1_char] at hx
    rcases hx with ⟨hmx, hμ, hint⟩
    let S : Set ℕ := {n | |x n| ≤ 1}
    have hS : MeasurableSet S := measurableSet_le hmx.abs measurable_const
    have hSc : Sᶜ = {n | 1 < |x n|} := by
      ext n
      simp [S]
    rw [← lintegral_add_compl (fun n => ENNReal.ofReal (x n ^ 2)) hS, hSc]
    refine ENNReal.add_lt_top.mpr ⟨hint, ?_⟩
    have hfinS : {n : ℕ | 1 < |x n|}.Finite := by
      by_contra hinf
      have htop : Measure.count {n : ℕ | 1 < |x n|} = ⊤ :=
        Measure.count_apply_infinite hinf
      exact (lt_top_iff_ne_top.mp hμ) htop
    have hsum : (∫⁻ n in {n : ℕ | 1 < |x n|}, ENNReal.ofReal (x n ^ 2) ∂Measure.count) =
        ∑ n ∈ hfinS.toFinset, ENNReal.ofReal (x n ^ 2) := by
      rw [← lintegral_indicator (hSc ▸ hS.compl), lintegral_count]
      rw [tsum_eq_sum (s := hfinS.toFinset)]
      · refine Finset.sum_congr rfl (fun n hn => ?_)
        rw [indicator_of_mem (hfinS.mem_toFinset.mp hn)]
      · intro n hn
        rw [indicator_of_notMem (fun hmem => hn (hfinS.mem_toFinset.mpr hmem))]
    rw [hsum]
    exact ENNReal.sum_lt_top.mpr (fun n _ => ENNReal.ofReal_lt_top)
  · intro hfin
    refine ⟨measurable_of_countable x, 1, zero_lt_one, ?_⟩
    refine lt_of_le_of_lt ?_ hfin
    unfold modular
    refine lintegral_mono (fun n => ENNReal.ofReal_le_ofReal ?_)
    simp only [one_mul, phiRR, sq_abs]
    exact min_le_right _ _

-- Part (4)

private lemma part4_luxemburg_fail (phi : ℝ → ℝ) (M : ℝ) (hphi : IsPhiFunc phi)
    (hM : 0 < M) (hbound : ∀ u : ℝ, 0 ≤ u → phi u ≤ M)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω)
    (hA : MeasurableSet A) (hμ_pos : 0 < μ A) (hμ_le : μ A ≤ ENNReal.ofReal M⁻¹) :
    ¬ (A.indicator (fun _ => (1 : ℝ)) =ᵐ[μ] (0 : Ω → ℝ)) ∧
    luxemburgGauge phi μ (A.indicator (fun _ => (1 : ℝ))) = 0 := by
  constructor
  · intro hae
    have hnull : μ {t | A.indicator (fun _ => (1 : ℝ)) t ≠ 0} = 0 := ae_iff.mp hae
    have heq : {t | A.indicator (fun _ => (1 : ℝ)) t ≠ 0} = A := by
      ext t
      by_cases ht : t ∈ A <;> simp [ht]
    rw [heq] at hnull
    exact (ne_of_gt hμ_pos) hnull
  · unfold luxemburgGauge
    have hset : {r : ℝ | 0 < r ∧ modular phi μ (fun t => A.indicator (fun _ => (1 : ℝ)) t / r) ≤ 1} =
        Ioi (0 : ℝ) := by
      ext r
      simp only [mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]
      intro hr
      have hpt : ∀ t, ENNReal.ofReal (phi |A.indicator (fun _ => (1 : ℝ)) t / r|) ≤
          A.indicator (fun _ => ENNReal.ofReal M) t := by
        intro t
        by_cases ht : t ∈ A
        · simp only [indicator_of_mem ht]
          exact ENNReal.ofReal_le_ofReal (hbound _ (abs_nonneg _))
        · simp only [indicator_of_notMem ht, zero_div, abs_zero, hphi.2.2.1, ENNReal.ofReal_zero]
          exact le_refl 0
      unfold modular
      calc
        ∫⁻ t, ENNReal.ofReal (phi |A.indicator (fun _ => (1 : ℝ)) t / r|) ∂μ
            ≤ ∫⁻ t, A.indicator (fun _ => ENNReal.ofReal M) t ∂μ := lintegral_mono hpt
        _ = ENNReal.ofReal M * μ A := lintegral_indicator_const hA _
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal M⁻¹ := by gcongr
        _ = ENNReal.ofReal (M * M⁻¹) := (ENNReal.ofReal_mul (le_of_lt hM)).symm
        _ = 1 := by rw [mul_inv_cancel₀ (ne_of_gt hM), ENNReal.ofReal_one]
    rw [hset, csInf_Ioi]

private lemma ennreal_eq_zero_of_le_ofReal_small {a : ENNReal}
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → a ≤ ENNReal.ofReal ε) : a = 0 := by
  have ha_ne_top : a ≠ ⊤ := by
    have h1 : a ≤ ENNReal.ofReal 1 := h 1 zero_lt_one (le_refl 1)
    exact (lt_of_le_of_lt h1 ENNReal.ofReal_lt_top).ne
  by_contra ha_ne
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha_ne ha_ne_top
  let ε : ℝ := min 1 (a.toReal / 2)
  have hε_pos : 0 < ε := lt_min zero_lt_one (half_pos ha_pos)
  have hε_le : ε ≤ 1 := min_le_left _ _
  have hle : a ≤ ENNReal.ofReal ε := h ε hε_pos hε_le
  have htoReal : a.toReal ≤ ε := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (le_of_lt hε_pos)] at this
  have hlt : ε < a.toReal := lt_of_le_of_lt (min_le_right _ _) (half_lt_self ha_pos)
  linarith

private lemma part4_musielak_sep (phi : ℝ → ℝ) (hphi : IsPhiFunc phi)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (x : Ω → ℝ)
    (hx : inOrliczSpace phi μ x) :
    musielakFNorm phi μ x = 0 ↔ x =ᵐ[μ] (0 : Ω → ℝ) := by
  let S : Set ℝ := {r : ℝ | 0 < r ∧ modular phi μ (fun t => x t / r) ≤ ENNReal.ofReal r}
  have hS_nonempty : S.Nonempty := by
    rcases hx with ⟨_, c, hc, hfin⟩
    let r : ℝ := max c⁻¹ (modular phi μ (fun t => c * x t)).toReal + 1
    have hr_pos : 0 < r := by
      have : 0 < c⁻¹ := inv_pos.mpr hc
      linarith [le_max_left c⁻¹ (modular phi μ (fun t => c * x t)).toReal]
    have hcinv_le : c⁻¹ ≤ r := by
      linarith [le_max_left c⁻¹ (modular phi μ (fun t => c * x t)).toReal]
    have hmod_le_r : (modular phi μ (fun t => c * x t)).toReal ≤ r := by
      linarith [le_max_right c⁻¹ (modular phi μ (fun t => c * x t)).toReal]
    refine ⟨r, hr_pos, ?_⟩
    have hrinv_le : r⁻¹ ≤ c := by
      have h1 := inv_anti₀ (inv_pos.mpr hc) hcinv_le
      rwa [inv_inv] at h1
    have hmod_le : modular phi μ (fun t => x t / r) ≤ modular phi μ (fun t => c * x t) := by
      unfold modular
      refine lintegral_mono (fun t => ENNReal.ofReal_le_ofReal ?_)
      have habs : |x t / r| ≤ |c * x t| := by
        rw [div_eq_inv_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hr_pos), abs_of_pos hc]
        exact mul_le_mul_of_nonneg_right hrinv_le (abs_nonneg _)
      exact hphi.2.1 (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) habs
    calc
      modular phi μ (fun t => x t / r) ≤ modular phi μ (fun t => c * x t) := hmod_le
      _ = ENNReal.ofReal (modular phi μ (fun t => c * x t)).toReal :=
        (ENNReal.ofReal_toReal hfin.ne).symm
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hmod_le_r
  constructor
  · intro hzero
    change ∀ᵐ t ∂μ, x t = 0
    rw [ae_iff]
    have hsub : {t : Ω | ¬ x t = 0} ⊆ ⋃ n : ℕ, {t : Ω | (1 : ℝ) / ((n : ℝ) + 1) ≤ |x t|} := by
      intro t ht
      have hpos : 0 < |x t| := abs_pos.mpr ht
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact mem_iUnion.mpr ⟨n, le_of_lt hn⟩
    refine measure_mono_null hsub (measure_iUnion_null (fun n => ?_))
    let δ : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    let A : Set Ω := {t : Ω | δ ≤ |x t|}
    have hA : MeasurableSet A := measurableSet_le measurable_const hx.1.abs
    have hcδ_pos : 0 < ENNReal.ofReal (phi δ) :=
      ENNReal.ofReal_pos.mpr (hphi.2.2.2 δ hδ_pos)
    have hmul_zero : ENNReal.ofReal (phi δ) * μ A = 0 := by
      refine ennreal_eq_zero_of_le_ofReal_small (fun ε hε_pos hε_le => ?_)
      have hinf_lt : sInf S < ε := by
        change musielakFNorm phi μ x < ε
        linarith
      obtain ⟨r, hrS, hr_lt⟩ := exists_lt_of_csInf_lt hS_nonempty hinf_lt
      have hr_pos : 0 < r := hrS.1
      have hr_le_one : r ≤ 1 := le_trans (le_of_lt hr_lt) hε_le
      have hpt : ∀ t, A.indicator (fun _ => ENNReal.ofReal (phi δ)) t ≤
          ENNReal.ofReal (phi |x t / r|) := by
        intro t
        by_cases ht : t ∈ A
        · simp only [indicator_of_mem ht]
          have hδ_le : δ ≤ |x t / r| := by
            rw [abs_div, abs_of_pos hr_pos]
            have hxt_nn : 0 ≤ |x t| := abs_nonneg _
            calc
              δ ≤ |x t| := ht
              _ = |x t| / 1 := (div_one _).symm
              _ ≤ |x t| / r := div_le_div_of_nonneg_left hxt_nn hr_pos hr_le_one
          exact ENNReal.ofReal_le_ofReal
            (hphi.2.1 (mem_Ici.mpr (le_of_lt hδ_pos)) (mem_Ici.mpr (abs_nonneg _)) hδ_le)
        · simp [ht]
      calc
        ENNReal.ofReal (phi δ) * μ A
            = ∫⁻ t, A.indicator (fun _ => ENNReal.ofReal (phi δ)) t ∂μ :=
          (lintegral_indicator_const hA _).symm
        _ ≤ modular phi μ (fun t => x t / r) := lintegral_mono hpt
        _ ≤ ENNReal.ofReal r := hrS.2
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (le_of_lt hr_lt)
    rcases mul_eq_zero.mp hmul_zero with hc0 | hμ0
    · exact absurd hc0 hcδ_pos.ne'
    · exact hμ0
  · intro hae
    change sInf S = 0
    have hset : S = Ioi (0 : ℝ) := by
      ext r
      simp only [S, mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]
      intro _
      have hmod0 : modular phi μ (fun t => x t / r) = 0 := by
        unfold modular
        have hcongr : (fun t => ENNReal.ofReal (phi |x t / r|)) =ᵐ[μ] (fun _ => (0 : ENNReal)) := by
          filter_upwards [hae] with t ht
          simp [ht, hphi.2.2.1]
        rw [lintegral_congr_ae hcongr, lintegral_zero]
      rw [hmod0]
      exact zero_le
    rw [hset, csInf_Ioi]

end OMA.P_mo_250738_c2

theorem OMA.solution : type_of% @OMA.S_mo_250738_c2.main := by
  exact ⟨⟨OMA.P_mo_250738_c2.part1_jump_kernel,
          OMA.P_mo_250738_c2.part1_isPhiFunc,
          OMA.P_mo_250738_c2.part1_le_one,
          OMA.P_mo_250738_c2.part1_delta2,
          OMA.P_mo_250738_c2.part1_modular_split,
          OMA.P_mo_250738_c2.part1_char,
          OMA.P_mo_250738_c2.part1_linear⟩,
         ⟨OMA.P_mo_250738_c2.part2_finite_collapse,
          OMA.P_mo_250738_c2.part2_unbounded_counterexample⟩,
         ⟨⟨OMA.P_mo_250738_c2.part3_L2_sub,
           OMA.P_mo_250738_c2.part3_strict_L2,
           OMA.P_mo_250738_c2.part3_strict_L0⟩,
          OMA.P_mo_250738_c2.part3_count⟩,
         ⟨OMA.P_mo_250738_c2.part4_luxemburg_fail,
          OMA.P_mo_250738_c2.part4_musielak_sep⟩⟩
