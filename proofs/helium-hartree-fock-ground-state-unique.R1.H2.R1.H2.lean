import OMAReductions.R_helium_hartree_fock_ground_state_unique_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_helium_hartree_fock_ground_state_unique_R1_H2_R1_H2

open BigOperators MeasureTheory Filter Topology Real Set
open OMA.S_helium_hartree_fock_ground_state_unique
open OMA.R_helium_hartree_fock_ground_state_unique_R1
open OMA.R_helium_hartree_fock_ground_state_unique_R1_H2_R1
open scoped ComplexConjugate ENNReal Convolution

/-! ### Section 1: Elementary 1D calculus inequalities -/

private lemma hasDerivAt_norm_sq {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * (star (f x) * f').re) x := by
  have h1 : HasDerivAt (fun t => (f t).re ^ 2 + (f t).im ^ 2)
      (2 * (f x).re * f'.re + 2 * (f x).im * f'.im) x := by
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
    exact (((hr.pow 2).add (hi.pow 2)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
      (by simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]; ring)
  have heq : (fun t => ‖f t‖ ^ 2) = (fun t => (f t).re ^ 2 + (f t).im ^ 2) := by
    ext t; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [heq]; convert h1 using 1; simp [Complex.mul_re]; ring

private lemma norm_add_real_mul_sq (a b : ℂ) (c : ℝ) :
    ‖a + (c : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + 2 * c * (star b * a).re + c ^ 2 * ‖b‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma tendsto_intervalIntegral_Ioi_zero {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
    Tendsto (fun n : ℕ => ∫ r in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2), f r) atTop
      (𝓝 (∫ r in Set.Ioi (0 : ℝ), f r)) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let R : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hR_top : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_lt1 : ∀ n, ε n < 1 := fun n => by
    dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_gt1 : ∀ n, 1 < R n := fun n => by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_t0 : Tendsto ε atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hε_pos⟩
    exact (tendsto_inv_atTop_zero.comp hR_top).congr fun n => by simp [ε, R]
  have hsplit : ∀ n, ∫ r in ε n..R n, f r = (∫ r in ε n..1, f r) + (∫ r in 1..R n, f r) := by
    intro n
    have ha : IntervalIntegrable f volume (ε n) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_lt1 n).le).mpr
        (hf.mono_set fun x hx => lt_trans (hε_pos n) hx.1)
    have hb : IntervalIntegrable f volume 1 (R n) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hR_gt1 n).le).mpr
        (hf.mono_set fun x hx => lt_trans zero_lt_one hx.1)
    exact (intervalIntegral.integral_add_adjacent_intervals ha hb).symm
  change Tendsto (fun n => ∫ r in ε n..R n, f r) atTop _
  simp_rw [hsplit]
  have hf01 : IntegrableOn f (Set.uIcc 0 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (hf.mono_set Set.Ioc_subset_Ioi_self).congr_set_ae Ioc_ae_eq_Icc.symm
  have hF := intervalIntegral.continuousOn_primitive_interval hf01
  have ht1 : Tendsto (fun n => ∫ r in ε n..1, f r) atTop (𝓝 (∫ r in Set.Ioc (0 : ℝ) 1, f r)) := by
    have heq : ∀ n, ∫ r in ε n..1, f r = (∫ r in (0 : ℝ)..1, f r) - (∫ r in (0 : ℝ)..(ε n), f r) := by
      intro n
      have ha : IntervalIntegrable f volume 0 (ε n) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_pos n).le).mpr
          (hf.mono_set Set.Ioc_subset_Ioi_self)
      have hb : IntervalIntegrable f volume (ε n) 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_lt1 n).le).mpr
          (hf.mono_set fun x hx => lt_trans (hε_pos n) hx.1)
      linarith [intervalIntegral.integral_add_adjacent_intervals ha hb]
    simp_rw [heq]
    have h0 : Tendsto (fun n => ∫ r in (0 : ℝ)..(ε n), f r) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n => ∫ r in (0 : ℝ)..(ε n), f r) atTop (𝓝 (∫ t in (0 : ℝ)..(0 : ℝ), f t)) := by
        refine (hF 0 Set.left_mem_uIcc).tendsto.comp ?_
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hε_t0.mono_right nhdsWithin_le_nhds, Eventually.of_forall fun n => by
          rw [Set.uIcc_of_le zero_le_one]; exact ⟨(hε_pos n).le, (hε_lt1 n).le⟩⟩
      simpa only [intervalIntegral.integral_same] using hlim
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simpa using tendsto_const_nhds.sub h0
  have ht2 := intervalIntegral_tendsto_integral_Ioi 1
    (hf.mono_set (Set.Ioi_subset_Ioi zero_le_one)) hR_top
  have hunion : (∫ r in Set.Ioc (0 : ℝ) 1, f r) + (∫ r in Set.Ioi (1 : ℝ), f r) =
      ∫ r in Set.Ioi (0 : ℝ), f r := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
        Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [← hunion]
  exact ht1.add ht2

private lemma integral_Ioi_r2_exp2 (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-2 * r)) (Set.Ioi a) ∧
    ∫ r in Set.Ioi a, r ^ 2 * Real.exp (-2 * r) =
      ((2 * a ^ 2 + 2 * a + 1) / 4) * Real.exp (-2 * a) := by
  let G : ℝ → ℝ := fun t => -((2 * t ^ 2 + 2 * t + 1) / 4) * Real.exp (-2 * t)
  have hderiv : ∀ r ∈ Set.Ici a, HasDerivAt G (r ^ 2 * Real.exp (-2 * r)) r := by
    intro r _
    have h1 : HasDerivAt (fun t : ℝ => -((2 * t ^ 2 + 2 * t + 1) / 4)) (-((4 * r + 2) / 4)) r := by
      have hp : HasDerivAt (fun t : ℝ => 2 * t ^ 2 + 2 * t + 1) (4 * r + 2) r := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
        exact ((((hsq.const_mul 2).add ((hasDerivAt_id r).const_mul 2)).add (hasDerivAt_const r (1 : ℝ))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
      exact (hp.div_const 4).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (-2 * Real.exp (-2 * r)) r := by
      have hl : HasDerivAt (fun t : ℝ => (-2 : ℝ) * t) (-2) r := by simpa using (hasDerivAt_id r).const_mul (-2 : ℝ)
      exact hl.exp.congr_deriv (by ring)
    exact ((h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  have hpos : ∀ r ∈ Set.Ioi a, 0 ≤ r ^ 2 * Real.exp (-2 * r) := fun r _ => by positivity
  have htop : Tendsto G atTop (𝓝 0) := by
    have he : ∀ n : ℕ, Tendsto (fun t : ℝ => t ^ n * Real.exp (-2 * t)) atTop (𝓝 0) := by
      intro n
      have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have h2 : Tendsto (fun t : ℝ => (1 / (2 : ℝ) ^ n) * ((2 * t) ^ n * Real.exp (-(2 * t)))) atTop (𝓝 0) := by
        simpa using h.const_mul (1 / (2 : ℝ) ^ n)
      refine h2.congr fun t => ?_
      rw [mul_pow, show -(2 * t) = -2 * t by ring]; field_simp
    have hsum : Tendsto (fun t : ℝ =>
        -(1 / 2 : ℝ) * (t ^ 2 * Real.exp (-2 * t)) -
        (1 / 2 : ℝ) * (t ^ 1 * Real.exp (-2 * t)) -
        (1 / 4 : ℝ) * (t ^ 0 * Real.exp (-2 * t))) atTop (𝓝 0) := by
      simpa using (((he 2).const_mul (-(1 / 2 : ℝ))).sub ((he 1).const_mul (1 / 2 : ℝ))).sub ((he 0).const_mul (1 / 4 : ℝ))
    refine hsum.congr fun t => ?_; dsimp only [G]; ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htop, ?_⟩
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htop
  dsimp only [G] at hI; linarith

private lemma integrableOn_Ioi_pow_mul_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-a * r)) (Set.Ioi 0) := by
  have h1 : Tendsto (fun r : ℝ => r ^ k * Real.exp (-(a / 2) * r)) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop (half_pos ha))
    have h2 : Tendsto (fun t : ℝ => (1 / (a / 2) ^ k) * ((a / 2 * t) ^ k * Real.exp (-(a / 2 * t)))) atTop (𝓝 0) := by
      simpa using h.const_mul (1 / (a / 2) ^ k)
    refine h2.congr fun t => ?_
    rw [mul_pow, show -(a / 2 * t) = -(a / 2) * t by ring]
    have hne : (a / 2) ≠ 0 := (half_pos ha).ne'
    field_simp
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (h1.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  set R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [(Set.Ioc_union_Ioi_eq_Ioi hR'.le).symm, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun r : ℝ => r ^ k * Real.exp (-a * r)) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  · have hexp : IntegrableOn (fun r : ℝ => Real.exp (-(a / 2) * r)) (Set.Ioi R') :=
      integrableOn_exp_mul_Ioi (a := -(a / 2)) (by linarith) R'
    have hc : Continuous (fun r : ℝ => r ^ k * Real.exp (-a * r)) := by fun_prop
    refine hexp.mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrp : 0 < r := lt_trans hR' hr
    have hrR : R ≤ r := (le_max_left R 1).trans hr.le
    have hball := hR r hrR
    rw [Real.dist_eq, sub_zero] at hball
    rw [Real.norm_of_nonneg (by positivity)]
    have hle1 : r ^ k * Real.exp (-(a / 2) * r) ≤ 1 := by
      have := le_abs_self (r ^ k * Real.exp (-(a / 2) * r)); linarith
    have hdecomp : r ^ k * Real.exp (-a * r) = (r ^ k * Real.exp (-(a / 2) * r)) * Real.exp (-(a / 2) * r) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hdecomp]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hle1

private lemma wirtinger_2pi {f f' : ℝ → ℂ}
    (hf : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * π), HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc 0 (2 * π)))
    (hper : f (2 * π) = f 0)
    (hmean : ∫ x in (0 : ℝ)..(2 * π), f x = 0) :
    ∫ x in (0 : ℝ)..(2 * π), ‖f x‖ ^ 2 ≤ ∫ x in (0 : ℝ)..(2 * π), ‖f' x‖ ^ 2 := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hcont_f : ContinuousOn f (Set.Icc 0 (2 * π)) := fun x hx =>
    (hf x (by rwa [Set.uIcc_of_le h2pi.le])).continuousAt.continuousWithinAt
  have hL2_f : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * π))) :=
    (memLp_two_iff_integrable_sq_norm ((hcont_f.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
      (((hcont_f.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
  have hL2_f' : MemLp f' 2 (volume.restrict (Set.Ioc 0 (2 * π))) :=
    (memLp_two_iff_integrable_sq_norm ((hf'.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
      (((hf'.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
  have hint_f' : IntervalIntegrable f' volume 0 (2 * π) :=
    hf'.intervalIntegrable_of_Icc h2pi.le
  have hsum_f := hasSum_sq_fourierCoeffOn h2pi hL2_f
  have hsum_f' := hasSum_sq_fourierCoeffOn h2pi hL2_f'
  have hterm : ∀ n : ℤ, ‖fourierCoeffOn h2pi f n‖ ^ 2 ≤ ‖fourierCoeffOn h2pi f' n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [fourierCoeffOn_eq_integral]
      simp only [neg_zero, fourier_zero, one_smul, hmean, smul_zero, norm_zero,
        zero_pow (by decide : 2 ≠ 0)]
      positivity
    · rw [fourierCoeffOn_of_hasDerivAt h2pi hn hf hint_f', hper, sub_self, mul_zero, zero_sub]
      simp only [Complex.ofReal_zero, sub_zero, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have heq : 1 / (-2 * (π : ℂ) * Complex.I * (n : ℂ)) * (-(2 * (π : ℂ) * fourierCoeffOn h2pi f' n)) =
          (1 / (Complex.I * (n : ℂ))) * fourierCoeffOn h2pi f' n := by
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp
      rw [heq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hle : 1 / |(n : ℝ)| * ‖fourierCoeffOn h2pi f' n‖ ≤ 1 * ‖fourierCoeffOn h2pi f' n‖ := by
        gcongr; exact div_le_one_of_le₀ h1 (abs_nonneg _)
      rw [one_mul] at hle
      exact pow_le_pow_left₀ (by positivity) hle 2
  have hle := hasSum_le hterm hsum_f hsum_f'
  simp only [sub_zero, smul_eq_mul] at hle
  exact le_of_mul_le_mul_left hle (inv_pos.mpr h2pi)

private lemma tendsto_trim_zero_pi {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 π) :
    Tendsto (fun n : ℕ => ∫ θ in (π / (4 * ((n : ℝ) + 2)))..(π - π / (4 * ((n : ℝ) + 2))), h θ)
      atTop (𝓝 (∫ θ in (0 : ℝ)..π, h θ)) := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  let ε : ℕ → ℝ := fun n => π / (4 * ((n : ℝ) + 2))
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_lt : ∀ n, ε n < π / 4 := fun n => by
    dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
  have hε_t0 : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    simpa [ε, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul π
  have hpiε_t : Tendsto (fun n => π - ε n) atTop (𝓝 π) := by simpa using tendsto_const_nhds.sub hε_t0
  have hF := intervalIntegral.continuousOn_primitive_interval (by
    rw [Set.uIcc_of_le hpi.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp hh).congr_set_ae Ioc_ae_eq_Icc.symm)
  have hsplit : ∀ n, ∫ θ in ε n..(π - ε n), h θ =
      (∫ θ in (0 : ℝ)..(π - ε n), h θ) - (∫ θ in (0 : ℝ)..(ε n), h θ) := by
    intro n
    have ha : IntervalIntegrable h volume 0 (ε n) :=
      hh.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hpi.le]; exact ⟨(hε_pos n).le, by linarith [hε_lt n]⟩))
    have hb : IntervalIntegrable h volume (ε n) (π - ε n) :=
      hh.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hpi.le]; exact ⟨(hε_pos n).le, by linarith [hε_lt n]⟩)
        (by rw [Set.uIcc_of_le hpi.le]; exact ⟨by linarith [hε_lt n], by linarith [hε_pos n]⟩))
    linarith [intervalIntegral.integral_add_adjacent_intervals ha hb]
  change Tendsto (fun n : ℕ => ∫ θ in ε n..(π - ε n), h θ) atTop (𝓝 (∫ θ in (0 : ℝ)..π, h θ))
  simp_rw [hsplit]
  have hA : Tendsto (fun n => ∫ θ in (0 : ℝ)..(π - ε n), h θ) atTop (𝓝 (∫ θ in (0 : ℝ)..π, h θ)) := by
    refine (hF π Set.right_mem_uIcc).tendsto.comp ?_
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hpiε_t, Eventually.of_forall fun n => by
      rw [Set.uIcc_of_le hpi.le]; exact ⟨by linarith [hε_lt n], by linarith [hε_pos n]⟩⟩
  have hB : Tendsto (fun n => ∫ θ in (0 : ℝ)..(ε n), h θ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => ∫ θ in (0 : ℝ)..(ε n), h θ) atTop (𝓝 (∫ t in (0 : ℝ)..(0 : ℝ), h t)) := by
      refine (hF 0 Set.left_mem_uIcc).tendsto.comp ?_
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hε_t0, Eventually.of_forall fun n => by
        rw [Set.uIcc_of_le hpi.le]; exact ⟨(hε_pos n).le, by linarith [hε_lt n]⟩⟩
    simpa only [intervalIntegral.integral_same] using hlim
  simpa using hA.sub hB

private lemma theta_l1_ineq {g g' : ℝ → ℂ} {M : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 π))
    (hderiv : ∀ θ ∈ Set.Ioo 0 π, HasDerivAt g (g' θ) θ)
    (hg' : ContinuousOn g' (Set.Icc 0 π))
    (hM : 0 ≤ M)
    (hbound : ∀ θ ∈ Set.Ioo 0 π, ‖g θ‖ ≤ M * Real.sin θ) :
    2 * ∫ θ in (0 : ℝ)..π, ‖g θ‖ ^ 2 * Real.sin θ ≤
      (∫ θ in (0 : ℝ)..π, ‖g' θ‖ ^ 2 * Real.sin θ) +
      ∫ θ in (0 : ℝ)..π, ‖g θ‖ ^ 2 / Real.sin θ := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hε_ineq : ∀ ε : ℝ, 0 < ε → ε < π / 4 →
      0 ≤ (∫ θ in ε..(π - ε), ‖g' θ‖ ^ 2 * Real.sin θ) +
          (∫ θ in ε..(π - ε), ‖g θ‖ ^ 2 / Real.sin θ) -
          2 * (∫ θ in ε..(π - ε), ‖g θ‖ ^ 2 * Real.sin θ) -
          (Real.cos (π - ε) * ‖g (π - ε)‖ ^ 2 - Real.cos ε * ‖g ε‖ ^ 2) := by
    intro ε hε hε4
    have hle : ε ≤ π - ε := by linarith
    have hsub : Set.uIcc ε (π - ε) ⊆ Set.Ioo 0 π := by
      rw [Set.uIcc_of_le hle]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsub_icc : Set.Icc ε (π - ε) ⊆ Set.Icc 0 π := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsin_pos : ∀ θ ∈ Set.uIcc ε (π - ε), 0 < Real.sin θ := fun θ hθ =>
      Real.sin_pos_of_pos_of_lt_pi (hsub hθ).1 (hsub hθ).2
    have hsin_ne : ∀ θ ∈ Set.uIcc ε (π - ε), Real.sin θ ≠ 0 := fun θ hθ => (hsin_pos θ hθ).ne'
    have hF_deriv : ∀ θ ∈ Set.uIcc ε (π - ε),
        HasDerivAt (fun t => Real.cos t * ‖g t‖ ^ 2)
          (-Real.sin θ * ‖g θ‖ ^ 2 + Real.cos θ * (2 * (star (g θ) * g' θ).re)) θ := fun θ hθ =>
      (Real.hasDerivAt_cos θ).mul (hasDerivAt_norm_sq (hderiv θ (hsub hθ)))
    have h1_int : IntervalIntegrable (fun θ => ‖g' θ‖ ^ 2 * Real.sin θ) volume ε (π - ε) :=
      (((hg'.mono hsub_icc).norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hle
    have h2_int : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2 / Real.sin θ) volume ε (π - ε) :=
      (((hg.mono hsub_icc).norm.pow 2).div Real.continuous_sin.continuousOn
        (fun θ hθ => hsin_ne θ (by rwa [Set.uIcc_of_le hle]))).intervalIntegrable_of_Icc hle
    have h3_int : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2 * Real.sin θ) volume ε (π - ε) :=
      (((hg.mono hsub_icc).norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hle
    have hF'_int : IntervalIntegrable
        (fun θ => -Real.sin θ * ‖g θ‖ ^ 2 + Real.cos θ * (2 * (star (g θ) * g' θ).re)) volume ε (π - ε) :=
      (((Real.continuous_sin.neg.continuousOn).mul ((hg.mono hsub_icc).norm.pow 2)).add
        (Real.continuous_cos.continuousOn.mul (continuousOn_const.mul
          (Complex.continuous_re.comp_continuousOn
            ((Complex.continuous_conj.comp_continuousOn (hg.mono hsub_icc)).mul (hg'.mono hsub_icc)))))).intervalIntegrable_of_Icc hle
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
    have hnonneg : 0 ≤ ∫ θ in ε..(π - ε),
        (‖g' θ‖ ^ 2 * Real.sin θ + ‖g θ‖ ^ 2 / Real.sin θ - 2 * (‖g θ‖ ^ 2 * Real.sin θ) -
          (-Real.sin θ * ‖g θ‖ ^ 2 + Real.cos θ * (2 * (star (g θ) * g' θ).re))) := by
      refine intervalIntegral.integral_nonneg hle fun θ hθ => ?_
      have hsp := hsin_pos θ (by rwa [Set.uIcc_of_le hle]); have hsne := hsp.ne'
      have hsq : 0 ≤ Real.sin θ * ‖g' θ + ((-(Real.cos θ / Real.sin θ) : ℝ) : ℂ) * g θ‖ ^ 2 := by positivity
      have hid : Real.sin θ * ‖g' θ + ((-(Real.cos θ / Real.sin θ) : ℝ) : ℂ) * g θ‖ ^ 2 =
          ‖g' θ‖ ^ 2 * Real.sin θ + ‖g θ‖ ^ 2 / Real.sin θ - 2 * (‖g θ‖ ^ 2 * Real.sin θ) -
          (-Real.sin θ * ‖g θ‖ ^ 2 + Real.cos θ * (2 * (star (g θ) * g' θ).re)) := by
        rw [norm_add_real_mul_sq]
        have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
        field_simp; nlinarith [hcs]
      linarith
    rw [intervalIntegral.integral_sub ((h1_int.add h2_int).sub (h3_int.const_mul 2)) hF'_int,
        intervalIntegral.integral_sub (h1_int.add h2_int) (h3_int.const_mul 2),
        intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const_mul, hFTC] at hnonneg
    exact hnonneg
  let ε : ℕ → ℝ := fun n => π / (4 * ((n : ℝ) + 2))
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_lt : ∀ n, ε n < π / 4 := fun n => by
    dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
  have hε_t0 : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    simpa [ε, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul π
  have hpiε_t : Tendsto (fun n => π - ε n) atTop (𝓝 π) := by simpa using tendsto_const_nhds.sub hε_t0
  have hi1 : IntervalIntegrable (fun θ => ‖g' θ‖ ^ 2 * Real.sin θ) volume 0 π :=
    ((hg'.norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hpi.le
  have hi3 : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2 * Real.sin θ) volume 0 π :=
    ((hg.norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hpi.le
  have hi2 : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2 / Real.sin θ) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le]
    have hmeas : AEStronglyMeasurable (fun θ => ‖g θ‖ ^ 2 / Real.sin θ) (volume.restrict (Set.Ioo 0 π)) :=
      (((hg.mono Set.Ioo_subset_Icc_self).norm.pow 2).div Real.continuous_sin.continuousOn
        (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')).aestronglyMeasurable measurableSet_Ioo
    refine Integrable.mono' (g := fun _ => M ^ 2) (integrableOn_const (by simp)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖g θ‖ ^ 2 ≤ M ^ 2 * Real.sin θ ^ 2 := by
      calc ‖g θ‖ ^ 2 ≤ (M * Real.sin θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbound θ hθ) 2
        _ = M ^ 2 * Real.sin θ ^ 2 := by ring
    have h2 : ‖g θ‖ ^ 2 / Real.sin θ ≤ M ^ 2 * Real.sin θ := by rw [div_le_iff₀ hsp]; linarith
    exact h2.trans (mul_le_of_le_one_right (sq_nonneg M) (Real.sin_le_one θ))
  have hb1 : Tendsto (fun n => Real.cos (ε n) * ‖g (ε n)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by
      simpa using (((Real.continuous_sin.tendsto 0).comp hε_t0).pow 2).const_mul (M ^ 2))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖g (ε n)‖)]
    have h2 : ‖g (ε n)‖ ^ 2 ≤ M ^ 2 * Real.sin (ε n) ^ 2 := by
      calc ‖g (ε n)‖ ^ 2 ≤ (M * Real.sin (ε n)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hbound (ε n) ⟨hε_pos n, by linarith [hε_lt n]⟩) 2
        _ = M ^ 2 * Real.sin (ε n) ^ 2 := by ring
    calc |Real.cos (ε n)| * ‖g (ε n)‖ ^ 2 ≤ 1 * (M ^ 2 * Real.sin (ε n) ^ 2) :=
          mul_le_mul (Real.abs_cos_le_one _) h2 (sq_nonneg _) zero_le_one
      _ = M ^ 2 * Real.sin (ε n) ^ 2 := one_mul _
  have hb2 : Tendsto (fun n => Real.cos (π - ε n) * ‖g (π - ε n)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by
      simpa only [Real.sin_pi, zero_pow two_ne_zero, mul_zero] using
        (((Real.continuous_sin.tendsto π).comp hpiε_t).pow 2).const_mul (M ^ 2))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖g (π - ε n)‖)]
    have h2 : ‖g (π - ε n)‖ ^ 2 ≤ M ^ 2 * Real.sin (π - ε n) ^ 2 := by
      calc ‖g (π - ε n)‖ ^ 2 ≤ (M * Real.sin (π - ε n)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hbound (π - ε n) ⟨by linarith [hε_lt n], by linarith [hε_pos n]⟩) 2
        _ = M ^ 2 * Real.sin (π - ε n) ^ 2 := by ring
    calc |Real.cos (π - ε n)| * ‖g (π - ε n)‖ ^ 2 ≤ 1 * (M ^ 2 * Real.sin (π - ε n) ^ 2) :=
          mul_le_mul (Real.abs_cos_le_one _) h2 (sq_nonneg _) zero_le_one
      _ = M ^ 2 * Real.sin (π - ε n) ^ 2 := one_mul _
  have hlim := (((tendsto_trim_zero_pi hi1).add (tendsto_trim_zero_pi hi2)).sub
    ((tendsto_trim_zero_pi hi3).const_mul 2)).sub (hb2.sub hb1)
  have hge := ge_of_tendsto hlim (Eventually.of_forall fun n => hε_ineq (ε n) (hε_pos n) (hε_lt n))
  linarith

private lemma theta_legendre_poincare {g g' : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc 0 π))
    (hderiv : ∀ θ ∈ Set.Ioo 0 π, HasDerivAt g (g' θ) θ)
    (hg' : ContinuousOn g' (Set.Icc 0 π))
    (hmean : ∫ θ in (0 : ℝ)..π, g θ * (Real.sin θ : ℂ) = 0) :
    2 * ∫ θ in (0 : ℝ)..π, ‖g θ‖ ^ 2 * Real.sin θ ≤
      ∫ θ in (0 : ℝ)..π, ‖g' θ‖ ^ 2 * Real.sin θ := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  let V : ℝ → ℂ := fun θ => ∫ t in (0 : ℝ)..θ, g t * (Real.sin t : ℂ)
  have hgsin_cont : ContinuousOn (fun t => g t * (Real.sin t : ℂ)) (Set.Icc 0 π) :=
    hg.mul (Complex.continuous_ofReal.comp Real.continuous_sin).continuousOn
  have hV_deriv : ∀ θ ∈ Set.Ioo 0 π, HasDerivAt V (g θ * (Real.sin θ : ℂ)) θ := fun θ hθ =>
    intervalIntegral.integral_hasDerivAt_right
      ((hgsin_cont.mono (Set.Icc_subset_Icc_right hθ.2.le)).intervalIntegrable_of_Icc hθ.1.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hgsin_cont.mono Set.Ioo_subset_Icc_self) θ hθ)
      (hgsin_cont.continuousAt (Icc_mem_nhds hθ.1 hθ.2))
  have hV_cont : ContinuousOn V (Set.Icc 0 π) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ)) (b := π)
      (f := fun t => g t * (Real.sin t : ℂ)) (by
        rw [Set.uIcc_of_le hpi.le]; exact hgsin_cont.integrableOn_compact isCompact_Icc)
    rwa [Set.uIcc_of_le hpi.le] at h
  have hV0 : V 0 = 0 := intervalIntegral.integral_same
  have hVpi : V π = 0 := hmean
  obtain ⟨M, hM_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hV_bound : ∀ θ ∈ Set.Ioo 0 π, ‖V θ‖ ≤ M₀ * Real.sin θ ^ 2 := by
    intro θ hθ
    have h1 : ‖V θ‖ ≤ M₀ * (1 - Real.cos θ) := by
      calc ‖V θ‖ ≤ ∫ t in (0 : ℝ)..θ, ‖g t * (Real.sin t : ℂ)‖ := intervalIntegral.norm_integral_le_integral_norm hθ.1.le
        _ ≤ ∫ t in (0 : ℝ)..θ, M₀ * Real.sin t := by
            refine intervalIntegral.integral_mono_on hθ.1.le
              ((hgsin_cont.mono (Set.Icc_subset_Icc_right hθ.2.le)).norm.intervalIntegrable_of_Icc hθ.1.le)
              ((Real.continuous_sin.continuousOn.const_mul M₀).intervalIntegrable_of_Icc hθ.1.le) fun t ht => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hθ.2.le))]
            exact mul_le_mul_of_nonneg_right ((hM_bound t ⟨ht.1, ht.2.trans hθ.2.le⟩).trans (le_max_left _ _))
              (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hθ.2.le))
        _ = M₀ * (1 - Real.cos θ) := by rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero]
    have h2 : ‖V θ‖ ≤ M₀ * (1 + Real.cos θ) := by
      have heq : V θ = -(∫ t in θ..π, g t * (Real.sin t : ℂ)) := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hgsin_cont.mono (Set.Icc_subset_Icc_right hθ.2.le)).intervalIntegrable_of_Icc (μ := volume) hθ.1.le)
          ((hgsin_cont.mono (Set.Icc_subset_Icc_left hθ.1.le)).intervalIntegrable_of_Icc (μ := volume) hθ.2.le)
        rw [hmean] at hadd; exact eq_neg_of_add_eq_zero_left hadd
      calc ‖V θ‖ = ‖∫ t in θ..π, g t * (Real.sin t : ℂ)‖ := by rw [heq, norm_neg]
        _ ≤ ∫ t in θ..π, ‖g t * (Real.sin t : ℂ)‖ := intervalIntegral.norm_integral_le_integral_norm hθ.2.le
        _ ≤ ∫ t in θ..π, M₀ * Real.sin t := by
            refine intervalIntegral.integral_mono_on hθ.2.le
              ((hgsin_cont.mono (Set.Icc_subset_Icc_left hθ.1.le)).norm.intervalIntegrable_of_Icc hθ.2.le)
              ((Real.continuous_sin.continuousOn.const_mul M₀).intervalIntegrable_of_Icc hθ.2.le) fun t ht => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hθ.1.le.trans ht.1) ht.2)]
            exact mul_le_mul_of_nonneg_right ((hM_bound t ⟨hθ.1.le.trans ht.1, ht.2⟩).trans (le_max_left _ _))
              (Real.sin_nonneg_of_nonneg_of_le_pi (hθ.1.le.trans ht.1) ht.2)
        _ = M₀ * (1 + Real.cos θ) := by rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi]; ring
    have hsq_id : (1 - Real.cos θ) * (1 + Real.cos θ) = Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    by_cases hc : 0 ≤ Real.cos θ
    · exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith [hsq_id, Real.cos_le_one θ]) hM₀)
    · exact h2.trans (mul_le_mul_of_nonneg_left (by nlinarith [hsq_id, Real.neg_one_le_cos θ]) hM₀)
  have hC_int : IntervalIntegrable (fun θ => ‖V θ‖ ^ 2 / Real.sin θ) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le]
    have hmeas : AEStronglyMeasurable (fun θ => ‖V θ‖ ^ 2 / Real.sin θ) (volume.restrict (Set.Ioo 0 π)) :=
      (((hV_cont.mono Set.Ioo_subset_Icc_self).norm.pow 2).div Real.continuous_sin.continuousOn
        (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')).aestronglyMeasurable measurableSet_Ioo
    refine Integrable.mono' (g := fun _ => M₀ ^ 2) (integrableOn_const (by simp)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖V θ‖ ^ 2 ≤ M₀ ^ 2 * Real.sin θ ^ 4 := by
      calc ‖V θ‖ ^ 2 ≤ (M₀ * Real.sin θ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hV_bound θ hθ) 2
        _ = M₀ ^ 2 * Real.sin θ ^ 4 := by ring
    have h2 : ‖V θ‖ ^ 2 / Real.sin θ ≤ M₀ ^ 2 * Real.sin θ ^ 3 := by rw [div_le_iff₀ hsp]; linarith
    have h3 : Real.sin θ ^ 3 ≤ 1 := by
      calc Real.sin θ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hsp.le (Real.sin_le_one θ) 3
        _ = 1 := one_pow 3
    exact h2.trans (mul_le_of_le_one_right (sq_nonneg M₀) h3)
  have hstepA : 2 * ∫ θ in (0 : ℝ)..π, ‖V θ‖ ^ 2 / Real.sin θ ≤
      ∫ θ in (0 : ℝ)..π, ‖g θ‖ ^ 2 * Real.sin θ := by
    have hε_ineq : ∀ ε : ℝ, 0 < ε → ε < π / 4 →
        0 ≤ (∫ θ in ε..(π - ε), ‖g θ‖ ^ 2 * Real.sin θ) -
            2 * (∫ θ in ε..(π - ε), ‖V θ‖ ^ 2 / Real.sin θ) -
            (2 * Real.cos (π - ε) / Real.sin (π - ε) ^ 2 * ‖V (π - ε)‖ ^ 2 -
             2 * Real.cos ε / Real.sin ε ^ 2 * ‖V ε‖ ^ 2) := by
      intro ε hε hε4
      have hle : ε ≤ π - ε := by linarith
      have hsub : Set.uIcc ε (π - ε) ⊆ Set.Ioo 0 π := by
        rw [Set.uIcc_of_le hle]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hsub_icc : Set.Icc ε (π - ε) ⊆ Set.Icc 0 π := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hsin_pos : ∀ θ ∈ Set.uIcc ε (π - ε), 0 < Real.sin θ := fun θ hθ =>
        Real.sin_pos_of_pos_of_lt_pi (hsub hθ).1 (hsub hθ).2
      have hsin_ne : ∀ θ ∈ Set.uIcc ε (π - ε), Real.sin θ ≠ 0 := fun θ hθ => (hsin_pos θ hθ).ne'
      have hF_deriv : ∀ θ ∈ Set.uIcc ε (π - ε),
          HasDerivAt (fun t => (2 * Real.cos t / Real.sin t ^ 2) * ‖V t‖ ^ 2)
            (((-2 * Real.sin θ ^ 2 - 4 * Real.cos θ ^ 2) / Real.sin θ ^ 3) * ‖V θ‖ ^ 2 +
              (2 * Real.cos θ / Real.sin θ ^ 2) * (2 * (star (V θ) * (g θ * (Real.sin θ : ℂ))).re)) θ := by
        intro θ hθ
        have hsne := hsin_ne θ hθ
        have hd1 : HasDerivAt (fun t => 2 * Real.cos t / Real.sin t ^ 2)
            ((-2 * Real.sin θ ^ 2 - 4 * Real.cos θ ^ 2) / Real.sin θ ^ 3) θ :=
          ((((Real.hasDerivAt_cos θ).const_mul 2).div ((Real.hasDerivAt_sin θ).pow 2) (pow_ne_zero 2 hsne)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_sub_cancel, pow_one]; field_simp; ring)
        exact (hd1.mul (hasDerivAt_norm_sq (hV_deriv θ (hsub hθ)))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have h1_int : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2 * Real.sin θ) volume ε (π - ε) :=
        (((hg.mono hsub_icc).norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hle
      have h2_int : IntervalIntegrable (fun θ => ‖V θ‖ ^ 2 / Real.sin θ) volume ε (π - ε) :=
        (((hV_cont.mono hsub_icc).norm.pow 2).div Real.continuous_sin.continuousOn
          (fun θ hθ => hsin_ne θ (by rwa [Set.uIcc_of_le hle]))).intervalIntegrable_of_Icc hle
      have hF'_int : IntervalIntegrable
          (fun θ => ((-2 * Real.sin θ ^ 2 - 4 * Real.cos θ ^ 2) / Real.sin θ ^ 3) * ‖V θ‖ ^ 2 +
            (2 * Real.cos θ / Real.sin θ ^ 2) * (2 * (star (V θ) * (g θ * (Real.sin θ : ℂ))).re)) volume ε (π - ε) := by
        refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
        have hsn : ∀ θ ∈ Set.Icc ε (π - ε), Real.sin θ ≠ 0 := fun θ hθ => hsin_ne θ (by rwa [Set.uIcc_of_le hle])
        exact (((continuousOn_const.mul (Real.continuous_sin.continuousOn.pow 2)).sub
          (continuousOn_const.mul (Real.continuous_cos.continuousOn.pow 2))).div
          (Real.continuous_sin.continuousOn.pow 3) (fun θ hθ => pow_ne_zero 3 (hsn θ hθ)) |>.mul
            ((hV_cont.mono hsub_icc).norm.pow 2)).add
          (((continuousOn_const.mul Real.continuous_cos.continuousOn).div
            (Real.continuous_sin.continuousOn.pow 2) (fun θ hθ => pow_ne_zero 2 (hsn θ hθ))).mul
            (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
              ((Complex.continuous_conj.comp_continuousOn (hV_cont.mono hsub_icc)).mul (hgsin_cont.mono hsub_icc)))))
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
      have hnonneg : 0 ≤ ∫ θ in ε..(π - ε),
          (‖g θ‖ ^ 2 * Real.sin θ - 2 * (‖V θ‖ ^ 2 / Real.sin θ) -
            (((-2 * Real.sin θ ^ 2 - 4 * Real.cos θ ^ 2) / Real.sin θ ^ 3) * ‖V θ‖ ^ 2 +
              (2 * Real.cos θ / Real.sin θ ^ 2) * (2 * (star (V θ) * (g θ * (Real.sin θ : ℂ))).re))) := by
        refine intervalIntegral.integral_nonneg hle fun θ hθ => ?_
        have hsp := hsin_pos θ (by rwa [Set.uIcc_of_le hle]); have hsne := hsp.ne'
        have hsq : 0 ≤ (1 / Real.sin θ) * ‖g θ * (Real.sin θ : ℂ) + ((-(2 * Real.cos θ / Real.sin θ) : ℝ) : ℂ) * V θ‖ ^ 2 := by positivity
        have hid : (1 / Real.sin θ) * ‖g θ * (Real.sin θ : ℂ) + ((-(2 * Real.cos θ / Real.sin θ) : ℝ) : ℂ) * V θ‖ ^ 2 =
            ‖g θ‖ ^ 2 * Real.sin θ - 2 * (‖V θ‖ ^ 2 / Real.sin θ) -
            (((-2 * Real.sin θ ^ 2 - 4 * Real.cos θ ^ 2) / Real.sin θ ^ 3) * ‖V θ‖ ^ 2 +
              (2 * Real.cos θ / Real.sin θ ^ 2) * (2 * (star (V θ) * (g θ * (Real.sin θ : ℂ))).re)) := by
          rw [norm_add_real_mul_sq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsp.le, mul_pow]
          field_simp; ring
        linarith
      rw [intervalIntegral.integral_sub (h1_int.sub (h2_int.const_mul 2)) hF'_int,
          intervalIntegral.integral_sub h1_int (h2_int.const_mul 2), intervalIntegral.integral_const_mul, hFTC] at hnonneg
      exact hnonneg
    let ε : ℕ → ℝ := fun n => π / (4 * ((n : ℝ) + 2))
    have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
    have hε_lt : ∀ n, ε n < π / 4 := fun n => by
      dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
    have hε_t0 : Tendsto ε atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 2)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
      simpa [ε, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul π
    have hpiε_t : Tendsto (fun n => π - ε n) atTop (𝓝 π) := by simpa using tendsto_const_nhds.sub hε_t0
    have hi1 : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2 * Real.sin θ) volume 0 π :=
      ((hg.norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hpi.le
    have hb_bound : ∀ θ ∈ Set.Ioo 0 π,
        ‖2 * Real.cos θ / Real.sin θ ^ 2 * ‖V θ‖ ^ 2‖ ≤ 2 * M₀ ^ 2 * Real.sin θ ^ 2 := by
      intro θ hθ
      have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2; have hsne := hsp.ne'
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (sq_nonneg (Real.sin θ)), abs_of_nonneg (sq_nonneg ‖V θ‖)]
      have hV2 : ‖V θ‖ ^ 2 ≤ M₀ ^ 2 * Real.sin θ ^ 4 := by
        calc ‖V θ‖ ^ 2 ≤ (M₀ * Real.sin θ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hV_bound θ hθ) 2
          _ = M₀ ^ 2 * Real.sin θ ^ 4 := by ring
      have h1 : 2 * |Real.cos θ| / Real.sin θ ^ 2 * ‖V θ‖ ^ 2 ≤
          2 * 1 / Real.sin θ ^ 2 * (M₀ ^ 2 * Real.sin θ ^ 4) := by gcongr; exact Real.abs_cos_le_one _
      refine h1.trans_eq ?_; field_simp
    have hb1 : Tendsto (fun n => 2 * Real.cos (ε n) / Real.sin (ε n) ^ 2 * ‖V (ε n)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hb_bound (ε n) ⟨hε_pos n, by linarith [hε_lt n]⟩) (by
        simpa using (((Real.continuous_sin.tendsto 0).comp hε_t0).pow 2).const_mul (2 * M₀ ^ 2))
    have hb2 : Tendsto (fun n => 2 * Real.cos (π - ε n) / Real.sin (π - ε n) ^ 2 * ‖V (π - ε n)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hb_bound (π - ε n) ⟨by linarith [hε_lt n], by linarith [hε_pos n]⟩) (by
        simpa using (((Real.continuous_sin.tendsto π).comp hpiε_t).pow 2).const_mul (2 * M₀ ^ 2))
    have hlim := ((tendsto_trim_zero_pi hi1).sub ((tendsto_trim_zero_pi hC_int).const_mul 2)).sub (hb2.sub hb1)
    have hge := ge_of_tendsto hlim (Eventually.of_forall fun n => hε_ineq (ε n) (hε_pos n) (hε_lt n))
    linarith
  have hIBP : ∫ θ in (0 : ℝ)..π, ‖g θ‖ ^ 2 * Real.sin θ =
      -∫ θ in (0 : ℝ)..π, (star (g' θ) * V θ).re := by
    have hF_deriv : ∀ θ ∈ Set.Ioo 0 π,
        HasDerivAt (fun t => (star (g t) * V t).re)
          ((star (g' θ) * V θ).re + ‖g θ‖ ^ 2 * Real.sin θ) θ := by
      intro θ hθ
      have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ
        (((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ (hderiv θ hθ)).mul (hV_deriv θ hθ)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      refine hre.congr_deriv ?_
      have hconj_coe : ∀ z : ℂ, (Complex.conjCLE : ℂ →L[ℝ] ℂ) z = star z := fun _ => rfl
      simp only [Function.comp_apply, Complex.reCLM_apply, hconj_coe, Complex.conjCLE_apply,
        ← Complex.star_def, Complex.add_re]
      congr 1
      rw [← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_re]
    have h1_int : IntervalIntegrable (fun θ => (star (g' θ) * V θ).re) volume 0 π :=
      (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn hg').mul hV_cont)).intervalIntegrable_of_Icc hpi.le
    have h2_int : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2 * Real.sin θ) volume 0 π :=
      ((hg.norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hpi.le
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpi.le
      (Complex.continuous_re.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn hg).mul hV_cont))
      hF_deriv (h1_int.add h2_int)
    dsimp only [Function.comp_apply, Pi.mul_apply] at hFTC
    rw [hVpi, hV0, mul_zero, mul_zero, Complex.zero_re, sub_self, intervalIntegral.integral_add h1_int h2_int] at hFTC
    linarith
  have hCS : ∫ θ in (0 : ℝ)..π, ‖g θ‖ ^ 2 * Real.sin θ ≤
      (1 / 4 : ℝ) * (∫ θ in (0 : ℝ)..π, ‖g' θ‖ ^ 2 * Real.sin θ) +
      ∫ θ in (0 : ℝ)..π, ‖V θ‖ ^ 2 / Real.sin θ := by
    have hpt : ∀ θ ∈ Set.Ioo 0 π, -(star (g' θ) * V θ).re ≤
        (1 / 4 : ℝ) * (‖g' θ‖ ^ 2 * Real.sin θ) + ‖V θ‖ ^ 2 / Real.sin θ := by
      intro θ hθ
      have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hre : -(star (g' θ) * V θ).re ≤ ‖g' θ‖ * ‖V θ‖ :=
        (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star]))
      have hsq : 0 ≤ (Real.sqrt (Real.sin θ) / 2 * ‖g' θ‖ - ‖V θ‖ / Real.sqrt (Real.sin θ)) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt (Real.sin θ) ≠ 0 := (Real.sqrt_pos.mpr hsp).ne'
      have hs2 : Real.sqrt (Real.sin θ) ^ 2 = Real.sin θ := Real.sq_sqrt hsp.le
      have hexp : (Real.sqrt (Real.sin θ) / 2 * ‖g' θ‖ - ‖V θ‖ / Real.sqrt (Real.sin θ)) ^ 2 =
          (1 / 4 : ℝ) * (‖g' θ‖ ^ 2 * Real.sin θ) - ‖g' θ‖ * ‖V θ‖ + ‖V θ‖ ^ 2 / Real.sin θ := by
        field_simp; rw [hs2]; ring
      linarith
    have h1_int : IntervalIntegrable (fun θ => -(star (g' θ) * V θ).re) volume 0 π :=
      (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn hg').mul hV_cont)).neg.intervalIntegrable_of_Icc hpi.le
    have hB_int : IntervalIntegrable (fun θ => ‖g' θ‖ ^ 2 * Real.sin θ) volume 0 π :=
      ((hg'.norm.pow 2).mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hpi.le
    have hmono : ∫ θ in (0 : ℝ)..π, -(star (g' θ) * V θ).re ≤
        ∫ θ in (0 : ℝ)..π, ((1 / 4 : ℝ) * (‖g' θ‖ ^ 2 * Real.sin θ) + ‖V θ‖ ^ 2 / Real.sin θ) := by
      rw [intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le hpi.le]
      refine integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp h1_int)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp ((hB_int.const_mul _).add hC_int)) ?_
      change ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 π), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [show ∀ᵐ θ ∂volume, θ ≠ π by simp [ae_iff]] with θ hne hθ
      exact hpt θ ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add (hB_int.const_mul _) hC_int,
        intervalIntegral.integral_const_mul] at hmono
    linarith [hIBP, hmono]
  linarith [hstepA, hCS]

private lemma radial_l1_ineq {w w' : ℝ → ℂ} {C0 : ℝ}
    (hw : ContinuousOn w (Set.Ioi 0))
    (hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt w (w' r) r)
    (hw' : ContinuousOn w' (Set.Ioi 0))
    (hC0 : 0 ≤ C0)
    (h0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖w r‖ ≤ C0 * r ^ 2)
    (hinf : Tendsto (fun r : ℝ => (1 / 2 - 2 / r) * ‖w r‖ ^ 2) atTop (𝓝 0))
    (hint1 : IntegrableOn (fun r => ‖w' r‖ ^ 2) (Set.Ioi 0))
    (hint2 : IntegrableOn (fun r => ‖w r‖ ^ 2 / r ^ 2) (Set.Ioi 0))
    (hint3 : IntegrableOn (fun r => ‖w r‖ ^ 2 / r) (Set.Ioi 0))
    (hint4 : IntegrableOn (fun r => ‖w r‖ ^ 2) (Set.Ioi 0)) :
    0 ≤ ∫ r in Set.Ioi (0 : ℝ),
      ((1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) := by
  have hint_all : IntegrableOn
      (fun r => (1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) (Set.Ioi 0) := by
    have heq : (fun r => (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) =
        (fun r => ‖w r‖ ^ 2 / r ^ 2 - ‖w r‖ ^ 2 / r + (1 / 8 : ℝ) * ‖w r‖ ^ 2) := by ext r; ring
    exact (hint1.const_mul _).add (by rw [heq]; exact (hint2.sub hint3).add (hint4.const_mul _))
  have hseg : ∀ ε R : ℝ, 0 < ε → ε < R →
      0 ≤ (∫ r in ε..R, ((1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2)) +
          ((1 / 2 : ℝ) * (1 / 2 - 2 / R) * ‖w R‖ ^ 2 - (1 / 2 : ℝ) * (1 / 2 - 2 / ε) * ‖w ε‖ ^ 2) := by
    intro ε R hε hεR
    have hle := hεR.le
    have hsub : Set.uIcc ε R ⊆ Set.Ioi 0 := by rw [Set.uIcc_of_le hle]; intro r hr; exact lt_of_lt_of_le hε hr.1
    have hsub_icc : Set.Icc ε R ⊆ Set.Ioi 0 := fun r hr => lt_of_lt_of_le hε hr.1
    have hF_deriv : ∀ r ∈ Set.uIcc ε R,
        HasDerivAt (fun t => (1 / 2 : ℝ) * (1 / 2 - 2 / t) * ‖w t‖ ^ 2)
          ((1 / r ^ 2) * ‖w r‖ ^ 2 + (1 / 2 - 2 / r) * (star (w r) * w' r).re) r := by
      intro r hr
      have hrne : r ≠ 0 := (hsub hr).ne'
      have hd1 : HasDerivAt (fun t => (1 / 2 : ℝ) * (1 / 2 - 2 / t)) (1 / r ^ 2) r := by
        have h2 : HasDerivAt (fun t => (1 / 2 : ℝ) * (1 / 2 - 2 * t⁻¹))
            ((1 / 2 : ℝ) * (0 - 2 * (-(r ^ 2)⁻¹))) r :=
          ((hasDerivAt_const r (1 / 2 : ℝ)).sub ((hasDerivAt_inv hrne).const_mul 2)).const_mul (1 / 2 : ℝ)
        convert h2 using 1
        · ext t; ring
        · field_simp; ring
      exact ((hd1.mul (hasDerivAt_norm_sq (hderiv r (hsub hr)))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    have hF'_int : IntervalIntegrable
        (fun r => (1 / r ^ 2) * ‖w r‖ ^ 2 + (1 / 2 - 2 / r) * (star (w r) * w' r).re) volume ε R := by
      refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
      have hne : ∀ r ∈ Set.Icc ε R, r ≠ 0 := fun r hr => (hsub_icc hr).ne'
      exact ((continuousOn_const.div (continuousOn_id.pow 2) (fun r hr => pow_ne_zero 2 (hne r hr))).mul
        ((hw.mono hsub_icc).norm.pow 2)).add
        ((continuousOn_const.sub (continuousOn_const.div continuousOn_id hne)).mul
          (Complex.continuous_re.comp_continuousOn
            ((Complex.continuous_conj.comp_continuousOn (hw.mono hsub_icc)).mul (hw'.mono hsub_icc))))
    have hmain_int : IntervalIntegrable
        (fun r => (1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) volume ε R := by
      refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
      have hne : ∀ r ∈ Set.Icc ε R, r ≠ 0 := fun r hr => (hsub_icc hr).ne'
      exact (continuousOn_const.mul ((hw'.mono hsub_icc).norm.pow 2)).add
        ((((continuousOn_const.div (continuousOn_id.pow 2) (fun r hr => pow_ne_zero 2 (hne r hr))).sub
          (continuousOn_const.div continuousOn_id hne)).add continuousOn_const).mul
          ((hw.mono hsub_icc).norm.pow 2))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
    have hnonneg : 0 ≤ ∫ r in ε..R,
        (((1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) +
          ((1 / r ^ 2) * ‖w r‖ ^ 2 + (1 / 2 - 2 / r) * (star (w r) * w' r).re)) := by
      refine intervalIntegral.integral_nonneg hle fun r hr => ?_
      have hrne : r ≠ 0 := (hsub_icc hr).ne'
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖w' r + (((1 / 2 - 2 / r : ℝ)) : ℂ) * w r‖ ^ 2 := by positivity
      have hid : (1 / 2 : ℝ) * ‖w' r + (((1 / 2 - 2 / r : ℝ)) : ℂ) * w r‖ ^ 2 =
          ((1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) +
          ((1 / r ^ 2) * ‖w r‖ ^ 2 + (1 / 2 - 2 / r) * (star (w r) * w' r).re) := by
        rw [norm_add_real_mul_sq]; field_simp; ring
      linarith
    rw [intervalIntegral.integral_add hmain_int hF'_int, hFTC] at hnonneg
    exact hnonneg
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let R : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hR_top : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_lt1 : ∀ n, ε n < 1 := fun n => by
    dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_ltR : ∀ n, ε n < R n := fun n => by
    have := hε_lt1 n; dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_t0 : Tendsto ε atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hR_top).congr fun n => by simp [ε, R]
  have hb_inf : Tendsto (fun n => (1 / 2 : ℝ) * (1 / 2 - 2 / R n) * ‖w (R n)‖ ^ 2) atTop (𝓝 0) := by
    simpa [mul_assoc] using (hinf.comp hR_top).const_mul (1 / 2 : ℝ)
  have hb_zero : Tendsto (fun n => (1 / 2 : ℝ) * (1 / 2 - 2 / ε n) * ‖w (ε n)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using (hε_t0.pow 3).const_mul ((3 / 2 : ℝ) * C0 ^ 2))
    have hεp := hε_pos n; have hε1 := hε_lt1 n
    have hw_le : ‖w (ε n)‖ ^ 2 ≤ C0 ^ 2 * ε n ^ 4 := by
      calc ‖w (ε n)‖ ^ 2 ≤ (C0 * ε n ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h0 (ε n) ⟨hεp, hε1⟩) 2
        _ = C0 ^ 2 * ε n ^ 4 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg ‖w (ε n)‖)]
    have hcoeff : |1 / 2 - 2 / ε n| ≤ 3 / ε n := by
      rw [abs_le]
      have h2gt : 2 < 2 / ε n := by rw [lt_div_iff₀ hεp]; linarith
      have hle3 : 2 / ε n ≤ 3 / ε n := by gcongr; norm_num
      constructor <;> linarith
    have h3pos : 0 ≤ 3 / ε n := by positivity
    calc (1 / 2 : ℝ) * |1 / 2 - 2 / ε n| * ‖w (ε n)‖ ^ 2
        ≤ (1 / 2 : ℝ) * (3 / ε n) * (C0 ^ 2 * ε n ^ 4) := by gcongr
      _ = (3 / 2 : ℝ) * C0 ^ 2 * ε n ^ 3 := by field_simp
  have hlim := (tendsto_intervalIntegral_Ioi_zero hint_all).add (hb_inf.sub hb_zero)
  have hge := ge_of_tendsto hlim (Eventually.of_forall fun n => hseg (ε n) (R n) (hε_pos n) (hε_ltR n))
  linarith

private lemma radial_l1_psi {ψ ψ' : ℝ → ℂ} {R0 M : ℝ}
    (hR0 : 0 < R0)
    (hψ : ContinuousOn ψ (Set.Ici 0))
    (hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ (ψ' r) r)
    (hψ' : ContinuousOn ψ' (Set.Ici 0))
    (hM : 0 ≤ M)
    (h0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖ψ r‖ ≤ M * r)
    (hsupp : ∀ r ≥ R0, ψ r = 0) :
    0 ≤ ∫ r in Set.Ioi (0 : ℝ),
      ((1 / 2 : ℝ) * r ^ 2 * ‖ψ' r‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖ψ r‖ ^ 2) := by
  let w : ℝ → ℂ := fun r => (r : ℂ) * ψ r
  let w' : ℝ → ℂ := fun r => ψ r + (r : ℂ) * ψ' r
  have hw_cont : ContinuousOn w (Set.Ici 0) := Complex.continuous_ofReal.continuousOn.mul hψ
  have hw'_cont : ContinuousOn w' (Set.Ici 0) := hψ.add (Complex.continuous_ofReal.continuousOn.mul hψ')
  have hw_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt w (w' r) r := by
    intro r hr
    have hrC : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
    exact ((hrC.mul (hderiv r hr)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp [w'])
  have hψ'_supp : ∀ r > R0, ψ' r = 0 := by
    intro r hr
    have hloc : ψ =ᶠ[𝓝 r] (fun _ => (0 : ℂ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht => hsupp t (le_of_lt ht)
    exact (hderiv r (lt_trans hR0 hr)).unique ((hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq hloc)
  have hw_supp : ∀ r ≥ R0, w r = 0 := fun r hr => by simp [w, hsupp r hr]
  have hw'_supp : ∀ r > R0, w' r = 0 := fun r hr => by simp [w', hsupp r (le_of_lt hr), hψ'_supp r hr]
  have hint_compact : ∀ (h : ℝ → ℝ), ContinuousOn h (Set.Ici 0) → (∀ r > R0, h r = 0) →
      IntegrableOn h (Set.Ioi 0) := by
    intro h hc hs
    rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
    refine ⟨(hc.mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self, ?_⟩
    exact (integrableOn_zero (μ := volume) (s := Set.Ioi R0)).congr_fun (fun r hr => (hs r hr).symm) measurableSet_Ioi
  have hint1 := hint_compact (fun r => ‖w' r‖ ^ 2) (hw'_cont.norm.pow 2) (fun r hr => by simp [hw'_supp r hr])
  have hint2 : IntegrableOn (fun r => ‖w r‖ ^ 2 / r ^ 2) (Set.Ioi 0) := by
    have hpsi2 := hint_compact (fun r => ‖ψ r‖ ^ 2) (hψ.norm.pow 2) (fun r hr => by simp [hsupp r (le_of_lt hr)])
    refine hpsi2.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hrp : 0 < r := hr
    simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp.le, mul_pow]; field_simp
  have hint3 : IntegrableOn (fun r => ‖w r‖ ^ 2 / r) (Set.Ioi 0) := by
    have hpsi3 := hint_compact (fun r => r * ‖ψ r‖ ^ 2) (continuousOn_id.mul (hψ.norm.pow 2))
      (fun r hr => by simp [hsupp r (le_of_lt hr)])
    refine hpsi3.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hrp : 0 < r := hr
    simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp.le, mul_pow]; field_simp
  have hint4 := hint_compact (fun r => ‖w r‖ ^ 2) (hw_cont.norm.pow 2) (fun r hr => by simp [hw_supp r (le_of_lt hr)])
  have hmain := radial_l1_ineq (hw_cont.mono Set.Ioi_subset_Ici_self) hw_deriv
    (hw'_cont.mono Set.Ioi_subset_Ici_self) hM
    (fun r hr => by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      calc r * ‖ψ r‖ ≤ r * (M * r) := mul_le_mul_of_nonneg_left (h0 r hr) hr.1.le
        _ = M * r ^ 2 := by ring)
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨R0, fun r hr => by simp [hw_supp r hr]⟩))
    hint1 hint2 hint3 hint4
  have hdiff_zero : ∫ r in Set.Ioi (0 : ℝ),
      (((1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) -
       ((1 / 2 : ℝ) * r ^ 2 * ‖ψ' r‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖ψ r‖ ^ 2)) = 0 := by
    have hpt : ∀ r ∈ Set.Ioi (0 : ℝ),
        (((1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) -
         ((1 / 2 : ℝ) * r ^ 2 * ‖ψ' r‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖ψ r‖ ^ 2)) =
        (1 / 2 : ℝ) * (‖ψ r‖ ^ 2 + r * (2 * (star (ψ r) * ψ' r).re)) := by
      intro r hr
      have hrp : 0 < r := hr; have hrne := hrp.ne'
      have hw2 : ‖w r‖ ^ 2 = r ^ 2 * ‖ψ r‖ ^ 2 := by
        simp [w, Complex.norm_real, Real.norm_of_nonneg hrp.le, mul_pow]
      have hw'2 : ‖w' r‖ ^ 2 = ‖ψ r‖ ^ 2 + 2 * r * (star (ψ r) * ψ' r).re + r ^ 2 * ‖ψ' r‖ ^ 2 := by
        have h1 : w' r = (r : ℂ) * ψ' r + ((1 : ℝ) : ℂ) * ψ r := by simp [w']; ring
        have h2 := norm_add_real_mul_sq ((r : ℂ) * ψ' r) (ψ r) 1
        simp only [one_mul, one_pow] at h2
        rw [h1, h2]
        have h3 : ‖(r : ℂ) * ψ' r‖ ^ 2 = r ^ 2 * ‖ψ' r‖ ^ 2 := by
          simp [Complex.norm_real, Real.norm_of_nonneg hrp.le, mul_pow]
        have h4 : (star (ψ r) * ((r : ℂ) * ψ' r)).re = r * (star (ψ r) * ψ' r).re := by
          rw [mul_left_comm, Complex.re_ofReal_mul]
        rw [h3, h4]; ring
      rw [hw2, hw'2]; field_simp; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hzero_tail : ∀ r > R0, (1 / 2 : ℝ) * (‖ψ r‖ ^ 2 + r * (2 * (star (ψ r) * ψ' r).re)) = 0 := by
      intro r hr; simp [hsupp r (le_of_lt hr), hψ'_supp r hr]
    have hcont : ContinuousOn (fun r => (1 / 2 : ℝ) * (‖ψ r‖ ^ 2 + r * (2 * (star (ψ r) * ψ' r).re))) (Set.Ici 0) :=
      continuousOn_const.mul ((hψ.norm.pow 2).add
        (continuousOn_id.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
          ((Complex.continuous_conj.comp_continuousOn hψ).mul hψ')))))
    have hsplit : ∫ r in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) * (‖ψ r‖ ^ 2 + r * (2 * (star (ψ r) * ψ' r).re)) =
        ∫ r in (0 : ℝ)..R0, (1 / 2 : ℝ) * (‖ψ r‖ ^ 2 + r * (2 * (star (ψ r) * ψ' r).re)) := by
      rw [intervalIntegral.integral_of_le hR0.le, (Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm,
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi]
      · rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => hzero_tail r hr)]; simp
      · exact (hcont.mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
      · exact (integrableOn_zero (μ := volume) (s := Set.Ioi R0)).congr_fun (fun r hr => (hzero_tail r hr).symm) measurableSet_Ioi
    rw [hsplit]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR0.le
      (f := fun r => (1 / 2 : ℝ) * (r * ‖ψ r‖ ^ 2))
      (continuousOn_const.mul (continuousOn_id.mul ((hψ.mono Set.Icc_subset_Ici_self).norm.pow 2)))
      (fun r hr => by simpa [one_mul] using ((hasDerivAt_id r).mul (hasDerivAt_norm_sq (hderiv r hr.1))).const_mul (1 / 2 : ℝ))
      ((hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hR0.le)
    rw [hFTC, hsupp R0 le_rfl]; simp
  have hint_lhs : IntegrableOn
      (fun r => (1 / 2 : ℝ) * ‖w' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) (Set.Ioi 0) := by
    have heq : (fun r => (1 / r ^ 2 - 1 / r + 1 / 8) * ‖w r‖ ^ 2) =
        (fun r => ‖w r‖ ^ 2 / r ^ 2 - ‖w r‖ ^ 2 / r + (1 / 8 : ℝ) * ‖w r‖ ^ 2) := by ext r; ring
    exact (hint1.const_mul _).add (by rw [heq]; exact (hint2.sub hint3).add (hint4.const_mul _))
  have hint_rhs := hint_compact
    (fun r => (1 / 2 : ℝ) * r ^ 2 * ‖ψ' r‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖ψ r‖ ^ 2)
    (((continuousOn_const.mul (continuousOn_id.pow 2)).mul (hψ'.norm.pow 2)).add
      (((continuousOn_const.sub continuousOn_id).add ((continuousOn_id.pow 2).div_const 8)).mul (hψ.norm.pow 2)))
    (fun r hr => by simp [hsupp r (le_of_lt hr), hψ'_supp r hr])
  rw [integral_sub hint_lhs hint_rhs] at hdiff_zero
  linarith

private lemma radial_susy_duality {φ0 φ0' W W' : ℝ → ℂ}
    (hφ0 : ContinuousOn φ0 (Set.Ioi 0))
    (hφ0_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt φ0 (φ0' r) r)
    (hφ0' : ContinuousOn φ0' (Set.Ioi 0))
    (hW : ContinuousOn W (Set.Ioi 0))
    (hW_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt W (W' r) r)
    (hW' : ContinuousOn W' (Set.Ioi 0))
    (hode : ∀ r ∈ Set.Ioi (0 : ℝ), W' r = (((1 - 1 / r : ℝ)) : ℂ) * W r + (r : ℂ) * φ0 r)
    (hl1 : 0 ≤ ∫ r in Set.Ioi (0 : ℝ), ((1 / 2 : ℝ) * ‖W' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖W r‖ ^ 2))
    (hb1_0 : Tendsto (fun r : ℝ => (1 - 1 / r) * ‖W r‖ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hb1_inf : Tendsto (fun r : ℝ => (1 - 1 / r) * ‖W r‖ ^ 2) atTop (𝓝 0))
    (hb2_0 : Tendsto (fun r : ℝ => r * (star (φ0 r) * W r).re) (𝓝[>] 0) (𝓝 0))
    (hb2_inf : Tendsto (fun r : ℝ => r * (star (φ0 r) * W r).re) atTop (𝓝 0))
    (hi_w : IntegrableOn (fun r => r ^ 2 * ‖φ0 r‖ ^ 2) (Set.Ioi 0))
    (hi_Aw : IntegrableOn (fun r => r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) (Set.Ioi 0))
    (hi_W : IntegrableOn (fun r => ‖W r‖ ^ 2) (Set.Ioi 0))
    (hi_Wr : IntegrableOn (fun r => ‖W r‖ ^ 2 / r) (Set.Ioi 0))
    (hi_Wr2 : IntegrableOn (fun r => ‖W r‖ ^ 2 / r ^ 2) (Set.Ioi 0))
    (hi_W' : IntegrableOn (fun r => ‖W' r‖ ^ 2) (Set.Ioi 0)) :
    (3 / 4 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0 r‖ ^ 2) ≤
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let R : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hR_top : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_ltR : ∀ n, ε n < R n := fun n => by
    have h1 : ε n < 1 := by dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_t0 : Tendsto ε atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨(tendsto_inv_atTop_zero.comp hR_top).congr fun n => by simp [ε, R], Eventually.of_forall hε_pos⟩
  have hstepA : (3 / 4 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), ‖W r‖ ^ 2) ≤
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0 r‖ ^ 2 := by
    have hdiff_seg : ∀ a b : ℝ, 0 < a → a < b →
        (∫ r in a..b, r ^ 2 * ‖φ0 r‖ ^ 2) -
        (∫ r in a..b, (‖W' r‖ ^ 2 + (1 - 2 / r + 2 / r ^ 2) * ‖W r‖ ^ 2)) =
        -((1 - 1 / b) * ‖W b‖ ^ 2 - (1 - 1 / a) * ‖W a‖ ^ 2) := by
      intro a b ha hab
      have hle := hab.le
      have hsub : Set.uIcc a b ⊆ Set.Ioi 0 := by rw [Set.uIcc_of_le hle]; intro r hr; exact lt_of_lt_of_le ha hr.1
      have hsub_icc : Set.Icc a b ⊆ Set.Ioi 0 := fun r hr => lt_of_lt_of_le ha hr.1
      have hne : ∀ r ∈ Set.Icc a b, r ≠ 0 := fun r hr => (hsub_icc hr).ne'
      have hF_deriv : ∀ r ∈ Set.uIcc a b,
          HasDerivAt (fun t => -((1 - 1 / t) * ‖W t‖ ^ 2))
            (-((1 / r ^ 2) * ‖W r‖ ^ 2 + (1 - 1 / r) * (2 * (star (W r) * W' r).re))) r := by
        intro r hr
        have hrne : r ≠ 0 := (hsub hr).ne'
        have hd1 : HasDerivAt (fun t : ℝ => 1 - 1 / t) (1 / r ^ 2) r :=
          (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_inv hrne)).congr_of_eventuallyEq
            (Eventually.of_forall fun t => by simp [one_div])).congr_deriv (by rw [zero_sub, neg_neg, one_div])
        exact ((hd1.mul (hasDerivAt_norm_sq (hW_deriv r (hsub hr)))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).neg
      have hi1 : IntervalIntegrable (fun r => r ^ 2 * ‖φ0 r‖ ^ 2) volume a b :=
        ((continuousOn_id.pow 2).mul ((hφ0.mono hsub_icc).norm.pow 2)).intervalIntegrable_of_Icc hle
      have hi2 : IntervalIntegrable (fun r => ‖W' r‖ ^ 2 + (1 - 2 / r + 2 / r ^ 2) * ‖W r‖ ^ 2) volume a b :=
        (((hW'.mono hsub_icc).norm.pow 2).add
          (((continuousOn_const.sub (continuousOn_const.div continuousOn_id hne)).add
            (continuousOn_const.div (continuousOn_id.pow 2) (fun r hr => pow_ne_zero 2 (hne r hr)))).mul
            ((hW.mono hsub_icc).norm.pow 2))).intervalIntegrable_of_Icc hle
      have hpt : ∀ r ∈ Set.Icc a b,
          r ^ 2 * ‖φ0 r‖ ^ 2 - (‖W' r‖ ^ 2 + (1 - 2 / r + 2 / r ^ 2) * ‖W r‖ ^ 2) =
          -((1 / r ^ 2) * ‖W r‖ ^ 2 + (1 - 1 / r) * (2 * (star (W r) * W' r).re)) := by
        intro r hr
        have hrp : 0 < r := hsub_icc hr; have hrne := hrp.ne'
        have heq1 : (r : ℂ) * φ0 r = W' r + ((-(1 - 1 / r) : ℝ) : ℂ) * W r := by
          have := hode r hrp; rw [Complex.ofReal_neg]; linear_combination -this
        have hsq := norm_add_real_mul_sq (W' r) (W r) (-(1 - 1 / r))
        have hn1 : ‖(r : ℂ) * φ0 r‖ ^ 2 = r ^ 2 * ‖φ0 r‖ ^ 2 := by
          simp [Complex.norm_real, Real.norm_of_nonneg hrp.le, mul_pow]
        rw [← heq1, hn1] at hsq; rw [hsq]; field_simp; ring
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hcong := intervalIntegral.integral_congr (a := a) (b := b) (μ := volume) fun r hr =>
        hpt r (by rwa [Set.uIcc_of_le hle] at hr)
      rw [hcong]
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        ((intervalIntegrable_congr fun r hr => hpt r (by rw [Set.uIoc_of_le hle] at hr; exact ⟨hr.1.le, hr.2⟩)).mp (hi1.sub hi2))
      rw [hFTC]; ring
    have hi_mid : IntegrableOn (fun r => ‖W' r‖ ^ 2 + (1 - 2 / r + 2 / r ^ 2) * ‖W r‖ ^ 2) (Set.Ioi 0) := by
      have heq : (fun r => (1 - 2 / r + 2 / r ^ 2) * ‖W r‖ ^ 2) =
          (fun r => ‖W r‖ ^ 2 - 2 * (‖W r‖ ^ 2 / r) + 2 * (‖W r‖ ^ 2 / r ^ 2)) := by ext r; ring
      exact hi_W'.add (by rw [heq]; exact (hi_W.sub (hi_Wr.const_mul 2)).add (hi_Wr2.const_mul 2))
    have hlim_lhs := (tendsto_intervalIntegral_Ioi_zero hi_w).sub (tendsto_intervalIntegral_Ioi_zero hi_mid)
    have hlim_rhs : Tendsto (fun n => -((1 - 1 / R n) * ‖W (R n)‖ ^ 2 - (1 - 1 / ε n) * ‖W (ε n)‖ ^ 2)) atTop (𝓝 0) := by
      simpa using ((hb1_inf.comp hR_top).sub (hb1_0.comp hε_t0)).neg
    have heq_int : (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0 r‖ ^ 2) -
        (∫ r in Set.Ioi (0 : ℝ), (‖W' r‖ ^ 2 + (1 - 2 / r + 2 / r ^ 2) * ‖W r‖ ^ 2)) = 0 :=
      tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n => (hdiff_seg (ε n) (R n) (hε_pos n) (hε_ltR n)).symm)
    have hcomb : (∫ r in Set.Ioi (0 : ℝ), (‖W' r‖ ^ 2 + (1 - 2 / r + 2 / r ^ 2) * ‖W r‖ ^ 2)) -
        (3 / 4 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), ‖W r‖ ^ 2) =
        2 * ∫ r in Set.Ioi (0 : ℝ), ((1 / 2 : ℝ) * ‖W' r‖ ^ 2 + (1 / r ^ 2 - 1 / r + 1 / 8) * ‖W r‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_sub hi_mid (hi_W.const_mul _), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_; ring
    linarith
  have hstepB : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0 r‖ ^ 2 ≤
      (2 / 3 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) +
      (3 / 8 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), ‖W r‖ ^ 2) := by
    have hseg : ∀ a b : ℝ, 0 < a → a < b →
        (∫ r in a..b, r ^ 2 * ‖φ0 r‖ ^ 2) ≤
        (2 / 3 : ℝ) * (∫ r in a..b, r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) +
        (3 / 8 : ℝ) * (∫ r in a..b, ‖W r‖ ^ 2) +
        (b * (star (φ0 b) * W b).re - a * (star (φ0 a) * W a).re) := by
      intro a b ha hab
      have hle := hab.le
      have hsub : Set.uIcc a b ⊆ Set.Ioi 0 := by rw [Set.uIcc_of_le hle]; intro r hr; exact lt_of_lt_of_le ha hr.1
      have hsub_icc : Set.Icc a b ⊆ Set.Ioi 0 := fun r hr => lt_of_lt_of_le ha hr.1
      have hF_deriv : ∀ r ∈ Set.uIcc a b,
          HasDerivAt (fun t => t * (star (φ0 t) * W t).re)
            (r ^ 2 * ‖φ0 r‖ ^ 2 + (star ((r : ℂ) * (φ0' r + φ0 r)) * W r).re) r := by
        intro r hr
        have hrp : 0 < r := hsub hr; have hrne : r ≠ 0 := hrp.ne'
        have hd_all := ((hasDerivAt_id r).mul ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
          (((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hφ0_deriv r hrp)).mul (hW_deriv r hrp)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ => rfl))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)
        refine hd_all.congr_deriv ?_
        have hconj_coe : ∀ z : ℂ, (Complex.conjCLE : ℂ →L[ℝ] ℂ) z = star z := fun _ => rfl
        simp only [id_eq, one_mul, Function.comp_apply, Pi.mul_apply, Complex.reCLM_apply,
          hconj_coe, Complex.conjCLE_apply, ← Complex.star_def, hode r hrp]
        have hnorm : (star (φ0 r) * ((r : ℂ) * φ0 r)).re = r * ‖φ0 r‖ ^ 2 := by
          rw [mul_left_comm, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        have hlin1 : (star (φ0 r) * ((((1 - 1 / r : ℝ)) : ℂ) * W r)).re = (1 - 1 / r) * (star (φ0 r) * W r).re := by
          rw [mul_left_comm, Complex.re_ofReal_mul]
        have hlin2 : (star ((r : ℂ) * (φ0' r + φ0 r)) * W r).re =
            r * (star (φ0' r) * W r).re + r * (star (φ0 r) * W r).re := by
          rw [show star ((r : ℂ) * (φ0' r + φ0 r)) * W r =
              (r : ℂ) * (star (φ0' r) * W r) + (r : ℂ) * (star (φ0 r) * W r) by
            rw [star_mul, star_add, Complex.star_def, Complex.conj_ofReal]; ring]
          rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        rw [mul_add, Complex.add_re, Complex.add_re, hnorm, hlin1, hlin2]
        field_simp; ring
      have hi1 : IntervalIntegrable (fun r => r ^ 2 * ‖φ0 r‖ ^ 2) volume a b :=
        ((continuousOn_id.pow 2).mul ((hφ0.mono hsub_icc).norm.pow 2)).intervalIntegrable_of_Icc hle
      have hi2 : IntervalIntegrable (fun r => (star ((r : ℂ) * (φ0' r + φ0 r)) * W r).re) volume a b :=
        (Complex.continuous_re.comp_continuousOn
          ((Complex.continuous_conj.comp_continuousOn
            (Complex.continuous_ofReal.continuousOn.mul ((hφ0'.mono hsub_icc).add (hφ0.mono hsub_icc)))).mul
            (hW.mono hsub_icc))).intervalIntegrable_of_Icc hle
      have hiA : IntervalIntegrable (fun r => r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) volume a b :=
        ((continuousOn_id.pow 2).mul (((hφ0'.mono hsub_icc).add (hφ0.mono hsub_icc)).norm.pow 2)).intervalIntegrable_of_Icc hle
      have hiB : IntervalIntegrable (fun r => ‖W r‖ ^ 2) volume a b :=
        ((hW.mono hsub_icc).norm.pow 2).intervalIntegrable_of_Icc hle
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hi1.add hi2)
      rw [intervalIntegral.integral_add hi1 hi2] at hFTC
      have hpt : ∀ r ∈ Set.Icc a b, -(star ((r : ℂ) * (φ0' r + φ0 r)) * W r).re ≤
          (2 / 3 : ℝ) * (r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) + (3 / 8 : ℝ) * ‖W r‖ ^ 2 := by
        intro r hr
        have hrp : 0 < r := hsub_icc hr
        have hre : -(star ((r : ℂ) * (φ0' r + φ0 r)) * W r).re ≤ (r * ‖φ0' r + φ0 r‖) * ‖W r‖ :=
          (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq (by
            rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp.le]))
        have hsq : 0 ≤ (2 * (r * ‖φ0' r + φ0 r‖) - (3 / 2 : ℝ) * ‖W r‖) ^ 2 := sq_nonneg _
        nlinarith [hre, hsq]
      have hmono := intervalIntegral.integral_mono_on hle hi2.neg ((hiA.const_mul _).add (hiB.const_mul _)) hpt
      have hneg_eq : (∫ r in a..b, (-fun r : ℝ => (star ((r : ℂ) * (φ0' r + φ0 r)) * W r).re) r) =
          -(∫ r in a..b, (star ((r : ℂ) * (φ0' r + φ0 r)) * W r).re) := intervalIntegral.integral_neg
      rw [hneg_eq, intervalIntegral.integral_add (hiA.const_mul _) (hiB.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      linarith
    have hlim_rhs : Tendsto (fun n =>
        (2 / 3 : ℝ) * (∫ r in ε n..R n, r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) +
        (3 / 8 : ℝ) * (∫ r in ε n..R n, ‖W r‖ ^ 2) +
        (R n * (star (φ0 (R n)) * W (R n)).re - ε n * (star (φ0 (ε n)) * W (ε n)).re)) atTop
        (𝓝 ((2 / 3 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) +
            (3 / 8 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), ‖W r‖ ^ 2) + (0 - 0))) :=
      (((tendsto_intervalIntegral_Ioi_zero hi_Aw).const_mul _).add
        ((tendsto_intervalIntegral_Ioi_zero hi_W).const_mul _)).add
        ((hb2_inf.comp hR_top).sub (hb2_0.comp hε_t0))
    have hle := le_of_tendsto_of_tendsto (tendsto_intervalIntegral_Ioi_zero hi_w) hlim_rhs
      (Eventually.of_forall fun n => hseg (ε n) (R n) (hε_pos n) (hε_ltR n))
    linarith
  linarith

private lemma integrableOn_Ioi_of_poly_exp {W : ℝ → ℂ} {R0 C0 C1 K : ℝ}
    (hR0 : 0 < R0) (hW : ContinuousOn W (Set.Ioi 0))
    (h0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖W r‖ ≤ C0 * r ^ 2)
    (htail : ∀ r ≥ R0, ‖W r‖ ≤ C1 * (r + K) * Real.exp (-r))
    (k : ℤ) (hk1 : -2 ≤ k) (hk2 : k ≤ 0) :
    IntegrableOn (fun r : ℝ => r ^ k * ‖W r‖ ^ 2) (Set.Ioi 0) := by
  have hC0 : 0 ≤ C0 := by
    have := h0 (1 / 2) ⟨by norm_num, by norm_num⟩
    have hnn : 0 ≤ ‖W (1 / 2)‖ := norm_nonneg _
    nlinarith
  have hC1 : 0 ≤ C1 := by
    have hr := htail (max R0 (|K| + 1)) (le_max_left _ _)
    have hnn : 0 ≤ ‖W (max R0 (|K| + 1))‖ := norm_nonneg _
    have hpos : 0 < (max R0 (|K| + 1) + K) * Real.exp (-(max R0 (|K| + 1))) := by
      have : |K| + 1 ≤ max R0 (|K| + 1) := le_max_right _ _
      have : 0 < max R0 (|K| + 1) + K := by linarith [neg_abs_le K]
      positivity
    nlinarith
  set a := min R0 (1 / 2 : ℝ)
  have ha : 0 < a := lt_min hR0 (by norm_num)
  have haR : a ≤ R0 := min_le_left _ _
  have ha1 : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, (Set.Ioc_union_Ioc_eq_Ioc ha.le haR).symm,
      integrableOn_union, integrableOn_union]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ k * ‖W r‖ ^ 2) (volume.restrict (Set.Ioc 0 a)) :=
      ((continuousOn_id.zpow₀ k (fun r hr => Or.inl hr.1.ne')).mul
        ((hW.mono Set.Ioc_subset_Ioi_self).norm.pow 2)).aestronglyMeasurable measurableSet_Ioc
    refine (integrableOn_const (C := C0 ^ 2) (by simp)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrp : 0 < r := hr.1; have hr1 : r < 1 := lt_of_le_of_lt hr.2 ha1
    rw [Real.norm_of_nonneg (by positivity)]
    have hW2 : ‖W r‖ ^ 2 ≤ C0 ^ 2 * r ^ 4 := by
      calc ‖W r‖ ^ 2 ≤ (C0 * r ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h0 r ⟨hrp, hr1⟩) 2
        _ = C0 ^ 2 * r ^ 4 := by ring
    have hrk : r ^ k * r ^ 4 ≤ 1 := by
      have hn : 0 ≤ k + 4 := by omega
      have heq : r ^ k * r ^ (4 : ℕ) = r ^ (k + 4).toNat := by
        rw [← zpow_natCast r 4, ← zpow_add₀ hrp.ne', ← zpow_natCast, Int.toNat_of_nonneg hn]; rfl
      rw [heq]; exact pow_le_one₀ hrp.le hr1.le
    calc r ^ k * ‖W r‖ ^ 2 ≤ r ^ k * (C0 ^ 2 * r ^ 4) := by gcongr
      _ = C0 ^ 2 * (r ^ k * r ^ 4) := by ring
      _ ≤ C0 ^ 2 * 1 := by gcongr
      _ = C0 ^ 2 := mul_one _
  · exact ((continuousOn_id.zpow₀ k (fun r hr => Or.inl (lt_of_lt_of_le ha hr.1).ne')).mul
      ((hW.mono (fun r hr => lt_of_lt_of_le ha hr.1)).norm.pow 2)).integrableOn_compact isCompact_Icc
      |>.mono_set Set.Ioc_subset_Icc_self
  · have hi : ∀ n : ℕ, IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-2 * r)) (Set.Ioi R0) :=
      fun n => (integrableOn_Ioi_pow_mul_exp n (by norm_num : (0 : ℝ) < 2)).mono_set (Set.Ioi_subset_Ioi hR0.le)
    have hdom : IntegrableOn (fun r : ℝ =>
        R0 ^ k * (C1 ^ 2 * (r ^ 2 * Real.exp (-2 * r)) +
                  2 * C1 ^ 2 * |K| * (r ^ 1 * Real.exp (-2 * r)) +
                  C1 ^ 2 * K ^ 2 * (r ^ 0 * Real.exp (-2 * r)))) (Set.Ioi R0) :=
      ((((hi 2).const_mul _).add ((hi 1).const_mul _)).add ((hi 0).const_mul _)).const_mul _
    have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ k * ‖W r‖ ^ 2) (volume.restrict (Set.Ioi R0)) :=
      ((continuousOn_id.zpow₀ k (fun r hr => Or.inl (lt_trans hR0 hr).ne')).mul
        ((hW.mono (Set.Ioi_subset_Ioi hR0.le)).norm.pow 2)).aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrp : 0 < r := lt_trans hR0 hr
    rw [Real.norm_of_nonneg (by positivity)]
    have hrk : r ^ k ≤ R0 ^ k := by
      have hneg : 0 ≤ -k := by omega
      have hpow : R0 ^ (-k).toNat ≤ r ^ (-k).toNat := pow_le_pow_left₀ hR0.le hr.le _
      have heq1 : r ^ k = (r ^ (-k).toNat)⁻¹ := by rw [← zpow_natCast, Int.toNat_of_nonneg hneg, zpow_neg, inv_inv]
      have heq2 : R0 ^ k = (R0 ^ (-k).toNat)⁻¹ := by rw [← zpow_natCast, Int.toNat_of_nonneg hneg, zpow_neg, inv_inv]
      rw [heq1, heq2]; exact inv_anti₀ (pow_pos hR0 _) hpow
    have hW2 : ‖W r‖ ^ 2 ≤ C1 ^ 2 * (r ^ 2 * Real.exp (-2 * r)) +
        2 * C1 ^ 2 * |K| * (r ^ 1 * Real.exp (-2 * r)) +
        C1 ^ 2 * K ^ 2 * (r ^ 0 * Real.exp (-2 * r)) := by
      have hsq : ‖W r‖ ^ 2 ≤ (C1 * (r + K) * Real.exp (-r)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (htail r hr.le) 2
      have hre : Real.exp (-r) ^ 2 = Real.exp (-2 * r) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hK : (r + K) ^ 2 ≤ r ^ 2 + 2 * |K| * r + K ^ 2 := by have := le_abs_self K; nlinarith [hrp]
      have h1 : (C1 * (r + K) * Real.exp (-r)) ^ 2 = C1 ^ 2 * (r + K) ^ 2 * Real.exp (-2 * r) := by
        rw [mul_pow, mul_pow, hre]
      have h2 : C1 ^ 2 * (r + K) ^ 2 * Real.exp (-2 * r) ≤
          C1 ^ 2 * (r ^ 2 + 2 * |K| * r + K ^ 2) * Real.exp (-2 * r) := by gcongr
      linarith [show C1 ^ 2 * (r ^ 2 + 2 * |K| * r + K ^ 2) * Real.exp (-2 * r) =
          C1 ^ 2 * (r ^ 2 * Real.exp (-2 * r)) + 2 * C1 ^ 2 * |K| * (r ^ 1 * Real.exp (-2 * r)) +
          C1 ^ 2 * K ^ 2 * (r ^ 0 * Real.exp (-2 * r)) by ring]
    exact mul_le_mul hrk hW2 (sq_nonneg _) (by positivity)

set_option maxHeartbeats 1200000 in
private lemma radial_l0_gap {F0 F0' : ℝ → ℂ} {R0 : ℝ}
    (hR0 : 0 < R0)
    (hF0 : ContinuousOn F0 (Set.Ici 0))
    (hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt F0 (F0' r) r)
    (hF0' : ContinuousOn F0' (Set.Ici 0))
    (hsupp : ∀ r ≥ R0, F0 r = 0) :
    0 ≤ 4 * π * ((1 / 2 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0' r‖ ^ 2) -
          (∫ r in Set.Ioi (0 : ℝ), r * ‖F0 r‖ ^ 2) +
          (1 / 8 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0 r‖ ^ 2)) +
        (3 / 8 : ℝ) * ‖4 * (Real.sqrt π : ℂ) * ∫ r in Set.Ioi (0 : ℝ),
          ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r‖ ^ 2 := by
  have hF0'_supp : ∀ r > R0, F0' r = 0 := by
    intro r hr
    have hloc : F0 =ᶠ[𝓝 r] (fun _ => (0 : ℂ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht => hsupp t (le_of_lt ht)
    exact (hderiv r (lt_trans hR0 hr)).unique ((hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq hloc)
  have hint_compact : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (h : ℝ → E), ContinuousOn h (Set.Ici 0) → (∀ r > R0, h r = 0) →
      IntegrableOn h (Set.Ioi 0) := by
    intro E _ _ h hc hs
    rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
    refine ⟨(hc.mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self, ?_⟩
    exact (integrableOn_zero (μ := volume) (s := Set.Ioi R0)).congr_fun (fun r hr => (hs r hr).symm) measurableSet_Ioi
  let I0 : ℂ := ∫ r in Set.Ioi (0 : ℝ), ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r
  let α : ℂ := (4 : ℂ) * I0
  have hc_norm : ‖4 * (Real.sqrt π : ℂ) * I0‖ ^ 2 = π * ‖α‖ ^ 2 := by
    have h1 : 4 * (Real.sqrt π : ℂ) * I0 = (Real.sqrt π : ℂ) * α := by simp [α]; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt Real.pi_pos.le]
  let φ0 : ℝ → ℂ := fun r => F0 r - α * ((Real.exp (-r) : ℝ) : ℂ)
  let φ0' : ℝ → ℂ := fun r => F0' r + α * ((Real.exp (-r) : ℝ) : ℂ)
  have hφ0_cont : ContinuousOn φ0 (Set.Ici 0) :=
    hF0.sub (continuousOn_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn)
  have hφ0'_cont : ContinuousOn φ0' (Set.Ici 0) :=
    hF0'.add (continuousOn_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn)
  have hφ0_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt φ0 (φ0' r) r := by
    intro r hr
    have hexp : HasDerivAt (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) (((-Real.exp (-r) : ℝ) : ℂ)) r := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-r)) r := by simpa using (hasDerivAt_neg r).exp
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r h1).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
    exact (((hderiv r hr).sub (hexp.const_mul α)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
      (by simp [φ0'])
  have hsum_eq : ∀ r, φ0' r + φ0 r = F0' r + F0 r := fun r => by simp [φ0, φ0']
  have hstep1 : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0' r + F0 r‖ ^ 2 =
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0' r‖ ^ 2) -
      2 * (∫ r in Set.Ioi (0 : ℝ), r * ‖F0 r‖ ^ 2) +
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0 r‖ ^ 2) := by
    have h1 := hint_compact (fun r => r ^ 2 * ‖F0' r‖ ^ 2) ((continuousOn_id.pow 2).mul (hF0'.norm.pow 2)) (fun r hr => by simp [hF0'_supp r hr])
    have h2 := hint_compact (fun r => r * ‖F0 r‖ ^ 2) (continuousOn_id.mul (hF0.norm.pow 2)) (fun r hr => by simp [hsupp r (le_of_lt hr)])
    have h3 := hint_compact (fun r => r ^ 2 * ‖F0 r‖ ^ 2) ((continuousOn_id.pow 2).mul (hF0.norm.pow 2)) (fun r hr => by simp [hsupp r (le_of_lt hr)])
    have h0 := hint_compact (fun r => r ^ 2 * ‖F0' r + F0 r‖ ^ 2) ((continuousOn_id.pow 2).mul ((hF0'.add hF0).norm.pow 2))
      (fun r hr => by simp [hsupp r (le_of_lt hr), hF0'_supp r hr])
    have hdiff : ∫ r in Set.Ioi (0 : ℝ),
        (r ^ 2 * ‖F0' r + F0 r‖ ^ 2 - (r ^ 2 * ‖F0' r‖ ^ 2 - 2 * (r * ‖F0 r‖ ^ 2) + r ^ 2 * ‖F0 r‖ ^ 2)) = 0 := by
      have hpt : ∀ r ∈ Set.Ioi (0 : ℝ),
          (r ^ 2 * ‖F0' r + F0 r‖ ^ 2 - (r ^ 2 * ‖F0' r‖ ^ 2 - 2 * (r * ‖F0 r‖ ^ 2) + r ^ 2 * ‖F0 r‖ ^ 2)) =
          2 * r * ‖F0 r‖ ^ 2 + r ^ 2 * (2 * (star (F0 r) * F0' r).re) := by
        intro r _
        have h := norm_add_real_mul_sq (F0' r) (F0 r) 1
        simp only [Complex.ofReal_one, one_mul, one_pow] at h; rw [h]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hpt]
      have hzt : ∀ r > R0, 2 * r * ‖F0 r‖ ^ 2 + r ^ 2 * (2 * (star (F0 r) * F0' r).re) = 0 := by
        intro r hr; simp [hsupp r (le_of_lt hr), hF0'_supp r hr]
      have hcont : ContinuousOn (fun r => 2 * r * ‖F0 r‖ ^ 2 + r ^ 2 * (2 * (star (F0 r) * F0' r).re)) (Set.Ici 0) :=
        ((continuousOn_const.mul continuousOn_id).mul (hF0.norm.pow 2)).add
          ((continuousOn_id.pow 2).mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
            ((Complex.continuous_conj.comp_continuousOn hF0).mul hF0'))))
      have hsplit : ∫ r in Set.Ioi (0 : ℝ), (2 * r * ‖F0 r‖ ^ 2 + r ^ 2 * (2 * (star (F0 r) * F0' r).re)) =
          ∫ r in (0 : ℝ)..R0, (2 * r * ‖F0 r‖ ^ 2 + r ^ 2 * (2 * (star (F0 r) * F0' r).re)) := by
        rw [intervalIntegral.integral_of_le hR0.le, (Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm,
            setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi]
        · rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => hzt r hr)]; simp
        · exact (hcont.mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
        · exact (integrableOn_zero (μ := volume) (s := Set.Ioi R0)).congr_fun (fun r hr => (hzt r hr).symm) measurableSet_Ioi
      rw [hsplit]
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR0.le
        (f := fun r => r ^ 2 * ‖F0 r‖ ^ 2)
        ((continuousOn_id.pow 2).mul ((hF0.mono Set.Icc_subset_Ici_self).norm.pow 2))
        (fun r hr =>
          (((hasDerivAt_pow 2 r).mul (hasDerivAt_norm_sq (hderiv r hr.1))).congr_of_eventuallyEq
            (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp))
        ((hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hR0.le)
      rw [hFTC, hsupp R0 le_rfl]; simp
    rw [integral_sub h0 ((h1.sub' (h2.const_mul 2)).fun_add h3),
        integral_add (h1.sub' (h2.const_mul 2)) h3, integral_sub h1 (h2.const_mul 2), integral_const_mul] at hdiff
    linarith
  have hint_r2_e2 := (integral_Ioi_r2_exp2 0 le_rfl).1
  have hval_r2_e2 : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-2 * r) = 1 / 4 := by
    simpa using (integral_Ioi_r2_exp2 0 le_rfl).2
  have hint_I0 := hint_compact (fun r => ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r)
    ((Complex.continuous_ofReal.comp ((continuous_pow 2).mul (Real.continuous_exp.comp continuous_neg))).continuousOn.mul hF0)
    (fun r hr => by simp [hsupp r (le_of_lt hr)])
  have hφ0_prod_eq : (fun r => ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * φ0 r) =
      (fun r => ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r - α * ((r ^ 2 * Real.exp (-2 * r) : ℝ) : ℂ)) := by
    ext r; simp only [φ0, mul_sub]; congr 1
    have hre : Real.exp (-r) * Real.exp (-r) = Real.exp (-2 * r) := by rw [← Real.exp_add]; congr 1; ring
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]; rw [← hre, Complex.ofReal_mul]; ring
  have hint_r2_e2_C : IntegrableOn (fun r => α * ((r ^ 2 * Real.exp (-2 * r) : ℝ) : ℂ)) (Set.Ioi 0) :=
    (Complex.ofRealCLM.integrable_comp hint_r2_e2).const_mul α
  have hint_r2_e_φ0 : IntegrableOn (fun r => ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * φ0 r) (Set.Ioi 0) := by
    rw [hφ0_prod_eq]; exact hint_I0.sub' hint_r2_e2_C
  have horth : ∫ r in Set.Ioi (0 : ℝ), ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * φ0 r = 0 := by
    rw [hφ0_prod_eq, integral_sub hint_I0 hint_r2_e2_C,
        integral_const_mul, integral_complex_ofReal, hval_r2_e2]
    simp [α, I0]; ring
  have hi_w : IntegrableOn (fun r => r ^ 2 * ‖φ0 r‖ ^ 2) (Set.Ioi 0) := by
    have hF0_int := hint_compact (fun r => r ^ 2 * ‖F0 r‖ ^ 2) ((continuousOn_id.pow 2).mul (hF0.norm.pow 2))
      (fun r hr => by simp [hsupp r (le_of_lt hr)])
    refine ((hF0_int.const_mul 2).add (hint_r2_e2.const_mul (2 * ‖α‖ ^ 2))).mono'
      (((continuousOn_id.pow 2).mul (hφ0_cont.norm.pow 2)).mono Set.Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    rw [Real.norm_of_nonneg (by positivity)]
    have htri : ‖φ0 r‖ ≤ ‖F0 r‖ + ‖α‖ * Real.exp (-r) :=
      (norm_sub_le _ _).trans_eq (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])
    have hre : Real.exp (-r) ^ 2 = Real.exp (-2 * r) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h1 : ‖φ0 r‖ ^ 2 ≤ 2 * ‖F0 r‖ ^ 2 + 2 * ‖α‖ ^ 2 * Real.exp (-2 * r) := by
      have hsq : ‖φ0 r‖ ^ 2 ≤ (‖F0 r‖ + ‖α‖ * Real.exp (-r)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (‖F0 r‖ + ‖α‖ * Real.exp (-r)) ^ 2 ≤ 2 * ‖F0 r‖ ^ 2 + 2 * (‖α‖ * Real.exp (-r)) ^ 2 := by
        nlinarith [sq_nonneg (‖F0 r‖ - ‖α‖ * Real.exp (-r))]
      rw [mul_pow, hre] at h2; linarith
    simp only [Pi.add_apply]; nlinarith [sq_nonneg r]
  have hpyth : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0 r‖ ^ 2 =
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0 r‖ ^ 2) - (1 / 4 : ℝ) * ‖α‖ ^ 2 := by
    have hF0_int := hint_compact (fun r => r ^ 2 * ‖F0 r‖ ^ 2) ((continuousOn_id.pow 2).mul (hF0.norm.pow 2))
      (fun r hr => by simp [hsupp r (le_of_lt hr)])
    have hcross_int : IntegrableOn (fun r => 2 * (star α * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r)).re) (Set.Ioi 0) :=
      (Complex.reCLM.integrable_comp (hint_I0.const_mul (star α))).const_mul 2
    have hpt : ∀ r ∈ Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0 r‖ ^ 2 =
        (r ^ 2 * ‖F0 r‖ ^ 2 - 2 * (star α * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r)).re) +
        ‖α‖ ^ 2 * (r ^ 2 * Real.exp (-2 * r)) := by
      intro r _
      have hre : Real.exp (-r) ^ 2 = Real.exp (-2 * r) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have h1 := norm_add_real_mul_sq (F0 r) (-α) (Real.exp (-r))
      have heq1 : F0 r + ((Real.exp (-r) : ℝ) : ℂ) * (-α) = φ0 r := by simp [φ0]; ring
      rw [heq1, norm_neg, star_neg, neg_mul, Complex.neg_re, hre] at h1
      have h3 : r ^ 2 * (Real.exp (-r) * (star α * F0 r).re) =
          (star α * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r)).re := by
        have : star α * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r) =
            ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * (star α * F0 r) := by push_cast; ring
        rw [this, Complex.re_ofReal_mul]; ring
      nlinarith
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have h_add := integral_add (hF0_int.sub' hcross_int) (hint_r2_e2.const_mul (‖α‖ ^ 2))
    have h_sub := integral_sub hF0_int hcross_int
    change ∫ x in Set.Ioi (0 : ℝ), ((x ^ 2 * ‖F0 x‖ ^ 2 - 2 * (star α * (((x ^ 2 * Real.exp (-x) : ℝ) : ℂ) * F0 x)).re) +
        ‖α‖ ^ 2 * (x ^ 2 * Real.exp (-2 * x))) = _
    rw [h_add, h_sub, integral_const_mul, integral_const_mul, hval_r2_e2]
    have hre_int : ∫ r in Set.Ioi (0 : ℝ), (star α * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r)).re =
        (star α * I0).re := by
      have := Complex.reCLM.integral_comp_comm (hint_I0.const_mul (star α))
      rw [integral_const_mul] at this; exact this
    rw [hre_int]
    have hα : (star α * I0).re = (1 / 4 : ℝ) * ‖α‖ ^ 2 := by
      have : star α * I0 = ((1 / 4 : ℝ) : ℂ) * (star α * α) := by simp [α]; ring
      rw [this, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hα]; ring
  let h : ℝ → ℂ := fun t => ((t ^ 2 * Real.exp (-t) : ℝ) : ℂ) * φ0 t
  have hh_cont : ContinuousOn h (Set.Ici 0) :=
    (Complex.continuous_ofReal.comp ((continuous_pow 2).mul (Real.continuous_exp.comp continuous_neg))).continuousOn.mul hφ0_cont
  let J : ℝ → ℂ := fun r => ∫ t in (0 : ℝ)..r, h t
  let W : ℝ → ℂ := fun r => ((Real.exp r / r : ℝ) : ℂ) * J r
  let W' : ℝ → ℂ := fun r => (((1 - 1 / r : ℝ)) : ℂ) * W r + (r : ℂ) * φ0 r
  have hW_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt W (W' r) r := by
    intro r hr
    have hrp : 0 < r := hr; have hrne : r ≠ 0 := hrp.ne'
    have hJ : HasDerivAt J (h r) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((hh_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hrp.le)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hh_cont.mono Set.Ioi_subset_Ici_self) r hr)
        (hh_cont.continuousAt (Ici_mem_nhds hr))
    have hcoeff : HasDerivAt (fun t : ℝ => ((Real.exp t / t : ℝ) : ℂ))
        ((((Real.exp r * (r - 1) / r ^ 2 : ℝ)) : ℂ)) r := by
      have hd : HasDerivAt (fun t : ℝ => Real.exp t / t) (Real.exp r * (r - 1) / r ^ 2) r :=
        (((Real.hasDerivAt_exp r).div (hasDerivAt_id r) hrne).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp only [id_eq]; field_simp)
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hd).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
    refine ((hcoeff.mul hJ).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    have h1 : (Real.exp r : ℂ) * (Real.exp (-r) : ℂ) = 1 := by
      exact_mod_cast (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] : Real.exp r * Real.exp (-r) = 1)
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrne
    dsimp only [W, W', h]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    field_simp
    linear_combination (r : ℂ) ^ 3 * φ0 r * h1
  have hW_cont : ContinuousOn W (Set.Ioi 0) := fun r hr => (hW_deriv r hr).continuousAt.continuousWithinAt
  have hW'_cont : ContinuousOn W' (Set.Ioi 0) :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id fun r hr => ne_of_gt hr))).mul hW_cont).add
      (Complex.continuous_ofReal.continuousOn.mul (hφ0_cont.mono Set.Ioi_subset_Ici_self))
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ0_cont.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0))
  set M₀ := max Mφ 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hW_zero : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖W r‖ ≤ (Real.exp 1 * M₀ / 3) * r ^ 2 := by
    intro r hr
    have hrp : 0 < r := hr.1
    have hJle : ‖J r‖ ≤ M₀ * (r ^ 3 / 3) := by
      calc ‖J r‖ ≤ ∫ t in (0 : ℝ)..r, ‖h t‖ := intervalIntegral.norm_integral_le_integral_norm hrp.le
        _ ≤ ∫ t in (0 : ℝ)..r, M₀ * t ^ 2 := by
            refine intervalIntegral.integral_mono_on hrp.le
              (((hh_cont.mono Set.Icc_subset_Ici_self).norm).intervalIntegrable_of_Icc hrp.le)
              ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 r) fun t ht => ?_
            simp only [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ 2 * Real.exp (-t))]
            have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
            have hφ1 : ‖φ0 t‖ ≤ M₀ := (hMφ t ⟨ht.1, ht.2.trans hr.2.le⟩).trans (le_max_left _ _)
            calc t ^ 2 * Real.exp (-t) * ‖φ0 t‖ ≤ t ^ 2 * 1 * M₀ := by gcongr
              _ = M₀ * t ^ 2 := by ring
        _ = M₀ * (r ^ 3 / 3) := by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
    simp only [W, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp r / r)]
    have heR : Real.exp r ≤ Real.exp 1 := Real.exp_le_exp.mpr hr.2.le
    calc (Real.exp r / r) * ‖J r‖ ≤ (Real.exp 1 / r) * (M₀ * (r ^ 3 / 3)) := by gcongr
      _ = (Real.exp 1 * M₀ / 3) * r ^ 2 := by field_simp
  have hW_tail_bound : ∀ r ≥ R0, ‖W r‖ ≤ ‖α‖ * (r + (1 / (2 * R0) + 1)) * Real.exp (-r) := by
    intro r hr
    have hrp : 0 < r := lt_of_lt_of_le hR0 hr
    have hsplit : ∫ t in Set.Ioi (0 : ℝ), h t = J r + ∫ t in Set.Ioi r, h t := by
      rw [(Set.Ioc_union_Ioi_eq_Ioi hrp.le).symm,
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_r2_e_φ0.mono_set Set.Ioc_subset_Ioi_self)
          (hint_r2_e_φ0.mono_set (Set.Ioi_subset_Ioi hrp.le)),
          ← intervalIntegral.integral_of_le hrp.le]
    have hJr : J r = -(∫ t in Set.Ioi r, h t) := by
      have : ∫ t in Set.Ioi (0 : ℝ), h t = 0 := horth
      rw [this] at hsplit; exact eq_neg_of_add_eq_zero_left hsplit.symm
    have htail_eq : ∀ t ∈ Set.Ioi r, h t = -α * ((t ^ 2 * Real.exp (-2 * t) : ℝ) : ℂ) := by
      intro t ht
      simp only [h, φ0, hsupp t (hr.trans (le_of_lt ht)), zero_sub, mul_neg]
      have hre : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by rw [← Real.exp_add]; congr 1; ring
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]; rw [← hre, Complex.ofReal_mul]; ring
    have hW_eq : W r = α * ((((2 * r ^ 2 + 2 * r + 1) / (4 * r)) * Real.exp (-r) : ℝ) : ℂ) := by
      dsimp only [W]
      rw [hJr, setIntegral_congr_fun measurableSet_Ioi htail_eq, integral_const_mul,
          integral_complex_ofReal, (integral_Ioi_r2_exp2 r hrp.le).2, neg_mul, neg_neg]
      have h1 : (Real.exp r : ℂ) * (Real.exp (-2 * r) : ℂ) = (Real.exp (-r) : ℂ) := by
        exact_mod_cast (by rw [← Real.exp_add]; congr 1; ring : Real.exp r * Real.exp (-2 * r) = Real.exp (-r))
      have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrp.ne'
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
      rw [show ((Real.exp r : ℂ) / (r : ℂ)) * (α * ((2 * (r : ℂ) ^ 2 + 2 * (r : ℂ) + 1) / 4 * (Real.exp (-2 * r) : ℂ))) =
          α * ((2 * (r : ℂ) ^ 2 + 2 * (r : ℂ) + 1) / (4 * (r : ℂ)) * ((Real.exp r : ℂ) * (Real.exp (-2 * r) : ℂ))) by
        field_simp, h1]
    rw [hW_eq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2 * r ^ 2 + 2 * r + 1) / (4 * r) * Real.exp (-r))]
    have h1 : (2 * r ^ 2 + 2 * r + 1) / (4 * r) ≤ r + (1 / (2 * R0) + 1) := by
      have : (2 * r ^ 2 + 2 * r + 1) / (4 * r) = r / 2 + 1 / 2 + 1 / (4 * r) := by field_simp; ring
      rw [this]
      have h2 : 1 / (4 * r) ≤ 1 / (2 * R0) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have h2 : ‖α‖ * ((2 * r ^ 2 + 2 * r + 1) / (4 * r) * Real.exp (-r)) ≤
        ‖α‖ * ((r + (1 / (2 * R0) + 1)) * Real.exp (-r)) := by gcongr
    linarith
  have hi_W : IntegrableOn (fun r => ‖W r‖ ^ 2) (Set.Ioi 0) := by
    simpa using integrableOn_Ioi_of_poly_exp hR0 hW_cont hW_zero hW_tail_bound 0 (by norm_num) (by norm_num)
  have hi_Wr : IntegrableOn (fun r => ‖W r‖ ^ 2 / r) (Set.Ioi 0) :=
    (integrableOn_Ioi_of_poly_exp hR0 hW_cont hW_zero hW_tail_bound (-1) (by norm_num) (by norm_num)).congr_fun
      (fun r _ => by dsimp only; rw [zpow_neg_one, div_eq_inv_mul]) measurableSet_Ioi
  have hi_Wr2 : IntegrableOn (fun r => ‖W r‖ ^ 2 / r ^ 2) (Set.Ioi 0) :=
    (integrableOn_Ioi_of_poly_exp hR0 hW_cont hW_zero hW_tail_bound (-2) (by norm_num) (by norm_num)).congr_fun
      (fun r _ => by dsimp only; rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, div_eq_inv_mul]) measurableSet_Ioi
  have hi_W' : IntegrableOn (fun r => ‖W' r‖ ^ 2) (Set.Ioi 0) := by
    refine (((hi_W.const_mul 4).add (hi_Wr2.const_mul 4)).add (hi_w.const_mul 2)).mono'
      ((hW'_cont.norm.pow 2).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrp : 0 < r := hr
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖W' r‖ ≤ |1 - 1 / r| * ‖W r‖ + r * ‖φ0 r‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_mul (((1 - 1 / r : ℝ) : ℂ)) (W r), norm_mul (r : ℂ) (φ0 r),
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hrp.le])
    have h1 : ‖W' r‖ ^ 2 ≤ 2 * (1 - 1 / r) ^ 2 * ‖W r‖ ^ 2 + 2 * (r ^ 2 * ‖φ0 r‖ ^ 2) := by
      have hsq : (|1 - 1 / r| * ‖W r‖ + r * ‖φ0 r‖) ^ 2 ≤ 2 * (|1 - 1 / r| * ‖W r‖) ^ 2 + 2 * (r * ‖φ0 r‖) ^ 2 := by
        nlinarith [sq_nonneg (|1 - 1 / r| * ‖W r‖ - r * ‖φ0 r‖)]
      calc ‖W' r‖ ^ 2 ≤ (|1 - 1 / r| * ‖W r‖ + r * ‖φ0 r‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 2 * (|1 - 1 / r| * ‖W r‖) ^ 2 + 2 * (r * ‖φ0 r‖) ^ 2 := hsq
        _ = 2 * (1 - 1 / r) ^ 2 * ‖W r‖ ^ 2 + 2 * (r ^ 2 * ‖φ0 r‖ ^ 2) := by rw [mul_pow, sq_abs]; ring
    have h2 : (1 - 1 / r) ^ 2 ≤ 2 + 2 / r ^ 2 := by
      have hsq : 2 / r ^ 2 = 2 * (1 / r) ^ 2 := by ring
      rw [hsq]; nlinarith [sq_nonneg (1 + 1 / r)]
    have h3 : 2 * (1 - 1 / r) ^ 2 * ‖W r‖ ^ 2 ≤ 4 * ‖W r‖ ^ 2 + 4 * (‖W r‖ ^ 2 / r ^ 2) := by
      have : 2 * (1 - 1 / r) ^ 2 * ‖W r‖ ^ 2 ≤ 2 * (2 + 2 / r ^ 2) * ‖W r‖ ^ 2 := by gcongr
      linarith [show 2 * (2 + 2 / r ^ 2) * ‖W r‖ ^ 2 = 4 * ‖W r‖ ^ 2 + 4 * (‖W r‖ ^ 2 / r ^ 2) by ring]
    simp only [Pi.add_apply]; linarith
  have hW_sq_inf : Tendsto (fun r : ℝ => ‖W r‖ ^ 2) atTop (𝓝 0) := by
    set K := 1 / (2 * R0) + 1
    have he : ∀ n : ℕ, Tendsto (fun t : ℝ => t ^ n * Real.exp (-2 * t)) atTop (𝓝 0) := by
      intro n
      have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have h2 : Tendsto (fun t : ℝ => (1 / (2 : ℝ) ^ n) * ((2 * t) ^ n * Real.exp (-(2 * t)))) atTop (𝓝 0) := by
        simpa using h.const_mul (1 / (2 : ℝ) ^ n)
      refine h2.congr fun t => ?_
      rw [mul_pow, show -(2 * t) = -2 * t by ring]; field_simp
    have hsum : Tendsto (fun t : ℝ =>
        ‖α‖ ^ 2 * (t ^ 2 * Real.exp (-2 * t)) +
        2 * ‖α‖ ^ 2 * K * (t ^ 1 * Real.exp (-2 * t)) +
        ‖α‖ ^ 2 * K ^ 2 * (t ^ 0 * Real.exp (-2 * t))) atTop (𝓝 0) := by
      simpa using (((he 2).const_mul _).add ((he 1).const_mul _)).add ((he 0).const_mul _)
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [Filter.eventually_ge_atTop R0] with r hr
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hre : Real.exp (-r) ^ 2 = Real.exp (-2 * r) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq : ‖W r‖ ^ 2 ≤ (‖α‖ * (r + K) * Real.exp (-r)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hW_tail_bound r hr) 2
    have hexp : (‖α‖ * (r + K) * Real.exp (-r)) ^ 2 =
        ‖α‖ ^ 2 * (r ^ 2 * Real.exp (-2 * r)) +
        2 * ‖α‖ ^ 2 * K * (r ^ 1 * Real.exp (-2 * r)) +
        ‖α‖ ^ 2 * K ^ 2 * (r ^ 0 * Real.exp (-2 * r)) := by rw [mul_pow, mul_pow, hre]; ring
    linarith
  have hinf_l1 : Tendsto (fun r : ℝ => (1 / 2 - 2 / r) * ‖W r‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (1 / 2 : ℝ) - 2 / r) atTop (𝓝 (1 / 2)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
    simpa using h1.mul hW_sq_inf
  have hb1_inf : Tendsto (fun r : ℝ => (1 - 1 / r) * ‖W r‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (1 : ℝ) - 1 / r) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    simpa using h1.mul hW_sq_inf
  have hb1_0 : Tendsto (fun r : ℝ => (1 - 1 / r) * ‖W r‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r : ℝ => 2 * (Real.exp 1 * M₀ / 3) ^ 2 * r ^ 3) ?_ (by
      have hc : Continuous (fun r : ℝ => 2 * (Real.exp 1 * M₀ / 3) ^ 2 * r ^ 3) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖W r‖))]
    have hcoeff : |1 - 1 / r| ≤ 2 / r := by
      rw [abs_le]
      have h1 : 1 < 1 / r := by rw [lt_div_iff₀ hr.1]; linarith [hr.2]
      have h2 : 2 / r = 2 * (1 / r) := by ring
      constructor <;> linarith
    have hW2 : ‖W r‖ ^ 2 ≤ (Real.exp 1 * M₀ / 3) ^ 2 * r ^ 4 := by
      calc ‖W r‖ ^ 2 ≤ ((Real.exp 1 * M₀ / 3) * r ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hW_zero r hr) 2
        _ = (Real.exp 1 * M₀ / 3) ^ 2 * r ^ 4 := by ring
    have hrp := hr.1; have hrne := hrp.ne'; have h2r : 0 ≤ 2 / r := by positivity
    calc |1 - 1 / r| * ‖W r‖ ^ 2 ≤ (2 / r) * ((Real.exp 1 * M₀ / 3) ^ 2 * r ^ 4) := by gcongr
      _ = 2 * (Real.exp 1 * M₀ / 3) ^ 2 * r ^ 3 := by field_simp
  have hb2_0 : Tendsto (fun r : ℝ => r * (star (φ0 r) * W r).re) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r : ℝ => M₀ * (Real.exp 1 * M₀ / 3) * r ^ 3) ?_ (by
      have hc : Continuous (fun r : ℝ => M₀ * (Real.exp 1 * M₀ / 3) * r ^ 3) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
    have hre : |(star (φ0 r) * W r).re| ≤ ‖φ0 r‖ * ‖W r‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    have hφ1 : ‖φ0 r‖ ≤ M₀ := (hMφ r ⟨hr.1.le, hr.2.le⟩).trans (le_max_left _ _)
    have hr0 : 0 ≤ r := hr.1.le; have hW0 := hW_zero r hr
    calc r * |(star (φ0 r) * W r).re| ≤ r * (‖φ0 r‖ * ‖W r‖) := by gcongr
      _ ≤ r * (M₀ * ((Real.exp 1 * M₀ / 3) * r ^ 2)) := by gcongr
      _ = M₀ * (Real.exp 1 * M₀ / 3) * r ^ 3 := by ring
  have hb2_inf : Tendsto (fun r : ℝ => r * (star (φ0 r) * W r).re) atTop (𝓝 0) := by
    set K := 1 / (2 * R0) + 1
    have he : ∀ n : ℕ, Tendsto (fun t : ℝ => t ^ n * Real.exp (-2 * t)) atTop (𝓝 0) := by
      intro n
      have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have h2 : Tendsto (fun t : ℝ => (1 / (2 : ℝ) ^ n) * ((2 * t) ^ n * Real.exp (-(2 * t)))) atTop (𝓝 0) := by
        simpa using h.const_mul (1 / (2 : ℝ) ^ n)
      refine h2.congr fun t => ?_
      rw [mul_pow, show -(2 * t) = -2 * t by ring]; field_simp
    have hsum : Tendsto (fun t : ℝ =>
        ‖α‖ ^ 2 * (t ^ 2 * Real.exp (-2 * t)) +
        ‖α‖ ^ 2 * K * (t ^ 1 * Real.exp (-2 * t))) atTop (𝓝 0) := by
      simpa using ((he 2).const_mul _).add ((he 1).const_mul _)
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [Filter.eventually_ge_atTop R0] with r hr
    have hrp : 0 < r := lt_of_lt_of_le hR0 hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hrp]
    have hre : |(star (φ0 r) * W r).re| ≤ ‖φ0 r‖ * ‖W r‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    have hφ_eq : ‖φ0 r‖ = ‖α‖ * Real.exp (-r) := by
      rw [show φ0 r = -α * ((Real.exp (-r) : ℝ) : ℂ) by simp [φ0, hsupp r hr]]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hre2 : Real.exp (-r) * Real.exp (-r) = Real.exp (-2 * r) := by rw [← Real.exp_add]; congr 1; ring
    have hWtb := hW_tail_bound r hr
    calc r * |(star (φ0 r) * W r).re| ≤ r * (‖φ0 r‖ * ‖W r‖) := by gcongr
      _ ≤ r * ((‖α‖ * Real.exp (-r)) * (‖α‖ * (r + K) * Real.exp (-r))) := by rw [hφ_eq]; gcongr
      _ = ‖α‖ ^ 2 * (r ^ 2 * Real.exp (-2 * r)) + ‖α‖ ^ 2 * K * (r ^ 1 * Real.exp (-2 * r)) := by
          rw [show r * (‖α‖ * Real.exp (-r) * (‖α‖ * (r + K) * Real.exp (-r))) =
              ‖α‖ ^ 2 * (r * (r + K)) * (Real.exp (-r) * Real.exp (-r)) by ring, hre2]; ring
  have hl1 := radial_l1_ineq hW_cont hW_deriv hW'_cont (by positivity) hW_zero hinf_l1 hi_W' hi_Wr2 hi_Wr hi_W
  have hi_Aw : IntegrableOn (fun r => r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) (Set.Ioi 0) := by
    have heq : (fun r => r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2) = (fun r => r ^ 2 * ‖F0' r + F0 r‖ ^ 2) := by ext r; rw [hsum_eq]
    rw [heq]
    exact hint_compact (fun r => r ^ 2 * ‖F0' r + F0 r‖ ^ 2) ((continuousOn_id.pow 2).mul ((hF0'.add hF0).norm.pow 2))
      (fun r hr => by simp [hsupp r (le_of_lt hr), hF0'_supp r hr])
  have hduality := radial_susy_duality (hφ0_cont.mono Set.Ioi_subset_Ici_self) hφ0_deriv
    (hφ0'_cont.mono Set.Ioi_subset_Ici_self) hW_cont hW_deriv hW'_cont (fun r _ => rfl)
    hl1 hb1_0 hb1_inf hb2_0 hb2_inf hi_w hi_Aw hi_W hi_Wr hi_Wr2 hi_W'
  have hAw_eq : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖φ0' r + φ0 r‖ ^ 2 =
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0' r + F0 r‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ => by rw [hsum_eq]
  rw [hAw_eq, hstep1, hpyth] at hduality
  rw [hc_norm]
  nlinarith [Real.pi_pos, hduality]

/-! ### Section 2: Spherical coordinates in ℝ³ -/

private noncomputable def sphVec (r θ φ : ℝ) : E3 :=
  WithLp.toLp 2 ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

private noncomputable def sph (p : E3) : E3 := sphVec (p 0) (p 1) (p 2)

private def sphDom : Set E3 :=
  {p | 0 < p 0 ∧ 0 < p 1 ∧ p 1 < π ∧ 0 < p 2 ∧ p 2 < 2 * π}

private lemma measurableSet_sphDom : MeasurableSet sphDom := by
  have h0 : Measurable fun p : E3 => p 0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable
  have h1 : Measurable fun p : E3 => p 1 := (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable
  have h2 : Measurable fun p : E3 => p 2 := (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
  exact (measurableSet_lt measurable_const h0).inter
    ((measurableSet_lt measurable_const h1).inter
      ((measurableSet_lt h1 measurable_const).inter
        ((measurableSet_lt measurable_const h2).inter (measurableSet_lt h2 measurable_const))))

private lemma norm_sphVec (r θ φ : ℝ) (hr : 0 ≤ r) : ‖sphVec r θ φ‖ = r := by
  have hsq : ‖sphVec r θ φ‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [sphVec, Fin.sum_univ_three]
    linear_combination (r * Real.sin θ) ^ 2 * Real.sin_sq_add_cos_sq φ + r ^ 2 * Real.sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (sphVec r θ φ), hsq, sq_nonneg (‖sphVec r θ φ‖ - r)]

private lemma injOn_sph : Set.InjOn sph sphDom := by
  intro p hp q hq heq
  have hr : p 0 = q 0 := by
    have h1 := congrArg (fun x => ‖x‖) heq
    dsimp only [sph] at h1
    rwa [norm_sphVec _ _ _ hp.1.le, norm_sphVec _ _ _ hq.1.le] at h1
  have hc2 : p 0 * Real.cos (p 1) = q 0 * Real.cos (q 1) := by
    simpa [sph, sphVec] using congrArg (fun x : E3 => x 2) heq
  have hθ : p 1 = q 1 := by
    rw [hr] at hc2
    exact Real.injOn_cos ⟨hp.2.1.le, hp.2.2.1.le⟩ ⟨hq.2.1.le, hq.2.2.1.le⟩ (mul_left_cancel₀ hq.1.ne' hc2)
  have hc0 : p 0 * Real.sin (p 1) * Real.cos (p 2) = q 0 * Real.sin (q 1) * Real.cos (q 2) := by
    simpa [sph, sphVec] using congrArg (fun x : E3 => x 0) heq
  have hc1 : p 0 * Real.sin (p 1) * Real.sin (p 2) = q 0 * Real.sin (q 1) * Real.sin (q 2) := by
    simpa [sph, sphVec] using congrArg (fun x : E3 => x 1) heq
  have hrsin : q 0 * Real.sin (q 1) ≠ 0 :=
    mul_ne_zero hq.1.ne' (Real.sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2.1).ne'
  rw [hr, hθ] at hc0 hc1
  have hcosφ : Real.cos (p 2) = Real.cos (q 2) := mul_left_cancel₀ hrsin hc0
  have hsinφ : Real.sin (p 2) = Real.sin (q 2) := mul_left_cancel₀ hrsin hc1
  have hφ : p 2 = q 2 := by
    have hdiff_cos : Real.cos (p 2 - q 2) = 1 := by
      rw [Real.cos_sub, hcosφ, hsinφ]; linarith [Real.sin_sq_add_cos_sq (q 2)]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hdiff_cos
    have hlt1 : -(2 * π) < p 2 - q 2 := by linarith [hp.2.2.2.1, hq.2.2.2.2]
    have hlt2 : p 2 - q 2 < 2 * π := by linarith [hp.2.2.2.2, hq.2.2.2.1]
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Real.pi_pos, hk]
      · have hkge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith [Real.pi_pos, hk]
    subst hk0; simp at hk; linarith
  ext i; fin_cases i
  · exact hr
  · exact hθ
  · exact hφ

private lemma compl_image_sph_subset : (sph '' sphDom)ᶜ ⊆ {x : E3 | x 1 = 0} := by
  intro x hx
  by_contra hne
  apply hx
  set r := ‖x‖
  have hsq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have hr_pos : 0 < r := by
    have hpos : 0 < r ^ 2 := by nlinarith [sq_pos_of_ne_zero hne, sq_nonneg (x 0), sq_nonneg (x 2)]
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at hpos; norm_num at hpos)
  have hx2_lt : |x 2 / r| < 1 := by
    rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
    have hlt : x 2 ^ 2 < r ^ 2 := by nlinarith [sq_pos_of_ne_zero hne, sq_nonneg (x 0)]
    have := sq_lt_sq.mp hlt; rwa [abs_of_pos hr_pos] at this
  set θ := Real.arccos (x 2 / r)
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr (abs_lt.mp hx2_lt).2
  have hθ_lt : θ < π := Real.arccos_lt_pi.mpr (abs_lt.mp hx2_lt).1
  have hcosθ : Real.cos θ = x 2 / r := Real.cos_arccos (abs_lt.mp hx2_lt).1.le (abs_lt.mp hx2_lt).2.le
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  set ρ := r * Real.sin θ
  have hsinθ_sq : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    have : Real.sin θ ^ 2 = 1 - (x 2 / r) ^ 2 := by rw [← hcosθ]; linarith [Real.sin_sq_add_cos_sq θ]
    have hrne := hr_pos.ne'
    calc ρ ^ 2 = r ^ 2 * Real.sin θ ^ 2 := by ring
      _ = r ^ 2 * (1 - (x 2 / r) ^ 2) := by rw [this]
      _ = r ^ 2 - x 2 ^ 2 := by field_simp
      _ = x 0 ^ 2 + x 1 ^ 2 := by linarith
  have hρ_pos : 0 < ρ := mul_pos hr_pos hsinθ_pos
  have hu_lt : |x 0 / ρ| < 1 := by
    rw [abs_div, abs_of_pos hρ_pos, div_lt_one hρ_pos]
    have hlt : x 0 ^ 2 < ρ ^ 2 := by nlinarith [sq_pos_of_ne_zero hne]
    have := sq_lt_sq.mp hlt; rwa [abs_of_pos hρ_pos] at this
  set α := Real.arccos (x 0 / ρ)
  have hα_pos : 0 < α := Real.arccos_pos.mpr (abs_lt.mp hu_lt).2
  have hα_lt : α < π := Real.arccos_lt_pi.mpr (abs_lt.mp hu_lt).1
  have hcosα : Real.cos α = x 0 / ρ := Real.cos_arccos (abs_lt.mp hu_lt).1.le (abs_lt.mp hu_lt).2.le
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hsinα_sq : (ρ * Real.sin α) ^ 2 = x 1 ^ 2 := by
    have : Real.sin α ^ 2 = 1 - (x 0 / ρ) ^ 2 := by rw [← hcosα]; linarith [Real.sin_sq_add_cos_sq α]
    have hρne := hρ_pos.ne'
    calc (ρ * Real.sin α) ^ 2 = ρ ^ 2 * Real.sin α ^ 2 := by ring
      _ = ρ ^ 2 * (1 - (x 0 / ρ) ^ 2) := by rw [this]
      _ = ρ ^ 2 - x 0 ^ 2 := by field_simp
      _ = x 1 ^ 2 := by linarith
  rcases lt_or_gt_of_ne hne with hx1_neg | hx1_pos
  · refine ⟨WithLp.toLp 2 ![r, θ, 2 * π - α], ?_, ?_⟩
    · simp only [sphDom, Set.mem_ofPred_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      exact ⟨hr_pos, hθ_pos, hθ_lt, by linarith, by linarith⟩
    · have hsinα_eq : ρ * Real.sin α = -x 1 := by
        have hnn1 : 0 ≤ ρ * Real.sin α := by positivity
        nlinarith [hsinα_sq, sq_nonneg (ρ * Real.sin α - (-x 1))]
      ext i; fin_cases i
      · simp only [sph, sphVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Real.cos_two_pi_sub, hcosα]
        change ρ * (x 0 / ρ) = x 0; exact mul_div_cancel₀ _ hρ_pos.ne'
      · simp only [sph, sphVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Real.sin_two_pi_sub]
        change ρ * (-Real.sin α) = x 1; linarith
      · simp only [sph, sphVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, hcosθ]
        exact mul_div_cancel₀ _ hr_pos.ne'
  · refine ⟨WithLp.toLp 2 ![r, θ, α], ?_, ?_⟩
    · simp only [sphDom, Set.mem_ofPred_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      exact ⟨hr_pos, hθ_pos, hθ_lt, hα_pos, by linarith⟩
    · have hsinα_eq : ρ * Real.sin α = x 1 := by
        have hnn1 : 0 ≤ ρ * Real.sin α := by positivity
        nlinarith [hsinα_sq, sq_nonneg (ρ * Real.sin α - x 1)]
      ext i; fin_cases i
      · simp only [sph, sphVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, hcosα]
        change ρ * (x 0 / ρ) = x 0; exact mul_div_cancel₀ _ hρ_pos.ne'
      · simp only [sph, sphVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
        exact hsinα_eq
      · simp only [sph, sphVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, hcosθ]
        exact mul_div_cancel₀ _ hr_pos.ne'

private lemma volume_compl_image_sph : volume (sph '' sphDom)ᶜ = 0 := by
  refine measure_mono_null compl_image_sph_subset ?_
  let K : Submodule ℝ E3 := LinearMap.ker (EuclideanSpace.proj (1 : Fin 3)).toLinearMap
  have hne : K ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ K := by rw [htop]; trivial
    simp [K] at hmem
  exact Measure.addHaar_submodule volume K hne

private noncomputable def sphDeriv (p : E3) : E3 →L[ℝ] E3 :=
  let r := p 0; let θ := p 1; let φ := p 2
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sin θ * Real.cos φ, r * Real.cos θ * Real.cos φ, -(r * Real.sin θ * Real.sin φ);
       Real.sin θ * Real.sin φ, r * Real.cos θ * Real.sin φ,   r * Real.sin θ * Real.cos φ;
       Real.cos θ,              -(r * Real.sin θ),             0]
  (Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
                (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis M).toContinuousLinearMap

private lemma hasFDerivAt_sph (p : E3) : HasFDerivAt sph (sphDeriv p) p := by
  let L0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let L1 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  let L2 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have h0 : HasFDerivAt (fun q : E3 => q 0) L0 p := L0.hasFDerivAt
  have h1 : HasFDerivAt (fun q : E3 => q 1) L1 p := L1.hasFDerivAt
  have h2 : HasFDerivAt (fun q : E3 => q 2) L2 p := L2.hasFDerivAt
  have hs1 := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p h1
  have hc1 := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p h1
  have hs2 := (Real.hasDerivAt_sin (p 2)).comp_hasFDerivAt p h2
  have hc2 := (Real.hasDerivAt_cos (p 2)).comp_hasFDerivAt p h2
  let D0 : E3 →L[ℝ] ℝ := (p 0 * Real.sin (p 1)) • (-(Real.sin (p 2)) • L2) +
    Real.cos (p 2) • (p 0 • (Real.cos (p 1) • L1) + Real.sin (p 1) • L0)
  let D1 : E3 →L[ℝ] ℝ := (p 0 * Real.sin (p 1)) • (Real.cos (p 2) • L2) +
    Real.sin (p 2) • (p 0 • (Real.cos (p 1) • L1) + Real.sin (p 1) • L0)
  let D2 : E3 →L[ℝ] ℝ := p 0 • (-(Real.sin (p 1)) • L1) + Real.cos (p 1) • L0
  have hf0 : HasFDerivAt (fun q : E3 => (sph q) 0) D0 p := (h0.mul hs1).mul hc2
  have hf1 : HasFDerivAt (fun q : E3 => (sph q) 1) D1 p := (h0.mul hs1).mul hs2
  have hf2 : HasFDerivAt (fun q : E3 => (sph q) 2) D2 p := h0.mul hc1
  have hpi : HasFDerivAt (fun q : E3 => fun i : Fin 3 => (sph q) i)
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        match i with | 0 => D0 | 1 => D1 | 2 => D2) p := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact hf0
    · exact hf1
    · exact hf2
  let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hcomp := e.toContinuousLinearMap.hasFDerivAt.comp p hpi
  have hfun : (⇑e.toContinuousLinearMap ∘ fun q : E3 => fun i : Fin 3 => (sph q) i) = sph := by
    ext q i; rfl
  have hder : e.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 => match i with | 0 => D0 | 1 => D1 | 2 => D2) =
      sphDeriv p := by
    ext v i; fin_cases i <;>
    · simp [sphDeriv, e, D0, D1, D2, L0, L1, L2, Matrix.toLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
      try ring
  rw [hfun, hder] at hcomp
  exact hcomp

private lemma det_sphDeriv (p : E3) : (sphDeriv p).det = p 0 ^ 2 * Real.sin (p 1) := by
  dsimp only [sphDeriv]
  rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]
  have h1 := Real.sin_sq_add_cos_sq (p 1)
  have h2 := Real.sin_sq_add_cos_sq (p 2)
  linear_combination
    p 0 ^ 2 * Real.sin (p 1) * Real.sin (p 1) ^ 2 * h2 +
    p 0 ^ 2 * Real.sin (p 1) * Real.cos (p 1) ^ 2 * h2 +
    p 0 ^ 2 * Real.sin (p 1) * h1

private noncomputable def e3ToTriple : E3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))))

private lemma volume_preserving_e3ToTriple : MeasurePreserving e3ToTriple volume volume :=
  ((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))

private lemma e3ToTriple_symm_apply (r θ φ : ℝ) :
    e3ToTriple.symm (r, (θ, φ)) = WithLp.toLp 2 ![r, θ, φ] := by
  ext i; fin_cases i <;> rfl

private lemma e3ToTriple_preimage_box :
    e3ToTriple.symm ⁻¹' sphDom = Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)) := by
  ext ⟨r, θ, φ⟩; simp [sphDom, e3ToTriple_symm_apply, and_assoc]

private lemma integrable_of_spherical {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E3 → F}
    (h : IntegrableOn (fun t : ℝ × (ℝ × ℝ) => (t.1 ^ 2 * Real.sin t.2.1) • g (sphVec t.1 t.2.1 t.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)))) :
    Integrable g volume := by
  have hmp := volume_preserving_e3ToTriple.symm
  have hbox : IntegrableOn
      ((fun p : E3 => (p 0 ^ 2 * Real.sin (p 1)) • g (sph p)) ∘ e3ToTriple.symm)
      (e3ToTriple.symm ⁻¹' sphDom) := by
    rw [e3ToTriple_preimage_box]
    refine h.congr_fun (fun t _ => ?_) (measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo))
    rcases t with ⟨r, θ, φ⟩
    simp [e3ToTriple_symm_apply, sph]
  have hsph : IntegrableOn (fun p => |(sphDeriv p).det| • g (sph p)) sphDom := by
    have h1 := (hmp.integrableOn_comp_preimage e3ToTriple.symm.measurableEmbedding).mp hbox
    refine h1.congr_fun (fun p hp => ?_) measurableSet_sphDom
    dsimp only
    rw [det_sphDeriv, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2.1).le)]
  have him : IntegrableOn g (sph '' sphDom) :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_sphDom
      (fun p _ => (hasFDerivAt_sph p).hasFDerivWithinAt) injOn_sph g).mpr hsph
  rw [← integrableOn_univ]
  exact him.congr_set_ae (ae_eq_univ.mpr volume_compl_image_sph).symm

private lemma integral_eq_spherical {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E3 → F} (hg : Integrable g volume) :
    ∫ x : E3, g x =
      ∫ r in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) • g (sphVec r θ φ) := by
  have h1 : ∫ x : E3, g x = ∫ x in sph '' sphDom, g x := by
    rw [← setIntegral_univ, ← setIntegral_congr_set (ae_eq_univ.mpr volume_compl_image_sph)]
  rw [h1, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_sphDom
      (fun p _ => (hasFDerivAt_sph p).hasFDerivWithinAt) injOn_sph g]
  have h2 : ∫ p in sphDom, |(sphDeriv p).det| • g (sph p) =
      ∫ p in sphDom, (p 0 ^ 2 * Real.sin (p 1)) • g (sph p) := by
    refine setIntegral_congr_fun measurableSet_sphDom fun p hp => ?_
    rw [det_sphDeriv, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2.1).le)]
  rw [h2]
  have hint_sph : IntegrableOn (fun p => (p 0 ^ 2 * Real.sin (p 1)) • g (sph p)) sphDom := by
    have hi2 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_sphDom
      (fun p _ => (hasFDerivAt_sph p).hasFDerivWithinAt) injOn_sph g).mp hg.integrableOn
    refine hi2.congr_fun (fun p hp => ?_) measurableSet_sphDom
    dsimp only
    rw [det_sphDeriv, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2.1).le)]
  have hmp := volume_preserving_e3ToTriple.symm
  rw [← hmp.setIntegral_preimage_emb e3ToTriple.symm.measurableEmbedding _ sphDom, e3ToTriple_preimage_box]
  have hint_box : IntegrableOn
      (fun t : ℝ × (ℝ × ℝ) => ((e3ToTriple.symm t) 0 ^ 2 * Real.sin ((e3ToTriple.symm t) 1)) • g (sph (e3ToTriple.symm t)))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) := by
    rw [← e3ToTriple_preimage_box]
    exact (hmp.integrableOn_comp_preimage e3ToTriple.symm.measurableEmbedding).mpr hint_sph
  have hbox_int : Integrable
      (fun t : ℝ × (ℝ × ℝ) => ((e3ToTriple.symm t) 0 ^ 2 * Real.sin ((e3ToTriple.symm t) 1)) • g (sph (e3ToTriple.symm t)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)))) := by
    rw [Measure.prod_restrict]; exact hint_box
  rw [show (volume : Measure (ℝ × (ℝ × ℝ))).restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]]
  rw [integral_prod _ hbox_int]
  refine integral_congr_ae ?_
  filter_upwards [hbox_int.prod_right_ae] with r hr
  have hr' : Integrable
      (fun u : ℝ × ℝ => ((e3ToTriple.symm (r, u)) 0 ^ 2 * Real.sin ((e3ToTriple.symm (r, u)) 1)) •
        g (sph (e3ToTriple.symm (r, u))))
      ((volume.restrict (Set.Ioo (0 : ℝ) π)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π)))) := by
    rw [Measure.prod_restrict]; exact hr
  rw [show (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)) =
      (volume.restrict (Set.Ioo (0 : ℝ) π)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π))) by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]]
  rw [integral_prod _ hr']
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
  simp [e3ToTriple_symm_apply, sph]

private noncomputable def erVec (θ φ : ℝ) : E3 :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

private noncomputable def eθVec (r θ φ : ℝ) : E3 :=
  WithLp.toLp 2 ![r * Real.cos θ * Real.cos φ, r * Real.cos θ * Real.sin φ, -(r * Real.sin θ)]

private noncomputable def eφVec (r θ φ : ℝ) : E3 :=
  WithLp.toLp 2 ![-(r * Real.sin θ * Real.sin φ), r * Real.sin θ * Real.cos φ, 0]

private lemma spherical_grad_norm_sq {f : E3 → ℂ} {r θ φ : ℝ}
    (hr : 0 < r) (hθ1 : 0 < θ) (hθ2 : θ < π) :
    let L := fderiv ℝ f (sphVec r θ φ)
    (∑ a : Fin 3, ‖L (EuclideanSpace.single a 1)‖ ^ 2) =
      ‖L (erVec θ φ)‖ ^ 2 + ‖L (eθVec r θ φ)‖ ^ 2 / r ^ 2 +
      ‖L (eφVec r θ φ)‖ ^ 2 / (r ^ 2 * Real.sin θ ^ 2) := by
  intro L
  set v0 := L (EuclideanSpace.single (0 : Fin 3) 1)
  set v1 := L (EuclideanSpace.single (1 : Fin 3) 1)
  set v2 := L (EuclideanSpace.single (2 : Fin 3) 1)
  have hdecomp : ∀ w : E3, L w = (w 0 : ℝ) • v0 + (w 1 : ℝ) • v1 + (w 2 : ℝ) • v2 := by
    intro w
    have hw : w = w 0 • EuclideanSpace.single (0 : Fin 3) 1 +
                  w 1 • EuclideanSpace.single (1 : Fin 3) 1 +
                  w 2 • EuclideanSpace.single (2 : Fin 3) 1 := by ext i; fin_cases i <;> simp
    conv_lhs => rw [hw]
    simp [map_add, map_smul, v0, v1, v2]
  have hrne : r ≠ 0 := hr.ne'
  have hsne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ1 hθ2).ne'
  rw [Fin.sum_univ_three, hdecomp (erVec θ φ), hdecomp (eθVec r θ φ), hdecomp (eφVec r θ φ)]
  simp only [erVec, eθVec, eφVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, zero_smul, add_zero]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq φ
  field_simp
  change (v0.re ^ 2 + v0.im ^ 2) + (v1.re ^ 2 + v1.im ^ 2) + (v2.re ^ 2 + v2.im ^ 2) = _
  linear_combination
    -(v0.re ^ 2 + v0.im ^ 2) * Real.cos φ ^ 2 * h1 -
    (v1.re ^ 2 + v1.im ^ 2) * Real.sin φ ^ 2 * h1 -
    (2 * (v0.re * v1.re + v0.im * v1.im) * Real.sin φ * Real.cos φ) * h1 -
    (v0.re ^ 2 + v0.im ^ 2 + v1.re ^ 2 + v1.im ^ 2) * h2 -
    (v2.re ^ 2 + v2.im ^ 2) * h1

private noncomputable def u1 (x : E3) : ℂ :=
  ((Real.sqrt (1 / π) * Real.exp (-‖x‖) : ℝ) : ℂ)

private lemma u1_memLp_and_norm : MemLp u1 2 ∧ inner2 u1 u1 = 1 := by
  have hcont : Continuous u1 := by unfold u1; fun_prop
  have hsq : ∀ x : E3, ‖u1 x‖ ^ 2 = (1 / π) * Real.exp (-2 * ‖x‖) := by
    intro x
    simp only [u1, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le),
      mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / π)]
    rw [sq, ← Real.exp_add]; congr 2; ring
  have hint_sph : IntegrableOn
      (fun t : ℝ × (ℝ × ℝ) => (t.1 ^ 2 * Real.sin t.2.1) • ‖u1 (sphVec t.1 t.2.1 t.2.2)‖ ^ 2)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) := by
    have hprod : IntegrableOn (fun t : ℝ × (ℝ × ℝ) =>
        ((1 / π) * (t.1 ^ 2 * Real.exp (-2 * t.1))) * (Real.sin t.2.1 * (1 : ℝ)))
        (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) := by
      have h1 : IntegrableOn (fun r : ℝ => (1 / π) * (r ^ 2 * Real.exp (-2 * r))) (Set.Ioi 0) :=
        (integral_Ioi_r2_exp2 0 le_rfl).1.const_mul (1 / π)
      have h2 : IntegrableOn (fun θ : ℝ => Real.sin θ) (Set.Ioo 0 π) :=
        Real.continuous_sin.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self
      have h3 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 (2 * π)) :=
        integrableOn_const measure_Ioo_lt_top.ne
      have h23 : IntegrableOn (fun u : ℝ × ℝ => Real.sin u.1 * (1 : ℝ))
          (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact h2.mul_prod h3
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact h1.mul_prod h23
    refine hprod.congr_fun (fun t ht => ?_) (measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo))
    dsimp only; rw [smul_eq_mul, hsq, norm_sphVec _ _ _ ht.1.le]; ring
  have hint : Integrable (fun x : E3 => ‖u1 x‖ ^ 2) volume := integrable_of_spherical hint_sph
  refine ⟨(memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hint, ?_⟩
  rw [inner_self_mass]
  have hval : ∫ x : E3, ‖u1 x‖ ^ 2 = 1 := by
    rw [integral_eq_spherical hint]
    have h1 : ∀ r ∈ Set.Ioi (0 : ℝ),
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          (r ^ 2 * Real.sin θ) • ‖u1 (sphVec r θ φ)‖ ^ 2) =
        4 * (r ^ 2 * Real.exp (-2 * r)) := by
      intro r hr
      have hinner : ∀ θ ∈ Set.Ioo (0 : ℝ) π,
          (∫ φ in Set.Ioo (0 : ℝ) (2 * π), (r ^ 2 * Real.sin θ) • ‖u1 (sphVec r θ φ)‖ ^ 2) =
          (2 * π) * ((r ^ 2 * Real.sin θ) * ((1 / π) * Real.exp (-2 * r))) := by
        intro θ _
        have heq : ∀ φ ∈ Set.Ioo (0 : ℝ) (2 * π),
            (r ^ 2 * Real.sin θ) • ‖u1 (sphVec r θ φ)‖ ^ 2 =
            (r ^ 2 * Real.sin θ) * ((1 / π) * Real.exp (-2 * r)) := fun φ _ => by
          rw [smul_eq_mul, hsq, norm_sphVec _ _ _ hr.le]
        rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by rw [sub_zero]; positivity : (0 : ℝ) ≤ 2 * π - 0), sub_zero, smul_eq_mul]
      rw [setIntegral_congr_fun measurableSet_Ioo hinner]
      have hpull : (fun θ : ℝ => (2 * π) * ((r ^ 2 * Real.sin θ) * ((1 / π) * Real.exp (-2 * r)))) =
          (fun θ : ℝ => (2 * (r ^ 2 * Real.exp (-2 * r))) * Real.sin θ) := by
        ext θ; have hpi := Real.pi_ne_zero; field_simp
      rw [hpull, integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
          integral_sin, Real.cos_pi, Real.cos_zero]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul]
    have hval2 := (integral_Ioi_r2_exp2 0 le_rfl).2
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add, Real.exp_zero, mul_one] at hval2
    rw [hval2]; norm_num
  rw [hval, Complex.ofReal_one]

/-! ### Section 3: Hydrogen spectral gap for C¹ compactly supported functions (Z = 1) -/

private lemma hasDerivAt_sphVec_r (r θ φ : ℝ) : HasDerivAt (fun t => sphVec t θ φ) (erVec θ φ) r := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hpi : HasDerivAt (fun t => fun i : Fin 3 => (sphVec t θ φ) i)
      (fun i : Fin 3 => (erVec θ φ) i) r := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [sphVec, erVec] using ((hasDerivAt_id r).mul_const (Real.sin θ)).mul_const (Real.cos φ)
    · simpa [sphVec, erVec] using ((hasDerivAt_id r).mul_const (Real.sin θ)).mul_const (Real.sin φ)
    · simpa [sphVec, erVec] using (hasDerivAt_id r).mul_const (Real.cos θ)
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hpi

private lemma hasDerivAt_sphVec_θ (r θ φ : ℝ) : HasDerivAt (fun t => sphVec r t φ) (eθVec r θ φ) θ := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hpi : HasDerivAt (fun t => fun i : Fin 3 => (sphVec r t φ) i)
      (fun i : Fin 3 => (eθVec r θ φ) i) θ := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [sphVec, eθVec] using (((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.cos φ))
    · simpa [sphVec, eθVec] using (((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.sin φ))
    · simpa [sphVec, eθVec, mul_neg] using (Real.hasDerivAt_cos θ).const_mul r
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hpi

private lemma hasDerivAt_sphVec_φ (r θ φ : ℝ) : HasDerivAt (fun t => sphVec r θ t) (eφVec r θ φ) φ := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hpi : HasDerivAt (fun t => fun i : Fin 3 => (sphVec r θ t) i)
      (fun i : Fin 3 => (eφVec r θ φ) i) φ := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [sphVec, eφVec, mul_neg] using (Real.hasDerivAt_cos φ).const_mul (r * Real.sin θ)
    · simpa [sphVec, eφVec] using (Real.hasDerivAt_sin φ).const_mul (r * Real.sin θ)
    · simpa [sphVec, eφVec] using hasDerivAt_const φ (r * Real.cos θ)
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt φ hpi

private lemma continuous_intervalIntegral_of_continuous {G : ℝ → ℝ → ℂ} {a b : ℝ}
    (hG : Continuous (Function.uncurry G)) :
    Continuous (fun x => ∫ t in a..b, G x t) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hG.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => max M 0)
    (Eventually.of_forall fun x => (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_
    intervalIntegrable_const
    (Eventually.of_forall fun t _ => hG.continuousAt.comp (continuousAt_id.prodMk continuousAt_const))
  filter_upwards [Icc_mem_nhds (sub_lt_self x₀ zero_lt_one) (lt_add_one x₀)] with x hx
  refine Eventually.of_forall fun t ht => ?_
  exact (hM (x, t) ⟨hx, Set.uIoc_subset_uIcc ht⟩).trans (le_max_left _ _)

private lemma continuous_intervalIntegral_prod_real {G : ℝ → ℝ → ℝ → ℝ} {a b : ℝ}
    (hG : Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × ℝ => ∫ t in a..b, G p.1 p.2 t) := by
  rw [continuous_iff_continuousAt]
  intro ⟨r₀, θ₀⟩
  have hcomp : IsCompact ((Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc (θ₀ - 1) (θ₀ + 1)) ×ˢ Set.uIcc a b) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_uIcc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    (hG.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => max B 0)
    (Eventually.of_forall fun p => (hG.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    ?_ intervalIntegrable_const
    (Eventually.of_forall fun t _ => hG.continuousAt.comp
      (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)))
  have hnhds : Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc (θ₀ - 1) (θ₀ + 1) ∈ 𝓝 (r₀, θ₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds (sub_lt_self r₀ zero_lt_one) (lt_add_one r₀))
      (Icc_mem_nhds (sub_lt_self θ₀ zero_lt_one) (lt_add_one θ₀))
  filter_upwards [hnhds] with p hp
  refine Eventually.of_forall fun t ht => ?_
  exact (hB (p, t) ⟨hp, Set.uIoc_subset_uIcc ht⟩).trans (le_max_left _ _)

private lemma continuous_intervalIntegral_prod_complex {G : ℝ → ℝ → ℝ → ℂ} {a b : ℝ}
    (hG : Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × ℝ => ∫ t in a..b, G p.1 p.2 t) := by
  rw [continuous_iff_continuousAt]
  intro ⟨r₀, θ₀⟩
  have hcomp : IsCompact ((Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc (θ₀ - 1) (θ₀ + 1)) ×ˢ Set.uIcc a b) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_uIcc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    (hG.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => max B 0)
    (Eventually.of_forall fun p => (hG.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    ?_ intervalIntegrable_const
    (Eventually.of_forall fun t _ => hG.continuousAt.comp
      (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)))
  have hnhds : Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc (θ₀ - 1) (θ₀ + 1) ∈ 𝓝 (r₀, θ₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds (sub_lt_self r₀ zero_lt_one) (lt_add_one r₀))
      (Icc_mem_nhds (sub_lt_self θ₀ zero_lt_one) (lt_add_one θ₀))
  filter_upwards [hnhds] with p hp
  refine Eventually.of_forall fun t ht => ?_
  exact (hB (p, t) ⟨hp, Set.uIoc_subset_uIcc ht⟩).trans (le_max_left _ _)

private lemma hasDerivAt_intervalIntegral_of_continuous {G G' : ℝ → ℝ → ℂ} {a b : ℝ}
    (hG : Continuous (Function.uncurry G))
    (hG' : Continuous (Function.uncurry G'))
    (hderiv : ∀ x t, HasDerivAt (fun y => G y t) (G' x t) x) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ t in a..b, G x t) (∫ t in a..b, G' x₀ t) x₀ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hG'.continuousOn
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Set.Icc (x₀ - 1) (x₀ + 1)) (bound := fun _ => max M 0)
    (Icc_mem_nhds (sub_lt_self x₀ zero_lt_one) (lt_add_one x₀))
    (Eventually.of_forall fun x => (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    ((hG'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun t ht x hx => (hM (x, t) ⟨hx, Set.uIoc_subset_uIcc ht⟩).trans (le_max_left _ _))
    intervalIntegrable_const
    (Eventually.of_forall fun t _ x _ => hderiv x t)
  exact h.2

private lemma pythagoras_interval {w : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ} (c : ℂ)
    (hw : ContinuousOn w (Set.uIcc a b))
    (hA : ContinuousOn A (Set.uIcc a b))
    (hmean : ∫ t in a..b, (w t : ℂ) * A t = 0) :
    ∫ t in a..b, w t * ‖c + A t‖ ^ 2 =
      (∫ t in a..b, w t) * ‖c‖ ^ 2 + ∫ t in a..b, w t * ‖A t‖ ^ 2 := by
  have hpt : ∀ t, w t * ‖c + A t‖ ^ 2 =
      w t * ‖c‖ ^ 2 + 2 * (star c * ((w t : ℂ) * A t)).re + w t * ‖A t‖ ^ 2 := by
    intro t
    have h1 : ‖c + A t‖ ^ 2 = ‖c‖ ^ 2 + 2 * (star c * A t).re + ‖A t‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have h2 : w t * (star c * A t).re = (star c * ((w t : ℂ) * A t)).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    rw [h1]; linarith
  simp_rw [hpt]
  have hi1 : IntervalIntegrable (fun t => w t * ‖c‖ ^ 2) volume a b := (hw.mul continuousOn_const).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t => 2 * (star c * ((w t : ℂ) * A t)).re) volume a b :=
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hw).mul hA)))).intervalIntegrable
  have hi3 : IntervalIntegrable (fun t => w t * ‖A t‖ ^ 2) volume a b := (hw.mul (hA.norm.pow 2)).intervalIntegrable
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have hzero : ∫ t in a..b, (star c * ((w t : ℂ) * A t)).re = 0 := by
    have hint : IntervalIntegrable (fun t => star c * ((w t : ℂ) * A t)) volume a b :=
      (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hw).mul hA)).intervalIntegrable
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
    rw [intervalIntegral.integral_const_mul, hmean, mul_zero] at hcomm
    simpa using hcomm
  rw [hzero, mul_zero, add_zero]

private lemma swap_intervalIntegral_of_bounded {H : ℝ → ℝ → ℝ} {a b c d M : ℝ}
    (hab : a < b) (hcd : c < d)
    (hcont : ContinuousOn (Function.uncurry H) (Set.Ioo a b ×ˢ Set.Ioo c d))
    (hbound : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo c d, |H x y| ≤ M) :
    ∫ x in a..b, ∫ y in c..d, H x y = ∫ y in c..d, ∫ x in a..b, H x y := by
  have hint : Integrable (Function.uncurry H)
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo c d))) := by
    rw [Measure.prod_restrict]
    have hfin : volume (Set.Ioo a b ×ˢ Set.Ioo c d) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    refine (integrableOn_const hfin.ne (C := M)).mono'
      (hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact hbound p.1 hp.1 p.2 hp.2
  have hswap := MeasureTheory.integral_integral_swap hint
  have hEq : ∀ (f : ℝ → ℝ) (u v : ℝ), u < v → ∫ t in u..v, f t = ∫ t in Set.Ioo u v, f t :=
    fun f u v huv => by rw [intervalIntegral.integral_of_le huv.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [hEq _ a b hab, hEq _ c d hcd]
  exact hswap

private lemma norm_sphVec_sub_φ (r θ φ ψ : ℝ) (hr : 0 ≤ r) (hθ1 : 0 ≤ θ) (hθ2 : θ ≤ π) :
    ‖sphVec r θ φ - sphVec r θ ψ‖ ≤ 2 * r * Real.sin θ := by
  have hsn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ1 hθ2
  have hsq : ‖sphVec r θ φ - sphVec r θ ψ‖ ^ 2 ≤ (2 * r * Real.sin θ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [sphVec, Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, sub_self, Real.norm_eq_abs, sq_abs,
      zero_pow (by decide : 2 ≠ 0), add_zero]
    have htrig : (Real.cos φ - Real.cos ψ) ^ 2 + (Real.sin φ - Real.sin ψ) ^ 2 ≤ 4 := by
      nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq ψ, Real.neg_one_le_cos (φ - ψ), Real.cos_sub φ ψ]
    have hfac : (r * Real.sin θ * Real.cos φ - r * Real.sin θ * Real.cos ψ) ^ 2 +
        (r * Real.sin θ * Real.sin φ - r * Real.sin θ * Real.sin ψ) ^ 2 =
        (r * Real.sin θ) ^ 2 * ((Real.cos φ - Real.cos ψ) ^ 2 + (Real.sin φ - Real.sin ψ) ^ 2) := by ring
    rw [hfac]; nlinarith [sq_nonneg (r * Real.sin θ), htrig]
  have hnn : 0 ≤ 2 * r * Real.sin θ := by positivity
  nlinarith [norm_nonneg (sphVec r θ φ - sphVec r θ ψ), sq_nonneg (‖sphVec r θ φ - sphVec r θ ψ‖ - 2 * r * Real.sin θ)]

private lemma norm_eφVec (r θ φ : ℝ) (hr : 0 ≤ r) (hθ1 : 0 ≤ θ) (hθ2 : θ ≤ π) :
    ‖eφVec r θ φ‖ = r * Real.sin θ := by
  have hsn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ1 hθ2
  have hsq : ‖eφVec r θ φ‖ ^ 2 = (r * Real.sin θ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [eφVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, zero_pow (by decide : 2 ≠ 0), add_zero]
    nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (r * Real.sin θ)]
  have hnn : 0 ≤ r * Real.sin θ := by positivity
  nlinarith [norm_nonneg (eφVec r θ φ), sq_nonneg (‖eφVec r θ φ‖ - r * Real.sin θ)]

private lemma integral_Ioi_eq_interval_of_supp {h : ℝ → ℝ} {R0 : ℝ} (hR0 : 0 < R0)
    (hcont : ContinuousOn h (Set.Ici 0)) (hsupp : ∀ r ≥ R0, h r = 0) :
    ∫ r in Set.Ioi (0 : ℝ), h r = ∫ r in (0 : ℝ)..R0, h r := by
  rw [intervalIntegral.integral_of_le hR0.le, (Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi]
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => hsupp r hr.le)]; simp
  · exact (hcont.mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
  · exact (integrableOn_zero (μ := volume) (s := Set.Ioi R0)).congr_fun (fun r hr => (hsupp r hr.le).symm) measurableSet_Ioi

-- Piece 1 nonnegativity (azimuthally symmetric, mean-zero in θ)
private lemma sph_piece1_nonneg {F1 F1_r F1_θ : ℝ → ℝ → ℂ} {R0 M : ℝ}
    (hR0 : 0 < R0) (hM : 0 ≤ M)
    (hF1 : Continuous (Function.uncurry F1))
    (hF1_r : Continuous (Function.uncurry F1_r))
    (hF1_θ : Continuous (Function.uncurry F1_θ))
    (hd_r : ∀ r θ, HasDerivAt (fun t => F1 t θ) (F1_r r θ) r)
    (hd_θ : ∀ r θ, HasDerivAt (fun t => F1 r t) (F1_θ r θ) θ)
    (hmean : ∀ r, ∫ θ in (0 : ℝ)..π, F1 r θ * (Real.sin θ : ℂ) = 0)
    (h0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Set.Ioo (0 : ℝ) π, ‖F1 r θ‖ ≤ M * r)
    (hsupp : ∀ r ≥ R0, ∀ θ, F1 r θ = 0)
    (hsupp_r : ∀ r ≥ R0, ∀ θ, F1_r r θ = 0)
    (hsupp_θ : ∀ r ≥ R0, ∀ θ, F1_θ r θ = 0) :
    0 ≤ ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π,
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ) := by
  have hpi := Real.pi_pos
  -- Step 1: at each r, replace (1/2) * ‖F1_θ‖^2 by ‖F1‖^2 via theta_legendre_poincare
  have hstep1 : (∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π,
      ((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ) ≤
      ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ) := by
    have hcontA : Continuous (fun p : ℝ × ℝ =>
        ((1 / 2 : ℝ) * p.1 ^ 2 * ‖F1_r p.1 p.2‖ ^ 2 + (1 - p.1 + p.1 ^ 2 / 8) * ‖F1 p.1 p.2‖ ^ 2) * Real.sin p.2) := by
      have h1 : Continuous (fun p : ℝ × ℝ => ‖F1_r p.1 p.2‖ ^ 2) := (hF1_r.norm.pow 2)
      have h2 : Continuous (fun p : ℝ × ℝ => ‖F1 p.1 p.2‖ ^ 2) := (hF1.norm.pow 2)
      fun_prop
    have hcontB : Continuous (fun p : ℝ × ℝ =>
        (((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F1_r p.1 p.2‖ ^ 2 + ‖F1_θ p.1 p.2‖ ^ 2) - p.1 * ‖F1 p.1 p.2‖ ^ 2 +
          (1 / 8 : ℝ) * p.1 ^ 2 * ‖F1 p.1 p.2‖ ^ 2) * Real.sin p.2)) := by
      have h1 : Continuous (fun p : ℝ × ℝ => ‖F1_r p.1 p.2‖ ^ 2) := (hF1_r.norm.pow 2)
      have h2 : Continuous (fun p : ℝ × ℝ => ‖F1 p.1 p.2‖ ^ 2) := (hF1.norm.pow 2)
      have h3 : Continuous (fun p : ℝ × ℝ => ‖F1_θ p.1 p.2‖ ^ 2) := (hF1_θ.norm.pow 2)
      fun_prop
    have hA_int : IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..π,
        ((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ) volume 0 R0 := by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := π)
        (G := fun r θ => ((((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp hcontA)
      have hCr : Continuous (fun r => ∫ θ in (0 : ℝ)..π,
          ((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ) := by
        convert Complex.continuous_re.comp hC using 1
        ext r; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      exact hCr.intervalIntegrable 0 R0
    have hB_int : IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) volume 0 R0 := by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := π)
        (G := fun r θ => (((((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ : ℝ) : ℂ)))
        (Complex.continuous_ofReal.comp hcontB)
      have hCr : Continuous (fun r => ∫ θ in (0 : ℝ)..π,
          (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) := by
        convert Complex.continuous_re.comp hC using 1
        ext r; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      exact hCr.intervalIntegrable 0 R0
    refine intervalIntegral.integral_mono_on hR0.le hA_int hB_int fun r _ => ?_
    have hleg := theta_legendre_poincare (g := fun θ => F1 r θ) (g' := fun θ => F1_θ r θ)
      (hF1.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun θ _ => hd_θ r θ)
      (hF1_θ.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hmean r)
    have hiA : IntervalIntegrable (fun θ =>
        ((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ) volume 0 π :=
      (hcontA.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 π
    have hiB : IntervalIntegrable (fun θ =>
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) volume 0 π :=
      (hcontB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 π
    have hdiff : (∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) -
        (∫ θ in (0 : ℝ)..π,
          ((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ) =
        (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..π, ‖F1_θ r θ‖ ^ 2 * Real.sin θ) -
        (∫ θ in (0 : ℝ)..π, ‖F1 r θ‖ ^ 2 * Real.sin θ) := by
      rw [← intervalIntegral.integral_sub hiB hiA]
      have hi1 : IntervalIntegrable (fun θ => ‖F1_θ r θ‖ ^ 2 * Real.sin θ) volume 0 π :=
        (((hF1_θ.comp (continuous_const.prodMk continuous_id)).norm.pow 2).mul Real.continuous_sin).intervalIntegrable 0 π
      have hi2 : IntervalIntegrable (fun θ => ‖F1 r θ‖ ^ 2 * Real.sin θ) volume 0 π :=
        (((hF1.comp (continuous_const.prodMk continuous_id)).norm.pow 2).mul Real.continuous_sin).intervalIntegrable 0 π
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hi1.const_mul _) hi2]
      refine intervalIntegral.integral_congr fun θ _ => ?_; ring
    linarith
  -- Step 2: swap (r, θ) and apply radial_l1_psi at each θ ∈ (0, π)
  have hcontA : Continuous (fun p : ℝ × ℝ =>
      ((1 / 2 : ℝ) * p.1 ^ 2 * ‖F1_r p.1 p.2‖ ^ 2 + (1 - p.1 + p.1 ^ 2 / 8) * ‖F1 p.1 p.2‖ ^ 2) * Real.sin p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ => ‖F1_r p.1 p.2‖ ^ 2) := (hF1_r.norm.pow 2)
    have h2 : Continuous (fun p : ℝ × ℝ => ‖F1 p.1 p.2‖ ^ 2) := (hF1.norm.pow 2)
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hcontA.continuousOn (s := Set.Icc (0 : ℝ) R0 ×ˢ Set.Icc (0 : ℝ) π))
  have hswap := swap_intervalIntegral_of_bounded
    (H := fun r θ => ((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ)
    hR0 hpi hcontA.continuousOn
    (fun r hr θ hθ => by
      have := hB (r, θ) ⟨⟨hr.1.le, hr.2.le⟩, ⟨hθ.1.le, hθ.2.le⟩⟩
      simpa only [Real.norm_eq_abs] using this)
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..π, ∫ r in (0 : ℝ)..R0,
      ((1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2) * Real.sin θ := by
    refine intervalIntegral.integral_nonneg hpi.le fun θ hθ => ?_
    rw [intervalIntegral.integral_mul_const]
    by_cases hθ0 : θ = 0 ∨ θ = π
    · rcases hθ0 with rfl | rfl <;> simp
    · refine mul_nonneg ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
      have hθ_oo : θ ∈ Set.Ioo (0 : ℝ) π := ⟨lt_of_le_of_ne hθ.1 (fun h => hθ0 (Or.inl h.symm)),
        lt_of_le_of_ne hθ.2 (fun h => hθ0 (Or.inr h))⟩
      have hr_ge := radial_l1_psi (ψ := fun r => F1 r θ) (ψ' := fun r => F1_r r θ) hR0
        (hF1.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun r _ => hd_r r θ)
        (hF1_r.comp (continuous_id.prodMk continuous_const)).continuousOn
        hM (fun r hr => h0 r hr θ hθ_oo) (fun r hr => hsupp r hr θ)
      have heq := integral_Ioi_eq_interval_of_supp hR0
        (h := fun r => (1 / 2 : ℝ) * r ^ 2 * ‖F1_r r θ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F1 r θ‖ ^ 2)
        (by
          have c1 : Continuous (fun r => ‖F1_r r θ‖ ^ 2) := (hF1_r.comp (continuous_id.prodMk continuous_const)).norm.pow 2
          have c2 : Continuous (fun r => ‖F1 r θ‖ ^ 2) := (hF1.comp (continuous_id.prodMk continuous_const)).norm.pow 2
          exact (by fun_prop : Continuous _).continuousOn)
        (fun r hr => by simp [hsupp r hr θ, hsupp_r r hr θ])
      linarith
  linarith

-- Piece 2 nonnegativity (mean-zero in φ)
set_option maxHeartbeats 800000 in
private lemma sph_piece2_nonneg {F2 F2_r F2_θ F2_φ : ℝ → ℝ → ℝ → ℂ} {R0 L : ℝ}
    (hR0 : 0 < R0) (hL : 0 ≤ L)
    (hF2 : Continuous (fun p : ℝ × (ℝ × ℝ) => F2 p.1 p.2.1 p.2.2))
    (hF2_r : Continuous (fun p : ℝ × (ℝ × ℝ) => F2_r p.1 p.2.1 p.2.2))
    (hF2_θ : Continuous (fun p : ℝ × (ℝ × ℝ) => F2_θ p.1 p.2.1 p.2.2))
    (hF2_φ : Continuous (fun p : ℝ × (ℝ × ℝ) => F2_φ p.1 p.2.1 p.2.2))
    (hd_r : ∀ r θ φ, HasDerivAt (fun t => F2 t θ φ) (F2_r r θ φ) r)
    (hd_θ : ∀ r θ φ, HasDerivAt (fun t => F2 r t φ) (F2_θ r θ φ) θ)
    (hd_φ : ∀ r θ φ, HasDerivAt (fun t => F2 r θ t) (F2_φ r θ φ) φ)
    (hper : ∀ r θ, F2 r θ (2 * π) = F2 r θ 0)
    (hmean : ∀ r θ, ∫ φ in (0 : ℝ)..(2 * π), F2 r θ φ = 0)
    (hb_F2 : ∀ r ≥ 0, ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ, ‖F2 r θ φ‖ ≤ 2 * L * r * Real.sin θ)
    (hb_F2φ : ∀ r ≥ 0, ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ, ‖F2_φ r θ φ‖ ≤ L * r * Real.sin θ)
    (hsupp : ∀ r ≥ R0, ∀ θ φ, F2 r θ φ = 0)
    (hsupp_r : ∀ r ≥ R0, ∀ θ φ, F2_r r θ φ = 0)
    (hsupp_θ : ∀ r ≥ R0, ∀ θ φ, F2_θ r θ φ = 0)
    (hsupp_φ : ∀ r ≥ R0, ∀ θ φ, F2_φ r θ φ = 0) :
    0 ≤ ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
        (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ)) := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  -- At each r ∈ (0, R0), Wirtinger + theta_l1_ineq gives the lower bound with + ‖F2‖^2 * sin θ!
  have hslice : ∀ r ∈ Set.Ioo (0 : ℝ) R0,
      (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) ≤
      (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
          (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) := by
    intro r hr
    -- 1. Wirtinger in φ for each θ ∈ (0, π), then integrate over θ ∈ (0, π)
    have hwirt : ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 / Real.sin θ ≤
        ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ := by
      have hi_l : IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 / Real.sin θ) volume 0 π := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le]
        have hcont : ContinuousOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 π) := by
          have h1 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2) := by
            have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
              (G := fun θ φ => ((‖F2 r θ φ‖ ^ 2 : ℝ) : ℂ))
              (Complex.continuous_ofReal.comp ((hF2.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
            convert Complex.continuous_re.comp hC using 1
            ext θ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
          have h2 : ContinuousOn (fun θ => (∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2) / Real.sin θ) (Set.Ioo 0 π) :=
            h1.continuousOn.div Real.continuous_sin.continuousOn (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')
          exact h2.congr fun θ _ => intervalIntegral.integral_div _ _
        refine (integrableOn_const (C := (2 * π) * (2 * L * r) ^ 2) measure_Ioo_lt_top.ne).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg h2pi.le fun φ _ => by positivity)]
        have hle : ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 / Real.sin θ ≤
            ∫ _ in (0 : ℝ)..(2 * π), (2 * L * r) ^ 2 := by
          refine intervalIntegral.integral_mono_on h2pi.le
            ((((hF2.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2).div_const _).intervalIntegrable 0 (2 * π))
            intervalIntegrable_const fun φ _ => ?_
          have hb := hb_F2 r hr.1.le θ hθ φ
          have h1 : ‖F2 r θ φ‖ ^ 2 ≤ (2 * L * r) ^ 2 * Real.sin θ ^ 2 := by
            calc ‖F2 r θ φ‖ ^ 2 ≤ (2 * L * r * Real.sin θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
              _ = (2 * L * r) ^ 2 * Real.sin θ ^ 2 := by ring
          have h2 : ‖F2 r θ φ‖ ^ 2 / Real.sin θ ≤ (2 * L * r) ^ 2 * Real.sin θ := by rw [div_le_iff₀ hsp]; linarith
          exact h2.trans (mul_le_of_le_one_right (sq_nonneg _) (Real.sin_le_one θ))
        simpa using hle
      have hi_r : IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) volume 0 π := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le]
        have hcont : ContinuousOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 π) := by
          have h1 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2) := by
            have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
              (G := fun θ φ => ((‖F2_φ r θ φ‖ ^ 2 : ℝ) : ℂ))
              (Complex.continuous_ofReal.comp ((hF2_φ.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
            convert Complex.continuous_re.comp hC using 1
            ext θ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
          exact (h1.continuousOn.div Real.continuous_sin.continuousOn
            (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')).congr fun θ _ => intervalIntegral.integral_div _ _
        refine (integrableOn_const (C := (2 * π) * (L * r) ^ 2) measure_Ioo_lt_top.ne).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg h2pi.le fun φ _ => by positivity)]
        have hle : ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ ≤
            ∫ _ in (0 : ℝ)..(2 * π), (L * r) ^ 2 := by
          refine intervalIntegral.integral_mono_on h2pi.le
            ((((hF2_φ.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2).div_const _).intervalIntegrable 0 (2 * π))
            intervalIntegrable_const fun φ _ => ?_
          have hb := hb_F2φ r hr.1.le θ hθ φ
          have h1 : ‖F2_φ r θ φ‖ ^ 2 ≤ (L * r) ^ 2 * Real.sin θ ^ 2 := by
            calc ‖F2_φ r θ φ‖ ^ 2 ≤ (L * r * Real.sin θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
              _ = (L * r) ^ 2 * Real.sin θ ^ 2 := by ring
          have h2 : ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ ≤ (L * r) ^ 2 * Real.sin θ := by rw [div_le_iff₀ hsp]; linarith
          exact h2.trans (mul_le_of_le_one_right (sq_nonneg _) (Real.sin_le_one θ))
        simpa using hle
      rw [intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le hpi.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le).mp hi_l)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le).mp hi_r) measurableSet_Ioo fun θ hθ => ?_
      rw [intervalIntegral.integral_div, intervalIntegral.integral_div]
      refine div_le_div_of_nonneg_right ?_ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
      exact wirtinger_2pi (fun φ _ => hd_φ r θ φ)
        (hF2_φ.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
        (hper r θ) (hmean r θ)
    -- 2. Swap (θ, φ) and apply theta_l1_ineq for each φ ∈ (0, 2π)
    have hsw1 : ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 * Real.sin θ =
        ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, ‖F2 r θ φ‖ ^ 2 * Real.sin θ := by
      have hc : Continuous (fun p : ℝ × ℝ => ‖F2 r p.1 p.2‖ ^ 2 * Real.sin p.1) :=
        ((hF2.comp (continuous_const.prodMk continuous_id)).norm.pow 2).mul (Real.continuous_sin.comp continuous_fst)
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (hc.continuousOn (s := Set.Icc (0 : ℝ) π ×ˢ Set.Icc (0 : ℝ) (2 * π)))
      exact swap_intervalIntegral_of_bounded hpi h2pi hc.continuousOn fun θ hθ φ hφ => by
        simpa [Real.norm_eq_abs] using hB (θ, φ) ⟨⟨hθ.1.le, hθ.2.le⟩, ⟨hφ.1.le, hφ.2.le⟩⟩
    have hsw2 : ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ =
        ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ := by
      have hc : Continuous (fun p : ℝ × ℝ => ‖F2_θ r p.1 p.2‖ ^ 2 * Real.sin p.1) :=
        ((hF2_θ.comp (continuous_const.prodMk continuous_id)).norm.pow 2).mul (Real.continuous_sin.comp continuous_fst)
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (hc.continuousOn (s := Set.Icc (0 : ℝ) π ×ˢ Set.Icc (0 : ℝ) (2 * π)))
      exact swap_intervalIntegral_of_bounded hpi h2pi hc.continuousOn fun θ hθ φ hφ => by
        simpa [Real.norm_eq_abs] using hB (θ, φ) ⟨⟨hθ.1.le, hθ.2.le⟩, ⟨hφ.1.le, hφ.2.le⟩⟩
    have hsw3 : ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 / Real.sin θ =
        ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, ‖F2 r θ φ‖ ^ 2 / Real.sin θ := by
      have hc : ContinuousOn (fun p : ℝ × ℝ => ‖F2 r p.1 p.2‖ ^ 2 / Real.sin p.1)
          (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)) :=
        ((hF2.comp (continuous_const.prodMk continuous_id)).norm.pow 2).continuousOn.div
          (Real.continuous_sin.comp continuous_fst).continuousOn
          (fun p hp => (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne')
      exact swap_intervalIntegral_of_bounded (M := (2 * L * r) ^ 2) hpi h2pi hc fun θ hθ φ _ => by
        have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        rw [abs_of_nonneg (by positivity)]
        have h1 : ‖F2 r θ φ‖ ^ 2 ≤ (2 * L * r) ^ 2 * Real.sin θ ^ 2 := by
          calc ‖F2 r θ φ‖ ^ 2 ≤ (2 * L * r * Real.sin θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb_F2 r hr.1.le θ hθ φ) 2
            _ = (2 * L * r) ^ 2 * Real.sin θ ^ 2 := by ring
        have h2 : ‖F2 r θ φ‖ ^ 2 / Real.sin θ ≤ (2 * L * r) ^ 2 * Real.sin θ := by rw [div_le_iff₀ hsp]; linarith
        exact h2.trans (mul_le_of_le_one_right (sq_nonneg _) (Real.sin_le_one θ))
    have hth_int : 2 * (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, ‖F2 r θ φ‖ ^ 2 * Real.sin θ) ≤
        (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) +
        (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, ‖F2 r θ φ‖ ^ 2 / Real.sin θ) := by
      have hi1 : IntervalIntegrable (fun φ => ∫ θ in (0 : ℝ)..π, ‖F2 r θ φ‖ ^ 2 * Real.sin θ) volume 0 (2 * π) := by
        have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := π)
          (G := fun φ θ => ((‖F2 r θ φ‖ ^ 2 * Real.sin θ : ℝ) : ℂ))
          (Complex.continuous_ofReal.comp
            (((hF2.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))).norm.pow 2).mul
              (Real.continuous_sin.comp continuous_snd)))
        have hCr : Continuous (fun φ => ∫ θ in (0 : ℝ)..π, ‖F2 r θ φ‖ ^ 2 * Real.sin θ) := by
          convert Complex.continuous_re.comp hC using 1
          ext φ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
        exact hCr.intervalIntegrable 0 (2 * π)
      have hi2 : IntervalIntegrable (fun φ => ∫ θ in (0 : ℝ)..π, ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) volume 0 (2 * π) := by
        have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := π)
          (G := fun φ θ => ((‖F2_θ r θ φ‖ ^ 2 * Real.sin θ : ℝ) : ℂ))
          (Complex.continuous_ofReal.comp
            (((hF2_θ.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))).norm.pow 2).mul
              (Real.continuous_sin.comp continuous_snd)))
        have hCr : Continuous (fun φ => ∫ θ in (0 : ℝ)..π, ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) := by
          convert Complex.continuous_re.comp hC using 1
          ext φ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
        exact hCr.intervalIntegrable 0 (2 * π)
      have hi3 : IntervalIntegrable (fun φ => ∫ θ in (0 : ℝ)..π, ‖F2 r θ φ‖ ^ 2 / Real.sin θ) volume 0 (2 * π) := by
        have hdom : Integrable (fun p : ℝ × ℝ => ‖F2 r p.1 p.2‖ ^ 2 / Real.sin p.1)
            ((volume.restrict (Set.Ioo (0 : ℝ) π)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π)))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          have hfin : volume (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)) < ⊤ := by
            rw [Measure.volume_eq_prod, Measure.prod_prod]
            exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
          have hc : ContinuousOn (fun p : ℝ × ℝ => ‖F2 r p.1 p.2‖ ^ 2 / Real.sin p.1)
              (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)) :=
            ((hF2.comp (continuous_const.prodMk continuous_id)).norm.pow 2).continuousOn.div
              (Real.continuous_sin.comp continuous_fst).continuousOn
              (fun p hp => (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne')
          refine (integrableOn_const hfin.ne (C := (2 * L * r) ^ 2)).mono'
            (hc.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
          have hsp := Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 : ‖F2 r p.1 p.2‖ ^ 2 ≤ (2 * L * r) ^ 2 * Real.sin p.1 ^ 2 := by
            calc ‖F2 r p.1 p.2‖ ^ 2 ≤ (2 * L * r * Real.sin p.1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb_F2 r hr.1.le p.1 hp.1 p.2) 2
              _ = (2 * L * r) ^ 2 * Real.sin p.1 ^ 2 := by ring
          have h2 : ‖F2 r p.1 p.2‖ ^ 2 / Real.sin p.1 ≤ (2 * L * r) ^ 2 * Real.sin p.1 := by rw [div_le_iff₀ hsp]; linarith
          exact h2.trans (mul_le_of_le_one_right (sq_nonneg _) (Real.sin_le_one p.1))
        have hint_phi := hdom.integral_prod_right
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h2pi.le]
        refine hint_phi.congr (Eventually.of_forall fun φ => ?_)
        dsimp only
        rw [intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi2 hi3]
      refine intervalIntegral.integral_mono_on h2pi.le (hi1.const_mul 2) (hi2.add hi3) fun φ _ => ?_
      have hrp := hr.1
      exact theta_l1_ineq
        (hF2.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn
        (fun θ _ => hd_θ r θ φ)
        (hF2_θ.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn
        (by positivity) (fun θ hθ => hb_F2 r hr.1.le θ hθ φ)
    -- Combine hwirt + hth_int + hsw1/2/3 with the remaining r-terms
    have hcomb : ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 * Real.sin θ ≤
        (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) +
        (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) := by
      linarith [hwirt, hth_int, hsw1, hsw2, hsw3]
    -- Expand both outer integrals linearly
    have heq_sub : ∀ (θ : ℝ), θ ∈ Set.Ioo (0 : ℝ) π →
        (∫ φ in (0 : ℝ)..(2 * π),
          (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
            (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
            (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) -
        (∫ φ in (0 : ℝ)..(2 * π),
          ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) =
        (1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..(2 * π), ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) +
        (1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) -
        (∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 * Real.sin θ) := by
      intro θ _
      have cF2 : Continuous (fun φ => ‖F2 r θ φ‖ ^ 2) := (hF2.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2
      have cF2r : Continuous (fun φ => ‖F2_r r θ φ‖ ^ 2) := (hF2_r.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2
      have cF2θ : Continuous (fun φ => ‖F2_θ r θ φ‖ ^ 2) := (hF2_θ.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2
      have cF2φ : Continuous (fun φ => ‖F2_φ r θ φ‖ ^ 2) := (hF2_φ.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2
      have iA : IntervalIntegrable (fun φ => (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
            (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ + (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) volume 0 (2 * π) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
      have iB : IntervalIntegrable (fun φ => ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) volume 0 (2 * π) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
      have i1 : IntervalIntegrable (fun φ => ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) volume 0 (2 * π) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
      have i2 : IntervalIntegrable (fun φ => ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) volume 0 (2 * π) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
      have i3 : IntervalIntegrable (fun φ => ‖F2 r θ φ‖ ^ 2 * Real.sin θ) volume 0 (2 * π) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
      rw [← intervalIntegral.integral_sub iA iB, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
          ← intervalIntegral.integral_sub ((i1.const_mul _).add (i2.const_mul _)) i3]
      refine intervalIntegral.integral_congr fun φ _ => ?_; ring
    -- Integrate heq_sub over θ ∈ Ioo 0 π
    have hint_diff : ∀ (u : ℝ → ℝ), ContinuousOn u (Set.Ioo 0 π) → (∃ C, ∀ θ ∈ Set.Ioo (0 : ℝ) π, |u θ| ≤ C) →
        IntegrableOn u (Set.Ioo 0 π) := fun u hc ⟨C, hC⟩ =>
      (integrableOn_const (C := C) measure_Ioo_lt_top.ne).mono' (hc.aestronglyMeasurable measurableSet_Ioo)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ; simpa [Real.norm_eq_abs] using hC θ hθ)
    have hcont_I : ∀ (G : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => G p.1 p.2) →
        Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * π), G θ φ) := fun G hG => by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
        (G := fun θ φ => ((G θ φ : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hG)
      convert Complex.continuous_re.comp hC using 1
      ext θ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    have hI_F2 : IntegrableOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 * Real.sin θ) (Set.Ioo 0 π) :=
      ((hcont_I (fun θ φ => ‖F2 r θ φ‖ ^ 2 * Real.sin θ)
        (((hF2.comp (continuous_const.prodMk continuous_id)).norm.pow 2).mul
          (Real.continuous_sin.comp continuous_fst))).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hI_F2θ : IntegrableOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) (Set.Ioo 0 π) :=
      ((hcont_I (fun θ φ => ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ)
        (((hF2_θ.comp (continuous_const.prodMk continuous_id)).norm.pow 2).mul
          (Real.continuous_sin.comp continuous_fst))).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hI_F2φ : IntegrableOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 π) := by
      have hc : ContinuousOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 π) :=
        ((hcont_I (fun θ φ => ‖F2_φ r θ φ‖ ^ 2)
          ((hF2_φ.comp (continuous_const.prodMk continuous_id)).norm.pow 2)).continuousOn.div
          Real.continuous_sin.continuousOn (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')).congr
          fun θ _ => intervalIntegral.integral_div _ _
      refine hint_diff _ hc ⟨(2 * π) * (L * r) ^ 2, fun θ hθ => ?_⟩
      have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg h2pi.le fun φ _ => by positivity)]
      have hle : ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ ≤ ∫ _ in (0 : ℝ)..(2 * π), (L * r) ^ 2 := by
        refine intervalIntegral.integral_mono_on h2pi.le
          ((((hF2_φ.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2).div_const _).intervalIntegrable 0 (2 * π))
          intervalIntegrable_const fun φ _ => ?_
        have h1 : ‖F2_φ r θ φ‖ ^ 2 ≤ (L * r) ^ 2 * Real.sin θ ^ 2 := by
          calc ‖F2_φ r θ φ‖ ^ 2 ≤ (L * r * Real.sin θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb_F2φ r hr.1.le θ hθ φ) 2
            _ = (L * r) ^ 2 * Real.sin θ ^ 2 := by ring
        have h2 : ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ ≤ (L * r) ^ 2 * Real.sin θ := by rw [div_le_iff₀ hsp]; linarith
        exact h2.trans (mul_le_of_le_one_right (sq_nonneg _) (Real.sin_le_one θ))
      simpa using hle
    have hI_LHS : IntegrableOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π),
        ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) (Set.Ioo 0 π) := by
      have c1 : Continuous (fun p : ℝ × ℝ => ‖F2_r r p.1 p.2‖ ^ 2) := (hF2_r.comp (continuous_const.prodMk continuous_id)).norm.pow 2
      have c2 : Continuous (fun p : ℝ × ℝ => ‖F2 r p.1 p.2‖ ^ 2) := (hF2.comp (continuous_const.prodMk continuous_id)).norm.pow 2
      exact ((hcont_I _ (by fun_prop : Continuous _)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hI_RHS : IntegrableOn (fun θ => ∫ φ in (0 : ℝ)..(2 * π),
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
          (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) (Set.Ioo 0 π) := by
      have heq_f : ∀ θ ∈ Set.Ioo (0 : ℝ) π,
          (∫ φ in (0 : ℝ)..(2 * π),
            (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
              (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
              (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) =
          (∫ φ in (0 : ℝ)..(2 * π),
            ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) +
          ((1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..(2 * π), ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) +
           (1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) -
           (∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 * Real.sin θ)) := fun θ hθ => by linarith [heq_sub θ hθ]
      exact (hI_LHS.add (((hI_F2θ.const_mul _).add (hI_F2φ.const_mul _)).sub hI_F2)).congr_fun
        (fun θ hθ => (heq_f θ hθ).symm) measurableSet_Ioo
    have hint_eq : (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in (0 : ℝ)..(2 * π),
          (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
            (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
            (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) -
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in (0 : ℝ)..(2 * π),
          ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) =
        (1 / 2 : ℝ) * (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) +
        (1 / 2 : ℝ) * (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) -
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in (0 : ℝ)..(2 * π), ‖F2 r θ φ‖ ^ 2 * Real.sin θ) := by
      rw [← integral_sub hI_RHS hI_LHS, setIntegral_congr_fun measurableSet_Ioo heq_sub]
      have hsub1 := integral_sub ((hI_F2θ.const_mul (1 / 2 : ℝ)).add (hI_F2φ.const_mul (1 / 2 : ℝ))) hI_F2
      have hadd1 := integral_add (hI_F2θ.const_mul (1 / 2 : ℝ)) (hI_F2φ.const_mul (1 / 2 : ℝ))
      change ∫ x in Set.Ioo (0 : ℝ) π,
        (((fun θ => (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..(2 * π), ‖F2_θ r θ φ‖ ^ 2 * Real.sin θ) +
          (fun θ => (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ)) x -
          (∫ φ in (0 : ℝ)..(2 * π), ‖F2 r x φ‖ ^ 2 * Real.sin x)) = _
      rw [hsub1]
      simp only [Pi.add_apply]
      rw [hadd1, integral_const_mul, integral_const_mul]
    simp_rw [intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo] at hcomb ⊢
    linarith [hint_eq, hcomb]
  -- Integrate hslice over r ∈ (0, R0)
  have hcont_G : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      ((1 / 2 : ℝ) * p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 +
       (1 - p.1 + p.1 ^ 2 / 8) * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1) := by
    have c1 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2) := hF2_r.norm.pow 2
    have c2 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) := hF2.norm.pow 2
    fun_prop
  have hstep1 : (∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) ≤
      ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
          (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ)) := by
    rw [intervalIntegral.integral_of_le hR0.le, intervalIntegral.integral_of_le hR0.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hI1 : IntegrableOn (fun r => ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) (Set.Ioo 0 R0) := by
      have h1 : Continuous (fun p : ℝ × ℝ => ∫ φ in (0 : ℝ)..(2 * π),
          ((1 / 2 : ℝ) * p.1 ^ 2 * ‖F2_r p.1 p.2 φ‖ ^ 2 + (1 - p.1 + p.1 ^ 2 / 8) * ‖F2 p.1 p.2 φ‖ ^ 2) * Real.sin p.2) :=
        continuous_intervalIntegral_prod_real
          (G := fun r θ φ => ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ)
          hcont_G
      have h2 : Continuous (fun r => ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
          ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ) := by
        have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := π)
          (G := fun r θ => ((∫ φ in (0 : ℝ)..(2 * π),
            ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ : ℝ) : ℂ))
          (Complex.continuous_ofReal.comp h1)
        convert Complex.continuous_re.comp hC using 1
        ext r; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      exact (h2.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hI2 : IntegrableOn (fun r => ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
          (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) (Set.Ioo 0 R0) := by
      -- Bounded measurable function on (0, R0)
      have htri : Integrable (fun p : ℝ × (ℝ × ℝ) =>
          (((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 + ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) -
            p.1 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2 + (1 / 8 : ℝ) * p.1 ^ 2 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1 +
            (1 / 2 : ℝ) * (‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1)))
          ((volume.restrict (Set.Ioo (0 : ℝ) R0)).prod
            ((volume.restrict (Set.Ioo (0 : ℝ) π)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π))))) := by
        rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
        have hfin : volume (Set.Ioo (0 : ℝ) R0 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) < ⊤ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioo_lt_top (ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top)
        have hcA : Continuous (fun p : ℝ × (ℝ × ℝ) =>
            ((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 + ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) -
             p.1 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2 + (1 / 8 : ℝ) * p.1 ^ 2 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1) := by
          have c1 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2) := hF2_r.norm.pow 2
          have c2 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) := hF2_θ.norm.pow 2
          have c3 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) := hF2.norm.pow 2
          fun_prop
        obtain ⟨BA, hBA⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
          (hcA.continuousOn (s := Set.Icc (0 : ℝ) R0 ×ˢ (Set.Icc (0 : ℝ) π ×ˢ Set.Icc (0 : ℝ) (2 * π))))
        have hcAll : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
            (((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 + ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) -
              p.1 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2 + (1 / 8 : ℝ) * p.1 ^ 2 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1 +
              (1 / 2 : ℝ) * (‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1)))
            (Set.Ioo (0 : ℝ) R0 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) :=
          hcA.continuousOn.add (continuousOn_const.mul ((hF2_φ.norm.pow 2).continuousOn.div
            (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn
            (fun p hp => (Real.sin_pos_of_pos_of_lt_pi hp.2.1.1 hp.2.1.2).ne')))
        refine (integrableOn_const hfin.ne (C := max BA 0 + (1 / 2 : ℝ) * (L * R0) ^ 2)).mono'
          (hcAll.aestronglyMeasurable (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))] with p hp
        have hsp := Real.sin_pos_of_pos_of_lt_pi hp.2.1.1 hp.2.1.2
        have hA : ‖((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 + ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) -
            p.1 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2 + (1 / 8 : ℝ) * p.1 ^ 2 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1‖ ≤ max BA 0 :=
          (hBA p ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨⟨hp.2.1.1.le, hp.2.1.2.le⟩, ⟨hp.2.2.1.le, hp.2.2.2.le⟩⟩⟩).trans (le_max_left _ _)
        have hB : ‖(1 / 2 : ℝ) * (‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1)‖ ≤ (1 / 2 : ℝ) * (L * R0) ^ 2 := by
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 : ‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 ≤ (L * p.1) ^ 2 * Real.sin p.2.1 ^ 2 := by
            calc ‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 ≤ (L * p.1 * Real.sin p.2.1) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (hb_F2φ p.1 hp.1.1.le p.2.1 hp.2.1 p.2.2) 2
              _ = (L * p.1) ^ 2 * Real.sin p.2.1 ^ 2 := by ring
          have h2 : ‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1 ≤ (L * p.1) ^ 2 * Real.sin p.2.1 := by
            rw [div_le_iff₀ hsp]; linarith
          have h3 : (L * p.1) ^ 2 * Real.sin p.2.1 ≤ (L * R0) ^ 2 := by
            have hLp : 0 ≤ L * p.1 := mul_nonneg hL hp.1.1.le
            have hleR : L * p.1 ≤ L * R0 := mul_le_mul_of_nonneg_left hp.1.2.le hL
            calc (L * p.1) ^ 2 * Real.sin p.2.1 ≤ (L * p.1) ^ 2 * 1 := by gcongr; exact Real.sin_le_one _
              _ = (L * p.1) ^ 2 := mul_one _
              _ ≤ (L * R0) ^ 2 := pow_le_pow_left₀ hLp hleR 2
          linarith
        exact (norm_add_le _ _).trans (add_le_add hA hB)
      have hint_r := htri.integral_prod_left
      refine hint_r.congr ?_
      filter_upwards [htri.prod_right_ae] with r hr
      rw [integral_prod _ hr]
      simp_rw [intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le h2pi.le,
        integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on hI1 hI2 measurableSet_Ioo hslice
  -- Step 2: Swap r inside (θ, φ) on the LHS and apply radial_l1_psi for each (θ, φ)!
  have hL_nn : 0 ≤ ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ := by
    -- Swap (r, θ) then (r, φ)
    have hcont_rθ : Continuous (fun p : ℝ × ℝ => ∫ φ in (0 : ℝ)..(2 * π),
        ((1 / 2 : ℝ) * p.1 ^ 2 * ‖F2_r p.1 p.2 φ‖ ^ 2 + (1 - p.1 + p.1 ^ 2 / 8) * ‖F2 p.1 p.2 φ‖ ^ 2) * Real.sin p.2) :=
      continuous_intervalIntegral_prod_real
        (G := fun r θ φ => ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ)
        hcont_G
    obtain ⟨B1, hB1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hcont_rθ.continuousOn (s := Set.Icc (0 : ℝ) R0 ×ˢ Set.Icc (0 : ℝ) π))
    have hsw_rθ := swap_intervalIntegral_of_bounded
      (H := fun r θ => ∫ φ in (0 : ℝ)..(2 * π),
        ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ)
      hR0 hpi hcont_rθ.continuousOn fun r hr θ hθ => by
        simpa only [Real.norm_eq_abs] using hB1 (r, θ) ⟨⟨hr.1.le, hr.2.le⟩, ⟨hθ.1.le, hθ.2.le⟩⟩
    rw [hsw_rθ]
    refine intervalIntegral.integral_nonneg hpi.le fun θ hθ => ?_
    by_cases hθ0 : θ = 0 ∨ θ = π
    · rcases hθ0 with rfl | rfl <;> simp
    · have hθ_oo : θ ∈ Set.Ioo (0 : ℝ) π := ⟨lt_of_le_of_ne hθ.1 (fun h => hθ0 (Or.inl h.symm)),
        lt_of_le_of_ne hθ.2 (fun h => hθ0 (Or.inr h))⟩
      have hcont_rφ : Continuous (fun p : ℝ × ℝ =>
          ((1 / 2 : ℝ) * p.1 ^ 2 * ‖F2_r p.1 θ p.2‖ ^ 2 + (1 - p.1 + p.1 ^ 2 / 8) * ‖F2 p.1 θ p.2‖ ^ 2) * Real.sin θ) :=
        hcont_G.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      obtain ⟨B2, hB2⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (hcont_rφ.continuousOn (s := Set.Icc (0 : ℝ) R0 ×ˢ Set.Icc (0 : ℝ) (2 * π)))
      have hsw_rφ := swap_intervalIntegral_of_bounded
        (H := fun r φ => ((1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2) * Real.sin θ)
        hR0 h2pi hcont_rφ.continuousOn fun r hr φ hφ => by
          simpa only [Real.norm_eq_abs] using hB2 (r, φ) ⟨⟨hr.1.le, hr.2.le⟩, ⟨hφ.1.le, hφ.2.le⟩⟩
      rw [hsw_rφ]
      refine intervalIntegral.integral_nonneg h2pi.le fun φ _ => ?_
      rw [intervalIntegral.integral_mul_const]
      refine mul_nonneg ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
      have hr_ge := radial_l1_psi (ψ := fun r => F2 r θ φ) (ψ' := fun r => F2_r r θ φ) hR0
        (hF2.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
        (fun r _ => hd_r r θ φ)
        (hF2_r.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
        (by positivity : 0 ≤ 2 * L)
        (fun r hr => (hb_F2 r hr.1.le θ hθ_oo φ).trans
          (mul_le_of_le_one_right (mul_nonneg (by positivity) hr.1.le) (Real.sin_le_one θ)))
        (fun r hr => hsupp r hr θ φ)
      have heq := integral_Ioi_eq_interval_of_supp hR0
        (h := fun r => (1 / 2 : ℝ) * r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + (1 - r + r ^ 2 / 8) * ‖F2 r θ φ‖ ^ 2)
        (by
          have c1 : Continuous (fun r => ‖F2_r r θ φ‖ ^ 2) :=
            (hF2_r.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).norm.pow 2
          have c2 : Continuous (fun r => ‖F2 r θ φ‖ ^ 2) :=
            (hF2.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).norm.pow 2
          exact (by fun_prop : Continuous _).continuousOn)
        (fun r hr => by simp [hsupp r hr θ φ, hsupp_r r hr θ φ])
      rw [← heq]
      exact hr_ge
  linarith

-- Complete Z = 1 spectral gap for C¹ compactly supported functions
set_option maxHeartbeats 800000 in
private lemma gap_smooth_compact {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) :
    0 ≤ (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) -
        (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (1 / 8 : ℝ) * (∫ x : E3, ‖f x‖ ^ 2) +
        (3 / 8 : ℝ) * ‖inner2 u1 f‖ ^ 2 := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  -- Support radius R0 and Lipschitz constant L
  obtain ⟨R, hR⟩ := (hcs.isBounded).subset_ball (0 : E3)
  set R0 := max R 1 + 1
  have hR0 : 0 < R0 := by positivity
  have hsupp_f : ∀ x : E3, R0 - 1 ≤ ‖x‖ → f x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Metric.ball (0 : E3) R := hR (subset_tsupport f (Function.mem_support.mpr hne))
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have : R ≤ max R 1 := le_max_left _ _
    linarith
  have hsupp_df : ∀ x : E3, R0 ≤ ‖x‖ → fderiv ℝ f x = 0 := by
    intro x hx
    have hloc : f =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      have hmem : Metric.ball x (1 / 2) ∈ 𝓝 x := Metric.ball_mem_nhds x (by norm_num)
      filter_upwards [hmem] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hny : R0 - 1 ≤ ‖y‖ := by
        rw [norm_sub_rev] at hy
        have := norm_sub_norm_le x y
        linarith
      exact hsupp_f y hny
    exact (hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq hloc |>.fderiv
  have hfd_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨L0, hL0⟩ := hfd_cont.bounded_above_of_compact_support (hcs.fderiv ℝ)
  set L := max L0 0
  have hL : 0 ≤ L := le_max_right _ _
  have hfd_le : ∀ x : E3, ‖fderiv ℝ f x‖ ≤ L := fun x => (hL0 x).trans (le_max_left _ _)
  have hlip : ∀ x y : E3, ‖f x - f y‖ ≤ L * ‖x - y‖ := fun x y =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf.differentiable one_ne_zero z)
      (fun z _ => hfd_le z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  -- Spherical pullback and directional derivatives
  let F : ℝ → ℝ → ℝ → ℂ := fun r θ φ => f (sphVec r θ φ)
  let Fr : ℝ → ℝ → ℝ → ℂ := fun r θ φ => fderiv ℝ f (sphVec r θ φ) (erVec θ φ)
  let Fθ : ℝ → ℝ → ℝ → ℂ := fun r θ φ => fderiv ℝ f (sphVec r θ φ) (eθVec r θ φ)
  let Fφ : ℝ → ℝ → ℝ → ℂ := fun r θ φ => fderiv ℝ f (sphVec r θ φ) (eφVec r θ φ)
  have hsph_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => sphVec p.1 p.2.1 p.2.2) := by
    let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    have hpi_c : Continuous (fun p : ℝ × (ℝ × ℝ) => fun i : Fin 3 => (sphVec p.1 p.2.1 p.2.2) i) := by
      rw [continuous_pi_iff]; intro i; fin_cases i <;> (dsimp [sphVec]; fun_prop)
    exact e.continuous.comp hpi_c
  have her_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => erVec p.2.1 p.2.2) := by
    let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    have hpi_c : Continuous (fun p : ℝ × (ℝ × ℝ) => fun i : Fin 3 => (erVec p.2.1 p.2.2) i) := by
      rw [continuous_pi_iff]; intro i; fin_cases i <;> (dsimp [erVec]; fun_prop)
    exact e.continuous.comp hpi_c
  have heθ_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => eθVec p.1 p.2.1 p.2.2) := by
    let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    have hpi_c : Continuous (fun p : ℝ × (ℝ × ℝ) => fun i : Fin 3 => (eθVec p.1 p.2.1 p.2.2) i) := by
      rw [continuous_pi_iff]; intro i; fin_cases i <;> (dsimp [eθVec]; fun_prop)
    exact e.continuous.comp hpi_c
  have heφ_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => eφVec p.1 p.2.1 p.2.2) := by
    let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    have hpi_c : Continuous (fun p : ℝ × (ℝ × ℝ) => fun i : Fin 3 => (eφVec p.1 p.2.1 p.2.2) i) := by
      rw [continuous_pi_iff]; intro i; fin_cases i <;> (dsimp [eφVec]; fun_prop)
    exact e.continuous.comp hpi_c
  have hF_c : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2) := hf.continuous.comp hsph_cont
  have hFr_c : Continuous (fun p : ℝ × (ℝ × ℝ) => Fr p.1 p.2.1 p.2.2) := (hfd_cont.comp hsph_cont).clm_apply her_cont
  have hFθ_c : Continuous (fun p : ℝ × (ℝ × ℝ) => Fθ p.1 p.2.1 p.2.2) := (hfd_cont.comp hsph_cont).clm_apply heθ_cont
  have hFφ_c : Continuous (fun p : ℝ × (ℝ × ℝ) => Fφ p.1 p.2.1 p.2.2) := (hfd_cont.comp hsph_cont).clm_apply heφ_cont
  have hF_dr : ∀ r θ φ, HasDerivAt (fun t => F t θ φ) (Fr r θ φ) r := fun r θ φ =>
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_sphVec_r r θ φ)
  have hF_dθ : ∀ r θ φ, HasDerivAt (fun t => F r t φ) (Fθ r θ φ) θ := fun r θ φ =>
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_sphVec_θ r θ φ)
  have hF_dφ : ∀ r θ φ, HasDerivAt (fun t => F r θ t) (Fφ r θ φ) φ := fun r θ φ =>
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_sphVec_φ r θ φ)
  -- Orthogonal decomposition F = F0 + F1 + F2
  let Favg : ℝ → ℝ → ℂ := fun r θ => ((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π), F r θ φ
  let Favg_r : ℝ → ℝ → ℂ := fun r θ => ((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π), Fr r θ φ
  let Favg_θ : ℝ → ℝ → ℂ := fun r θ => ((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π), Fθ r θ φ
  let F0 : ℝ → ℂ := fun r => (1 / 2 : ℝ) • ∫ θ in (0 : ℝ)..π, Favg r θ * (Real.sin θ : ℂ)
  let F0_r : ℝ → ℂ := fun r => (1 / 2 : ℝ) • ∫ θ in (0 : ℝ)..π, Favg_r r θ * (Real.sin θ : ℂ)
  let F1 : ℝ → ℝ → ℂ := fun r θ => Favg r θ - F0 r
  let F1_r : ℝ → ℝ → ℂ := fun r θ => Favg_r r θ - F0_r r
  let F1_θ : ℝ → ℝ → ℂ := fun r θ => Favg_θ r θ
  let F2 : ℝ → ℝ → ℝ → ℂ := fun r θ φ => F r θ φ - Favg r θ
  let F2_r : ℝ → ℝ → ℝ → ℂ := fun r θ φ => Fr r θ φ - Favg_r r θ
  let F2_θ : ℝ → ℝ → ℝ → ℂ := fun r θ φ => Fθ r θ φ - Favg_θ r θ
  let F2_φ : ℝ → ℝ → ℝ → ℂ := fun r θ φ => Fφ r θ φ
  -- Continuity of Favg, Favg_r, Favg_θ (via compact-box dominated continuity)
  have cont_avg : ∀ (G : ℝ → ℝ → ℝ → ℂ), Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2.1 p.2.2) →
      Continuous (fun p : ℝ × ℝ => ((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π), G p.1 p.2 φ) :=
    fun G hG => (continuous_const : Continuous (fun _ : ℝ × ℝ => ((2 * π)⁻¹ : ℝ))).smul
      (continuous_intervalIntegral_prod_complex hG)
  have hFavg_c : Continuous (Function.uncurry Favg) := cont_avg F hF_c
  have hFavg_r_c : Continuous (Function.uncurry Favg_r) := cont_avg Fr hFr_c
  have hFavg_θ_c : Continuous (Function.uncurry Favg_θ) := cont_avg Fθ hFθ_c
  have hF0_c : Continuous F0 :=
    (continuous_const : Continuous (fun _ : ℝ => (1 / 2 : ℝ))).smul
      (continuous_intervalIntegral_of_continuous (G := fun r θ => Favg r θ * (Real.sin θ : ℂ))
        (hFavg_c.mul (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd))))
  have hF0_r_c : Continuous F0_r :=
    (continuous_const : Continuous (fun _ : ℝ => (1 / 2 : ℝ))).smul
      (continuous_intervalIntegral_of_continuous (G := fun r θ => Favg_r r θ * (Real.sin θ : ℂ))
        (hFavg_r_c.mul (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd))))
  have hF1_c : Continuous (Function.uncurry F1) := hFavg_c.sub (hF0_c.comp continuous_fst)
  have hF1_r_c : Continuous (Function.uncurry F1_r) := hFavg_r_c.sub (hF0_r_c.comp continuous_fst)
  have hF2_c : Continuous (fun p : ℝ × (ℝ × ℝ) => F2 p.1 p.2.1 p.2.2) :=
    hF_c.sub (hFavg_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hF2_r_c : Continuous (fun p : ℝ × (ℝ × ℝ) => F2_r p.1 p.2.1 p.2.2) :=
    hFr_c.sub (hFavg_r_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hF2_θ_c : Continuous (fun p : ℝ × (ℝ × ℝ) => F2_θ p.1 p.2.1 p.2.2) :=
    hFθ_c.sub (hFavg_θ_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  -- Derivatives under the integral sign
  have hFavg_dr : ∀ r θ, HasDerivAt (fun t => Favg t θ) (Favg_r r θ) r := fun r θ =>
    ((hasDerivAt_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
      (G := fun t φ => F t θ φ) (G' := fun t φ => Fr t θ φ)
      (hF_c.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      (hFr_c.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      (fun t φ => hF_dr t θ φ) r).const_smul ((2 * π)⁻¹ : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hFavg_dθ : ∀ r θ, HasDerivAt (fun t => Favg r t) (Favg_θ r θ) θ := fun r θ =>
    ((hasDerivAt_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
      (G := fun t φ => F r t φ) (G' := fun t φ => Fθ r t φ)
      (hF_c.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
      (hFθ_c.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
      (fun t φ => hF_dθ r t φ) θ).const_smul ((2 * π)⁻¹ : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hF0_dr : ∀ r, HasDerivAt F0 (F0_r r) r := fun r =>
    ((hasDerivAt_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := π)
      (G := fun t θ => Favg t θ * (Real.sin θ : ℂ))
      (G' := fun t θ => Favg_r t θ * (Real.sin θ : ℂ))
      (hFavg_c.mul (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)))
      (hFavg_r_c.mul (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)))
      (fun t θ => (hFavg_dr t θ).mul_const _) r).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  -- Support vanishing for r ≥ R0
  have hsupp_F : ∀ r ≥ R0, ∀ θ φ, F r θ φ = 0 := fun r hr θ φ =>
    hsupp_f (sphVec r θ φ) (by rw [norm_sphVec _ _ _ (by linarith)]; linarith)
  have hsupp_Fr : ∀ r ≥ R0, ∀ θ φ, Fr r θ φ = 0 := fun r hr θ φ => by
    simp [Fr, hsupp_df (sphVec r θ φ) (by rw [norm_sphVec _ _ _ (by linarith)]; linarith)]
  have hsupp_Fθ : ∀ r ≥ R0, ∀ θ φ, Fθ r θ φ = 0 := fun r hr θ φ => by
    simp [Fθ, hsupp_df (sphVec r θ φ) (by rw [norm_sphVec _ _ _ (by linarith)]; linarith)]
  have hsupp_Fφ : ∀ r ≥ R0, ∀ θ φ, Fφ r θ φ = 0 := fun r hr θ φ => by
    simp [Fφ, hsupp_df (sphVec r θ φ) (by rw [norm_sphVec _ _ _ (by linarith)]; linarith)]
  have hsupp_Favg : ∀ r ≥ R0, ∀ θ, Favg r θ = 0 := fun r hr θ => by simp [Favg, hsupp_F r hr]
  have hsupp_Favg_r : ∀ r ≥ R0, ∀ θ, Favg_r r θ = 0 := fun r hr θ => by simp [Favg_r, hsupp_Fr r hr]
  have hsupp_Favg_θ : ∀ r ≥ R0, ∀ θ, Favg_θ r θ = 0 := fun r hr θ => by simp [Favg_θ, hsupp_Fθ r hr]
  have hsupp_F0 : ∀ r ≥ R0, F0 r = 0 := fun r hr => by simp [F0, hsupp_Favg r hr]
  have hsupp_F0_r : ∀ r ≥ R0, F0_r r = 0 := fun r hr => by simp [F0_r, hsupp_Favg_r r hr]
  -- Mean-zero properties
  have hmean_F2 : ∀ r θ, ∫ φ in (0 : ℝ)..(2 * π), F2 r θ φ = 0 := by
    intro r θ
    have hi : IntervalIntegrable (fun φ => F r θ φ) volume 0 (2 * π) :=
      (hF_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 (2 * π)
    rw [show (fun φ => F2 r θ φ) = fun φ => F r θ φ - Favg r θ from rfl,
        intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
        sub_zero]
    dsimp only [Favg]
    rw [smul_smul, mul_inv_cancel₀ h2pi.ne', one_smul, sub_self]
  have hmean_F2r : ∀ r θ, ∫ φ in (0 : ℝ)..(2 * π), F2_r r θ φ = 0 := by
    intro r θ
    have hi : IntervalIntegrable (fun φ => Fr r θ φ) volume 0 (2 * π) :=
      (hFr_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 (2 * π)
    rw [show (fun φ => F2_r r θ φ) = fun φ => Fr r θ φ - Favg_r r θ from rfl,
        intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const, sub_zero]
    dsimp only [Favg_r]
    rw [smul_smul, mul_inv_cancel₀ h2pi.ne', one_smul, sub_self]
  have hmean_F2θ : ∀ r θ, ∫ φ in (0 : ℝ)..(2 * π), F2_θ r θ φ = 0 := by
    intro r θ
    have hi : IntervalIntegrable (fun φ => Fθ r θ φ) volume 0 (2 * π) :=
      (hFθ_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 (2 * π)
    rw [show (fun φ => F2_θ r θ φ) = fun φ => Fθ r θ φ - Favg_θ r θ from rfl,
        intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const, sub_zero]
    dsimp only [Favg_θ]
    rw [smul_smul, mul_inv_cancel₀ h2pi.ne', one_smul, sub_self]
  have hmean_F1 : ∀ r, ∫ θ in (0 : ℝ)..π, F1 r θ * (Real.sin θ : ℂ) = 0 := by
    intro r
    have hi1 : IntervalIntegrable (fun θ => Favg r θ * (Real.sin θ : ℂ)) volume 0 π :=
      ((hFavg_c.comp (continuous_const.prodMk continuous_id)).mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
    have hi2 : IntervalIntegrable (fun θ => F0 r * (Real.sin θ : ℂ)) volume 0 π :=
      (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
    rw [show (fun θ => F1 r θ * (Real.sin θ : ℂ)) = fun θ => Favg r θ * (Real.sin θ : ℂ) - F0 r * (Real.sin θ : ℂ) by
          ext θ; simp [F1, sub_mul],
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, integral_sin, Real.cos_pi, Real.cos_zero]
    dsimp only [F0]; rw [Complex.real_smul]; push_cast; ring
  have hmean_F1r : ∀ r, ∫ θ in (0 : ℝ)..π, F1_r r θ * (Real.sin θ : ℂ) = 0 := by
    intro r
    have hi1 : IntervalIntegrable (fun θ => Favg_r r θ * (Real.sin θ : ℂ)) volume 0 π :=
      ((hFavg_r_c.comp (continuous_const.prodMk continuous_id)).mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
    have hi2 : IntervalIntegrable (fun θ => F0_r r * (Real.sin θ : ℂ)) volume 0 π :=
      (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
    rw [show (fun θ => F1_r r θ * (Real.sin θ : ℂ)) = fun θ => Favg_r r θ * (Real.sin θ : ℂ) - F0_r r * (Real.sin θ : ℂ) by
          ext θ; simp [F1_r, sub_mul],
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, integral_sin, Real.cos_pi, Real.cos_zero]
    dsimp only [F0_r]; rw [Complex.real_smul]; push_cast; ring
  -- Pointwise bounds on F1, F2, F2_φ
  have hb_F2 : ∀ r ≥ 0, ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ, ‖F2 r θ φ‖ ≤ 2 * L * r * Real.sin θ := by
    intro r hr θ hθ φ
    have hrew : F2 r θ φ = ((2 * π)⁻¹ : ℝ) • ∫ ψ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ ψ) := by
      have hi : IntervalIntegrable (fun ψ => F r θ ψ) volume 0 (2 * π) :=
        (hF_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 (2 * π)
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
          sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ h2pi.ne', one_smul]
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi.le)]
    have hle : ‖∫ ψ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ ψ)‖ ≤ (2 * π) * (2 * L * r * Real.sin θ) := by
      calc ‖∫ ψ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ ψ)‖
          ≤ ∫ ψ in (0 : ℝ)..(2 * π), ‖F r θ φ - F r θ ψ‖ := intervalIntegral.norm_integral_le_integral_norm h2pi.le
        _ ≤ ∫ _ in (0 : ℝ)..(2 * π), (2 * L * r * Real.sin θ) := by
            refine intervalIntegral.integral_mono_on h2pi.le
              ((continuous_const.sub (hF_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).norm.intervalIntegrable 0 (2 * π))
              intervalIntegrable_const fun ψ _ => ?_
            calc ‖f (sphVec r θ φ) - f (sphVec r θ ψ)‖ ≤ L * ‖sphVec r θ φ - sphVec r θ ψ‖ := hlip _ _
              _ ≤ L * (2 * r * Real.sin θ) := mul_le_mul_of_nonneg_left (norm_sphVec_sub_φ r θ φ ψ hr hθ.1.le hθ.2.le) hL
              _ = 2 * L * r * Real.sin θ := by ring
        _ = (2 * π) * (2 * L * r * Real.sin θ) := by simp; ring
    have h1 : (2 * π)⁻¹ * ‖∫ ψ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ ψ)‖ ≤
        (2 * π)⁻¹ * ((2 * π) * (2 * L * r * Real.sin θ)) := by gcongr
    rwa [inv_mul_cancel_left₀ h2pi.ne'] at h1
  have hb_F2φ : ∀ r ≥ 0, ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ, ‖F2_φ r θ φ‖ ≤ L * r * Real.sin θ := by
    intro r hr θ hθ φ
    calc ‖fderiv ℝ f (sphVec r θ φ) (eφVec r θ φ)‖ ≤ ‖fderiv ℝ f (sphVec r θ φ)‖ * ‖eφVec r θ φ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * (r * Real.sin θ) := by
          rw [norm_eφVec r θ φ hr hθ.1.le hθ.2.le]
          exact mul_le_mul_of_nonneg_right (hfd_le _) (mul_nonneg hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
      _ = L * r * Real.sin θ := by ring
  have hb_F1 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Set.Ioo (0 : ℝ) π, ‖F1 r θ‖ ≤ (2 * L) * r := by
    intro r hr θ _
    have hFavg_sub : ∀ θ', ‖Favg r θ - Favg r θ'‖ ≤ 2 * L * r := by
      intro θ'
      have hrew : Favg r θ - Favg r θ' = ((2 * π)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ' φ) := by
        have hFi : ∀ θ₀, IntervalIntegrable (fun φ => F r θ₀ φ) volume 0 (2 * π) := fun θ₀ =>
          (hF_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 (2 * π)
        rw [← smul_sub, ← intervalIntegral.integral_sub (hFi θ) (hFi θ')]
      rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi.le)]
      have hle : ‖∫ φ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ' φ)‖ ≤ (2 * π) * (2 * L * r) := by
        calc ‖∫ φ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ' φ)‖
            ≤ ∫ φ in (0 : ℝ)..(2 * π), ‖F r θ φ - F r θ' φ‖ := intervalIntegral.norm_integral_le_integral_norm h2pi.le
          _ ≤ ∫ _ in (0 : ℝ)..(2 * π), (2 * L * r) := by
              refine intervalIntegral.integral_mono_on h2pi.le
                (((hF_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).sub
                  (hF_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).norm.intervalIntegrable 0 (2 * π))
                intervalIntegrable_const fun φ _ => ?_
              have htri : ‖sphVec r θ φ - sphVec r θ' φ‖ ≤ 2 * r := by
                calc ‖sphVec r θ φ - sphVec r θ' φ‖ ≤ ‖sphVec r θ φ‖ + ‖sphVec r θ' φ‖ := norm_sub_le _ _
                  _ = r + r := by rw [norm_sphVec _ _ _ hr.1.le, norm_sphVec _ _ _ hr.1.le]
                  _ = 2 * r := by ring
              calc ‖f (sphVec r θ φ) - f (sphVec r θ' φ)‖ ≤ L * ‖sphVec r θ φ - sphVec r θ' φ‖ := hlip _ _
                _ ≤ L * (2 * r) := mul_le_mul_of_nonneg_left htri hL
                _ = 2 * L * r := by ring
          _ = (2 * π) * (2 * L * r) := by simp; ring
      have h1 : (2 * π)⁻¹ * ‖∫ φ in (0 : ℝ)..(2 * π), (F r θ φ - F r θ' φ)‖ ≤ (2 * π)⁻¹ * ((2 * π) * (2 * L * r)) := by gcongr
      rwa [inv_mul_cancel_left₀ h2pi.ne'] at h1
    have hrew : F1 r θ = (1 / 2 : ℝ) • ∫ θ' in (0 : ℝ)..π, (Favg r θ - Favg r θ') * (Real.sin θ' : ℂ) := by
      have hi1 : IntervalIntegrable (fun θ' => Favg r θ * (Real.sin θ' : ℂ)) volume 0 π :=
        (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
      have hi2 : IntervalIntegrable (fun θ' => Favg r θ' * (Real.sin θ' : ℂ)) volume 0 π :=
        ((hFavg_c.comp (continuous_const.prodMk continuous_id)).mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
      have heq : (fun θ' => (Favg r θ - Favg r θ') * (Real.sin θ' : ℂ)) =
          fun θ' => Favg r θ * (Real.sin θ' : ℂ) - Favg r θ' * (Real.sin θ' : ℂ) := by ext θ'; ring
      rw [heq, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal, integral_sin, Real.cos_pi, Real.cos_zero, smul_sub]
      dsimp only [F1, F0]; simp only [Complex.real_smul]; push_cast; ring
    rw [hrew, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hle : ‖∫ θ' in (0 : ℝ)..π, (Favg r θ - Favg r θ') * (Real.sin θ' : ℂ)‖ ≤ 2 * (2 * L * r) := by
      calc ‖∫ θ' in (0 : ℝ)..π, (Favg r θ - Favg r θ') * (Real.sin θ' : ℂ)‖
          ≤ ∫ θ' in (0 : ℝ)..π, ‖(Favg r θ - Favg r θ') * (Real.sin θ' : ℂ)‖ := intervalIntegral.norm_integral_le_integral_norm hpi.le
        _ ≤ ∫ θ' in (0 : ℝ)..π, (2 * L * r) * Real.sin θ' := by
            refine intervalIntegral.integral_mono_on hpi.le
              (((continuous_const.sub (hFavg_c.comp (continuous_const.prodMk continuous_id))).mul
                (Complex.continuous_ofReal.comp Real.continuous_sin)).norm.intervalIntegrable 0 π)
              ((continuous_const.mul Real.continuous_sin).intervalIntegrable 0 π) fun θ' hθ' => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1 hθ'.2)]
            exact mul_le_mul_of_nonneg_right (hFavg_sub θ') (Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1 hθ'.2)
        _ = 2 * (2 * L * r) := by rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi, Real.cos_zero]; ring
    linarith
  -- Apply the three nonnegativity theorems!
  have hQ0 := radial_l0_gap hR0 hF0_c.continuousOn (fun r _ => hF0_dr r) hF0_r_c.continuousOn hsupp_F0
  have hQ1 := sph_piece1_nonneg hR0 (by positivity : 0 ≤ 2 * L) hF1_c hF1_r_c hFavg_θ_c
    (fun r θ => ((hFavg_dr r θ).sub (hF0_dr r)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    (fun r θ => by
      have h := (hFavg_dθ r θ).sub (hasDerivAt_const θ (F0 r))
      rw [sub_zero] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    hmean_F1 hb_F1
    (fun r hr θ => by simp [F1, hsupp_Favg r hr, hsupp_F0 r hr])
    (fun r hr θ => by simp [F1_r, hsupp_Favg_r r hr, hsupp_F0_r r hr])
    (fun r hr θ => by simp [hsupp_Favg_θ r hr])
  have hQ2 := sph_piece2_nonneg hR0 hL hF2_c hF2_r_c hF2_θ_c hFφ_c
    (fun r θ φ => ((hF_dr r θ φ).sub (hFavg_dr r θ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    (fun r θ φ => ((hF_dθ r θ φ).sub (hFavg_dθ r θ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    (fun r θ φ => by
      have h := (hF_dφ r θ φ).sub (hasDerivAt_const φ (Favg r θ))
      rw [sub_zero] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    (fun r θ => by
      have hsph2 : sphVec r θ (2 * π) = sphVec r θ 0 := by simp [sphVec, Real.cos_two_pi, Real.sin_two_pi]
      simp [F2, F, hsph2])
    hmean_F2 hb_F2 hb_F2φ
    (fun r hr θ φ => by simp [F2, hsupp_F r hr, hsupp_Favg r hr])
    (fun r hr θ φ => by simp [F2_r, hsupp_Fr r hr, hsupp_Favg_r r hr])
    (fun r hr θ φ => by simp [F2_θ, hsupp_Fθ r hr, hsupp_Favg_θ r hr])
    (fun r hr θ φ => by simp [hsupp_Fφ r hr])
  -- Convert the four 3D integrals to spherical coordinates and match Q0 + 2π * Q1 + Q2!
  have hi_f2 : Integrable (fun x : E3 => ‖f x‖ ^ 2) volume :=
    (hf.continuous.memLp_of_hasCompactSupport hcs).norm.integrable_sq
  have hi_grad : Integrable (fun x : E3 => ∑ a : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) volume := by
    refine integrable_finsetSum _ fun a _ => ?_
    have hc : Continuous (fun x : E3 => ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) :=
      ((hfd_cont.clm_apply continuous_const).norm.pow 2)
    have hsp : HasCompactSupport (fun x : E3 => ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact (hcs.fderiv ℝ).isCompact fun x hx => ?_
      refine subset_tsupport _ (Function.mem_support.mpr fun h0 => hx ?_)
      simp [h0]
    exact hc.integrable_of_hasCompactSupport hsp
  have hi_att : Integrable (fun x : E3 => (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) volume := by
    refine integrable_of_spherical ?_
    have hsplit : Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π)) =
        (Set.Ioo (0 : ℝ) R0 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) ∪
        (Set.Ici R0 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) := by
      ext ⟨r, θ, φ⟩; simp only [Set.mem_union, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · rintro ⟨hr, h2⟩; rcases lt_or_ge r R0 with hlt | hge
        · exact Or.inl ⟨⟨hr, hlt⟩, h2⟩
        · exact Or.inr ⟨hge, h2⟩
      · rintro (⟨⟨hr, _⟩, h2⟩ | ⟨hge, h2⟩)
        · exact ⟨hr, h2⟩
        · exact ⟨lt_of_lt_of_le hR0 hge, h2⟩
    rw [hsplit, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ × (ℝ × ℝ) => t.1 * Real.sin t.2.1 * ‖F t.1 t.2.1 t.2.2‖ ^ 2) :=
        (continuous_fst.mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).mul (hF_c.norm.pow 2)
      have hi_c : IntegrableOn (fun t : ℝ × (ℝ × ℝ) => t.1 * Real.sin t.2.1 * ‖F t.1 t.2.1 t.2.2‖ ^ 2)
          (Set.Ioo (0 : ℝ) R0 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) volume :=
        (hc.continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
          (Set.prod_mono Set.Ioo_subset_Icc_self (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
      refine hi_c.congr_fun (fun t ht => ?_) (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
      dsimp only; rw [smul_eq_mul, norm_sphVec _ _ _ ht.1.1.le]; have := ht.1.1.ne'; field_simp; rfl
    · exact (integrableOn_zero (μ := volume)).congr_fun (fun t ht => by
        dsimp only; rw [smul_eq_mul, show f (sphVec t.1 t.2.1 t.2.2) = 0 from hsupp_F t.1 ht.1 t.2.1 t.2.2]; simp)
        (measurableSet_Ici.prod (measurableSet_Ioo.prod measurableSet_Ioo))
  have hi_ov : Integrable (fun x : E3 => star (u1 x) * f x) volume :=
    ((Complex.continuous_conj.comp (by unfold u1; fun_prop)).mul hf.continuous).integrable_of_hasCompactSupport hcs.mul_left
  -- Helper: spherical inner2 u1 f = 4 * sqrt π * ∫ r in Ioi 0, r^2 * exp(-r) * F0 r
  have hov_eq : inner2 u1 f = 4 * (Real.sqrt π : ℂ) *
      ∫ r in Set.Ioi (0 : ℝ), ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r := by
    unfold inner2
    rw [integral_eq_spherical hi_ov]
    have h1 : ∀ r ∈ Set.Ioi (0 : ℝ),
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          (r ^ 2 * Real.sin θ) • (star (u1 (sphVec r θ φ)) * F r θ φ)) =
        (4 * (Real.sqrt π : ℂ)) * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * F0 r) := by
      intro r hr
      have hinner : ∀ θ ∈ Set.Ioo (0 : ℝ) π,
          (∫ φ in Set.Ioo (0 : ℝ) (2 * π), (r ^ 2 * Real.sin θ) • (star (u1 (sphVec r θ φ)) * F r θ φ)) =
          ((2 * π * r ^ 2 * Real.sqrt (1 / π) * Real.exp (-r) : ℝ) : ℂ) * (Favg r θ * (Real.sin θ : ℂ)) := by
        intro θ _
        have heq : ∀ φ ∈ Set.Ioo (0 : ℝ) (2 * π),
            (r ^ 2 * Real.sin θ) • (star (u1 (sphVec r θ φ)) * F r θ φ) =
            ((r ^ 2 * Real.sqrt (1 / π) * Real.exp (-r) * Real.sin θ : ℝ) : ℂ) * F r θ φ := fun φ _ => by
          rw [Complex.real_smul]; simp only [u1, Complex.star_def, Complex.conj_ofReal, norm_sphVec _ _ _ hr.le]
          push_cast; ring
        rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi.le]
        dsimp only [Favg]; rw [Complex.real_smul]
        have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp
      rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le]
      dsimp only [F0]; rw [Complex.real_smul]
      have hrt : π * Real.sqrt (1 / π) = Real.sqrt π := by
        rw [one_div, Real.sqrt_inv]
        nth_rw 1 [← Real.mul_self_sqrt hpi.le]
        rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpi).ne', mul_one]
      have hrtC : (π : ℂ) * (Real.sqrt (1 / π) : ℂ) = (Real.sqrt π : ℂ) := by exact_mod_cast hrt
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_one]
      linear_combination 2 * (r : ℂ) ^ 2 * (Real.exp (-r) : ℂ) * (∫ θ in (0 : ℝ)..π, Favg r θ * (Real.sin θ : ℂ)) * hrtC
    rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul]
  -- Convert the three real 3D integrals to r-integrals over 0..R0 via Pythagoras
  have hpyth_sph : ∀ (G : ℝ → ℝ → ℝ → ℂ) (Gavg : ℝ → ℝ → ℂ) (G0 : ℝ → ℂ) (G1 : ℝ → ℝ → ℂ) (G2 : ℝ → ℝ → ℝ → ℂ),
      Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2.1 p.2.2) →
      Continuous (Function.uncurry Gavg) → Continuous G0 →
      (∀ r θ φ, G r θ φ = Gavg r θ + G2 r θ φ) →
      (∀ r θ, Gavg r θ = G0 r + G1 r θ) →
      (∀ r θ, ∫ φ in (0 : ℝ)..(2 * π), G2 r θ φ = 0) →
      (∀ r, ∫ θ in (0 : ℝ)..π, G1 r θ * (Real.sin θ : ℂ) = 0) →
      ∀ r, (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ‖G r θ φ‖ ^ 2) =
        4 * π * ‖G0 r‖ ^ 2 +
        2 * π * (∫ θ in (0 : ℝ)..π, Real.sin θ * ‖G1 r θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖G2 r θ φ‖ ^ 2) := by
    intro G Gavg G0 G1 G2 hG hGavg hG0 hsp2 hsp1 hm2 hm1 r
    have hG2_c : Continuous (fun p : ℝ × (ℝ × ℝ) => G2 p.1 p.2.1 p.2.2) := by
      have : (fun p : ℝ × (ℝ × ℝ) => G2 p.1 p.2.1 p.2.2) =
          fun p => G p.1 p.2.1 p.2.2 - Gavg p.1 p.2.1 := by ext p; rw [hsp2]; ring
      rw [this]; exact hG.sub (hGavg.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    have hG1_c : Continuous (Function.uncurry G1) := by
      have : Function.uncurry G1 = fun p : ℝ × ℝ => Gavg p.1 p.2 - G0 p.1 := by ext ⟨a, b⟩; dsimp; rw [hsp1]; ring
      rw [this]; exact hGavg.sub (hG0.comp continuous_fst)
    have hphi : ∀ θ, (∫ φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ‖G r θ φ‖ ^ 2) =
        2 * π * (Real.sin θ * ‖Gavg r θ‖ ^ 2) + ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖G2 r θ φ‖ ^ 2 := by
      intro θ
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi.le,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hp := pythagoras_interval (w := fun _ => (1 : ℝ)) (A := fun φ => G2 r θ φ) (a := (0 : ℝ)) (b := 2 * π) (Gavg r θ)
        continuousOn_const
        (hG2_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
        (by simpa using hm2 r θ)
      simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hp
      have heq : (fun φ => ‖G r θ φ‖ ^ 2) = fun φ => ‖Gavg r θ + G2 r θ φ‖ ^ 2 := by ext φ; rw [hsp2]
      rw [heq, hp]; ring
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le]
    simp_rw [hphi]
    have hi1 : IntervalIntegrable (fun θ => 2 * π * (Real.sin θ * ‖Gavg r θ‖ ^ 2)) volume 0 π :=
      (continuous_const.mul (Real.continuous_sin.mul ((hGavg.comp (continuous_const.prodMk continuous_id)).norm.pow 2))).intervalIntegrable 0 π
    have hi2 : IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖G2 r θ φ‖ ^ 2) volume 0 π := by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
        (G := fun θ φ => ((Real.sin θ * ‖G2 r θ φ‖ ^ 2 : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp continuous_fst).mul
          ((hG2_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2)))
      have hCr : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖G2 r θ φ‖ ^ 2) := by
        convert Complex.continuous_re.comp hC using 1
        ext θ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      exact hCr.intervalIntegrable 0 π
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    have hpθ := pythagoras_interval (w := Real.sin) (A := fun θ => G1 r θ) (a := (0 : ℝ)) (b := π) (G0 r)
      Real.continuous_sin.continuousOn
      (hG1_c.comp (continuous_const.prodMk continuous_id)).continuousOn
      (by simpa [mul_comm] using hm1 r)
    rw [integral_sin, Real.cos_pi, Real.cos_zero] at hpθ
    have heqθ : (fun θ => Real.sin θ * ‖Gavg r θ‖ ^ 2) = fun θ => Real.sin θ * ‖G0 r + G1 r θ‖ ^ 2 := by ext θ; rw [hsp1]
    rw [heqθ, hpθ]; ring
  -- Also simpler 1-step Pythagoras for Fθ (since Fθ = F1_θ + F2_θ)
  have hpyth_Fθ : ∀ r, (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ‖Fθ r θ φ‖ ^ 2) =
      2 * π * (∫ θ in (0 : ℝ)..π, Real.sin θ * ‖F1_θ r θ‖ ^ 2) +
      (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖F2_θ r θ φ‖ ^ 2) := by
    intro r
    have hphi : ∀ θ, (∫ φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ‖Fθ r θ φ‖ ^ 2) =
        2 * π * (Real.sin θ * ‖F1_θ r θ‖ ^ 2) + ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖F2_θ r θ φ‖ ^ 2 := by
      intro θ
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi.le,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hp := pythagoras_interval (w := fun _ => (1 : ℝ)) (A := fun φ => F2_θ r θ φ) (a := (0 : ℝ)) (b := 2 * π) (F1_θ r θ)
        continuousOn_const
        (hF2_θ_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
        (by simpa using hmean_F2θ r θ)
      simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hp
      have heq : (fun φ => ‖Fθ r θ φ‖ ^ 2) = fun φ => ‖F1_θ r θ + F2_θ r θ φ‖ ^ 2 := by ext φ; simp [F1_θ, F2_θ]
      rw [heq, hp]; ring
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le]
    simp_rw [hphi]
    have hi1 : IntervalIntegrable (fun θ => 2 * π * (Real.sin θ * ‖F1_θ r θ‖ ^ 2)) volume 0 π :=
      (continuous_const.mul (Real.continuous_sin.mul ((hFavg_θ_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))).intervalIntegrable 0 π
    have hi2 : IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖F2_θ r θ φ‖ ^ 2) volume 0 π := by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
        (G := fun θ φ => ((Real.sin θ * ‖F2_θ r θ φ‖ ^ 2 : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp continuous_fst).mul
          ((hF2_θ_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2)))
      have hCr : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖F2_θ r θ φ‖ ^ 2) := by
        convert Complex.continuous_re.comp hC using 1
        ext θ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      exact hCr.intervalIntegrable 0 π
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  -- Combine the 3 real 3D integrals into ONE spherical integral!
  have hi_comb : Integrable (fun x : E3 =>
      (1 / 2 : ℝ) * (∑ a : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) -
      (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2 + (1 / 8 : ℝ) * ‖f x‖ ^ 2) volume :=
    ((hi_grad.const_mul (1 / 2 : ℝ)).sub hi_att).add (hi_f2.const_mul (1 / 8 : ℝ))
  have h3D_eq : (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) -
      (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) + (1 / 8 : ℝ) * (∫ x : E3, ‖f x‖ ^ 2) =
      ∫ r in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) •
          ((1 / 2 : ℝ) * (∑ a : Fin 3, ‖fderiv ℝ f (sphVec r θ φ) (EuclideanSpace.single a 1)‖ ^ 2) -
           (1 : ℝ) / ‖sphVec r θ φ‖ * ‖f (sphVec r θ φ)‖ ^ 2 + (1 / 8 : ℝ) * ‖f (sphVec r θ φ)‖ ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (hi_grad.const_mul (1 / 2 : ℝ)) hi_att,
        ← integral_add ((hi_grad.const_mul (1 / 2 : ℝ)).sub' hi_att) (hi_f2.const_mul (1 / 8 : ℝ))]
    exact integral_eq_spherical hi_comb
  -- Evaluate the inner (θ, φ) integral at each r > 0!
  have hinner_r : ∀ r ∈ Set.Ioi (0 : ℝ),
      (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) •
          ((1 / 2 : ℝ) * (∑ a : Fin 3, ‖fderiv ℝ f (sphVec r θ φ) (EuclideanSpace.single a 1)‖ ^ 2) -
           (1 : ℝ) / ‖sphVec r θ φ‖ * ‖f (sphVec r θ φ)‖ ^ 2 + (1 / 8 : ℝ) * ‖f (sphVec r θ φ)‖ ^ 2)) =
      4 * π * ((1 / 2 : ℝ) * r ^ 2 * ‖F0_r r‖ ^ 2 - r * ‖F0 r‖ ^ 2 + (1 / 8 : ℝ) * r ^ 2 * ‖F0 r‖ ^ 2) +
      2 * π * (∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) +
      (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
          (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) := by
    intro r hr
    have hrp : 0 < r := hr; have hrne := hrp.ne'
    have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ ∈ Set.Ioo (0 : ℝ) (2 * π),
        (r ^ 2 * Real.sin θ) •
          ((1 / 2 : ℝ) * (∑ a : Fin 3, ‖fderiv ℝ f (sphVec r θ φ) (EuclideanSpace.single a 1)‖ ^ 2) -
           (1 : ℝ) / ‖sphVec r θ φ‖ * ‖f (sphVec r θ φ)‖ ^ 2 + (1 / 8 : ℝ) * ‖f (sphVec r θ φ)‖ ^ 2) =
        ((1 / 2 : ℝ) * r ^ 2) * (Real.sin θ * ‖Fr r θ φ‖ ^ 2) +
        (1 / 2 : ℝ) * (Real.sin θ * ‖Fθ r θ φ‖ ^ 2) +
        (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) +
        ((1 / 8 : ℝ) * r ^ 2 - r) * (Real.sin θ * ‖F r θ φ‖ ^ 2) := by
      intro θ hθ φ _
      have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2; have hsne := hsp.ne'
      rw [smul_eq_mul, norm_sphVec _ _ _ hrp.le, spherical_grad_norm_sq hrp hθ.1 hθ.2]
      change (r ^ 2 * Real.sin θ) * ((1 / 2 : ℝ) * (‖Fr r θ φ‖ ^ 2 + ‖Fθ r θ φ‖ ^ 2 / r ^ 2 +
          ‖F2_φ r θ φ‖ ^ 2 / (r ^ 2 * Real.sin θ ^ 2)) - 1 / r * ‖F r θ φ‖ ^ 2 + (1 / 8 : ℝ) * ‖F r θ φ‖ ^ 2) = _
      field_simp; ring
    have hθ_rew : ∀ θ ∈ Set.Ioo (0 : ℝ) π,
        (∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          (r ^ 2 * Real.sin θ) •
            ((1 / 2 : ℝ) * (∑ a : Fin 3, ‖fderiv ℝ f (sphVec r θ φ) (EuclideanSpace.single a 1)‖ ^ 2) -
             (1 : ℝ) / ‖sphVec r θ φ‖ * ‖f (sphVec r θ φ)‖ ^ 2 + (1 / 8 : ℝ) * ‖f (sphVec r θ φ)‖ ^ 2)) =
        ((1 / 2 : ℝ) * r ^ 2) * (∫ φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ‖Fr r θ φ‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ‖Fθ r θ φ‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ φ in Set.Ioo (0 : ℝ) (2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) +
        ((1 / 8 : ℝ) * r ^ 2 - r) * (∫ φ in Set.Ioo (0 : ℝ) (2 * π), Real.sin θ * ‖F r θ φ‖ ^ 2) := by
      intro θ hθ
      rw [setIntegral_congr_fun measurableSet_Ioo (hpt θ hθ)]
      have iFr : IntegrableOn (fun φ => Real.sin θ * ‖Fr r θ φ‖ ^ 2) (Set.Ioo 0 (2 * π)) :=
        ((continuous_const.mul ((hFr_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have iFθ : IntegrableOn (fun φ => Real.sin θ * ‖Fθ r θ φ‖ ^ 2) (Set.Ioo 0 (2 * π)) :=
        ((continuous_const.mul ((hFθ_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have iFφ : IntegrableOn (fun φ => ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 (2 * π)) :=
        ((((hFφ_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2).div_const _).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have iF : IntegrableOn (fun φ => Real.sin θ * ‖F r θ φ‖ ^ 2) (Set.Ioo 0 (2 * π)) :=
        ((continuous_const.mul ((hF_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      rw [integral_add (((iFr.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (iFθ.const_mul (1 / 2 : ℝ))).fun_add (iFφ.const_mul (1 / 2 : ℝ))) (iF.const_mul ((1 / 8 : ℝ) * r ^ 2 - r)),
          integral_add ((iFr.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (iFθ.const_mul (1 / 2 : ℝ))) (iFφ.const_mul (1 / 2 : ℝ)),
          integral_add (iFr.const_mul ((1 / 2 : ℝ) * r ^ 2)) (iFθ.const_mul (1 / 2 : ℝ))]
      simp_rw [integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hθ_rew]
    -- Integrability in θ on Ioo 0 π of the four terms
    have hcont_I : ∀ (G : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => G p.1 p.2) →
        IntegrableOn (fun θ => ∫ φ in Set.Ioo (0 : ℝ) (2 * π), G θ φ) (Set.Ioo 0 π) := fun G hG => by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
        (G := fun θ φ => ((G θ φ : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hG)
      have hCr : Continuous (fun θ => ∫ φ in Set.Ioo (0 : ℝ) (2 * π), G θ φ) := by
        convert Complex.continuous_re.comp hC using 1
        ext θ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re,
          intervalIntegral.integral_of_le h2pi.le, integral_Ioc_eq_integral_Ioo]
      exact (hCr.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have i1 := hcont_I (fun θ φ => Real.sin θ * ‖Fr r θ φ‖ ^ 2)
      ((Real.continuous_sin.comp continuous_fst).mul ((hFr_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
    have i2 := hcont_I (fun θ φ => Real.sin θ * ‖Fθ r θ φ‖ ^ 2)
      ((Real.continuous_sin.comp continuous_fst).mul ((hFθ_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
    have i4 := hcont_I (fun θ φ => Real.sin θ * ‖F r θ φ‖ ^ 2)
      ((Real.continuous_sin.comp continuous_fst).mul ((hF_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
    have i3 : IntegrableOn (fun θ => ∫ φ in Set.Ioo (0 : ℝ) (2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 π) := by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := 2 * π)
        (G := fun θ φ => ((‖F2_φ r θ φ‖ ^ 2 : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp ((hFφ_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
      have hCr : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2) := by
        convert Complex.continuous_re.comp hC using 1
        ext θ; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      have hc : ContinuousOn (fun θ => ∫ φ in Set.Ioo (0 : ℝ) (2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 π) :=
        (hCr.continuousOn.div Real.continuous_sin.continuousOn
          (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')).congr fun θ _ => by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi.le, intervalIntegral.integral_div]; rfl
      refine (integrableOn_const (C := (2 * π) * (L * r) ^ 2) measure_Ioo_lt_top.ne).mono'
        (hc.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi.le,
          Real.norm_of_nonneg (intervalIntegral.integral_nonneg h2pi.le fun φ _ => by positivity)]
      have hle : ∫ φ in (0 : ℝ)..(2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ ≤ ∫ _ in (0 : ℝ)..(2 * π), (L * r) ^ 2 := by
        refine intervalIntegral.integral_mono_on h2pi.le
          ((((hFφ_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2).div_const _).intervalIntegrable 0 (2 * π))
          intervalIntegrable_const fun φ _ => ?_
        have h1 : ‖F2_φ r θ φ‖ ^ 2 ≤ (L * r) ^ 2 * Real.sin θ ^ 2 := by
          calc ‖F2_φ r θ φ‖ ^ 2 ≤ (L * r * Real.sin θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb_F2φ r hrp.le θ hθ φ) 2
            _ = (L * r) ^ 2 * Real.sin θ ^ 2 := by ring
        have h2 : ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ ≤ (L * r) ^ 2 * Real.sin θ := by rw [div_le_iff₀ hsp]; linarith
        exact h2.trans (mul_le_of_le_one_right (sq_nonneg _) (Real.sin_le_one θ))
      simpa using hle
    rw [integral_add (((i1.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (i2.const_mul (1 / 2 : ℝ))).fun_add (i3.const_mul (1 / 2 : ℝ))) (i4.const_mul ((1 / 8 : ℝ) * r ^ 2 - r)),
        integral_add ((i1.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (i2.const_mul (1 / 2 : ℝ))) (i3.const_mul (1 / 2 : ℝ)),
        integral_add (i1.const_mul ((1 / 2 : ℝ) * r ^ 2)) (i2.const_mul (1 / 2 : ℝ)),
        integral_const_mul ((1 / 2 : ℝ) * r ^ 2), integral_const_mul (1 / 2 : ℝ),
        integral_const_mul (1 / 2 : ℝ), integral_const_mul ((1 / 8 : ℝ) * r ^ 2 - r)]
    rw [hpyth_sph Fr Favg_r F0_r F1_r F2_r hFr_c hFavg_r_c hF0_r_c (fun _ _ _ => by simp [F2_r]) (fun _ _ => by simp [F1_r]) hmean_F2r hmean_F1r r,
        hpyth_Fθ r,
        hpyth_sph F Favg F0 F1 F2 hF_c hFavg_c hF0_c (fun _ _ _ => by simp [F2]) (fun _ _ => by simp [F1]) hmean_F2 hmean_F1 r]
    -- Recombine the F1 θ-integrals and F2 (θ, φ)-integrals!
    have hF1_comb : ((1 / 2 : ℝ) * r ^ 2) * (∫ θ in (0 : ℝ)..π, Real.sin θ * ‖F1_r r θ‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..π, Real.sin θ * ‖F1_θ r θ‖ ^ 2) +
        ((1 / 8 : ℝ) * r ^ 2 - r) * (∫ θ in (0 : ℝ)..π, Real.sin θ * ‖F1 r θ‖ ^ 2) =
        ∫ θ in (0 : ℝ)..π, (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ) := by
      have j1 : IntervalIntegrable (fun θ => Real.sin θ * ‖F1_r r θ‖ ^ 2) volume 0 π :=
        (Real.continuous_sin.mul ((hF1_r_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2)).intervalIntegrable 0 π
      have j2 : IntervalIntegrable (fun θ => Real.sin θ * ‖F1_θ r θ‖ ^ 2) volume 0 π :=
        (Real.continuous_sin.mul ((hFavg_θ_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2)).intervalIntegrable 0 π
      have j3 : IntervalIntegrable (fun θ => Real.sin θ * ‖F1 r θ‖ ^ 2) volume 0 π :=
        (Real.continuous_sin.mul ((hF1_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2)).intervalIntegrable 0 π
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (j1.const_mul ((1 / 2 : ℝ) * r ^ 2)) (j2.const_mul (1 / 2 : ℝ)),
          ← intervalIntegral.integral_add ((j1.const_mul ((1 / 2 : ℝ) * r ^ 2)).add (j2.const_mul (1 / 2 : ℝ))) (j3.const_mul ((1 / 8 : ℝ) * r ^ 2 - r))]
      refine intervalIntegral.integral_congr fun θ _ => ?_; ring
    have hF2_comb : ((1 / 2 : ℝ) * r ^ 2) * (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖F2_r r θ φ‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖F2_θ r θ φ‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) +
        ((1 / 8 : ℝ) * r ^ 2 - r) * (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), Real.sin θ * ‖F2 r θ φ‖ ^ 2) =
        ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
          (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
            (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
            (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ)) := by
      have k1 := hcont_I (fun θ φ => Real.sin θ * ‖F2_r r θ φ‖ ^ 2)
        ((Real.continuous_sin.comp continuous_fst).mul ((hF2_r_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
      have k2 := hcont_I (fun θ φ => Real.sin θ * ‖F2_θ r θ φ‖ ^ 2)
        ((Real.continuous_sin.comp continuous_fst).mul ((hF2_θ_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
      have k4 := hcont_I (fun θ φ => Real.sin θ * ‖F2 r θ φ‖ ^ 2)
        ((Real.continuous_sin.comp continuous_fst).mul ((hF2_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2))
      simp_rw [intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo,
               intervalIntegral.integral_of_le h2pi.le, integral_Ioc_eq_integral_Ioo]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (k1.const_mul ((1 / 2 : ℝ) * r ^ 2)) (k2.const_mul (1 / 2 : ℝ)),
          ← integral_add ((k1.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (k2.const_mul (1 / 2 : ℝ))) (i3.const_mul (1 / 2 : ℝ)),
          ← integral_add (((k1.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (k2.const_mul (1 / 2 : ℝ))).fun_add (i3.const_mul (1 / 2 : ℝ))) (k4.const_mul ((1 / 8 : ℝ) * r ^ 2 - r))]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      have m1 : IntegrableOn (fun φ => Real.sin θ * ‖F2_r r θ φ‖ ^ 2) (Set.Ioo 0 (2 * π)) :=
        ((continuous_const.mul ((hF2_r_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have m2 : IntegrableOn (fun φ => Real.sin θ * ‖F2_θ r θ φ‖ ^ 2) (Set.Ioo 0 (2 * π)) :=
        ((continuous_const.mul ((hF2_θ_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have m3 : IntegrableOn (fun φ => ‖F2_φ r θ φ‖ ^ 2 / Real.sin θ) (Set.Ioo 0 (2 * π)) :=
        ((((hFφ_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2).div_const _).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have m4 : IntegrableOn (fun φ => Real.sin θ * ‖F2 r θ φ‖ ^ 2) (Set.Ioo 0 (2 * π)) :=
        ((continuous_const.mul ((hF2_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (m1.const_mul ((1 / 2 : ℝ) * r ^ 2)) (m2.const_mul (1 / 2 : ℝ)),
          ← integral_add ((m1.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (m2.const_mul (1 / 2 : ℝ))) (m3.const_mul (1 / 2 : ℝ)),
          ← integral_add (((m1.const_mul ((1 / 2 : ℝ) * r ^ 2)).fun_add (m2.const_mul (1 / 2 : ℝ))).fun_add (m3.const_mul (1 / 2 : ℝ))) (m4.const_mul ((1 / 8 : ℝ) * r ^ 2 - r))]
      refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_; ring
    linear_combination 2 * π * hF1_comb + hF2_comb
  -- Now integrate hinner_r over r ∈ Ioi 0 (splits into 3 integrals over 0..R0)!
  have hi_r0 : IntegrableOn (fun r => 4 * π * ((1 / 2 : ℝ) * r ^ 2 * ‖F0_r r‖ ^ 2 - r * ‖F0 r‖ ^ 2 + (1 / 8 : ℝ) * r ^ 2 * ‖F0 r‖ ^ 2)) (Set.Ioi 0) := by
    have hc : Continuous (fun r => 4 * π * ((1 / 2 : ℝ) * r ^ 2 * ‖F0_r r‖ ^ 2 - r * ‖F0 r‖ ^ 2 + (1 / 8 : ℝ) * r ^ 2 * ‖F0 r‖ ^ 2)) := by
      have c1 : Continuous (fun r => ‖F0_r r‖ ^ 2) := hF0_r_c.norm.pow 2
      have c2 : Continuous (fun r => ‖F0 r‖ ^ 2) := hF0_c.norm.pow 2
      fun_prop
    rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
    exact ⟨(hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
      (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [hsupp_F0 r hr.le, hsupp_F0_r r hr.le]) measurableSet_Ioi⟩
  have hi_r1 : IntegrableOn (fun r => 2 * π * (∫ θ in (0 : ℝ)..π,
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ))) (Set.Ioi 0) := by
    have hcontB : Continuous (fun p : ℝ × ℝ =>
        (((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F1_r p.1 p.2‖ ^ 2 + ‖F1_θ p.1 p.2‖ ^ 2) - p.1 * ‖F1 p.1 p.2‖ ^ 2 +
          (1 / 8 : ℝ) * p.1 ^ 2 * ‖F1 p.1 p.2‖ ^ 2) * Real.sin p.2)) := by
      have c1 : Continuous (fun p : ℝ × ℝ => ‖F1_r p.1 p.2‖ ^ 2) := hF1_r_c.norm.pow 2
      have c2 : Continuous (fun p : ℝ × ℝ => ‖F1_θ p.1 p.2‖ ^ 2) := hFavg_θ_c.norm.pow 2
      have c3 : Continuous (fun p : ℝ × ℝ => ‖F1 p.1 p.2‖ ^ 2) := hF1_c.norm.pow 2
      fun_prop
    have hcI : Continuous (fun r => ∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) := by
      have hC := continuous_intervalIntegral_of_continuous (a := (0 : ℝ)) (b := π)
        (G := fun r θ => (((((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ : ℝ) : ℂ)))
        (Complex.continuous_ofReal.comp hcontB)
      convert Complex.continuous_re.comp hC using 1
      ext r; rw [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
    exact ⟨((hcI.const_mul _).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
      (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by
        simp [F1, F1_r, F1_θ, hsupp_Favg r hr.le, hsupp_F0 r hr.le, hsupp_Favg_r r hr.le, hsupp_F0_r r hr.le, hsupp_Favg_θ r hr.le]) measurableSet_Ioi⟩
  have hi_r2 : IntegrableOn (fun r => ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
        (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) (Set.Ioi 0) := by
    -- Same integrability via triple integral on (0, R0) × (0, π) × (0, 2π) and zero on Ioi R0!
    rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have htri : Integrable (fun p : ℝ × (ℝ × ℝ) =>
          (((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 + ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) -
            p.1 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2 + (1 / 8 : ℝ) * p.1 ^ 2 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1 +
            (1 / 2 : ℝ) * (‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1)))
          ((volume.restrict (Set.Ioo (0 : ℝ) R0)).prod
            ((volume.restrict (Set.Ioo (0 : ℝ) π)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π))))) := by
        rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
        have hfin : volume (Set.Ioo (0 : ℝ) R0 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) < ⊤ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioo_lt_top (ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top)
        have hcA : Continuous (fun p : ℝ × (ℝ × ℝ) =>
            ((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 + ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) -
             p.1 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2 + (1 / 8 : ℝ) * p.1 ^ 2 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1) := by
          have c1 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2) := hF2_r_c.norm.pow 2
          have c2 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) := hF2_θ_c.norm.pow 2
          have c3 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) := hF2_c.norm.pow 2
          fun_prop
        obtain ⟨BA, hBA⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
          (hcA.continuousOn (s := Set.Icc (0 : ℝ) R0 ×ˢ (Set.Icc (0 : ℝ) π ×ˢ Set.Icc (0 : ℝ) (2 * π))))
        have hcAll : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
            (((1 / 2 : ℝ) * (p.1 ^ 2 * ‖F2_r p.1 p.2.1 p.2.2‖ ^ 2 + ‖F2_θ p.1 p.2.1 p.2.2‖ ^ 2) -
              p.1 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2 + (1 / 8 : ℝ) * p.1 ^ 2 * ‖F2 p.1 p.2.1 p.2.2‖ ^ 2) * Real.sin p.2.1 +
              (1 / 2 : ℝ) * (‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1)))
            (Set.Ioo (0 : ℝ) R0 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ Set.Ioo (0 : ℝ) (2 * π))) :=
          hcA.continuousOn.add (continuousOn_const.mul ((hFφ_c.norm.pow 2).continuousOn.div
            (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn
            (fun p hp => (Real.sin_pos_of_pos_of_lt_pi hp.2.1.1 hp.2.1.2).ne')))
        refine (integrableOn_const hfin.ne (C := max BA 0 + (1 / 2 : ℝ) * (L * R0) ^ 2)).mono'
          (hcAll.aestronglyMeasurable (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))] with p hp
        have hsp := Real.sin_pos_of_pos_of_lt_pi hp.2.1.1 hp.2.1.2
        have hA := (hBA p ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨⟨hp.2.1.1.le, hp.2.1.2.le⟩, ⟨hp.2.2.1.le, hp.2.2.2.le⟩⟩⟩).trans (le_max_left BA 0)
        have hB : ‖(1 / 2 : ℝ) * (‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1)‖ ≤ (1 / 2 : ℝ) * (L * R0) ^ 2 := by
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 : ‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 ≤ (L * p.1) ^ 2 * Real.sin p.2.1 ^ 2 := by
            calc ‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 ≤ (L * p.1 * Real.sin p.2.1) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (hb_F2φ p.1 hp.1.1.le p.2.1 hp.2.1 p.2.2) 2
              _ = (L * p.1) ^ 2 * Real.sin p.2.1 ^ 2 := by ring
          have h2 : ‖F2_φ p.1 p.2.1 p.2.2‖ ^ 2 / Real.sin p.2.1 ≤ (L * p.1) ^ 2 * Real.sin p.2.1 := by rw [div_le_iff₀ hsp]; linarith
          have h3 : (L * p.1) ^ 2 * Real.sin p.2.1 ≤ (L * R0) ^ 2 := by
            have hLp : 0 ≤ L * p.1 := mul_nonneg hL hp.1.1.le
            have hleR : L * p.1 ≤ L * R0 := mul_le_mul_of_nonneg_left hp.1.2.le hL
            calc (L * p.1) ^ 2 * Real.sin p.2.1 ≤ (L * p.1) ^ 2 * 1 := by gcongr; exact Real.sin_le_one _
              _ = (L * p.1) ^ 2 := mul_one _
              _ ≤ (L * R0) ^ 2 := pow_le_pow_left₀ hLp hleR 2
          linarith
        exact (norm_add_le _ _).trans (add_le_add hA hB)
      have hioo : IntegrableOn (fun r => ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
          (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
            (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
            (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) (Set.Ioo 0 R0) := by
        refine htri.integral_prod_left.congr ?_
        filter_upwards [htri.prod_right_ae] with r hr
        rw [integral_prod _ hr]
        simp_rw [intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le h2pi.le, integral_Ioc_eq_integral_Ioo]
      exact hioo.congr_set_ae Ioo_ae_eq_Ioc.symm
    · exact (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by
        simp [F2, F2_r, F2_θ, F2_φ, hsupp_F r hr.le, hsupp_Favg r hr.le, hsupp_Fr r hr.le, hsupp_Favg_r r hr.le,
              hsupp_Fθ r hr.le, hsupp_Favg_θ r hr.le, hsupp_Fφ r hr.le]) measurableSet_Ioi
  rw [h3D_eq, setIntegral_congr_fun measurableSet_Ioi hinner_r,
      integral_add (hi_r0.fun_add hi_r1) hi_r2, integral_add hi_r0 hi_r1, hov_eq]
  -- Rewrite the three Ioi 0 integrals to match hQ0, hQ1, hQ2!
  have h0_eq : (∫ r in Set.Ioi (0 : ℝ), 4 * π * ((1 / 2 : ℝ) * r ^ 2 * ‖F0_r r‖ ^ 2 - r * ‖F0 r‖ ^ 2 + (1 / 8 : ℝ) * r ^ 2 * ‖F0 r‖ ^ 2)) =
      4 * π * ((1 / 2 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0_r r‖ ^ 2) -
        (∫ r in Set.Ioi (0 : ℝ), r * ‖F0 r‖ ^ 2) + (1 / 8 : ℝ) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ‖F0 r‖ ^ 2)) := by
    have j1 : IntegrableOn (fun r => r ^ 2 * ‖F0_r r‖ ^ 2) (Set.Ioi 0) := by
      rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
      exact ⟨(((continuous_pow 2).mul (hF0_r_c.norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
        (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [hsupp_F0_r r hr.le]) measurableSet_Ioi⟩
    have j2 : IntegrableOn (fun r => r * ‖F0 r‖ ^ 2) (Set.Ioi 0) := by
      rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
      exact ⟨((continuous_id.mul (hF0_c.norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
        (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [hsupp_F0 r hr.le]) measurableSet_Ioi⟩
    have j3 : IntegrableOn (fun r => r ^ 2 * ‖F0 r‖ ^ 2) (Set.Ioi 0) := by
      rw [(Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm, integrableOn_union]
      exact ⟨(((continuous_pow 2).mul (hF0_c.norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
        (integrableOn_zero (μ := volume)).congr_fun (fun r hr => by simp [hsupp_F0 r hr.le]) measurableSet_Ioi⟩
    rw [integral_const_mul]
    have hsplit : (fun r => (1 / 2 : ℝ) * r ^ 2 * ‖F0_r r‖ ^ 2 - r * ‖F0 r‖ ^ 2 + (1 / 8 : ℝ) * r ^ 2 * ‖F0 r‖ ^ 2) =
        (fun r => (1 / 2 : ℝ) * (r ^ 2 * ‖F0_r r‖ ^ 2) - r * ‖F0 r‖ ^ 2 + (1 / 8 : ℝ) * (r ^ 2 * ‖F0 r‖ ^ 2)) := by ext r; ring
    rw [hsplit, integral_add ((j1.const_mul (1 / 2 : ℝ)).sub' j2) (j3.const_mul (1 / 8 : ℝ)),
        integral_sub (j1.const_mul (1 / 2 : ℝ)) j2, integral_const_mul, integral_const_mul]
  have h1_eq : (∫ r in Set.Ioi (0 : ℝ), 2 * π * (∫ θ in (0 : ℝ)..π,
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ))) =
      2 * π * (∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) := by
    have hi_r1' : IntegrableOn (fun r => ∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ)) (Set.Ioi 0) :=
      (hi_r1.const_mul (2 * π)⁻¹).congr (Eventually.of_forall fun r => by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ h2pi.ne', one_mul])
    rw [integral_const_mul, intervalIntegral.integral_of_le hR0.le, (Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hi_r1'.mono_set Set.Ioc_subset_Ioi_self)
          (hi_r1'.mono_set (Set.Ioi_subset_Ioi hR0.le))]
    have hz : ∫ r in Set.Ioi R0, ∫ θ in (0 : ℝ)..π,
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) fun r hr => by
        simp [F1, F1_r, F1_θ, hsupp_Favg r hr.le, hsupp_F0 r hr.le, hsupp_Favg_r r hr.le, hsupp_F0_r r hr.le, hsupp_Favg_θ r hr.le],
        integral_zero]
    rw [hz, add_zero]
  have h2_eq : (∫ r in Set.Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
        (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ))) =
      ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
          (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ)) := by
    rw [intervalIntegral.integral_of_le hR0.le, (Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hi_r2.mono_set Set.Ioc_subset_Ioi_self) (hi_r2.mono_set (Set.Ioi_subset_Ioi hR0.le))]
    have hz : ∫ r in Set.Ioi R0, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
          (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
          (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ)) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) fun r hr => by
        simp [F2, F2_r, F2_θ, F2_φ, hsupp_F r hr.le, hsupp_Favg r hr.le, hsupp_Fr r hr.le, hsupp_Favg_r r hr.le,
              hsupp_Fθ r hr.le, hsupp_Favg_θ r hr.le, hsupp_Fφ r hr.le],
        integral_zero]
    rw [hz, add_zero]
  have hQ1' : 0 ≤ ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π,
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F1_r r θ‖ ^ 2 + ‖F1_θ r θ‖ ^ 2) - r * ‖F1 r θ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F1 r θ‖ ^ 2) * Real.sin θ) := hQ1
  have hQ2' : 0 ≤ ∫ r in (0 : ℝ)..R0, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      (((1 / 2 : ℝ) * (r ^ 2 * ‖F2_r r θ φ‖ ^ 2 + ‖F2_θ r θ φ‖ ^ 2) - r * ‖F2 r θ φ‖ ^ 2 +
        (1 / 8 : ℝ) * r ^ 2 * ‖F2 r θ φ‖ ^ 2) * Real.sin θ +
        (1 / 2 : ℝ) * (‖F2_φ r θ φ‖ ^ 2 / Real.sin θ)) := hQ2
  rw [h0_eq, h1_eq, h2_eq]
  linarith [hQ0, mul_nonneg h2pi.le hQ1', hQ2']

/-! ### Section 4: Extension from C¹ compactly supported functions to H¹(ℝ³) (Z = 1) -/

private lemma fatou_nonneg_bound {F : ℕ → E3 → ℝ} {f : E3 → ℝ} {B : ℕ → ℝ} {b : ℝ}
    (hF0 : ∀ n x, 0 ≤ F n x) (hf0 : ∀ x, 0 ≤ f x)
    (hFm : ∀ n, AEMeasurable (F n) volume) (hfi : Integrable f volume)
    (hFi : ∀ n, Integrable (F n) volume)
    (hpt : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hle : ∀ n, ∫ x, F n x ≤ B n) (hB : Tendsto B atTop (𝓝 b)) :
    ∫ x, f x ≤ b := by
  have hb0 : 0 ≤ b := ge_of_tendsto hB (Eventually.of_forall fun n =>
    (integral_nonneg (hF0 n)).trans (hle n))
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal b := by
    calc ∫⁻ x, ENNReal.ofReal (f x)
        ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt] with x hx
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm.le
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x)) atTop :=
          lintegral_liminf_le' fun n => (hFm n).ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal (B n)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hFi n) (Eventually.of_forall (hF0 n))]
          exact ENNReal.ofReal_le_ofReal (hle n)
      _ = ENNReal.ofReal b := ((ENNReal.continuous_ofReal.tendsto b).comp hB).liminf_eq
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf0)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff hb0).mp hlint

set_option maxHeartbeats 800000 in
private lemma inner2_u1_mol_tendsto {f : E3 → ℂ} (hf : MemLp f 2)
    (φ : ℕ → ContDiffBump (0 : E3)) (χ : ContDiffBump (0 : E3))
    (hφ_out : ∀ n, (φ n).rOut = 2 / ((n : ℝ) + 1))
    (hχ_one : χ 0 = 1) :
    let r : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    let v : ℕ → E3 → ℂ := fun n x =>
      χ (r n • x) • ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
    Tendsto (fun n => inner2 u1 (v n)) atTop (𝓝 (inner2 u1 f)) := by
  intro r v
  have hrt : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu1_c : Continuous u1 := by unfold u1; fun_prop
  have hu1_L2 : MemLp u1 2 := u1_memLp_and_norm.1
  -- Rewrite inner2 u1 (v n) = ∫ y, g_n y * f y by Fubini!
  let g : ℕ → E3 → ℂ := fun n y =>
    ∫ t : E3, star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * (((φ n).normed volume t : ℝ) : ℂ)
  have hrew : ∀ n, inner2 u1 (v n) = ∫ y : E3, g n y * f y := by
    intro n
    let η : E3 → ℝ := (φ n).normed volume
    have hη_nn : ∀ t, 0 ≤ η t := (φ n).nonneg_normed
    have hη_int : Integrable η volume := (φ n).integrable_normed
    have hη_c : Continuous η := (φ n).continuous_normed
    have hη_supp : HasCompactSupport η := (φ n).hasCompactSupport_normed
    -- Product integrability of (x, t) ↦ star (u1 x) * χ(r n • x) * η t * f (x - t)
    have hprod_int : Integrable (fun p : E3 × E3 =>
        star (u1 p.1) * ((χ (r n • p.1) : ℝ) : ℂ) * ((η p.2 : ℝ) : ℂ) * f (p.1 - p.2))
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : E3 × E3 =>
          star (u1 p.1) * ((χ (r n • p.1) : ℝ) : ℂ) * ((η p.2 : ℝ) : ℂ) * f (p.1 - p.2))
          (volume.prod volume) := by
        have m1 : Continuous (fun p : E3 × E3 => star (u1 p.1) * ((χ (r n • p.1) : ℝ) : ℂ) * ((η p.2 : ℝ) : ℂ)) :=
          ((Complex.continuous_conj.comp (hu1_c.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp (χ.continuous.comp (continuous_fst.const_smul (r n))))).mul
            (Complex.continuous_ofReal.comp (hη_c.comp continuous_snd))
        have m2 : AEStronglyMeasurable (fun p : E3 × E3 => f (p.1 - p.2)) (volume.prod volume) :=
          hf.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
        exact m1.aestronglyMeasurable.mul m2
      -- Use Fubini-Tonelli bound: ∫ t, η t * ∫ x, ‖u1 x‖ * ‖f (x - t)‖ ≤ ‖u1‖_2 * ‖f‖_2 < ∞!
      have hnorm_int : Integrable (fun p : E3 × E3 => η p.2 * (‖u1 p.1‖ * ‖f (p.1 - p.2)‖)) (volume.prod volume) := by
        have hm_norm : AEStronglyMeasurable (fun p : E3 × E3 => η p.2 * (‖u1 p.1‖ * ‖f (p.1 - p.2)‖)) (volume.prod volume) := by
          have m2 : AEStronglyMeasurable (fun p : E3 × E3 => ‖f (p.1 - p.2)‖) (volume.prod volume) :=
            hf.aestronglyMeasurable.norm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
          exact (hη_c.comp continuous_snd).aestronglyMeasurable.mul
            ((hu1_c.norm.comp continuous_fst).aestronglyMeasurable.mul m2)
        rw [integrable_prod_iff' hm_norm]
        refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
        · have hf_shift : MemLp (fun x => f (x - t)) 2 :=
            hf.comp_measurePreserving (measurePreserving_sub_right volume t)
          exact (hu1_L2.norm.integrable_mul hf_shift.norm).const_mul (η t)
        · have hbound : ∀ t, ∫ x, ‖η t * (‖u1 x‖ * ‖f (x - t)‖)‖ ≤ η t * ((∫ x, ‖u1 x‖ ^ 2) + ∫ x, ‖f x‖ ^ 2) := by
            intro t
            have h1 : ∀ x, ‖η t * (‖u1 x‖ * ‖f (x - t)‖)‖ = η t * (‖u1 x‖ * ‖f (x - t)‖) := fun x =>
              Real.norm_of_nonneg (mul_nonneg (hη_nn t) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
            simp_rw [h1, integral_const_mul]
            refine mul_le_mul_of_nonneg_left ?_ (hη_nn t)
            have hf_shift : MemLp (fun x => f (x - t)) 2 :=
              hf.comp_measurePreserving (measurePreserving_sub_right volume t)
            have h2 : ∫ x, ‖u1 x‖ * ‖f (x - t)‖ ≤ ∫ x, (‖u1 x‖ ^ 2 + ‖f (x - t)‖ ^ 2) := by
              refine integral_mono (hu1_L2.norm.integrable_mul hf_shift.norm)
                ((hu1_L2.norm.integrable_sq).add (hf_shift.norm.integrable_sq)) fun x => ?_
              nlinarith [sq_nonneg (‖u1 x‖ - ‖f (x - t)‖), norm_nonneg (u1 x), norm_nonneg (f (x - t))]
            rw [integral_add hu1_L2.norm.integrable_sq hf_shift.norm.integrable_sq,
                integral_sub_right_eq_self (fun x => ‖f x‖ ^ 2) t] at h2
            exact h2
          have hm_int : AEStronglyMeasurable (fun t => ∫ x, ‖η t * (‖u1 x‖ * ‖f (x - t)‖)‖) volume :=
            (hm_norm.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
          refine (hη_int.mul_const ((∫ x, ‖u1 x‖ ^ 2) + ∫ x, ‖f x‖ ^ 2)).mono' hm_int
            (Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
              exact hbound t)
      refine hnorm_int.mono' hmeas ?_
      refine Eventually.of_forall fun p => ?_
      rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg χ.nonneg, Real.norm_of_nonneg (hη_nn p.2)]
      have hχ1 : χ (r n • p.1) ≤ 1 := χ.le_one
      have hη0 : 0 ≤ η p.2 := hη_nn p.2
      have hle : ‖u1 p.1‖ * χ (r n • p.1) * η p.2 * ‖f (p.1 - p.2)‖ ≤
          ‖u1 p.1‖ * 1 * η p.2 * ‖f (p.1 - p.2)‖ := by gcongr
      linarith
    -- Now compute inner2 u1 (v n) via integral_integral_swap and shift x = y + t!
    unfold inner2
    have hv_eq : ∀ x : E3, star (u1 x) * v n x =
        ∫ t : E3, star (u1 x) * ((χ (r n • x) : ℝ) : ℂ) * ((η t : ℝ) : ℂ) * f (x - t) := by
      intro x
      dsimp only [v, η, convolution, ContinuousLinearMap.lsmul_apply]
      rw [Complex.real_smul, ← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only; rw [Complex.real_smul]; ring
    simp_rw [hv_eq]
    rw [integral_integral_swap hprod_int]
    have hshift_t : ∀ t : E3,
        (∫ x : E3, star (u1 x) * ((χ (r n • x) : ℝ) : ℂ) * ((η t : ℝ) : ℂ) * f (x - t)) =
        ∫ y : E3, star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * ((η t : ℝ) : ℂ) * f y := by
      intro t
      have := integral_add_right_eq_self (μ := volume)
        (fun y : E3 => star (u1 y) * ((χ (r n • y) : ℝ) : ℂ) * ((η t : ℝ) : ℂ) * f (y - t)) t
      simpa [add_sub_cancel_right] using this.symm
    simp_rw [hshift_t]
    have hprod_int2 : Integrable (fun p : E3 × E3 =>
        star (u1 (p.2 + p.1)) * ((χ (r n • (p.2 + p.1)) : ℝ) : ℂ) * ((η p.1 : ℝ) : ℂ) * f p.2)
        (volume.prod volume) := by
      have hm2 : AEStronglyMeasurable (fun p : E3 × E3 =>
          star (u1 (p.2 + p.1)) * ((χ (r n • (p.2 + p.1)) : ℝ) : ℂ) * ((η p.1 : ℝ) : ℂ) * f p.2)
          (volume.prod volume) := by
        have csum : Continuous (fun p : E3 × E3 => p.2 + p.1) := continuous_snd.add continuous_fst
        have m1 : Continuous (fun p : E3 × E3 =>
            star (u1 (p.2 + p.1)) * ((χ (r n • (p.2 + p.1)) : ℝ) : ℂ) * ((η p.1 : ℝ) : ℂ)) :=
          ((Complex.continuous_conj.comp (hu1_c.comp csum)).mul
            (Complex.continuous_ofReal.comp (χ.continuous.comp (csum.const_smul (r n))))).mul
            (Complex.continuous_ofReal.comp (hη_c.comp continuous_fst))
        exact m1.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
      rw [integrable_prod_iff hm2]
      refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
      · have hu_shift : MemLp (fun y => u1 (y + t)) 2 :=
          hu1_L2.comp_measurePreserving (measurePreserving_add_right volume t)
        have hdom_t : Integrable (fun y => η t * (‖u1 (y + t)‖ * ‖f y‖)) volume :=
          (hu_shift.norm.integrable_mul hf.norm).const_mul (η t)
        have csum : Continuous (fun y : E3 => y + t) := continuous_id.add continuous_const
        have m1 : Continuous (fun y : E3 => star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * ((η t : ℝ) : ℂ)) :=
          ((Complex.continuous_conj.comp (hu1_c.comp csum)).mul
            (Complex.continuous_ofReal.comp (χ.continuous.comp (csum.const_smul (r n))))).mul continuous_const
        refine hdom_t.mono' (m1.aestronglyMeasurable.mul hf.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg χ.nonneg, Real.norm_of_nonneg (hη_nn t)]
        have hχ1 : χ (r n • (y + t)) ≤ 1 := χ.le_one
        have hη0 : 0 ≤ η t := hη_nn t
        have hle : ‖u1 (y + t)‖ * χ (r n • (y + t)) * η t * ‖f y‖ ≤ ‖u1 (y + t)‖ * 1 * η t * ‖f y‖ := by gcongr
        linarith
      · refine (hη_int.mul_const ((∫ x, ‖u1 x‖ ^ 2) + ∫ x, ‖f x‖ ^ 2)).mono'
          hm2.norm.integral_prod_right' (Eventually.of_forall fun t => ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
        have hu_shift : MemLp (fun y => u1 (y + t)) 2 :=
          hu1_L2.comp_measurePreserving (measurePreserving_add_right volume t)
        have h1 : ∫ y, ‖star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * ((η t : ℝ) : ℂ) * f y‖ ≤
            ∫ y, η t * (‖u1 (y + t)‖ ^ 2 + ‖f y‖ ^ 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((hu_shift.norm.integrable_sq.add hf.norm.integrable_sq).const_mul (η t)) (Eventually.of_forall fun y => ?_)
          dsimp only
          rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg χ.nonneg, Real.norm_of_nonneg (hη_nn t)]
          have hχ1 : χ (r n • (y + t)) ≤ 1 := χ.le_one
          have hη0 : 0 ≤ η t := hη_nn t
          have hle1 : ‖u1 (y + t)‖ * χ (r n • (y + t)) * η t * ‖f y‖ ≤ η t * (‖u1 (y + t)‖ * ‖f y‖) := by
            have : ‖u1 (y + t)‖ * χ (r n • (y + t)) * η t * ‖f y‖ ≤ ‖u1 (y + t)‖ * 1 * η t * ‖f y‖ := by gcongr
            linarith
          have hle2 : ‖u1 (y + t)‖ * ‖f y‖ ≤ ‖u1 (y + t)‖ ^ 2 + ‖f y‖ ^ 2 := by
            nlinarith [sq_nonneg (‖u1 (y + t)‖ - ‖f y‖), norm_nonneg (u1 (y + t)), norm_nonneg (f y)]
          exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (hη_nn t))
        rw [integral_const_mul, integral_add hu_shift.norm.integrable_sq hf.norm.integrable_sq,
            integral_add_right_eq_self (fun y => ‖u1 y‖ ^ 2) t] at h1
        exact h1
    rw [integral_integral_swap hprod_int2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [g]
    rw [← integral_mul_const]
  simp_rw [hrew]
  -- Dominated convergence for ∫ y, g n y * f y → ∫ y, star (u1 y) * f y!
  have hdom : Integrable (fun y : E3 => Real.exp 2 * (‖u1 y‖ * ‖f y‖)) volume :=
    (hu1_L2.norm.integrable_mul hf.norm).const_mul (Real.exp 2)
  have hg_bound : ∀ n y, ‖g n y‖ ≤ Real.exp 2 * ‖u1 y‖ := by
    intro n y
    have hη_nn : ∀ t, 0 ≤ (φ n).normed volume t := (φ n).nonneg_normed
    have hη_one : ∫ t, (φ n).normed volume t = 1 := (φ n).integral_normed
    have hη_int : Integrable ((φ n).normed volume) volume := (φ n).integrable_normed
    calc ‖g n y‖ ≤ ∫ t : E3, ‖star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * (((φ n).normed volume t : ℝ) : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : E3, (Real.exp 2 * ‖u1 y‖) * (φ n).normed volume t := by
          have hint_l : Integrable (fun t : E3 => ‖star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * (((φ n).normed volume t : ℝ) : ℂ)‖) volume := by
            have h1 : Integrable (fun t : E3 => (Real.exp 2 * ‖u1 y‖) * (φ n).normed volume t) volume :=
              hη_int.const_mul _
            have hcm : Continuous (fun t : E3 => ‖star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * (((φ n).normed volume t : ℝ) : ℂ)‖) := by
              have c0 : Continuous (fun t : E3 => y + t) := continuous_const.add continuous_id
              have c1 : Continuous (fun t : E3 => χ (r n • (y + t))) := χ.continuous.comp (c0.const_smul (r n))
              have c2 : Continuous (fun t : E3 => (φ n).normed volume t) := (φ n).continuous_normed
              exact (((Complex.continuous_conj.comp (hu1_c.comp c0)).mul (Complex.continuous_ofReal.comp c1)).mul
                (Complex.continuous_ofReal.comp c2)).norm
            refine h1.mono' hcm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
            rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_star,
                Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg χ.nonneg, Real.norm_of_nonneg (hη_nn t)]
            by_cases ht : t ∈ Metric.ball (0 : E3) (φ n).rOut
            · rw [Metric.mem_ball, dist_zero_right, hφ_out n] at ht
              have ht2 : ‖t‖ ≤ 2 := ht.le.trans (div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
              have htri : ‖y‖ - 2 ≤ ‖y + t‖ := by
                have := norm_add_le (y + t) (-t); simp only [add_neg_cancel_right, norm_neg] at this; linarith
              have hu_le : ‖u1 (y + t)‖ ≤ Real.exp 2 * ‖u1 y‖ := by
                simp only [u1, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
                rw [show Real.exp 2 * (Real.sqrt (1 / π) * Real.exp (-‖y‖)) = Real.sqrt (1 / π) * Real.exp (2 - ‖y‖) by
                  rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg]]
                exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)
              have hχ0 : 0 ≤ χ (r n • (y + t)) := χ.nonneg
              have hχ1 : χ (r n • (y + t)) ≤ 1 := χ.le_one
              have hη0 : 0 ≤ (φ n).normed volume t := hη_nn t
              calc ‖u1 (y + t)‖ * χ (r n • (y + t)) * (φ n).normed volume t
                  ≤ (Real.exp 2 * ‖u1 y‖) * 1 * (φ n).normed volume t := by gcongr
                _ = Real.exp 2 * ‖u1 y‖ * (φ n).normed volume t := by rw [mul_one]
            · have h0 : (φ n).normed volume t = 0 := by
                rw [(φ n).normed_def t]; simp [(φ n).zero_of_le_dist (le_of_not_gt (by simpa [Metric.mem_ball] using ht))]
              rw [h0, mul_zero, mul_zero]
          refine integral_mono hint_l (hη_int.const_mul _) fun t => ?_
          dsimp only
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg χ.nonneg, Real.norm_of_nonneg (hη_nn t)]
          by_cases ht : t ∈ Metric.ball (0 : E3) (φ n).rOut
          · rw [Metric.mem_ball, dist_zero_right, hφ_out n] at ht
            have ht2 : ‖t‖ ≤ 2 := ht.le.trans (div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
            have htri : ‖y‖ - 2 ≤ ‖y + t‖ := by
              have := norm_add_le (y + t) (-t); simp only [add_neg_cancel_right, norm_neg] at this; linarith
            have hu_le : ‖u1 (y + t)‖ ≤ Real.exp 2 * ‖u1 y‖ := by
              simp only [u1, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
              rw [show Real.exp 2 * (Real.sqrt (1 / π) * Real.exp (-‖y‖)) = Real.sqrt (1 / π) * Real.exp (2 - ‖y‖) by
                rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg]]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)
            have hχ0 : 0 ≤ χ (r n • (y + t)) := χ.nonneg
            have hχ1 : χ (r n • (y + t)) ≤ 1 := χ.le_one
            have hη0 : 0 ≤ (φ n).normed volume t := hη_nn t
            calc ‖u1 (y + t)‖ * χ (r n • (y + t)) * (φ n).normed volume t
                ≤ (Real.exp 2 * ‖u1 y‖) * 1 * (φ n).normed volume t := by gcongr
              _ = Real.exp 2 * ‖u1 y‖ * (φ n).normed volume t := by rw [mul_one]
          · have h0 : (φ n).normed volume t = 0 := by
              rw [(φ n).normed_def t]; simp [(φ n).zero_of_le_dist (le_of_not_gt (by simpa [Metric.mem_ball] using ht))]
            rw [h0, mul_zero, mul_zero]
      _ = Real.exp 2 * ‖u1 y‖ := by rw [integral_const_mul, hη_one, mul_one]
  have hg_tend : ∀ y : E3, Tendsto (fun n => g n y) atTop (𝓝 (star (u1 y))) := by
    intro y
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- By continuity of (t, s) ↦ star (u1 (y + t)) * χ (s • (y + t)) at (0, 0), find δ > 0
    have hcont : ContinuousAt (fun p : E3 × ℝ => star (u1 (y + p.1)) * ((χ (p.2 • (y + p.1)) : ℝ) : ℂ)) (0, 0) := by
      have c1 : Continuous (fun p : E3 × ℝ => star (u1 (y + p.1)) * ((χ (p.2 • (y + p.1)) : ℝ) : ℂ)) := by
        have h1 : Continuous (fun p : E3 × ℝ => y + p.1) := continuous_const.add continuous_fst
        have h2 : Continuous (fun p : E3 × ℝ => p.2 • (y + p.1)) := continuous_snd.smul h1
        exact (Complex.continuous_conj.comp (hu1_c.comp h1)).mul (Complex.continuous_ofReal.comp (χ.continuous.comp h2))
      exact c1.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont (ε / 2) (half_pos hε)
    have hr_ev : ∀ᶠ n in atTop, r n < δ := hrt.eventually (Iio_mem_nhds hδ)
    have hout_ev : ∀ᶠ n in atTop, (φ n).rOut < δ := by
      have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
        have : (fun n => (φ n).rOut) = fun n => 2 * r n := by ext n; rw [hφ_out n, div_eq_mul_inv]
        rw [this]; simpa using hrt.const_mul 2
      exact ht.eventually (Iio_mem_nhds hδ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hr_ev.and hout_ev)
    refine ⟨N, fun n hn => ?_⟩
    have ⟨hrn, houtn⟩ := hN n hn
    have hη_nn : ∀ t, 0 ≤ (φ n).normed volume t := (φ n).nonneg_normed
    have hη_one : ∫ t, (φ n).normed volume t = 1 := (φ n).integral_normed
    have hη_int : Integrable ((φ n).normed volume) volume := (φ n).integrable_normed
    have hdiff_eq : g n y - star (u1 y) =
        ∫ t : E3, (star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) - star (u1 y)) * (((φ n).normed volume t : ℝ) : ℂ) := by
      have hi1 : Integrable (fun t : E3 => star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * (((φ n).normed volume t : ℝ) : ℂ)) volume := by
        have hc : Continuous (fun t : E3 => star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * (((φ n).normed volume t : ℝ) : ℂ)) := by
          have c0 : Continuous (fun t : E3 => y + t) := continuous_const.add continuous_id
          have c1 : Continuous (fun t : E3 => χ (r n • (y + t))) := χ.continuous.comp (c0.const_smul (r n))
          have c2 : Continuous (fun t : E3 => (φ n).normed volume t) := (φ n).continuous_normed
          exact ((Complex.continuous_conj.comp (hu1_c.comp c0)).mul (Complex.continuous_ofReal.comp c1)).mul
            (Complex.continuous_ofReal.comp c2)
        exact hc.integrable_of_hasCompactSupport ((φ n).hasCompactSupport_normed.comp_left Complex.ofReal_zero |>.mul_left)
      have hi2 : Integrable (fun t : E3 => star (u1 y) * (((φ n).normed volume t : ℝ) : ℂ)) volume :=
        (Complex.ofRealCLM.integrable_comp hη_int).const_mul _
      have h2 : ∫ t : E3, star (u1 y) * (((φ n).normed volume t : ℝ) : ℂ) = star (u1 y) := by
        rw [integral_const_mul, integral_complex_ofReal, hη_one, Complex.ofReal_one, mul_one]
      have hsub := integral_sub hi1 hi2
      rw [h2] at hsub
      rw [← hsub]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_); ring
    rw [dist_eq_norm, hdiff_eq]
    have hle : ‖∫ t : E3, (star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) - star (u1 y)) * (((φ n).normed volume t : ℝ) : ℂ)‖ ≤
        ε / 2 := by
      calc _ ≤ ∫ t : E3, ‖(star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) - star (u1 y)) * (((φ n).normed volume t : ℝ) : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t : E3, (ε / 2) * (φ n).normed volume t := by
            have hi_lhs : Integrable (fun t : E3 =>
                ‖(star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) - star (u1 y)) * (((φ n).normed volume t : ℝ) : ℂ)‖) volume := by
              have hc : Continuous (fun t : E3 =>
                  ‖(star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) - star (u1 y)) * (((φ n).normed volume t : ℝ) : ℂ)‖) := by
                have c0 : Continuous (fun t : E3 => y + t) := continuous_const.add continuous_id
                have c1 : Continuous (fun t : E3 => χ (r n • (y + t))) := χ.continuous.comp (c0.const_smul (r n))
                have c2 : Continuous (fun t : E3 => (φ n).normed volume t) := (φ n).continuous_normed
                exact ((((Complex.continuous_conj.comp (hu1_c.comp c0)).mul (Complex.continuous_ofReal.comp c1)).sub continuous_const).mul
                  (Complex.continuous_ofReal.comp c2)).norm
              exact hc.integrable_of_hasCompactSupport
                (((φ n).hasCompactSupport_normed.comp_left Complex.ofReal_zero |>.mul_left).norm)
            refine integral_mono hi_lhs (hη_int.const_mul _) fun t => ?_
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_nn t)]
            by_cases ht : t ∈ Metric.ball (0 : E3) (φ n).rOut
            · rw [Metric.mem_ball, dist_zero_right] at ht
              have hd : dist (t, r n) ((0 : E3), (0 : ℝ)) < δ := by
                rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_of_nonneg (by positivity : 0 ≤ r n)]
                exact max_lt (ht.trans houtn) hrn
              have hb := hball hd
              simp only [add_zero, zero_smul, hχ_one, Complex.ofReal_one, mul_one, dist_eq_norm] at hb
              exact mul_le_mul_of_nonneg_right hb.le (hη_nn t)
            · have h0 : (φ n).normed volume t = 0 := by
                rw [(φ n).normed_def t]; simp [(φ n).zero_of_le_dist (le_of_not_gt (by simpa [Metric.mem_ball] using ht))]
              rw [h0, mul_zero, mul_zero]
        _ = ε / 2 := by rw [integral_const_mul, hη_one, mul_one]
    linarith
  have hg_meas : ∀ n, AEStronglyMeasurable (fun y => g n y * f y) volume := fun n => by
    have hgc : Continuous (g n) := by
      -- g n is continuous because it is convolution with compactly supported η
      refine continuous_of_dominated
        (F := fun y t => star (u1 (y + t)) * ((χ (r n • (y + t)) : ℝ) : ℂ) * (((φ n).normed volume t : ℝ) : ℂ))
        (bound := fun t => Real.sqrt (1 / π) * (φ n).normed volume t)
        (fun y => by
          have c1 : Continuous (fun t : E3 => y + t) := continuous_const.add continuous_id
          have c2 : Continuous (fun t : E3 => χ (r n • (y + t))) := χ.continuous.comp (c1.const_smul (r n))
          have c3 : Continuous (fun t : E3 => (φ n).normed volume t) := (φ n).continuous_normed
          exact (((Complex.continuous_conj.comp (hu1_c.comp c1)).mul (Complex.continuous_ofReal.comp c2)).mul
            (Complex.continuous_ofReal.comp c3)).aestronglyMeasurable)
        (fun y => Eventually.of_forall fun t => ?_)
        ((φ n).integrable_normed.const_mul _)
        (Eventually.of_forall fun t => by
          have c1 : Continuous (fun y : E3 => y + t) := continuous_id.add continuous_const
          have c2 : Continuous (fun y : E3 => χ (r n • (y + t))) := χ.continuous.comp (c1.const_smul (r n))
          exact ((Complex.continuous_conj.comp (hu1_c.comp c1)).mul (Complex.continuous_ofReal.comp c2)).mul continuous_const)
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg χ.nonneg, Real.norm_of_nonneg ((φ n).nonneg_normed t)]
      have hu1_le : ‖u1 (y + t)‖ ≤ Real.sqrt (1 / π) := by
        simp only [u1, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [norm_nonneg (y + t)]))
      have hχ0 : 0 ≤ χ (r n • (y + t)) := χ.nonneg
      have hχ1 : χ (r n • (y + t)) ≤ 1 := χ.le_one
      have hη0 : 0 ≤ (φ n).normed volume t := (φ n).nonneg_normed t
      calc ‖u1 (y + t)‖ * χ (r n • (y + t)) * (φ n).normed volume t
          ≤ Real.sqrt (1 / π) * 1 * (φ n).normed volume t := by gcongr
        _ = Real.sqrt (1 / π) * (φ n).normed volume t := by rw [mul_one]
    exact hgc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  exact tendsto_integral_of_dominated_convergence (fun y => Real.exp 2 * (‖u1 y‖ * ‖f y‖))
    hg_meas hdom (fun n => Eventually.of_forall fun y => by
      rw [norm_mul]; have := hg_bound n y; nlinarith [norm_nonneg (f y)])
    (Eventually.of_forall fun y => (hg_tend y).mul tendsto_const_nhds)

-- Z = 1 hydrogen spectral gap for all f ∈ H¹(ℝ³)
set_option maxHeartbeats 800000 in
private lemma gap_H1_one {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hf : MemLp f 2) (hg : ∀ a, MemLp (g a) 2) (hfg : IsWeakGrad f g) :
    0 ≤ (1 / 2 : ℝ) * dirichlet f - (∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (1 / 8 : ℝ) * (inner2 f f).re + (3 / 8 : ℝ) * ‖inner2 u1 f‖ ^ 2 := by
  let φ : ℕ → ContDiffBump (0 : E3) := fun n =>
    ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity, by gcongr; norm_num⟩
  let χ : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, by norm_num⟩
  have hχ1 : ContDiff ℝ 1 χ := χ.contDiff
  have hχ_zero : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
  obtain ⟨K0, hK0⟩ := (hχ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  set K := max K0 0
  have hK : ∀ x : E3, ‖fderiv ℝ χ x‖ ≤ K := fun x => (hK0 x).trans (le_max_left _ _)
  let r : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have r0 : ∀ n, 0 < r n := fun n => by positivity
  have r1 : ∀ n, r n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrt : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let mol : ℕ → (E3 → ℂ) → E3 → ℂ := fun n h =>
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  let w : ℕ → E3 → ℂ := fun n => mol n f
  let v : ℕ → E3 → ℂ := fun n x => χ (r n • x) • w n x
  have hw1 : ∀ n, ContDiff ℝ 1 (w n) := fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ n).contDiff_normed (hf.locallyIntegrable (by norm_num))
  have hv1 : ∀ n, ContDiff ℝ 1 (v n) := fun n =>
    (hχ1.comp (contDiff_const_smul (r n))).smul (hw1 n)
  have hv_cs : ∀ n, HasCompactSupport (v n) := fun n =>
    (χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (r n) (r0 n).ne')).smul_right
  have hw_fderiv : ∀ n x (a : Fin 3), fderiv ℝ (w n) x (EuclideanSpace.single a 1) = mol n (g a) x := by
    intro n x a
    have h1 := bump_conv_hasDerivAt_coord (φ n) ⟨hf, hg, hfg⟩ a x
    have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single a (1 : ℝ))
        (EuclideanSpace.single a (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single a (1 : ℝ))).const_add x
    have h2 : HasDerivAt (fun t : ℝ => w n (x + t • EuclideanSpace.single a (1 : ℝ)))
        (fderiv ℝ (w n) x (EuclideanSpace.single a (1 : ℝ))) 0 := by
      have hfd : HasFDerivAt (w n) (fderiv ℝ (w n) x) (x + (0 : ℝ) • EuclideanSpace.single a (1 : ℝ)) := by
        simpa only [zero_smul, add_zero] using ((hw1 n).differentiable one_ne_zero x).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hline
    exact h2.unique h1
  -- Bounds on ‖v n‖_2^2 and ∫ ∑ ‖∂_a (v n)‖^2
  have hv_mass : ∀ n, ∫ x : E3, ‖v n x‖ ^ 2 ≤ ∫ x : E3, ‖f x‖ ^ 2 := by
    intro n
    have ⟨hw_L2, hw_le⟩ := bump_conv_memLp_and_norm_sq_le (φ n) hf
    refine le_trans ?_ hw_le
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hw_L2.norm.integrable_sq
      (Eventually.of_forall fun x => ?_)
    have hle : ‖v n x‖ ≤ ‖w n x‖ := by
      change ‖χ (r n • x) • w n x‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hv_grad : ∀ n, ∫ x : E3, (∑ a : Fin 3, ‖fderiv ℝ (v n) x (EuclideanSpace.single a 1)‖ ^ 2) ≤
      (1 + r n) * (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2) + 6 * K ^ 2 * r n * (∫ x : E3, ‖f x‖ ^ 2) := by
    intro n
    have hd : ∀ x (a : Fin 3), fderiv ℝ (v n) x (EuclideanSpace.single a 1) =
        χ (r n • x) • mol n (g a) x + (r n * fderiv ℝ χ (r n • x) (EuclideanSpace.single a 1)) • w n x := by
      intro x a
      have d1 : HasFDerivAt (fun x : E3 => χ (r n • x)) (r n • fderiv ℝ χ (r n • x)) x := by
        have h := ((hχ1.differentiable one_ne_zero (r n • x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul (r n))
        have e : r n • fderiv ℝ χ (r n • x) = (fderiv ℝ χ (r n • x)).comp (r n • ContinuousLinearMap.id ℝ E3) := by
          rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
        rwa [e]
      have d3' : HasFDerivAt (v n) _ x := d1.smul ((hw1 n).differentiable one_ne_zero x).hasFDerivAt
      rw [d3'.fderiv, ← hw_fderiv n x a]; simp [w]
    have hpt : ∀ x, (∑ a : Fin 3, ‖fderiv ℝ (v n) x (EuclideanSpace.single a 1)‖ ^ 2) ≤
        (1 + r n) * (∑ a : Fin 3, ‖mol n (g a) x‖ ^ 2) + 6 * K ^ 2 * r n * ‖w n x‖ ^ 2 := by
      intro x
      have h1 : ∀ a : Fin 3, ‖fderiv ℝ (v n) x (EuclideanSpace.single a 1)‖ ^ 2 ≤
          (1 + r n) * ‖mol n (g a) x‖ ^ 2 + 2 * K ^ 2 * r n * ‖w n x‖ ^ 2 := by
        intro a
        have hb : ‖fderiv ℝ (v n) x (EuclideanSpace.single a 1)‖ ≤ ‖mol n (g a) x‖ + r n * (K * ‖w n x‖) := by
          rw [hd x a]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
            exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
          · rw [norm_smul, norm_mul, Real.norm_of_nonneg (r0 n).le, mul_assoc]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (r0 n).le
            refine ((fderiv ℝ χ (r n • x)).le_opNorm _).trans ?_
            rw [EuclideanSpace.norm_single, norm_one, mul_one]; exact hK _
        set m := ‖mol n (g a) x‖; set t := K * ‖w n x‖
        have e : 2 * K ^ 2 * r n * ‖w n x‖ ^ 2 = 2 * r n * t ^ 2 := by simp only [t]; ring
        rw [e]
        refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
        nlinarith [mul_nonneg (r0 n).le (sq_nonneg (m - t)),
                   mul_nonneg (mul_nonneg (r0 n).le (sub_nonneg.mpr (r1 n))) (sq_nonneg t)]
      calc ∑ a : Fin 3, ‖fderiv ℝ (v n) x (EuclideanSpace.single a 1)‖ ^ 2
          ≤ ∑ a : Fin 3, ((1 + r n) * ‖mol n (g a) x‖ ^ 2 + 2 * K ^ 2 * r n * ‖w n x‖ ^ 2) :=
            Finset.sum_le_sum fun a _ => h1 a
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have i1 : ∀ a ∈ (Finset.univ : Finset (Fin 3)), Integrable (fun x => ‖mol n (g a) x‖ ^ 2) volume :=
      fun a _ => (bump_conv_memLp_and_norm_sq_le (φ n) (hg a)).1.norm.integrable_sq
    have i2 : Integrable (fun x => ‖w n x‖ ^ 2) volume := (bump_conv_memLp_and_norm_sq_le (φ n) hf).1.norm.integrable_sq
    calc ∫ x, ∑ a : Fin 3, ‖fderiv ℝ (v n) x (EuclideanSpace.single a 1)‖ ^ 2
        ≤ ∫ x, ((1 + r n) * (∑ a : Fin 3, ‖mol n (g a) x‖ ^ 2) + 6 * K ^ 2 * r n * ‖w n x‖ ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (((integrable_finsetSum _ i1).const_mul (1 + r n)).fun_add (i2.const_mul (6 * K ^ 2 * r n))) (Eventually.of_forall hpt)
      _ = (1 + r n) * (∑ a : Fin 3, ∫ x, ‖mol n (g a) x‖ ^ 2) + 6 * K ^ 2 * r n * (∫ x, ‖w n x‖ ^ 2) := by
          rw [integral_add ((integrable_finsetSum _ i1).const_mul (1 + r n)) (i2.const_mul (6 * K ^ 2 * r n)),
              integral_const_mul, integral_const_mul, integral_finsetSum _ i1]
      _ ≤ (1 + r n) * (∑ a : Fin 3, ∫ x, ‖g a x‖ ^ 2) + 6 * K ^ 2 * r n * (∫ x, ‖f x‖ ^ 2) := by
          have h1 : ∑ a : Fin 3, ∫ x, ‖mol n (g a) x‖ ^ 2 ≤ ∑ a : Fin 3, ∫ x, ‖g a x‖ ^ 2 :=
            Finset.sum_le_sum fun a _ => (bump_conv_memLp_and_norm_sq_le (φ n) (hg a)).2
          have h2 : ∫ x, ‖w n x‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 := (bump_conv_memLp_and_norm_sq_le (φ n) hf).2
          have hrp := (r0 n).le
          gcongr
  -- Pointwise a.e. convergence v n x → f x
  have hv_ae : ∀ᵐ x : E3, Tendsto (fun n => v n x) atTop (𝓝 (f x)) := by
    have ho : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
      have : (fun n => (φ n).rOut) = fun n => 2 * r n := by ext n; change 2 / ((n : ℝ) + 1) = _; rw [div_eq_mul_inv]
      rw [this]; simpa using hrt.const_mul 2
    have ha := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure E3)) (φ := φ) (K := 2) ho
      (Eventually.of_forall fun n => by change 2 / ((n : ℝ) + 1) ≤ 2 * (1 / ((n : ℝ) + 1)); rw [mul_one_div])
      (hf.locallyIntegrable (by norm_num))
    filter_upwards [ha] with x hx
    have hc : Tendsto (fun n => χ (r n • x)) atTop (𝓝 1) := by
      rw [← hχ_zero]; exact (χ.continuous.tendsto 0).comp (by simpa using hrt.smul_const x)
    simpa only [one_smul] using hc.smul hx
  -- Convergence of inner2 u1 (v n) → inner2 u1 f
  have hov_t : Tendsto (fun n => ‖inner2 u1 (v n)‖ ^ 2) atTop (𝓝 (‖inner2 u1 f‖ ^ 2)) :=
    ((inner2_u1_mol_tendsto hf φ χ (fun _ => rfl) hχ_zero).norm).pow 2
  -- Apply Fatou to F n x = (1 / ‖x‖) * ‖v n x‖^2!
  let B : ℕ → ℝ := fun n =>
    (1 / 2 : ℝ) * ((1 + r n) * (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2) + 6 * K ^ 2 * r n * (∫ x : E3, ‖f x‖ ^ 2)) +
    (1 / 8 : ℝ) * (∫ x : E3, ‖f x‖ ^ 2) + (3 / 8 : ℝ) * ‖inner2 u1 (v n)‖ ^ 2
  have hB_tend : Tendsto B atTop (𝓝
      ((1 / 2 : ℝ) * (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2) +
       (1 / 8 : ℝ) * (∫ x : E3, ‖f x‖ ^ 2) + (3 / 8 : ℝ) * ‖inner2 u1 f‖ ^ 2)) := by
    have h1 : Tendsto (fun n => (1 + r n) * (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2) +
        6 * K ^ 2 * r n * (∫ x : E3, ‖f x‖ ^ 2)) atTop (𝓝 (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2)) := by
      have ha : Tendsto (fun n => (1 + r n) * (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2)) atTop
          (𝓝 ((1 + 0) * (∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2))) :=
        (tendsto_const_nhds.add hrt).mul_const _
      have hb : Tendsto (fun n => 6 * K ^ 2 * r n * (∫ x : E3, ‖f x‖ ^ 2)) atTop (𝓝 0) := by
        simpa using ((hrt.const_mul (6 * K ^ 2)).mul_const (∫ x : E3, ‖f x‖ ^ 2))
      simpa using ha.add hb
    exact ((h1.const_mul (1 / 2 : ℝ)).add tendsto_const_nhds).add (hov_t.const_mul (3 / 8 : ℝ))
  have hFi : ∀ n, Integrable (fun x : E3 => (1 : ℝ) / ‖x‖ * ‖v n x‖ ^ 2) volume := by
    intro n
    have hv_wg : IsWeakGrad (v n) (fun a x => fderiv ℝ (v n) x (EuclideanSpace.single a 1)) := by
      intro ψ hψ hψs a
      -- By integration by parts on compactly supported C¹ functions (proved in R1)!
      have hre : (∫ x, v n x * (fderiv ℝ ψ x (EuclideanSpace.single a 1) : ℂ)) +
          (∫ x, fderiv ℝ (v n) x (EuclideanSpace.single a 1) * (ψ x : ℂ)) = 0 := by
        have hi1 : Integrable (fun x => v n x * (fderiv ℝ ψ x (EuclideanSpace.single a 1) : ℂ)) volume :=
          ((hv1 n).continuous.mul (Complex.continuous_ofReal.comp ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const))).integrable_of_hasCompactSupport
            ((hv_cs n).mul_right)
        have hi2 : Integrable (fun x => fderiv ℝ (v n) x (EuclideanSpace.single a 1) * (ψ x : ℂ)) volume :=
          ((((hv1 n).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            (Complex.continuous_ofReal.comp hψ.continuous)).integrable_of_hasCompactSupport
            ((hψs.comp_left Complex.ofReal_zero).mul_left)
        rw [← integral_add hi1 hi2]
        have hcomp : ∀ (L : ℂ →L[ℝ] ℝ), ∫ x, L (v n x * (fderiv ℝ ψ x (EuclideanSpace.single a 1) : ℂ) +
            fderiv ℝ (v n) x (EuclideanSpace.single a 1) * (ψ x : ℂ)) = 0 := by
          intro L
          refine integral_eq_zero_of_partial_hasDerivAt a
            (F := fun x => L (v n x * (ψ x : ℂ)))
            (dF := fun x => L (v n x * (fderiv ℝ ψ x (EuclideanSpace.single a 1) : ℂ) +
              fderiv ℝ (v n) x (EuclideanSpace.single a 1) * (ψ x : ℂ)))
            (by
              have hc := L.continuous.comp ((hv1 n).continuous.mul (Complex.continuous_ofReal.comp hψ.continuous))
              exact hc.integrable_of_hasCompactSupport ((hv_cs n).mul_right.comp_left (map_zero L)))
            (L.integrable_comp (hi1.fun_add hi2))
            (fun x => by
              have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single a (1 : ℝ))
                  (EuclideanSpace.single a (1 : ℝ)) 0 := by
                simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single a (1 : ℝ))).const_add x
              have dv : HasDerivAt (fun t : ℝ => v n (x + t • EuclideanSpace.single a (1 : ℝ)))
                  (fderiv ℝ (v n) x (EuclideanSpace.single a (1 : ℝ))) 0 := by
                have hfd : HasFDerivAt (v n) (fderiv ℝ (v n) x) (x + (0 : ℝ) • EuclideanSpace.single a (1 : ℝ)) := by
                  simpa only [zero_smul, add_zero] using ((hv1 n).differentiable one_ne_zero x).hasFDerivAt
                exact hfd.comp_hasDerivAt 0 hline
              have dψ : HasDerivAt (fun t : ℝ => (ψ (x + t • EuclideanSpace.single a (1 : ℝ)) : ℂ))
                  ((fderiv ℝ ψ x (EuclideanSpace.single a (1 : ℝ)) : ℂ)) 0 := by
                have hψd : HasDerivAt (fun t : ℝ => ψ (x + t • EuclideanSpace.single a (1 : ℝ)))
                    (fderiv ℝ ψ x (EuclideanSpace.single a (1 : ℝ))) 0 := by
                  have hfd : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • EuclideanSpace.single a (1 : ℝ)) := by
                    simpa only [zero_smul, add_zero] using (hψ.differentiable one_ne_zero x).hasFDerivAt
                  exact hfd.comp_hasDerivAt 0 hline
                exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hψd).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
              have hmul := (dv.mul dψ).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
              have hL := (L.hasFDerivAt.comp_hasDerivAt 0 hmul).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
              exact hL.congr_deriv (by simp only [zero_smul, add_zero, add_comm]))
        apply Complex.ext
        · rw [Complex.zero_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hi1.fun_add hi2)]
          exact hcomp Complex.reCLM
        · rw [Complex.zero_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hi1.fun_add hi2)]
          exact hcomp Complex.imCLM
      exact eq_neg_of_add_eq_zero_left hre
    have hv_L2 : MemLp (v n) 2 := (hv1 n).continuous.memLp_of_hasCompactSupport (hv_cs n)
    have hdv_L2 : ∀ a, MemLp (fun x => fderiv ℝ (v n) x (EuclideanSpace.single a 1)) 2 := fun a =>
      (((hv1 n).continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact ((hv_cs n).fderiv ℝ).isCompact fun x hx =>
          subset_tsupport _ (Function.mem_support.mpr fun h0 => hx (by simp [h0])))
    have hh := (coulomb_grad_bound ⟨hv_L2, hdv_L2, hv_wg⟩ 0).1
    simp only [sub_zero] at hh
    exact hh.congr (Eventually.of_forall fun x => by ring)
  have hf_att_int : Integrable (fun x : E3 => (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) volume := by
    have hh := (coulomb_grad_bound ⟨hf, hg, hfg⟩ 0).1
    simp only [sub_zero] at hh
    exact hh.congr (Eventually.of_forall fun x => by ring)
  have hfatou := fatou_nonneg_bound
    (F := fun n x => (1 : ℝ) / ‖x‖ * ‖v n x‖ ^ 2)
    (f := fun x => (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2)
    (fun n x => by positivity) (fun x => by positivity)
    (fun n => (hFi n).aestronglyMeasurable.aemeasurable) hf_att_int hFi
    (by filter_upwards [hv_ae] with x hx; exact ((hx.norm.pow 2).const_mul ((1 : ℝ) / ‖x‖)))
    (fun n => by
      have hgap := gap_smooth_compact (hv1 n) (hv_cs n)
      have hm := hv_mass n
      have hgr := hv_grad n
      dsimp only [B]; linarith)
    hB_tend
  have hdir : dirichlet f = ∑ a : Fin 3, ∫ x : E3, ‖g a x‖ ^ 2 := by
    rw [he_dir hf hg hfg]; simp_rw [inner_self_mass, Complex.ofReal_re]
  rw [hdir, inner_self_mass, Complex.ofReal_re]
  linarith

/-! ### Section 5: Scaling from Z = 1 to general nuclear charge Z ≥ 2 -/

private lemma gap_H1_Z (Z : ℕ) (hZ : 2 ≤ Z) :
    let u := fun x : E3 => ((Real.sqrt ((Z : ℝ) ^ 3 / π) * Real.exp (-(Z : ℝ) * ‖x‖) : ℝ) : ℂ)
    MemLp u 2 ∧ inner2 u u = 1 ∧
    ∀ f : E3 → ℂ, (MemLp f 2 ∧ ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g) →
      0 ≤ ((1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (Z : ℝ) ^ 2 / 8 * (inner2 f f).re +
        3 * (Z : ℝ) ^ 2 / 8 * ‖inner2 u f‖ ^ 2 := by
  intro u
  have hZp : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hZne : (Z : ℝ) ≠ 0 := hZp.ne'
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hu_scale : ∀ x : E3, u x = ((Real.sqrt ((Z : ℝ) ^ 3) : ℝ) : ℂ) * u1 ((Z : ℝ) • x) := by
    intro x
    simp only [u, u1, norm_smul, Real.norm_of_nonneg hZp.le]
    have h1 : Real.sqrt ((Z : ℝ) ^ 3 / π) = Real.sqrt ((Z : ℝ) ^ 3) * Real.sqrt (1 / π) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (Z : ℝ) ^ 3), mul_one_div]
    rw [h1, neg_mul]; push_cast; ring
  have hu_cont : Continuous u := by unfold u; fun_prop
  have hu_norm_sq : ∫ x : E3, ‖u x‖ ^ 2 = 1 := by
    have hpt : (fun x : E3 => ‖u x‖ ^ 2) = fun x => (Z : ℝ) ^ 3 * ‖u1 ((Z : ℝ) • x)‖ ^ 2 := by
      ext x
      rw [hu_scale x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Z : ℝ) ^ 3)]
    rw [hpt, integral_const_mul, Measure.integral_comp_smul (μ := volume) (fun x => ‖u1 x‖ ^ 2) (Z : ℝ), hdim,
        smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hZp 3))]
    have hu1_1 : ∫ x : E3, ‖u1 x‖ ^ 2 = 1 := by
      have h := u1_memLp_and_norm.2; rw [inner_self_mass] at h; exact Complex.ofReal_injective h
    rw [hu1_1, mul_one, mul_inv_cancel₀ (pow_ne_zero 3 hZne)]
  have hu_L2 : MemLp u 2 := by
    rw [memLp_two_iff_integrable_sq_norm hu_cont.aestronglyMeasurable]
    have hpt : (fun x : E3 => ‖u x‖ ^ 2) = fun x => (Z : ℝ) ^ 3 * ‖u1 ((Z : ℝ) • x)‖ ^ 2 := by
      ext x
      rw [hu_scale x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Z : ℝ) ^ 3)]
    rw [hpt]
    exact (u1_memLp_and_norm.1.norm.integrable_sq.comp_smul hZne).const_mul ((Z : ℝ) ^ 3)
  refine ⟨hu_L2, by rw [inner_self_mass, hu_norm_sq, Complex.ofReal_one], ?_⟩
  rintro f ⟨hf, g, hg, hfg⟩
  -- Rescale h(y) = f(Z⁻¹ • y), k_a(y) = Z⁻¹ * g_a(Z⁻¹ • y)
  let h : E3 → ℂ := fun y => f ((Z : ℝ)⁻¹ • y)
  let k : Fin 3 → E3 → ℂ := fun a y => (((Z : ℝ)⁻¹ : ℝ) : ℂ) * g a ((Z : ℝ)⁻¹ • y)
  have hh_L2 : MemLp h 2 := by
    have hmeas : AEStronglyMeasurable h volume :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hZne))
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    exact hf.norm.integrable_sq.comp_smul (inv_ne_zero hZne)
  have hk_L2 : ∀ a, MemLp (k a) 2 := fun a => by
    have hmeas : AEStronglyMeasurable (fun y => g a ((Z : ℝ)⁻¹ • y)) volume :=
      (hg a).aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hZne))
    have h1 : MemLp (fun y => g a ((Z : ℝ)⁻¹ • y)) 2 :=
      (memLp_two_iff_integrable_sq_norm hmeas).mpr ((hg a).norm.integrable_sq.comp_smul (inv_ne_zero hZne))
    exact h1.const_mul _
  have hhk : IsWeakGrad h k := by
    intro ψ hψ hψs a
    let ψZ : E3 → ℝ := fun x => ψ ((Z : ℝ) • x)
    have hψZ_cd : ContDiff ℝ 1 ψZ := hψ.comp (contDiff_const_smul (Z : ℝ))
    have hψZ_cs : HasCompactSupport ψZ := hψs.comp_homeomorph (Homeomorph.smulOfNeZero (Z : ℝ) hZne)
    have hψZ_df : ∀ x : E3, fderiv ℝ ψZ x (EuclideanSpace.single a 1) =
        (Z : ℝ) * fderiv ℝ ψ ((Z : ℝ) • x) (EuclideanSpace.single a 1) := by
      intro x
      have hd : HasFDerivAt ψZ
          ((fderiv ℝ ψ ((Z : ℝ) • x)).comp ((Z : ℝ) • ContinuousLinearMap.id ℝ E3)) x :=
        (hψ.differentiable one_ne_zero ((Z : ℝ) • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (Z : ℝ))
      rw [hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    have hwg := hfg ψZ hψZ_cd hψZ_cs a
    simp_rw [hψZ_df] at hwg
    have hL : (∫ y : E3, h y * (fderiv ℝ ψ y (EuclideanSpace.single a 1) : ℂ)) =
        ((Z : ℝ) ^ 2 : ℂ) * (∫ x : E3, f x * (((Z : ℝ) * fderiv ℝ ψ ((Z : ℝ) • x) (EuclideanSpace.single a 1) : ℝ) : ℂ)) := by
      have hsub := Measure.integral_comp_inv_smul (μ := volume)
        (fun y : E3 => f y * (fderiv ℝ ψ ((Z : ℝ) • y) (EuclideanSpace.single a 1) : ℂ)) (Z : ℝ)
      simp only [hdim, smul_inv_smul₀ hZne, abs_of_pos (pow_pos hZp 3), Complex.real_smul] at hsub
      change (∫ y : E3, f ((Z : ℝ)⁻¹ • y) * (fderiv ℝ ψ y (EuclideanSpace.single a 1) : ℂ)) = _
      rw [hsub]
      have hpull : (∫ x : E3, f x * (((Z : ℝ) * fderiv ℝ ψ ((Z : ℝ) • x) (EuclideanSpace.single a 1) : ℝ) : ℂ)) =
          (Z : ℂ) * ∫ x : E3, f x * (fderiv ℝ ψ ((Z : ℝ) • x) (EuclideanSpace.single a 1) : ℂ) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_); push_cast; ring
      rw [hpull]; push_cast; ring
    have hR : (∫ y : E3, k a y * (ψ y : ℂ)) =
        ((Z : ℝ) ^ 2 : ℂ) * (∫ x : E3, g a x * (ψZ x : ℂ)) := by
      have hsub := Measure.integral_comp_inv_smul (μ := volume)
        (fun x : E3 => g a x * (ψ ((Z : ℝ) • x) : ℂ)) (Z : ℝ)
      simp only [hdim, smul_inv_smul₀ hZne, abs_of_pos (pow_pos hZp 3), Complex.real_smul] at hsub
      dsimp only [k, ψZ]
      have hrew : (fun y : E3 => (((Z : ℝ)⁻¹ : ℝ) : ℂ) * g a ((Z : ℝ)⁻¹ • y) * (ψ y : ℂ)) =
          fun y => (((Z : ℝ)⁻¹ : ℝ) : ℂ) * (g a ((Z : ℝ)⁻¹ • y) * (ψ y : ℂ)) := by
        ext y; ring
      rw [hrew, integral_const_mul, hsub]
      have hZneC : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZne
      push_cast; field_simp
    rw [hL, hR, hwg]; ring
  -- Apply gap_H1_one to (h, k) and scale back!
  have h1 := gap_H1_one hh_L2 hk_L2 hhk
  have hdir_h : dirichlet h = (Z : ℝ) * dirichlet f := by
    rw [he_dir hh_L2 hk_L2 hhk, he_dir hf hg hfg]
    simp_rw [inner_self_mass, Complex.ofReal_re]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpt : (fun y : E3 => ‖k a y‖ ^ 2) = fun y => (Z : ℝ)⁻¹ ^ 2 * ‖g a ((Z : ℝ)⁻¹ • y)‖ ^ 2 := by
      ext y; simp [k, mul_pow]
    rw [hpt, integral_const_mul, Measure.integral_comp_inv_smul (μ := volume) (fun x => ‖g a x‖ ^ 2) (Z : ℝ),
        hdim, smul_eq_mul, abs_of_pos (pow_pos hZp 3)]
    field_simp
  have hatt_h : (∫ y : E3, (1 : ℝ) / ‖y‖ * ‖h y‖ ^ 2) = (Z : ℝ) * (∫ x : E3, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) := by
    have hpt : (fun y : E3 => (1 : ℝ) / ‖y‖ * ‖h y‖ ^ 2) =
        fun y => (Z : ℝ)⁻¹ * ((1 : ℝ) / ‖(Z : ℝ)⁻¹ • y‖ * ‖f ((Z : ℝ)⁻¹ • y)‖ ^ 2) := by
      ext y
      simp only [h, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZp.le)]
      by_cases hy : ‖y‖ = 0
      · simp [hy]
      · field_simp
    rw [hpt, integral_const_mul, Measure.integral_comp_inv_smul (μ := volume) (fun x => (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2) (Z : ℝ),
        hdim, smul_eq_mul, abs_of_pos (pow_pos hZp 3)]
    have hpull : (∫ x : E3, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) = (Z : ℝ) * ∫ x : E3, (1 : ℝ) / ‖x‖ * ‖f x‖ ^ 2 := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x => ?_); ring
    rw [hpull]; field_simp
  have hmass_h : (inner2 h h).re = (Z : ℝ) ^ 3 * (inner2 f f).re := by
    rw [inner_self_mass, inner_self_mass, Complex.ofReal_re, Complex.ofReal_re]
    have := Measure.integral_comp_inv_smul (μ := volume) (fun x : E3 => ‖f x‖ ^ 2) (Z : ℝ)
    simpa [h, hdim, abs_of_pos (pow_pos hZp 3)] using this
  have hov_h : ‖inner2 u1 h‖ ^ 2 = (Z : ℝ) ^ 3 * ‖inner2 u f‖ ^ 2 := by
    unfold inner2
    have hsub := Measure.integral_comp_inv_smul (μ := volume) (fun x : E3 => star (u1 ((Z : ℝ) • x)) * f x) (Z : ℝ)
    simp only [hdim, smul_inv_smul₀ hZne, abs_of_pos (pow_pos hZp 3), Complex.real_smul] at hsub
    change ‖∫ y : E3, star (u1 y) * f ((Z : ℝ)⁻¹ • y)‖ ^ 2 = _
    rw [hsub]
    have huf : (∫ x : E3, star (u x) * f x) =
        ((Real.sqrt ((Z : ℝ) ^ 3) : ℝ) : ℂ) * ∫ x : E3, star (u1 ((Z : ℝ) • x)) * f x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hu_scale x, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [huf, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hZp.le 3), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Z : ℝ) ^ 3)]
    ring
  rw [hdir_h, hatt_h, hmass_h, hov_h] at h1
  have hfac : (1 / 2 : ℝ) * ((Z : ℝ) * dirichlet f) - (Z : ℝ) * (∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
      (1 / 8 : ℝ) * ((Z : ℝ) ^ 3 * (inner2 f f).re) + (3 / 8 : ℝ) * ((Z : ℝ) ^ 3 * ‖inner2 u f‖ ^ 2) =
      (Z : ℝ) * (((1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (Z : ℝ) ^ 2 / 8 * (inner2 f f).re + 3 * (Z : ℝ) ^ 2 / 8 * ‖inner2 u f‖ ^ 2) := by ring
  rw [hfac] at h1
  exact nonneg_of_mul_nonneg_right h1 hZp


/-! Rational polynomials as lists, with exact integrals against exponentials. -/
private def ladd : List ℚ → List ℚ → List ℚ
  | [], b => b
  | x :: a, b => match b with
    | [] => x :: a
    | y :: b => (x + y) :: ladd a b
private def lsm (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | x :: a => (c * x) :: lsm c a
private def lmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | x :: a, b => ladd (lsm x b) (0 :: lmul a b)
private def lder : List ℚ → List ℚ
  | [] => []
  | _ :: a => ladd a (0 :: lder a)
private def lJ (a : ℚ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | n, c :: l => c * ((n.factorial : ℚ) / a ^ (n + 1)) + lJ a (n + 1) l
private def lanti (a : ℚ) (l : List ℚ) : ℕ → List ℚ
  | 0 => []
  | n + 1 => lsm (-1 / a) (ladd l (lsm (-1) (lder (lanti a l n))))
private def lzero : List ℚ → Bool
  | [] => true
  | x :: a => decide (x = 0) && lzero a
private noncomputable def ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: l, r => (c : ℝ) + r * ev l r

private lemma ev_add (a b : List ℚ) (r : ℝ) : ev (ladd a b) r = ev a r + ev b r := by
  induction a generalizing b with
  | nil => simp [ladd, ev]
  | cons x a ih => cases b with
    | nil => simp [ladd, ev]
    | cons y b => simp only [ladd, ev, ih]; push_cast; ring
private lemma ev_sm (c : ℚ) (a : List ℚ) (r : ℝ) : ev (lsm c a) r = c * ev a r := by
  induction a with
  | nil => simp [lsm, ev]
  | cons x a ih => simp only [lsm, ev, ih]; push_cast; ring
private lemma ev_X (a : List ℚ) (r : ℝ) : ev (0 :: a) r = r * ev a r := by simp [ev]
private lemma ev_mul (a b : List ℚ) (r : ℝ) : ev (lmul a b) r = ev a r * ev b r := by
  induction a with
  | nil => simp [lmul, ev]
  | cons x a ih => simp only [lmul, ev_add, ev_sm, ev_X, ih, ev]; ring
private lemma ev_zero {a : List ℚ} (h : lzero a = true) (r : ℝ) : ev a r = 0 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [lzero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [ev, h.1, ih h.2]
private lemma ev_der (a : List ℚ) (r : ℝ) : HasDerivAt (ev a) (ev (lder a) r) r := by
  induction a with
  | nil => simpa [lder, ev] using hasDerivAt_const r (0 : ℝ)
  | cons x a ih =>
    have h := ((hasDerivAt_id r).mul ih).const_add (x : ℝ)
    have e : ev (lder (x :: a)) r = 1 * ev a r + id r * ev (lder a) r := by
      simp only [lder, ev_add, ev_X, id]; ring
    rw [e]
    exact h

private noncomputable def pe (l : List ℚ) (a : ℚ) (r : ℝ) : ℝ := ev l r * Real.exp (-(a : ℝ) * r)

private lemma pe_mul (l m : List ℚ) (a b : ℚ) (r : ℝ) :
    pe l a r * pe m b r = pe (lmul l m) (a + b) r := by
  unfold pe
  rw [ev_mul, show -(((a + b : ℚ)) : ℝ) * r = -(a : ℝ) * r + -(b : ℝ) * r by push_cast; ring,
    Real.exp_add]
  ring
private def dl (a : ℚ) (l : List ℚ) : List ℚ := ladd (lder l) (lsm (-a) l)
private lemma pe_der (l : List ℚ) (a : ℚ) (r : ℝ) :
    HasDerivAt (pe l a) (pe (dl a l) a r) r := by
  have h1 : HasDerivAt (fun r : ℝ => Real.exp (-(a : ℝ) * r))
      (Real.exp (-(a : ℝ) * r) * (-(a : ℝ) * 1)) r :=
    ((hasDerivAt_id r).const_mul (-(a : ℝ))).exp
  have e : pe (dl a l) a r = ev (lder l) r * Real.exp (-(a : ℝ) * r) +
      ev l r * (Real.exp (-(a : ℝ) * r) * (-(a : ℝ) * 1)) := by
    simp only [pe, dl, ev_add, ev_sm]; push_cast; ring
  rw [e]
  exact (ev_der l r).mul h1

private lemma pe_int_aux {a : ℚ} (ha : 0 < a) (l : List ℚ) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * pe l a r) (Set.Ioi 0) ∧
    ∫ r in Set.Ioi (0 : ℝ), r ^ n * pe l a r = (lJ a n l : ℝ) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  induction l generalizing n with
  | nil => simp [pe, ev, lJ]
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := ih (n + 1)
    have e : (fun r : ℝ => r ^ n * pe (c :: l) a r) =
        fun r => (c : ℝ) * (r ^ n * Real.exp (-(a : ℝ) * r)) + r ^ (n + 1) * pe l a r := by
      funext r; simp only [pe, ev]; ring
    have hv : ∫ r in Set.Ioi (0 : ℝ), r ^ n * Real.exp (-(a : ℝ) * r) =
        (n.factorial : ℝ) / (a : ℝ) ^ (n + 1) := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := (a : ℝ))
        (by positivity) haR
      rw [Real.Gamma_nat_eq_factorial] at h
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h
      rw [show (n.factorial : ℝ) / (a : ℝ) ^ (n + 1) = (1 / (a : ℝ)) ^ (n + 1) * n.factorial by
        rw [one_div, inv_pow]; ring, ← h]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
      congr 2; ring
    have hi : IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-(a : ℝ) * r)) (Set.Ioi 0) := by
      by_contra hc
      have h0 := integral_undef hc
      rw [hv] at h0
      have : (0 : ℝ) < (n.factorial : ℝ) / (a : ℝ) ^ (n + 1) := by positivity
      linarith
    rw [e]
    refine ⟨(hi.const_mul _).add h1, ?_⟩
    rw [integral_add (hi.const_mul _) h1, integral_const_mul, hv, h2]
    simp only [lJ]; push_cast; ring

private lemma pe_int {a : ℚ} (ha : 0 < a) (l : List ℚ) :
    IntegrableOn (pe l a) (Set.Ioi 0) ∧ ∫ r in Set.Ioi (0 : ℝ), pe l a r = (lJ a 0 l : ℝ) := by
  simpa using pe_int_aux ha l 0

private lemma ev_bound (l : List ℚ) : ∀ d : ℝ, 0 < d →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → |ev l r| ≤ C * Real.exp (d * r) := by
  induction l with
  | nil => exact fun d _ => ⟨0, le_rfl, fun r _ => by simp [ev]⟩
  | cons c l ih =>
    intro d hd
    obtain ⟨C, hC, h⟩ := ih (d / 2) (by positivity)
    refine ⟨|(c : ℝ)| + 2 / d * C, by positivity, fun r hr => ?_⟩
    have h1 : (1 : ℝ) ≤ Real.exp (d * r) := Real.one_le_exp (by positivity)
    have h2 : r ≤ 2 / d * Real.exp (d / 2 * r) := by
      have h3 := Real.add_one_le_exp (d / 2 * r)
      have h4 : 2 / d * (d / 2 * r) = r := by field_simp
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / d by positivity)
      have h6 : 0 < 2 / d := by positivity
      nlinarith
    have h7 : Real.exp (d * r) = Real.exp (d / 2 * r) * Real.exp (d / 2 * r) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |ev (c :: l) r| ≤ |(c : ℝ)| + r * |ev l r| := by
          simp only [ev]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hr]
      _ ≤ |(c : ℝ)| * Real.exp (d * r) +
          (2 / d * Real.exp (d / 2 * r)) * (C * Real.exp (d / 2 * r)) := by
          gcongr
          · exact le_mul_of_one_le_right (abs_nonneg _) h1
          · exact h r hr
      _ = _ := by rw [h7]; ring

private lemma pe_bound (l : List ℚ) {a : ℚ} {b : ℝ} (hb : b < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → |pe l a r| ≤ C * Real.exp (-b * r) := by
  obtain ⟨C, hC, h⟩ := ev_bound l ((a : ℝ) - b) (by linarith)
  refine ⟨C, hC, fun r hr => ?_⟩
  unfold pe
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ C * Real.exp (((a : ℝ) - b) * r) * Real.exp (-(a : ℝ) * r) := by
        gcongr; exact h r hr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma pe_cont (l : List ℚ) (a : ℚ) : Continuous (pe l a) :=
  continuous_iff_continuousAt.mpr fun r => (pe_der l a r).continuousAt

private lemma pe_tendsto (l : List ℚ) {a : ℚ} (ha : 0 < a) : Tendsto (pe l a) atTop (𝓝 0) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  obtain ⟨C, hC, h⟩ := pe_bound l (a := a) (b := (a : ℝ) / 2) (by linarith)
  have h1 : Tendsto (fun r : ℝ => C * Real.exp (-((a : ℝ) / 2) * r)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun r : ℝ => -((a : ℝ) / 2) * r) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact h r hr

private lemma pe_ftc (l q : List ℚ) {a : ℚ} (ha : 0 < a)
    (hq : lzero (ladd (dl a q) (lsm (-1) l)) = true) (R : ℝ) (hR : 0 ≤ R) :
    (∫ r in Set.Ioc 0 R, pe l a r) = pe q a R - pe q a 0 ∧
    (∫ r in Set.Ioi R, pe l a r) = - pe q a R := by
  have hd : ∀ r, HasDerivAt (pe q a) (pe l a r) r := by
    intro r
    have h := ev_zero hq r
    rw [ev_add, ev_sm] at h
    push_cast at h
    have e : pe l a r = pe (dl a q) a r := by
      unfold pe
      rw [show ev l r = ev (dl a q) r by linarith]
    rw [e]
    exact pe_der q a r
  constructor
  · rw [← intervalIntegral.integral_of_le hR]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((pe_cont l a).intervalIntegrable _ _)
  · rw [integral_Ioi_of_hasDerivAt_of_tendsto (pe_cont q a).continuousWithinAt (fun r _ => hd r)
      ((pe_int ha l).1.mono_set (Set.Ioi_subset_Ioi hR)) (pe_tendsto q ha)]
    ring

/-! Integration by parts against test functions with a singular point at the origin. -/
private lemma st_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ (∀ t, |deriv Real.smoothTransition t| ≤ M) ∧
    (∀ t, 1 < t → deriv Real.smoothTransition t = 0) ∧
    (∀ t, t < 0 → deriv Real.smoothTransition t = 0) := by
  have h1 : ∀ t, 1 < t → deriv Real.smoothTransition t = 0 := by
    intro t ht
    have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [lt_mem_nhds ht] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le
    rw [this.deriv_eq]; simp
  have h0 : ∀ t, t < 0 → deriv Real.smoothTransition t = 0 := by
    intro t ht
    have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [this.deriv_eq]; simp
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M, hM0, fun t => ?_, h1, h0⟩
  by_cases a : t < 0
  · rw [h0 t a]; simpa
  by_cases b : 1 < t
  · rw [h1 t b]; simpa
  exact hM t ⟨not_lt.mp a, not_lt.mp b⟩

private noncomputable def cutf (k t : ℝ) : ℝ :=
  Real.smoothTransition (k * t - 1) * Real.smoothTransition (2 - t / k)

private lemma cutf_contDiff (k : ℝ) : ContDiff ℝ 1 (cutf k) := by
  unfold cutf
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const k)))

private lemma cutf_abs (k t : ℝ) : |cutf k t| ≤ 1 := by
  unfold cutf
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

private lemma cutf_deriv (k t : ℝ) : HasDerivAt (cutf k)
    (deriv Real.smoothTransition (k * t - 1) * k * Real.smoothTransition (2 - t / k) +
      Real.smoothTransition (k * t - 1) * (deriv Real.smoothTransition (2 - t / k) * (-(1 / k)))) t := by
  have hS : ∀ s, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s := fun s =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero s).hasDerivAt
  have a1 : HasDerivAt (fun t : ℝ => k * t - 1) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).sub_const 1
  have a2 : HasDerivAt (fun t : ℝ => 2 - t / k) (-(1 / k)) t := by
    simpa using ((hasDerivAt_id t).div_const k).const_sub 2
  exact ((hS _).comp t a1).mul ((hS _).comp t a2)

private lemma cutf_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ k t : ℝ, 1 ≤ k → 0 < t →
    |deriv (cutf k) t| ≤ M / t ∧ (2 < k * t → t < k → deriv (cutf k) t = 0 ∧ cutf k t = 1) := by
  obtain ⟨M, hM, hb, h1, h0⟩ := st_deriv_bound
  refine ⟨4 * M, by positivity, fun k t hk ht => ?_⟩
  have hk0 : 0 < k := by linarith
  rw [(cutf_deriv k t).deriv]
  constructor
  · have b1 : |deriv Real.smoothTransition (k * t - 1) * k| ≤ 2 * M / t := by
      by_cases h : 1 < k * t - 1
      · rw [h1 _ h]; simp; positivity
      · rw [abs_mul, abs_of_pos hk0, le_div_iff₀ ht, mul_assoc]
        calc _ ≤ M * 2 := by
              refine mul_le_mul (hb _) (by linarith) (by positivity) hM
          _ = _ := by ring
    have b2 : |deriv Real.smoothTransition (2 - t / k) * (-(1 / k))| ≤ 2 * M / t := by
      by_cases h : 2 - t / k < 0
      · rw [h0 _ h]; simp; positivity
      · rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / k), le_div_iff₀ ht, mul_assoc]
        calc _ ≤ M * 2 := by
              refine mul_le_mul (hb _) ?_ (by positivity) hM
              rw [one_div_mul_eq_div]; linarith
          _ = _ := by ring
    have c1 := Real.smoothTransition.nonneg (2 - t / k)
    have c2 := Real.smoothTransition.le_one (2 - t / k)
    have d1 := Real.smoothTransition.nonneg (k * t - 1)
    have d2 := Real.smoothTransition.le_one (k * t - 1)
    calc _ ≤ 2 * M / t * 1 + 1 * (2 * M / t) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul b1 (by rw [abs_of_nonneg c1]; exact c2) (abs_nonneg _) (by positivity)
          · rw [abs_mul]
            exact mul_le_mul (by rw [abs_of_nonneg d1]; exact d2) b2 (abs_nonneg _) zero_le_one
      _ = _ := by ring
  · intro h2 h3
    have e : t / k < 1 := (div_lt_one hk0).mpr h3
    constructor
    · rw [h1 _ (by linarith), h1 _ (by linarith)]; simp
    · unfold cutf
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private lemma ibp_ext {p : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hp : MemLp p 2)
    (hg : ∀ a, MemLp (g a) 2) (hw : IsWeakGrad p g)
    {h : E3 → ℝ} (hc : ContDiffOn ℝ 1 h {0}ᶜ) (a : Fin 3)
    (h2 : MemLp (fun x => (h x : ℂ)) 2) (h3 : MemLp (fun x => ((h x / ‖x‖ : ℝ) : ℂ)) 2)
    (h4 : MemLp (fun x => ((fderiv ℝ h x (EuclideanSpace.single a 1) : ℝ) : ℂ)) 2) :
    ∫ x, p x * ((fderiv ℝ h x (EuclideanSpace.single a 1) : ℝ) : ℂ) = -∫ x, g a x * (h x : ℂ) := by
  obtain ⟨M, hM, hb⟩ := cutf_deriv_bound
  let e : E3 := EuclideanSpace.single a 1
  have he : ‖e‖ = 1 := by simp [e]
  let k : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hk : ∀ n, 1 ≤ k n := fun n => by simp [k]
  let H : ℕ → E3 → ℝ := fun n x => cutf (k n) ‖x‖ * h x
  have hat : ∀ x : E3, x ≠ 0 → ContDiffAt ℝ 1 h x := fun x hx =>
    hc.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
  have hH : ∀ n, ContDiff ℝ 1 (H n) := by
    intro n
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have h0 : H n =ᶠ[𝓝 0] fun _ => 0 := by
        have hk0 : 0 < k n := by linarith [hk n]
        filter_upwards [Metric.ball_mem_nhds (0 : E3) (show 0 < 1 / k n by positivity)] with y hy
        rw [mem_ball_zero_iff, lt_div_iff₀ hk0] at hy
        simp only [H, cutf]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
      exact contDiffAt_const.congr_of_eventuallyEq h0
    · exact ((cutf_contDiff (k n)).contDiffAt.comp x (contDiffAt_norm ℝ hx)).mul (hat x hx)
  have hS : ∀ n, HasCompactSupport (H n) := by
    intro n
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (2 * k n)) ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hh
    apply hx
    have hk0 : 0 < k n := by linarith [hk n]
    simp only [H, cutf]
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 - ‖x‖ / k n)]
    · simp
    · rw [sub_nonpos, le_div_iff₀ hk0]; linarith
  have hD : ∀ n x, x ≠ 0 → fderiv ℝ (H n) x e =
      cutf (k n) ‖x‖ * fderiv ℝ h x e + h x * (deriv (cutf (k n)) ‖x‖ * fderiv ℝ (fun y : E3 => ‖y‖) x e) := by
    intro n x hx
    have d1 : HasFDerivAt (fun y : E3 => ‖y‖) (fderiv ℝ (fun y : E3 => ‖y‖) x) x :=
      ((contDiffAt_norm ℝ hx (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
    have d2 : HasDerivAt (cutf (k n)) (deriv (cutf (k n)) ‖x‖) ‖x‖ :=
      ((cutf_contDiff (k n)).differentiable one_ne_zero _).hasDerivAt
    have d3 := d2.comp_hasFDerivAt x d1
    have d4 := d3.mul ((hat x hx).differentiableAt one_ne_zero).hasFDerivAt
    have d5 : fderiv ℝ (H n) x = _ := d4.fderiv
    rw [d5]
    simp [smul_eq_mul]
  have hN : ∀ x : E3, |fderiv ℝ (fun y : E3 => ‖y‖) x e| ≤ 1 := by
    intro x
    have := (fderiv ℝ (fun y : E3 => ‖y‖) x).le_opNorm e
    rw [he, mul_one] at this
    refine this.trans ?_
    simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E3)) (x₀ := x)
  have hne : ∀ᵐ x : E3, x ≠ 0 := by
    refine (ae_iff.mpr ?_)
    simp
  have hev : ∀ x : E3, x ≠ 0 → ∀ᶠ n in atTop, 2 < k n * ‖x‖ ∧ ‖x‖ < k n := by
    intro x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have t : Tendsto k atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    filter_upwards [t.eventually_gt_atTop (2 / ‖x‖), t.eventually_gt_atTop ‖x‖] with n h1 h2
    exact ⟨(div_lt_iff₀ hx0).mp h1, h2⟩
  have L1 : Tendsto (fun n => ∫ x, p x * ((fderiv ℝ (H n) x e : ℝ) : ℂ)) atTop
      (𝓝 (∫ x, p x * ((fderiv ℝ h x e : ℝ) : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖p x‖ * ‖((fderiv ℝ h x e : ℝ) : ℂ)‖ + M * (‖p x‖ * ‖((h x / ‖x‖ : ℝ) : ℂ)‖)) ?_ ?_ ?_ ?_
    · intro n
      refine hp.1.mul (Complex.continuous_ofReal.comp ?_).aestronglyMeasurable
      exact ((hH n).continuous_fderiv one_ne_zero).clm_apply continuous_const
    · exact (hp.norm.integrable_mul h4.norm).add ((hp.norm.integrable_mul h3.norm).const_mul M)
    · intro n
      filter_upwards [hne] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [norm_mul, ← mul_left_comm, ← mul_add]
      gcongr
      rw [hD n x hx, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have q := (hb (k n) ‖x‖ (hk n) hx0).1
      calc _ ≤ 1 * |fderiv ℝ h x e| + |h x| * (M / ‖x‖ * 1) := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; gcongr; exact cutf_abs _ _
            · rw [abs_mul, abs_mul]; gcongr; exact hN x
        _ = _ := by rw [abs_div, abs_of_pos hx0]; ring
    · filter_upwards [hne] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x hx] with n hn
      have q := (hb (k n) ‖x‖ (hk n) hx0).2 hn.1 hn.2
      rw [hD n x hx, q.1, q.2]; simp
  have L2 : Tendsto (fun n => ∫ x, g a x * (H n x : ℂ)) atTop (𝓝 (∫ x, g a x * (h x : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g a x‖ * ‖(h x : ℂ)‖) ?_ ?_ ?_ ?_
    · intro n
      exact (hg a).1.mul (Complex.continuous_ofReal.comp (hH n).continuous).aestronglyMeasurable
    · exact (hg a).norm.integrable_mul h2.norm
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      gcongr
      rw [Complex.norm_real, Complex.norm_real, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutf_abs _ _)
    · filter_upwards [hne] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x hx] with n hn
      have q := (hb (k n) ‖x‖ (hk n) hx0).2 hn.1 hn.2
      simp only [H, q.2, one_mul]
  refine tendsto_nhds_unique L1 (L2.neg.congr fun n => ?_)
  exact (hw (H n) (hH n) (hS n) a).symm

/-! The potential of a radial density. -/
private lemma newton_theta {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hne : R ≠ r) :
    ∫ θ in Set.Ioo (0 : ℝ) π, Real.sin θ / Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ) =
      2 / max R r := by
  have hpos : ∀ θ : ℝ, 0 < R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ := by
    intro θ
    have h1 := Real.cos_le_one θ
    have h2 : 0 < (R - r) ^ 2 := by positivity [sub_ne_zero.mpr hne]
    have h3 : R * r * Real.cos θ ≤ R * r * 1 := by gcongr
    nlinarith
  have hd : ∀ θ : ℝ, HasDerivAt
      (fun θ => Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ) / (R * r))
      (Real.sin θ / Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ)) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ => R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ)
        (-(2 * R * r * -Real.sin θ)) θ := ((Real.hasDerivAt_cos θ).const_mul _).const_sub _
    have h2 := (h1.sqrt (hpos θ).ne').div_const (R * r)
    have h3 := Real.sqrt_pos.mpr (hpos θ)
    have e : Real.sin θ / Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ) =
        -(2 * R * r * -Real.sin θ) / (2 * Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θ)) /
          (R * r) := by
      rw [div_div, div_eq_div_iff h3.ne' (by positivity)]; ring
    rw [e]
    exact h2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)]
  · rw [Real.cos_pi, Real.cos_zero,
      show R ^ 2 + r ^ 2 - 2 * R * r * -1 = (R + r) ^ 2 by ring,
      show R ^ 2 + r ^ 2 - 2 * R * r * 1 = (R - r) ^ 2 by ring,
      Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [max_eq_right h.le, abs_of_neg (by linarith)]; field_simp; ring
    · rw [max_eq_left h.le, abs_of_pos (by linarith)]; field_simp; ring
  · refine Continuous.intervalIntegrable ?_ _ _
    exact Real.continuous_sin.div (by fun_prop) fun θ => (Real.sqrt_pos.mpr (hpos θ)).ne'

private lemma newton {f : ℝ → ℝ} {x : E3} (hx : x ≠ 0)
    (hi : Integrable (fun y : E3 => f ‖y‖ / dist x y)) :
    ∫ y : E3, f ‖y‖ / dist x y = 4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r / max ‖x‖ r := by
  have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let e : E3 := sphVec ‖x‖ 0 0
  have hen : ‖e‖ = ‖x‖ := norm_sphVec _ _ _ hR.le
  let T := Submodule.reflection (Submodule.span ℝ ({e - x} : Set E3))ᗮ
  have hT : T e = x := Submodule.reflection_sub hen
  have hc : (fun y : E3 => f ‖y‖ / dist e y) = (fun y : E3 => f ‖y‖ / dist x y) ∘ T := by
    funext y
    simp only [Function.comp, T.norm_map]
    rw [← hT, T.dist_map]
  have hi' : Integrable (fun y : E3 => f ‖y‖ / dist e y) := by
    rw [hc]
    exact (T.measurePreserving.integrable_comp_emb T.toMeasurableEquiv.measurableEmbedding).mpr hi
  have h0 : ∫ y : E3, f ‖y‖ / dist x y = ∫ y : E3, f ‖y‖ / dist e y := by
    rw [hc]
    exact (T.measurePreserving.integral_comp T.toMeasurableEquiv.measurableEmbedding
      (fun y : E3 => f ‖y‖ / dist x y)).symm
  have hdist : ∀ r θ φ : ℝ, dist e (sphVec r θ φ) =
      Real.sqrt (‖x‖ ^ 2 + r ^ 2 - 2 * ‖x‖ * r * Real.cos θ) := by
    intro r θ φ
    rw [EuclideanSpace.dist_eq]
    congr 1
    simp [e, sphVec, Fin.sum_univ_three, Real.dist_eq, sq_abs]
    linear_combination (r * Real.sin θ) ^ 2 * Real.sin_sq_add_cos_sq φ + r ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [h0, integral_eq_spherical hi', ← integral_const_mul]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), r ≠ ‖x‖ :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with r hr1 hr
  have hr0 : (0 : ℝ) < r := hr
  have h1 : ∀ θ ∈ Set.Ioo (0 : ℝ) π, (∫ φ in Set.Ioo (0 : ℝ) (2 * π),
      (r ^ 2 * Real.sin θ) • (f ‖sphVec r θ φ‖ / dist e (sphVec r θ φ))) =
      (2 * π * r ^ 2 * f r) *
        (Real.sin θ / Real.sqrt (‖x‖ ^ 2 + r ^ 2 - 2 * ‖x‖ * r * Real.cos θ)) := by
    intro θ _
    simp_rw [hdist, norm_sphVec _ _ _ hr0.le]
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by rw [sub_zero]; positivity : (0 : ℝ) ≤ 2 * π - 0), sub_zero,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_const_mul,
    newton_theta hR hr0 (Ne.symm hr1)]
  ring

private lemma int_radial (f : ℝ → ℝ) :
    ∫ x : E3, f ‖x‖ = 4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r := by
  rw [integral_fun_norm_addHaar volume f]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Measure.real,
    EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

private lemma int_radial_on (f : ℝ → ℝ) :
    Integrable (fun x : E3 => f ‖x‖) ↔ IntegrableOn (fun r => r ^ 2 * f r) (Set.Ioi (0 : ℝ)) := by
  have h := integrable_fun_norm_addHaar (volume : Measure E3) (f := f)
  simpa only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] using h

/-! Radial functions: square integrability and the Laplacian identity. -/
private lemma ne0_ae : ∀ᵐ x : E3, x ≠ 0 := by rw [ae_iff]; simp

private lemma L2of {F H : E3 → ℝ} (hH : MemLp (fun x => (H x : ℂ)) 2) (hF : Measurable F)
    (h : ∀ x, x ≠ 0 → |F x| ≤ |H x|) : MemLp (fun x => (F x : ℂ)) 2 := by
  refine hH.mono (Complex.measurable_ofReal.comp hF).aestronglyMeasurable ?_
  filter_upwards [ne0_ae] with x hx
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h x hx

private lemma L2base (C : ℝ) {c : ℝ} (hc : 0 < c) :
    MemLp (fun x : E3 => ((C * Real.exp (-c * ‖x‖) / ‖x‖ : ℝ) : ℂ)) 2 := by
  have hm : Measurable (fun x : E3 => C * Real.exp (-c * ‖x‖) / ‖x‖) := by fun_prop
  apply (memLp_two_iff_integrable_sq_norm (Complex.measurable_ofReal.comp hm).aestronglyMeasurable).mpr
  have e : (fun x : E3 => ‖((C * Real.exp (-c * ‖x‖) / ‖x‖ : ℝ) : ℂ)‖ ^ 2) =
      fun x => (fun r : ℝ => (C * Real.exp (-c * r) / r) ^ 2) ‖x‖ := by
    funext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change Integrable (fun x : E3 => ‖((C * Real.exp (-c * ‖x‖) / ‖x‖ : ℝ) : ℂ)‖ ^ 2)
  rw [e]
  refine (int_radial_on (fun r : ℝ => (C * Real.exp (-c * r) / r) ^ 2)).mpr ?_
  have h1 : IntegrableOn (fun r : ℝ => C ^ 2 * Real.exp (-(2 * c) * r)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(2 * c) < 0) 0).const_mul _
  refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr0 : (0 : ℝ) < r := hr
  dsimp only
  rw [show -(2 * c) * r = -c * r + -c * r by ring, Real.exp_add]
  field_simp

private lemma pe_meas (l : List ℚ) (a : ℚ) : Measurable (fun x : E3 => pe l a ‖x‖) :=
  ((pe_cont l a).comp continuous_norm).measurable

private lemma L2b (l : List ℚ) {a : ℚ} (ha : 0 < a) :
    MemLp (fun x : E3 => ((pe l a ‖x‖ / ‖x‖ : ℝ) : ℂ)) 2 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  obtain ⟨C, hC, h⟩ := pe_bound l (a := a) (b := (a : ℝ) / 2) (by linarith)
  refine L2of (L2base C (c := (a : ℝ) / 2) (by linarith)) ((pe_meas l a).div measurable_norm) ?_
  intro x _
  rw [abs_div, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by positivity : 0 ≤ C * Real.exp (-((a : ℝ) / 2) * ‖x‖))]
  exact h _ (norm_nonneg _)

private lemma L2a (l : List ℚ) {a : ℚ} (ha : 0 < a) :
    MemLp (fun x : E3 => ((pe l a ‖x‖ : ℝ) : ℂ)) 2 := by
  refine L2of (L2b (0 :: l) ha) (pe_meas l a) ?_
  intro x hx
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have : pe (0 :: l) a ‖x‖ / ‖x‖ = pe l a ‖x‖ := by
    unfold pe; rw [ev_X]; field_simp
  rw [this]

private lemma coord_le (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa using EuclideanSpace.norm_eq x ▸ (PiLp.norm_apply_le x i)

private lemma coord_sum (x : E3) : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

private lemma norm_deriv {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 => ‖y‖) ((1 / ‖x‖) • (innerSL ℝ x)) x := by
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h1 := ((contDiffAt_norm ℝ hx (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := h1.pow 2
  have h3 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h4 := h2.unique h3
  have e : (1 / ‖x‖) • (innerSL ℝ x) = fderiv ℝ (fun y : E3 => ‖y‖) x := by
   ext v
   have h5 := congrArg (fun L : E3 →L[ℝ] ℝ => L v) h4
   simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
     Nat.add_one_sub_one, pow_one, ContinuousLinearMap.coe_smul', Pi.smul_apply] at h5 ⊢
   rw [one_div, inv_mul_eq_iff_eq_mul₀ h0]
   linarith
  rw [e]
  exact h1

private lemma rad_deriv {q : ℝ → ℝ} {q' : ℝ} {x : E3} (hx : x ≠ 0) (hq : HasDerivAt q q' ‖x‖)
    (i : Fin 3) :
    fderiv ℝ (fun y : E3 => q ‖y‖) x (EuclideanSpace.single i 1) = q' * (x i / ‖x‖) := by
  have h : HasFDerivAt (fun y : E3 => q ‖y‖) _ x := hq.comp_hasFDerivAt x (norm_deriv hx)
  rw [h.fderiv]
  have k : (innerSL ℝ x) (EuclideanSpace.single i (1 : ℝ)) = x i := by
    simp [EuclideanSpace.inner_single_right]
  simp only [ContinuousLinearMap.smul_apply, k, smul_eq_mul]
  ring

private lemma rad_deriv2 {q : ℝ → ℝ} {q' : ℝ} {x : E3} (hx : x ≠ 0) (hq : HasDerivAt q q' ‖x‖)
    (i : Fin 3) :
    fderiv ℝ (fun y : E3 => q ‖y‖ * y i) x (EuclideanSpace.single i 1) =
      q' * (x i / ‖x‖) * x i + q ‖x‖ := by
  have h : HasFDerivAt (fun y : E3 => q ‖y‖) _ x := hq.comp_hasFDerivAt x (norm_deriv hx)
  have h2 : HasFDerivAt (fun y : E3 => y i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  have h3 : HasFDerivAt (fun y : E3 => q ‖y‖ * y i) _ x := h.mul h2
  rw [h3.fderiv]
  simp [EuclideanSpace.inner_single_right]
  ring

private lemma ev_contDiff (l : List ℚ) : ContDiff ℝ 1 (ev l) := by
  induction l with
  | nil => exact contDiff_const
  | cons c l ih => exact contDiff_const.add (contDiff_id.mul ih)

private lemma pe_contDiff (l : List ℚ) (a : ℚ) : ContDiff ℝ 1 (pe l a) :=
  (ev_contDiff l).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma test_grad {ψ : E3 → ℝ} (h1 : ContDiff ℝ 1 ψ) (h2 : HasCompactSupport ψ) :
    MemLp (fun x => (ψ x : ℂ)) 2 ∧
    (∀ i : Fin 3, MemLp (fun x => ((fderiv ℝ ψ x (EuclideanSpace.single i 1) : ℝ) : ℂ)) 2) ∧
    IsWeakGrad (fun x => (ψ x : ℂ))
      (fun i x => ((fderiv ℝ ψ x (EuclideanSpace.single i 1) : ℝ) : ℂ)) := by
  have hcd : ∀ {χ : E3 → ℝ}, ContDiff ℝ 1 χ → ∀ v : E3, Continuous (fun x => fderiv ℝ χ x v) :=
    fun h v => (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : ∀ v : E3, HasCompactSupport (fun x => fderiv ℝ ψ x v) := fun v =>
    HasCompactSupport.of_support_subset_isCompact (h2.fderiv ℝ) fun x hx =>
      subset_tsupport (fderiv ℝ ψ) fun h0 => hx (by simp [h0])
  refine ⟨(Complex.continuous_ofReal.comp h1.continuous).memLp_of_hasCompactSupport
      (h2.comp_left Complex.ofReal_zero), fun i =>
      (Complex.continuous_ofReal.comp (hcd h1 _)).memLp_of_hasCompactSupport
      ((hcs _).comp_left Complex.ofReal_zero), ?_⟩
  intro χ g1 g2 i
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3))
    (f := ψ) (g := χ) (v := EuclideanSpace.single i 1)
    (((hcd h1 _).mul g1.continuous).integrable_of_hasCompactSupport (hcs _).mul_right)
    ((h1.continuous.mul (hcd g1 _)).integrable_of_hasCompactSupport h2.mul_right)
    ((h1.continuous.mul g1.continuous).integrable_of_hasCompactSupport h2.mul_right)
    (fun x _ => h1.differentiable one_ne_zero x) (fun x _ => g1.differentiable one_ne_zero x)
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]
  rw [h]; push_cast; rfl

private lemma pe_grad (l : List ℚ) {a : ℚ} (ha : 0 < a) :
    (∀ i : Fin 3, MemLp (fun x : E3 => ((pe (dl a l) a ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ)) 2) ∧
    IsWeakGrad (fun x => ((pe l a ‖x‖ : ℝ) : ℂ))
      (fun i x => ((pe (dl a l) a ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ)) := by
  have hco : ∀ i : Fin 3, Measurable (fun x : E3 => x i) := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.measurable
  have hG : ∀ i : Fin 3, MemLp (fun x : E3 => ((pe (dl a l) a ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ)) 2 := by
    intro i
    refine L2of (L2a (dl a l) ha) ((pe_meas _ _).mul ((hco i).div measurable_norm)) ?_
    intro x _
    rw [abs_mul, abs_div, abs_of_nonneg (norm_nonneg x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀ (coord_le x i) (norm_nonneg _))
  refine ⟨hG, ?_⟩
  intro ψ h1 h2 i
  obtain ⟨t1, t2, t3⟩ := test_grad h1 h2
  have e : ∀ x : E3, x ≠ 0 → fderiv ℝ (fun y : E3 => pe l a ‖y‖) x (EuclideanSpace.single i 1) =
      pe (dl a l) a ‖x‖ * (x i / ‖x‖) := fun x hx => rad_deriv hx (pe_der l a _) i
  have hc : ContDiffOn ℝ 1 (fun y : E3 => pe l a ‖y‖) {0}ᶜ := fun x hx =>
    ((pe_contDiff l a).contDiffAt.comp x (contDiffAt_norm ℝ hx)).contDiffWithinAt
  have hae : (fun x : E3 => ((fderiv ℝ (fun y : E3 => pe l a ‖y‖) x (EuclideanSpace.single i 1) : ℝ) : ℂ))
      =ᵐ[volume] fun x => ((pe (dl a l) a ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ) := by
    filter_upwards [ne0_ae] with x hx
    rw [e x hx]
  have h := ibp_ext t1 t2 t3 hc i (L2a l ha) (L2b l ha) ((memLp_congr_ae hae).mpr (hG i))
  have h' : (∫ x : E3, (ψ x : ℂ) * ((pe (dl a l) a ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ)) =
      -∫ x, ((fderiv ℝ ψ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * ((pe l a ‖x‖ : ℝ) : ℂ) := by
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  simp_rw [mul_comm (((pe l a ‖_‖ : ℝ) : ℂ))]
  simp_rw [mul_comm (((pe (dl a l) a ‖_‖ * _ : ℝ) : ℂ))]
  rw [h', neg_neg]

/-- Polarized kinetic energy of a radial exponential against any Sobolev function. -/
private lemma pe_kin (l : List ℚ) {a : ℚ} (ha : 0 < a) {p : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hp : MemLp p 2) (hg : ∀ i, MemLp (g i) 2) (hw : IsWeakGrad p g) :
    ∑ i, ∫ x, star (g i x) * ((pe (dl a l) a ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ) =
      -∫ x, star (p x) *
        ((pe (dl a (dl a l)) a ‖x‖ + 2 * (pe (dl a l) a ‖x‖ / ‖x‖) : ℝ) : ℂ) := by
  have hco : ∀ i : Fin 3, Measurable (fun x : E3 => x i) := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.measurable
  set f1 := pe (dl a l) a with hf1
  set f2 := pe (dl a (dl a l)) a with hf2
  let D : Fin 3 → E3 → ℝ := fun i x =>
    f2 ‖x‖ * (x i / ‖x‖) ^ 2 + f1 ‖x‖ / ‖x‖ * (1 - (x i / ‖x‖) ^ 2)
  have hle : ∀ (x : E3) (i : Fin 3), (x i / ‖x‖) ^ 2 ≤ 1 := by
    intro x i
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_nonneg (norm_nonneg x)]
    exact div_le_one_of_le₀ (coord_le x i) (norm_nonneg _)
  have hD2 : ∀ i, MemLp (fun x => (D i x : ℂ)) 2 := by
    intro i
    have m1 : MemLp (fun x : E3 => ((f2 ‖x‖ * (x i / ‖x‖) ^ 2 : ℝ) : ℂ)) 2 := by
      refine L2of (L2a (dl a (dl a l)) ha)
        ((pe_meas _ _).mul (((hco i).div measurable_norm).pow_const 2)) ?_
      intro x _
      rw [abs_mul, abs_of_nonneg (sq_nonneg (x i / ‖x‖))]
      exact mul_le_of_le_one_right (abs_nonneg _) (hle x i)
    have m2 : MemLp (fun x : E3 => ((f1 ‖x‖ / ‖x‖ * (1 - (x i / ‖x‖) ^ 2) : ℝ) : ℂ)) 2 := by
      refine L2of (L2b (dl a l) ha) (((pe_meas _ _).div measurable_norm).mul
        (measurable_const.sub (((hco i).div measurable_norm).pow_const 2))) ?_
      intro x _
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hle x i))]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [sq_nonneg (x i / ‖x‖)])
    have := m1.add m2
    refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp this
    simp only [Pi.add_apply, D]; push_cast; ring
  have step : ∀ i, ∫ x, p x * (D i x : ℂ) =
      -∫ x, g i x * ((f1 ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ) := by
    intro i
    let q : ℝ → ℝ := fun r => f1 r / r
    let h : E3 → ℝ := fun y => q ‖y‖ * y i
    have hq : ∀ x : E3, x ≠ 0 → HasDerivAt q ((f2 ‖x‖ * ‖x‖ - f1 ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
      fun x hx => (pe_der (dl a l) a ‖x‖).div (hasDerivAt_id _) (norm_ne_zero_iff.mpr hx)
    have hc : ContDiffOn ℝ 1 h {0}ᶜ := by
      intro x hx
      have hn := contDiffAt_norm ℝ hx (n := 1)
      exact ((((pe_contDiff _ a).contDiffAt.comp x hn).div hn (norm_ne_zero_iff.mpr hx)).mul
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt).contDiffWithinAt
    have hh : ∀ x, h x = f1 ‖x‖ * (x i / ‖x‖) := fun x => by simp only [h, q]; ring
    have hae : (fun x : E3 => ((fderiv ℝ h x (EuclideanSpace.single i 1) : ℝ) : ℂ))
        =ᵐ[volume] fun x => (D i x : ℂ) := by
      filter_upwards [ne0_ae] with x hx
      have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      rw [rad_deriv2 hx (hq x hx) i]
      congr 1
      simp only [D, q]
      field_simp
      ring
    have k := ibp_ext hp hg hw hc i ?_ ?_ ((memLp_congr_ae hae).mpr (hD2 i))
    · simp_rw [hh] at k
      rw [← k]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [← hx]
    · simp_rw [hh]; exact (pe_grad l ha).1 i
    · simp_rw [hh]
      refine L2of (L2b (dl a l) ha)
        (((pe_meas _ _).mul ((hco i).div measurable_norm)).div measurable_norm) ?_
      intro x _
      rw [abs_div, abs_div, abs_mul, abs_div, abs_of_nonneg (norm_nonneg x)]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _)
        (div_le_one_of_le₀ (coord_le x i) (norm_nonneg _))
  have hsum : ∑ i, ∫ x, p x * (D i x : ℂ) =
      ∫ x, p x * ((f2 ‖x‖ + 2 * (f1 ‖x‖ / ‖x‖) : ℝ) : ℂ) := by
    rw [← integral_finsetSum _ (fun i _ =>
      (hp.integrable_mul (hD2 i) : Integrable (fun x => p x * (D i x : ℂ))))]
    refine integral_congr_ae ?_
    filter_upwards [ne0_ae] with x hx
    have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [← Finset.mul_sum, ← Complex.ofReal_sum]
    congr 2
    have hs : ∑ i, (x i / ‖x‖) ^ 2 = 1 := by
      simp_rw [div_pow]
      rw [← Finset.sum_div, coord_sum, div_self (pow_ne_zero 2 h0)]
    simp only [D]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hs]
    simp; ring
  have conjI : ∀ (F : E3 → ℂ) (r : E3 → ℝ), ∫ x, star (F x) * (r x : ℂ) = star (∫ x, F x * (r x : ℂ)) := by
    intro F r
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp
  simp_rw [conjI]
  rw [← hsum, ← star_sum, ← star_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [step i, neg_neg]

/-! The exact rational test of a trial orbital. -/
private def hd0 : List ℚ → ℚ
  | [] => 0
  | c :: _ => c
private def P2 (P : List ℚ) : List ℚ := lmul P P
private def nu (z : ℚ) (P : List ℚ) : ℚ := lJ (z + z) 0 (0 :: 0 :: P2 P)
private def A1 (z : ℚ) (P : List ℚ) : List ℚ :=
  lanti (z + z) (0 :: 0 :: P2 P) ((P2 P).length + 3)
private def A2 (z : ℚ) (P : List ℚ) : List ℚ := lanti (z + z) (0 :: P2 P) ((P2 P).length + 2)
private def VP (z : ℚ) (P : List ℚ) : List ℚ :=
  lsm (1 / nu z P) (ladd (A1 z P) (lsm (-1) (0 :: A2 z P)))
private def R0 (Z : ℕ) (z : ℚ) (P : List ℚ) : List ℚ :=
  ladd (lsm (-1 / 2) (0 :: dl z (dl z P))) (ladd (lsm (-1) (dl z P)) (lsm (1 - (Z : ℚ)) P))
private def R2 (z : ℚ) (P : List ℚ) : List ℚ := lmul (VP z P) P
private def muq (Z : ℕ) (z : ℚ) (P : List ℚ) : ℚ :=
  (lJ (z + z) 0 (0 :: lmul P (R0 Z z P)) + lJ (z + (z + z + z)) 0 (0 :: lmul P (R2 z P))) / nu z P
private def R1 (Z : ℕ) (z : ℚ) (P : List ℚ) : List ℚ :=
  ladd (R0 Z z P) (lsm (-muq Z z P) (0 :: P))
private def res2 (Z : ℕ) (z : ℚ) (P : List ℚ) : ℚ :=
  (lJ (z + z) 0 (lmul (R1 Z z P) (R1 Z z P)) +
    2 * lJ (z + (z + z + z)) 0 (lmul (R1 Z z P) (R2 z P)) +
    lJ (z + z + z + (z + z + z)) 0 (lmul (R2 z P) (R2 z P))) / nu z P
private def Dq (z : ℚ) (P : List ℚ) : ℚ :=
  (lJ (z + z) 0 (0 :: P2 P) + lJ (z + z + (z + z)) 0 (0 :: lmul (VP z P) (P2 P))) / nu z P
private def Sj (Z : ℕ) (z : ℚ) (P : List ℚ) : ℚ := lJ ((Z : ℚ) + z) 0 (0 :: 0 :: lmul [1] P)

private def goodP (Z : ℕ) (z : ℚ) (P : List ℚ) (rho T : ℚ) : Prop :=
  0 < z ∧ 0 < nu z P ∧
  lzero (ladd (dl (z + z) (A1 z P)) (lsm (-1) (0 :: 0 :: P2 P))) = true ∧
  lzero (ladd (dl (z + z) (A2 z P)) (lsm (-1) (0 :: P2 P))) = true ∧
  hd0 (A1 z P) = -nu z P ∧
  lJ (z + z) 0 (0 :: lmul P (R1 Z z P)) + lJ (z + (z + z + z)) 0 (0 :: lmul P (R2 z P)) = 0 ∧
  0 < -(muq Z z P + (Z : ℚ) ^ 2 / 8) ∧ 0 ≤ rho ∧ 0 ≤ T ∧
  res2 Z z P ≤ (rho * -(muq Z z P + (Z : ℚ) ^ 2 / 8)) ^ 2 ∧ 0 < Sj Z z P ∧
  1 - 4 * (Z : ℚ) ^ 3 * Sj Z z P ^ 2 / nu z P ≤ T ^ 2 ∧
  (982 / 1000) ^ 2 * (1 + 4 * rho ^ 2 + 4 * rho * T) ≤ 4 * (Z : ℚ) ^ 3 * Sj Z z P ^ 2 / nu z P ∧
  2 * muq Z z P - Dq z P ≤ -(143 / 200) * (Z : ℚ) ^ 2

private lemma ev_at0 (l : List ℚ) : ev l 0 = hd0 l := by cases l <;> simp [ev, hd0]

private lemma pe_X (l : List ℚ) (a : ℚ) (r : ℝ) : pe (0 :: l) a r = r * pe l a r := by
  unfold pe; rw [ev_X]; ring
private lemma pe_add (l m : List ℚ) (a : ℚ) (r : ℝ) :
    pe (ladd l m) a r = pe l a r + pe m a r := by unfold pe; rw [ev_add]; ring
private lemma pe_sm (c : ℚ) (l : List ℚ) (a : ℚ) (r : ℝ) :
    pe (lsm c l) a r = c * pe l a r := by unfold pe; rw [ev_sm]; ring

private lemma int0 (l : List ℚ) {a : ℚ} (ha : 0 < a) :
    Integrable (fun x : E3 => pe l a ‖x‖) ∧
    ∫ x : E3, pe l a ‖x‖ = 4 * π * (lJ a 0 (0 :: 0 :: l) : ℝ) := by
  have h := pe_int ha (0 :: 0 :: l)
  have e : ∀ r : ℝ, r ^ 2 * pe l a r = pe (0 :: 0 :: l) a r := fun r => by
    rw [pe_X, pe_X]; ring
  constructor
  · rw [int_radial_on (pe l a)]; simp_rw [e]; exact h.1
  · rw [int_radial (pe l a)]; simp_rw [e]; rw [h.2]

private lemma int1 (l : List ℚ) {a : ℚ} (ha : 0 < a) :
    Integrable (fun x : E3 => pe l a ‖x‖ / ‖x‖) ∧
    ∫ x : E3, pe l a ‖x‖ / ‖x‖ = 4 * π * (lJ a 0 (0 :: l) : ℝ) := by
  have h := pe_int ha (0 :: l)
  have e : ∀ r ∈ Set.Ioi (0 : ℝ), pe (0 :: l) a r = r ^ 2 * (pe l a r / r) := fun r hr => by
    have : r ≠ 0 := (ne_of_gt hr)
    rw [pe_X]; field_simp
  constructor
  · exact (int_radial_on (fun r => pe l a r / r)).mpr (h.1.congr_fun e measurableSet_Ioi)
  · rw [int_radial (fun r => pe l a r / r), ← h.2, setIntegral_congr_fun measurableSet_Ioi e]

private lemma int2 (l : List ℚ) {a : ℚ} (ha : 0 < a) :
    Integrable (fun x : E3 => pe l a ‖x‖ / ‖x‖ ^ 2) ∧
    ∫ x : E3, pe l a ‖x‖ / ‖x‖ ^ 2 = 4 * π * (lJ a 0 l : ℝ) := by
  have h := pe_int ha l
  have e : ∀ r ∈ Set.Ioi (0 : ℝ), pe l a r = r ^ 2 * (pe l a r / r ^ 2) := fun r hr => by
    have : r ≠ 0 := (ne_of_gt hr)
    field_simp
  constructor
  · exact (int_radial_on (fun r => pe l a r / r ^ 2)).mpr (h.1.congr_fun e measurableSet_Ioi)
  · rw [int_radial (fun r => pe l a r / r ^ 2), ← h.2, setIntegral_congr_fun measurableSet_Ioi e]

private lemma grad_smul {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsWeakGrad f g) (c : ℂ) :
    IsWeakGrad (fun x => c * f x) (fun i x => c * g i x) := by
  intro ψ h1 h2 i
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_const_mul, h ψ h1 h2 i, mul_neg]

private noncomputable def phi (s : ℝ) (z : ℚ) (P : List ℚ) (x : E3) : ℂ :=
  (s : ℂ) * ((pe P z ‖x‖ : ℝ) : ℂ)
private noncomputable def Gr (s : ℝ) (z : ℚ) (P : List ℚ) (i : Fin 3) (x : E3) : ℂ :=
  (s : ℂ) * ((pe (dl z P) z ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ)
private noncomputable def Vv (z : ℚ) (P : List ℚ) (x : E3) : ℝ :=
  (1 + pe (VP z P) (z + z) ‖x‖) / ‖x‖
private noncomputable def rs (s : ℝ) (Z : ℕ) (z : ℚ) (P : List ℚ) (x : E3) : ℂ :=
  (s : ℂ) * (((pe (R1 Z z P) z ‖x‖ + pe (R2 z P) (z + z + z) ‖x‖) / ‖x‖ : ℝ) : ℂ)

private lemma phi_H (s : ℝ) {z : ℚ} (hz : 0 < z) (P : List ℚ) :
    MemLp (phi s z P) 2 ∧ (∀ i, MemLp (Gr s z P i) 2) ∧ IsWeakGrad (phi s z P) (Gr s z P) :=
  ⟨(L2a P hz).const_mul _, fun i => ((pe_grad P hz).1 i).const_mul _,
    grad_smul (pe_grad P hz).2 _⟩

private lemma phi_sq (s : ℝ) (z : ℚ) (P : List ℚ) (x : E3) :
    ‖phi s z P x‖ ^ 2 = s ^ 2 * pe (P2 P) (z + z) ‖x‖ := by
  unfold phi P2
  rw [norm_mul, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, ← pe_mul]; ring

private lemma phi_newton {s : ℝ} {z : ℚ} {P : List ℚ} (hz : 0 < z) (hn : 0 < nu z P)
    (h1 : lzero (ladd (dl (z + z) (A1 z P)) (lsm (-1) (0 :: 0 :: P2 P))) = true)
    (h2 : lzero (ladd (dl (z + z) (A2 z P)) (lsm (-1) (0 :: P2 P))) = true)
    (h3 : hd0 (A1 z P) = -nu z P) (hs : 4 * π * s ^ 2 = 1 / (nu z P : ℝ)) {x : E3} (hx : x ≠ 0) :
    ∫ y, ‖phi s z P y‖ ^ 2 / dist x y = Vv z P x := by
  have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hzz : 0 < z + z := by linarith
  have hn' : (nu z P : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hi : Integrable (fun y : E3 => (fun r => s ^ 2 * pe (P2 P) (z + z) r) ‖y‖ / dist x y) := by
    have h := (coulomb_grad_bound (phi_H s hz P) x).1
    refine h.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [phi_sq, dist_comm, dist_eq_norm]
  have h := newton (f := fun r => s ^ 2 * pe (P2 P) (z + z) r) hx hi
  simp_rw [phi_sq]
  refine h.trans ?_
  obtain ⟨a1, _⟩ := pe_ftc _ _ hzz h1 ‖x‖ hR.le
  obtain ⟨_, a2⟩ := pe_ftc _ _ hzz h2 ‖x‖ hR.le
  have e1 : ∀ r ∈ Set.Ioc (0 : ℝ) ‖x‖, r ^ 2 * (s ^ 2 * pe (P2 P) (z + z) r) / max ‖x‖ r =
      s ^ 2 / ‖x‖ * pe (0 :: 0 :: P2 P) (z + z) r := by
    intro r hr
    rw [max_eq_left hr.2, pe_X, pe_X]; ring
  have e2 : ∀ r ∈ Set.Ioi ‖x‖, r ^ 2 * (s ^ 2 * pe (P2 P) (z + z) r) / max ‖x‖ r =
      s ^ 2 * pe (0 :: P2 P) (z + z) r := by
    intro r hr
    have hr0 : r ≠ 0 := (hR.trans hr).ne'
    rw [max_eq_right (le_of_lt hr), pe_X]; field_simp
  have i1 : IntegrableOn (fun r => s ^ 2 / ‖x‖ * pe (0 :: 0 :: P2 P) (z + z) r) (Set.Ioc 0 ‖x‖) :=
    ((pe_int hzz _).1.mono_set Set.Ioc_subset_Ioi_self).const_mul _
  have i2 : IntegrableOn (fun r => s ^ 2 * pe (0 :: P2 P) (z + z) r) (Set.Ioi ‖x‖) :=
    ((pe_int hzz _).1.mono_set (Set.Ioi_subset_Ioi hR.le)).const_mul _
  rw [← Set.Ioc_union_Ioi_eq_Ioi hR.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (i1.congr_fun (fun r hr => (e1 r hr).symm) measurableSet_Ioc)
    (i2.congr_fun (fun r hr => (e2 r hr).symm) measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc e1, setIntegral_congr_fun measurableSet_Ioi e2,
    integral_const_mul, integral_const_mul, a1, a2]
  have h0 : pe (A1 z P) (z + z) 0 = -(nu z P : ℝ) := by
    unfold pe; rw [ev_at0, h3]; simp
  rw [h0]
  unfold Vv VP
  rw [pe_sm, pe_add, pe_sm, pe_X]
  have hs' : s ^ 2 = 1 / (nu z P : ℝ) / (4 * π) := by
    rw [← hs]; field_simp
  rw [hs']
  push_cast
  field_simp
  ring

private lemma phi_cross {s : ℝ} (Z : ℕ) {z : ℚ} {P : List ℚ} (hz : 0 < z) {p : E3 → ℂ}
    {g : Fin 3 → E3 → ℂ} (hp : MemLp p 2) (hg : ∀ i, MemLp (g i) 2) (hw : IsWeakGrad p g) :
    (1 / 2 : ℂ) * (∑ i, ∫ x, star (g i x) * Gr s z P i x) -
        (∫ x, (((Z : ℝ) / ‖x‖ : ℝ) : ℂ) * (star (p x) * phi s z P x)) +
        (∫ x, (Vv z P x : ℂ) * (star (p x) * phi s z P x)) =
      (((muq Z z P : ℚ) : ℝ) : ℂ) * inner2 p (phi s z P) + inner2 p (rs s Z z P) := by
  have h3 : 0 < z + z + z := by linarith
  let f0 : E3 → ℂ := fun x => ((pe P z ‖x‖ : ℝ) : ℂ)
  let L0 : E3 → ℂ := fun x =>
    ((pe (dl z (dl z P)) z ‖x‖ + 2 * (pe (dl z P) z ‖x‖ / ‖x‖) : ℝ) : ℂ)
  let N0 : E3 → ℂ := fun x => ((pe P z ‖x‖ / ‖x‖ : ℝ) : ℂ)
  let W1 : E3 → ℂ := fun x => ((pe (R2 z P) (z + z + z) ‖x‖ / ‖x‖ : ℝ) : ℂ)
  let r0 : E3 → ℂ := fun x =>
    (((pe (R1 Z z P) z ‖x‖ + pe (R2 z P) (z + z + z) ‖x‖) / ‖x‖ : ℝ) : ℂ)
  have mf : MemLp f0 2 := L2a P hz
  have mN : MemLp N0 2 := L2b P hz
  have mW : MemLp W1 2 := L2b _ h3
  have mL : MemLp L0 2 := by
    refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp
      ((L2a (dl z (dl z P)) hz).add ((L2b (dl z P) hz).const_mul 2))
    simp only [Pi.add_apply, L0]; push_cast; ring
  have k0 := pe_kin P hz hp hg hw
  have e1 : ∑ i, ∫ x, star (g i x) * Gr s z P i x = -((s : ℂ) * inner2 p L0) := by
    have : ∀ i, ∫ x, star (g i x) * Gr s z P i x =
        (s : ℂ) * ∫ x, star (g i x) * ((pe (dl z P) z ‖x‖ * (x i / ‖x‖) : ℝ) : ℂ) := by
      intro i
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Gr]; ring
    simp_rw [this]
    rw [← Finset.mul_sum, k0, mul_neg]; rfl
  have e2 : (∫ x, (((Z : ℝ) / ‖x‖ : ℝ) : ℂ) * (star (p x) * phi s z P x)) =
      (s : ℂ) * ((Z : ℂ) * inner2 p N0) := by
    unfold inner2
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [phi, N0]; push_cast; ring
  have e3 : (∫ x, (Vv z P x : ℂ) * (star (p x) * phi s z P x)) =
      (s : ℂ) * inner2 p (N0 + (1 : ℂ) • W1) := by
    unfold inner2
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [phi, N0, W1, Vv, R2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [← pe_mul]
    push_cast; ring
  have e4 : inner2 p (phi s z P) = (s : ℂ) * inner2 p f0 := by
    unfold inner2
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [phi, f0]; ring
  have e5 : inner2 p (rs s Z z P) = (s : ℂ) * inner2 p r0 := by
    unfold inner2
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [rs, r0]; ring
  have e6 : r0 =ᵐ[volume] (((N0 + (1 : ℂ) • W1) + (-(1 / 2) : ℂ) • L0) + (-(Z : ℂ)) • N0) +
      (-(((muq Z z P : ℚ) : ℝ) : ℂ)) • f0 := by
    filter_upwards [ne0_ae] with x hx
    have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have h0C : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast h0
    simp only [r0, N0, W1, L0, f0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, R1, R0, pe_add,
      pe_sm, pe_X]
    push_cast
    field_simp
    ring
  have m1 : MemLp (N0 + (1 : ℂ) • W1) 2 := mN.add (mW.const_smul (1 : ℂ))
  have m2 : MemLp ((N0 + (1 : ℂ) • W1) + (-(1 / 2) : ℂ) • L0) 2 :=
    m1.add (mL.const_smul (-(1 / 2) : ℂ))
  have m3 : MemLp (((N0 + (1 : ℂ) • W1) + (-(1 / 2) : ℂ) • L0) + (-(Z : ℂ)) • N0) 2 :=
    m2.add (mN.const_smul (-(Z : ℂ)))
  have e7 : inner2 p r0 = _ := he_inner_ae e6
  rw [he_inner_lin hp m3 mf, he_inner_lin hp m2 mN, he_inner_lin hp m1 mL] at e7
  rw [e1, e2, e3, e4, e5, e7]
  ring

/-! Overlap of a minimizer with a hydrogen orbital from a residual bound. -/
private abbrev HS := OMA.S_helium_hartree_fock_ground_state_unique.H1

private lemma ip_int {a b : E3 → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) :
    Integrable (fun x => star (a x) * b x) := ha.star.integrable_mul hb

private lemma sqexp {a b : E3 → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) (t : ℂ) :
    ∫ x, ‖a x - t * b x‖ ^ 2 = (∫ x, ‖a x‖ ^ 2) - 2 * (t * ∫ x, star (a x) * b x).re +
      ‖t‖ ^ 2 * ∫ x, ‖b x‖ ^ 2 := by
  have h1 : Integrable (fun x => ‖a x‖ ^ 2) := ha.norm.integrable_sq
  have h2 : Integrable (fun x => ‖b x‖ ^ 2) := hb.norm.integrable_sq
  have h3 : Integrable (fun x => t * (star (a x) * b x)) :=
    (ha.star.integrable_mul hb).const_mul t
  have h4 : (t * ∫ x, star (a x) * b x).re = ∫ x, (t * (star (a x) * b x)).re := by
    rw [← integral_const_mul]
    exact (Complex.reCLM.integral_comp_comm h3).symm
  have h5 : Integrable (fun x => (t * (star (a x) * b x)).re) := Complex.reCLM.integrable_comp h3
  have e : (fun x => ‖a x - t * b x‖ ^ 2) = fun x =>
      ‖a x‖ ^ 2 - 2 * (t * (star (a x) * b x)).re + ‖t‖ ^ 2 * ‖b x‖ ^ 2 := by
    funext x
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have h6 : Integrable (fun x => ‖a x‖ ^ 2 - 2 * (t * (star (a x) * b x)).re) :=
    h1.sub (h5.const_mul 2)
  rw [e, h4, integral_add h6 (h2.const_mul _),
    integral_sub h1 (h5.const_mul 2), integral_const_mul, integral_const_mul]

private lemma cs {a b : E3 → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) :
    ‖∫ x, star (a x) * b x‖ ^ 2 ≤ (∫ x, ‖a x‖ ^ 2) * ∫ x, ‖b x‖ ^ 2 := by
  set I := ∫ x, star (a x) * b x
  set A := ∫ x, ‖a x‖ ^ 2
  set B := ∫ x, ‖b x‖ ^ 2
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have h : ∀ l : ℝ, 0 ≤ A - 2 * (l * ‖I‖ ^ 2) + l ^ 2 * ‖I‖ ^ 2 * B := by
    intro l
    have h1 := sqexp ha hb ((l : ℂ) * star I)
    have h2 : 0 ≤ ∫ x, ‖a x - ((l : ℂ) * star I) * b x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h3 : (((l : ℂ) * star I) * I).re = l * ‖I‖ ^ 2 := by
      rw [mul_assoc, ← square_as_product, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h4 : ‖(l : ℂ) * star I‖ ^ 2 = l ^ 2 * ‖I‖ ^ 2 := by
      rw [norm_mul, norm_star, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h1, h3, h4] at h2
    exact h2
  by_cases hB0 : B = 0
  · rw [hB0, mul_zero]
    by_contra hc
    push Not at hc
    have h1 := h ((A + 1) / (2 * ‖I‖ ^ 2))
    rw [hB0, mul_zero, add_zero] at h1
    have h2 : 2 * ((A + 1) / (2 * ‖I‖ ^ 2) * ‖I‖ ^ 2) = A + 1 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hc.ne']; ring
    linarith
  · have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have h1 := h (1 / B)
    have h2 : A - 2 * (1 / B * ‖I‖ ^ 2) + (1 / B) ^ 2 * ‖I‖ ^ 2 * B = (A * B - ‖I‖ ^ 2) / B := by
      field_simp; ring
    rw [h2] at h1
    have := (div_nonneg_iff.mp h1)
    rcases this with h3 | h3 <;> linarith [h3.1, h3.2]

private lemma sqexpw {w : E3 → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) {a b : E3 → ℂ}
    (ha : MemLp a 2) (hb : MemLp b 2)
    (hia : Integrable (fun x => w x * ‖a x‖ ^ 2)) (hib : Integrable (fun x => w x * ‖b x‖ ^ 2))
    (t : ℂ) :
    ∫ x, w x * ‖a x - t * b x‖ ^ 2 = (∫ x, w x * ‖a x‖ ^ 2) -
      2 * (t * ∫ x, (w x : ℂ) * (star (a x) * b x)).re + ‖t‖ ^ 2 * ∫ x, w x * ‖b x‖ ^ 2 := by
  have h := sqexp (he_root_integrable hw hn ha.1 hia) (he_root_integrable hw hn hb.1 hib) t
  have e1 : ∀ (z : ℂ) x, ‖(Real.sqrt (w x) : ℂ) * z‖ ^ 2 = w x * ‖z‖ ^ 2 := by
    intro z x
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hn x)]
  have e2 : ∀ x, star ((Real.sqrt (w x) : ℂ) * a x) * ((Real.sqrt (w x) : ℂ) * b x) =
      (w x : ℂ) * (star (a x) * b x) := by
    intro x
    have : (Real.sqrt (w x) : ℂ) * (Real.sqrt (w x) : ℂ) = (w x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hn x)]
    rw [star_mul, show star (Real.sqrt (w x) : ℂ) = (Real.sqrt (w x) : ℂ) by simp, ← this]
    ring
  have e3 : ∀ x, (Real.sqrt (w x) : ℂ) * a x - t * ((Real.sqrt (w x) : ℂ) * b x) =
      (Real.sqrt (w x) : ℂ) * (a x - t * b x) := fun x => by ring
  simp_rw [e3, e1, e2] at h
  exact h

private lemma refF {Z : ℝ} {φ res : E3 → ℂ} {G : Fin 3 → E3 → ℂ} {V : E3 → ℝ}
    {mu : ℝ} (hφ : MemLp φ 2) (hG : ∀ i, MemLp (G i) 2) (hwφ : IsWeakGrad φ G)
    (hφ1 : inner2 φ φ = 1)
    (hcross : ∀ p g, MemLp p 2 → (∀ i, MemLp (g i) 2) → IsWeakGrad p g →
      (1 / 2 : ℂ) * (∑ i, ∫ x, star (g i x) * G i x) -
        (∫ x, ((Z / ‖x‖ : ℝ) : ℂ) * (star (p x) * φ x)) +
        (∫ x, (V x : ℂ) * (star (p x) * φ x)) = (mu : ℂ) * inner2 p φ + inner2 p res)
    (hort : inner2 φ res = 0) :
    (1 / 2 : ℝ) * (∑ i, ∫ x, ‖G i x‖ ^ 2) - (∫ x, Z / ‖x‖ * ‖φ x‖ ^ 2) +
      (∫ x, V x * ‖φ x‖ ^ 2) = mu := by
  have h := hcross φ G hφ hG hwφ
  rw [hφ1, hort, mul_one, add_zero] at h
  simp_rw [← square_as_product, ← Complex.ofReal_mul, integral_complex_ofReal] at h
  rw [← Complex.ofReal_sum] at h
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h'
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul,
    Complex.ofReal_re] at h'
  exact h'

set_option maxHeartbeats 1000000 in
private lemma core {Z : ℝ} (hZ : 0 < Z) {u φ res : E3 → ℂ} {G : Fin 3 → E3 → ℂ} {V : E3 → ℝ}
    {mu a ρ T s : ℝ} (hφ : MemLp φ 2) (hG : ∀ i, MemLp (G i) 2) (hwφ : IsWeakGrad φ G)
    (hφ1 : inner2 φ φ = 1) (hres : MemLp res 2) (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (hVi : ∀ f, HS f → Integrable (fun x => V x * ‖f x‖ ^ 2))
    (hCi : ∀ f, HS f → Integrable (fun x => Z / ‖x‖ * ‖f x‖ ^ 2))
    (hcross : ∀ p g, MemLp p 2 → (∀ i, MemLp (g i) 2) → IsWeakGrad p g →
      (1 / 2 : ℂ) * (∑ i, ∫ x, star (g i x) * G i x) -
        (∫ x, ((Z / ‖x‖ : ℝ) : ℂ) * (star (p x) * φ x)) +
        (∫ x, (V x : ℂ) * (star (p x) * φ x)) = (mu : ℂ) * inner2 p φ + inner2 p res)
    (hort : inner2 φ res = 0) (hnr : ∫ x, ‖res x‖ ^ 2 ≤ (ρ * a) ^ 2) (hρ : 0 ≤ ρ) (ha : 0 < a)
    (hmu : mu + Z ^ 2 / 8 = -a) (hu : MemLp u 2) (hu1 : inner2 u u = 1)
    (hgap : ∀ f, HS f → 0 ≤ ((1 / 2 : ℝ) * dirichlet f - ∫ x, Z / ‖x‖ * ‖f x‖ ^ 2) +
      Z ^ 2 / 8 * (inner2 f f).re + 3 * Z ^ 2 / 8 * ‖inner2 u f‖ ^ 2)
    (hs : inner2 u φ = (s : ℂ)) (hs0 : 0 < s) (hT0 : 0 ≤ T) (hT : 1 - s ^ 2 ≤ T ^ 2)
    (hfin : (982 / 1000 : ℝ) ^ 2 * (1 + 4 * ρ ^ 2 + 4 * ρ * T) ≤ s ^ 2)
    {p : E3 → ℂ} (hp : HS p) (hp1 : inner2 p p = 1)
    (hF : (1 / 2 : ℝ) * dirichlet p - (∫ x, Z / ‖x‖ * ‖p x‖ ^ 2) + (∫ x, V x * ‖p x‖ ^ 2) ≤ mu) :
    (982 / 1000 : ℝ) ≤ ‖inner2 u p‖ := by
  have hφH : HS φ := ⟨hφ, G, hG, hwφ⟩
  have hp' := hp
  obtain ⟨hpm, g, hg, hwp⟩ := hp'
  set t : ℂ := inner2 u p / s with ht
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  let Y : E3 → ℂ := fun x => p x - t * φ x
  have hYe : Y = p + (-t) • φ := by
    funext x; simp only [Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hYm : MemLp Y 2 := by rw [hYe]; exact hpm.add (hφ.const_smul (-t))
  have hgY : ∀ i, MemLp ((g + (-t) • G) i) 2 := fun i => by
    change MemLp (g i + (-t) • G i) 2
    exact (hg i).add ((hG i).const_smul (-t))
  have hwY : IsWeakGrad Y (g + (-t) • G) := by
    rw [hYe]; exact he_grad_linear hpm hg hwp hφ hG hwφ _
  have hYH : HS Y := ⟨hYm, _, hgY, hwY⟩
  have mass1 : ∀ f : E3 → ℂ, inner2 f f = 1 → ∫ x, ‖f x‖ ^ 2 = 1 := by
    intro f hf
    rw [inner_self_mass] at hf
    exact_mod_cast hf
  have mp := mass1 p hp1
  have mφ := mass1 φ hφ1
  have mu1 := mass1 u hu1
  have dirof : ∀ {f : E3 → ℂ} {k : Fin 3 → E3 → ℂ}, MemLp f 2 → (∀ i, MemLp (k i) 2) →
      IsWeakGrad f k → dirichlet f = ∑ i, ∫ x, ‖k i x‖ ^ 2 := by
    intro f k h1 h2 h3
    rw [he_dir h1 h2 h3]
    simp_rw [inner_self_mass, Complex.ofReal_re]
  have wm : Measurable (fun x : E3 => Z / ‖x‖) := measurable_const.div measurable_norm
  have wn : ∀ x : E3, 0 ≤ Z / ‖x‖ := fun x => by positivity
  have hFφ := refF hφ hG hwφ hφ1 hcross hort
  have hcr := hcross p g hpm hg hwp
  have huY : inner2 u Y = 0 := by
    have : inner2 u Y = inner2 u p - t * inner2 u φ := by
      unfold inner2
      rw [← integral_const_mul, ← integral_sub (ip_int hu hpm)
        ((ip_int hu hφ).const_mul t)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Y]; ring
    rw [this, hs, ht, div_mul_cancel₀ _ hsC, sub_self]
  set N := ∫ x, ‖Y x‖ ^ 2 with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  have N1 : N = 1 - 2 * (t * inner2 p φ).re + ‖t‖ ^ 2 := by
    have := sqexp hpm hφ t
    rw [mp, mφ, mul_one] at this
    exact this
  have dY : dirichlet Y = (∑ i, ∫ x, ‖g i x‖ ^ 2) -
      2 * (t * ∑ i, ∫ x, star (g i x) * G i x).re + ‖t‖ ^ 2 * ∑ i, ∫ x, ‖G i x‖ ^ 2 := by
    rw [dirof hYm hgY hwY]
    have : ∀ i, ∫ x, ‖(g + (-t) • G) i x‖ ^ 2 = (∫ x, ‖g i x‖ ^ 2) -
        2 * (t * ∫ x, star (g i x) * G i x).re + ‖t‖ ^ 2 * ∫ x, ‖G i x‖ ^ 2 := by
      intro i
      rw [← sqexp (hg i) (hG i) t]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg]
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Complex.re_sum, ← Finset.mul_sum]
  have cY := sqexpw wm wn hpm hφ (hCi p hp) (hCi φ hφH) t
  have vY := sqexpw hVm hV0 hpm hφ (hVi p hp) (hVi φ hφH) t
  have hg0 := hgap Y hYH
  rw [huY, norm_zero, inner_self_mass, Complex.ofReal_re] at hg0
  have hvp : 0 ≤ ∫ x, V x * ‖Y x‖ ^ 2 :=
    integral_nonneg fun x => mul_nonneg (hV0 x) (sq_nonneg _)
  rw [dirof hpm hg hwp] at hF
  have hcr2 : (1 / 2 : ℝ) * (t * ∑ i, ∫ x, star (g i x) * G i x).re -
      (t * ∫ x, ((Z / ‖x‖ : ℝ) : ℂ) * (star (p x) * φ x)).re +
      (t * ∫ x, (V x : ℂ) * (star (p x) * φ x)).re =
      mu * (t * inner2 p φ).re + (t * inner2 p res).re := by
    have h := congrArg (fun z : ℂ => (t * z).re) hcr
    rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul mu, ← Complex.sub_re, ← Complex.add_re,
      ← Complex.add_re]
    convert h using 2 <;> push_cast <;> ring
  have key : a * N ≤ -(2 * (t * inner2 p res).re) := by
    have e1 : (∫ x, Z / ‖x‖ * ‖Y x‖ ^ 2) = _ := cY
    have e2 : (∫ x, V x * ‖Y x‖ ^ 2) = _ := vY
    rw [dY, e1] at hg0
    rw [e2] at hvp
    have ha' : a = -(mu + Z ^ 2 / 8) := by linarith
    have hmN : mu * N = mu - 2 * (mu * (t * inner2 p φ).re) + ‖t‖ ^ 2 * mu := by rw [N1]; ring
    have hFφ2 := congrArg (fun z => ‖t‖ ^ 2 * z) hFφ
    simp only [mul_add, mul_sub] at hFφ2
    rw [ha']
    have hz : (3 * Z ^ 2 / 8 * (0 : ℝ) ^ 2) = 0 := by ring
    rw [hz] at hg0
    linarith only [hg0, hvp, hF, hcr2, hmN, hFφ2]
  have hYres : inner2 p res = inner2 Y res := by
    have : inner2 Y res = inner2 p res - star t * inner2 φ res := by
      unfold inner2
      rw [← integral_const_mul, ← integral_sub (ip_int hpm hres)
        ((ip_int hφ hres).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Y, star_sub, star_mul]; ring
    rw [this, hort, mul_zero, sub_zero]
  set y := Real.sqrt N with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hyN : y ^ 2 = N := Real.sq_sqrt hN0
  have b1 : ‖inner2 p res‖ ≤ y * (ρ * a) := by
    rw [hYres]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc _ ≤ N * ∫ x, ‖res x‖ ^ 2 := cs hYm hres
      _ ≤ N * (ρ * a) ^ 2 := by gcongr
      _ = _ := by rw [← hyN]; ring
  have b2 : y ≤ 2 * ‖t‖ * ρ := by
    have h1 : a * y ^ 2 ≤ 2 * (‖t‖ * (y * (ρ * a))) := by
      rw [hyN]
      refine key.trans ?_
      have h2 := (abs_le.mp (Complex.abs_re_le_norm (t * inner2 p res))).1
      rw [norm_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left b1 (norm_nonneg t)
      linarith
    by_cases h0 : y = 0
    · rw [h0]; positivity
    · have hyp : 0 < y := lt_of_le_of_ne hy0 (Ne.symm h0)
      have : (a * y) * y ≤ (a * y) * (2 * ‖t‖ * ρ) := by linarith only [h1]
      exact le_of_mul_le_mul_left this (by positivity)
  have b3 : ‖inner2 Y φ‖ ≤ y * T := by
    let q : E3 → ℂ := fun x => φ x - (s : ℂ) * u x
    have hq : MemLp q 2 := hφ.sub (hu.const_mul _)
    have hYu : inner2 Y u = 0 := by rw [inner_flip, huY, star_zero]
    have e1 : inner2 Y φ = ∫ x, star (Y x) * q x := by
      have : (∫ x, star (Y x) * q x) = inner2 Y φ - (s : ℂ) * inner2 Y u := by
        unfold inner2
        rw [← integral_const_mul, ← integral_sub (ip_int hYm hφ)
          ((ip_int hYm hu).const_mul _)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [q]; ring
      rw [this, hYu, mul_zero, sub_zero]
    have e2 : ∫ x, ‖q x‖ ^ 2 = 1 - s ^ 2 := by
      have h := sqexp hφ hu (s : ℂ)
      have h2 : (∫ x, star (φ x) * u x) = (s : ℂ) := by
        change inner2 φ u = _
        rw [inner_flip, hs]; simp
      rw [mφ, mu1, h2, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_real,
        Real.norm_eq_abs, sq_abs] at h
      change ∫ x, ‖q x‖ ^ 2 = _ at h
      rw [h]; ring
    rw [e1]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc _ ≤ N * ∫ x, ‖q x‖ ^ 2 := cs hYm hq
      _ ≤ N * T ^ 2 := by rw [e2]; gcongr
      _ = _ := by rw [← hyN]; ring
  have b4 : 1 ≤ y ^ 2 + 2 * (‖t‖ * (y * T)) + ‖t‖ ^ 2 := by
    have h := sqexp hYm hφ (-t)
    have e : (∫ x, ‖Y x - -t * φ x‖ ^ 2) = 1 := by
      rw [← mp]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Y]; congr 2; ring
    rw [e, mφ, norm_neg, mul_one, ← hN, ← hyN] at h
    have h2 := (abs_le.mp (Complex.abs_re_le_norm (-t * inner2 Y φ))).1
    rw [norm_mul, norm_neg] at h2
    have h3 := mul_le_mul_of_nonneg_left b3 (norm_nonneg t)
    have h4 : (-t * ∫ x, star (Y x) * φ x).re = (-t * inner2 Y φ).re := rfl
    rw [h4] at h
    linarith
  have b5 : 1 ≤ ‖t‖ ^ 2 * (1 + 4 * ρ ^ 2 + 4 * ρ * T) := by
    have h1 : y ^ 2 ≤ (2 * ‖t‖ * ρ) ^ 2 := by gcongr
    have h2 : ‖t‖ * (y * T) ≤ ‖t‖ * ((2 * ‖t‖ * ρ) * T) := by gcongr
    linarith only [h1, h2, b4]
  have b6 : ‖inner2 u p‖ = ‖t‖ * s := by
    rw [ht, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0,
      div_mul_cancel₀ _ hs0.ne']
  rw [b6]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc (982 / 1000 : ℝ) ^ 2 ≤ (982 / 1000 : ℝ) ^ 2 * (‖t‖ ^ 2 * (1 + 4 * ρ ^ 2 + 4 * ρ * T)) :=
        le_mul_of_one_le_right (by positivity) b5
    _ = ‖t‖ ^ 2 * ((982 / 1000 : ℝ) ^ 2 * (1 + 4 * ρ ^ 2 + 4 * ρ * T)) := by ring
    _ ≤ ‖t‖ ^ 2 * s ^ 2 := by gcongr
    _ = _ := by ring


private lemma hpairint : ∀ f g, HS f → HS g →
    Integrable (fun z : E3 × E3 => ‖f z.1‖^2 * ‖g z.2‖^2 / dist z.1 z.2) (volume.prod volume) := by
  intro f g hf hg
  obtain ⟨hg, k, hk, hgk⟩ := hg
  exact coulomb_prod_integrable_sq (gv := k) hf.1 ⟨hg, hk, hgk⟩

/-- The Coulomb form is positive on differences of densities. -/
private lemma density_pos {p q : E3 → ℂ} (hp : HS p) (hq : HS q) :
    2 * (∫ x, ∫ y, ‖p x‖ ^ 2 * ‖q y‖ ^ 2 / dist x y) ≤
      (∫ x, ∫ y, ‖p x‖ ^ 2 * ‖p y‖ ^ 2 / dist x y) +
      ∫ x, ∫ y, ‖q x‖ ^ 2 * ‖q y‖ ^ 2 / dist x y := by
  obtain ⟨K, hK, hn, h⟩ := he_riesz
  let R : (E3 → ℂ) → E3 → ℝ := fun a z => ∫ x, K z x * ‖a x‖ ^ 2
  have hR : ∀ (a : E3 → ℂ) z, (∫ x, (K z x : ℂ) * (star (a x) * a x)) = (R a z : ℂ) := by
    intro a z
    simp_rw [← square_as_product, ← Complex.ofReal_mul]
    exact integral_complex_ofReal
  have main : ∀ a b, HS a → HS b → Integrable (fun z => R a z * R b z) ∧
      (∫ z, R a z * R b z) = ∫ x, ∫ y, ‖a x‖ ^ 2 * ‖b y‖ ^ 2 / dist x y := by
    intro a b ha hb
    obtain ⟨h1, h2⟩ := he_Kpair hpairint K hK hn h a b a b ha hb ha hb
    simp only [hR, ← Complex.ofReal_mul] at h1 h2
    have e : ∀ x y, star (a x * b y) * (a x * b y) / (dist x y : ℂ) =
        ((‖a x‖ ^ 2 * ‖b y‖ ^ 2 / dist x y : ℝ) : ℂ) := by
      intro x y
      rw [← square_as_product, norm_mul, mul_pow]; push_cast; ring
    simp_rw [e, integral_complex_ofReal] at h2
    refine ⟨?_, by exact_mod_cast h2⟩
    have := Complex.reCLM.integrable_comp h1
    simpa using this
  obtain ⟨i1, e1⟩ := main p p hp hp
  obtain ⟨i2, e2⟩ := main p q hp hq
  obtain ⟨i3, e3⟩ := main q q hq hq
  rw [← e1, ← e2, ← e3, ← integral_const_mul, ← integral_add i1 i3]
  refine integral_mono (i2.const_mul 2) (i1.add i3) fun z => ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (R p z - R q z)]

private lemma r_ne (x : E3) (hx : x ≠ 0) : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx

set_option maxHeartbeats 1600000 in
private lemma assemble {Z : ℕ} (hZ : 2 ≤ Z) {z : ℚ} {P : List ℚ} {rho T : ℚ}
    (hgood : goodP Z z P rho T)
    (hgapZ : let u := fun x : E3 => ((Real.sqrt ((Z : ℝ) ^ 3 / π) * Real.exp (-(Z : ℝ) * ‖x‖) : ℝ) : ℂ)
      MemLp u 2 ∧ inner2 u u = 1 ∧ ∀ f : E3 → ℂ, HS f →
      0 ≤ ((1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        (Z : ℝ) ^ 2 / 8 * (inner2 f f).re + 3 * (Z : ℝ) ^ 2 / 8 * ‖inner2 u f‖ ^ 2)
    {p : E3 → ℂ} (hp : HS p) (hp1 : inner2 p p = 1)
    (hmin : ∀ f, HS f → inner2 f f = 1 →
      2 * ((1 / 2 : ℝ) * dirichlet p - ∫ x, (Z : ℝ) / ‖x‖ * ‖p x‖ ^ 2) +
        (∫ x, ∫ y, ‖p x‖ ^ 2 * ‖p y‖ ^ 2 / dist x y) ≤
      2 * ((1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) +
        ∫ x, ∫ y, ‖f x‖ ^ 2 * ‖f y‖ ^ 2 / dist x y) :
    2 * ((1 / 2 : ℝ) * dirichlet p - ∫ x, (Z : ℝ) / ‖x‖ * ‖p x‖ ^ 2) +
        (∫ x, ∫ y, ‖p x‖ ^ 2 * ‖p y‖ ^ 2 / dist x y) ≤ -(143 / 200) * (Z : ℝ) ^ 2 ∧
    982 / 1000 ≤ ‖inner2 (fun x : E3 =>
      ((Real.sqrt ((Z : ℝ) ^ 3 / π) * Real.exp (-(Z : ℝ) * ‖x‖) : ℝ) : ℂ)) p‖ := by
  obtain ⟨hz, hn, l1, l2, l3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := hgood
  obtain ⟨hu, hu1, hgap⟩ := hgapZ
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hZQ : (0 : ℚ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hnR : (0 : ℝ) < (nu z P : ℝ) := by exact_mod_cast hn
  have hpi := Real.pi_pos
  set s : ℝ := Real.sqrt (1 / (nu z P : ℝ) / (4 * π)) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 1 / (nu z P : ℝ) / (4 * π) := Real.sq_sqrt (by positivity)
  have hs : 4 * π * s ^ 2 = 1 / (nu z P : ℝ) := by rw [hs2]; field_simp
  have hzz : 0 < z + z := by linarith
  have h3z : 0 < z + z + z := by linarith
  have h4z : 0 < z + (z + z + z) := by linarith
  have h4z' : 0 < z + z + (z + z) := by linarith
  have h6z : 0 < z + z + z + (z + z + z) := by linarith
  obtain ⟨mφ, mG, wφ⟩ := phi_H s hz P
  have hφH : HS (phi s z P) := ⟨mφ, _, mG, wφ⟩
  have cast_mul : ∀ {c d : ℝ}, s ^ 2 * (4 * π * c) = d ↔ c / (nu z P : ℝ) = d := by
    intro c d
    rw [show s ^ 2 * (4 * π * c) = (4 * π * s ^ 2) * c by ring, hs, one_div_mul_eq_div]
  have nφ : ∫ x, ‖phi s z P x‖ ^ 2 = 1 := by
    simp_rw [phi_sq]
    rw [integral_const_mul, (int0 _ hzz).2]
    exact cast_mul.mpr (div_self hnR.ne')
  have hφ1 : inner2 (phi s z P) (phi s z P) = 1 := by rw [inner_self_mass, nφ]; simp
  have hnewt : ∀ x : E3, x ≠ 0 → ∫ y, ‖phi s z P y‖ ^ 2 / dist x y = Vv z P x :=
    fun x hx => phi_newton hz hn l1 l2 l3 hs hx
  have hV0 : ∀ x, 0 ≤ Vv z P x := by
    intro x
    by_cases hx : x = 0
    · simp [Vv, hx]
    · rw [← hnewt x hx]
      exact integral_nonneg fun y => by positivity
  have hVm : Measurable (Vv z P) := (measurable_const.add (pe_meas _ _)).div measurable_norm
  have hin : ∀ (f : E3 → ℂ) x, x ≠ 0 →
      ∫ y, ‖f x‖ ^ 2 * ‖phi s z P y‖ ^ 2 / dist x y = Vv z P x * ‖f x‖ ^ 2 := by
    intro f x hx
    simp_rw [mul_div_assoc]
    rw [integral_const_mul, hnewt x hx, mul_comm]
  have hdens : ∀ f : E3 → ℂ, ∫ x, ∫ y, ‖f x‖ ^ 2 * ‖phi s z P y‖ ^ 2 / dist x y =
      ∫ x, Vv z P x * ‖f x‖ ^ 2 := by
    intro f
    refine integral_congr_ae ?_
    filter_upwards [ne0_ae] with x hx
    exact hin f x hx
  have hVi : ∀ f, HS f → Integrable (fun x => Vv z P x * ‖f x‖ ^ 2) := by
    intro f hf
    refine (hpairint f _ hf hφH).integral_prod_left.congr ?_
    filter_upwards [ne0_ae] with x hx
    exact hin f x hx
  have hCi : ∀ f, HS f → Integrable (fun x => (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2) := by
    intro f hf
    obtain ⟨hf, g, hg, hfg⟩ := hf
    have hh := (coulomb_grad_bound (f := f) (g := g) ⟨hf, hg, hfg⟩ 0).1
    refine (hh.const_mul (Z : ℝ)).congr (Eventually.of_forall fun x => ?_)
    simp only [sub_zero]; ring
  have mres : MemLp (rs s Z z P) 2 := by
    refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp
      (((L2b (R1 Z z P) hz).add (L2b (R2 z P) h3z)).const_mul (s : ℂ))
    simp only [Pi.add_apply, rs]; push_cast; ring
  have hcross : ∀ q g, MemLp q 2 → (∀ i, MemLp (g i) 2) → IsWeakGrad q g → _ :=
    fun q g h1 h2 h3 => phi_cross (s := s) Z (P := P) hz h1 h2 h3
  have hort : inner2 (phi s z P) (rs s Z z P) = 0 := by
    have e : inner2 (phi s z P) (rs s Z z P) = ((s ^ 2 * ∫ x : E3,
        (pe (lmul P (R1 Z z P)) (z + z) ‖x‖ / ‖x‖ +
          pe (lmul P (R2 z P)) (z + (z + z + z)) ‖x‖ / ‖x‖) : ℝ) : ℂ) := by
      unfold inner2
      rw [← integral_const_mul, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [phi, rs, ← pe_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [e, integral_add (int1 _ hzz).1 (int1 _ h4z).1, (int1 _ hzz).2, (int1 _ h4z).2]
    have g4' : (lJ (z + z) 0 (0 :: lmul P (R1 Z z P)) : ℝ) +
        (lJ (z + (z + z + z)) 0 (0 :: lmul P (R2 z P)) : ℝ) = 0 := by exact_mod_cast g4
    rw [← mul_add, g4']; simp
  have hres2 : ∫ x, ‖rs s Z z P x‖ ^ 2 = (res2 Z z P : ℝ) := by
    have e : ∀ x : E3, ‖rs s Z z P x‖ ^ 2 = s ^ 2 *
        (pe (lmul (R1 Z z P) (R1 Z z P)) (z + z) ‖x‖ / ‖x‖ ^ 2 +
        2 * (pe (lmul (R1 Z z P) (R2 z P)) (z + (z + z + z)) ‖x‖ / ‖x‖ ^ 2) +
        pe (lmul (R2 z P) (R2 z P)) (z + z + z + (z + z + z)) ‖x‖ / ‖x‖ ^ 2) := by
      intro x
      unfold rs
      rw [norm_mul, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, ← pe_mul, ← pe_mul, ← pe_mul]
      ring
    simp_rw [e]
    have i12 : Integrable (fun x : E3 => pe (lmul (R1 Z z P) (R1 Z z P)) (z + z) ‖x‖ / ‖x‖ ^ 2 +
        2 * (pe (lmul (R1 Z z P) (R2 z P)) (z + (z + z + z)) ‖x‖ / ‖x‖ ^ 2)) :=
      (int2 _ hzz).1.add ((int2 _ h4z).1.const_mul 2)
    rw [integral_const_mul, integral_add i12 (int2 _ h6z).1,
      integral_add (int2 _ hzz).1 ((int2 _ h4z).1.const_mul 2), integral_const_mul,
      (int2 _ hzz).2, (int2 _ h4z).2, (int2 _ h6z).2,
      show ∀ a b c : ℝ, 4 * π * a + 2 * (4 * π * b) + 4 * π * c = 4 * π * (a + 2 * b + c) from
        fun a b c => by ring]
    refine cast_mul.mpr ?_
    unfold res2; push_cast; rfl
  have hD : ∫ x, Vv z P x * ‖phi s z P x‖ ^ 2 = (Dq z P : ℝ) := by
    have e : ∀ x : E3, Vv z P x * ‖phi s z P x‖ ^ 2 = s ^ 2 *
        (pe (P2 P) (z + z) ‖x‖ / ‖x‖ + pe (lmul (VP z P) (P2 P)) (z + z + (z + z)) ‖x‖ / ‖x‖) := by
      intro x
      rw [phi_sq, ← pe_mul]; unfold Vv; ring
    simp_rw [e]
    rw [integral_const_mul, integral_add (int1 _ hzz).1 (int1 _ h4z').1, (int1 _ hzz).2,
      (int1 _ h4z').2, ← mul_add]
    refine cast_mul.mpr ?_
    unfold Dq; push_cast; rfl
  have hFφ := refF (Z := (Z : ℝ)) mφ mG wφ hφ1 hcross hort
  have dφ : dirichlet (phi s z P) = ∑ i, ∫ x, ‖Gr s z P i x‖ ^ 2 := by
    rw [he_dir mφ mG wφ]
    simp_rw [inner_self_mass, Complex.ofReal_re]
  rw [← dφ, hD] at hFφ
  have hm := hmin _ hφH hφ1
  rw [hdens, hD] at hm
  have g12' : 2 * (muq Z z P : ℝ) - (Dq z P : ℝ) ≤ -(143 / 200) * (Z : ℝ) ^ 2 := by
    have : ((2 * muq Z z P - Dq z P : ℚ) : ℝ) ≤ ((-(143 / 200) * (Z : ℚ) ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast g12
    push_cast at this; linarith
  refine ⟨by linarith, ?_⟩
  have hpos := density_pos hp hφH
  rw [hdens, hdens, hD] at hpos
  have hF : (1 / 2 : ℝ) * dirichlet p - (∫ x, (Z : ℝ) / ‖x‖ * ‖p x‖ ^ 2) +
      (∫ x, Vv z P x * ‖p x‖ ^ 2) ≤ (muq Z z P : ℝ) := by linarith
  -- the overlap of the trial orbital
  set c : ℝ := Real.sqrt ((Z : ℝ) ^ 3 / π) with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 = (Z : ℝ) ^ 3 / π := Real.sq_sqrt (by positivity)
  have hSjR : (0 : ℝ) < (Sj Z z P : ℝ) := by exact_mod_cast g9
  set S : ℝ := c * s * (4 * π * (Sj Z z P : ℝ)) with hS
  have hS0 : 0 < S := by positivity
  have hS2 : S ^ 2 = 4 * (Z : ℝ) ^ 3 * (Sj Z z P : ℝ) ^ 2 / (nu z P : ℝ) := by
    rw [hS, mul_pow, mul_pow, hc2, hs2]; field_simp
  have hov : inner2 (fun x : E3 => ((c * Real.exp (-(Z : ℝ) * ‖x‖) : ℝ) : ℂ)) (phi s z P) =
      (S : ℂ) := by
    have hZz : 0 < (Z : ℚ) + z := by linarith
    have e : inner2 (fun x : E3 => ((c * Real.exp (-(Z : ℝ) * ‖x‖) : ℝ) : ℂ)) (phi s z P) =
        ((c * s * ∫ x : E3, pe (lmul [1] P) ((Z : ℚ) + z) ‖x‖ : ℝ) : ℂ) := by
      unfold inner2
      rw [← integral_const_mul, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have h1 : pe [1] (Z : ℚ) ‖x‖ = Real.exp (-(Z : ℝ) * ‖x‖) := by simp [pe, ev]
      simp only [phi, ← pe_mul, h1, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [e, (int0 _ hZz).2]; rfl
  set a : ℝ := -((muq Z z P : ℝ) + (Z : ℝ) ^ 2 / 8) with ha
  have ha0 : 0 < a := by
    have : ((0 : ℚ) : ℝ) < ((-(muq Z z P + (Z : ℚ) ^ 2 / 8) : ℚ) : ℝ) := by exact_mod_cast g5
    push_cast at this; linarith
  refine core (Z := (Z : ℝ)) (a := a) (ρ := (rho : ℝ)) (T := (T : ℝ)) (s := S) hZ0 mφ mG wφ hφ1 mres
    hVm hV0 hVi hCi hcross hort ?_ (by exact_mod_cast g6) ha0 (by rw [ha]; ring) hu hu1 hgap hov hS0
    (by exact_mod_cast g7) ?_ ?_ hp hp1 hF
  · rw [hres2]
    have : ((res2 Z z P : ℚ) : ℝ) ≤ (((rho * -(muq Z z P + (Z : ℚ) ^ 2 / 8)) ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast g8
    push_cast at this; rw [ha]; linarith
  · rw [hS2]
    have : ((1 - 4 * (Z : ℚ) ^ 3 * Sj Z z P ^ 2 / nu z P : ℚ) : ℝ) ≤ ((T ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast g10
    push_cast at this; linarith
  · rw [hS2]
    have : (((982 / 1000) ^ 2 * (1 + 4 * rho ^ 2 + 4 * rho * T) : ℚ) : ℝ) ≤
        ((4 * (Z : ℚ) ^ 3 * Sj Z z P ^ 2 / nu z P : ℚ) : ℝ) := by exact_mod_cast g11
    push_cast at this; linarith

private instance (Z : ℕ) (z : ℚ) (P : List ℚ) (rho T : ℚ) : Decidable (goodP Z z P rho T) := by
  unfold goodP; infer_instance

private lemma good_two : goodP 2 (12 / 5) [1, 19960 / 100000 * 2, 7339 / 100000 * 4, 2087 / 100000 * 8,
    -427 / 100000 * 16, 150 / 100000 * 32, -16 / 100000 * 64, 1 / 100000 * 128] (27 / 10000) (18 / 100) := by
  decide +kernel

private def trial (Z : ℕ) : List ℚ := [1, 0, (Z : ℚ) / 9]

private lemma good_rest : ∀ Z : Fin 35, 3 ≤ Z.val →
    goodP Z.val (Z.val : ℚ) (trial Z.val) (28 / 1000) (if Z.val = 3 then 122 / 1000 else 94 / 1000) := by
  decide +kernel

end OMA.P_helium_hartree_fock_ground_state_unique_R1_H2_R1_H2

open OMA.P_helium_hartree_fock_ground_state_unique_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_helium_hartree_fock_ground_state_unique_R1_H2_R1.H2 := by
  intro Z hZ hmax u p hp hp1 hmin
  by_cases h2 : Z = 2
  · subst h2
    exact assemble hZ good_two (gap_H1_Z 2 hZ) hp hp1 hmin
  · exact assemble hZ (good_rest ⟨Z, by omega⟩ (by simp only; omega)) (gap_H1_Z Z hZ) hp hp1 hmin
