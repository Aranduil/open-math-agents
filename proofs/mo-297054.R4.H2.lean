import OMAReductions.R_mo_297054_R4
import Mathlib

/-!
Adapted under the MIT License from Mira-Cult/math, "Lean proof of the Krzyż coefficient conjecture"
(https://github.com/Mira-Cult/math/tree/85b63806bb4c38a7615f8bb7b33cc95835236d92/notes/analysis/krzyz/lean).
Original MIT License notice:
  Copyright (c) 2026 Mira and the respective contributors
  Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
  associated documentation files (the "Software"), to deal in the Software without restriction, including
  without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
  following conditions: The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.
Statement mo-297054 credited to @Dugongue.
This closed 5-file atomic reduction tree partitions the 150-module formal proof of Krzyż's conjecture
into 2 reductions and 3 leaf proofs (each <= 420 KB).
-/

-- === MOD 66: Krzyz.SlitGrowth ===
noncomputable section
open Filter Topology Set Bornology Asymptotics
namespace Krzyz
private lemma quadratic_decay {V : ℂ → ℂ} {L : ℂ}
    (h : Tendsto (fun q => q ^ 2 * V q) (cobounded ℂ) (𝓝 L)) :
    V =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) := by
  apply IsBigO.of_bound (‖L‖ + 1)
  filter_upwards [eventually_ne_cobounded (0 : ℂ),
    h.norm.eventually (gt_mem_nhds (show ‖L‖ < ‖L‖ + 1 by linarith))] with q hq he
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr hq) 2), mul_comm]
  rw [norm_mul, norm_pow] at he
  exact he.le
namespace QuotientOn
variable (p : QuotientOn) {Z : ℂ → ℂ} {u : ℂ}
theorem scaled_remainder (hd : ∀ z, p.D z = z - u)
    (hf : DifferentiableAt ℂ p.F u) (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (Z q)) :
    Tendsto (fun q => q ^ 2 * (Z q - u - p.F u / q)) (cobounded ℂ)
      (𝓝 (p.F u * deriv p.F u)) := by
  have hz := p.tends_to_pole hd hs
  have hw := (continuousAt_dslope_same.mpr hf).tendsto.comp hz
  rw [dslope_same] at hw
  apply ((hf.continuousAt.tendsto.comp hz).mul hw).congr'
  filter_upwards [hs, eventually_ne_cobounded (0 : ℂ)] with q hq hne
  have he : p.F (Z q) = q * (Z q - u) := by rw [hq.2, hd]
  have hslope : (Z q - u) * dslope p.F u (Z q) = p.F (Z q) - p.F u :=
    sub_smul_dslope p.F u (Z q)
  change p.F (Z q) * dslope p.F u (Z q) = _
  rw [he, mul_assoc, hslope, he]
  field_simp
theorem expansion (hd : ∀ z, p.D z = z - u)
    (hf : AnalyticAt ℂ p.F u) (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (Z q)) :
    (fun q => Z q - u - p.F u / q) =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) :=
  quadratic_decay (p.scaled_remainder hd hf.differentiableAt hs)
end QuotientOn
theorem Slit.im_bound_of_expansion {Z : ℂ → ℂ} {u A : ℝ}
    (he : (fun q => Z q - (u : ℂ) - (A : ℂ) / q) =O[cobounded ℂ]
      (fun q : ℂ => (‖q‖ ^ 2)⁻¹)) :
    ∃ C > 0, ∀ᶠ q in cobounded ℂ, |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  obtain ⟨D, hD, hb⟩ := he.exists_pos
  refine ⟨D + |A|, by positivity, ?_⟩
  filter_upwards [hb.bound] with q hq
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv] at hq
  have h₁ : |(Z q).im - ((A : ℂ) / q).im| ≤ D / ‖q‖ ^ 2 := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm _).trans hq
  have h₂ : |((A : ℂ) / q).im| = |A| * |q.im| / ‖q‖ ^ 2 := by
    simp [Complex.div_im, Complex.normSq_eq_norm_sq, abs_div, abs_mul,
      abs_of_nonneg (sq_nonneg ‖q‖)]
  calc
    |(Z q).im| ≤ |(Z q).im - ((A : ℂ) / q).im| + |((A : ℂ) / q).im| :=
      sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
    _ ≤ D / ‖q‖ ^ 2 + |A| * |q.im| / ‖q‖ ^ 2 := add_le_add h₁ h₂.le
    _ ≤ _ := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [abs_nonneg A, mul_nonneg hD.le (abs_nonneg q.im)]
theorem Slit.bounds_of_decay {V : ℂ → ℂ}
    (h : V =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ → ‖V q‖ ≤ C / ‖q‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := h.exists_pos
  obtain ⟨s, -, hs⟩ := hasBasis_cobounded_norm.eventually_iff.mp hb.bound
  refine ⟨C, max s 1, hC, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro q hq
  have hle := hs (x := q) ((le_max_left s 1).trans hq)
  rwa [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv] at hle
theorem Slit.bounds_of_expansion {Z : ℂ → ℂ} {u A : ℝ}
    (he : (fun q => Z q - (u : ℂ) - (A : ℂ) / q) =O[cobounded ℂ]
      (fun q : ℂ => (‖q‖ ^ 2)⁻¹))
    (hd : deriv Z =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ →
      ‖Z q - (u : ℂ) - (A : ℂ) / q‖ ≤ C / ‖q‖ ^ 2 ∧
      ‖deriv Z q‖ ≤ C / ‖q‖ ^ 2 ∧
      |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  obtain ⟨B, S, hB, hS, hb⟩ := Slit.bounds_of_decay he
  obtain ⟨D, T, -, -, hd'⟩ := Slit.bounds_of_decay hd
  obtain ⟨M, -, hm⟩ := Slit.im_bound_of_expansion he
  obtain ⟨U, -, hu⟩ := hasBasis_cobounded_norm.eventually_iff.mp hm
  refine ⟨max B (max D M), max S (max T U), lt_max_of_lt_left hB, lt_max_of_lt_left hS, ?_⟩
  intro q hq
  obtain ⟨hs, ht, hu'⟩ := (show S ≤ ‖q‖ ∧ T ≤ ‖q‖ ∧ U ≤ ‖q‖ by simpa [max_le_iff] using hq)
  refine ⟨(hb q hs).trans ?_, (hd' q ht).trans ?_, (hu (x := q) hu').trans ?_⟩
  · exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)) (sq_nonneg _)
namespace Phase.OnePole
variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {j : Fin N} {K : Set ℂ}
  {l r : ℝ} {Z : ℂ → ℂ}
theorem expansion {u : ℂ} (s : OnePole a n j u K)
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    (fun q => Z q - u - 2 * n * (a.mass j : ℂ) / q) =O[cobounded ℂ]
      (fun q : ℂ => (‖q‖ ^ 2)⁻¹) := by
  have hu : s.quotient.F u = 2 * n * (a.mass j : ℂ) := by simp [quotient, cleared]
  rw [← hu]
  exact s.quotient.expansion (fun _ => rfl) (analytic_cleared a s.degree s.pole)
    ((Slit.Geometry.outside_compact l r).mono hs)
theorem derivative_decay {u : ℂ} (s : OnePole a n j u K)
    (ha : AnalyticOnNhd ℂ Z (Slit.target l r))
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    deriv Z =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) :=
  quadratic_decay (s.limit_derivative ha hs)
theorem im_bound {u : ℝ} (s : OnePole a n j (u : ℂ) K)
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    ∃ C > 0, ∀ᶠ q in cobounded ℂ, |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  apply Slit.im_bound_of_expansion (u := u) (A := 2 * n * a.mass j)
  push_cast
  exact s.expansion hs
theorem im_bound_upper {u : ℝ} (s : OnePole a n j (u : ℂ) K)
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    ∃ C > 0, ∀ᶠ q in cobounded ℂ, 0 ≤ q.im → |(Z q).im| ≤ C * (q.im + 1) / ‖q‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := s.im_bound hs
  refine ⟨C, hC, hb.mono fun q hq hy => ?_⟩
  rwa [abs_of_nonneg hy] at hq
theorem bounds {u : ℝ} (s : OnePole a n j (u : ℂ) K)
    (ha : AnalyticOnNhd ℂ Z (Slit.target l r))
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ →
      ‖Z q - (u : ℂ) - ((2 * n * a.mass j : ℝ) : ℂ) / q‖ ≤ C / ‖q‖ ^ 2 ∧
      ‖deriv Z q‖ ≤ C / ‖q‖ ^ 2 ∧
      |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  apply Slit.bounds_of_expansion _ (s.derivative_decay ha hs)
  push_cast
  exact s.expansion hs
theorem bounds_with_deriv {u : ℝ} (s : OnePole a n j (u : ℂ) K)
    (ha : AnalyticOnNhd ℂ Z (Slit.target l r))
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ →
      DifferentiableAt ℂ Z q ∧
      ‖Z q - (u : ℂ) - ((2 * n * a.mass j : ℝ) : ℂ) / q‖ ≤ C / ‖q‖ ^ 2 ∧
      ‖deriv Z q‖ ≤ C / ‖q‖ ^ 2 ∧
      |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  obtain ⟨C, R, hC, hR, h⟩ := s.bounds ha hs
  obtain ⟨S, -, hS⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (Slit.Geometry.outside_compact l r)
  refine ⟨C, max R S, hC, lt_max_of_lt_left hR, ?_⟩
  intro q hq
  exact ⟨(ha q (hS ((le_max_right R S).trans hq))).differentiableAt,
    h q ((le_max_left R S).trans hq)⟩
end Phase.OnePole
theorem Slit.bounded_of_solves {p : QuotientOn} {l r : ℝ} {Z : ℂ → ℂ}
    (hs : ∀ q ∈ Slit.target l r, p.Solves q (Z q)) :
    ∃ B > 0, ∀ q ∈ Slit.target l r, ‖Z q‖ ≤ B := by
  obtain ⟨B, hb⟩ := p.compact.isBounded.exists_norm_le
  exact ⟨max B 1, lt_max_of_lt_right zero_lt_one,
    fun q hq => (hb _ (hs q hq).1).trans (le_max_left B 1)⟩
theorem Slit.bounded_closed_upper {p : QuotientOn} {l r : ℝ} {Z : ℂ → ℂ}
    (hs : ∀ q ∈ Slit.target l r, p.Solves q (Z q))
    (hc : ContinuousOn Z {q : ℂ | 0 ≤ q.im}) :
    ∃ B > 0, ∀ q : ℂ, 0 ≤ q.im → ‖Z q‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := Slit.bounded_of_solves hs
  refine ⟨B, hB, ?_⟩
  intro q hq
  let line (y : ℝ) := q + y * Complex.I
  have hpos : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < (line y).im := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa [line] using add_pos_of_nonneg_of_pos hq (show 0 < y from hy)
  have ht : Tendsto line (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] q) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos.mono fun _ h => h.le⟩
    have hline : Continuous line := by unfold line; fun_prop
    simpa [line] using (hline.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact le_of_tendsto ((hc q hq).tendsto.comp ht).norm
    (hpos.mono fun _ h => hb _ (Slit.mem_target.mpr (Or.inl h.ne')))
end Krzyz
end

-- === MOD 67: Krzyz.UpperLine ===
noncomputable section
open Set MeasureTheory Filter Topology Bornology Asymptotics Complex
namespace Krzyz.Slit
variable {F : ℂ → ℂ} {y : ℝ}
private lemma upper_decay
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    ∃ C > 0, ∃ R : ℝ, ∀ T : ℝ, R ≤ T → 0 < T → ∀ z ∈ Krzyz.Slit.upper, T ≤ ‖z‖ →
      ‖F z‖ ≤ C / T ^ 2 := by
  obtain ⟨C, hC, hc⟩ := hdecay.exists_pos
  obtain ⟨R, _, hR⟩ := atTop_basis.cobounded_of_norm.eventually_iff.mp
    (eventually_inf_principal.mp hc.bound)
  refine ⟨C, hC, R, fun T ht ht' z hz hn => ?_⟩
  have hb := hR (show R ≤ ‖z‖ from ht.trans hn) hz
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2)⁻¹), ← div_eq_mul_inv] at hb
  exact hb.trans (div_le_div_of_nonneg_left hC.le (by positivity) (by gcongr))
theorem integrable_upper_line (hc : ContinuousOn F Krzyz.Slit.upper)
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹))
    (hy : 0 < y) : Integrable (fun t : ℝ => F (t + y * I)) := by
  have hu (t : ℝ) : (t : ℂ) + y * I ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper] using hy
  have hcont : Continuous (fun t : ℝ => F (t + y * I)) :=
    hc.comp_continuous (f := fun t : ℝ => (t : ℂ) + y * I) (by fun_prop) hu
  apply hcont.locallyIntegrable.integrable_of_isBigO_cocompact _
    (integrable_inv_one_add_sq.integrableAtFilter _)
  obtain ⟨C, hC, R, hb⟩ := upper_decay hdecay
  apply IsBigO.of_bound (2 * C)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop R,
    tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with t hR ht
  have hn : ‖t‖ ≤ ‖(t : ℂ) + y * I‖ := by
    simpa [Real.norm_eq_abs] using abs_re_le_norm ((t : ℂ) + y * I)
  have hp : 0 < ‖t‖ := zero_lt_one.trans_le ht
  refine (hb ‖t‖ hR hp _ (hu t) hn).trans ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 + t ^ 2)⁻¹), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity), mul_comm 2 C, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Real.norm_eq_abs, sq_abs]
  have hs : 1 ≤ t ^ 2 := by simpa [Real.norm_eq_abs] using one_le_pow₀ ht (n := 2)
  linarith
private lemma edge_limit
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹))
    (a b : ℝ → ℝ) (p : ℝ → ℝ → ℂ)
    (he : ∀ᶠ T in atTop, |b T - a T| ≤ 2 * T ∧
      ∀ t ∈ uIoc (a T) (b T), p T t ∈ Krzyz.Slit.upper ∧ T ≤ ‖p T t‖) :
    Tendsto (fun T => ∫ t in a T..b T, F (p T t)) atTop (𝓝 0) := by
  obtain ⟨C, hC, R, hb⟩ := upper_decay hdecay
  apply squeeze_zero_norm' (a := fun T : ℝ => 2 * C / T) _
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [he, eventually_ge_atTop R, eventually_gt_atTop 0] with T ht hR hp
  have hbound (t) (hm : t ∈ uIoc (a T) (b T)) : ‖F (p T t)‖ ≤ C / T ^ 2 :=
    hb T hR hp _ (ht.2 t hm).1 (ht.2 t hm).2
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
  calc
    _ ≤ C / T ^ 2 * (2 * T) := mul_le_mul_of_nonneg_left ht.1 (by positivity)
    _ = 2 * C / T := by field_simp
private lemma top_limit_m67
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, F (t + T * I)) atTop (𝓝 0) := by
  apply edge_limit hdecay (fun T => -T) id (fun T t => t + T * I)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  refine ⟨by simp [two_mul, abs_of_pos (add_pos ht ht)], fun t _ => ⟨by simpa [Krzyz.Slit.upper] using ht, ?_⟩⟩
  simpa [abs_of_pos ht] using abs_im_le_norm ((t : ℂ) + T * I)
private lemma side_limit
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹))
    (hy : 0 < y) (b : ℝ → ℝ) (hb : ∀ T > 0, |b T| = T) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in y..T, F (b T + t * I)) atTop (𝓝 0) := by
  apply edge_limit hdecay (fun _ => y) id (fun T t => b T + t * I)
  filter_upwards [eventually_ge_atTop y] with T ht
  have hp := hy.trans_le ht
  refine ⟨?_, fun t hm => ⟨?_, ?_⟩⟩
  · rw [id_eq, abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith
  · rw [id_eq, uIoc_of_le ht] at hm
    simpa [Krzyz.Slit.upper] using hy.trans hm.1
  · simpa [hb T hp] using abs_re_le_norm ((b T : ℂ) + t * I)
private lemma rectangle_m67 (ha : AnalyticOnNhd ℂ F Krzyz.Slit.upper) (hy : 0 < y)
    {T : ℝ} (ht : y ≤ T) :
    (∫ t : ℝ in -T..T, F (t + y * I)) - (∫ t : ℝ in -T..T, F (t + T * I)) +
      I * (∫ t : ℝ in y..T, F (T + t * I)) -
      I * (∫ t : ℝ in y..T, F (-(T : ℂ) + t * I)) = 0 := by
  have hr := integral_boundary_rect_eq_zero_of_differentiableOn F
    (⟨-T, y⟩ : ℂ) (⟨T, T⟩ : ℂ) (ha.differentiableOn.mono (by
      intro z hz
      have hi : z.im ∈ uIcc y T := hz.2
      rw [uIcc_of_le ht] at hi
      exact hy.trans_le hi.1))
  simpa only [smul_eq_mul, ofReal_neg] using hr
theorem integral_upper_line (ha : AnalyticOnNhd ℂ F Krzyz.Slit.upper)
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹))
    (hy : 0 < y) : (∫ t : ℝ, F (t + y * I)) = 0 := by
  have hbase := intervalIntegral_tendsto_integral
    (integrable_upper_line ha.continuousOn hdecay hy) tendsto_neg_atTop_atBot tendsto_id
  have hright := side_limit hdecay hy id (fun _ ht => abs_of_pos ht)
  have hleft := side_limit hdecay hy (fun T => -T)
    (fun _ ht => (abs_neg _).trans (abs_of_pos ht))
  have hr := ((hbase.sub (top_limit_m67 hdecay)).add (hright.const_mul I)).sub (hleft.const_mul I)
  have he := tendsto_nhds_unique_of_eventuallyEq hr
    (tendsto_const_nhds (x := (0 : ℂ))) (by
      filter_upwards [eventually_ge_atTop y] with T ht
      simpa only [id_eq, ofReal_neg] using rectangle_m67 ha hy ht)
  simpa using he
end Krzyz.Slit
end

-- === MOD 68: Krzyz.LineLimit ===
noncomputable section
open Set Filter Topology Bornology Asymptotics MeasureTheory Complex
open scoped Interval
namespace Krzyz.Slit
variable {E : Type*} [NormedAddCommGroup E] {F : ℂ → E} {f : ℝ → E}
namespace LineLimit
private lemma mem_upper (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (x : ℂ) + y * I ∈ Krzyz.Slit.upper := by
  simpa [Krzyz.Slit.upper] using hy
private lemma tends (x : ℝ) :
    Tendsto (fun y : ℝ => (x : ℂ) + y * I) (𝓝[>] 0) (𝓝[Krzyz.Slit.upper] ↑x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun y : ℝ => (x : ℂ) + y * I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · exact eventually_mem_nhdsWithin.mono fun y hy => mem_upper x hy
private lemma meas (hF : ContinuousOn F Krzyz.Slit.upper) (μ : Measure ℝ) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, AEStronglyMeasurable (fun t : ℝ => F (t + y * I)) μ := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hc : Continuous (fun t : ℝ => (t : ℂ) + y * I) := by fun_prop
  exact (hF.comp_continuous hc (fun t => mem_upper t hy)).aestronglyMeasurable
private def Dominated (F : ℂ → E) (s : Set ℝ) : Prop :=
  ∃ B : ℝ → ℝ, Integrable B ∧ (∀ t, 0 ≤ B t) ∧
    ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᵐ t : ℝ, t ∈ s → ‖F (t + y * I)‖ ≤ B t
private lemma Dominated.mono {s t : Set ℝ} (h : Dominated F t) (hst : s ⊆ t) :
    Dominated F s := by
  obtain ⟨B, hi, hn, hb⟩ := h
  exact ⟨B, hi, hn, hb.mono fun _ h => h.mono fun _ ht hs => ht (hst hs)⟩
private lemma Dominated.union {s t : Set ℝ} (hs : Dominated F s) (ht : Dominated F t) :
    Dominated F (s ∪ t) := by
  obtain ⟨B, hi, hn, hb⟩ := hs
  obtain ⟨C, hj, hm, hc⟩ := ht
  refine ⟨fun t => B t + C t, hi.add hj, fun t => add_nonneg (hn t) (hm t), ?_⟩
  filter_upwards [hb, hc] with y hy hy'
  filter_upwards [hy, hy'] with t ht ht'
  rintro (hs | hu)
  · exact (ht hs).trans (le_add_of_nonneg_right (hm _))
  · exact (ht' hu).trans (le_add_of_nonneg_left (hn _))
private lemma integrable_power (x : ℝ) {a : ℝ} (ha : -1 < a) :
    Integrable ((Icc (-1 + x) (1 + x)).indicator (fun t => |t - x| ^ a)) := by
  have hc := intervalIntegral.intervalIntegrable_cpow' (a := -1) (b := 1)
    (r := (a : ℂ)) (by simpa using ha)
  have hr : IntervalIntegrable (fun t : ℝ => |t - x| ^ a) volume (-1 + x) (1 + x) := by
    simpa only [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs] using
      (hc.comp_sub_right x).norm
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hr)
private lemma dominated_near {x a : ℝ} (ha : -1 < a)
    (h : F =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) :
    ∃ s ∈ 𝓝 x, Dominated F s := by
  obtain ⟨C, hC, hb⟩ := h.exists_nonneg
  have hb' : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ Krzyz.Slit.upper →
      ‖F z‖ ≤ C * ‖z - x‖ ^ a ∧ ‖z - x‖ ≤ 1 := by
    filter_upwards [eventually_nhdsWithin_iff.mp hb.bound,
      Metric.ball_mem_nhds (x : ℂ) zero_lt_one] with z hz hm
    intro hu
    have hle := hz hu
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hle
    exact ⟨hle, by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hm).le⟩
  let p (q : ℝ × ℝ) := (q.1 : ℂ) + q.2 * I
  have hc : Continuous p := by unfold p; fun_prop
  have ht : Tendsto p (𝓝 (x, 0)) (𝓝 (x : ℂ)) := by
    simpa [p] using hc.tendsto (x, 0)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (ht.eventually hb')
  let J := Icc (-1 + x) (1 + x)
  have hJ : J ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  let B := J.indicator (fun t => |t - x| ^ min a 0)
  have hB : Integrable B := integrable_power x (lt_min ha (by norm_num))
  have hB₀ : ∀ t, 0 ≤ B t :=
    Set.indicator_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨U ∩ J, inter_mem hU hJ, fun t => C * B t, hB.const_mul C,
    fun t => mul_nonneg hC (hB₀ t), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin] with y hy hy'
  have hae : ∀ᵐ t : ℝ, t ≠ x := by simp [ae_iff]
  filter_upwards [hae] with t ht'
  rintro ⟨htU, htJ⟩
  have hz : p (t, y) ∈ Krzyz.Slit.upper := mem_upper t hy'
  obtain ⟨hF, hnorm⟩ := hUV (a := (t, y)) ⟨htU, hy⟩ hz
  change ‖F (p (t, y))‖ ≤ C * J.indicator _ t
  rw [Set.indicator_of_mem htJ]
  refine hF.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rcases le_total a 0 with hneg | hpos
  · rw [min_eq_left hneg]
    have hle : |t - x| ≤ ‖p (t, y) - x‖ := by
      simpa [p] using Complex.abs_re_le_norm (p (t, y) - x)
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr ht')) hle hneg
  · rw [min_eq_right hpos, Real.rpow_zero]
    exact Real.rpow_le_one (norm_nonneg _) hnorm hpos
private lemma dominated_compact {K : Set ℝ} (hK : IsCompact K) (S : Finset ℝ)
    (hlim : ∀ x ∈ K, x ∉ S → Tendsto F (𝓝[Krzyz.Slit.upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ K, x ∈ S → ∃ a : ℝ, -1 < a ∧
      F =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) : Dominated F K := by
  apply hK.induction_on (p := Dominated F)
  · exact ⟨fun _ => 0, by simp, fun _ => le_rfl, by simp⟩
  · exact fun _ _ hst ht => ht.mono hst
  · exact fun _ _ hs ht => hs.union ht
  · intro x hx
    have hb : ∃ a : ℝ, -1 < a ∧ F =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a) := by
      by_cases h : x ∈ S
      · exact hex x hx h
      · exact ⟨0, by norm_num, by simpa using (hlim x hx h).isBigO_one ℝ⟩
    obtain ⟨a, ha, hb⟩ := hb
    obtain ⟨s, hs, hd⟩ := dominated_near ha hb
    exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, hd⟩
private lemma dominated_tail
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    ∃ R : ℝ, Dominated F (Icc (-R) R)ᶜ := by
  obtain ⟨C, hC, hb⟩ := hdecay.exists_nonneg
  obtain ⟨s, -, hs⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (eventually_inf_principal.mp hb.bound)
  let R := max s 1
  refine ⟨R, fun t => (C * 2) * (1 + t ^ 2)⁻¹,
    integrable_inv_one_add_sq.const_mul (C * 2), fun t => by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  apply Eventually.of_forall
  intro t ht
  have hR : R < |t| := lt_of_not_ge (fun h => ht (abs_le.mp h))
  let z := (t : ℂ) + y * I
  have htz : |t| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
  have hzs : s ≤ ‖z‖ := (le_max_left _ _).trans (hR.le.trans htz)
  have hz1 : 1 < ‖z‖ := (le_max_right _ _).trans_lt (hR.trans_le htz)
  have hz0 : 0 < ‖z‖ ^ 2 := pow_pos (zero_lt_one.trans hz1) _
  have hb' := hs (x := z) hzs (mem_upper t hy)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2)⁻¹)] at hb'
  apply hb'.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hsq : t ^ 2 ≤ ‖z‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htz 2
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hz0 (by positivity)]
  nlinarith
variable [NormedSpace ℝ E]
private lemma apply_dct {K : Set ℝ} (hK : MeasurableSet K) (hD : Dominated F K)
    (hF : ContinuousOn F Krzyz.Slit.upper) (S : Finset ℝ)
    (hlim : ∀ x ∈ K, x ∉ S → Tendsto F (𝓝[Krzyz.Slit.upper] (x : ℂ)) (𝓝 (f x))) :
    IntegrableOn f K ∧ Tendsto (fun y : ℝ => ∫ t in K, F (t + y * I)) (𝓝[>] 0)
      (𝓝 (∫ t in K, f t)) := by
  obtain ⟨B, hi, -, hb⟩ := hD
  let G (y t : ℝ) := F (t + y * I)
  have hmeas : ∀ᶠ y in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G y) (volume.restrict K) :=
    meas hF _
  have hbound : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂volume.restrict K, ‖G y t‖ ≤ B t :=
    hb.mono fun _ h => (ae_restrict_iff' hK).mpr h
  have hpoint : ∀ᵐ t ∂volume.restrict K,
      Tendsto (fun y => G y t) (𝓝[>] 0) (𝓝 (f t)) := by
    have hae : ∀ᵐ t : ℝ, t ∉ S := by simpa [ae_iff] using S.measure_zero volume
    apply (ae_restrict_iff' hK).mpr
    exact hae.mono fun t ht htk => (hlim t htk ht).comp (tends t)
  have hi' : Integrable B (volume.restrict K) := hi.integrableOn
  refine ⟨?_, tendsto_integral_filter_of_dominated_convergence B hmeas hbound hi' hpoint⟩
  obtain ⟨u, hu, hall⟩ := exists_seq_forall_of_frequently (hmeas.and hbound).frequently
  have hseq : ∀ᵐ t ∂volume.restrict K, Tendsto (fun n => G (u n) t) atTop (𝓝 (f t)) :=
    hpoint.mono fun _ h => h.comp hu
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hall n).1) hseq,
    hasFiniteIntegral_of_dominated_convergence hi'.hasFiniteIntegral (fun n => (hall n).2) hseq⟩
end LineLimit
open LineLimit
variable [NormedSpace ℝ E]
theorem line_limit_interval (hF : ContinuousOn F Krzyz.Slit.upper) (S : Finset ℝ) (c d : ℝ)
    (hlim : ∀ x ∈ uIcc c d, x ∉ S → Tendsto F (𝓝[Krzyz.Slit.upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ uIcc c d, x ∈ S → ∃ a : ℝ, -1 < a ∧
      F =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) :
    IntervalIntegrable f volume c d ∧
      Tendsto (fun y : ℝ => ∫ t in c..d, F (t + y * I)) (𝓝[>] 0)
        (𝓝 (∫ t in c..d, f t)) := by
  have hd := dominated_compact isCompact_uIcc S hlim hex
  obtain ⟨hi, ht⟩ := apply_dct measurableSet_uIoc (hd.mono uIoc_subset_uIcc) hF S
    (fun x hx => hlim x (uIoc_subset_uIcc hx))
  refine ⟨intervalIntegrable_iff.mpr hi, ?_⟩
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact tendsto_const_nhds.smul ht
theorem line_limit (hF : ContinuousOn F Krzyz.Slit.upper) (S : Finset ℝ)
    (hlim : ∀ x : ℝ, x ∉ S → Tendsto F (𝓝[Krzyz.Slit.upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ S, ∃ a : ℝ, -1 < a ∧
      F =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a))
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    Integrable f ∧
      Tendsto (fun y : ℝ => ∫ t : ℝ, F (t + y * I)) (𝓝[>] 0) (𝓝 (∫ t, f t)) := by
  obtain ⟨R, htail⟩ := dominated_tail hdecay
  have hmid : Dominated F (Icc (-R) R) := dominated_compact isCompact_Icc S
    (fun x _ => hlim x) (fun x _ => hex x)
  have hall : Dominated F univ := by simpa using hmid.union htail
  simpa only [IntegrableOn, Measure.restrict_univ] using
    apply_dct MeasurableSet.univ hall hF S (fun x _ => hlim x)
end Krzyz.Slit
end

-- === MOD 69: Krzyz.UpperBoundary ===
noncomputable section
open Set MeasureTheory Filter Topology Bornology Asymptotics Complex
namespace Krzyz.Slit
variable {F : ℂ → ℂ} {f : ℝ → ℂ} {A : ℝ}
private lemma add_I_ne_zero {z : ℂ} (hz : 0 ≤ z.im) : z + I ≠ 0 := by
  intro he
  have hi := congrArg im he
  simp only [add_im, I_im, zero_im] at hi
  linarith
private lemma shift_decay
    (hdecay : (fun z => F z - A / z) =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper]
      (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    (fun z => F z - A / (z + I)) =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper]
      (fun z : ℂ => (‖z‖ ^ 2)⁻¹) := by
  have hterm : (fun z : ℂ => A / z - A / (z + I)) =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper]
      (fun z : ℂ => (‖z‖ ^ 2)⁻¹) := by
    apply IsBigO.of_bound ‖(A : ℂ)‖
    rw [eventually_inf_principal]
    refine .of_forall fun z hz => ?_
    change 0 < z.im at hz
    have hn : z ≠ 0 := fun he => hz.ne' (congrArg im he)
    have hn' := add_I_ne_zero hz.le
    have hmon : ‖z‖ ≤ ‖z + I‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [Complex.sq_norm, normSq_apply, add_re, add_im, I_re, I_im, add_zero]
      linarith
    have he : (A : ℂ) / z - A / (z + I) = A * I / (z * (z + I)) := by
      field_simp
      ring
    rw [he, norm_div, norm_mul, norm_I, mul_one, norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2)⁻¹), ← div_eq_mul_inv, sq]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hmon (norm_nonneg _))
  exact (hdecay.add hterm).congr_left fun z => by abel
private lemma shift_bound {x a : ℝ} (A : ℝ)
    (ha : F =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) :
    (fun z => F z - A / (z + I)) =O[𝓝[Krzyz.Slit.upper] (x : ℂ)]
      (fun z => ‖z - x‖ ^ min a 0) := by
  have hdist : ∀ᶠ z : ℂ in 𝓝[Krzyz.Slit.upper] (x : ℂ), 0 < ‖z - x‖ ∧ ‖z - x‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (x : ℂ) zero_lt_one)] with z hz hm
    rw [Metric.mem_ball, dist_eq_norm] at hm
    refine ⟨norm_pos_iff.mpr (sub_ne_zero.mpr ?_), hm.le⟩
    intro he
    change 0 < z.im at hz
    exact hz.ne' (congrArg im he)
  apply IsBigO.sub (ha.trans ?_)
  · apply IsBigO.of_bound ‖(A : ℂ)‖
    filter_upwards [hdist, self_mem_nhdsWithin] with z hd hz
    change 0 < z.im at hz
    have h1 : 1 ≤ ‖z + I‖ := by
      refine le_trans ?_ (abs_im_le_norm _)
      rw [add_im, I_im]
      exact (le_add_of_nonneg_left hz.le).trans (le_abs_self _)
    rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (div_le_self (norm_nonneg _) h1).trans
      (le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd.1 hd.2 (min_le_right _ _)))
  · apply IsBigO.of_bound 1
    filter_upwards [hdist] with z hd
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (min_le_left _ _)
private lemma integral_shift
    (hi : Integrable (fun x : ℝ => f x - A / ((x : ℂ) + I)))
    (hz : (∫ x : ℝ, f x - A / ((x : ℂ) + I)) = 0) :
    Integrable (fun x => (f x).im) ∧ (∫ x, (f x).im) = -Real.pi * A := by
  let g (x : ℝ) := f x - A / ((x : ℂ) + I)
  have him : Integrable (fun x => (g x).im) := hi.im
  have he : (∫ x, (g x).im) = 0 := by
    have hv : (∫ x, (g x).im) = (∫ x, g x).im := integral_im hi
    exact hv.trans (congrArg im hz)
  have hadd : (fun x => (f x).im) = fun x => (g x).im + (-A) * (1 + x ^ 2)⁻¹ := by
    funext x
    simp [g, Complex.div_im, normSq_apply]
    ring
  rw [hadd]
  have hc := integrable_inv_one_add_sq.const_mul (-A)
  refine ⟨him.add hc, ?_⟩
  rw [integral_add him hc, he, integral_const_mul, integral_univ_inv_one_add_sq]
  ring
theorem boundary_integral_zero (ha : AnalyticOnNhd ℂ F Krzyz.Slit.upper) (S : Finset ℝ)
    (hlim : ∀ x : ℝ, x ∉ S → Tendsto F (𝓝[Krzyz.Slit.upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ S, ∃ a : ℝ, -1 < a ∧ F =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a))
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    Integrable f ∧ (∫ x, f x) = 0 := by
  obtain ⟨hi, ht⟩ := line_limit ha.continuousOn S hlim hex hdecay
  refine ⟨hi, tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact integral_upper_line ha hdecay hy
theorem boundary_integral_im (ha : AnalyticOnNhd ℂ F Krzyz.Slit.upper) (S : Finset ℝ)
    (hlim : ∀ x : ℝ, x ∉ S → Tendsto F (𝓝[Krzyz.Slit.upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ S, ∃ a : ℝ, -1 < a ∧ F =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a))
    (hdecay : (fun z => F z - A / z) =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper]
      (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    Integrable (fun x => (f x).im) ∧ (∫ x, (f x).im) = -Real.pi * A := by
  let H (z : ℂ) := F z - A / (z + I)
  have hH : AnalyticOnNhd ℂ H Krzyz.Slit.upper := by
    intro z hz
    change 0 < z.im at hz
    exact (ha z hz).sub (analyticAt_const.div (analyticAt_id.add analyticAt_const)
      (add_I_ne_zero hz.le))
  have hl (x : ℝ) (hx : x ∉ S) : Tendsto H (𝓝[Krzyz.Slit.upper] (x : ℂ))
      (𝓝 (f x - A / ((x : ℂ) + I))) :=
    (hlim x hx).sub (tendsto_const_nhds.div
      ((tendsto_id.mono_left nhdsWithin_le_nhds).add_const I) (add_I_ne_zero le_rfl))
  have hs (x : ℝ) (hx : x ∈ S) :
      ∃ a : ℝ, -1 < a ∧ H =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a) := by
    obtain ⟨a, ha', hb⟩ := hex x hx
    exact ⟨min a 0, lt_min ha' (by norm_num), shift_bound A hb⟩
  obtain ⟨hi, hz⟩ := boundary_integral_zero hH S hl hs (shift_decay hdecay)
  exact integral_shift hi hz
end Krzyz.Slit
end

-- === MOD 70: Krzyz.CauchyPoint ===
noncomputable section
open Set MeasureTheory Filter Topology Bornology Asymptotics Complex
namespace Krzyz.Slit
variable {F : ℂ → ℂ} {f : ℝ → ℂ} {t q : ℝ}
private lemma ne_real {z : ℂ} (hz : z ∈ Krzyz.Slit.upper) (x : ℝ) : z ≠ (x : ℂ) := by
  change 0 < z.im at hz
  exact fun e => hz.ne' (congrArg im e)
private lemma shifted_reciprocal (t : ℝ) :
    (fun z : ℂ => (z - t)⁻¹) =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z => ‖z‖⁻¹) := by
  apply IsBigO.of_bound 2
  rw [eventually_inf_principal]
  filter_upwards [eventually_cobounded_le_norm (2 * ‖(t : ℂ)‖)] with z hz
  intro hu
  have hn : z ≠ 0 := by simpa using ne_real hu 0
  have hs := sub_ne_zero.mpr (ne_real hu t)
  rw [norm_inv, Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹),
    ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [norm_sub_norm_le z (t : ℂ)]
private lemma point_decay (t q : ℝ)
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z => ‖z‖⁻¹)) :
    (fun z => (F z - q) / (z - t) - ((-q : ℝ) : ℂ) / z)
      =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z => (‖z‖ ^ 2)⁻¹) := by
  have h := (hdecay.sub ((shifted_reciprocal 0).const_mul_left ((q : ℂ) * t))).mul
    (shifted_reciprocal t)
  apply h.congr'
  · rw [EventuallyEq, eventually_inf_principal]
    refine .of_forall fun z hz => ?_
    have hn : z ≠ 0 := by simpa using ne_real hz 0
    have hs := sub_ne_zero.mpr (ne_real hz t)
    rw [ofReal_zero, sub_zero, ofReal_neg]
    field_simp
    ring
  · exact .of_forall fun _ => by simp [sq, mul_inv_rev]
private lemma point_bound {a : ℝ}
    (hb : (fun z => F z - q) =O[𝓝[Krzyz.Slit.upper] (t : ℂ)] (fun z => ‖z - t‖ ^ a)) :
    (fun z => (F z - q) / (z - t)) =O[𝓝[Krzyz.Slit.upper] (t : ℂ)]
      (fun z => ‖z - t‖ ^ (a - 1)) := by
  have hinv : (fun z : ℂ => (z - t)⁻¹) =O[𝓝[Krzyz.Slit.upper] (t : ℂ)] (fun z => ‖z - t‖⁻¹) :=
    (isBigO_refl (fun z : ℂ => (z - t)⁻¹) _).norm_right.congr
      (fun _ => rfl) (fun _ => norm_inv _)
  apply (hb.mul hinv).congr'
  · exact .of_forall fun _ => (div_eq_mul_inv _ _).symm
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_real hz t))
    rw [Real.rpow_sub_one hn, div_eq_mul_inv]
private lemma exception_bound {x a : ℝ} (q : ℝ) (hx : x ≠ t)
    (hb : F =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) :
    (fun z => (F z - q) / (z - t)) =O[𝓝[Krzyz.Slit.upper] (x : ℂ)]
      (fun z => ‖z - x‖ ^ min a 0) := by
  have he : (fun z => F z - q) =O[𝓝[Krzyz.Slit.upper] (x : ℂ)]
      (fun z => ‖z - x‖ ^ min a 0) := by
    obtain ⟨C, hC, hc⟩ := hb.exists_nonneg
    apply IsBigO.of_bound (C + ‖(q : ℂ)‖)
    filter_upwards [hc.bound, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (x : ℂ) zero_lt_one)] with z he hz hr
    rw [Metric.mem_ball, dist_eq_norm] at hr
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_real hz x))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at he
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (he.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hp hr.le (min_le_left _ _)) hC))
      (le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hr.le (min_le_right _ _))))
  have hi : Tendsto (fun z : ℂ => (z - t)⁻¹) (𝓝[Krzyz.Slit.upper] (x : ℂ)) (𝓝 ((x : ℂ) - t)⁻¹) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const (t : ℂ)).inv₀
      (sub_ne_zero.mpr (ofReal_injective.ne hx))
  simpa only [div_eq_mul_inv, mul_one] using he.mul (hi.isBigO_one ℝ)
theorem boundary_cauchy_point (ha : AnalyticOnNhd ℂ F Krzyz.Slit.upper) (S : Finset ℝ)
    (hlim : ∀ x : ℝ, x ∉ S → x ≠ t → Tendsto F (𝓝[Krzyz.Slit.upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ S, x ≠ t → ∃ a : ℝ, -1 < a ∧
      F =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a))
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z => ‖z‖⁻¹))
    {α : ℝ} (hα : 0 < α)
    (hpt : (fun z => F z - q) =O[𝓝[Krzyz.Slit.upper] (t : ℂ)] (fun z => ‖z - t‖ ^ α)) :
    Integrable (fun x => (f x).im / (x - t)) ∧
      (∫ x, (f x).im / (x - t)) = Real.pi * q := by
  let H (z : ℂ) := (F z - q) / (z - t)
  let g (x : ℝ) := (f x - q) / ((x : ℂ) - t)
  have hH : AnalyticOnNhd ℂ H Krzyz.Slit.upper := by
    intro z hz
    exact ((ha z hz).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr (ne_real hz t))
  have hl (x : ℝ) (hx : x ∉ insert t S) :
      Tendsto H (𝓝[Krzyz.Slit.upper] (x : ℂ)) (𝓝 (g x)) := by
    rw [Finset.mem_insert, not_or] at hx
    exact ((hlim x hx.2 hx.1).sub_const _).div
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const _)
      (sub_ne_zero.mpr (ofReal_injective.ne hx.1))
  have hs (x : ℝ) (hx : x ∈ insert t S) :
      ∃ a : ℝ, -1 < a ∧ H =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a) := by
    by_cases he : x = t
    · rw [he]
      exact ⟨α - 1, by linarith, point_bound hpt⟩
    obtain ⟨a, ha', hb⟩ := hex x ((Finset.mem_insert.mp hx).resolve_left he) he
    exact ⟨min a 0, lt_min ha' (by norm_num), exception_bound q he hb⟩
  have hv := boundary_integral_im (A := -q) hH (insert t S) hl hs (point_decay t q hdecay)
  simpa only [g, ← ofReal_sub, div_ofReal_im, sub_im, ofReal_im, sub_zero,
    neg_mul_neg] using hv
end Krzyz.Slit
end

-- === MOD 71: Krzyz.Interval ===
noncomputable section
open Set MeasureTheory
namespace Krzyz.Average
public def W (l r x : ℝ) := Real.sqrt ((x - l) * (r - x))
public def S (l r t : ℝ) := Real.sqrt ((t - l) * (t - r))
public def outside (l r : ℝ) := Iio l ∪ Ioi r
public def density (l r x t : ℝ) := W l r x / (Real.pi * |x - t| * S l r t)
public def H (l r : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Ioo l r then ∫ t in outside l r, density l r x t * F t else F x
public def B (l r : ℝ) (z : ℂ) : ℂ :=
  (z - l) ^ (1 / 2 : ℂ) * (z - r) ^ (1 / 2 : ℂ)
public def traceB (l r t : ℝ) : ℂ :=
  if t < l then -(S l r t : ℂ)
  else if r < t then (S l r t : ℂ) else (W l r t : ℂ) * Complex.I
end Krzyz.Average
end

-- === MOD 72: Krzyz.SlitRoot ===
noncomputable section
open Set Filter Topology Bornology Asymptotics
namespace Krzyz.Average
private def root_m72 (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)
private lemma root_sq (z : ℂ) : root_m72 z ^ 2 = z := by
  rw [root_m72, one_div, Complex.cpow_ofNat_inv_pow]
private lemma root_norm (z : ℂ) : ‖root_m72 z‖ = √‖z‖ := by
  rw [Real.sqrt_eq_rpow, ← Complex.norm_cpow_real]
  simp [root_m72]
private lemma slit_sub_real {z : ℂ} (hz : z ∈ Krzyz.Slit.upper) (a : ℝ) :
    z - a ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
  simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
    (show 0 < z.im from hz).ne'
theorem analyticOnNhd_B (l r : ℝ) : AnalyticOnNhd ℂ (B l r) Krzyz.Slit.upper := by
  refine DifferentiableOn.analyticOnNhd ?_ Slit.upper_open
  intro z hz
  have hd (a : ℝ) : DifferentiableAt ℂ (fun w : ℂ => root_m72 (w - a)) z :=
    (differentiableAt_id.sub_const (a : ℂ)).cpow_const (slit_sub_real hz a)
  exact ((hd l).mul (hd r)).differentiableWithinAt
theorem B_sq (l r : ℝ) (z : ℂ) : B l r z ^ 2 = (z - l) * (z - r) := by
  change (root_m72 (z - l) * root_m72 (z - r)) ^ 2 = _
  rw [mul_pow, root_sq, root_sq]
theorem B_ne_zero (l r : ℝ) {z : ℂ} (hz : z ∈ Krzyz.Slit.upper) : B l r z ≠ 0 := by
  have hn (a : ℝ) := Complex.slitPlane_ne_zero (slit_sub_real hz a)
  intro h
  exact mul_ne_zero (hn l) (hn r) (by rw [← B_sq, h, sq, zero_mul])
theorem norm_B (l r : ℝ) (z : ℂ) :
    ‖B l r z‖ = √‖z - l‖ * √‖z - r‖ := by
  change ‖root_m72 (z - l) * root_m72 (z - r)‖ = _
  rw [norm_mul, root_norm, root_norm]
private def upperRoot (z : ℂ) : ℂ :=
  (√((‖z‖ + z.re) / 2) : ℂ) + (√((‖z‖ - z.re) / 2) : ℂ) * Complex.I
private lemma root_eq_upperRoot {z : ℂ} (hz : 0 ≤ z.im) : root_m72 z = upperRoot z := by
  rw [root_m72, one_div, ← Complex.re_add_im (z ^ (2⁻¹ : ℂ)), Complex.cpow_inv_two_re,
    Complex.cpow_inv_two_im_eq_sqrt hz]
  rfl
private lemma root_of_nonneg {a : ℝ} (ha : 0 ≤ a) : root_m72 a = (√a : ℂ) := by
  rw [root_eq_upperRoot (by simp), upperRoot]
  simp [abs_of_nonneg ha, ← two_mul]
private lemma root_of_nonpos {a : ℝ} (ha : a ≤ 0) : root_m72 a = (√(-a) : ℂ) * Complex.I := by
  rw [root_eq_upperRoot (by simp), upperRoot]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos ha, Complex.ofReal_re,
    show (-a - a) / 2 = -a by ring]
  simp
private lemma tendsto_root_sub (a t : ℝ) :
    Tendsto (fun z : ℂ => root_m72 (z - a)) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (root_m72 (t - a))) := by
  have hc : Continuous (fun z : ℂ => upperRoot (z - a)) := by
    unfold upperRoot
    fun_prop
  rw [root_eq_upperRoot (z := (t : ℂ) - a) (by simp)]
  refine (hc.continuousWithinAt (x := (t : ℂ)) (s := Krzyz.Slit.upper)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (root_eq_upperRoot (z := z - a) (by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (show 0 < z.im from hz).le)).symm
theorem B_ofReal {l r : ℝ} (hlr : l ≤ r) (t : ℝ) : B l r t = traceB l r t := by
  change root_m72 ((t : ℂ) - l) * root_m72 ((t : ℂ) - r) = _
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, traceB]
  split_ifs with hleft hright
  · have hl := sub_nonpos.mpr hleft.le
    have hr := sub_nonpos.mpr (hleft.le.trans hlr)
    rw [root_of_nonpos hl, root_of_nonpos hr, S, ← neg_mul_neg (t - l) (t - r),
      Real.sqrt_mul (neg_nonneg.mpr hl), Complex.ofReal_mul]
    calc
      _ = ((√(-(t - l)) : ℂ) * (√(-(t - r)) : ℂ)) * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq, mul_neg_one]
  · have hl := sub_nonneg.mpr (hlr.trans hright.le)
    have hr := sub_nonneg.mpr hright.le
    rw [root_of_nonneg hl, root_of_nonneg hr, S, Real.sqrt_mul hl, Complex.ofReal_mul]
  · have hl := sub_nonneg.mpr (le_of_not_gt hleft)
    have hr := sub_nonpos.mpr (le_of_not_gt hright)
    rw [root_of_nonneg hl, root_of_nonpos hr, neg_sub, W, Real.sqrt_mul hl,
      Complex.ofReal_mul, mul_assoc]
theorem tendsto_B_ofReal (l r t : ℝ) :
    Tendsto (B l r) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (B l r t)) :=
  (tendsto_root_sub l t).mul (tendsto_root_sub r t)
theorem tendsto_B {l r : ℝ} (hlr : l ≤ r) (t : ℝ) :
    Tendsto (B l r) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (traceB l r t)) := by
  rw [← B_ofReal hlr]
  exact tendsto_B_ofReal l r t
theorem B_of_mem_Ioo {l r x : ℝ} (hx : x ∈ Ioo l r) :
    B l r x = (W l r x : ℂ) * Complex.I := by
  rw [B_ofReal (hx.1.trans hx.2).le, traceB, if_neg hx.1.not_gt, if_neg hx.2.not_gt]
theorem B_ne_zero_ofReal {l r x : ℝ} (hl : x ≠ l) (hr : x ≠ r) : B l r x ≠ 0 := by
  intro h
  have he := B_sq l r x
  rw [h, sq, zero_mul, eq_comm] at he
  exact mul_ne_zero (sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hl))
    (sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hr)) he
private lemma root_div_re_nonneg (a : ℝ) (z : ℂ) :
    0 ≤ (root_m72 (z - a) / root_m72 z).re := by
  rw [Complex.div_re, root_m72, root_m72, one_div, Complex.cpow_inv_two_re,
    Complex.cpow_inv_two_re]
  refine add_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Complex.normSq_nonneg _)) (div_nonneg ?_ (Complex.normSq_nonneg _))
  rcases le_or_gt 0 z.im with hi | hi
  · have hi' : 0 ≤ (z - a).im := by simpa using hi
    rw [Complex.cpow_inv_two_im_eq_sqrt hi', Complex.cpow_inv_two_im_eq_sqrt hi]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hi' : (z - a).im < 0 := by simpa using hi
  rw [Complex.cpow_inv_two_im_eq_neg_sqrt hi', Complex.cpow_inv_two_im_eq_neg_sqrt hi,
    neg_mul_neg]
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
private lemma tendsto_root_div (a : ℝ) :
    Tendsto (fun z : ℂ => root_m72 (z - a) / root_m72 z) (cobounded ℂ) (𝓝 1) := by
  have h : Tendsto (fun z : ℂ => ‖-(a : ℂ) * z⁻¹‖) (cobounded ℂ) (𝓝 0) := by
    simpa using (tendsto_inv₀_cobounded.const_mul (-(a : ℂ))).norm
  apply tendsto_sub_nhds_zero_iff.mp
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
  let q := root_m72 (z - a) / root_m72 z
  have hq : 1 ≤ ‖q + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.one_re]
    exact le_add_of_nonneg_left (root_div_re_nonneg a z)
  have he : (q - 1) * (q + 1) = -(a : ℂ) * z⁻¹ := by
    rw [show (q - 1) * (q + 1) = q ^ 2 - 1 by ring]
    dsimp [q]
    rw [div_pow, root_sq, root_sq]
    field_simp
    ring
  rw [← he, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) hq
theorem tendsto_B_div (l r : ℝ) :
    Tendsto (fun z : ℂ => B l r z / z) (cobounded ℂ) (𝓝 1) := by
  have h := (tendsto_root_div l).mul (tendsto_root_div r)
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun z => ?_)
  rw [div_mul_div_comm, ← sq, root_sq]
  rfl
theorem tendsto_B_sub_id (l r : ℝ) :
    Tendsto (fun z : ℂ => B l r z - z) (cobounded ℂ) (𝓝 (-((l : ℂ) + r) / 2)) := by
  have hn : Tendsto (fun z : ℂ => (l : ℂ) * r * z⁻¹ - ((l : ℂ) + r))
      (cobounded ℂ) (𝓝 (-((l : ℂ) + r))) := by
    simpa using (tendsto_inv₀_cobounded.const_mul ((l : ℂ) * r)).sub_const ((l : ℂ) + r)
  have hd := (tendsto_B_div l r).add_const 1
  rw [one_add_one_eq_two] at hd
  refine (hn.div hd (by norm_num)).congr' ?_
  filter_upwards [eventually_ne_cobounded (0 : ℂ),
    hd.eventually_ne (show (2 : ℂ) ≠ 0 by norm_num)] with z hz hne
  rw [Pi.div_apply]
  apply (div_eq_iff hne).mpr
  field_simp
  linear_combination -(B_sq l r z)
theorem isBigO_B_sub_id (l r : ℝ) :
    (fun z : ℂ => B l r z - z) =O[cobounded ℂ] (fun _ => (1 : ℝ)) :=
  (tendsto_B_sub_id l r).isBigO_one ℝ
theorem isBigO_inv_B (l r : ℝ) :
    (fun z : ℂ => (B l r z)⁻¹) =O[cobounded ℂ] (fun z => ‖z‖⁻¹) := by
  have h : (fun z : ℂ => (B l r z)⁻¹) =O[cobounded ℂ] (fun z => z⁻¹) := by
    refine isBigO_of_div_tendsto_nhds ?_ (1 : ℂ) ?_
    · filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
      exact fun he => False.elim (inv_ne_zero hz he)
    · change Tendsto (fun z : ℂ => (B l r z)⁻¹ / z⁻¹) (cobounded ℂ) (𝓝 1)
      simpa [div_eq_mul_inv, mul_comm] using (tendsto_B_div l r).inv₀ one_ne_zero
  simpa only [norm_inv] using h.norm_right
private lemma endpoint_bounds_m72 {a b : ℝ} (hab : a ≠ b) :
    (B a b =O[𝓝 (a : ℂ)] (fun z => ‖z - a‖ ^ (1 / 2 : ℝ))) ∧
    ((fun z => (B a b z)⁻¹) =O[𝓝 (a : ℂ)] (fun z => ‖z - a‖ ^ (-1 / 2 : ℝ))) := by
  have h : Tendsto (fun z : ℂ => √‖z - b‖) (𝓝 (a : ℂ)) (𝓝 (√‖(a : ℂ) - b‖)) :=
    ((tendsto_id.sub_const (b : ℂ)).norm).sqrt
  have hne : √‖(a : ℂ) - b‖ ≠ 0 :=
    (Real.sqrt_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hab)))).ne'
  constructor
  · apply IsBigO.of_norm_left
    simp only [norm_B]
    simpa only [Real.sqrt_eq_rpow, mul_one] using
      (isBigO_refl (fun z : ℂ => √‖z - a‖) _).mul (h.isBigO_one ℝ)
  · apply IsBigO.of_norm_left
    simp only [norm_inv, norm_B, mul_inv, neg_div, Real.rpow_neg (norm_nonneg _)]
    simpa only [Real.sqrt_eq_rpow, mul_one] using
      (isBigO_refl (fun z : ℂ => (√‖z - a‖)⁻¹) _).mul ((h.inv₀ hne).isBigO_one ℝ)
theorem B_swap (l r : ℝ) : B l r = B r l := by
  funext z
  exact mul_comm _ _
theorem isBigO_B_left {l r : ℝ} (hlr : l < r) :
    B l r =O[𝓝 (l : ℂ)] (fun z => ‖z - l‖ ^ (1 / 2 : ℝ)) :=
  (endpoint_bounds_m72 hlr.ne).1
theorem isBigO_B_right {l r : ℝ} (hlr : l < r) :
    B l r =O[𝓝 (r : ℂ)] (fun z => ‖z - r‖ ^ (1 / 2 : ℝ)) := by
  rw [B_swap]
  exact (endpoint_bounds_m72 hlr.ne').1
theorem isBigO_inv_B_left {l r : ℝ} (hlr : l < r) :
    (fun z => (B l r z)⁻¹) =O[𝓝 (l : ℂ)] (fun z => ‖z - l‖ ^ (-1 / 2 : ℝ)) :=
  (endpoint_bounds_m72 hlr.ne).2
theorem isBigO_inv_B_right {l r : ℝ} (hlr : l < r) :
    (fun z => (B l r z)⁻¹) =O[𝓝 (r : ℂ)] (fun z => ‖z - r‖ ^ (-1 / 2 : ℝ)) := by
  rw [B_swap]
  exact (endpoint_bounds_m72 hlr.ne').2
theorem tendsto_B_slope {l r x : ℝ} (hl : x ≠ l) (hr : x ≠ r) :
    Tendsto (fun z : ℂ => (B l r z - B l r x) / (z - x)) (𝓝[Krzyz.Slit.upper] (x : ℂ))
      (𝓝 ((2 * (x : ℂ) - l - r) / (2 * B l r x))) := by
  have hid : Tendsto id (𝓝[Krzyz.Slit.upper] (x : ℂ)) (𝓝 (x : ℂ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn := ((hid.add_const (x : ℂ)).sub_const (l : ℂ)).sub_const (r : ℂ)
  have hd := (tendsto_B_ofReal l r x).add_const (B l r x)
  rw [← two_mul] at hn hd
  have hne := mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) (B_ne_zero_ofReal hl hr)
  refine (hn.div hd hne).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hd.eventually_ne hne] with z hz hden
  rw [Pi.div_apply, id_eq]
  apply (div_eq_div_iff hden (Complex.slitPlane_ne_zero (slit_sub_real hz x))).mpr
  linear_combination B_sq l r x - B_sq l r z
theorem isBigO_B_sub {l r x : ℝ} (hx : x ∈ Ioo l r) :
    (fun z : ℂ => B l r z - B l r x) =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖) := by
  apply IsBigO.norm_right
  refine isBigO_of_div_tendsto_nhds ?_ _ (tendsto_B_slope hx.1.ne' hx.2.ne)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact fun he => False.elim (Complex.slitPlane_ne_zero (slit_sub_real hz x) he)
end Krzyz.Average
end

-- === MOD 73: Krzyz.Hilbert ===
noncomputable section
open Set Filter Topology Bornology Asymptotics Complex MeasureTheory
namespace Krzyz.Average
open Krzyz.Slit (upper)
variable {l r t : ℝ} {h : ℂ → ℂ} {h₀ : ℝ → ℂ} {ρ : ℝ → ℝ}
private lemma outside_ne (hlr : l < r) (ht : t ∈ outside l r) :
    t ≠ l ∧ t ≠ r := by
  change t < l ∨ r < t at ht
  exact ht.elim (fun ht => ⟨ht.ne, (ht.trans hlr).ne⟩)
    (fun ht => ⟨(hlr.trans ht).ne', ht.ne'⟩)
private lemma outside_B_im (hlr : l < r) (ht : t ∈ outside l r) :
    (B l r t).im = 0 := by
  rw [B_ofReal hlr.le, traceB]
  change t < l ∨ r < t at ht
  rcases ht with ht | ht
  · simp [ht]
  · simp [ht, (hlr.trans ht).not_gt]
private lemma outside_B_re_ne (hlr : l < r) (ht : t ∈ outside l r) :
    (B l r t).re ≠ 0 := by
  intro he
  obtain ⟨hl, hr⟩ := outside_ne hlr ht
  exact B_ne_zero_ofReal hl hr (Complex.ext he (outside_B_im hlr ht))
private lemma outside_sign (hlr : l < r) (ht : t ∈ outside l r)
    {x : ℝ} (hx : x ∈ Ioo l r) :
    Real.pi * |x - t| * S l r t = -(Real.pi * (B l r t).re) * (x - t) := by
  rw [B_ofReal hlr.le, traceB]
  change t < l ∨ r < t at ht
  rcases ht with ht | ht
  · rw [if_pos ht, neg_re, ofReal_re, abs_of_pos (sub_pos.mpr (ht.trans hx.1))]
    ring
  · rw [if_neg (hlr.trans ht).not_gt, if_pos ht, ofReal_re,
      abs_of_neg (sub_neg.mpr (hx.2.trans ht))]
    ring
private lemma product_im_zero (hlr : l < r)
    (hreal : ∀ x ∈ outside l r, (h₀ x).im = 0) {x : ℝ} (hx : x ∉ Ioo l r) :
    (B l r x * h₀ x).im = 0 := by
  by_cases ho : x ∈ outside l r
  · simp [mul_im, outside_B_im hlr ho, hreal x ho]
  have he : x = l ∨ x = r := by
    change ¬(x < l ∨ r < x) at ho
    rw [not_or, not_lt, not_lt] at ho
    exact or_iff_not_imp_left.mpr fun hl =>
      (ho.2.eq_or_lt).resolve_right fun hr => hx ⟨ho.1.lt_of_ne (Ne.symm hl), hr⟩
  have hb : B l r x = 0 := by
    rcases he with rfl | rfl <;> simp [B]
  rw [hb, zero_mul, zero_im]
private lemma scaled_density (hlr : l < r) (ht : t ∈ outside l r)
    (hreal : ∀ x ∈ outside l r, (h₀ x).im = 0)
    (hrho : ∀ x ∈ Ioo l r, (h₀ x).re = ρ x) :
    (Ioo l r).indicator (fun x => ρ x * density l r x t) =
      fun x : ℝ => (-(Real.pi * (B l r t).re))⁻¹ * ((B l r x * h₀ x).im / (x - t)) := by
  funext x
  by_cases hx : x ∈ Ioo l r
  · rw [indicator_of_mem hx, density, outside_sign hlr ht hx, B_of_mem_Ioo hx]
    simp only [mul_im, mul_I_re, I_im, mul_one, ofReal_re, ofReal_im, neg_zero, zero_mul,
      zero_add, hrho x hx, div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [indicator_of_notMem hx, product_im_zero hlr hreal hx, zero_div, mul_zero]
private lemma product_decay (l r : ℝ)
    (hdecay : h =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z => (‖z‖ ^ 2)⁻¹)) :
    (fun z => B l r z * h z) =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z => ‖z‖⁻¹) := by
  have hb : B l r =O[cobounded ℂ] (fun z => ‖z‖) := by
    apply IsBigO.norm_right
    refine isBigO_of_div_tendsto_nhds ?_ 1 (tendsto_B_div l r)
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz using fun he => (hz he).elim
  apply ((hb.mono inf_le_left).mul hdecay).congr_right
  intro z
  by_cases hn : z = 0
  · simp [hn]
  field_simp
private lemma product_end_m73 {x : ℝ}
    (hb : B l r =O[𝓝 (x : ℂ)] (fun z => ‖z - x‖ ^ (1 / 2 : ℝ)))
    (hh : h =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ (-2 / 3 : ℝ))) :
    (fun z => B l r z * h z) =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ (-1 / 6 : ℝ)) := by
  apply ((hb.mono nhdsWithin_le_nhds).mul hh).congr_right
  intro z
  rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : (1 / 2 : ℝ) + -2 / 3 ≠ 0)]
  norm_num
private lemma product_at_point (hlr : l < r) (ht : t ∈ outside l r)
    (hreal : (h₀ t).im = 0) (hat : AnalyticAt ℂ h (t : ℂ)) (he : h t = h₀ t) :
    (fun z => B l r z * h z - (((B l r t).re * (h₀ t).re : ℝ) : ℂ))
      =O[𝓝[Krzyz.Slit.upper] (t : ℂ)] (fun z => ‖z - t‖ ^ (1 : ℝ)) := by
  obtain ⟨hl, hr⟩ := outside_ne hlr ht
  have hb : (fun z => B l r z - B l r t) =O[𝓝[Krzyz.Slit.upper] (t : ℂ)] (fun z => ‖z - t‖) := by
    apply IsBigO.norm_right
    refine isBigO_of_div_tendsto_nhds ?_ _ (tendsto_B_slope hl hr)
    filter_upwards [self_mem_nhdsWithin] with z hz
    intro hz'
    rw [sub_eq_zero.mp hz'] at hz
    exact (lt_irrefl (0 : ℝ) hz).elim
  have hq : (((B l r t).re * (h₀ t).re : ℝ) : ℂ) = B l r t * h t := by
    rw [ofReal_mul, he]
    exact congrArg₂ (· * ·) (Complex.ext rfl (outside_B_im hlr ht).symm)
      (Complex.ext rfl hreal.symm)
  have h₁ := hb.mul ((hat.continuousAt.continuousWithinAt (s := Krzyz.Slit.upper)).tendsto.isBigO_one ℝ)
  have h₂ := (hat.differentiableAt.isBigO_sub.norm_right.mono
    (nhdsWithin_le_nhds (s := Krzyz.Slit.upper))).const_mul_left (B l r t)
  simp only [Real.rpow_one, hq, mul_one] at h₁ ⊢
  exact (h₁.add h₂).congr_left fun z => by ring
theorem hilbert_exterior (hlr : l < r) (ha : AnalyticOnNhd ℂ h Krzyz.Slit.upper)
    (hlim : ∀ x : ℝ, x ≠ l → x ≠ r → Tendsto h (𝓝[Krzyz.Slit.upper] (x : ℂ)) (𝓝 (h₀ x)))
    (hreal : ∀ x ∈ outside l r, (h₀ x).im = 0)
    (hrho : ∀ x ∈ Ioo l r, (h₀ x).re = ρ x)
    (hext : ∀ x ∈ outside l r, AnalyticAt ℂ h (x : ℂ) ∧ h x = h₀ x)
    (hdecay : h =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z => (‖z‖ ^ 2)⁻¹))
    (hleft : h =O[𝓝[Krzyz.Slit.upper] (l : ℂ)] (fun z => ‖z - l‖ ^ (-2 / 3 : ℝ)))
    (hright : h =O[𝓝[Krzyz.Slit.upper] (r : ℂ)] (fun z => ‖z - r‖ ^ (-2 / 3 : ℝ)))
    (ht : t ∈ outside l r) :
    IntegrableOn (fun x => ρ x * density l r x t) (Ioo l r) ∧
      (h₀ t).re = -(∫ x in Ioo l r, ρ x * density l r x t) := by
  let F (z : ℂ) := B l r z * h z
  let f (x : ℝ) := B l r x * h₀ x
  have hF : AnalyticOnNhd ℂ F Krzyz.Slit.upper := (analyticOnNhd_B l r).mul ha
  have hl (x : ℝ) (hx : x ∉ ({l, r} : Finset ℝ)) (_ : x ≠ t) :
      Tendsto F (𝓝[Krzyz.Slit.upper] (x : ℂ)) (𝓝 (f x)) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact (tendsto_B_ofReal l r x).mul (hlim x hx.1 hx.2)
  have hs (x : ℝ) (hx : x ∈ ({l, r} : Finset ℝ)) (_ : x ≠ t) :
      ∃ a : ℝ, -1 < a ∧ F =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a) := by
    refine ⟨-1 / 6, by norm_num, ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact product_end_m73 (isBigO_B_left hlr) hleft
    · exact product_end_m73 (isBigO_B_right hlr) hright
  have hp := product_at_point hlr ht (hreal t ht) (hext t ht).1 (hext t ht).2
  obtain ⟨hi, he⟩ := Slit.boundary_cauchy_point hF {l, r} hl hs
    (product_decay l r hdecay) zero_lt_one hp
  rw [← integrable_indicator_iff measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    scaled_density hlr ht hreal hrho]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he]
  have hn := outside_B_re_ne hlr ht
  have hpi := Real.pi_ne_zero
  field_simp
end Krzyz.Average
end

-- === MOD 74: Krzyz.GraphSlit ===
noncomputable section
open Set Filter Topology Bornology Asymptotics Complex ComplexConjugate MeasureTheory
open Krzyz.Slit (upper)
namespace Krzyz.Phase.Graph
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {j : Fin N} {l u r t : ℝ}
public structure SlitData (g : Graph a n) (l u r : ℝ) (j : Fin N) where
  arc : Arc a n g.w l u r
  pole : a.node j * lift n u = 1
  Z : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ Z (Slit.target (g.χ l) (g.χ r))
  inverse : Slit.IsInverse (g.lensData arc pole).onePole.quotient Z (g.χ l) (g.χ r)
  boundary : ∀ t ∈ Icc (g.χ l) (g.χ r), Z t = conj (g.X₀ t)
public def slitData (g : Graph a n) (h : Arc a n g.w l u r) (hj : a.node j * lift n u = 1) :
    SlitData g l u r j := by
  classical
  let T := Slit.target (g.χ l) (g.χ r)
  let Y := (g.lensData h hj).geometry.branch.choose
  have ha : AnalyticOnNhd ℂ Y T := (g.lensData h hj).geometry.branch.choose_spec.1
  have hi : Slit.IsInverse (g.lensData h hj).onePole.quotient Y (g.χ l) (g.χ r) :=
    (g.lensData h hj).geometry.branch.choose_spec.2
  let Z (z : ℂ) := if z ∈ T then Y z else conj (g.X₀ z.re)
  have heq (z : ℂ) (hz : z ∈ T) : Z z = Y z := if_pos hz
  refine ⟨h, hj, Z, ?_, ?_, ?_⟩
  · intro z hz
    apply (ha z hz).congr
    filter_upwards [(Slit.isOpen _ _).mem_nhds hz] with q hq using (heq q hq).symm
  · intro z hz
    rw [heq z hz]
    exact hi z hz
  · intro x hx
    have hx' : (x : ℂ) ∉ T := by
      rw [Slit.mem_target, ofReal_im, ofReal_re]
      exact fun h => h.elim (fun he => he rfl) (fun h => h.elim hx.1.not_gt hx.2.not_gt)
    exact if_neg hx'
namespace SlitData
variable {g : Graph a n} (s : SlitData g l u r j)
public def Z₀ (t : ℝ) : ℂ := s.Z t
include s in
lemma order : g.χ l < g.χ r := g.χ.strictMono (s.arc.left.trans s.arc.right)
lemma solves (q : ℂ) (hq : q ∈ Slit.target (g.χ l) (g.χ r)) :
    (g.lensData s.arc s.pole).onePole.quotient.Solves q (s.Z q) :=
  (s.inverse q hq).1
private lemma upper_subset (L R : ℝ) : Krzyz.Slit.upper ⊆ Slit.target L R :=
  fun _ hz => Slit.mem_target.mpr (Or.inl (ne_of_gt hz))
lemma analytic_upper : AnalyticOnNhd ℂ s.Z Krzyz.Slit.upper := s.analytic.mono (upper_subset _ _)
lemma analytic_deriv : AnalyticOnNhd ℂ (deriv s.Z) Krzyz.Slit.upper :=
  fun q hq => (s.analytic_upper q hq).deriv
private lemma mem_target_of_outside (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    (t : ℂ) ∈ Slit.target (g.χ l) (g.χ r) :=
  Slit.mem_target.mpr (Or.inr ht)
private lemma solves_conj (q z : ℂ)
    (hz : (g.lensData s.arc s.pole).onePole.quotient.Solves q z) :
    (g.lensData s.arc s.pole).onePole.quotient.Solves (conj q) (conj z) := by
  let p := (g.lensData s.arc s.pole).onePole.quotient
  have hm : z ∈ lens g.w l r := hz.1
  have hc : conj z ∈ lens g.w l r :=
    ⟨hm.1, by simpa only [conj_im, abs_neg, conj_re] using hm.2⟩
  have hne : p.D (conj z) ≠ 0 := by
    change conj z - (u : ℂ) ≠ 0
    have he : z - (u : ℂ) ≠ 0 := p.den_ne hz
    simpa only [map_sub, conj_ofReal] using ((map_ne_zero (conj : ℂ →+* ℂ)).mpr he)
  refine ⟨hc, (div_eq_iff hne).mp ?_⟩
  change (g.lensData s.arc s.pole).onePole.quotient.Q (conj z) = conj q
  rw [OnePole.reflection, QuotientOn.value _ hz]
theorem real_outside (t : ℝ) (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    (s.Z t).im = 0 ∧ (deriv s.Z t).im = 0 :=
  Slit.real_outside s.inverse s.solves_conj (mem_target_of_outside ht)
public def h₀ (t : ℝ) : ℂ :=
  if t ∈ Ioo (g.χ l) (g.χ r) then conj (g.D t) else deriv s.Z t
lemma h₀_re (t : ℝ) (ht : t ∈ Ioo (g.χ l) (g.χ r)) : (s.h₀ t).re = g.ρ t := by
  rw [h₀, if_pos ht, conj_re, ρ]
lemma h₀_exterior (t : ℝ) (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    AnalyticAt ℂ (deriv s.Z) (t : ℂ) ∧ deriv s.Z t = s.h₀ t := by
  have hn : t ∉ Ioo (g.χ l) (g.χ r) :=
    fun h => ht.elim h.1.not_gt h.2.not_gt
  exact ⟨(s.analytic _ (mem_target_of_outside ht)).deriv, (if_neg hn).symm⟩
lemma h₀_real (t : ℝ) (ht : t ∈ Average.outside (g.χ l) (g.χ r)) : (s.h₀ t).im = 0 := by
  rw [← (s.h₀_exterior t ht).2]
  exact (s.real_outside t ht).2
private lemma inside_m74 (ht : t ∈ Ioo (g.χ l) (g.χ r)) : g.χ.symm t ∈ Ioo l r := by
  simpa using And.intro (g.χ.symm.strictMono ht.1) (g.χ.symm.strictMono ht.2)
theorem traces (ht : t ∈ Ioo (g.χ l) (g.χ r)) :
    Tendsto s.Z (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (conj (g.X₀ t))) ∧
    Tendsto (deriv s.Z) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (conj (g.D t))) := by
  have hx := inside_m74 ht
  have hpos : 0 < (g.X₀ t).im := by rw [g.X₀_im]; exact s.arc.positive _ hx
  obtain ⟨X, hX⟩ := primary a g.hn
  obtain ⟨D, -, -, hd, hz, hdz⟩ := (g.lensData s.arc s.pole).onePole.traces hX s.inverse
    (z := g.X₀ t) hpos (g.X₀_value t) ((g.lensData s.arc s.pole).side hx)
  let : NeBot (𝓝[Krzyz.Slit.upper] (t : ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp (HalfPlane.real_mem _)
  have he : D = g.D t := tendsto_nhds_unique hd (g.derivative_limit hX (g.regular_above hpos))
  exact ⟨hz, he ▸ hdz⟩
theorem endpoint_bounds {x : ℝ} (hx : x ∈ ({l,r} : Set ℝ)) :
    (fun z => s.Z z - (x : ℂ)) =O[𝓝[Slit.target (g.χ l) (g.χ r)] (g.χ x : ℂ)]
      (fun z => ‖z - g.χ x‖ ^ (1 / 3 : ℝ)) ∧
    deriv s.Z =O[𝓝[Slit.target (g.χ l) (g.χ r)] (g.χ x : ℂ)]
      (fun z => ‖z - g.χ x‖ ^ (-2 / 3 : ℝ)) := by
  have hg := (g.lensData s.arc s.pole).geometry
  have h := hg.bounds s.analytic s.solves hx (g.contact s.arc s.pole hx)
  have he : (g.lensData s.arc s.pole).onePole.quotient.Q x = (g.χ x : ℂ) := by
    rcases hx with rfl | hx
    · exact hg.atLeft
    obtain rfl : x = r := hx
    exact hg.atRight
  rwa [he] at h
lemma left_bound :
    deriv s.Z =O[𝓝[Krzyz.Slit.upper] (g.χ l : ℂ)] (fun z => ‖z - g.χ l‖ ^ (-2 / 3 : ℝ)) :=
  (s.endpoint_bounds (x := l) (by simp)).2.mono (nhdsWithin_mono _ (upper_subset _ _))
lemma right_bound :
    deriv s.Z =O[𝓝[Krzyz.Slit.upper] (g.χ r : ℂ)] (fun z => ‖z - g.χ r‖ ^ (-2 / 3 : ℝ)) :=
  (s.endpoint_bounds (x := r) (by simp)).2.mono (nhdsWithin_mono _ (upper_subset _ _))
lemma endpoint {x : ℝ} (hx : x ∈ ({l, r} : Set ℝ)) : s.Z (g.χ x) = (x : ℂ) := by
  have hh : g.χ x ∈ Icc (g.χ l) (g.χ r) ∧ g.w x = 0 := by
    rcases hx with rfl | hx
    · exact ⟨⟨le_rfl, s.order.le⟩, s.arc.zeroLeft⟩
    obtain rfl : x = r := hx
    exact ⟨⟨s.order.le, le_rfl⟩, s.arc.zeroRight⟩
  rw [s.boundary _ hh.1]
  simp [X₀, graphPoint, hh.2]
lemma endpoint_limit {x : ℝ} (hx : x ∈ ({l, r} : Set ℝ)) :
    Tendsto s.Z (𝓝[Krzyz.Slit.upper] (g.χ x : ℂ)) (𝓝 (s.Z (g.χ x))) := by
  rw [s.endpoint hx, ← tendsto_sub_nhds_zero_iff]
  apply ((s.endpoint_bounds hx).1.mono (nhdsWithin_mono _ (upper_subset _ _))).trans_tendsto
  have hc : Continuous (fun z : ℂ => ‖z - (g.χ x : ℂ)‖ ^ (1 / 3 : ℝ)) :=
    (continuous_id.sub continuous_const).norm.rpow_const (fun _ => Or.inr (by norm_num))
  simpa [Real.zero_rpow] using
    (hc.tendsto (g.χ x : ℂ)).mono_left (nhdsWithin_le_nhds (s := Krzyz.Slit.upper))
theorem limit (t : ℝ) : Tendsto s.Z (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (s.Z₀ t)) := by
  by_cases ht : t ∈ Average.outside (g.χ l) (g.χ r)
  · exact (s.analytic _ (mem_target_of_outside ht)).continuousAt.continuousWithinAt
  change ¬ (t < g.χ l ∨ g.χ r < t) at ht
  rw [not_or, not_lt, not_lt] at ht
  rcases ht.1.eq_or_lt with he | hl
  · subst t
    exact s.endpoint_limit (x := l) (by simp)
  rcases ht.2.eq_or_lt with he | hr
  · subst t
    exact s.endpoint_limit (x := r) (by simp)
  rw [Z₀, s.boundary _ ht]
  exact (s.traces ⟨hl, hr⟩).1
theorem deriv_limit (t : ℝ) (hl : t ≠ g.χ l) (hr : t ≠ g.χ r) :
    Tendsto (deriv s.Z) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (s.h₀ t)) := by
  by_cases ht : t ∈ Average.outside (g.χ l) (g.χ r)
  · obtain ⟨ha, he⟩ := s.h₀_exterior t ht
    rw [← he]
    exact ha.continuousAt.continuousWithinAt
  change ¬ (t < g.χ l ∨ g.χ r < t) at ht
  rw [not_or, not_lt, not_lt] at ht
  have ho : t ∈ Ioo (g.χ l) (g.χ r) := ⟨ht.1.lt_of_ne hl.symm, ht.2.lt_of_ne hr⟩
  rw [h₀, if_pos ho]
  exact (s.traces ho).2
theorem continuous_closure : ContinuousOn s.Z (closure Krzyz.Slit.upper) := by
  apply (Slit.continuousOn_extend s.analytic_upper.continuousOn s.limit).congr
  intro z hz
  by_cases hu : z ∈ Krzyz.Slit.upper
  · exact (Slit.extend_of_mem s.Z s.Z₀ hu).symm
  rw [Krzyz.Slit.upper, closure_setOfPred_lt_im] at hz
  have he : z = (z.re : ℂ) := Complex.ext rfl (le_antisymm (le_of_not_gt hu) hz)
  rw [he, Slit.extend_ofReal]
  rfl
theorem continuous : ContinuousOn s.Z {z : ℂ | 0 ≤ z.im} := by
  simpa only [Krzyz.Slit.upper, closure_setOfPred_lt_im] using s.continuous_closure
theorem diffContOnCl : DiffContOnCl ℂ s.Z Krzyz.Slit.upper :=
  ⟨s.analytic_upper.differentiableOn, s.continuous_closure⟩
theorem continuous_trace : Continuous s.Z₀ := Slit.continuous_trace s.analytic_upper s.limit
theorem hasDerivAt_trace (hl : t ≠ g.χ l) (hr : t ≠ g.χ r) :
    HasDerivAt s.Z₀ (s.h₀ t) t :=
  Slit.hasDerivAt_trace s.analytic_upper s.limit t (s.deriv_limit t hl hr)
theorem germs {X : ℂ → ℂ} (hX : IsPrimary a n X) (ht : t ∈ Ioo (g.χ l) (g.χ r)) :
    ConjugateGerms X s.Z t := by
  have hx := inside_m74 ht
  have hpos : 0 < (g.X₀ t).im := by rw [g.X₀_im]; exact s.arc.positive _ hx
  exact (g.lensData s.arc s.pole).onePole.germs hX s.inverse
    (z := g.X₀ t) hpos (g.X₀_value t) ((g.lensData s.arc s.pole).side hx)
lemma im_real_outside (t : ℝ) (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    (s.Z t).im = 0 := (s.real_outside t ht).1
theorem im_trace (t : ℝ) :
    (s.Z t).im = if t ∈ Ioo (g.χ l) (g.χ r) then -(g.X₀ t).im else 0 := by
  by_cases ht : t ∈ Ioo (g.χ l) (g.χ r)
  · rw [if_pos ht, s.boundary t (Ioo_subset_Icc_self ht), conj_im]
  rw [if_neg ht]
  by_cases ho : t ∈ Average.outside (g.χ l) (g.χ r)
  · exact s.im_real_outside t ho
  change ¬ (t < g.χ l ∨ g.χ r < t) at ho
  rw [not_or, not_lt, not_lt] at ho
  rcases ho.1.eq_or_lt with he | hl
  · subst t
    rw [s.endpoint (x := l) (by simp), ofReal_im]
  have he := ho.2.eq_of_not_lt (fun hr => ht ⟨hl, hr⟩)
  rw [he, s.endpoint (x := r) (by simp), ofReal_im]
lemma neg_im (t : ℝ) (ht : t ∈ Ioo (g.χ l) (g.χ r)) : (s.Z t).im < 0 := by
  rw [s.im_trace, if_pos ht, neg_lt_zero, g.X₀_im]
  exact s.arc.positive _ (inside_m74 ht)
lemma im_nonpos (t : ℝ) : (s.Z t).im ≤ 0 := by
  by_cases ht : t ∈ Ioo (g.χ l) (g.χ r)
  · exact (s.neg_im t ht).le
  rw [s.im_trace, if_neg ht]
theorem neg_im_upper {q : ℂ} (hq : q ∈ Krzyz.Slit.upper) : (s.Z q).im < 0 := by
  have hs := s.solves q (upper_subset _ _ hq)
  have hm : s.Z q ∈ lens g.w l r := hs.1
  have hne : s.Z q ≠ (u : ℂ) :=
    sub_ne_zero.mp ((g.lensData s.arc s.pole).onePole.quotient.den_ne hs)
  have he : Q a n (s.Z q) = q :=
    ((g.lensData s.arc s.pole).onePole.value hne).symm.trans
      ((g.lensData s.arc s.pole).onePole.quotient.value hs)
  have hp : 0 < (Q a n (s.Z q)).im := he.symm ▸ (show 0 < q.im from hq)
  rcases lt_trichotomy (s.Z q).im 0 with hn | hz | hpos
  · exact hn
  · have hi : (Q a n (s.Z q)).im = 0 := by
      apply conj_eq_iff_im.mp
      rw [← conj_Q, conj_eq_iff_im.mpr hz]
    exact (hp.ne' hi).elim
  · exact (((le_abs_self _).trans hm.2).not_gt ((g.sign _ hpos).1.mp hp)).elim
theorem bounded : ∃ B > 0, ∀ q : ℂ, 0 ≤ q.im → ‖s.Z q‖ ≤ B :=
  Slit.bounded_closed_upper s.solves s.continuous
theorem expansion :
    (fun q => s.Z q - (u : ℂ) - 2 * n * (a.mass j : ℂ) / q) =O[cobounded ℂ]
      (fun q : ℂ => (‖q‖ ^ 2)⁻¹) :=
  (g.lensData s.arc s.pole).onePole.expansion s.solves
theorem derivative_decay :
    deriv s.Z =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) :=
  (g.lensData s.arc s.pole).onePole.derivative_decay s.analytic s.solves
theorem bounds_with_deriv :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ →
      DifferentiableAt ℂ s.Z q ∧
      ‖s.Z q - (u : ℂ) - ((2 * n * a.mass j : ℝ) : ℂ) / q‖ ≤ C / ‖q‖ ^ 2 ∧
      ‖deriv s.Z q‖ ≤ C / ‖q‖ ^ 2 ∧
      |(s.Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 :=
  (g.lensData s.arc s.pole).onePole.bounds_with_deriv s.analytic s.solves
theorem hilbert (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    IntegrableOn (fun x => g.ρ x * Average.density (g.χ l) (g.χ r) x t)
      (Ioo (g.χ l) (g.χ r)) ∧
    (s.h₀ t).re = -(∫ x in Ioo (g.χ l) (g.χ r),
      g.ρ x * Average.density (g.χ l) (g.χ r) x t) :=
  Average.hilbert_exterior s.order s.analytic_deriv s.deriv_limit s.h₀_real s.h₀_re
    s.h₀_exterior (s.derivative_decay.mono inf_le_left) s.left_bound s.right_bound ht
theorem integrable : Integrable s.h₀ := by
  apply (Slit.line_limit s.analytic_deriv.continuousOn {g.χ l, g.χ r} (f := s.h₀) ?_ ?_
    (s.derivative_decay.mono inf_le_left)).1
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact s.deriv_limit x hx.1 hx.2
  · intro x hx
    refine ⟨-2 / 3, by norm_num, ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact s.left_bound
    · exact s.right_bound
end SlitData
end Krzyz.Phase.Graph
end

-- === MOD 75: Krzyz.Profile ===
noncomputable section
open Complex Filter Topology Set
open scoped Real
namespace Krzyz.Profile
open Krzyz.Phase
open Krzyz.Slit (upper upper_open)
public abbrev atoms : Atoms 1 (exampleFn 1) := modelAtoms (by decide)
public def R : ℝ := 1 + π / 2
theorem R_pos : 0 < R := by unfold R; positivity
theorem R_lt_pi : R < π := by unfold R; linarith [Real.pi_gt_three]
lemma node_eq (j : Fin 1) : atoms.node j = 1 := by
  simpa [atoms, modelAtoms] using root_pow (n := 1) (by decide) j
lemma mass_eq (j : Fin 1) : atoms.mass j = 1 := by
  simp [atoms, modelAtoms]
theorem Y_eq (z : ℂ) : Y atoms 1 z = -cot (z / 2) := by
  simp only [Y, Fin.sum_univ_one, mass_eq, ofReal_one, one_mul, node_eq, term, herglotz,
    Phase.lift, Nat.cast_one, div_one]
  rw [cot_eq_exp_ratio, show 2 * I * (z / 2) = I * z by ring, div_mul_eq_div_div,
    div_I, add_comm _ (1 : ℂ)]
  ring
theorem Q_eq (z : ℂ) : Q atoms 1 z = z + cot (z / 2) := by
  rw [Q, Y_eq, sub_neg_eq_add]
theorem Q_neg (z : ℂ) : Q atoms 1 (-z) = -Q atoms 1 z := by
  rw [Q_eq, Q_eq, neg_div, cot, cot, cos_neg, sin_neg, div_neg]
  ring
theorem pole_iff (z : ℂ) :
    ¬ RegularAt atoms 1 z ↔ ∃ k : ℤ, (k : ℂ) * (2 * π) = z := by
  simp only [RegularAt, node_eq, one_mul, Phase.lift, Nat.cast_one, div_one,
    forall_const, Ne, not_not, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, mul_right_cancel₀ I_ne_zero (by rw [mul_comm z I, hk]; ring)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩
theorem regular_iff (z : ℂ) : RegularAt atoms 1 z ↔ cos z ≠ 1 := by
  rw [Ne, Complex.cos_eq_one_iff, ← pole_iff, not_not]
theorem regular_real_iff (x : ℝ) : RegularAt atoms 1 x ↔ Real.cos x ≠ 1 := by
  rw [regular_iff, ← ofReal_cos, ← ofReal_one, Ne, ofReal_inj]
theorem pole_real_iff (x : ℝ) :
    ¬ RegularAt atoms 1 x ↔ ∃ k : ℤ, (k : ℝ) * (2 * π) = x := by
  rw [regular_real_iff, not_ne_iff, Real.cos_eq_one_iff]
lemma slope_eq (w : ℂ) : Phase.slope atoms 1 w = -2 * w / (1 - w) ^ 2 - 1 := by
  simp only [Phase.slope, Fin.sum_univ_one, node_eq, one_mul, mass_eq, ofReal_one, Nat.cast_one]
theorem slope_roots (w : ℂ) (h : Phase.slope atoms 1 w = 0) : ‖w‖ = 1 := by
  rw [slope_eq, sub_eq_zero] at h
  have hw : 1 - w ≠ 0 := by
    intro he
    simp [he] at h
  have hsq : w ^ 2 = -1 := by
    have he := (div_eq_iff (pow_ne_zero 2 hw)).mp h
    linear_combination -he
  have he := congrArg norm hsq
  rw [norm_pow, norm_neg, norm_one] at he
  nlinarith [norm_nonneg w]
theorem nonreal_slope_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    Phase.slope atoms 1 (Phase.lift 1 z) ≠ 0 :=
  fun h => lift_norm_ne_one (by decide : 1 ≤ 1) hz (slope_roots _ h)
theorem nonreal_Q_deriv_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    deriv (Q atoms 1) z ≠ 0 :=
  nonreal_deriv_ne_zero atoms (by decide) slope_roots hz
private lemma cos_mul_lift (z : ℂ) :
    cos z * (2 * Phase.lift 1 z) = (Phase.lift 1 z) ^ 2 + 1 := by
  simp only [Phase.lift, Nat.cast_one, div_one, mul_comm I z, Complex.cos, neg_mul, exp_neg]
  field_simp
theorem slope_lift_eq {z : ℂ} (hz : RegularAt atoms 1 z) :
    Phase.slope atoms 1 (Phase.lift 1 z) = cos z / (1 - cos z) := by
  have hden : 1 - Phase.lift 1 z ≠ 0 := sub_ne_zero.mpr
    (show Phase.lift 1 z ≠ 1 by simpa only [node_eq, one_mul] using hz 0).symm
  have hc := sub_ne_zero.mpr ((regular_iff z).mp hz).symm
  rw [slope_eq]
  field_simp
  linear_combination cos_mul_lift z
theorem hasDerivAt_Q_model {z : ℂ} (hz : RegularAt atoms 1 z) :
    HasDerivAt (Q atoms 1) (-cos z / (1 - cos z)) z := by
  simpa only [slope_lift_eq hz, Nat.cast_one, div_one, neg_div] using
    hasDerivAt_Q atoms (by decide : 1 ≤ 1) hz
theorem realSlope_eq {x : ℝ} (hx : RegularAt atoms 1 x) :
    realSlope atoms 1 x = Real.cos x / (1 - Real.cos x) := by
  apply ofReal_injective
  rw [ofReal_realSlope atoms hx, slope_lift_eq hx]
  push_cast
  rfl
lemma denom_pos {x : ℝ} (hx : RegularAt atoms 1 x) : 0 < 1 - Real.cos x :=
  sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one x) ((regular_real_iff x).mp hx))
theorem realSlope_pos_iff {x : ℝ} (hx : RegularAt atoms 1 x) :
    0 < realSlope atoms 1 x ↔ 0 < Real.cos x := by
  rw [realSlope_eq hx, lt_div_iff₀ (denom_pos hx), zero_mul]
theorem realSlope_neg_iff {x : ℝ} (hx : RegularAt atoms 1 x) :
    realSlope atoms 1 x < 0 ↔ Real.cos x < 0 := by
  rw [realSlope_eq hx, div_lt_iff₀ (denom_pos hx), zero_mul]
theorem realSlope_zero_iff {x : ℝ} (hx : RegularAt atoms 1 x) :
    realSlope atoms 1 x = 0 ↔ Real.cos x = 0 := by
  rw [realSlope_eq hx, div_eq_iff (denom_pos hx).ne', zero_mul]
theorem active_iff (x : ℝ) :
    (¬ RegularAt atoms 1 x ∨ 0 < realSlope atoms 1 x) ↔ 0 < Real.cos x := by
  by_cases hx : RegularAt atoms 1 x
  · rw [realSlope_pos_iff hx, or_iff_right (not_not.mpr hx)]
  · have hc : Real.cos x = 1 := not_ne_iff.mp (mt (regular_real_iff x).mpr hx)
    simp [hx, hc]
theorem active_central {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    ¬ RegularAt atoms 1 x ∨ 0 < realSlope atoms 1 x :=
  (active_iff x).mpr (Real.cos_pos_of_mem_Ioo hx)
theorem active_iff_translate (x : ℝ) :
    (¬ RegularAt atoms 1 x ∨ 0 < realSlope atoms 1 x) ↔
      ∃ k : ℤ, x - k * (2 * π) ∈ Ioo (-(π / 2)) (π / 2) := by
  rw [active_iff]
  constructor
  · intro hp
    obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico
      (show 0 < 2 * π by positivity) x (-(π / 2))
    rw [zsmul_eq_mul] at hk
    rw [← Real.cos_sub_int_mul_two_pi x k] at hp
    refine ⟨k, lt_of_le_of_ne hk.1 ?_, ?_⟩
    · intro he
      rw [← he, Real.cos_neg, Real.cos_pi_div_two] at hp
      exact (lt_irrefl _ hp)
    · by_contra! he
      exact hp.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le he (by linarith [hk.2]))
  · rintro ⟨k, hk⟩
    rw [← Real.cos_sub_int_mul_two_pi x k]
    exact Real.cos_pos_of_mem_Ioo hk
theorem pole_zero : ¬ RegularAt atoms 1 0 := by
  simp [regular_iff]
theorem pole_zero_node : atoms.node 0 * Phase.lift 1 0 = 1 := by
  simp [node_eq, Phase.lift]
theorem regular_central_iff {x : ℝ} (hx : x ∈ Icc (-(π / 2)) (π / 2)) :
    RegularAt atoms 1 x ↔ x ≠ 0 := by
  rw [regular_real_iff, Ne, Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_pos])]
theorem one_pole :
    ∃! x : ℝ, x ∈ Ioo (-(π / 2)) (π / 2) ∧ ¬ RegularAt atoms 1 x := by
  have hp : 0 < π / 2 := by positivity
  refine ⟨0, ⟨⟨neg_lt_zero.mpr hp, hp⟩, by simpa using pole_zero⟩, ?_⟩
  rintro x ⟨hx, hn⟩
  exact not_ne_iff.mp (mt (regular_central_iff (Ioo_subset_Icc_self hx)).mpr hn)
theorem regular_pi_div_two : RegularAt atoms 1 ((π / 2 : ℝ) : ℂ) := by
  simp [regular_iff]
theorem regular_neg_pi_div_two : RegularAt atoms 1 ((-(π / 2) : ℝ) : ℂ) := by
  simp [regular_iff]
theorem realSlope_pi_div_two : realSlope atoms 1 (π / 2) = 0 := by
  exact (realSlope_zero_iff regular_pi_div_two).mpr Real.cos_pi_div_two
theorem realSlope_neg_pi_div_two : realSlope atoms 1 (-(π / 2)) = 0 := by
  rw [realSlope_zero_iff regular_neg_pi_div_two, Real.cos_neg, Real.cos_pi_div_two]
theorem Q_pi_div_two : Q atoms 1 ((π / 2 : ℝ) : ℂ) = R := by
  have ht : Real.cot (π / 4) = 1 := by
    rw [← Real.tan_inv_eq_cot, Real.tan_pi_div_four, inv_one]
  rw [Q_eq, show (((π / 2 : ℝ) : ℂ) / 2) = ((π / 4 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cot, ht, R]
  push_cast
  ring
theorem Q_neg_pi_div_two : Q atoms 1 ((-(π / 2) : ℝ) : ℂ) = -(R : ℂ) := by
  rw [ofReal_neg, Q_neg, Q_pi_div_two]
theorem hasDerivAt_sin_inverse {X : ℂ → ℂ} {q : ℂ}
    (hX : DifferentiableAt ℂ X q) (hz : RegularAt atoms 1 (X q))
    (hinv : Q atoms 1 ∘ X =ᶠ[𝓝 q] id) :
    HasDerivAt (sin ∘ X) (cos (X q) - 1) q := by
  have h := (((hasDerivAt_Q_model hz).comp q hX.hasDerivAt).congr_of_eventuallyEq
    hinv.symm).unique (hasDerivAt_id q)
  rw [div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.mpr ((regular_iff _).mp hz).symm),
    one_mul, neg_mul] at h
  have he : cos (X q) * deriv X q = cos (X q) - 1 := by linear_combination -h
  rw [← he]
  exact (Complex.hasDerivAt_sin (X q)).comp q hX.hasDerivAt
theorem hasDerivAt_sin_primary {X : ℂ → ℂ} (hX : IsPrimary atoms 1 X)
    {q : ℂ} (hq : q ∈ Krzyz.Slit.upper) :
    HasDerivAt (sin ∘ X) (cos (X q) - 1) q := by
  refine hasDerivAt_sin_inverse (hX.1 q hq).differentiableAt
    (regular_nonreal atoms (by decide) (ne_of_gt (hX.2 q hq).1)) ?_
  filter_upwards [upper_open.mem_nhds hq] with w hw using (hX.2 w hw).2.1
theorem sin_re (z : ℂ) : (sin z).re = Real.sin z.re * Real.cosh z.im := by
  rw [Complex.sin_eq]
  simp [sin_ofReal_re]
theorem sin_im (z : ℂ) : (sin z).im = Real.cos z.re * Real.sinh z.im := by
  rw [Complex.sin_eq]
  simp [cos_ofReal_re, sinh_ofReal_re]
theorem cos_re (z : ℂ) : (cos z).re = Real.cos z.re * Real.cosh z.im := by
  rw [Complex.cos_eq]
  simp [cos_ofReal_re]
theorem cos_im (z : ℂ) : (cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
  rw [Complex.cos_eq]
  simp [sin_ofReal_re, sinh_ofReal_re]
private lemma twice_normSq_sin (z : ℂ) :
    2 * normSq (sin z) = Real.cosh (2 * z.im) - Real.cos (2 * z.re) := by
  rw [normSq_apply, sin_re, sin_im, Real.cosh_two_mul, Real.cos_two_mul,
    Real.cosh_sq, Real.cos_sq']
  linear_combination
    2 * Real.sin z.re ^ 2 * Real.cosh_sq_sub_sinh_sq z.im +
    2 * Real.sinh z.im ^ 2 * Real.sin_sq_add_cos_sq z.re
private lemma cot_re (z : ℂ) :
    (cot z).re = Real.sin (2 * z.re) / (Real.cosh (2 * z.im) - Real.cos (2 * z.re)) := by
  rw [cot, div_re, ← add_div, ← mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    twice_normSq_sin, sin_re, sin_im, cos_re, cos_im, Real.sin_two_mul]
  congr 1
  linear_combination 2 * Real.sin z.re * Real.cos z.re * Real.cosh_sq_sub_sinh_sq z.im
private lemma cot_im (z : ℂ) :
    (cot z).im = -Real.sinh (2 * z.im) / (Real.cosh (2 * z.im) - Real.cos (2 * z.re)) := by
  rw [cot, div_im, ← sub_div, ← mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    twice_normSq_sin, sin_re, sin_im, cos_re, cos_im, Real.sinh_two_mul]
  congr 1
  linear_combination -2 * Real.sinh z.im * Real.cosh z.im * Real.sin_sq_add_cos_sq z.re
theorem Q_re (z : ℂ) :
    (Q atoms 1 z).re = z.re + Real.sin z.re / (Real.cosh z.im - Real.cos z.re) := by
  rw [Q_eq, add_re, cot_re]
  simp [← ofReal_ofNat, div_ofReal_re, div_ofReal_im, two_mul, add_halves]
theorem Q_im (z : ℂ) :
    (Q atoms 1 z).im = z.im - Real.sinh z.im / (Real.cosh z.im - Real.cos z.re) := by
  rw [Q_eq, add_im, cot_im, neg_div, ← sub_eq_add_neg]
  simp [← ofReal_ofNat, div_ofReal_re, div_ofReal_im, two_mul, add_halves]
theorem Q_im_zero_iff {z : ℂ} (hy : 0 < z.im) :
    (Q atoms 1 z).im = 0 ↔ Real.cos z.re = Real.cosh z.im - Real.sinh z.im / z.im := by
  have hd := (sub_pos.mpr ((Real.cos_le_one z.re).trans_lt
    (Real.one_lt_cosh.mpr hy.ne'))).ne'
  rw [Q_im, sub_eq_zero, eq_div_iff hd, eq_sub_iff_add_eq, add_comm (Real.cos z.re),
    ← eq_sub_iff_add_eq, div_eq_iff hy.ne', mul_comm z.im, eq_comm]
theorem boundary_coords {z : ℂ} (hy : 0 < z.im) (hq : (Q atoms 1 z).im = 0) :
    Real.cos z.re = Real.cosh z.im - Real.sinh z.im / z.im ∧
    (Q atoms 1 z).re = z.re + z.im * Real.sin z.re / Real.sinh z.im := by
  have he := (Q_im_zero_iff hy).mp hq
  refine ⟨he, ?_⟩
  rw [Q_re, he, sub_sub_cancel, div_div_eq_mul_div, mul_comm (Real.sin _)]
theorem boundary_eqs {x y : ℝ} (hy : 0 < y)
    (hq : (Q atoms 1 ((x : ℂ) + (y : ℂ) * I)).im = 0) :
    Real.cos x = Real.cosh y - Real.sinh y / y ∧
    (Q atoms 1 ((x : ℂ) + (y : ℂ) * I)).re = x + y * Real.sin x / Real.sinh y := by
  simpa using boundary_coords (by simpa using hy) hq
end Krzyz.Profile
end

-- === MOD 76: Krzyz.ProfileGerms ===
noncomputable section
open Set Filter Topology Complex Asymptotics
open scoped Real
namespace Krzyz.Profile
open Krzyz.Phase
open Krzyz.Slit (upper upper_open)
private lemma sin_deriv_limit {Y : ℂ → ℂ} {t : ℝ} {y : ℂ}
    (hd : ∀ q ∈ Krzyz.Slit.upper, HasDerivAt (sin ∘ Y) (cos (Y q) - 1) q)
    (hy : Tendsto Y (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 y)) :
    Tendsto (deriv (sin ∘ Y)) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (cos y - 1)) := by
  apply (((Complex.continuous_cos.tendsto y).comp hy).sub_const 1).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using (hd z hz).deriv.symm
variable (g : Graph atoms 1) {X : ℂ → ℂ}
theorem sin_X_analytic (hX : IsPrimary atoms 1 X) :
    AnalyticOnNhd ℂ (sin ∘ X) Krzyz.Slit.upper :=
  fun q hq => Complex.analyticAt_sin.comp (hX.1 q hq)
theorem sin_X_limit (hX : IsPrimary atoms 1 X) (t : ℝ) :
    Tendsto (sin ∘ X) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (sin (g.X₀ t))) :=
  (Complex.continuous_sin.tendsto _).comp (g.X₀_approach hX t)
theorem sin_X_deriv_limit (hX : IsPrimary atoms 1 X) (t : ℝ) :
    Tendsto (deriv (sin ∘ X)) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (cos (g.X₀ t) - 1)) :=
  sin_deriv_limit (fun _ hq => hasDerivAt_sin_primary hX hq) (g.X₀_approach hX t)
theorem hasDerivAt_sin_X₀ (t : ℝ) :
    HasDerivAt (sin ∘ g.X₀) (cos (g.X₀ t) - 1) t := by
  obtain ⟨X, hX⟩ := primary atoms g.hn
  exact Slit.hasDerivAt_trace (sin_X_analytic hX) (sin_X_limit g hX) t
    (sin_X_deriv_limit g hX t)
theorem sin_X_linear (hX : IsPrimary atoms 1 X) (t : ℝ) :
    (fun z => sin (X z) - sin (g.X₀ t)) =O[𝓝[Krzyz.Slit.upper] (t : ℂ)] (fun z => ‖z - t‖) :=
  Slit.isBigO_sub_trace (sin_X_analytic hX) (sin_X_limit g hX) t (sin_X_deriv_limit g hX t)
lemma slit_χ_left : g.χ (-(π / 2)) = -R := by
  have hw := (g.inactive _).mpr ⟨regular_neg_pi_div_two, realSlope_neg_pi_div_two.le⟩
  apply Complex.ofReal_injective
  rw [← g.trace, ofReal_neg R]
  simpa only [graphPoint, hw, ofReal_zero, zero_mul, add_zero] using Q_neg_pi_div_two
lemma slit_χ_right : g.χ (π / 2) = R := by
  have hw := (g.inactive _).mpr ⟨regular_pi_div_two, realSlope_pi_div_two.le⟩
  apply Complex.ofReal_injective
  rw [← g.trace]
  simpa only [graphPoint, hw, ofReal_zero, zero_mul, add_zero] using Q_pi_div_two
variable {g} (s : g.SlitData (-(π / 2)) 0 (π / 2) 0)
theorem Q_Z {q : ℂ} (hq : q ∈ Slit.target (-R) R) : Q atoms 1 (s.Z q) = q := by
  rw [← slit_χ_left g, ← slit_χ_right g] at hq
  have hs := s.solves q hq
  have hne : s.Z q ≠ ((0 : ℝ) : ℂ) :=
    sub_ne_zero.mp ((g.lensData s.arc s.pole).onePole.quotient.den_ne hs)
  exact ((g.lensData s.arc s.pole).onePole.value hne).symm.trans
    ((g.lensData s.arc s.pole).onePole.quotient.value hs)
theorem hasDerivAt_sin_Z {q : ℂ} (hq : q ∈ Krzyz.Slit.upper) :
    HasDerivAt (sin ∘ s.Z) (cos (s.Z q) - 1) q := by
  refine hasDerivAt_sin_inverse (s.analytic_upper q hq).differentiableAt
    (regular_nonreal atoms g.hn (s.neg_im_upper hq).ne) ?_
  filter_upwards [upper_open.mem_nhds hq] with z hz
  exact Q_Z s (Slit.mem_target.mpr (Or.inl (ne_of_gt hz)))
theorem sin_Z_analytic : AnalyticOnNhd ℂ (sin ∘ s.Z) Krzyz.Slit.upper :=
  fun q hq => Complex.analyticAt_sin.comp (s.analytic_upper q hq)
theorem sin_Z_limit (t : ℝ) :
    Tendsto (sin ∘ s.Z) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (sin (s.Z₀ t))) :=
  (Complex.continuous_sin.tendsto _).comp (s.limit t)
theorem sin_Z_deriv_limit (t : ℝ) :
    Tendsto (deriv (sin ∘ s.Z)) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (cos (s.Z₀ t) - 1)) :=
  sin_deriv_limit (fun _ hq => hasDerivAt_sin_Z s hq) (s.limit t)
theorem hasDerivAt_sin_Z₀ (t : ℝ) :
    HasDerivAt (sin ∘ s.Z₀) (cos (s.Z₀ t) - 1) t :=
  Slit.hasDerivAt_trace (sin_Z_analytic s) (sin_Z_limit s) t (sin_Z_deriv_limit s t)
theorem sin_Z_linear (t : ℝ) :
    (fun z => sin (s.Z z) - sin (s.Z₀ t)) =O[𝓝[Krzyz.Slit.upper] (t : ℂ)] (fun z => ‖z - t‖) :=
  Slit.isBigO_sub_trace (sin_Z_analytic s) (sin_Z_limit s) t (sin_Z_deriv_limit s t)
variable {t x : ℝ}
private lemma real_phase (x : ℝ) :
    Q atoms 1 x = ((x + Real.cot (x / 2) : ℝ) : ℂ) := by
  rw [Q_eq, ofReal_add, ofReal_cot, ofReal_div, ofReal_ofNat]
private lemma exterior_solution (ht : t ∈ Average.outside (-R) R)
    (hx : x ∈ Icc (-(π / 2)) (π / 2)) (hne : x ≠ 0) (he : Q atoms 1 x = t) :
    s.Z t = (x : ℂ) := by
  have hq : (t : ℂ) ∈ Slit.target (g.χ (-(π / 2))) (g.χ (π / 2)) := by
    rw [slit_χ_left, slit_χ_right]
    exact Slit.mem_target.mpr (Or.inr ht)
  let d := g.lensData s.arc s.pole
  have hn : (x : ℂ) ≠ ((0 : ℝ) : ℂ) := ofReal_injective.ne hne
  symm
  apply (s.inverse _ hq).2
  refine ⟨d.real_mem hx, (div_eq_iff (show d.onePole.quotient.D x ≠ 0 from
    sub_ne_zero.mpr hn)).mp ?_⟩
  exact (d.onePole.value hn).trans he
theorem Z_right (ht : R < t) :
    (s.Z t).im = 0 ∧ (s.Z t).re ∈ Ioo 0 (π / 2) ∧
      t = (s.Z t).re + Real.cot ((s.Z t).re / 2) := by
  have hq : (t : ℂ) ∈ Slit.target (-R) R := Slit.mem_target.mpr (Or.inr (Or.inr ht))
  have he := Q_Z s hq
  rw [← slit_χ_left g, ← slit_χ_right g] at hq
  have hi := s.im_real_outside t (Or.inr (show g.χ (π / 2) < t by rwa [slit_χ_right]))
  have hm : s.Z t ∈ lens g.w (-(π / 2)) (π / 2) := (s.solves _ hq).1
  let d := g.lensData s.arc s.pole
  have hx := d.open_of_positive hm.1 ((abs_nonneg _).trans_lt
    (d.strict_height hm (by rwa [he])))
  refine ⟨hi, ⟨?_, hx.2⟩, ?_⟩
  · by_contra! hn
    have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le hn (by linarith [hx.1, Real.pi_pos])
    have hr := congrArg Complex.re he
    rw [Q_re, ofReal_re, hi, Real.cosh_zero] at hr
    exact (R_pos.trans ht).not_ge (hr ▸ add_nonpos hn
      (div_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr (Real.cos_le_one _))))
  · have hz : ((s.Z t).re : ℂ) = s.Z t := Complex.ext rfl hi.symm
    apply ofReal_injective
    rw [← real_phase, hz, he]
theorem Z_right_unique (ht : R < t) (hx : x ∈ Ioo 0 (π / 2))
    (he : t = x + Real.cot (x / 2)) : s.Z t = (x : ℂ) :=
  exterior_solution s (Or.inr ht) ⟨(s.arc.left.trans hx.1).le, hx.2.le⟩ hx.1.ne'
    (by rw [real_phase, ← he])
theorem Z_neg_right (ht : R < t) : s.Z (-t : ℝ) = -s.Z t := by
  obtain ⟨hi, hx, -⟩ := Z_right s ht
  have hz : ((s.Z t).re : ℂ) = s.Z t := Complex.ext rfl hi.symm
  have hq := Q_Z s (q := (t : ℂ)) (Slit.mem_target.mpr (Or.inr (Or.inr ht)))
  have hc : -(s.Z t).re ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨(neg_lt_neg hx.2).le, ((neg_lt_zero.mpr hx.1).trans s.arc.right).le⟩
  have he := exterior_solution s (t := -t) (Or.inl (neg_lt_neg ht)) hc
    (neg_ne_zero.mpr hx.1.ne') (by rw [ofReal_neg, Q_neg, hz, hq, ofReal_neg])
  rwa [ofReal_neg (s.Z t).re, hz] at he
theorem Z_left (ht : t < -R) :
    (s.Z t).im = 0 ∧ (s.Z t).re ∈ Ioo (-(π / 2)) 0 ∧
      t = (s.Z t).re + Real.cot ((s.Z t).re / 2) := by
  have h := lt_neg.mp ht
  obtain ⟨hi, hx, -⟩ := Z_right s h
  have hn := Z_neg_right s h
  rw [neg_neg] at hn
  have him : (s.Z t).im = 0 := by rw [hn, neg_im, hi, neg_zero]
  refine ⟨him, ?_, ?_⟩
  · rw [hn, neg_re]
    exact ⟨neg_lt_neg hx.2, neg_lt_zero.mpr hx.1⟩
  · have hz : ((s.Z t).re : ℂ) = s.Z t := Complex.ext rfl him.symm
    apply ofReal_injective
    rw [← real_phase, hz, Q_Z s (Slit.mem_target.mpr (Or.inr (Or.inl ht)))]
end Krzyz.Profile
end

-- === MOD 77: Krzyz.ProfileShape ===
noncomputable section
open Set Real
namespace Krzyz.Profile
open Krzyz.Phase
public def shape (y : ℝ) : ℝ := cosh y - sinh y / y
private lemma pos_of_deriv (f : ℝ → ℝ) (h0 : f 0 = 0) (hc : Continuous f)
    (hd : ∀ t, 0 < t → 0 < deriv f t) {y : ℝ} (hy : 0 < y) : 0 < f y := by
  have hm : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
    rwa [interior_Ici]
  simpa only [h0] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le) hy
lemma sinh_lt_mul_cosh {y : ℝ} (hy : 0 < y) : sinh y < y * cosh y := by
  apply sub_pos.mp
  refine pos_of_deriv (fun t => t * cosh t - sinh t) (by simp) (by fun_prop) ?_ hy
  intro t ht
  rw [(((hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t)).fun_sub (hasDerivAt_sinh t)).deriv]
  linarith [mul_pos ht (sinh_pos_iff.mpr ht)]
theorem shape_pos {y : ℝ} (hy : 0 < y) : 0 < shape y := by
  rw [shape, sub_pos, div_lt_iff₀ hy, mul_comm]
  exact sinh_lt_mul_cosh hy
lemma sinh_div_hasDerivAt {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => sinh t / t) ((cosh y * y - sinh y) / y ^ 2) y := by
  simpa only [mul_one] using (hasDerivAt_sinh y).fun_div (hasDerivAt_id' y) hy.ne'
theorem sinh_div_strictMonoOn : StrictMonoOn (fun y : ℝ => sinh y / y) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun y hy => (sinh_div_hasDerivAt hy).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro y hy
    rw [(sinh_div_hasDerivAt hy).deriv, mul_comm (cosh y)]
    exact div_pos (sub_pos.mpr (sinh_lt_mul_cosh hy)) (sq_pos_of_pos hy)
theorem shape_hasDerivAt {y : ℝ} (hy : 0 < y) :
    HasDerivAt shape (sinh y - (cosh y * y - sinh y) / y ^ 2) y :=
  (hasDerivAt_cosh y).fun_sub (sinh_div_hasDerivAt hy)
theorem shape_deriv_pos {y : ℝ} (hy : 0 < y) : 0 < deriv shape y := by
  rw [(shape_hasDerivAt hy).deriv, sub_pos, div_lt_iff₀ (sq_pos_of_pos hy)]
  suffices h : 0 < (y ^ 2 + 1) * sinh y - y * cosh y by linarith
  refine pos_of_deriv (fun t => (t ^ 2 + 1) * sinh t - t * cosh t)
    (by simp) (by fun_prop) ?_ hy
  intro t ht
  have h := (((((hasDerivAt_id' t).fun_pow 2).add_const 1).fun_mul
    (hasDerivAt_sinh t)).fun_sub ((hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t)))
  rw [h.deriv]
  norm_num
  nlinarith [mul_pos ht (sinh_pos_iff.mpr ht), mul_pos (sq_pos_of_pos ht) (cosh_pos t)]
theorem shape_strictMonoOn : StrictMonoOn shape (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ hy => (shape_hasDerivAt hy).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun _ hy => shape_deriv_pos hy
private lemma twice_cosh_sub_two_lt {y : ℝ} (hy : 0 < y) :
    2 * cosh y - 2 < y * sinh y := by
  apply sub_pos.mp
  refine pos_of_deriv (fun t => t * sinh t - (2 * cosh t - 2)) (by simp) (by fun_prop) ?_ hy
  intro t ht
  rw [(((hasDerivAt_id' t).fun_mul (hasDerivAt_sinh t)).fun_sub
    (((hasDerivAt_cosh t).const_mul 2).sub_const 2)).deriv]
  linarith [sinh_lt_mul_cosh ht]
theorem sinh_div_lt {y : ℝ} (hy : 0 < y) : sinh y / y < 1 + shape y / 2 := by
  have he : 0 < y * (cosh y + 2) - 3 * sinh y := by
    refine pos_of_deriv (fun t => t * (cosh t + 2) - 3 * sinh t) (by simp) (by fun_prop) ?_ hy
    intro t ht
    rw [(((hasDerivAt_id' t).fun_mul ((hasDerivAt_cosh t).add_const 2)).fun_sub
      ((hasDerivAt_sinh t).const_mul 3)).deriv]
    linarith [twice_cosh_sub_two_lt ht]
  unfold shape
  field_simp
  linarith
theorem sinh_div_le {y : ℝ} (hy : 0 < y) : sinh y / y ≤ 1 + shape y / 2 :=
  (sinh_div_lt hy).le
theorem cosh_lt_of_shape {x y : ℝ} (hy : 0 < y) (hx : cos x = shape y) :
    cosh y < 1 + 3 * cos x / 2 := by
  have hs := sinh_div_lt hy
  unfold shape at hs hx
  linarith
theorem cosh_lt_of_Q_real {z : ℂ} (hq : (Q atoms 1 z).im = 0) :
    cosh z.im < 5 / 2 := by
  have hu {w : ℂ} (hw : 0 < w.im) (he : (Q atoms 1 w).im = 0) : cosh w.im < 5 / 2 := by
    have hc := cosh_lt_of_shape hw (boundary_coords hw he).1
    linarith [cos_le_one w.re]
  rcases lt_trichotomy z.im 0 with hn | he | hp
  · simpa using hu (w := -z) (by simpa) (by simp [Q_neg, hq])
  · rw [he, cosh_zero]
    norm_num
  · exact hu hp hq
theorem p_slope_lt {z : ℂ} (hq : (Q atoms 1 z).im = 0) :
    (Complex.cos z).re - 1 < 3 / 2 := by
  rw [cos_re]
  have hl := mul_le_of_le_one_left (cosh_pos z.im).le (cos_le_one z.re)
  linarith [cosh_lt_of_Q_real hq]
theorem p_slope_le {z : ℂ} (hq : (Q atoms 1 z).im = 0) :
    (Complex.cos z).re - 1 ≤ 3 / 2 :=
  (p_slope_lt hq).le
open Filter Topology in
theorem hasDerivAt_re_sin_inverse {X : ℂ → ℂ} {q : ℝ}
    (hX : DifferentiableAt ℂ X q) (hz : RegularAt atoms 1 (X q))
    (hinv : Q atoms 1 ∘ X =ᶠ[𝓝 (q : ℂ)] id) :
    HasDerivAt (fun t : ℝ => (Complex.sin (X t)).re) ((Complex.cos (X q)).re - 1) q := by
  simpa only [Function.comp_apply, Complex.sub_re, Complex.one_re] using
    (hasDerivAt_sin_inverse hX hz hinv).real_of_complex
open Filter Topology in
theorem deriv_re_sin_le {X : ℂ → ℂ} {q : ℝ}
    (hX : DifferentiableAt ℂ X q) (hz : RegularAt atoms 1 (X q))
    (hinv : Q atoms 1 ∘ X =ᶠ[𝓝 (q : ℂ)] id) :
    deriv (fun t : ℝ => (Complex.sin (X t)).re) q ≤ 3 / 2 := by
  rw [(hasDerivAt_re_sin_inverse hX hz hinv).deriv]
  have hq : Q atoms 1 (X q) = q := hinv.self_of_nhds
  exact p_slope_le (by rw [hq, Complex.ofReal_im])
theorem arc_order {z w : ℂ} (hx : 0 ≤ z.re) (hxw : w.re ≤ π / 2) (h : z.re < w.re)
    (hy : 0 < z.im) (hyw : 0 ≤ w.im) (hz : (Q atoms 1 z).im = 0)
    (hw : (Q atoms 1 w).im = 0) :
    w.im < z.im ∧ (Complex.sin w).im < (Complex.sin z).im ∧
      (Complex.cos w).re < (Complex.cos z).re := by
  have hc : cos w.re < cos z.re :=
    cos_lt_cos_of_nonneg_of_le_pi hx (by linarith [pi_pos]) h
  have hcz : 0 < cos z.re := (boundary_coords hy hz).1.symm ▸ shape_pos hy
  have hcw : 0 ≤ cos w.re := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hxw⟩
  have hd : w.im < z.im := by
    rcases hyw.eq_or_lt with he | hp
    · rwa [← he]
    · have he : shape w.im < shape z.im := by
        rw [shape, shape, ← (boundary_coords hp hw).1, ← (boundary_coords hy hz).1]
        exact hc
      exact (shape_strictMonoOn.lt_iff_lt hp hy).mp he
  refine ⟨hd, ?_, ?_⟩
  · rw [sin_im, sin_im]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc.le (sinh_nonneg_iff.mpr hyw))
      (mul_lt_mul_of_pos_left (sinh_strictMono hd) hcz)
  · rw [cos_re, cos_re]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (cosh_strictMonoOn hyw hy.le hd).le hcw)
      (mul_lt_mul_of_pos_right hc (cosh_pos z.im))
theorem arc_profile_order {z w : ℂ} (hx : 0 ≤ z.re) (hxw : w.re ≤ π / 2) (h : z.re < w.re)
    (hy : 0 < z.im) (hyw : 0 ≤ w.im) (hz : (Q atoms 1 z).im = 0)
    (hw : (Q atoms 1 w).im = 0) :
    (Complex.sin w).im / exp 1 < (Complex.sin z).im / exp 1 ∧
      (1 - (Complex.cos z).re) / exp 1 < (1 - (Complex.cos w).re) / exp 1 := by
  obtain ⟨_, hs, hc⟩ := arc_order hx hxw h hy hyw hz hw
  exact ⟨div_lt_div_of_pos_right hs (exp_pos _),
    div_lt_div_of_pos_right (sub_lt_sub_left hc _) (exp_pos _)⟩
end Krzyz.Profile
end

-- === MOD 78: Krzyz.ProfileOrder ===
noncomputable section
open Set Complex
open scoped Real ComplexConjugate
namespace Krzyz.Profile
open Krzyz.Phase
public def ψ (g : Graph atoms 1) (t : ℝ) : ℝ :=
  (Complex.sin (g.X₀ t)).im / Real.exp 1
private lemma graphPoint_im (w : ℝ → ℝ) (x : ℝ) :
    (graphPoint w x).im = w x := by simp [graphPoint]
private lemma graphPoint_re (w : ℝ → ℝ) (x : ℝ) :
    (graphPoint w x).re = x := by simp [graphPoint]
private lemma graph_w_pos_iff_cos_pos (g : Graph atoms 1) (x : ℝ) :
    0 < g.w x ↔ 0 < Real.cos x := by
  exact (g.active x).trans (active_iff x)
private lemma graph_w_zero_of_cos_nonpos (g : Graph atoms 1) (x : ℝ)
    (hcos : ¬ 0 < Real.cos x) : g.w x = 0 := by
  apply le_antisymm
  · exact not_lt.mp (by rwa [graph_w_pos_iff_cos_pos])
  · exact g.nonneg x
private lemma graph_boundary_shape (g : Graph atoms 1) (x : ℝ)
    (hw : 0 < g.w x) : Real.cos x = Profile.shape (g.w x) := by
  have hq : (Q atoms 1 (graphPoint g.w x)).im = 0 := g.real x
  have hy : 0 < (graphPoint g.w x).im := by rw [graphPoint_im]; exact hw
  simpa [Profile.shape, graphPoint_re, graphPoint_im] using
    (Profile.boundary_coords hy hq).1
theorem graph_w_even (g : Graph atoms 1) (x : ℝ) : g.w (-x) = g.w x := by
  by_cases hcos : 0 < Real.cos x
  · have hwx : 0 < g.w x := (graph_w_pos_iff_cos_pos g x).mpr hcos
    have hwn : 0 < g.w (-x) := by
      rw [graph_w_pos_iff_cos_pos, Real.cos_neg]
      exact hcos
    have hxshape := graph_boundary_shape g x hwx
    have hnshape := graph_boundary_shape g (-x) hwn
    have heq : Profile.shape (g.w (-x)) = Profile.shape (g.w x) := by
      calc
        Profile.shape (g.w (-x)) = Real.cos (-x) := hnshape.symm
        _ = Real.cos x := by simp
        _ = Profile.shape (g.w x) := hxshape
    rcases lt_trichotomy (g.w (-x)) (g.w x) with hlt | he | hgt
    · have hs := Profile.shape_strictMonoOn (by simpa using hwn) (by simpa using hwx) hlt
      linarith [heq]
    · exact he
    · have hs := Profile.shape_strictMonoOn (by simpa using hwx) (by simpa using hwn) hgt
      linarith [heq]
  · have hcos' : ¬ 0 < Real.cos (-x) := by simpa [Real.cos_neg] using hcos
    rw [graph_w_zero_of_cos_nonpos g x hcos, graph_w_zero_of_cos_nonpos g (-x) hcos']
private lemma Q_conj (z : ℂ) : Q atoms 1 (conj z) = conj (Q atoms 1 z) := by
  rw [Q_eq, Q_eq]
  rw [← Complex.star_def]
  have hcot : cot (star z / 2) = star (cot (z / 2)) := by
    have harg : star (z / 2) = star z / 2 := by
      change (starRingEnd ℂ) (z / 2) = (starRingEnd ℂ) z / 2
      rw [map_div₀]
      simp only [starRingEnd_apply, star_ofNat]
    calc
      cot (star z / 2) = cot (star (z / 2)) := congrArg cot harg.symm
      _ = star (cot (z / 2)) := cot_conj _
  rw [star_add, hcot]
private lemma graphPoint_reflect (g : Graph atoms 1) (x : ℝ) :
    graphPoint g.w (-x) = -conj (graphPoint g.w x) := by
  apply Complex.ext <;> simp [graphPoint, graph_w_even]
theorem chi_odd (g : Graph atoms 1) (x : ℝ) : g.χ (-x) = -g.χ x := by
  have htrace := g.trace x
  have htrace' := g.trace (-x)
  have hQ : Q atoms 1 (graphPoint g.w (-x)) =
      -conj (Q atoms 1 (graphPoint g.w x)) := by
    rw [graphPoint_reflect, Q_neg, Q_conj]
  have hre := congrArg Complex.re htrace'
  rw [hQ] at hre
  simp only [neg_re, conj_re] at hre
  have hxre := congrArg Complex.re htrace
  have hre' : -(Q atoms 1 (graphPoint g.w x)).re = g.χ (-x) := by simpa using hre
  have hxre' : (Q atoms 1 (graphPoint g.w x)).re = g.χ x := by simpa using hxre
  linarith
theorem chi_pos_endpoint (g : Graph atoms 1) : g.χ (π / 2) = R := by
  have hw : g.w (π / 2) = 0 :=
    graph_w_zero_of_cos_nonpos g _ (by simp)
  have hp : graphPoint g.w (π / 2) = ((π / 2 : ℝ) : ℂ) := by
    simp [graphPoint, hw]
  have hq : Q atoms 1 (graphPoint g.w (π / 2)) = R := by
    rw [hp]
    exact Q_pi_div_two
  have ht := congrArg Complex.re (g.trace (π / 2))
  rw [hq] at ht
  exact ht.symm
theorem chi_neg_endpoint (g : Graph atoms 1) : g.χ (-(π / 2)) = -R := by
  calc
    g.χ (-(π / 2)) = -g.χ (π / 2) := chi_odd g _
    _ = -R := by rw [chi_pos_endpoint]
theorem chi_pi (g : Graph atoms 1) : g.χ π = π := by
  have hw : g.w π = 0 := graph_w_zero_of_cos_nonpos g π (by simp)
  have hp : graphPoint g.w π = (π : ℂ) := by simp [graphPoint, hw]
  have hcot : cot ((π : ℂ) / 2) = 0 := by
    have hcos : cos ((π : ℂ) / 2) = 0 := by
      rw [show (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cos, Real.cos_pi_div_two]
      simp
    have hsin : sin ((π : ℂ) / 2) = 1 := by
      rw [show (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_sin, Real.sin_pi_div_two]
      norm_num
    rw [cot, hcos, hsin]
    simp
  have hq : Q atoms 1 (graphPoint g.w π) = (π : ℂ) := by
    rw [hp, Q_eq, hcot]
    simp
  have ht := congrArg Complex.re (g.trace π)
  rw [hq] at ht
  exact ht.symm
private lemma chi_central_mem_iff (g : Graph atoms 1) (x : ℝ) :
    x ∈ Ioo (-(π / 2)) (π / 2) ↔ g.χ x ∈ Ioo (-R) R := by
  constructor
  · intro hx
    constructor
    · have h := g.χ.strictMono hx.1
      rw [chi_neg_endpoint] at h
      exact h
    · have h := g.χ.strictMono hx.2
      rw [chi_pos_endpoint] at h
      exact h
  · intro hx
    rcases hx with ⟨hlo, hhi⟩
    constructor
    · by_contra h
      have hle : x ≤ -(π / 2) := le_of_not_gt h
      have hm := g.χ.monotone hle
      rw [chi_neg_endpoint] at hm
      linarith
    · by_contra h
      have hle : π / 2 ≤ x := le_of_not_gt h
      have hm := g.χ.monotone hle
      rw [chi_pos_endpoint] at hm
      linarith
private lemma chi_sub_period (g : Graph atoms 1) (x : ℝ) (k : ℤ) :
    g.χ (x - k * (2 * π)) = g.χ x - k * (2 * π) := by
  have hper : Function.Periodic (fun t : ℝ => g.χ t - t) (2 * π) := by
    intro t
    have h := g.translate t
    simpa [period] using congrArg (fun y : ℝ => y - (t + 2 * π)) h
  have h := hper.int_mul (-k) x
  have heq : x + (-k : ℤ) * (2 * π) = x - k * (2 * π) := by
    push_cast
    ring
  rw [heq] at h
  linarith
theorem w_positive_iff_translated_interval (g : Graph atoms 1) (x : ℝ) :
    0 < g.w x ↔ ∃ k : ℤ, g.χ x - k * (2 * π) ∈ Ioo (-R) R := by
  have hactive : 0 < g.w x ↔
      ∃ k : ℤ, x - k * (2 * π) ∈ Ioo (-(π / 2)) (π / 2) :=
    (g.active x).trans (active_iff_translate x)
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := hactive.mp hw
    refine ⟨k, ?_⟩
    have hm := (chi_central_mem_iff g (x - k * (2 * π))).mp hk
    rw [chi_sub_period] at hm
    exact hm
  · rintro ⟨k, hk⟩
    apply hactive.mpr
    refine ⟨k, ?_⟩
    apply (chi_central_mem_iff g (x - k * (2 * π))).mpr
    simpa [chi_sub_period] using hk
private lemma chi_symm_odd (g : Graph atoms 1) (t : ℝ) :
    g.χ.symm (-t) = -g.χ.symm t := by
  apply g.χ.injective
  calc
    g.χ (g.χ.symm (-t)) = -t := g.χ.apply_symm_apply _
    _ = g.χ (-g.χ.symm t) := by rw [chi_odd, g.χ.apply_symm_apply]
theorem X₀_odd (g : Graph atoms 1) (t : ℝ) :
    g.X₀ (-t) = -conj (g.X₀ t) := by
  simp only [Graph.X₀, chi_symm_odd]
  exact graphPoint_reflect g _
private lemma chi_symm_translate (g : Graph atoms 1) (t : ℝ) :
    g.χ.symm (t + 2 * π) = g.χ.symm t + 2 * π := by
  apply g.χ.injective
  have htr := g.translate (g.χ.symm t)
  have htr' : g.χ (g.χ.symm t + 2 * π) =
      g.χ (g.χ.symm t) + 2 * π := by simpa [period] using htr
  rw [g.χ.apply_symm_apply, htr']
  simp
theorem X₀_translate (g : Graph atoms 1) (t : ℝ) :
    g.X₀ (t + 2 * π) = g.X₀ t + (2 * π : ℂ) := by
  calc
    g.X₀ (t + 2 * π) = graphPoint g.w (g.χ.symm t + period 1) := by
      simp [Graph.X₀, chi_symm_translate, period]
    _ = graphPoint g.w (g.χ.symm t) + (period 1 : ℂ) :=
      graphPoint_periodic g.w 1 g.per _
    _ = g.X₀ t + (2 * π : ℂ) := by simp [Graph.X₀, period]
theorem X₀_im_pos_iff (g : Graph atoms 1) (t : ℝ) :
    0 < (g.X₀ t).im ↔ ∃ k : ℤ, t - k * (2 * π) ∈ Ioo (-R) R := by
  have him : (g.X₀ t).im = g.w (g.χ.symm t) := by simp [Graph.X₀, graphPoint]
  rw [him, w_positive_iff_translated_interval]
  simp only [g.χ.apply_symm_apply]
private lemma ψ_formula (g : Graph atoms 1) (t : ℝ) :
    ψ g t = Real.cos (g.χ.symm t) * Real.sinh (g.w (g.χ.symm t)) / Real.exp 1 := by
  simp [ψ, Graph.X₀, graphPoint, Profile.sin_im]
private lemma ψ_pos_iff_X₀_im_pos (g : Graph atoms 1) (t : ℝ) :
    0 < ψ g t ↔ 0 < (g.X₀ t).im := by
  have him : (g.X₀ t).im = g.w (g.χ.symm t) := by simp [Graph.X₀, graphPoint]
  rw [him]
  constructor
  · intro hψ
    by_contra hnot
    have hz : g.w (g.χ.symm t) = 0 := by
      apply le_antisymm (not_lt.mp hnot) (g.nonneg _)
    rw [ψ_formula, hz] at hψ
    norm_num at hψ
  · intro hw
    rw [ψ_formula]
    have hc := (graph_w_pos_iff_cos_pos g (g.χ.symm t)).mp hw
    exact div_pos (mul_pos hc (Real.sinh_pos_iff.mpr hw)) (Real.exp_pos _)
theorem ψ_pos_iff_translated_interval (g : Graph atoms 1) (t : ℝ) :
    0 < ψ g t ↔ ∃ k : ℤ, t - k * (2 * π) ∈ Ioo (-R) R :=
  (ψ_pos_iff_X₀_im_pos g t).trans (X₀_im_pos_iff g t)
theorem ψ_nonneg (g : Graph atoms 1) (t : ℝ) : 0 ≤ ψ g t := by
  by_cases hw : 0 < (g.X₀ t).im
  · exact (ψ_pos_iff_X₀_im_pos g t).mpr hw |>.le
  · have hz : g.w (g.χ.symm t) = 0 := by
      have him : (g.X₀ t).im = g.w (g.χ.symm t) := by simp [Graph.X₀, graphPoint]
      rw [him] at hw
      exact le_antisymm (not_lt.mp hw) (g.nonneg _)
    rw [ψ_formula, hz]
    simp
theorem ψ_even (g : Graph atoms 1) (t : ℝ) : ψ g (-t) = ψ g t := by
  unfold ψ
  rw [X₀_odd]
  simp [Complex.sin_neg, Complex.sin_conj]
theorem ψ_continuous (g : Graph atoms 1) : Continuous (ψ g) := by
  unfold ψ
  exact (Complex.continuous_im.comp
    (Complex.continuous_sin.comp g.X₀_continuous)).div_const (Real.exp 1)
theorem ψ_periodic (g : Graph atoms 1) (t : ℝ) : ψ g (t + 2 * π) = ψ g t := by
  unfold ψ
  rw [X₀_translate, Complex.sin_add_two_pi]
theorem central_arc (g : Graph atoms 1) :
    Arc atoms 1 g.w (-(π / 2)) 0 (π / 2) := by
  refine ⟨by have := Real.pi_pos; linarith, by have := Real.pi_pos; linarith,
    pole_zero, ?_, ?_, ?_, ?_⟩
  · exact graph_w_zero_of_cos_nonpos g _ (by simp)
  · exact graph_w_zero_of_cos_nonpos g _ (by simp)
  · intro x hx
    exact (g.active x).mpr (active_central hx)
  · intro x hx hnot
    by_contra hne
    exact hnot ((regular_central_iff hx).mpr hne)
end Krzyz.Profile
end

-- === MOD 79: Krzyz.AbelData ===
noncomputable section
open Set MeasureTheory Real
open Krzyz.Profile (R)
namespace Krzyz.Abel
public def k (b t : ℝ) : ℝ := (b + 4) / ((t + 4) * Real.sqrt (b - t))
public def kernel (b : ℝ) (z : ℂ) : ℂ :=
  ((b : ℂ) + 4) / ((z + 4) * (((b : ℂ) - z) ^ (1 / 2 : ℂ)))
public def J (s p : ℝ → ℝ) (b : ℝ) : ℝ := ∫ t in R..b, (s t - p t) * k b t
public def F (b : ℝ) : ℝ := ∫ t in π..b, 2 / t * k b t
public def C : ℝ := Real.cosh 1
public def majorant (y : ℝ) : ℝ :=
  C * Real.exp (-y) + (Real.exp 1 - 1 - C) * Real.exp (-2*y)
public def ray (V : ℂ → ℂ) (b x : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), V ((x : ℂ) + y * Complex.I) *
    kernel b ((x : ℂ) + y * Complex.I) * Complex.I
public structure Bounds (V : ℂ → ℂ) : Prop where
  norm : ∀ x y : ℝ, 0 ≤ y → ‖V ((x : ℂ) + y * Complex.I)‖ ≤ majorant y
  re : ∀ y : ℝ, 0 ≤ y → (V ((π : ℂ) + y * Complex.I)).re = 0
  im : ∀ y : ℝ, 0 ≤ y → C * exp (-y) ≤ (V ((π : ℂ) + y * Complex.I)).im
end Krzyz.Abel
end

-- === MOD 80: Krzyz.Radial ===
noncomputable section
open Set Complex
namespace Krzyz.Abel
public def z (q : ℂ) : ℂ := Complex.exp (I * q)
public def w (X : ℂ → ℂ) (q : ℂ) : ℂ := z (X q)
public def V (X : ℂ → ℂ) (q : ℂ) : ℂ :=
  Complex.sin (X q) - I * (Real.exp 1 : ℂ) * Complex.cos q - I
public def v (X : ℂ → ℂ) (q : ℂ) : ℂ := I * V X q
public def radial (q : ℂ) (t : ℝ) : ℂ := q - Real.log t * I
public def T (u : ℝ) : ℝ := u * Real.exp ((1 - u) / (1 + u))
public def U (X : ℂ → ℂ) (r : ℝ) : ℝ :=
  if r = 0 then 0 else ‖w X (radial (Real.pi : ℂ) r)‖
public def quotient (u : ℝ) : ℝ := Real.exp ((u - 1) / (1 + u))
public structure ModelInverse (X : ℂ → ℂ) : Prop where
  primary : Phase.IsPrimary Profile.atoms 1 X
  cont : ContinuousOn X (closure Krzyz.Slit.upper)
  height : ∀ q : ℂ, 0 ≤ q.im → 0 ≤ (X q).im
  value : ∀ q : ℂ, 0 ≤ q.im → Phase.Q Profile.atoms 1 (X q) = q
  regular : ∀ q : ℂ, 0 ≤ q.im → Phase.RegularAt Profile.atoms 1 (X q)
  pi : X (Real.pi : ℂ) = (Real.pi : ℂ)
  arc : ∀ t ∈ Icc (0 : ℝ) Real.pi, (X t).re ∈ Icc 0 Real.pi
end Krzyz.Abel
end

-- === MOD 81: Krzyz.Primitive ===
noncomputable section
open Set MeasureTheory Filter Topology Bornology Asymptotics
namespace Krzyz.Average
variable {l r x : ℝ} {L J : ℝ → ℝ} {C : ℂ → ℂ}
private def datum (L J : ℝ → ℝ) (t : ℝ) : ℂ :=
  (L t : ℂ) - (J t : ℂ) * Complex.I
private lemma weight_ne_zero (hx : x ∈ Ioo l r) : W l r x ≠ 0 :=
  (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))).ne'
private def line_m81 (l r x : ℝ) (L J : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((datum L J t - (L x : ℂ)) / B l r t).im / (t - x)
private lemma line_integral (hx : x ∈ Ioo l r) (ha : AnalyticOnNhd ℂ C Krzyz.Slit.upper)
    (hb : ∃ M : ℝ, ∀ z ∈ Krzyz.Slit.upper, ‖C z‖ ≤ M)
    (hlim : ∀ t : ℝ, Tendsto C (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (datum L J t)))
    (hpt : (fun z => C z - datum L J x) =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖)) :
    Integrable (line_m81 l r x L J) ∧
      (∫ t, line_m81 l r x L J t) = Real.pi * (-J x / W l r x) := by
  let F := fun z : ℂ => (C z - (L x : ℂ)) / B l r z
  let f := fun t : ℝ => (datum L J t - (L x : ℂ)) / B l r t
  have hF : AnalyticOnNhd ℂ F Krzyz.Slit.upper := fun z hz =>
    ((ha z hz).sub analyticAt_const).div (analyticOnNhd_B l r z hz) (B_ne_zero l r hz)
  have hl (t : ℝ) (ht : t ∉ ({l, r} : Finset ℝ)) (_ : t ≠ x) :
      Tendsto F (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (f t)) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact ((hlim t).sub_const _).div (tendsto_B_ofReal l r t) (B_ne_zero_ofReal ht.1 ht.2)
  have he (t : ℝ) (ht : t ∈ ({l, r} : Finset ℝ)) (_ : t ≠ x) :
      ∃ a : ℝ, -1 < a ∧ F =O[𝓝[Krzyz.Slit.upper] (t : ℂ)] (fun z => ‖z - t‖ ^ a) := by
    have hi : (fun z => (B l r z)⁻¹) =O[𝓝 (t : ℂ)] (fun z => ‖z - t‖ ^ (-1 / 2 : ℝ)) := by
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact isBigO_inv_B_left (hx.1.trans hx.2)
      · exact isBigO_inv_B_right (hx.1.trans hx.2)
    refine ⟨-1 / 2, by norm_num, ?_⟩
    have hn := ((hlim t).sub_const (L x : ℂ)).isBigO_one ℝ
    simpa only [F, div_eq_mul_inv, one_mul] using hn.mul (hi.mono nhdsWithin_le_nhds)
  have hd : F =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun z => ‖z‖⁻¹) := by
    obtain ⟨M, hM⟩ := hb
    have hC : C =O[cobounded ℂ ⊓ 𝓟 Krzyz.Slit.upper] (fun _ => (1 : ℝ)) := by
      apply IsBigO.of_bound M
      rw [eventually_inf_principal]
      exact Eventually.of_forall fun z hz => by simpa using hM z hz
    have hn := hC.sub (isBigO_const_one ℝ (L x : ℂ) _)
    simpa only [F, div_eq_mul_inv, one_mul] using
      hn.mul ((isBigO_inv_B l r).mono inf_le_left)
  let q : ℝ := -J x / W l r x
  have hq : datum L J x - (L x : ℂ) = (q : ℂ) * B l r x := by
    rw [B_of_mem_Ioo hx, ← mul_assoc, ← Complex.ofReal_mul,
      show q * W l r x = -J x from div_mul_cancel₀ _ (weight_ne_zero hx)]
    simp [datum]
  have hp : (fun z => F z - (q : ℂ)) =O[𝓝[Krzyz.Slit.upper] (x : ℂ)]
      (fun z => ‖z - x‖ ^ (1 : ℝ)) := by
    have hi := (tendsto_B_ofReal l r x).inv₀ (B_ne_zero_ofReal hx.1.ne' hx.2.ne)
    have hn := hpt.sub ((isBigO_B_sub hx).const_mul_left (q : ℂ))
    apply (hn.mul (hi.isBigO_one ℝ)).congr'
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hnum : C z - datum L J x - (q : ℂ) * (B l r z - B l r x) =
          C z - (L x : ℂ) - (q : ℂ) * B l r z := by
        linear_combination -hq
      rw [hnum, ← div_eq_mul_inv, sub_div, mul_div_cancel_right₀ _ (B_ne_zero l r hz)]
    · exact Eventually.of_forall fun z => by simp only [mul_one, Real.rpow_one]
  exact Slit.boundary_cauchy_point (f := f) hF {l, r} hl he hd zero_lt_one hp
private lemma line_inside (x : ℝ) (L J : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo l r) :
    line_m81 l r x L J t = -((L t - L x) / ((t - x) * W l r t)) := by
  rw [line_m81, B_of_mem_Ioo ht, div_mul_eq_div_div, Complex.div_I, Complex.neg_im,
    Complex.mul_I_im, Complex.div_ofReal_re, neg_div, div_mul_eq_div_div_swap]
  simp [datum]
private lemma line_outside (hx : x ∈ Ioo l r) (L J : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ outside l r) :
    W l r x / Real.pi * line_m81 l r x L J t =
      -(density l r x t * J t) := by
  have hi : (datum L J t - (L x : ℂ)).im = -J t := by
    simp [datum]
  rw [line_m81, B_ofReal (hx.1.trans hx.2).le, traceB, density]
  rcases ht with ht | ht
  · have htx : t < x := lt_trans ht hx.1
    rw [if_pos (show t < l from ht), ← Complex.ofReal_neg, Complex.div_ofReal_im, hi,
      abs_of_pos (sub_pos.mpr htx), ← neg_sub x t]
    simp only [div_eq_mul_inv, mul_inv, inv_neg]
    ring
  · have hxt : x < t := lt_trans hx.2 ht
    rw [if_neg (hx.1.trans hxt).not_gt, if_pos (show r < t from ht),
      Complex.div_ofReal_im, hi, abs_of_neg (sub_neg.mpr hxt), neg_sub]
    simp only [div_eq_mul_inv, mul_inv]
    ring
private lemma split_line (h : Integrable (line_m81 l r x L J))
    (hz : (∫ t, line_m81 l r x L J t) = Real.pi * (-J x / W l r x)) :
    IntegrableOn (fun t => (L t - L x) / ((t - x) * W l r t)) (Ioo l r) ∧
    (∫ t in outside l r, line_m81 l r x L J t) = Real.pi * (-J x / W l r x) +
      (∫ t in Ioo l r, (L t - L x) / ((t - x) * W l r t)) := by
  have he : EqOn (line_m81 l r x L J)
      (fun t => -((L t - L x) / ((t - x) * W l r t))) (Ioo l r) :=
    fun _ ht => line_inside x L J ht
  constructor
  · refine h.integrableOn.neg.congr_fun ?_ measurableSet_Ioo
    intro t ht
    rw [Pi.neg_apply, he ht, neg_neg]
  have ho : (Icc l r)ᶜ = outside l r := by
    ext t
    simp only [outside, mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
  have hs := integral_add_compl (s := Icc l r) measurableSet_Icc h
  rw [ho, integral_Icc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo he,
    integral_neg, hz] at hs
  linarith only [hs]
theorem primitive (hx : x ∈ Ioo l r) (ha : AnalyticOnNhd ℂ C Krzyz.Slit.upper)
    (hb : ∃ M : ℝ, ∀ z ∈ Krzyz.Slit.upper, ‖C z‖ ≤ M)
    (hlim : ∀ t : ℝ, Tendsto C (𝓝[Krzyz.Slit.upper] (t : ℂ))
      (𝓝 ((L t : ℂ) - (J t : ℂ) * Complex.I)))
    (hpt : (fun z => C z - ((L x : ℂ) - (J x : ℂ) * Complex.I))
      =O[𝓝[Krzyz.Slit.upper] (x : ℂ)] (fun z => ‖z - x‖)) :
    IntegrableOn (fun t => (L t - L x) / ((t - x) * W l r t)) (Ioo l r) ∧
    J x - H l r J x = W l r x / Real.pi *
      (∫ t in Ioo l r, (L t - L x) / ((t - x) * W l r t)) := by
  obtain ⟨hi, hz⟩ := line_integral (L := L) (J := J) hx ha hb hlim hpt
  obtain ⟨hi', he⟩ := split_line hi hz
  have ho : EqOn (fun t => density l r x t * J t)
      (fun t => -(W l r x / Real.pi * line_m81 l r x L J t)) (outside l r) := by
    intro t ht
    simp only [line_outside hx L J ht, neg_neg]
  have hm' : MeasurableSet (outside l r) := measurableSet_Iio.union measurableSet_Ioi
  refine ⟨hi', ?_⟩
  rw [H, if_pos hx, setIntegral_congr_fun hm' ho, integral_neg,
    integral_const_mul, he]
  field_simp [weight_ne_zero hx, Real.pi_ne_zero]
  ring
theorem primitive_mass (hx : x ∈ Ioo l r) :
    IntegrableOn (density l r x) (outside l r) ∧
      (∫ t in outside l r, density l r x t) = 1 := by
  have hp := primitive (C := fun _ => -Complex.I) (L := fun _ => 0) (J := fun _ => 1)
    hx (fun _ _ => analyticAt_const) ⟨1, fun _ _ => by simp⟩
    (fun _ => by
      simp only [Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_sub]
      exact tendsto_const_nhds)
    (by
      apply IsBigO.of_bound 0
      exact Eventually.of_forall fun _ => by simp)
  have hm : (∫ t in outside l r, density l r x t) = 1 := by
    have h := hp.2
    simp only [H, if_pos hx, mul_one, sub_self, zero_div, integral_zero,
      mul_zero, sub_eq_zero] at h
    exact h.symm
  refine ⟨?_, hm⟩
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans hm)
end Krzyz.Average
end

-- === MOD 82: Krzyz.ProfilePrimitive ===
noncomputable section
open Set Filter Topology Complex ComplexConjugate Asymptotics MeasureTheory
open scoped Real
namespace Krzyz.Profile
open Krzyz.Phase
open Krzyz.Slit (upper)
open Krzyz.Average (W H)
variable {g : Graph atoms 1} (s : g.SlitData (-(π / 2)) 0 (π / 2) 0)
  {X : ℂ → ℂ} {l r t x : ℝ}
public def L (t : ℝ) : ℝ :=
  ((sin (s.Z t)).re - (sin (g.X₀ t)).re) / Real.exp 1
theorem hasDerivAt_L (t : ℝ) :
    HasDerivAt (L s) (((cos (s.Z t)).re - (cos (g.X₀ t)).re) / Real.exp 1) t := by
  have hz := reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sin_Z₀ s t)
  have hx := reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sin_X₀ g t)
  have h := (hz.sub hx).div_const (Real.exp 1)
  simp only [reCLM_apply, sub_re, sub_sub_sub_cancel_right] at h
  exact h
theorem L_continuous : Continuous (L s) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_L s t).continuousAt
theorem L_zero (ht : t ∈ Icc (-R) R) : L s t = 0 := by
  rw [← slit_χ_left g, ← slit_χ_right g] at ht
  rw [L, s.boundary t ht, sin_conj, conj_re, sub_self, zero_div]
theorem L_right (ht : R < t) :
    L s t = (Real.sin (s.Z t).re - (sin (g.X₀ t)).re) / Real.exp 1 := by
  rw [L, Profile.sin_re, (Z_right s ht).1, Real.cosh_zero, mul_one]
theorem hasDerivAt_L_right (ht : R < t) :
    HasDerivAt (L s) ((Real.cos (s.Z t).re - (cos (g.X₀ t)).re) / Real.exp 1) t := by
  have hd := hasDerivAt_L s t
  rwa [Profile.cos_re, (Z_right s ht).1, Real.cosh_zero, mul_one] at hd
private lemma L_neg_right (ht : R < t) : L s (-t) = -L s t := by
  have he : g.χ.symm (-t) = -g.χ.symm t := by
    apply g.χ.injective
    rw [OrderIso.apply_symm_apply, chi_odd, OrderIso.apply_symm_apply]
  have hx : g.X₀ (-t) = -conj (g.X₀ t) := by
    apply Complex.ext <;> simp [Graph.X₀, he, graphPoint, graph_w_even]
  rw [L, L, Z_neg_right s ht, hx, sin_neg, sin_neg, sin_conj, neg_re, neg_re, conj_re]
  ring
theorem L_odd (t : ℝ) : L s (-t) = -L s t := by
  by_cases hr : R < t
  · exact L_neg_right s hr
  by_cases hl : t < -R
  · simpa only [neg_neg] using (congrArg Neg.neg (L_neg_right s (lt_neg.mp hl))).symm
  rw [L_zero s (t := t) ⟨not_lt.mp hl, not_lt.mp hr⟩,
    L_zero s (t := -t) ⟨neg_le_neg (not_lt.mp hr), neg_le.mp (not_lt.mp hl)⟩, neg_zero]
theorem sin_Z_height (t : ℝ) :
    (sin (s.Z t)).im / Real.exp 1 = -(Ioo (-R) R).indicator (ψ g) t := by
  by_cases ht : t ∈ Ioo (-R) R
  · rw [indicator_of_mem ht]
    rw [← slit_χ_left g, ← slit_χ_right g] at ht
    rw [s.boundary _ (Ioo_subset_Icc_self ht), sin_conj, conj_im, neg_div, ψ]
  have hi := s.im_trace t
  rw [slit_χ_left, slit_χ_right, if_neg ht] at hi
  rw [indicator_of_notMem ht, Profile.sin_im, hi, Real.sinh_zero, mul_zero, zero_div, neg_zero]
private def joint (X : ℂ → ℂ) (z : ℂ) : ℂ :=
  I * cos z + (sin (s.Z z) - sin (X z)) / (Real.exp 1 : ℂ)
private lemma joint_analytic (hX : IsPrimary atoms 1 X) :
    AnalyticOnNhd ℂ (joint s X) Krzyz.Slit.upper :=
  fun z hz => (analyticAt_const.mul Complex.analyticAt_cos).add
    (((sin_Z_analytic s z hz).sub (sin_X_analytic hX z hz)).div_const)
private lemma joint_radial (X : ℂ → ℂ) (z : ℂ) :
    joint s X z = (sin (s.Z z) - Abel.V X z - I) / (Real.exp 1 : ℂ) := by
  have hn : (Real.exp 1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  rw [joint, Abel.V]
  field_simp
  ring
private lemma majorant_bound {y : ℝ} (hy : 0 ≤ y) :
    Abel.majorant y ≤ |Abel.C| + |Real.exp 1 - 1 - Abel.C| := by
  have h (a u : ℝ) (hu : u ≤ 0) : a * Real.exp u ≤ |a| :=
    (mul_le_mul_of_nonneg_right (le_abs_self a) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg a) (Real.exp_le_one_iff.mpr hu))
  exact add_le_add (h _ _ (neg_nonpos.mpr hy)) (h _ _ (by linarith))
private lemma joint_bound (hv : Abel.Bounds (Abel.V X)) :
    ∃ M : ℝ, ∀ z ∈ Krzyz.Slit.upper, ‖joint s X z‖ ≤ M := by
  obtain ⟨B, -, hB⟩ := s.bounded
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    Complex.continuous_sin.continuousOn
  refine ⟨(A + (|Abel.C| + |Real.exp 1 - 1 - Abel.C|) + 1) / ‖(Real.exp 1 : ℂ)‖, ?_⟩
  intro z hz
  have hi : 0 ≤ z.im := (show 0 < z.im from hz).le
  have hsin := hA (s.Z z) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hB z hi)
  have hV := (hv.norm z.re z.im hi).trans (majorant_bound hi)
  rw [re_add_im] at hV
  rw [joint_radial, norm_div]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add hsin hV)) norm_I.le)) (norm_nonneg _)
private lemma joint_trace (t : ℝ) :
    I * cos (t : ℂ) + (sin (s.Z t) - sin (g.X₀ t)) / (Real.exp 1 : ℂ) =
      (L s t : ℂ) - (((ψ g t - Real.cos t) + (Ioo (-R) R).indicator (ψ g) t : ℝ) : ℂ) * I := by
  apply Complex.ext
  · rw [add_re, I_mul_re, cos_ofReal_im, div_ofReal_re, sub_re, sub_re, ofReal_re,
      mul_I_re, ofReal_im, L]
    ring
  · rw [add_im, I_mul_im, cos_ofReal_re, div_ofReal_im, sub_im, sub_im, ofReal_im,
      mul_I_im, ofReal_re, sub_div, sin_Z_height]
    unfold ψ
    ring
private lemma joint_limit (hX : IsPrimary atoms 1 X) (t : ℝ) :
    Tendsto (joint s X) (𝓝[Krzyz.Slit.upper] (t : ℂ))
      (𝓝 ((L s t : ℂ) - (((ψ g t - Real.cos t) +
        (Ioo (-R) R).indicator (ψ g) t : ℝ) : ℂ) * I)) := by
  rw [← joint_trace s]
  exact (((Complex.continuous_cos.tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds).const_mul I).add
    (((sin_Z_limit s t).sub (sin_X_limit g hX t)).div_const _)
private lemma joint_linear (hX : IsPrimary atoms 1 X) (t : ℝ) :
    (fun z => joint s X z - ((L s t : ℂ) - (((ψ g t - Real.cos t) +
      (Ioo (-R) R).indicator (ψ g) t : ℝ) : ℂ) * I))
      =O[𝓝[Krzyz.Slit.upper] (t : ℂ)] (fun z => ‖z - t‖) := by
  rw [← joint_trace s]
  have hc := ((Complex.hasDerivAt_cos (t : ℂ)).isBigO_sub.norm_right.mono
    (nhdsWithin_le_nhds (s := Krzyz.Slit.upper))).const_mul_left I
  have hs := ((sin_Z_linear s t).sub (sin_X_linear g hX t)).const_mul_left
    ((Real.exp 1 : ℂ)⁻¹)
  apply (hc.add hs).congr' _ (EventuallyEq.refl _ _)
  filter_upwards with z
  simp only [joint, Graph.SlitData.Z₀]
  ring
theorem primitive (hX : IsPrimary atoms 1 X) (hv : Abel.Bounds (Abel.V X))
    (hx : x ∈ Ioo l r) :
    IntegrableOn (fun t => (L s t - L s x) / ((t - x) * W l r t)) (Ioo l r) ∧
    (ψ g x - Real.cos x) + (Ioo (-R) R).indicator (ψ g) x -
      H l r (fun y => (ψ g y - Real.cos y) + (Ioo (-R) R).indicator (ψ g) y) x =
      W l r x / π * (∫ t in Ioo l r, (L s t - L s x) / ((t - x) * W l r t)) :=
  Average.primitive (L := L s)
    (J := fun y => (ψ g y - Real.cos y) + (Ioo (-R) R).indicator (ψ g) y)
    hx (joint_analytic s hX) (joint_bound s hv) (joint_limit s hX) (joint_linear s hX x)
end Krzyz.Profile
end

-- === MOD 83: Krzyz.GapEstimates ===
noncomputable section
open Set Real
namespace Krzyz.Gap
variable {x y ξ q : ℝ}
lemma cos_five_fourths_lt : cos (5 / 4) < exp (-1) := by
  have hs : 7 / 12 < sin (5 / 8) := by
    linarith [sin_gt_sub_cube (show (0 : ℝ) < 5 / 8 by norm_num)]
  have hc : cos (5 / 4) < 1 / 3 := by
    rw [show (5 / 4 : ℝ) = 2 * (5 / 8) by norm_num, cos_two_mul_eq_one_sub]
    nlinarith [sq_nonneg (sin (5 / 8) - 7 / 12)]
  rw [exp_neg, ← one_div]
  exact hc.trans (one_div_lt_one_div_of_lt (exp_pos 1) exp_one_lt_three)
theorem cos_lt_of_near_end (hx : x ∈ Icc 0 (π / 2)) (hy : 0 < y)
    (hq : 1 + π / 2 - 3 / 10 ≤ x + y * sin x / sinh y) :
    cos x < exp (-1) := by
  have hs : y * sin x / sinh y ≤ 1 := by
    rw [div_le_one (sinh_pos_iff.mpr hy)]
    exact (mul_le_of_le_one_right hy.le (sin_le_one x)).trans (self_le_sinh_iff.mpr hy.le)
  have hxl : 5 / 4 < x := by linarith [pi_gt_d2]
  have hxr : x ≤ π := by linarith [hx.2, pi_pos]
  exact (cos_lt_cos_of_nonneg_of_le_pi (by norm_num) hxr hxl).trans cos_five_fourths_lt
theorem height_one_margin : 3 / 7 < 1 - exp (-1) * cosh 1 := by
  have he : 8 / 3 < exp 1 := by linarith [exp_one_gt_d9]
  have he' : 7 < exp 1 ^ 2 := by nlinarith
  have he0 := exp_pos 1
  rw [cosh_eq, exp_neg]
  field_simp
  linarith
theorem primary_margin (hy : y ∈ Icc 0 1) (hx : cos x ≤ exp (-1)) :
    3 / 7 < 1 - cos x * cosh y := by
  have hcy : cosh y ≤ cosh 1 := cosh_le_cosh.mpr (by
    rw [abs_of_nonneg hy.1, abs_one]; exact hy.2)
  exact height_one_margin.trans_le
    (sub_le_sub_left (mul_le_mul hx hcy (cosh_pos _).le (exp_pos _).le) _)
theorem root_lt (hξ : ξ ∈ Ioo 0 (π / 2)) (hq : π ≤ q)
    (he : q = ξ + cot (ξ / 2)) : ξ < 9 / 10 := by
  have h0 := hξ.1
  have ht := lt_tan (half_pos h0) (show ξ / 2 < π / 2 by linarith [hξ.2, pi_pos])
  have hcot : cot (ξ / 2) < 2 / ξ := by
    rw [← tan_inv_eq_cot, show 2 / ξ = (ξ / 2)⁻¹ by field_simp]
    exact (inv_lt_inv₀ ((half_pos h0).trans ht) (half_pos h0)).mpr ht
  by_contra! hge
  have hupper : ξ ≤ 20 / 9 := by linarith [hξ.2, pi_lt_four]
  have hb : ξ + 2 / ξ ≤ 9 / 10 + 20 / 9 := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr hupper)]
  linarith [pi_gt_d2]
theorem real_margin (hξ : ξ ∈ Ioo 0 (π / 2)) (hq : π ≤ q)
    (he : q = ξ + cot (ξ / 2)) : 1 - cos ξ < 81 / 200 := by
  have hb := root_lt hξ hq he
  have hs : 0 < sin (ξ / 2) :=
    sin_pos_of_pos_of_lt_pi (half_pos hξ.1) (by linarith [hξ.2, pi_pos])
  have hs' : sin (ξ / 2) < 9 / 20 := by linarith [sin_lt (half_pos hξ.1)]
  have hc := cos_two_mul_eq_one_sub (ξ / 2)
  rw [show 2 * (ξ / 2) = ξ by ring] at hc
  nlinarith
theorem slope_of_margins (hp : 3 / 7 < 1 - cos x * cosh y)
    (hr : 1 - cos ξ < 81 / 200) :
    0 < (1 - cos x * cosh y) / exp 1 - (1 - cos ξ) / exp 1 :=
  sub_pos.mpr (div_lt_div_of_pos_right (by linarith) (exp_pos _))
theorem slope_in_gap {A : ℝ} (ha : 1 / exp 1 ≤ A) (hξ : ξ ∈ Ioo 0 (π / 2)) :
    0 < A - (1 - cos ξ) / exp 1 := by
  have hc := cos_pos_of_mem_Ioo (show ξ ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith [hξ.1, pi_pos], hξ.2⟩)
  exact sub_pos.mpr ((div_lt_div_of_pos_right (sub_lt_self 1 hc) (exp_pos _)).trans_le ha)
end Krzyz.Gap
end

-- === MOD 84: Krzyz.GapProfile ===
noncomputable section
open Set Real
namespace Krzyz.Gap
open Krzyz.Profile (shape R)
variable {x y q ξ : ℝ}
theorem height_lt_one (hx : x ∈ Icc 0 (π / 2)) (hy : 0 < y) (hxy : cos x = shape y)
    (hq : R - 3 / 10 ≤ x + y * sin x / sinh y) : y < 1 := by
  have hc := cos_lt_of_near_end hx hy hq
  have hs : shape 1 = exp (-1) := by rw [shape, div_one, cosh_sub_sinh]
  by_contra! h
  have hh := Profile.shape_strictMonoOn.monotoneOn (show (1 : ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one)
    (show y ∈ Ioi 0 from hy) h
  rw [hs, ← hxy] at hh
  exact hc.not_ge hh
theorem primary_near_end (hx : x ∈ Icc 0 (π / 2)) (hy : 0 < y)
    (hxy : cos x = shape y) (hq : R - 3 / 10 ≤ x + y * sin x / sinh y) :
    3 / 7 < 1 - cos x * cosh y :=
  primary_margin ⟨hy.le, (height_lt_one hx hy hxy hq).le⟩ (cos_lt_of_near_end hx hy hq).le
theorem slope_near_end (hq : q ∈ Icc (2 * π - R) (2 * π - R + 3 / 10))
    (hx : x ∈ Icc 0 (π / 2)) (hy : 0 < y)
    (hxy : cos x = shape y) (hcoord : 2 * π - q = x + y * sin x / sinh y)
    (hξ : ξ ∈ Ioo 0 (π / 2)) (hroot : q = ξ + cot (ξ / 2)) :
    0 < (1 - cos x * cosh y) / exp 1 - (1 - cos ξ) / exp 1 := by
  have hnear : R - 3 / 10 ≤ x + y * sin x / sinh y := by rw [← hcoord]; linarith [hq.2]
  have hπ : π ≤ q := by linarith [hq.1, Profile.R_lt_pi]
  exact slope_of_margins (primary_near_end hx hy hxy hnear) (real_margin hξ hπ hroot)
theorem slope_of_boundary {z : ℂ} (hq : q ∈ Icc (2 * π - R) (2 * π - R + 3 / 10))
    (hx : z.re ∈ Icc 0 (π / 2)) (hy : 0 < z.im)
    (hz : Phase.Q Profile.atoms 1 z = ((2 * π - q : ℝ) : ℂ))
    (hξ : ξ ∈ Ioo 0 (π / 2)) (hroot : q = ξ + cot (ξ / 2)) :
    0 < (1 - (Complex.cos z).re) / exp 1 - (1 - cos ξ) / exp 1 := by
  obtain ⟨hxy, hcoord⟩ := Profile.boundary_coords hy (by rw [hz]; rfl)
  rw [hz, Complex.ofReal_re] at hcoord
  rw [Profile.cos_re]
  exact slope_near_end hq hx hy hxy hcoord hξ hroot
end Krzyz.Gap
end

-- === MOD 85: Krzyz.GapMonotone ===
noncomputable section
open Set Real
namespace Krzyz.Gap
open Krzyz.Profile (R)
variable {L : ℝ → ℝ}
theorem strictMonoOn_of_branches
    (hc : ContinuousOn L (Icc R (2 * π - R + 3 / 10)))
    (hgap : ∀ q ∈ Ioo R (2 * π - R), ∃ A ξ : ℝ, 1 / exp 1 ≤ A ∧
      ξ ∈ Ioo 0 (π / 2) ∧ deriv L q = A - (1 - cos ξ) / exp 1)
    (hnext : ∀ q ∈ Ioo (2 * π - R) (2 * π - R + 3 / 10), ∃ (z : ℂ) (ξ : ℝ),
      z.re ∈ Icc 0 (π / 2) ∧ 0 < z.im ∧ Phase.Q Profile.atoms 1 z = ((2 * π - q : ℝ) : ℂ) ∧
      ξ ∈ Ioo 0 (π / 2) ∧ q = ξ + cot (ξ / 2) ∧
      deriv L q = (1 - (Complex.cos z).re) / exp 1 - (1 - cos ξ) / exp 1) :
    StrictMonoOn L (Icc R (2 * π - R + 3 / 10)) := by
  have ha : R ≤ 2 * π - R := by linarith [Profile.R_lt_pi]
  have hb : 2 * π - R ≤ 2 * π - R + 3 / 10 := by linarith
  have h₁ : StrictMonoOn L (Icc R (2 * π - R)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc_right hb))
    rw [interior_Icc]
    intro q hq
    obtain ⟨_, _, hA, hξ, he⟩ := hgap q hq
    rw [he]
    exact slope_in_gap hA hξ
  have h₂ : StrictMonoOn L (Icc (2 * π - R) (2 * π - R + 3 / 10)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left ha))
    rw [interior_Icc]
    intro q hq
    obtain ⟨_, _, hx, hy, hz, hξ, hroot, he⟩ := hnext q hq
    rw [he]
    exact slope_of_boundary (Ioo_subset_Icc_self hq) hx hy hz hξ hroot
  rw [← Icc_union_Icc_eq_Icc ha hb]
  exact h₁.union h₂ (isGreatest_Icc ha) (isLeast_Icc hb)
theorem monotoneOn_of_flat
    (hflat : ∀ q ∈ Icc (-R) R, L q = 0)
    (hinc : StrictMonoOn L (Icc R (2 * π - R + 3 / 10))) :
    MonotoneOn L (Icc (-R) (2 * π - R + 3 / 10)) := by
  have ha : -R ≤ R := by linarith [Profile.R_pos]
  have hb : R ≤ 2 * π - R + 3 / 10 := by linarith [Profile.R_lt_pi]
  have h₁ : MonotoneOn L (Icc (-R) R) := by
    intro x hx y hy _
    rw [hflat x hx, hflat y hy]
  rw [← Icc_union_Icc_eq_Icc ha hb]
  exact h₁.union_right hinc.monotoneOn (isGreatest_Icc ha) (isLeast_Icc hb)
theorem positive_in_gap {x : ℝ} (hflat : L R = 0)
    (hinc : StrictMonoOn L (Icc R (2 * π - R + 3 / 10))) (hx : x ∈ Ioc R (2 * π - R)) :
    0 < L x := by
  have hb : R ≤ 2 * π - R + 3 / 10 := by linarith [Profile.R_lt_pi]
  rw [← hflat]
  exact hinc ⟨le_rfl, hb⟩ ⟨hx.1.le, by linarith [hx.2]⟩ hx.1
end Krzyz.Gap
end

-- === MOD 86: Krzyz.ProfileMonotone ===
noncomputable section
open Set Real
namespace Krzyz.Profile
open Krzyz.Phase
variable {g : Graph atoms 1} {q : ℝ}
private lemma cos_primary_reflected (g : Graph atoms 1) (q : ℝ) :
    (Complex.cos (g.X₀ (2 * π - q))).re = (Complex.cos (g.X₀ q)).re := by
  rw [show 2 * π - q = -q + 2 * π by ring, X₀_translate, Complex.cos_add_two_pi, X₀_odd,
    Complex.cos_neg, Complex.cos_conj, Complex.conj_re]
private lemma cos_primary_half_gap (g : Graph atoms 1) (hq : q ∈ Icc R π) :
    (Complex.cos (g.X₀ q)).re ≤ 0 := by
  have hleft : π / 2 ≤ g.χ.symm q := by
    apply g.χ.le_iff_le.mp
    rw [chi_pos_endpoint, OrderIso.apply_symm_apply]
    exact hq.1
  have hright : g.χ.symm q ≤ π := by
    apply g.χ.le_iff_le.mp
    rw [chi_pi, OrderIso.apply_symm_apply]
    exact hq.2
  have hc : cos (g.χ.symm q) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le hleft (by linarith [pi_pos])
  have heq : (g.X₀ q).re = g.χ.symm q := by simp [Graph.X₀, graphPoint]
  rw [Profile.cos_re, heq]
  exact mul_nonpos_of_nonpos_of_nonneg hc (cosh_pos _).le
private lemma cos_primary_gap (g : Graph atoms 1) (hq : q ∈ Ioo R (2 * π - R)) :
    (Complex.cos (g.X₀ q)).re ≤ 0 := by
  rcases le_total q π with h | h
  · exact cos_primary_half_gap g ⟨hq.1.le, h⟩
  rw [← cos_primary_reflected g q]
  exact cos_primary_half_gap g ⟨by linarith [hq.2], by linarith⟩
private lemma primary_near_endpoint (g : Graph atoms 1)
    (hq : q ∈ Ioo (2 * π - R) (2 * π - R + 3 / 10)) :
    (g.X₀ (2 * π - q)).re ∈ Icc 0 (π / 2) ∧ 0 < (g.X₀ (2 * π - q)).im := by
  have hu : 2 * π - q < R := by linarith [hq.1]
  have hl : 0 < 2 * π - q := by
    have hr : 3 / 10 < R := by unfold R; linarith [pi_pos]
    linarith [hq.2]
  have hz : g.χ 0 = 0 := by
    have h := chi_odd g 0
    rw [neg_zero] at h
    linarith
  constructor
  · have heq : (g.X₀ (2 * π - q)).re = g.χ.symm (2 * π - q) := by
      simp [Graph.X₀, graphPoint]
    rw [heq]
    constructor
    · apply g.χ.le_iff_le.mp
      rw [hz, OrderIso.apply_symm_apply]
      exact hl.le
    · apply g.χ.le_iff_le.mp
      rw [chi_pos_endpoint, OrderIso.apply_symm_apply]
      exact hu.le
  · apply (X₀_im_pos_iff g _).mpr
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, zero_mul, sub_zero]
    exact ⟨by linarith [R_pos], hu⟩
variable (s : g.SlitData (-(π / 2)) 0 (π / 2) 0)
private lemma derivative_right (hq : R < q) :
    deriv (L s) q = (1 - (Complex.cos (g.X₀ q)).re) / exp 1 -
      (1 - cos (s.Z q).re) / exp 1 := by
  rw [(hasDerivAt_L_right s hq).deriv]
  ring
theorem L_increasing : StrictMonoOn (L s) (Icc R (2 * π - R + 3 / 10)) := by
  apply Gap.strictMonoOn_of_branches (L_continuous s).continuousOn
  · intro q hq
    refine ⟨(1 - (Complex.cos (g.X₀ q)).re) / exp 1, (s.Z q).re, ?_,
      (Z_right s hq.1).2.1, derivative_right s hq.1⟩
    exact div_le_div_of_nonneg_right (by linarith [cos_primary_gap g hq]) (exp_pos _).le
  · intro q hq
    have hr : R < q := by linarith [hq.1, R_lt_pi]
    obtain ⟨hrx, hix⟩ := primary_near_endpoint g hq
    obtain ⟨_, hξ, hroot⟩ := Z_right s hr
    refine ⟨g.X₀ (2 * π - q), (s.Z q).re, hrx, hix, g.X₀_value _, hξ, hroot, ?_⟩
    rw [cos_primary_reflected, derivative_right s hr]
end Krzyz.Profile
end

-- === MOD 87: Krzyz.RayBound ===
noncomputable section
open Set MeasureTheory Real
namespace Krzyz.Abel
private lemma laplace_half {c : ℝ} (hc : 0 < c) :
    (∫ y in Ioi (0 : ℝ), exp (-(c * y)) / √y) = √π / √c := by
  calc
    _ = ∫ y in Ioi (0 : ℝ), y ^ ((1 : ℝ) / 2 - 1) * exp (-(c * y)) := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro y hy
      dsimp only
      rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
        Real.rpow_neg (mem_Ioi.mp hy).le, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm]
    _ = _ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hc, Real.Gamma_one_half_eq,
        ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
      ring
private lemma integrable_laplace_half {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => exp (-(c * y)) / √y) (Ioi 0) := by
  by_contra hn
  have hz := (integral_undef hn).symm.trans (laplace_half hc)
  exact (div_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr hc)).ne hz
private lemma majorant_div_sqrt (y : ℝ) :
    majorant y / √y = C * (exp (-(1 * y)) / √y) +
      (exp 1 - 1 - C) * (exp (-(2 * y)) / √y) := by
  rw [majorant, add_div, mul_div_assoc, mul_div_assoc, one_mul, neg_mul]
theorem integrable_majorant_div_sqrt :
    IntegrableOn (fun y : ℝ => majorant y / √y) (Ioi 0) := by
  simp_rw [majorant_div_sqrt]
  exact ((integrable_laplace_half zero_lt_one).integrable.const_mul C).add
    ((integrable_laplace_half zero_lt_two).integrable.const_mul (exp 1 - 1 - C))
theorem integral_majorant_div_sqrt :
    (∫ y in Ioi (0 : ℝ), majorant y / √y) = √π * (C + (exp 1 - 1 - C) / √2) := by
  simp_rw [majorant_div_sqrt]
  rw [integral_add ((integrable_laplace_half zero_lt_one).integrable.const_mul C)
    ((integrable_laplace_half zero_lt_two).integrable.const_mul (exp 1 - 1 - C)),
    integral_const_mul, integral_const_mul, laplace_half zero_lt_one,
    laplace_half zero_lt_two, Real.sqrt_one]
  ring
private lemma majorant_mass_lt : √π * (C + (exp 1 - 1 - C) / √2) < 2.96 := by
  have hp : √π ≤ 1.773 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, Real.pi_lt_d4.le.trans (by norm_num)⟩
  have ht : (1.414 : ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hc : C ≤ 1.544 := by
    rw [C, cosh_eq]
    linarith only [exp_one_lt_d9, exp_neg_one_lt_d9]
  have hd : exp 1 - 1 - C ≤ 0.176 := by
    rw [C, cosh_eq]
    linarith only [exp_one_lt_d9, exp_neg_one_gt_d9]
  have hdiv : (exp 1 - 1 - C) / √2 ≤ 0.176 / 1.414 :=
    div_le_div₀ (by norm_num) hd (by norm_num) ht
  calc
    _ ≤ √π * (1.544 + 0.176 / 1.414) :=
      mul_le_mul_of_nonneg_left (add_le_add hc hdiv) (Real.sqrt_nonneg _)
    _ ≤ 1.773 * (1.544 + 0.176 / 1.414) :=
      mul_le_mul_of_nonneg_right hp (by norm_num)
    _ < 2.96 := by norm_num
theorem norm_kernel_self_le (b : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ‖kernel b ((b : ℂ) + y * Complex.I)‖ ≤ 1 / √y := by
  have h : ‖(b : ℂ) + 4‖ ≤ ‖(b : ℂ) + y * Complex.I + 4‖ := by
    rw [show (b : ℂ) + 4 = ((b + 4 : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs]
    simpa using Complex.abs_re_le_norm ((b : ℂ) + y * Complex.I + 4)
  have hs : ‖((b : ℂ) - ((b : ℂ) + y * Complex.I)) ^ (1 / 2 : ℂ)‖ = √y := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_real, ← Real.sqrt_eq_rpow, sub_add_cancel_left,
      norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hy]
  rw [kernel, norm_div, norm_mul, hs, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (div_le_one_of_le₀ h (norm_nonneg _)) (Real.sqrt_nonneg _)
theorem norm_ray_self_lt {V : ℂ → ℂ} (hv : Bounds V) (b : ℝ) :
    ‖ray V b b‖ < 2.96 := by
  refine lt_of_le_of_lt (b := ∫ y in Ioi (0 : ℝ), majorant y / √y) ?_
    (integral_majorant_div_sqrt.trans_lt majorant_mass_lt)
  apply norm_integral_le_of_norm_le integrable_majorant_div_sqrt.integrable
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
  have hm := hv.norm b y (mem_Ioi.mp hy).le
  rw [norm_mul, Complex.norm_I, mul_one, norm_mul]
  exact (mul_le_mul hm (norm_kernel_self_le b (mem_Ioi.mp hy).le)
    (norm_nonneg _) ((norm_nonneg _).trans hm)).trans_eq (by rw [← mul_div_assoc, mul_one])
theorem re_ray_self_lt {V : ℂ → ℂ} (hv : Bounds V) (b : ℝ) :
    (ray V b b).re < 2.96 :=
  (Complex.re_le_norm _).trans_lt (norm_ray_self_lt hv b)
end Krzyz.Abel
end

-- === MOD 88: Krzyz.RayDeform ===
noncomputable section
open Set MeasureTheory Filter Topology Asymptotics Complex
open scoped Real
namespace Krzyz.Abel
open Krzyz.Slit (upper)
variable {V : ℂ → ℂ} {b x y : ℝ}
private lemma shift_ne_zero {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + 4 ≠ 0 := by
  rw [← ofReal_ofNat 4, ← ofReal_add]
  exact ofReal_ne_zero.mpr (by positivity)
private lemma kernel_diff {z : ℂ} (hz : z + 4 ≠ 0) (hs : (b : ℂ) - z ∈ slitPlane) :
    DifferentiableAt ℂ (kernel b) z := by
  have hd : DifferentiableAt ℂ (fun w : ℂ => ((b : ℂ) - w) ^ (1 / 2 : ℂ)) z :=
    (differentiableAt_id.const_sub (b : ℂ)).cpow_const hs
  exact (differentiableAt_const _).div ((differentiableAt_id.add_const 4).mul hd)
    (mul_ne_zero hz (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hs))))
private lemma kernel_upper (b : ℝ) : DifferentiableOn ℂ (kernel b) Krzyz.Slit.upper := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply kernel_diff
  · intro he
    exact (show 0 < z.im from hz).ne' (by simpa using congrArg im he)
  · apply mem_slitPlane_iff.mpr
    exact Or.inr (by simpa using (show 0 < z.im from hz).ne')
lemma kernel_ofReal {t : ℝ} (ht : t ≤ b) : kernel b t = k b t := by
  rw [kernel, k, Real.sqrt_eq_rpow, ofReal_div, ofReal_mul,
    ofReal_cpow (sub_nonneg.mpr ht)]
  push_cast
  rfl
private lemma norm_kernel (hb : 0 ≤ b) (z : ℂ) :
    ‖kernel b z‖ = (b + 4) / (‖z + 4‖ * Real.sqrt ‖z - b‖) := by
  rw [kernel, norm_div, norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    norm_cpow_real, ← Real.sqrt_eq_rpow, norm_sub_rev (b : ℂ) z,
    show (b : ℂ) + 4 = ((b + 4 : ℝ) : ℂ) by simp, norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ b + 4)]
theorem norm_kernel_le (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 < y) :
    ‖kernel b ((x : ℂ) + y * I)‖ ≤ (b + 4) / Real.sqrt y := by
  have h₁ : 1 ≤ ‖(x : ℂ) + y * I + 4‖ := by
    apply le_trans _ (re_le_norm _)
    simp
    linarith
  have h₂ : y ≤ ‖(x : ℂ) + y * I - b‖ := by
    simpa using im_le_norm ((x : ℂ) + y * I - b)
  rw [norm_kernel hb]
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hy)
    ((Real.sqrt_le_sqrt h₂).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) h₁))
private def product (V : ℂ → ℂ) (b : ℝ) (z : ℂ) := V z * kernel b z
private lemma product_diff (ha : DiffContOnCl ℂ V Krzyz.Slit.upper) (b : ℝ) :
    DifferentiableOn ℂ (product V b) Krzyz.Slit.upper :=
  ha.differentiableOn.mul (kernel_upper b)
private lemma product_bound (hv : Bounds V) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 < y) :
    ‖product V b ((x : ℂ) + y * I)‖ ≤ majorant y * ((b + 4) / Real.sqrt y) := by
  have he := hv.norm x y hy.le
  rw [product, norm_mul]
  exact mul_le_mul he (norm_kernel_le hb hx hy) (norm_nonneg _) ((norm_nonneg _).trans he)
theorem integrable_ray (ha : DiffContOnCl ℂ V Krzyz.Slit.upper) (hv : Bounds V)
    (hb : 0 ≤ b) (hx : 0 ≤ x) :
    IntegrableOn (fun y : ℝ => V ((x : ℂ) + y * I) * kernel b ((x : ℂ) + y * I) * I)
      (Ioi (0 : ℝ)) := by
  have hc : ContinuousOn (fun y : ℝ => product V b ((x : ℂ) + y * I)) (Ioi 0) := by
    apply (product_diff ha b).continuousOn.comp
      (f := fun y : ℝ => (x : ℂ) + y * I) (by fun_prop)
    intro y hy
    simpa [Krzyz.Slit.upper] using hy
  refine Integrable.mono' (integrable_majorant_div_sqrt.integrable.const_mul (b + 4))
    ((hc.mul continuousOn_const).aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
  rw [norm_mul, norm_I, mul_one]
  exact (product_bound hv hb hx hy).trans_eq (by ring)
private lemma tends_majorant : Tendsto majorant atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id)
  unfold majorant
  simpa only [mul_zero, add_zero] using!
    (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).add (h.const_mul (Real.exp 1 - 1 - C))
private def horizontal (V : ℂ → ℂ) (b Y : ℝ) : ℂ :=
  ∫ t in π..b, product V b (t + Y * I)
private lemma top_limit_m88 (hv : Bounds V) (hb : π ≤ b) :
    Tendsto (horizontal V b) atTop (𝓝 0) := by
  have hb₀ := Real.pi_pos.le.trans hb
  have he : Tendsto (fun Y => majorant Y * (b + 4) * |b - π|) atTop (𝓝 0) := by
    simpa using (tends_majorant.mul_const (b + 4)).mul_const |b - π|
  apply squeeze_zero_norm' _ he
  filter_upwards [eventually_ge_atTop 1] with Y hY
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hb] at hx
  have hx₀ := Real.pi_pos.le.trans hx.1.le
  have hy := zero_lt_one.trans_le hY
  have hm := (norm_nonneg _).trans (hv.norm x Y hy.le)
  exact (product_bound hv hb₀ hx₀ hy).trans (mul_le_mul_of_nonneg_left
    (div_le_self (by positivity) (Real.one_le_sqrt.mpr hY)) hm)
private lemma v_limit (ha : DiffContOnCl ℂ V Krzyz.Slit.upper) (t : ℝ) :
    Tendsto V (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (V t)) := by
  have hm : (t : ℂ) ∈ closure Krzyz.Slit.upper := by
    rw [Krzyz.Slit.upper, closure_setOfPred_lt_im]
    exact le_of_eq (ofReal_im t).symm
  exact ((ha.continuousOn _ hm).mono subset_closure).tendsto
private lemma product_end_m88 (ha : DiffContOnCl ℂ V Krzyz.Slit.upper) (hb : 0 ≤ b) :
    product V b =O[𝓝[Krzyz.Slit.upper] (b : ℂ)] (fun z => ‖z - b‖ ^ (-1 / 2 : ℝ)) := by
  have h : kernel b =O[𝓝 (b : ℂ)] (fun z => ‖z - b‖ ^ (-1 / 2 : ℝ)) := by
    have hc : ContinuousAt (fun z : ℂ => (b + 4) / ‖z + 4‖) b :=
      continuousAt_const.div ((continuousAt_id.add_const 4).norm)
        (norm_ne_zero_iff.mpr (shift_ne_zero hb))
    apply IsBigO.of_norm_left
    apply ((hc.tendsto.isBigO_one ℝ).mul
      (isBigO_refl (fun z : ℂ => ‖z - b‖ ^ (-1 / 2 : ℝ)) _)).congr
    · intro z
      rw [norm_kernel hb, div_mul_eq_div_div, Real.sqrt_eq_rpow, neg_div,
        Real.rpow_neg (norm_nonneg _), ← div_eq_mul_inv]
    · intro z
      rw [one_mul]
  simpa only [one_mul] using!
    ((v_limit ha b).isBigO_one ℝ).mul (h.mono nhdsWithin_le_nhds)
private lemma base_limit (ha : DiffContOnCl ℂ V Krzyz.Slit.upper) (hb : π ≤ b) :
    IntervalIntegrable (fun t : ℝ => V t * (k b t : ℂ)) volume π b ∧
      Tendsto (horizontal V b) (𝓝[>] 0) (𝓝 (∫ t : ℝ in π..b, V t * (k b t : ℂ))) := by
  apply Slit.line_limit_interval (product_diff ha b).continuousOn {b} π b
  · intro t ht hn
    rw [uIcc_of_le hb] at ht
    rw [Finset.mem_singleton] at hn
    have hs : (b : ℂ) - t ∈ slitPlane := by
      apply mem_slitPlane_iff.mpr
      left
      rw [sub_re, ofReal_re, ofReal_re]
      exact sub_pos.mpr (ht.2.lt_of_ne hn)
    have hk := kernel_diff (shift_ne_zero (Real.pi_pos.le.trans ht.1)) hs
    rw [← kernel_ofReal ht.2]
    exact (v_limit ha t).mul hk.continuousAt.continuousWithinAt.tendsto
  · intro t _ hm
    rw [Finset.mem_singleton] at hm
    subst t
    exact ⟨-1 / 2, by norm_num, product_end_m88 ha (Real.pi_pos.le.trans hb)⟩
private def vertical (V : ℂ → ℂ) (b x y : ℝ) : ℂ :=
  product V b ((x : ℂ) + y * I) * I
private lemma rectangle_m88 (ha : DiffContOnCl ℂ V Krzyz.Slit.upper) (b : ℝ) (hy : 0 < y)
    {Y : ℝ} (hY : y ≤ Y) :
    horizontal V b y = horizontal V b Y +
      ((∫ u in y..Y, vertical V b π u) - ∫ u in y..Y, vertical V b b u) := by
  have hc := integral_boundary_rect_eq_zero_of_differentiableOn (product V b)
    (⟨π, y⟩ : ℂ) (⟨b, Y⟩ : ℂ) ((product_diff ha b).mono (by
      intro z hz
      have hi : z.im ∈ uIcc y Y := hz.2
      rw [uIcc_of_le hY] at hi
      exact hy.trans_le hi.1))
  unfold horizontal vertical
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  simp only [smul_eq_mul] at hc
  linear_combination hc
private lemma raised_base (ha : DiffContOnCl ℂ V Krzyz.Slit.upper) (hv : Bounds V)
    (hb : π ≤ b) (hy : 0 < y) :
    horizontal V b y =
      (∫ u in Ioi y, vertical V b π u) - ∫ u in Ioi y, vertical V b b u := by
  have hb₀ := Real.pi_pos.le.trans hb
  have side (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun Y : ℝ => ∫ u in y..Y, vertical V b x u) atTop
        (𝓝 (∫ u in Ioi y, vertical V b x u)) := by
    have hi : IntegrableOn (vertical V b x) (Ioi 0) := integrable_ray ha hv hb₀ hx
    exact intervalIntegral_tendsto_integral_Ioi y
      (hi.mono_set (Ioi_subset_Ioi hy.le)) tendsto_id
  have hh := (top_limit_m88 hv hb).add ((side π Real.pi_pos.le).sub (side b hb₀))
  rw [zero_add] at hh
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hh
  filter_upwards [eventually_ge_atTop y] with Y hY
  exact rectangle_m88 ha b hy hY
theorem complex_ray_deform (ha : DiffContOnCl ℂ V Krzyz.Slit.upper) (hv : Bounds V)
    (hb : π ≤ b) :
    (∫ t : ℝ in π..b, V t * (k b t : ℂ)) = ray V b π - ray V b b := by
  have hb₀ := Real.pi_pos.le.trans hb
  have side (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun y => ∫ u in Ioi y, vertical V b x u) (𝓝[>] 0) (𝓝 (ray V b x)) := by
    have hi : IntegrableOn (vertical V b x) (Ioi 0) := integrable_ray ha hv hb₀ hx
    exact (hi.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self).tendsto
  apply tendsto_nhds_unique_of_eventuallyEq (base_limit ha hb).2
    ((side π Real.pi_pos.le).sub (side b hb₀))
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact raised_base ha hv hb hy
theorem intervalIntegrable_trace_weight (ha : DiffContOnCl ℂ V Krzyz.Slit.upper) {p : ℝ → ℝ}
    (hp : ∀ t : ℝ, (V t).re = p t) (hb : π ≤ b) :
    IntervalIntegrable (fun t => p t * k b t) volume π b := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (base_limit ha hb).1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  simpa [IntegrableOn, RCLike.re_eq_complex_re, hp] using hi.integrable.re
theorem ray_deform {p : ℝ → ℝ} (ha : DiffContOnCl ℂ V Krzyz.Slit.upper) (hv : Bounds V)
    (hp : ∀ t : ℝ, (V t).re = p t) (hb : 7.5 ≤ b) :
    (∫ t in π..b, p t * k b t) = (ray V b π - ray V b b).re := by
  have hπ : π ≤ b := by linarith [Real.pi_lt_four]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ).mp (base_limit ha hπ).1
  rw [← complex_ray_deform ha hv hπ, intervalIntegral.integral_of_le hπ,
    intervalIntegral.integral_of_le hπ]
  simpa [RCLike.re_eq_complex_re, hp] using integral_re hi.integrable
end Krzyz.Abel
end

-- === MOD 89: Krzyz.RayPiKernel ===
noncomputable section
open Set Real
namespace Krzyz.Abel.RayPi
variable {h D y a d s : ℝ}
private lemma angular_bound (hD : h ≤ 4 * D)
    (ha : 0 ≤ a) (hs : 0 < s) (hsq : s ^ 2 = a ^ 2 + d ^ 2)
    (hre : a ^ 2 - d ^ 2 = D) (him : 2 * a * d = y) :
    h * s ≤ h * a + y * d := by
  have hsa : a ≤ s := le_of_sq_le_sq (by nlinarith [sq_nonneg d]) hs.le
  have hbound : h ≤ 2 * a * (s + a) := by
    nlinarith [mul_le_mul_of_nonneg_left hsa ha, sq_nonneg d]
  have hs0 : 0 < s + a := by positivity
  apply (mul_le_mul_iff_left₀ hs0).mp
  calc
    _ = (s + a) * (h * a) + h * d ^ 2 := by rw [← mul_assoc]; nlinarith only [congrArg (h * ·) hsq]
    _ ≤ (s + a) * (h * a) + 2 * a * (s + a) * d ^ 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_right hbound (sq_nonneg d)) _
    _ = _ := by rw [← him]; ring
private lemma root_loss (hD : 0 < D) (hb : 75 ≤ 4 * D ^ 2)
    (hs : 0 < s) (hsq : s ^ 2 = a ^ 2 + d ^ 2)
    (hre : a ^ 2 - d ^ 2 = D) (him : 2 * a * d = y) :
    1 - √D / s ≤ y ^ 2 / 75 := by
  have hr := sqrt_pos.mpr hD
  have hr2 := sq_sqrt hD.le
  have hrs : √D ≤ s := le_of_sq_le_sq (by nlinarith [sq_nonneg d]) hs.le
  have haux : (s - √D) * √D ≤ d ^ 2 := by nlinarith [sq_nonneg (s - √D)]
  have hbound : 75 ≤ 4 * a ^ 2 * D := by
    nlinarith [mul_le_mul_of_nonneg_right (show D ≤ a ^ 2 by nlinarith [sq_nonneg d]) hD.le]
  calc
    _ = (s - √D) / s := by rw [sub_div, div_self hs.ne']
    _ ≤ d ^ 2 / D := by
      apply (div_le_div_iff₀ hs hD).mpr
      calc
        _ = (s - √D) * √D * √D := by rw [mul_assoc, ← pow_two, hr2]
        _ ≤ d ^ 2 * √D := mul_le_mul_of_nonneg_right haux hr.le
        _ ≤ d ^ 2 * s := mul_le_mul_of_nonneg_left hrs (sq_nonneg _)
    _ ≤ _ := by
      apply (div_le_div_iff₀ hD (by norm_num : (0 : ℝ) < 75)).mpr
      rw [← him]
      nlinarith only [mul_le_mul_of_nonneg_right hbound (sq_nonneg d)]
private lemma line_loss (hh : 50 ≤ h ^ 2) (y : ℝ) :
    1 - h ^ 2 / (h ^ 2 + y ^ 2) ≤ y ^ 2 / 50 := by
  have hs : 50 ≤ h ^ 2 + y ^ 2 := by linarith [sq_nonneg y]
  have hp : 0 < h ^ 2 + y ^ 2 := by linarith
  calc
    _ = y ^ 2 / (h ^ 2 + y ^ 2) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hs
private lemma factor_bound (hh : 50 ≤ h ^ 2) (hD : 0 < D) (hb : 75 ≤ 4 * D ^ 2)
    (hs : 0 < s) (hsq : s ^ 2 = a ^ 2 + d ^ 2)
    (hre : a ^ 2 - d ^ 2 = D) (him : 2 * a * d = y) :
    1 - y ^ 2 / 30 ≤ h ^ 2 / (h ^ 2 + y ^ 2) * (√D / s) := by
  have hl : 0 ≤ 1 - h ^ 2 / (h ^ 2 + y ^ 2) :=
    sub_nonneg.mpr ((div_le_one (by linarith [sq_nonneg y])).mpr (by linarith [sq_nonneg y]))
  have hr : 0 ≤ 1 - √D / s :=
    sub_nonneg.mpr ((div_le_one hs).mpr (le_of_sq_le_sq
      (by rw [sq_sqrt hD.le]; nlinarith [sq_nonneg d]) hs.le))
  nlinarith only [line_loss hh y, root_loss hD hb hs hsq hre him, mul_nonneg hl hr]
private lemma cosh_lower : 77 / 50 ≤ C := by
  have he : (2.718 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hi : (0.367 : ℝ) ≤ (exp 1)⁻¹ := by
    rw [← one_div, le_div_iff₀ (exp_pos _)]
    linarith [exp_one_lt_d9]
  rw [C, cosh_eq, exp_neg]
  linarith
private lemma prefactor (hD : 0 < D) (hh : 0 < h) (hb : h ≤ 7.15) :
    23 / 20 ≤ C * (D + h) / (h * √D) := by
  have hd := sqrt_pos.mpr hD
  have hr := sqrt_pos.mpr hh
  have hs : √h ≤ 107 / 40 := (sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hconst : 23 / 20 * √h ≤ 2 * C := by linarith [cosh_lower]
  have hmean : 2 * √h * √D ≤ D + h := by
    nlinarith [sq_nonneg (√h - √D), sq_sqrt hh.le, sq_sqrt hD.le]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 23 / 20 * √h * (√h * √D) := by
      linarith only [congrArg (fun t => t * √D) (sq_sqrt hh.le)]
    _ ≤ 2 * C * (√h * √D) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = C * (2 * √h * √D) := by ring
    _ ≤ C * (D + h) := mul_le_mul_of_nonneg_left hmean (cosh_pos 1).le
private lemma real_bound (hh : 0 < h) (hD : 0 < D) (hwidth : h ≤ 4 * D)
    (hh2 : 50 ≤ h ^ 2) (hD2 : 75 ≤ 4 * D ^ 2) (hhigh : h ≤ 7.15)
    (ha : 0 ≤ a) (hs : 0 < s) (hsq : s ^ 2 = a ^ 2 + d ^ 2)
    (hre : a ^ 2 - d ^ 2 = D) (him : 2 * a * d = y) :
    0 ≤ (D + h) * (h * a + y * d) / ((h ^ 2 + y ^ 2) * s ^ 2) ∧
    23 / 20 * (1 - y ^ 2 / 30) ≤ C * ((D + h) * (h * a + y * d) /
      ((h ^ 2 + y ^ 2) * s ^ 2)) := by
  have hangle := angular_bound hwidth ha hs hsq hre him
  have hn : 0 ≤ h * a + y * d := (mul_pos hh hs).le.trans hangle
  have hr := sqrt_pos.mpr hD
  have hc : 0 < C := cosh_pos 1
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 23 / 20 * (h ^ 2 / (h ^ 2 + y ^ 2) * (√D / s)) :=
      mul_le_mul_of_nonneg_left (factor_bound hh2 hD hD2 hs hsq hre him) (by norm_num)
    _ ≤ C * (D + h) / (h * √D) * (h ^ 2 / (h ^ 2 + y ^ 2) * (√D / s)) :=
      mul_le_mul_of_nonneg_right (prefactor hD hh hhigh) (by positivity)
    _ = C * ((D + h) * (h * s) / ((h ^ 2 + y ^ 2) * s ^ 2)) := by field_simp
    _ ≤ _ := by gcongr
private lemma widths {b : ℝ} (hb : 7.5 ≤ b) :
    0 < π + 4 ∧ 0 < b - π ∧ π + 4 ≤ 4 * (b - π) ∧
    50 ≤ (π + 4) ^ 2 ∧ 75 ≤ 4 * (b - π) ^ 2 ∧ π + 4 ≤ 7.15 := by
  have ha := pi_lt_d2
  have hd : 4.35 ≤ b - π := by linarith
  have hp := pi_gt_d2
  exact ⟨by linarith, by linarith, by linarith, by nlinarith, by nlinarith, by linarith⟩
theorem kernel_lower {b : ℝ} (hb : 7.5 ≤ b) (y : ℝ) :
    0 ≤ (kernel b ((π : ℂ) + y * Complex.I)).re ∧
    23 / 20 * (1 - y ^ 2 / 30) ≤ C * (kernel b ((π : ℂ) + y * Complex.I)).re := by
  let z := ((b : ℂ) - ((π : ℂ) + y * Complex.I)) ^ (1 / 2 : ℂ)
  have hz : z ^ 2 = (b : ℂ) - ((π : ℂ) + y * Complex.I) := by
    unfold z
    rw [← Complex.cpow_mul_nat]
    norm_num
  have ha : 0 ≤ z.re := by
    unfold z
    rw [one_div, Complex.cpow_inv_two_re]
    exact sqrt_nonneg _
  have hre : z.re ^ 2 - (-z.im) ^ 2 = b - π := by
    have h := congrArg Complex.re hz
    simp [pow_two, Complex.mul_re] at h
    linarith
  have him : 2 * z.re * (-z.im) = y := by
    have h := congrArg Complex.im hz
    simp [pow_two, Complex.mul_im] at h
    linarith
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + (-z.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  obtain ⟨hh, hD, hwidth, hh2, hD2, hhigh⟩ := widths hb
  have hs : 0 < ‖z‖ := norm_pos_iff.mpr (by
    intro he
    rw [he] at hre
    simp at hre
    linarith)
  have heq : (kernel b ((π : ℂ) + y * Complex.I)).re =
      (b - π + (π + 4)) * ((π + 4) * z.re + y * (-z.im)) /
        (((π + 4) ^ 2 + y ^ 2) * ‖z‖ ^ 2) := by
    change (((b : ℂ) + 4) / ((((π : ℂ) + y * Complex.I) + 4) * z)).re = _
    rw [Complex.div_re, Complex.normSq_mul, Complex.normSq_eq_norm_sq z,
      Complex.normSq_apply]
    norm_num [Complex.mul_re, Complex.mul_im]
    ring
  rw [heq]
  exact real_bound hh hD hwidth hh2 hD2 hhigh ha hs hsq hre him
end Krzyz.Abel.RayPi
end

-- === MOD 90: Krzyz.RayPi ===
noncomputable section
open Set MeasureTheory Real
namespace Krzyz.Abel
namespace RayPi
public def minorant (y : ℝ) : ℝ := 23 / 20 * (exp (-y) - 1 / 30 * (exp (-y) * y ^ 2))
private lemma second_moment :
    (∫ y : ℝ in Ioi 0, exp (-y) * y ^ 2) = 2 := by
  have h := Gamma_eq_integral (show (0 : ℝ) < (↑(2 : ℕ) : ℝ) + 1 by norm_num)
  rw [Gamma_nat_eq_factorial, add_sub_cancel_right] at h
  simp_rw [rpow_natCast] at h
  norm_num [Nat.factorial] at h
  exact h.symm
lemma minorant_integral :
    IntegrableOn minorant (Ioi 0) ∧ (∫ y in Ioi 0, minorant y) = 161 / 150 := by
  have h₂ : Integrable (fun y : ℝ => exp (-y) * y ^ 2) (volume.restrict (Ioi 0)) := by
    by_contra h
    have he := second_moment
    rw [integral_undef h] at he
    norm_num at he
  have h₁ : Integrable (fun y : ℝ => exp (-y)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_neg_Ioi 0
  refine ⟨(h₁.sub (h₂.const_mul (1 / 30 : ℝ))).const_mul _, ?_⟩
  unfold minorant
  rw [integral_const_mul, integral_sub h₁ (h₂.const_mul (1 / 30 : ℝ)),
    integral_const_mul, integral_exp_neg_Ioi_zero, second_moment]
  norm_num
lemma minorant_le {V : ℂ → ℂ} {b y : ℝ} (hv : Bounds V) (hb : 7.5 ≤ b) (hy : 0 ≤ y) :
    minorant y ≤ -(V ((π : ℂ) + y * Complex.I) * kernel b ((π : ℂ) + y * Complex.I) *
      Complex.I).re := by
  obtain ⟨hk, hbound⟩ := kernel_lower hb y
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, hv.re y hy,
    mul_zero, zero_mul, mul_one, zero_sub, zero_add, neg_neg]
  calc
    _ = exp (-y) * (23 / 20 * (1 - y ^ 2 / 30)) := by unfold minorant; ring
    _ ≤ exp (-y) * (C * (kernel b ((π : ℂ) + y * Complex.I)).re) :=
      mul_le_mul_of_nonneg_left hbound (exp_pos _).le
    _ = C * exp (-y) * (kernel b ((π : ℂ) + y * Complex.I)).re := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hv.im y hy) hk
end RayPi
theorem ray_pi_lower {V : ℂ → ℂ} {b : ℝ} (hv : Bounds V) (hb : 7.5 ≤ b)
    (hi : IntegrableOn (fun y : ℝ => V ((π : ℂ) + y * Complex.I) *
      kernel b ((π : ℂ) + y * Complex.I) * Complex.I) (Ioi (0 : ℝ))) :
    1.07 < -(ray V b π).re := by
  obtain ⟨hm, he⟩ := RayPi.minorant_integral
  unfold ray
  rw [← RCLike.re_eq_complex_re, ← integral_re hi, ← integral_neg]
  exact lt_of_lt_of_le (by rw [he]; norm_num : (1.07 : ℝ) < ∫ y in Ioi 0, RayPi.minorant y)
    (integral_mono_ae hm hi.re.neg ((ae_restrict_mem measurableSet_Ioi).mono
      fun _ hy => RayPi.minorant_le hv hb (le_of_lt hy)))
end Krzyz.Abel
end

-- === MOD 91: Krzyz.RayCombination ===
noncomputable section
open Real MeasureTheory
namespace Krzyz.Abel
variable {V : ℂ → ℂ} {b : ℝ}
theorem ray_pi_lower_of_diff (ha : DiffContOnCl ℂ V Krzyz.Slit.upper) (hv : Bounds V)
    (hb : 7.5 ≤ b) : 1.07 < -(ray V b π).re :=
  ray_pi_lower hv hb (integrable_ray ha hv (by linarith : 0 ≤ b) pi_pos.le)
theorem trace_weight_lt {p : ℝ → ℝ} (ha : DiffContOnCl ℂ V Krzyz.Slit.upper) (hv : Bounds V)
    (hp : ∀ t : ℝ, (V t).re = p t) (hb : 7.5 ≤ b) :
    (∫ t in π..b, p t * k b t) < 1.89 := by
  rw [ray_deform ha hv hp hb, Complex.sub_re]
  have hr := (Complex.abs_re_le_norm (ray V b b)).trans_lt (norm_ray_self_lt hv b)
  linarith [(abs_lt.mp hr).1, ray_pi_lower_of_diff ha hv hb]
end Krzyz.Abel
end

-- === MOD 92: Krzyz.Weighted ===
noncomputable section
open MeasureTheory Set
namespace Krzyz.Weighted
public def tailWeight (x l t : ℝ) : ℝ := (t + 4) / ((t - x) * Real.sqrt (t - l))
theorem integral_pos_of_nonneg_prefix
    {R b : ℝ} (hRb : R < b) {g w : ℝ → ℝ}
    (hg : IntervalIntegrable g volume R b)
    (hprefix : ∀ t ∈ Icc R b, 0 ≤ ∫ s in R..t, g s)
    (htotal : 0 < ∫ s in R..b, g s)
    (hw : AbsolutelyContinuousOnInterval w R b)
    (hw_pos : ∀ t ∈ Icc R b, 0 < w t)
    (hw_deriv : ∀ t ∈ Icc R b, deriv w t ≤ 0) :
    0 < ∫ t in R..b, g t * w t := by
  let G : ℝ → ℝ := fun t ↦ ∫ s in R..t, g s
  have hG : AbsolutelyContinuousOnInterval G R b := by
    simpa [G] using hg.absolutelyContinuousOnInterval_intervalIntegral
      (c := R) (by
        rw [uIcc_of_le hRb.le]
        exact ⟨le_rfl, hRb.le⟩)
  have hG_deriv : ∀ᵐ t ∂volume, t ∈ uIoc R b → deriv G t = g t := by
    filter_upwards [hg.ae_hasDerivAt_integral] with t ht
    intro htI
    have hder : HasDerivAt G (g t) t := by
      simpa [G] using ht (uIoc_subset_uIcc htI) R (by
        rw [uIcc_of_le hRb.le]
        exact ⟨le_rfl, hRb.le⟩)
    exact hder.deriv
  have hparts := hw.integral_mul_deriv_eq_deriv_mul hG
  have hmain :
      (∫ t in R..b, g t * w t) =
        w b * (∫ t in R..b, g t) - ∫ t in R..b, deriv w t * G t := by
    calc
      (∫ t in R..b, g t * w t) = ∫ t in R..b, w t * deriv G t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hG_deriv] with t ht
        intro htI
        rw [ht htI]
        ring
      _ = w b * G b - w R * G R - ∫ t in R..b, deriv w t * G t := hparts
      _ = w b * (∫ t in R..b, g t) - ∫ t in R..b, deriv w t * G t := by
        simp [G, intervalIntegral.integral_same]
  have hweighted_prefix_nonpos :
      (∫ t in R..b, deriv w t * G t) ≤ 0 := by
    have hneg : 0 ≤ ∫ t in R..b, -(deriv w t * G t) := by
      apply intervalIntegral.integral_nonneg hRb.le
      intro t ht
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (hw_deriv t ht) (hprefix t ht))
    exact neg_nonneg.mp (by simpa only [intervalIntegral.integral_neg] using hneg)
  have hendpoint : 0 < w b * (∫ t in R..b, g t) :=
    mul_pos (hw_pos b ⟨hRb.le, le_rfl⟩) htotal
  rw [hmain]
  linarith
lemma tailWeight_deriv_neg {l x t : ℝ} (hlx : l < x) (hx4 : -4 ≤ x) (hxt : x < t) :
    deriv (tailWeight x l) t < 0 := by
  have htl := sub_pos.mpr (hlx.trans hxt)
  have hs := Real.sqrt_pos.mpr htl
  have htx := sub_pos.mpr hxt
  have hd := hasDerivAt_id' t
  have hs' := ((hd.sub_const l).sqrt htl.ne')
  have hn := (hd.add_const 4).fun_div
    ((hd.sub_const x).fun_mul hs') (mul_pos htx hs).ne'
  unfold tailWeight
  rw [hn.deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (mul_pos htx hs))
  have hp : 0 < (t + 4) * ((t - x) * (1 / (2 * Real.sqrt (t - l)))) :=
    mul_pos (by linarith) (mul_pos htx (by positivity))
  have hq : 0 ≤ (x + 4) * Real.sqrt (t - l) := mul_nonneg (by linarith) hs.le
  linarith
theorem tailWeight_integral_pos
    {l x R b : ℝ} (hlx : l < x) (hx4 : -4 ≤ x) (hxR : x < R) (hRb : R < b)
    {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume R b)
    (hprefix : ∀ t ∈ Icc R b, 0 ≤ ∫ s in R..t, g s)
    (htotal : 0 < ∫ s in R..b, g s) :
    0 < ∫ t in R..b, g t * tailWeight x l t := by
  have hxt {t : ℝ} (ht : t ∈ Icc R b) : x < t := hxR.trans_le ht.1
  have htl {t : ℝ} (ht : t ∈ Icc R b) : 0 < t - l := sub_pos.mpr (hlx.trans (hxt ht))
  have hden {t : ℝ} (ht : t ∈ Icc R b) : 0 < (t - x) * Real.sqrt (t - l) :=
    mul_pos (sub_pos.mpr (hxt ht)) (Real.sqrt_pos.mpr (htl ht))
  apply integral_pos_of_nonneg_prefix hRb hg hprefix htotal
  · apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hRb.le]
    unfold tailWeight
    exact (contDiffOn_id.add contDiffOn_const).div
      ((contDiffOn_id.sub contDiffOn_const).mul
        ((contDiffOn_id.sub contDiffOn_const).sqrt fun _ ht => (htl ht).ne'))
      fun _ ht => (hden ht).ne'
  · exact fun t ht => div_pos (by linarith [hxt ht]) (hden ht)
  · exact fun t ht => (tailWeight_deriv_neg hlx hx4 (hxt ht)).le
end Krzyz.Weighted
end

-- === MOD 93: Krzyz.KernelIntegral ===
noncomputable section
open Set MeasureTheory intervalIntegral Real
namespace Krzyz.AbelPrefix
lemma integral_rational_kernel {A C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    (∫ z in (-1 : ℝ)..1,
      2 / (((A + C) / 2) * (1 + z ^ 2) - (A - C) * z)) =
        π / Real.sqrt (A * C) := by
  let m : ℝ := (A + C) / 2
  let q : ℝ := Real.sqrt (A * C) / m
  let h : ℝ := (A - C) / (A + C)
  have hm : 0 < m := by dsimp [m]; linarith
  have hq : 0 < q := div_pos (Real.sqrt_pos.mpr (mul_pos hA hC)) hm
  have hAplusC : A + C ≠ 0 := ne_of_gt (add_pos hA hC)
  have hden : m ^ 2 - ((A - C) / 2) ^ 2 = A * C := by
    dsimp [m]
    ring
  have hcomp : ∀ z : ℝ,
      m * (1 + z ^ 2) - (A - C) * z = m * ((z - h) ^ 2 + q ^ 2) := by
    intro z
    dsimp [m, q, h]
    have hsq : (Real.sqrt (A * C)) ^ 2 = A * C := sq_sqrt (le_of_lt (mul_pos hA hC))
    field_simp
    nlinarith [hden, hsq]
  have hshift := (integral_inv_sq_add_sq (a := (-1 : ℝ) - h) (b := 1 - h) hq.ne')
  have hscale : (∫ z in (-1 : ℝ)..1, 2 / (m * ((z - h)^2 + q^2))) =
      2 / m * (q⁻¹ * (arctan ((1 - h) / q) - arctan ((-1 - h) / q))) := by
    rw [show (fun z : ℝ => 2 / (m * ((z - h)^2 + q^2)) : ℝ → ℝ) =
      (fun z => (2 / m) * ((z - h)^2 + q^2)⁻¹) by funext z; field_simp]
    rw [intervalIntegral.integral_const_mul]
    have htrans : (∫ z in (-1 : ℝ)..1, ((z - h)^2 + q^2)⁻¹) =
        ∫ y in (-1 : ℝ) - h..1 - h, (y ^ 2 + q ^ 2)⁻¹ := by
      exact integral_comp_sub_right (a := (-1 : ℝ)) (b := 1)
        (f := fun y : ℝ => (y ^ 2 + q ^ 2)⁻¹) h
    rw [htrans]
    have hs := congrArg (fun x : ℝ => (2 / m) * x) hshift
    simpa [add_comm] using hs
  have hrat : (∫ z in (-1 : ℝ)..1,
      2 / (m * (1 + z ^ 2) - (A - C) * z)) =
        2 / m * (q⁻¹ * (arctan ((1 - h) / q) - arctan ((-1 - h) / q))) := by
    calc
      (∫ z in (-1 : ℝ)..1, 2 / (m * (1 + z ^ 2) - (A - C) * z)) =
          ∫ z in (-1 : ℝ)..1, 2 / (m * ((z - h) ^ 2 + q ^ 2)) := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards [] with z hz
            rw [hcomp z]
      _ = 2 / m * (q⁻¹ * (arctan ((1 - h) / q) - arctan ((-1 - h) / q))) := hscale
  have hratios : (1 - h) / q = Real.sqrt (C / A) ∧
      (-1 - h) / q = -Real.sqrt (A / C) := by
    have hsqrtAC : Real.sqrt (A * C) = Real.sqrt A * Real.sqrt C :=
      Real.sqrt_mul (le_of_lt hA) C
    constructor
    · dsimp [m, q, h]
      rw [Real.sqrt_div (le_of_lt hC) A, hsqrtAC]
      field_simp [hA.ne', hC.ne', hAplusC]
      nlinarith [sq_sqrt (le_of_lt hA), sq_sqrt (le_of_lt hC)]
    · dsimp [m, q, h]
      rw [Real.sqrt_div (le_of_lt hA) C, hsqrtAC]
      field_simp [hA.ne', hC.ne', hAplusC]
      nlinarith [sq_sqrt (le_of_lt hA), sq_sqrt (le_of_lt hC)]
  have hangle : arctan ((1 - h) / q) - arctan ((-1 - h) / q) = π / 2 := by
    rw [hratios.1, hratios.2, arctan_neg]
    have hroot : Real.sqrt (C / A) = (Real.sqrt (A / C))⁻¹ := by
      rw [Real.sqrt_div (le_of_lt hC) A, Real.sqrt_div (le_of_lt hA) C]
      field_simp [hA.ne', hC.ne']
    rw [hroot, arctan_inv_of_pos (Real.sqrt_pos.mpr (div_pos hA hC))]
    ring
  rw [hrat, hangle]
  dsimp [m, q]
  field_simp
lemma intervalIntegrable_kernel {t d b : ℝ} (htd : t < d) (hdb : d < b) :
    IntervalIntegrable
      (fun u : ℝ => 1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u)))
      volume t d := by
  let r : ℝ := (d - t) / 2
  let c : ℝ := (t + d) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hbt : t < b := lt_trans htd hdb
  have hCheb := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
  have hscale : IntervalIntegrable
      (fun y : ℝ => Real.sqrt (1 - (y / r) ^ 2)⁻¹) volume (-r) r := by
    have := hCheb.comp_mul_left (c := r⁻¹)
    simpa [div_eq_mul_inv, inv_inv, hr.ne', mul_comm] using this
  have hshift : IntervalIntegrable
      (fun u : ℝ => Real.sqrt (1 - ((u - c) / r) ^ 2)⁻¹) volume t d := by
    have := hscale.comp_add_right (-c)
    have hc1 : c - r = t := by dsimp [c, r]; ring
    have hc2 : r + c = d := by dsimp [c, r]; ring
    rw [show t = c - r by rw [hc1], show d = r + c by rw [hc2]]
    simpa [sub_eq_add_neg, add_comm] using this
  have hcont : ContinuousOn (fun u : ℝ => (1 / r) * (b - u)⁻¹) (Set.uIcc t d) := by
    apply ContinuousOn.mul continuousOn_const
    apply (continuousOn_const.sub continuousOn_id).inv₀
    intro u hu
    have hucc : u ∈ Set.Icc t d := by
      simpa [Set.uIcc_of_le htd.le] using hu
    have hud : u ≤ d := hucc.2
    have hbu : 0 < b - u := by linarith
    exact ne_of_gt hbu
  have hmul := hshift.continuousOn_mul hcont
  apply hmul.congr_uIoo
  intro u hu
  have hu' : u ∈ Set.Ioo t d := by
    simpa [Set.uIoo_of_le htd.le] using hu
  have hut : t < u := hu'.1
  have huSub : 0 < u - t := sub_pos.mpr hut
  have hsqrt : Real.sqrt (u - t) * Real.sqrt (d - u) =
      r * Real.sqrt (1 - ((u - c) / r) ^ 2) := by
    have hsqrt_mul : Real.sqrt (u - t) * Real.sqrt (d - u) =
        Real.sqrt ((u - t) * (d - u)) := by
      rw [← Real.sqrt_mul (le_of_lt huSub)]
    have harg : (u - t) * (d - u) = r ^ 2 * (1 - ((u - c) / r) ^ 2) := by
      dsimp [r, c]
      have hdt : d - t ≠ 0 := by linarith
      field_simp [hdt]
      ring
    rw [hsqrt_mul, harg, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs,
      abs_of_pos hr]
  change (1 / r * (b - u)⁻¹ * Real.sqrt (1 - ((u - c) / r) ^ 2)⁻¹) =
    1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))
  conv_rhs => rw [mul_assoc]
  rw [hsqrt]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
lemma integral_arcsine_kernel {m r : ℝ} (hr : 0 < r) (hmr : r < m) :
    (∫ x in (-1 : ℝ)..1, (m - r * x)⁻¹ * Real.sqrt (1 - x ^ 2)⁻¹) =
      ∫ z in (-1 : ℝ)..1, 2 / (m * (1 + z ^ 2) - 2 * r * z) := by
  let φ : ℝ → ℝ := fun z => 2 * z / (1 + z ^ 2)
  let g : ℝ → ℝ := fun x => (m - r * x)⁻¹ * Real.sqrt (1 - x ^ 2)⁻¹
  let q : ℝ → ℝ := fun z => 2 / (m * (1 + z ^ 2) - 2 * r * z)
  have hdenx : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < m - r * x := by
    intro x hx
    have hx1 : x ≤ 1 := hx.2
    nlinarith
  have hdencont0 : ContinuousOn (fun x : ℝ => (m - r * x)⁻¹) (Set.Icc (-1 : ℝ) 1) := by
    apply (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀
    intro x hx
    exact ne_of_gt (hdenx x hx)
  have hdencont : ContinuousOn (fun x : ℝ => (m - r * x)⁻¹) (Set.uIcc (-1 : ℝ) 1) := by
    apply hdencont0.mono
    simp
  have hcheb := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
  have hgint0 : IntervalIntegrable
      (fun x : ℝ => Real.sqrt (1 - x ^ 2)⁻¹ * (m - r * x)⁻¹) volume (-1) 1 := by
    simpa [mul_comm] using hcheb.continuousOn_mul hdencont
  have hgint : IntervalIntegrable g volume (-1) 1 := by
    simpa [g, mul_comm] using hgint0
  have hgcc : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hgint
  have hgcont : ContinuousOn g (Set.Ioo (-1 : ℝ) 1) := by
    have hrootcont : ContinuousOn
        (fun x : ℝ => Real.sqrt (1 - x ^ 2)⁻¹) (Set.Ioo (-1 : ℝ) 1) := by
      have hbase : ContinuousOn (fun x : ℝ => Real.sqrt (1 - x ^ 2))
          (Set.Ioo (-1 : ℝ) 1) := by fun_prop
      have hinv := hbase.inv₀ (by
        intro x hx
        have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        exact (Real.sqrt_pos.mpr this).ne')
      convert hinv using 1
      ext x
      exact Real.sqrt_inv (1 - x ^ 2)
    have hleft : ContinuousOn (fun x : ℝ => (m - r * x)⁻¹) (Set.Ioo (-1 : ℝ) 1) :=
      hdencont0.mono Set.Ioo_subset_Icc_self
    exact hleft.mul hrootcont
  have hphi_cc : ∀ z ∈ Set.Icc (-1 : ℝ) 1, φ z ∈ Set.Icc (-1 : ℝ) 1 := by
    intro z hz
    have hden : 0 < 1 + z ^ 2 := by positivity
    constructor
    · rw [le_div_iff₀ hden]
      nlinarith [sq_nonneg (z + 1)]
    · rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg (z - 1)]
  have hphi_oo : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, φ z ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro z hz
    have hden : 0 < 1 + z ^ 2 := by positivity
    constructor
    · rw [lt_div_iff₀ hden]
      have hzp : 0 < z + 1 := by linarith [hz.1]
      have hsq : 0 < (z + 1) ^ 2 := by positivity
      nlinarith
    · rw [div_lt_iff₀ hden]
      have hzm : z - 1 < 0 := by linarith [hz.2]
      have hsq : 0 < (z - 1) ^ 2 := by nlinarith [sq_nonneg (z - 1)]
      nlinarith
  have hderiv (z : ℝ) : HasDerivAt φ (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) z := by
    have hn : HasDerivAt (fun x : ℝ => 2 * x) 2 z := by
      simpa using (hasDerivAt_id z).const_mul 2
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_id' z).fun_pow 2
    have hd : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * z) z := by
      simpa [add_comm] using hp.const_add 1
    have h := hn.fun_div hd (by positivity)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  have hderiv_nonneg : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ 2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2 := by
    intro z hz
    have : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    positivity
  have hpoint : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      q z = (g ∘ φ) z * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) := by
    intro z hzo
    have hphi : φ z ∈ Set.Ioo (-1 : ℝ) 1 := hphi_oo z hzo
    have harg : 1 - φ z ^ 2 = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 := by
      change 1 - (2 * z / (1 + z ^ 2)) ^ 2 =
        ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2
      have hden : 1 + z ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
    have hfactor : 0 < (1 - z ^ 2) / (1 + z ^ 2) := by
      have hzsq : 0 < 1 - z ^ 2 := by nlinarith [hzo.1, hzo.2]
      positivity
    have hsqrt : Real.sqrt (1 - φ z ^ 2) = (1 - z ^ 2) / (1 + z ^ 2) := by
      rw [harg, Real.sqrt_sq_eq_abs, abs_of_pos hfactor]
    have hsqrt_inv : Real.sqrt ((1 - φ z ^ 2)⁻¹) =
        ((1 - z ^ 2) / (1 + z ^ 2))⁻¹ := by
      rw [Real.sqrt_inv, hsqrt]
    have hnum : 1 - z ^ 2 ≠ 0 := ne_of_gt (by nlinarith [hzo.1, hzo.2])
    have hden : 1 + z ^ 2 ≠ 0 := by positivity
    have hdenφ : m - r * φ z ≠ 0 := ne_of_gt (by
      have hφcc : φ z ∈ Set.Icc (-1 : ℝ) 1 := Set.mem_Icc_of_Ioo hphi
      exact hdenx (φ z) hφcc)
    change q z = (g (φ z)) * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2)
    dsimp only [g]
    rw [hsqrt_inv]
    dsimp [q, φ]
    field_simp [hdenφ, hnum, hden]
  have hcomp_interval : IntervalIntegrable (fun z => (g ∘ φ) z * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2))
      volume (-1) 1 := by
    have hqcont : ContinuousOn q (Set.Icc (-1 : ℝ) 1) := by
      have hDcont : ContinuousOn (fun z : ℝ => m * (1 + z ^ 2) - 2 * r * z)
          (Set.Icc (-1 : ℝ) 1) := by fun_prop
      have hDpos : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
          0 < m * (1 + z ^ 2) - 2 * r * z := by
        intro z hz
        have hmr0 : 0 < m - r := sub_pos.mpr hmr
        nlinarith [sq_nonneg (m * z - r)]
      change ContinuousOn (fun z : ℝ => 2 / (m * (1 + z ^ 2) - 2 * r * z))
        (Set.Icc (-1 : ℝ) 1)
      exact continuousOn_const.div hDcont (fun z hz => ne_of_gt (hDpos z hz))
    have hqint : IntegrableOn q (Set.Icc (-1 : ℝ) 1) volume :=
      hqcont.integrableOn_compact isCompact_Icc
    have hqinterval : IntervalIntegrable q volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hqint
    apply hqinterval.congr_uIoo
    intro z hz
    have hzo : z ∈ Set.Ioo (-1 : ℝ) 1 := by
      simpa [Set.uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hz
    exact hpoint z hzo
  have hcomp_int : IntegrableOn
      (fun z => (g ∘ φ) z * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2))
      (Set.uIcc (-1 : ℝ) 1) volume :=
    (intervalIntegrable_iff' (f := fun z => (g ∘ φ) z *
      (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2)) (a := (-1 : ℝ)) (b := 1)
      (μ := volume)).mp hcomp_interval
  have hderiv_has : ∀ z ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
      HasDerivWithinAt φ (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) (Set.Ioi z) z := by
    intro z hz
    have hz' : z ∈ Set.Ioo (-1 : ℝ) 1 := by simpa using hz
    exact (hderiv z).hasDerivWithinAt
  have hcont_phi : ContinuousOn φ (Set.uIcc (-1 : ℝ) 1) := by
    change ContinuousOn (fun z : ℝ => 2 * z / (1 + z ^ 2)) (Set.uIcc (-1 : ℝ) 1)
    apply (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add (continuousOn_id.pow 2))
    intro z hz
    have hpos : 0 < 1 + z ^ 2 := by positivity
    exact ne_of_gt hpos
  have hg_cont_image : ContinuousOn g (φ '' Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1)) := by
    simpa [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] using
        hgcont.mono (Set.image_subset_iff.mpr hphi_oo)
  have hphi_uicc : ∀ z ∈ Set.uIcc (-1 : ℝ) 1, φ z ∈ Set.Icc (-1 : ℝ) 1 := by
    intro z hz
    have hz' : z ∈ Set.Icc (-1 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hz
    exact hphi_cc z hz'
  have hg_int_image : IntegrableOn g (φ '' Set.uIcc (-1 : ℝ) 1) volume :=
    hgcc.mono_set (Set.image_subset_iff.mpr hphi_uicc)
  have hchange := intervalIntegral.integral_comp_mul_deriv'''
    (a := (-1 : ℝ)) (b := 1) (f := φ)
    (f' := fun z => 2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) (g := g)
    hcont_phi hderiv_has hg_cont_image hg_int_image hcomp_int
  have hphi_endpoints : φ (-1) = -1 ∧ φ 1 = 1 := by
    constructor <;> norm_num [φ]
  rw [hphi_endpoints.1, hphi_endpoints.2] at hchange
  calc
    (∫ x in (-1 : ℝ)..1, g x) = ∫ z in (-1 : ℝ)..1,
        (g ∘ φ) z * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) := hchange.symm
    _ = ∫ z in (-1 : ℝ)..1, q z := by
      apply intervalIntegral.integral_congr_uIoo
      intro z hz
      have hz' : z ∈ Set.Ioo (-1 : ℝ) 1 := by
        simpa [Set.uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hz
      exact (hpoint z hz').symm
lemma integral_arcsine_kernel_eval {m r : ℝ} (hr : 0 < r) (hmr : r < m) :
    (∫ x in (-1 : ℝ)..1, (m - r * x)⁻¹ * Real.sqrt (1 - x ^ 2)⁻¹) =
      π / Real.sqrt ((m + r) * (m - r)) := by
  have hA : 0 < m + r := by linarith
  have hC : 0 < m - r := sub_pos.mpr hmr
  have hrat := integral_rational_kernel hA hC
  have hden (z : ℝ) :
      ((m + r + (m - r)) / 2) * (1 + z ^ 2) - (m + r - (m - r)) * z =
        m * (1 + z ^ 2) - 2 * r * z := by ring
  calc
    (∫ x in (-1 : ℝ)..1, (m - r * x)⁻¹ * Real.sqrt (1 - x ^ 2)⁻¹) =
        ∫ z in (-1 : ℝ)..1, 2 / (m * (1 + z ^ 2) - 2 * r * z) :=
      integral_arcsine_kernel hr hmr
    _ = ∫ z in (-1 : ℝ)..1,
        2 / (((m + r + (m - r)) / 2) * (1 + z ^ 2) - (m + r - (m - r)) * z) := by
      apply intervalIntegral.integral_congr_uIoo
      intro z hz
      change 2 / (m * (1 + z ^ 2) - 2 * r * z) =
        2 / (((m + r + (m - r)) / 2) * (1 + z ^ 2) -
          (m + r - (m - r)) * z)
      rw [← hden z]
    _ = π / Real.sqrt ((m + r) * (m - r)) := by
      exact hrat
end Krzyz.AbelPrefix
end

-- === MOD 94: Krzyz.AbelPrefix ===
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace Krzyz.AbelPrefix
public def transform (p : ℝ → ℝ) (R u : ℝ) : ℝ :=
  ∫ t in R..u, p t / Real.sqrt (u - t)
public def kernel (t d b : ℝ) : ℝ :=
  ∫ u in t..d, 1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))
public def clip (R b t : ℝ) : ℝ := max R (min b t)
public def swapKernel (d b u t : ℝ) : ℝ :=
  1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))
public def swapIntegrand (p : ℝ → ℝ) (R d b u t : ℝ) : ℝ :=
  p (clip R b t) * swapKernel d b u t
lemma swapIntegrand_factor {R d b u t : ℝ} (p : ℝ → ℝ) :
    swapIntegrand p R d b u t =
      (1 / ((b - u) * Real.sqrt (d - u))) *
        (p (clip R b t) / Real.sqrt (u - t)) := by
  simp [swapIntegrand, swapKernel, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
lemma clip_eq {R b t : ℝ} (ht : t ∈ Icc R b) : clip R b t = t := by
  rcases ht with ⟨hRt, htb⟩
  simp [clip, min_eq_right htb, max_eq_right hRt]
lemma continuous_clip (R b : ℝ) : Continuous (clip R b) := by
  change Continuous (fun t => max R (min b t))
  exact continuous_const.max (continuous_const.min continuous_id)
lemma continuous_clipped {R b : ℝ} (hRb : R ≤ b) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Icc R b)) : Continuous (fun t => p (clip R b t)) := by
  have hmap : MapsTo (clip R b) univ (Icc R b) := by
    intro t _
    exact ⟨le_max_left _ _, max_le hRb (min_le_left _ _)⟩
  exact continuousOn_univ.mp (hp.comp (continuous_clip R b).continuousOn hmap)
lemma transform_clip_eq {R u b : ℝ} (hRu : R ≤ u) (hub : u ≤ b)
    (p : ℝ → ℝ) :
    transform (fun t => p (clip R b t)) R u = transform p R u := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc R u := by
    rw [uIcc_of_le hRu] at ht
    exact ht
  have htb : t ∈ Icc R b := ⟨ht'.1, ht'.2.trans hub⟩
  change p (clip R b t) / Real.sqrt (u - t) = p t / Real.sqrt (u - t)
  rw [clip_eq htb]
lemma integral_swapIntegrand_left {R d b u : ℝ} (hRu : R ≤ u) (hud : u ≤ d)
    (hdb : d ≤ b) {p : ℝ → ℝ} :
    (∫ t in R..d, swapIntegrand p R d b u t) =
      (1 / ((b - u) * Real.sqrt (d - u))) * transform p R u := by
  have hub : u ≤ b := le_trans hud hdb
  have hEq : EqOn
      (fun t => p (clip R b t) / Real.sqrt (u - t))
      (indicator {t : ℝ | t ≤ u} (fun t => p (clip R b t) / Real.sqrt (u - t)))
      (uIcc R d) := by
    intro t ht
    by_cases htu : t ≤ u
    · simp [htu]
    · have hs : Real.sqrt (u - t) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (by linarith)
      simp [htu, hs]
  calc
    (∫ t in R..d, swapIntegrand p R d b u t) =
        ∫ t in R..d, (1 / ((b - u) * Real.sqrt (d - u))) *
          (p (clip R b t) / Real.sqrt (u - t)) := by
            apply intervalIntegral.integral_congr
            intro t ht
            exact swapIntegrand_factor p
    _ = (1 / ((b - u) * Real.sqrt (d - u))) *
          (∫ t in R..d, p (clip R b t) / Real.sqrt (u - t)) :=
            by rw [intervalIntegral.integral_const_mul]
    _ = (1 / ((b - u) * Real.sqrt (d - u))) *
          (∫ t in R..u, p (clip R b t) / Real.sqrt (u - t)) := by
            rw [intervalIntegral.integral_congr hEq,
              intervalIntegral.integral_indicator ⟨hRu, hud⟩]
    _ = (1 / ((b - u) * Real.sqrt (d - u))) * transform p R u := by
          change (1 / ((b - u) * Real.sqrt (d - u))) *
            transform (fun t => p (clip R b t)) R u = _
          rw [transform_clip_eq hRu hub p]
lemma intervalIntegrable_swapIntegrand_right {R d b t : ℝ} (hRt : R ≤ t)
    (htd : t < d) (hdb : d < b) {p : ℝ → ℝ} :
    IntervalIntegrable (fun u => swapIntegrand p R d b u t) volume R d := by
  have hzero : EqOn (fun u => swapIntegrand p R d b u t) (fun _ => 0) (uIoc R t) := by
    intro u hu
    have hut : u ≤ t := by
      rw [uIoc_of_le hRt] at hu
      exact hu.2
    have hs : Real.sqrt (u - t) = 0 := Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hut)
    simp [swapIntegrand, swapKernel, hs]
  have hleft : IntervalIntegrable (fun u => swapIntegrand p R d b u t) volume R t := by
    exact (intervalIntegrable_congr hzero).2 (by simp)
  have hright := intervalIntegrable_kernel htd hdb
  have hright' : IntervalIntegrable (fun u => swapIntegrand p R d b u t) volume t d := by
    simpa [swapIntegrand, swapKernel] using hright.const_mul (p (clip R b t))
  exact hleft.trans hright'
lemma integral_swapIntegrand_right {R d b t : ℝ} (hRt : R ≤ t)
    (htd : t < d) (hdb : d < b) {p : ℝ → ℝ} :
    (∫ u in R..d, swapIntegrand p R d b u t) =
      p (clip R b t) * kernel t d b := by
  have hzero : EqOn (fun u => swapIntegrand p R d b u t) (fun _ => 0) (uIoc R t) := by
    intro u hu
    have hut : u ≤ t := by
      rw [uIoc_of_le hRt] at hu
      exact hu.2
    have hs : Real.sqrt (u - t) = 0 := Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hut)
    simp [swapIntegrand, swapKernel, hs]
  have hleft : IntervalIntegrable (fun u => swapIntegrand p R d b u t) volume R t := by
    exact (intervalIntegrable_congr hzero).2 (by simp)
  have hright := intervalIntegrable_kernel htd hdb
  have hright' : IntervalIntegrable (fun u => swapIntegrand p R d b u t) volume t d := by
    simpa [swapIntegrand, swapKernel] using hright.const_mul (p (clip R b t))
  have hsum := intervalIntegral.integral_add_adjacent_intervals hleft hright'
  have hleft_int : (∫ u in R..t, swapIntegrand p R d b u t) = 0 := by
    calc
      (∫ u in R..t, swapIntegrand p R d b u t) = ∫ _u in R..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        have hut : u ≤ t := by
          rw [uIcc_of_le hRt] at hu
          exact hu.2
        have hs : Real.sqrt (u - t) = 0 := Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hut)
        simp [swapIntegrand, swapKernel, hs]
      _ = 0 := by simp
  have hright_int : (∫ u in t..d, swapIntegrand p R d b u t) =
      p (clip R b t) * kernel t d b := by
    calc
      (∫ u in t..d, swapIntegrand p R d b u t) =
          ∫ u in t..d, p (clip R b t) *
            (1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))) := by
              apply intervalIntegral.integral_congr
              intro u hu
              rfl
      _ = p (clip R b t) *
            (∫ u in t..d, 1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))) :=
              by rw [intervalIntegral.integral_const_mul]
      _ = p (clip R b t) * kernel t d b := rfl
  simpa [hleft_int, hright_int] using hsum.symm
lemma norm_swapIntegrand {R d b t u : ℝ} (hud : u ≤ d)
    (hdb : d ≤ b) {p : ℝ → ℝ} :
    ‖swapIntegrand p R d b u t‖ =
      |p (clip R b t)| * swapKernel d b u t := by
  have hden : 0 ≤ (b-u) * Real.sqrt (u-t) * Real.sqrt (d-u) := by
    have hbu : 0 ≤ b-u := by linarith
    exact mul_nonneg (mul_nonneg hbu (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hk : 0 ≤ swapKernel d b u t := by
    change 0 ≤ 1 / ((b-u) * Real.sqrt (u-t) * Real.sqrt (d-u))
    exact div_nonneg (by norm_num) hden
  simp [swapIntegrand, Real.norm_eq_abs, abs_of_nonneg hk]
lemma integral_norm_swapIntegrand_right {R d b t : ℝ} (hRt : R ≤ t)
    (htd : t < d) (hdb : d < b) {p : ℝ → ℝ} :
    (∫ u in R..d, ‖swapIntegrand p R d b u t‖) =
      |p (clip R b t)| * kernel t d b := by
  have hleft : IntervalIntegrable (fun u => ‖swapIntegrand p R d b u t‖) volume R t := by
    have heq : EqOn (fun u => ‖swapIntegrand p R d b u t‖) (fun _ => 0) (uIoc R t) := by
      intro u hu
      have hut : u ≤ t := by
        rw [uIoc_of_le hRt] at hu
        exact hu.2
      have hs : Real.sqrt (u - t) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hut)
      simp [swapIntegrand, swapKernel, hs]
    exact (intervalIntegrable_congr heq).2 (by simp)
  have hright₀ := intervalIntegrable_kernel htd hdb
  have hright : IntervalIntegrable (fun u => ‖swapIntegrand p R d b u t‖) volume t d := by
    have heq : EqOn (fun u => ‖swapIntegrand p R d b u t‖)
        (fun u => |p (clip R b t)| * swapKernel d b u t) (uIoo t d) := by
      intro u hu
      have hu' : u ∈ Ioo t d := by
        simpa [uIoo_of_le htd.le] using hu
      exact norm_swapIntegrand hu'.2.le hdb.le
    exact (intervalIntegrable_congr_uIoo heq).mpr (hright₀.const_mul _)
  have hsum := intervalIntegral.integral_add_adjacent_intervals hleft hright
  have hleft_int : (∫ u in R..t, ‖swapIntegrand p R d b u t‖) = 0 := by
    calc
      (∫ u in R..t, ‖swapIntegrand p R d b u t‖) = ∫ _u in R..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        have hut : u ≤ t := by
          rw [uIcc_of_le hRt] at hu
          exact hu.2
        have hs : Real.sqrt (u - t) = 0 := Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hut)
        simp [swapIntegrand, swapKernel, hs]
      _ = 0 := by simp
  have hright_int : (∫ u in t..d, ‖swapIntegrand p R d b u t‖) =
      |p (clip R b t)| * kernel t d b := by
    calc
      (∫ u in t..d, ‖swapIntegrand p R d b u t‖) =
          ∫ u in t..d, |p (clip R b t)| *
            (1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))) := by
              apply intervalIntegral.integral_congr
              intro u hu
              have hu' : u ∈ Icc t d := by
                rw [uIcc_of_le htd.le] at hu
                exact hu
              exact norm_swapIntegrand hu'.2 hdb.le
      _ = |p (clip R b t)| *
            (∫ u in t..d, 1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))) := by
              rw [intervalIntegral.integral_const_mul]
      _ = |p (clip R b t)| * kernel t d b := rfl
  calc
    (∫ u in R..d, ‖swapIntegrand p R d b u t‖) =
        (∫ u in R..t, ‖swapIntegrand p R d b u t‖) +
          (∫ u in t..d, ‖swapIntegrand p R d b u t‖) := hsum.symm
    _ = 0 + |p (clip R b t)| * kernel t d b := by rw [hleft_int, hright_int]
    _ = |p (clip R b t)| * kernel t d b := by ring
lemma intervalIntegrable_inv_sqrt_sub {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (b - t)) volume a b := by
  have hp : IntervalIntegrable (fun x : ℝ => x ^ (-1 / 2 : ℝ)) volume 0 (b - a) := by
    apply intervalIntegral.intervalIntegrable_rpow'
    norm_num
  have hc := hp.comp_sub_left b
  have hEq : EqOn (fun t : ℝ => 1 / Real.sqrt (b - t))
      (fun t => (b - t) ^ (-1 / 2 : ℝ)) (uIoc a b) := by
    intro t ht
    rw [uIoc_of_le hab] at ht
    have hbt : 0 ≤ b - t := sub_nonneg.mpr ht.2
    change 1 / Real.sqrt (b - t) = (b - t) ^ (-1 / 2 : ℝ)
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, one_mul]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hbt (1 / 2 : ℝ)]
  have hc' : IntervalIntegrable (fun x => (b - x) ^ (-1 / 2 : ℝ)) volume a b := by
    convert hc.symm using 1 <;> ring
  exact (intervalIntegrable_congr hEq).mpr hc'
lemma intervalIntegrable_div_sqrt_sub {R b : ℝ} (hRb : R ≤ b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b)) :
    IntervalIntegrable (fun t => p t / Real.sqrt (b - t)) volume R b := by
  have hq := intervalIntegrable_inv_sqrt_sub hRb
  have hp' : ContinuousOn p (uIcc R b) := by
    simpa [uIcc_of_le hRb] using hp
  have hmul : IntervalIntegrable (fun t => (1 / Real.sqrt (b - t)) * p t) volume R b :=
    hq.mul_continuousOn hp'
  simpa [div_eq_mul_inv, mul_comm] using hmul
lemma integral_kernel {t d b : ℝ} (htd : t < d) (hdb : d < b) :
    kernel t d b = Real.pi / Real.sqrt ((b-t) * (b-d)) := by
  let r : ℝ := (d-t)/2
  let c : ℝ := (t+d)/2
  let m : ℝ := b-c
  let f : ℝ → ℝ := fun x => c + r*x
  let g : ℝ → ℝ := fun u => 1 / ((b-u) * Real.sqrt (u-t) * Real.sqrt (d-u))
  let gn : ℝ → ℝ := fun x => (m-r*x)⁻¹ * Real.sqrt (1-x^2)⁻¹
  have hr : 0 < r := by dsimp [r]; linarith
  have hmr : r < m := by dsimp [r, m, c]; linarith
  have hf_cont : ContinuousOn f (uIcc (-1:ℝ) 1) := by
    change ContinuousOn (fun x : ℝ => c + r*x) (uIcc (-1:ℝ) 1)
    fun_prop
  have hf_deriv : ∀ x ∈ Ioo (-1:ℝ) 1,
      HasDerivWithinAt f r (Ioi x) x := by
    intro x hx
    have h : HasDerivAt f r x := by
      change HasDerivAt (fun y => c + r*y) r x
      exact (((hasDerivAt_id' x).const_mul r).const_add c).congr_deriv (by ring)
    exact h.hasDerivWithinAt
  have hden_pos : ∀ x ∈ Icc (-1:ℝ) 1, 0 < m-r*x := by
    intro x hx
    have hxm : x ≤ 1 := hx.2
    have hrx : r*x ≤ r*1 := mul_le_mul_of_nonneg_left hxm hr.le
    nlinarith [hmr]
  have hden_cont : ContinuousOn (fun x : ℝ => (m-r*x)⁻¹) (Icc (-1:ℝ) 1) := by
    apply (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀
    intro x hx
    exact ne_of_gt (hden_pos x hx)
  have hcheb := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
  have hnormInt : IntervalIntegrable gn volume (-1) 1 := by
    have hden_cont' : ContinuousOn (fun x : ℝ => (m-r*x)⁻¹) (uIcc (-1:ℝ) 1) := by
      simpa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hden_cont
    have htmp : IntervalIntegrable
        (fun x : ℝ => Real.sqrt (1-x^2)⁻¹ * (m-r*x)⁻¹) volume (-1) 1 :=
      hcheb.mul_continuousOn hden_cont'
    simpa [gn, mul_comm] using htmp
  have hnormOn : IntegrableOn gn (Icc (-1:ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hnormInt
  have hgenInt : IntervalIntegrable g volume t d := intervalIntegrable_kernel htd hdb
  have hgenOn : IntegrableOn g (Icc t d) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htd.le).mp hgenInt
  have himage : f '' Icc (-1:ℝ) 1 = Icc t d := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      constructor <;> dsimp [f,c,r] <;> nlinarith [hx.1,hx.2]
    · intro hu
      refine ⟨(u-c)/r, ?_, ?_⟩
      · constructor
        · rw [le_div_iff₀ hr]
          dsimp [c,r]
          nlinarith [hu.1, htd]
        · rw [div_le_iff₀ hr]
          dsimp [c,r]
          nlinarith [hu.2, htd]
      · dsimp [f]
        field_simp
        ring
  have hgenOn' : IntegrableOn g (f '' Icc (-1:ℝ) 1) volume := by
    rwa [himage]
  have hgen_cont : ContinuousOn g (f '' Ioo (-1:ℝ) 1) := by
    have himage_open : f '' Ioo (-1:ℝ) 1 ⊆ Ioo t d := by
      rintro u ⟨x, hx, rfl⟩
      constructor <;> dsimp [f,c,r] <;> nlinarith [hx.1,hx.2]
    have hgcont : ContinuousOn g (Ioo t d) := by
      have hsqrt1 : ContinuousOn (fun u : ℝ => Real.sqrt (u-t)) (Ioo t d) := by
        have harg : ContinuousOn (fun u : ℝ => u-t) (Ioo t d) := by fun_prop
        exact harg.sqrt
      have hsqrt2 : ContinuousOn (fun u : ℝ => Real.sqrt (d-u)) (Ioo t d) := by
        have harg : ContinuousOn (fun u : ℝ => d-u) (Ioo t d) := by fun_prop
        exact harg.sqrt
      have hbu : ContinuousOn (fun u : ℝ => b-u) (Ioo t d) := by fun_prop
      have hdenom : ContinuousOn
          (fun u => (b-u) * (Real.sqrt (u-t) * Real.sqrt (d-u))) (Ioo t d) :=
        hbu.mul (hsqrt1.mul hsqrt2)
      have hginv : ContinuousOn
          (fun u => 1 / ((b-u) * (Real.sqrt (u-t) * Real.sqrt (d-u)))) (Ioo t d) := by
        apply continuousOn_const.div hdenom
        intro u hu
        apply ne_of_gt
        have : 0 < b-u := by linarith [hu.2]
        exact mul_pos this (mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hu.1))
          (Real.sqrt_pos.mpr (sub_pos.mpr hu.2)))
      have heq : (fun u => 1 / ((b-u) * (Real.sqrt (u-t) * Real.sqrt (d-u)))) = g := by
        funext u
        simp only [g]
        congr 1
        ring
      rw [← heq]
      exact hginv
    exact hgcont.mono himage_open
  have hcomp : ∀ x ∈ Icc (-1:ℝ) 1,
      (g ∘ f) x * r = gn x := by
    intro x hx
    by_cases hx1 : x = -1 ∨ x = 1
    · rcases hx1 with hxm | hxp
      · subst x
        have hfr : f (-1) = t := by dsimp [f,c,r]; ring
        change (1 / ((b-f (-1)) * Real.sqrt (f (-1)-t) * Real.sqrt (d-f (-1)))) * r = _
        rw [hfr]
        norm_num [gn, f, c, r, m, Real.sqrt_zero]
      · subst x
        have hfr : f 1 = d := by dsimp [f,c,r]; ring
        change (1 / ((b-f 1) * Real.sqrt (f 1-t) * Real.sqrt (d-f 1))) * r = _
        rw [hfr]
        norm_num [gn, f, c, r, m, Real.sqrt_zero]
    · have hxoo : x ∈ Ioo (-1:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (by
        intro heq; exact hx1 (Or.inl heq.symm)), lt_of_le_of_ne hx.2 (by
        intro heq; exact hx1 (Or.inr heq))⟩
      have harg : (f x-t)*(d-f x) = r^2*(1-x^2) := by
        dsimp [f,c,r]
        ring
      have hfx : t < f x := by
        dsimp [f,c,r]
        nlinarith [hr, hxoo.1]
      have hroot : Real.sqrt (f x-t) * Real.sqrt (d-f x) = r * Real.sqrt (1-x^2) := by
        have hleft : Real.sqrt (f x-t) * Real.sqrt (d-f x) =
            Real.sqrt ((f x-t)*(d-f x)) := by
          rw [← Real.sqrt_mul (le_of_lt (sub_pos.mpr hfx))]
        rw [hleft,harg,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq_eq_abs,abs_of_pos hr]
      have hbu : b-f x = m-r*x := by dsimp [f,m,c,r]; ring
      change (1 / ((b - f x) * Real.sqrt (f x - t) * Real.sqrt (d - f x))) * r =
        (m-r*x)⁻¹ * Real.sqrt (1-x^2)⁻¹
      have hdenprod : (m-r*x) * Real.sqrt (f x-t) * Real.sqrt (d-f x) =
          (m-r*x) * (r * Real.sqrt (1-x^2)) := by
        calc
          (m-r*x) * Real.sqrt (f x-t) * Real.sqrt (d-f x) =
              (m-r*x) * (Real.sqrt (f x-t) * Real.sqrt (d-f x)) := by ring
          _ = (m-r*x) * (r * Real.sqrt (1-x^2)) := by rw [hroot]
      rw [hbu, hdenprod]
      have hrroot : Real.sqrt (1-x^2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by nlinarith [hxoo.1,hxoo.2])).ne'
      have hrne : r ≠ 0 := hr.ne'
      rw [Real.sqrt_inv]
      field_simp [hrne,hrroot]
  have hcomp_int : IntegrableOn (fun x => (g ∘ f) x * r) (Icc (-1:ℝ) 1) volume := by
    have heq : (fun x => (g ∘ f) x * r) =ᵐ[volume.restrict (Icc (-1:ℝ) 1)] gn := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hcomp x hx
    exact (integrableOn_congr_fun_ae heq).2 hnormOn
  have hcomp_int' : IntegrableOn (fun x => (g ∘ f) x * r) (uIcc (-1:ℝ) 1) volume := by
    simpa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hcomp_int
  have hgenOn'' : IntegrableOn g (f '' uIcc (-1:ℝ) 1) volume := by
    simpa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hgenOn'
  have hgen_cont' : ContinuousOn g
      (f '' Ioo (min (-1:ℝ) 1) (max (-1:ℝ) 1)) := by
    simpa using hgen_cont
  have hf_deriv' : ∀ x ∈ Ioo (min (-1:ℝ) 1) (max (-1:ℝ) 1),
      HasDerivWithinAt f r (Ioi x) x := by simpa using hf_deriv
  have hsub := intervalIntegral.integral_comp_mul_deriv''' hf_cont hf_deriv' hgen_cont'
      hgenOn'' hcomp_int'
  have hend : f (-1) = t ∧ f 1 = d := by
    constructor <;> dsimp [f,c,r] <;> ring
  calc
    kernel t d b = ∫ u in t..d, g u := rfl
    _ = ∫ x in (-1:ℝ)..1, (g ∘ f) x * r := by
      simpa [hend.1, hend.2] using hsub.symm
    _ = ∫ x in (-1:ℝ)..1, gn x := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro x hx
      have hx' : x ∈ Ioo (-1:ℝ) 1 := hx
      exact hcomp x (Set.mem_Icc_of_Ioo hx')
    _ = Real.pi / Real.sqrt ((m+r)*(m-r)) := integral_arcsine_kernel_eval hr hmr
    _ = Real.pi / Real.sqrt ((b-t)*(b-d)) := by
      have hp1 : m+r = b-t := by dsimp [m,c,r]; ring
      have hp2 : m-r = b-d := by dsimp [m,c,r]; ring
      rw [hp1,hp2]
lemma kernel_eq {t d b : ℝ} (htd : t < d) (hdb : d < b) :
    kernel t d b = Real.pi / (Real.sqrt (b-t) * Real.sqrt (b-d)) := by
  rw [integral_kernel htd hdb,
    Real.sqrt_mul (le_of_lt (sub_pos.mpr (lt_trans htd hdb)))]
lemma intervalIntegrable_transform {R u b : ℝ} (hRu : R ≤ u) (hub : u ≤ b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b)) :
    IntervalIntegrable (fun t => p t / Real.sqrt (u - t)) volume R u := by
  apply intervalIntegrable_div_sqrt_sub hRu
  exact hp.mono (Icc_subset_Icc le_rfl hub)
lemma integral_restrict_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x, f x ∂volume.restrict (uIoc a b)) = ∫ x in a..b, f x := by
  rw [uIoc_of_le hab]
  rw [← intervalIntegral.integral_of_le hab]
lemma integrable_swap_rectangle {R d b : ℝ} (hRd : R < d) (hdb : d < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hkernel : ∀ t ∈ Ioo R d,
      kernel t d b = Real.pi / (Real.sqrt (b - t) * Real.sqrt (b - d))) :
    Integrable (Function.uncurry (swapIntegrand p R d b))
      ((volume.restrict (uIoc R d)).prod (volume.restrict (uIoc R d))) := by
  let q : ℝ → ℝ := fun t => p (clip R b t)
  let μ : Measure ℝ := volume.restrict (uIoc R d)
  let ν : Measure ℝ := volume.restrict (uIoc R d)
  have hq : Continuous q := by
    simpa [q] using continuous_clipped (R := R) (b := b) (le_trans hRd.le hdb.le) hp
  have hFmeas : Measurable (Function.uncurry (swapIntegrand p R d b)) := by
    have hqmeas : Measurable q := hq.measurable
    have hkmeas : Measurable (fun z : ℝ × ℝ => swapKernel d b z.1 z.2) := by
      fun_prop [swapKernel]
    change Measurable (fun z : ℝ × ℝ => swapIntegrand p R d b z.1 z.2)
    have hqpair : Measurable (fun z : ℝ × ℝ => q z.2) := hqmeas.comp measurable_snd
    change Measurable ((fun z : ℝ × ℝ => q z.2) *
      (fun z : ℝ × ℝ => swapKernel d b z.1 z.2))
    simpa [swapIntegrand, q] using hqpair.mul hkmeas
  have hsec : ∀ t ∈ Ioc R d,
      IntervalIntegrable (fun u => swapIntegrand p R d b u t) volume R d := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with htd | htd
    · exact intervalIntegrable_swapIntegrand_right (le_of_lt ht.1) htd hdb
    · subst t
      have hzero : EqOn (fun u => swapIntegrand p R d b u d) (fun _ => 0) (uIoc R d) := by
        intro u hu
        have hud : u ≤ d := by
          rw [uIoc_of_le hRd.le] at hu
          exact hu.2
        have hs : Real.sqrt (u - d) = 0 :=
          Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hud)
        simp [swapIntegrand, swapKernel, hs]
      exact (intervalIntegrable_congr hzero).2 (by simp)
  have hNormInt : IntervalIntegrable
      (fun t => ∫ u, ‖swapIntegrand p R d b u t‖ ∂μ) volume R d := by
    have hbaseC : ContinuousOn (fun t => |q t| / Real.sqrt (b - t)) (Icc R d) := by
      have hn : ContinuousOn (fun t => |q t|) (Icc R d) :=
        (continuous_abs.comp hq).continuousOn
      have hd : ContinuousOn (fun t => Real.sqrt (b - t)) (Icc R d) :=
        (Real.continuous_sqrt.comp (by fun_prop : Continuous fun t : ℝ => b - t)).continuousOn
      apply hn.div hd
      intro t ht
      exact (Real.sqrt_pos.mpr (sub_pos.mpr (by linarith [ht.2]))).ne'
    have hbase : IntervalIntegrable (fun t => |q t| / Real.sqrt (b - t)) volume R d :=
      hbaseC.intervalIntegrable_of_Icc hRd.le
    let c : ℝ := Real.pi / Real.sqrt (b - d)
    have hscaled : IntervalIntegrable (fun t => c * (|q t| / Real.sqrt (b - t))) volume R d :=
      hbase.const_mul c
    have hEq : (fun t => ∫ u, ‖swapIntegrand p R d b u t‖ ∂μ) =ᵐ[volume.restrict (uIoc R d)]
        (fun t => c * (|q t| / Real.sqrt (b - t))) := by
      rw [uIoc_of_le hRd.le]
      refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with t ht
      have hRt : R ≤ t := le_of_lt ht.1
      have htd : t < d := ht.2
      have hqt : q t = p t := by
        dsimp [q]
        rw [clip_eq ⟨hRt, le_trans (le_of_lt htd) hdb.le⟩]
      calc
        (∫ u, ‖swapIntegrand p R d b u t‖ ∂μ) =
            ∫ u in R..d, ‖swapIntegrand p R d b u t‖ := by
              rw [integral_restrict_interval hRd.le]
        _ = |p (clip R b t)| * kernel t d b :=
              integral_norm_swapIntegrand_right hRt htd hdb
        _ = c * (|q t| / Real.sqrt (b - t)) := by
              rw [hkernel t ht]
              rw [clip_eq ⟨hRt, le_trans (le_of_lt htd) hdb.le⟩]
              have hbt : 0 < b - t := by linarith
              have hbd : 0 < b - d := by linarith
              have hsbt : Real.sqrt (b - t) ≠ 0 := (Real.sqrt_pos.mpr hbt).ne'
              have hsbd : Real.sqrt (b - d) ≠ 0 := (Real.sqrt_pos.mpr hbd).ne'
              dsimp [c]
              rw [hqt]
              field_simp [hsbt, hsbd]
    exact (intervalIntegrable_congr_ae hEq).mpr hscaled
  have hFprod : Integrable (Function.uncurry (swapIntegrand p R d b)) (μ.prod ν) := by
    apply (integrable_prod_iff' (hFmeas.aestronglyMeasurable)).2
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      have ht' : t ∈ Ioc R d := by simpa [uIoc_of_le hRd.le] using ht
      have htInt := hsec t ht'
      have htOn := (intervalIntegrable_iff_integrableOn_Ioc_of_le hRd.le).mp htInt
      change Integrable (fun u => swapIntegrand p R d b u t)
        (volume.restrict (uIoc R d))
      rw [uIoc_of_le hRd.le]
      exact htOn
    · change IntegrableOn
        (fun t => ∫ u, ‖swapIntegrand p R d b u t‖ ∂μ) (uIoc R d) volume
      rw [uIoc_of_le hRd.le]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hRd.le).mp hNormInt
  exact hFprod
lemma abel_fubini_identity {R d b : ℝ} (hRd : R < d) (hdb : d < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hkernel : ∀ t ∈ Ioo R d,
      kernel t d b = Real.pi / (Real.sqrt (b - t) * Real.sqrt (b - d))) :
    (∫ u in R..d, transform p R u / ((b - u) * Real.sqrt (d - u))) =
      (Real.pi / Real.sqrt (b - d)) *
        (∫ t in R..d, p t / Real.sqrt (b - t)) := by
  let F : ℝ → ℝ → ℝ := fun u t => swapIntegrand p R d b u t
  let μ : Measure ℝ := volume.restrict (uIoc R d)
  let ν : Measure ℝ := volume.restrict (uIoc R d)
  have hF := integrable_swap_rectangle hRd hdb hp hkernel
  have hF_on : IntegrableOn (Function.uncurry F) (uIoc R d ×ˢ uIoc R d)
      (volume.prod volume) := by
    change Integrable (Function.uncurry F)
      ((volume.prod volume).restrict (uIoc R d ×ˢ uIoc R d))
    rw [← Measure.prod_restrict]
    exact hF
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap (F := F) hF_on
  have hleftEq : EqOn (fun u => ∫ t in R..d, F u t)
      (fun u => transform p R u / ((b - u) * Real.sqrt (d - u))) (Ioo R d) := by
    intro u hu
    have hsec := integral_swapIntegrand_left (le_of_lt hu.1) (le_of_lt hu.2) hdb.le (p := p)
    change (∫ t in R..d, swapIntegrand p R d b u t) = _ at hsec
    calc
      (∫ t in R..d, F u t) = (∫ t in R..d, swapIntegrand p R d b u t) := by rfl
      _ = (1 / ((b-u) * Real.sqrt (d-u))) * transform p R u := hsec
      _ = transform p R u / ((b-u) * Real.sqrt (d-u)) := by
        simp [div_eq_mul_inv, mul_comm]
  have hrightEq : EqOn (fun t => ∫ u in R..d, F u t)
      (fun t => (Real.pi / Real.sqrt (b-d)) * (p t / Real.sqrt (b-t)))
      (Ioo R d) := by
    intro t ht
    have hRt : R ≤ t := le_of_lt ht.1
    have htd : t < d := ht.2
    have hclip : clip R b t = t := clip_eq ⟨hRt, le_trans (le_of_lt htd) hdb.le⟩
    have hsec := integral_swapIntegrand_right hRt htd hdb (p := p)
    calc
      (∫ u in R..d, F u t) = (∫ u in R..d, swapIntegrand p R d b u t) := by rfl
      _ = p (clip R b t) * kernel t d b := hsec
      _ = (Real.pi / Real.sqrt (b-d)) * (p t / Real.sqrt (b-t)) := by
        rw [hclip, hkernel t ht]
        have hbt : 0 < b-t := by linarith
        have hbd : 0 < b-d := by linarith
        have hsbt : Real.sqrt (b-t) ≠ 0 := (Real.sqrt_pos.mpr hbt).ne'
        have hsbd : Real.sqrt (b-d) ≠ 0 := (Real.sqrt_pos.mpr hbd).ne'
        field_simp [hsbt, hsbd]
  calc
    (∫ u in R..d, transform p R u / ((b-u) * Real.sqrt (d-u))) =
        ∫ u in R..d, ∫ t in R..d, F u t :=
          (intervalIntegral.integral_congr_Ioo_of_le hRd.le hleftEq).symm
    _ = ∫ t in R..d, ∫ u in R..d, F u t := hswap
    _ = ∫ t in R..d, (Real.pi / Real.sqrt (b-d)) * (p t / Real.sqrt (b-t)) :=
          intervalIntegral.integral_congr_Ioo_of_le hRd.le hrightEq
    _ = (Real.pi / Real.sqrt (b-d)) * (∫ t in R..d, p t / Real.sqrt (b-t)) := by
          rw [intervalIntegral.integral_const_mul]
lemma intervalIntegrable_abel_weight {R d b : ℝ} (hRd : R < d) (hdb : d < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hkernel : ∀ t ∈ Ioo R d,
      kernel t d b = Real.pi / (Real.sqrt (b - t) * Real.sqrt (b - d))) :
    IntervalIntegrable (fun u => transform p R u / ((b-u) * Real.sqrt (d-u))) volume R d := by
  let F : ℝ → ℝ → ℝ := fun u t => swapIntegrand p R d b u t
  let μ : Measure ℝ := volume.restrict (uIoc R d)
  let ν : Measure ℝ := volume.restrict (uIoc R d)
  have hF := integrable_swap_rectangle hRd hdb hp hkernel
  have hsection : Integrable (fun u => ∫ t, F u t ∂ν) μ := hF.integral_prod_left
  have hsectionOn : IntegrableOn (fun u => ∫ t, F u t ∂ν) (uIoc R d) volume := by
    change Integrable (fun u => ∫ t, F u t ∂ν) (volume.restrict (uIoc R d))
    exact hsection
  have hsectionI : IntervalIntegrable (fun u => ∫ t, F u t ∂ν) volume R d := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hRd.le).2
    simpa [uIoc_of_le hRd.le] using hsectionOn
  have hEq : EqOn (fun u => ∫ t, F u t ∂ν)
      (fun u => transform p R u / ((b-u) * Real.sqrt (d-u))) (uIoo R d) := by
    intro u hu
    have hu' : u ∈ Ioo R d := by simpa [uIoo_of_le hRd.le] using hu
    have hsec := integral_swapIntegrand_left (le_of_lt hu'.1) (le_of_lt hu'.2) hdb.le (p := p)
    calc
      (∫ t, F u t ∂ν) = (∫ t in R..d, F u t) := integral_restrict_interval hRd.le _
      _ = (∫ t in R..d, swapIntegrand p R d b u t) := by rfl
      _ = (1 / ((b-u) * Real.sqrt (d-u))) * transform p R u := hsec
      _ = transform p R u / ((b-u) * Real.sqrt (d-u)) := by
        simp [div_eq_mul_inv, mul_comm]
  have hsectionI' : IntervalIntegrable
      (fun u => transform p R u / ((b-u) * Real.sqrt (d-u))) volume R d :=
    (intervalIntegrable_congr_uIoo hEq).mp hsectionI
  exact hsectionI'
lemma weighted_prefix_pos_of_kernel {R d b : ℝ} (hRd : R < d) (hdb : d < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hB : ∀ u ∈ Ioc R b, 0 < transform p R u)
    (hkernel : ∀ t ∈ Ioo R d,
      kernel t d b = Real.pi / (Real.sqrt (b - t) * Real.sqrt (b - d))) :
    0 < ∫ t in R..d, p t / Real.sqrt (b-t) := by
  have hweightInt := intervalIntegrable_abel_weight hRd hdb hp hkernel
  have hleft : 0 < ∫ u in R..d, transform p R u / ((b-u) * Real.sqrt (d-u)) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hweightInt (by
      intro u hu
      have hRd' : R < u := hu.1
      have hud : u < d := hu.2
      have huB : u ∈ Ioc R b := ⟨hRd', (le_of_lt hud).trans hdb.le⟩
      have hbu : 0 < b-u := by linarith
      have hdu : 0 < d-u := sub_pos.mpr hud
      exact div_pos (hB u huB) (mul_pos hbu (Real.sqrt_pos.mpr hdu))) hRd
  have hid := abel_fubini_identity hRd hdb hp hkernel
  have hc : 0 < Real.pi / Real.sqrt (b-d) :=
    div_pos Real.pi_pos (Real.sqrt_pos.mpr (sub_pos.mpr hdb))
  have hmul : 0 < (Real.pi / Real.sqrt (b-d)) *
      (∫ t in R..d, p t / Real.sqrt (b-t)) := by
    rw [← hid]
    exact hleft
  by_contra hnot
  have hnonpos : (∫ t in R..d, p t / Real.sqrt (b-t)) ≤ 0 := le_of_not_gt hnot
  have := mul_nonpos_of_nonneg_of_nonpos hc.le hnonpos
  linarith
lemma weighted_prefix_pos_of_kernel_all {R b : ℝ} (hRb : R < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hB : ∀ u ∈ Ioc R b, 0 < transform p R u)
    (hkernel : ∀ {d t : ℝ}, R < t → t < d → d < b →
      kernel t d b = Real.pi / (Real.sqrt (b - t) * Real.sqrt (b - d)))
    {d : ℝ} (hd : d ∈ Ioc R b) :
    0 < ∫ t in R..d, p t / Real.sqrt (b-t) := by
  rcases lt_or_eq_of_le hd.2 with hdb | hdb
  · exact weighted_prefix_pos_of_kernel hd.1 hdb hp hB
      (fun t ht => hkernel (d := d) (t := t) ht.1 ht.2 hdb)
  · subst d
    simpa [transform] using hB b ⟨hRb, le_rfl⟩
lemma weighted_prefix_nonneg_of_kernel_all {R b : ℝ} (hRb : R < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hB : ∀ u ∈ Ioc R b, 0 < transform p R u)
    (hkernel : ∀ {d t : ℝ}, R < t → t < d → d < b →
      kernel t d b = Real.pi / (Real.sqrt (b - t) * Real.sqrt (b - d)))
    {d : ℝ} (hd : d ∈ Icc R b) :
    0 ≤ ∫ t in R..d, p t / Real.sqrt (b-t) := by
  by_cases hRd : d = R
  · subst d
    simp
  · have hRd' : R < d := lt_of_le_of_ne hd.1 (Ne.symm hRd)
    exact (weighted_prefix_pos_of_kernel_all hRb hp hB hkernel ⟨hRd', hd.2⟩).le
public def _milestoneProp_2 : Prop := ∀ {R b : ℝ} (hRb : R < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hB : ∀ u ∈ Ioc R b, 0 < transform p R u)
    {d : ℝ} (hd : d ∈ Ioc R b), 0 < ∫ t in R..d, p t / Real.sqrt (b-t)
theorem weighted_prefix_nonneg {R b : ℝ} (hRb : R < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hB : ∀ u ∈ Ioc R b, 0 < transform p R u)
    {d : ℝ} (hd : d ∈ Icc R b) :
    0 ≤ ∫ t in R..d, p t / Real.sqrt (b-t) := by
  apply weighted_prefix_nonneg_of_kernel_all hRb hp hB
  · intro D t hRt ht hDb
    exact kernel_eq ht hDb
  · exact hd
end Krzyz.AbelPrefix
end

-- === MOD 95: Krzyz.AbelLower ===
noncomputable section
open Set Real MeasureTheory
open Krzyz.Profile (R R_pos R_lt_pi)
namespace Krzyz.Abel
private lemma kernel_bound {t u b : ℝ} (ht : 0 < t) (htu : t ≤ u) (htb : t < b) :
    2 / √(u + 4) ≤ k b t := by
  have hx : 0 < t + 4 := by positivity
  have hy : 0 < b - t := sub_pos.mpr htb
  have ham : 2 * √(t + 4) * √(b - t) ≤ b + 4 := by
    nlinarith only [sq_nonneg (√(t + 4) - √(b - t)), sq_sqrt hx.le, sq_sqrt hy.le]
  calc
    2 / √(u + 4) ≤ 2 / √(t + 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (sqrt_le_sqrt (add_le_add_left htu 4))
    _ ≤ k b t := by
      unfold k
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      calc
        2 * ((t + 4) * √(b - t)) =
            2 * √(t + 4) * √(b - t) * √(t + 4) := by
              rw [show 2 * √(t + 4) * √(b - t) * √(t + 4) =
                2 * ((√(t + 4))^2 * √(b - t)) by ring, sq_sqrt hx.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right ham (by positivity)
private lemma weighted_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun t => f t * k b t) volume a b := by
  have hc : ContinuousOn (fun t => f t * ((b + 4) / (t + 4))) (Icc a b) := by
    apply hf.mul
    refine continuousOn_const.div (continuousOn_id.add continuousOn_const) ?_
    intro t ht
    have ht' : 0 < t := ha.trans_le ht.1
    change t + 4 ≠ 0
    positivity
  simpa only [k, div_mul_eq_div_div, mul_div_assoc] using
    AbelPrefix.intervalIntegrable_div_sqrt_sub hab hc
private lemma cont_main {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => 2 / t) (Icc a b) := by
  exact continuousOn_const.div continuousOn_id (fun _ ht => (ha.trans_le ht.1).ne')
private lemma cont_correction {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => 2 / t^3) (Icc a b) := by
  exact continuousOn_const.div (continuousOn_id.pow 3)
    (fun _ ht => (pow_pos (ha.trans_le ht.1) 3).ne')
private lemma integral_main :
    (∫ t in R..π, 2 / t) = 2 * log (π / R) := by
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul,
    integral_inv_of_pos R_pos pi_pos]
private lemma integral_correction :
    (∫ t in R..(2*π), 2 / t^3) = 1 / R^2 - 1 / (4 * π^2) := by
  have h := integral_zpow (a := R) (b := 2*π) (n := -3)
    (Or.inr ⟨by norm_num, notMem_uIcc_of_lt R_pos (by positivity)⟩)
  norm_num [zpow_neg] at h
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, h]
  ring
private lemma early_gain {b : ℝ} {s p : ℝ → ℝ}
    (hb : 2 * π ≤ b)
    (hs : ContinuousOn s (Icc R b)) (hp : ContinuousOn p (Icc R b))
    (hslo : ∀ t ∈ Icc R b, 2 / t + 2 / t^3 ≤ s t)
    (hp_le : ∀ t ∈ Icc R π, p t ≤ s t)
    (hpint : (∫ t in R..π, p t) = 1 - log 2) :
    2 / √(π + 4) * (2 * log (π / R) - 1 + log 2) +
      2 / √(2*π + 4) * (∫ t in R..π, 2 / t^3) ≤
        ∫ t in R..π, (s t - p t) * k b t := by
  have hπ : π < 2 * π := by linarith [pi_pos]
  have hπb : π ≤ b := hπ.le.trans hb
  have hr : R ≤ π := R_lt_pi.le
  have hsub : Icc R π ⊆ Icc R b := Icc_subset_Icc le_rfl hπb
  have hmain : IntervalIntegrable (fun t : ℝ => 2 / t) volume R π :=
    (cont_main R_pos).intervalIntegrable_of_Icc hr
  have hcorr : IntervalIntegrable (fun t : ℝ => 2 / t^3) volume R π :=
    (cont_correction R_pos).intervalIntegrable_of_Icc hr
  have hpi : IntervalIntegrable p volume R π :=
    (hp.mono hsub).intervalIntegrable_of_Icc hr
  have hi : IntervalIntegrable (fun t => (s t - p t) * k b t) volume R π :=
    (weighted_integrable R_pos (hr.trans hπb) (hs.sub hp)).mono_set (by
      rw [uIcc_of_le hr, uIcc_of_le (hr.trans hπb)]
      exact hsub)
  let A := 2 / √(π + 4)
  let B := 2 / √(2*π + 4)
  have hA : 0 ≤ A := by unfold A; positivity
  have hAB : B ≤ A := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (sqrt_le_sqrt (add_le_add_left hπ.le 4))
  have h := intervalIntegral.integral_mono_on hr
    (((hmain.sub hpi).const_mul A).add (hcorr.const_mul B)) hi (by
      intro t ht
      have ht0 : 0 < t := R_pos.trans_le ht.1
      have hk : A ≤ k b t := kernel_bound ht0 ht.2 (ht.2.trans_lt (hπ.trans_le hb))
      calc
        A * (2 / t - p t) + B * (2 / t^3) ≤
            A * (2 / t - p t) + A * (2 / t^3) :=
              add_le_add_right (mul_le_mul_of_nonneg_right hAB (by positivity)) _
        _ = A * (2 / t + 2 / t^3 - p t) := by ring
        _ ≤ A * (s t - p t) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right (hslo t (hsub ht)) _) hA
        _ ≤ k b t * (s t - p t) :=
          mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (hp_le t ht))
        _ = _ := mul_comm _ _)
  rw [intervalIntegral.integral_add ((hmain.sub hpi).const_mul A) (hcorr.const_mul B),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hmain hpi, integral_main, hpint,
    show 2 * log (π / R) - (1 - log 2) = 2 * log (π / R) - 1 + log 2 by ring] at h
  exact h
private lemma late_gain {b : ℝ} {s : ℝ → ℝ}
    (hb : 2 * π ≤ b) (hs : ContinuousOn s (Icc π b))
    (hslo : ∀ t ∈ Icc π b, 2 / t + 2 / t^3 ≤ s t) :
    2 / √(2*π + 4) * (∫ t in π..(2*π), 2 / t^3) ≤
      (∫ t in π..b, s t * k b t) - F b := by
  have hπ : π ≤ 2 * π := by linarith [pi_pos]
  have hπb := hπ.trans hb
  let B := 2 / √(2*π + 4)
  let f := fun t => (s t - 2 / t) * k b t
  have hi : IntervalIntegrable f volume π b :=
    weighted_integrable pi_pos hπb (hs.sub (cont_main pi_pos))
  have hi' : IntervalIntegrable f volume π (2*π) := hi.mono_set (by
    rw [uIcc_of_le hπ, uIcc_of_le hπb]
    exact Icc_subset_Icc le_rfl hb)
  have hcorr : IntervalIntegrable (fun t : ℝ => 2 / t^3) volume π (2*π) :=
    (cont_correction pi_pos).intervalIntegrable_of_Icc hπ
  have hk (t : ℝ) (ht : 0 < t) : 0 ≤ k b t := by
    have hb0 : 0 < b := pi_pos.trans_le hπb
    unfold k
    positivity
  have hpoint (t : ℝ) (ht : t ∈ Icc π b) : 2 / t^3 ≤ s t - 2 / t := by
    exact le_sub_iff_add_le'.mpr (hslo t ht)
  calc
    B * (∫ t in π..(2*π), 2 / t^3) =
        ∫ t in π..(2*π), B * (2 / t^3) :=
      (intervalIntegral.integral_const_mul B (fun t => 2 / t^3)).symm
    _ ≤ ∫ t in π..(2*π), f t := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hπ (hcorr.const_mul B) hi'
      intro t ht
      have ht0 : 0 < t := pi_pos.trans ht.1
      have ht' : t ∈ Icc π b := ⟨ht.1.le, ht.2.le.trans hb⟩
      have hB : B ≤ k b t := kernel_bound ht0 ht.2.le (ht.2.trans_le hb)
      calc
        B * (2 / t^3) ≤ k b t * (s t - 2 / t) :=
          mul_le_mul hB (hpoint t ht') (by positivity) (hk t ht0)
        _ = f t := mul_comm _ _
    _ ≤ ∫ t in π..b, f t := by
      apply intervalIntegral.integral_mono_interval le_rfl hπ hb _ hi
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := pi_pos.trans ht.1
      exact mul_nonneg ((show 0 ≤ 2 / t^3 by positivity).trans
        (hpoint t ⟨ht.1.le, ht.2⟩)) (hk t ht0)
    _ = _ := by
      unfold f F
      simp_rw [sub_mul]
      exact intervalIntegral.integral_sub (weighted_integrable pi_pos hπb hs)
        (weighted_integrable pi_pos hπb (cont_main pi_pos))
theorem J_lower {b : ℝ} {s p : ℝ → ℝ}
    (hb : 2 * π ≤ b)
    (hs : ContinuousOn s (Icc R b)) (hp : ContinuousOn p (Icc R b))
    (hslo : ∀ t ∈ Icc R b, 2 / t + 2 / t^3 ≤ s t)
    (hp_le : ∀ t ∈ Icc R π, p t ≤ s t)
    (hpint : (∫ t in R..π, p t) = 1 - log 2)
    (hnum : 0.14 < 2 / √(π + 4) * (2 * log (π / R) - 1 + log 2) +
      2 / √(2*π + 4) * (1 / R^2 - 1 / (4 * π^2))) :
    0.14 + F b - (∫ t in π..b, p t * k b t) < J s p b := by
  have hπ : π ≤ 2 * π := by linarith [pi_pos]
  have hπb := hπ.trans hb
  have hr := R_lt_pi.le
  have hrb := hr.trans hπb
  have hsub : Icc π b ⊆ Icc R b := Icc_subset_Icc hr le_rfl
  have hs' := hs.mono hsub
  have hp' := hp.mono hsub
  have hc₁ : IntervalIntegrable (fun t : ℝ => 2 / t^3) volume R π :=
    (cont_correction R_pos).intervalIntegrable_of_Icc hr
  have hc₂ : IntervalIntegrable (fun t : ℝ => 2 / t^3) volume π (2*π) :=
    (cont_correction pi_pos).intervalIntegrable_of_Icc hπ
  have gain := add_le_add (early_gain hb hs hp hslo hp_le hpint)
    (late_gain hb hs' (fun t ht => hslo t (hsub ht)))
  rw [add_assoc, ← mul_add, intervalIntegral.integral_add_adjacent_intervals hc₁ hc₂,
    integral_correction] at gain
  have total := hnum.trans_le gain
  have hi₁ : IntervalIntegrable (fun t => (s t - p t) * k b t) volume R π :=
    (weighted_integrable R_pos hrb (hs.sub hp)).mono_set (by
      rw [uIcc_of_le hr, uIcc_of_le hrb]
      exact Icc_subset_Icc le_rfl hπb)
  have hi₂ : IntervalIntegrable (fun t => (s t - p t) * k b t) volume π b :=
    weighted_integrable pi_pos hπb (hs'.sub hp')
  have split :
      (∫ t in π..b, (s t - p t) * k b t) =
      (∫ t in π..b, s t * k b t) - (∫ t in π..b, p t * k b t) := by
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub (weighted_integrable pi_pos hπb hs')
      (weighted_integrable pi_pos hπb hp')
  unfold J
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, split]
  linarith only [total]
end Krzyz.Abel
end

-- === MOD 96: Krzyz.AbelF ===
noncomputable section
open Set MeasureTheory Real
namespace Krzyz.Abel
public def atanh (x : ℝ) : ℝ := Real.log ((1 + x) / (1 - x)) / 2
variable {b c t : ℝ}
private def part (b c t : ℝ) := 1 / (2 * (t + c) * √(b - t))
private def A_m96 (b c t : ℝ) :=
  (log (√(b + c) + √(b - t)) - log (√(t + c))) / √(b + c)
private theorem hasDerivAt_neg_A (hc : 0 ≤ c) (ht : t ∈ Ioo π b) :
    HasDerivAt (fun x => -A_m96 b c x) (part b c t) t := by
  have ht' := lt_trans pi_pos ht.1
  have hbc : 0 < b + c := by linarith [ht.2]
  have htc : 0 < t + c := by linarith
  have hbt := sub_pos.mpr ht.2
  have hd : 0 < √(b + c) := sqrt_pos.mpr hbc
  have hu : 0 < √(t + c) := sqrt_pos.mpr htc
  have hs : 0 < √(b - t) := sqrt_pos.mpr hbt
  have hf := (((hasDerivAt_id' t).const_sub b).sqrt hbt.ne').const_add (√(b + c))
  have hg := ((hasDerivAt_id' t).add_const c).sqrt htc.ne'
  have hlog := (hf.log (add_pos hd hs).ne').sub (hg.log hu.ne')
  refine (((hlog.div_const (√(b + c))).fun_neg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold part
  field_simp [hd.ne', hu.ne', hs.ne', (add_pos hd hs).ne']
  rw [sq_sqrt htc.le]
  nlinarith [sq_sqrt hbc.le, sq_sqrt hbt.le]
private theorem part_integral (hb : π ≤ b) (hc : 0 ≤ c) :
    IntervalIntegrable (part b c) volume π b ∧
    (∫ t in π..b, part b c t) = A_m96 b c π := by
  have hbc : 0 < b + c := by linarith [pi_pos]
  have hf : ContinuousOn (fun t => -A_m96 b c t) (Icc π b) := by
    have h₁ : ContinuousOn (fun t => √(b + c) + √(b - t)) (Icc π b) :=
      continuousOn_const.add (continuousOn_const.sub continuousOn_id).sqrt
    have h₂ : ContinuousOn (fun t => √(t + c)) (Icc π b) :=
      (continuousOn_id.add continuousOn_const).sqrt
    refine (((h₁.log ?_).sub (h₂.log ?_)).div_const _).neg
    · intro t _
      exact (add_pos_of_pos_of_nonneg (sqrt_pos.mpr hbc) (sqrt_nonneg _)).ne'
    · intro t ht
      exact (sqrt_pos.mpr (show 0 < t + c by linarith [ht.1, pi_pos])).ne'
  have hd := fun t (ht : t ∈ Ioo π b) => hasDerivAt_neg_A hc ht
  have hi : IntervalIntegrable (part b c) volume π b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    apply intervalIntegral.integrableOn_deriv_of_nonneg hf hd
    intro t ht
    have ht' := lt_trans pi_pos ht.1
    unfold part
    positivity
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hf hd hi]
  simp [A_m96]
private theorem parts (hb : π ≤ b) :
    EqOn (fun t => 2 / t * k b t)
      (fun t => (b + 4) * (part b 0 t - part b 4 t)) (uIcc π b) := by
  rw [uIcc_of_le hb]
  intro t ht
  have ht' := lt_of_lt_of_le pi_pos ht.1
  rcases ht.2.eq_or_lt with rfl | htb
  · simp [part, k]
  · have hs := sqrt_pos.mpr (sub_pos.mpr htb)
    simp only [part, k, add_zero]
    field_simp
    ring
theorem intervalIntegrable_F (hb : π ≤ b) :
    IntervalIntegrable (fun t => 2 / t * k b t) volume π b := by
  have h := ((part_integral hb (c := 0) le_rfl).1.sub
    (part_integral hb (c := 4) (by norm_num)).1).const_mul (b + 4)
  exact h.congr ((parts hb).symm.mono uIoc_subset_uIcc)
private theorem F_A (hb : π ≤ b) : F b = (b + 4) * (A_m96 b 0 π - A_m96 b 4 π) := by
  obtain ⟨hi, hi'⟩ := part_integral hb (c := 0) le_rfl
  obtain ⟨hj, hj'⟩ := part_integral hb (c := 4) (by norm_num)
  rw [F, intervalIntegral.integral_congr (parts hb), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi hj, hi', hj']
private theorem A_atanh (hb : π ≤ b) (hc : 0 ≤ c) :
    A_m96 b c π = atanh (√((b - π) / (b + c))) / √(b + c) := by
  have hbc : 0 < b + c := by linarith [pi_pos]
  have hpc : 0 < π + c := by linarith [pi_pos]
  have hbp := sub_nonneg.mpr hb
  have hd := sqrt_pos.mpr hbc
  have hu := sqrt_pos.mpr hpc
  have hpos := add_pos_of_pos_of_nonneg hd (sqrt_nonneg (b - π))
  have hlt : √(b - π) < √(b + c) := sqrt_lt_sqrt hbp (by linarith)
  have hlt' : √(b - π) / √(b + c) < 1 := (div_lt_one hd).mpr hlt
  have hsq : (1 + √(b - π) / √(b + c)) / (1 - √(b - π) / √(b + c)) =
      ((√(b + c) + √(b - π)) / √(π + c)) ^ 2 := by
    have hn := sub_pos.mpr hlt'
    have hsub_ne : √(b + c) - √(b - π) ≠ 0 := (sub_pos.mpr hlt).ne'
    rw [div_pow, sq_sqrt hpc.le]
    field_simp [hd.ne', hu.ne', hn.ne', hsub_ne]
    nlinarith [sq_sqrt hbc.le, sq_sqrt hbp]
  unfold A_m96 atanh
  rw [sqrt_div hbp, hsq, log_pow, log_div hpos.ne' hu.ne']
  push_cast
  ring
theorem F_eq (hb : 2 * π ≤ b) :
    F b = (b + 4) * (atanh (√(1 - π / b)) / √b -
      atanh (√((b - π) / (b + 4))) / √(b + 4)) := by
  have hp : π ≤ b := by linarith [pi_pos]
  have hb' : 0 < b := lt_of_lt_of_le pi_pos hp
  rw [F_A hp, A_atanh hp (c := 0) le_rfl, A_atanh hp (c := 4) (by norm_num),
    add_zero, sub_div, div_self hb'.ne']
private theorem hasDerivAt_A (hb : π < b) (hc : 0 ≤ c) :
    HasDerivAt (fun y => A_m96 y c π) ((1 / √(b - π) - A_m96 b c π) / (2 * (b + c))) b := by
  have hbc : 0 < b + c := by linarith [pi_pos]
  have hbp := sub_pos.mpr hb
  have hd := sqrt_pos.mpr hbc
  have hs := sqrt_pos.mpr hbp
  have h₁ := ((hasDerivAt_id' b).add_const c).sqrt hbc.ne'
  have h₂ := ((hasDerivAt_id' b).sub_const π).sqrt hbp.ne'
  have hlog := ((h₁.add h₂).log (add_pos hd hs).ne').sub_const (log (√(π + c)))
  have hlog' : HasDerivAt (fun y => log (√(y + c) + √(y - π)) - log (√(π + c)))
      (((1 / (2 * √(b + c)) + 1 / (2 * √(b - π))) / (√(b + c) + √(b - π)))) b := by
    refine ((h₁.fun_add h₂).log (add_pos hd hs).ne').sub_const (log (√(π + c))) |>.congr_deriv ?_
    ring
  refine ((hlog'.fun_div h₁ hd.ne').congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold A_m96
  field_simp [hd.ne', hs.ne', (add_pos hd hs).ne']
  rw [sq_sqrt hbc.le]
  ring
private theorem compare (hb : π < b) : (b + 4) * A_m96 b 4 π ≤ b * A_m96 b 0 π := by
  obtain ⟨hi, hi'⟩ := part_integral hb.le (c := 0) le_rfl
  obtain ⟨hj, hj'⟩ := part_integral hb.le (c := 4) (by norm_num)
  rw [← hi', ← hj', ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hb.le (hj.const_mul _) (hi.const_mul _)
  intro t ht
  have ht' := lt_of_lt_of_le pi_pos ht.1
  rcases ht.2.eq_or_lt with rfl | htb
  · simp [part]
  · have hs := sqrt_pos.mpr (sub_pos.mpr htb)
    simp only [part, add_zero]
    field_simp
    linarith
private theorem A_bound (hb : π < b) : 4 * √(b - π) * A_m96 b 0 π < b + 4 := by
  have hb' := lt_trans pi_pos hb
  have hd := sqrt_pos.mpr hb'
  have hs := sqrt_pos.mpr (sub_pos.mpr hb)
  have hp := sqrt_pos.mpr pi_pos
  have hd' : √(b - π) < √b := sqrt_lt_sqrt (sub_nonneg.mpr hb.le) (by linarith [pi_pos])
  have hlog := log_le_sub_one_of_pos (div_pos (add_pos hd hs) hp)
  have hlog' : log ((√b + √(b - π)) / √π) < (b + 4) / 4 := by
    apply hlog.trans_lt
    have hp' : 3 / 2 < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_three])
    have h : 8 * √b < (b + 8) * √π := by
      have H := mul_lt_mul_of_pos_left hp' (show 0 < b + 8 by linarith)
      nlinarith [sq_nonneg (√b - 8 / 3), sq_sqrt hb'.le]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]
    linarith
  simp only [A_m96, add_zero]
  rw [← log_div (add_pos hd hs).ne' hp.ne', ← mul_div_assoc, div_lt_iff₀ hd]
  calc
    _ < 4 * √(b - π) * ((b + 4) / 4) :=
      mul_lt_mul_of_pos_left hlog' (by positivity)
    _ = (b + 4) * √(b - π) := by ring
    _ < _ := mul_lt_mul_of_pos_left hd' (by positivity)
theorem deriv_F_pos (hb : π < b) : 0 < deriv F b := by
  have hb' := lt_trans pi_pos hb
  have hs := sqrt_pos.mpr (sub_pos.mpr hb)
  have h₀ := hasDerivAt_A hb (c := 0) le_rfl
  have h₄ := hasDerivAt_A hb (c := 4) (by norm_num)
  have hd := ((hasDerivAt_id' b).add_const 4).mul (h₀.sub h₄)
  have hd' := hd.congr_of_eventuallyEq (f₁ := F) (by
    filter_upwards [lt_mem_nhds hb] with y hy
    exact F_A hy.le)
  rw [hd'.deriv]
  calc
    0 < 2 * (b + 4 - 4 * √(b - π) * A_m96 b 0 π) / (b * (b + 4) * √(b - π)) +
        (b * A_m96 b 0 π - (b + 4) * A_m96 b 4 π) / (2 * (b + 4)) :=
      add_pos_of_pos_of_nonneg
        (div_pos (mul_pos (by norm_num) (sub_pos.mpr (A_bound hb))) (by positivity))
        (div_nonneg (sub_nonneg.mpr (compare hb)) (by positivity))
    _ = _ := by
      simp only [Pi.sub_apply, add_zero]
      field_simp
      ring
theorem strictMonoOn_F : StrictMonoOn F (Ici (2 * π)) := by
  have hpos : ∀ b ∈ Ici (2 * π), 0 < deriv F b := by
    intro b hb
    exact deriv_F_pos (lt_of_lt_of_le (show π < 2 * π by linarith [pi_pos]) hb)
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · intro b hb
    exact (differentiableAt_of_deriv_ne_zero (hpos b hb).ne').continuousAt.continuousWithinAt
  · exact fun b hb => hpos b (interior_subset hb)
end Krzyz.Abel
end

-- === MOD 97: Krzyz.AbelNumerics ===
noncomputable section
open Real
open Krzyz.Profile (R R_pos)
namespace Krzyz.Abel
private lemma exp_two_upper : exp 2 < 7.38906 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  exact (mul_self_lt_mul_self (exp_pos 1).le exp_one_lt_d9).trans (by norm_num)
private lemma exp_lower_arg_two_pi :
    exp (0.8813 * 2) < (1 + 0.7071) / (1 - 0.7071) := by
  rw [show (0.8813 : ℝ) * 2 = 2 - 0.2374 by norm_num, exp_sub, div_lt_iff₀ (exp_pos _)]
  refine exp_two_upper.trans_le ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_exp_of_nonneg (x := 0.2374) (by norm_num) 5) (by norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial]
private lemma exp_upper_arg_two_pi :
    (1 + 0.5528) / (1 - 0.5528) < exp (0.6225 * 2) := by
  rw [show (0.6225 : ℝ) * 2 = 1 + 0.245 by norm_num, exp_add]
  refine lt_of_lt_of_le ?_ (mul_le_mul exp_one_gt_d9.le
    (sum_le_exp_of_nonneg (x := 0.245) (by norm_num) 5) (by positivity) (exp_pos _).le)
  norm_num [Finset.sum_range_succ, Nat.factorial]
private lemma exp_lower_arg_75 :
    exp (1.0016 * 2) < (1 + 0.7623) / (1 - 0.7623) := by
  rw [show (1.0016 : ℝ) * 2 = 2 + 0.0032 by norm_num, exp_add]
  refine lt_of_le_of_lt (mul_le_mul exp_two_upper.le
    (exp_bound_div_one_sub_of_interval (x := 0.0032) (by norm_num) (by norm_num))
    (exp_pos _).le (by norm_num)) ?_
  norm_num
private lemma exp_upper_arg_75 :
    (1 + 0.61564) / (1 - 0.61564) < exp (0.7180 * 2) := by
  rw [show (0.7180 : ℝ) * 2 = 1 + 0.436 by norm_num, exp_add]
  refine lt_of_lt_of_le ?_ (mul_le_mul exp_one_gt_d9.le
    (sum_le_exp_of_nonneg (x := 0.436) (by norm_num) 6) (by positivity) (exp_pos _).le)
  norm_num [Finset.sum_range_succ, Nat.factorial]
private lemma lower_term {x b u c d : ℝ} (hc : 0 ≤ c)
    (hxu : u ≤ √x) (hx : √x < 1) (hb : 0 < b) (hd : √b ≤ d)
    (he : exp (c * 2) < (1 + u) / (1 - u)) :
    c / d < log ((1 + √x) / (1 - √x)) / 2 / √b := by
  have hx' := sub_pos.mpr hx
  have h : c < log ((1 + √x) / (1 - √x)) / 2 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), lt_log_iff_exp_lt (by positivity)]
    exact he.trans_le (div_le_div₀ (by positivity) (by linarith) hx' (by linarith))
  exact div_lt_div₀ h hd (hc.trans h.le) (sqrt_pos_of_pos hb)
private lemma upper_term {x b v c d : ℝ} (hv : v < 1) (hc : 0 ≤ c)
    (hxv : √x ≤ v) (hd : 0 < d) (hb : d ≤ √b)
    (he : (1 + v) / (1 - v) < exp (c * 2)) :
    log ((1 + √x) / (1 - √x)) / 2 / √b < c / d := by
  have hx' := sub_pos.mpr (hxv.trans_lt hv)
  have h : log ((1 + √x) / (1 - √x)) / 2 < c := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), log_lt_iff_lt_exp (by positivity)]
    exact lt_of_le_of_lt (div_le_div₀ (by linarith [sqrt_nonneg x])
      (by linarith) (sub_pos.mpr hv) (by linarith)) he
  exact div_lt_div₀ h hb hc hd
section ClosedForm
variable (hF : ∀ {b : ℝ}, 2 * π ≤ b → F b = (b + 4) *
  (log ((1 + √(1 - π / b)) / (1 - √(1 - π / b))) / 2 / √b -
    log ((1 + √((b - π) / (b + 4))) / (1 - √((b - π) / (b + 4)))) / 2 / √(b + 4)))
include hF
theorem F_two_pi_numeric :
    10.28 * (0.8813 / 2.5067 - 0.6225 / 3.2067) < F (2 * π) := by
  have hu : 1 - π / (2 * π) = 1 / 2 := by field_simp; ring
  rw [hF le_rfl, hu, show 2 * π - π = π by ring]
  have hs : √(2 * π) ≤ 2.5067 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num, by linarith [pi_lt_d4]⟩
  have ht : 3.2067 ≤ √(2 * π + 4) := by
    rw [le_sqrt (by norm_num) (by positivity)]
    linarith [pi_gt_d4]
  have hv : √(π / (2 * π + 4)) ≤ 0.5528 := by
    rw [sqrt_le_iff, div_le_iff₀ (by positivity)]
    exact ⟨by norm_num, by linarith [pi_lt_d4]⟩
  have hx : 0.7071 ≤ √(1 / 2) := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h₁ := lower_term (by norm_num) hx ((sqrt_lt' (by norm_num)).mpr (by norm_num))
    (by positivity) hs exp_lower_arg_two_pi
  have h₂ := upper_term (by norm_num) (by norm_num) hv (by norm_num) ht exp_upper_arg_two_pi
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (show 10.28 ≤ 2 * π + 4 by linarith [pi_gt_d2]) (by norm_num))
    (mul_lt_mul_of_pos_left (sub_lt_sub h₁ h₂) (by positivity))
theorem F_two_pi_gt : 1.6 < F (2 * π) :=
  lt_trans (by norm_num) (F_two_pi_numeric hF)
theorem F_75_numeric :
    11.5 * (1.0016 / 2.7387 - 0.7180 / 3.3911) < F 7.5 := by
  rw [hF (by linarith [pi_lt_d2]), show (7.5 : ℝ) + 4 = 11.5 by norm_num]
  have hs : √(7.5) ≤ 2.7387 := by rw [sqrt_le_iff]; norm_num
  have ht : 3.3911 ≤ √(11.5) := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hv : √((7.5 - π) / 11.5) ≤ 0.61564 := by
    rw [sqrt_le_iff, div_le_iff₀ (by norm_num)]
    exact ⟨by norm_num, by linarith [pi_gt_d4]⟩
  have hπ : π / 7.5 ≤ 0.41888 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith [pi_lt_d4]
  have hx : 0.7623 ≤ √(1 - π / 7.5) := by
    rw [le_sqrt (by norm_num) (by linarith only [hπ])]
    linarith only [hπ]
  have hu : √(1 - π / 7.5) < 1 := by
    rw [sqrt_lt' (by norm_num)]
    linarith only [show 0 < π / 7.5 by positivity]
  have h₁ := lower_term (by norm_num) hx hu (by norm_num) hs exp_lower_arg_75
  have h₂ := upper_term (by norm_num) (by norm_num) hv (by norm_num) ht exp_upper_arg_75
  exact mul_lt_mul_of_pos_left (sub_lt_sub h₁ h₂) (by norm_num)
theorem F_75_gt : 1.76 < F 7.5 :=
  lt_trans (by norm_num) (F_75_numeric hF)
end ClosedForm
private lemma log_pi_div_R : 0.2 < log (π / R) := by
  rw [lt_log_iff_exp_lt (div_pos pi_pos R_pos)]
  refine lt_trans (b := 1.222) ?_ ?_
  · refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n := 4) (by norm_num)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [lt_div_iff₀ R_pos, R]
    linarith [pi_gt_d4]
theorem positive_correction_gt :
    0.14 < 2 / √(π + 4) * (2 * log (π / R) - 1 + log 2) +
      2 / √(2 * π + 4) * (1 / R ^ 2 - 1 / (4 * π ^ 2)) := by
  have hs : 2 / 2.68 < 2 / √(π + 4) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    rw [sqrt_lt' (by norm_num)]
    linarith [pi_lt_d2]
  have ht : 2 / 3.21 < 2 / √(2 * π + 4) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    rw [sqrt_lt' (by norm_num)]
    linarith [pi_lt_d4]
  have hlog : 0.093 < 2 * log (π / R) - 1 + log 2 := by
    linarith [log_pi_div_R, log_two_gt_d9]
  have hR : R ^ 2 < 2.571 ^ 2 := by
    rw [sq, sq]
    exact mul_self_lt_mul_self R_pos.le (by unfold R; linarith [pi_lt_d4])
  have hπ : 4 * 3.14 ^ 2 < 4 * π ^ 2 := by
    rw [sq, sq]
    exact mul_lt_mul_of_pos_left (mul_self_lt_mul_self (by norm_num) pi_gt_d2) (by norm_num)
  have hcorr : 0.125 < 1 / R ^ 2 - 1 / (4 * π ^ 2) := by
    exact lt_trans (by norm_num) (sub_lt_sub
      (one_div_lt_one_div_of_lt (pow_pos R_pos 2) hR)
      (one_div_lt_one_div_of_lt (by norm_num) hπ))
  exact lt_trans (by norm_num) (add_lt_add
    (mul_lt_mul hs hlog.le (by norm_num) (by positivity))
    (mul_lt_mul ht hcorr.le (by norm_num) (by positivity)))
end Krzyz.Abel
end

-- === MOD 98: Krzyz.AbelShort ===
noncomputable section
open Set Real MeasureTheory intervalIntegral
namespace Krzyz.Abel
variable {p : ℝ → ℝ} {a b d : ℝ}
theorem upper_of_deriv_le (hc : Continuous p) (ho : Function.Odd p)
    (hd : DifferentiableOn ℝ p (Ioo 0 π)) (hbound : ∀ t ∈ Ioo 0 π, deriv p t ≤ 3 / 2) :
    ∀ t ∈ Icc 0 π, p t ≤ 3 / 2 * t := by
  have hz : p 0 = 0 := by
    have he := ho 0
    rw [neg_zero] at he
    linarith
  intro t ht
  rcases ht.1.eq_or_lt with he | ht0
  · simp [← he, hz]
  have hsub : Ioo 0 t ⊆ Ioo 0 π := Ioo_subset_Ioo le_rfl ht.2
  obtain ⟨u, hu, hu'⟩ := exists_deriv_eq_slope p ht0 hc.continuousOn (hd.mono hsub)
  have h := hbound u (hsub hu)
  rwa [hu', hz, sub_zero, sub_zero, div_le_iff₀ ht0] at h
private theorem integrable_div_sqrt_sub {f : ℝ → ℝ}
    (had : a ≤ d) (hdb : d ≤ b) (hf : ContinuousOn f (Icc a d)) :
    IntervalIntegrable (fun t => f t / √(b - t)) volume a d := by
  have hi := (intervalIntegrable_rpow' (a := b - a) (b := b - d)
    (show -1 < -(1 / 2 : ℝ) by norm_num)).comp_sub_left b
  simp only [sub_sub_cancel] at hi
  have hf' : ContinuousOn f (uIcc a d) := by rwa [uIcc_of_le had]
  refine IntervalIntegrable.congr ?_ (hi.continuousOn_mul hf')
  intro t ht
  rw [uIoc_of_le had] at ht
  simp only [rpow_neg (sub_nonneg.mpr (ht.2.trans hdb)), sqrt_eq_rpow, div_eq_mul_inv]
private theorem integrable_mul_k (hc : Continuous p) (ha : 0 ≤ a) (had : a ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable (fun t => p t * k b t) volume a d := by
  have hf : ContinuousOn (fun t => p t * ((b + 4) / (t + 4))) (Icc a d) := by
    refine hc.continuousOn.mul (continuousOn_const.div (by fun_prop) ?_)
    intro t ht
    linarith [ht.1]
  simpa only [k, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using
    integrable_div_sqrt_sub had hdb hf
private theorem three_quarters_le_k {t : ℝ} (ht : 0 ≤ t) (htb : t < b) (hb : b ≤ 8) :
    3 / 4 ≤ k b t := by
  let u := √(b - t)
  have hu : 0 < u := sqrt_pos.2 (sub_pos.mpr htb)
  have hs : u ^ 2 = b - t := sq_sqrt (sub_nonneg.mpr htb.le)
  unfold k
  rw [le_div_iff₀ (mul_pos (by linarith) hu)]
  change 3 / 4 * ((t + 4) * u) ≤ b + 4
  rcases le_total u (4 / 3) with h | h
  · linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ t + 4 by linarith)]
  · have h₁ : 0 ≤ (8 - b) * (3 * u - 4) := mul_nonneg (by linarith) (by linarith)
    have h₂ : 0 ≤ (u - 2) ^ 2 * (u + 4) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith only [h₁, h₂, congrArg (fun z => z * u) hs]
private theorem first_half_bound (hc : Continuous p) (ho : Function.Odd p)
    (hp : Function.Periodic p (2 * π))
    (hlow : ∀ t ∈ Icc 0 π, exp 1 / 2 * sin t ≤ p t)
    (hb : b ∈ Icc (2 * π) (15 / 2)) :
    (∫ t in π..2 * π, p t * k b t) < -2 := by
  have hπ : π ≤ 2 * π := by linarith [pi_pos]
  have hsin : IntervalIntegrable (fun t => 3 / 4 * (exp 1 / 2) * sin t) volume π (2 * π) :=
    (continuous_const.mul continuous_sin).intervalIntegrable _ _
  have h := integrable_mul_k hc pi_pos.le hπ hb.1
  refine lt_of_le_of_lt (integral_mono_on_of_le_Ioo hπ h hsin ?_) ?_
  · intro t ht
    have hu : 2 * π - t ∈ Icc 0 π := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hl := hlow _ hu
    have hz : 0 ≤ p (2 * π - t) :=
      (mul_nonneg (by positivity) (sin_nonneg_of_mem_Icc hu)).trans hl
    rw [hp.sub_eq', ho t, sin_two_pi_sub] at hl
    rw [hp.sub_eq', ho t] at hz
    have hk := three_quarters_le_k (pi_pos.le.trans ht.1.le)
      (ht.2.trans_le hb.1) (by linarith [hb.2])
    linarith only [hl, mul_le_mul_of_nonpos_left hk (neg_nonneg.mp hz)]
  · rw [intervalIntegral.integral_const_mul, integral_sin, cos_pi, cos_two_pi]
    linarith [exp_one_gt_d9]
private theorem integral_linear_div_sqrt (hab : a ≤ b) :
    (∫ t in a..b, (t - a) / √(b - t)) = 4 / 3 * (b - a) * √(b - a) := by
  let g : ℝ → ℝ := fun t => 2 / 3 * (3 * a - 2 * b - t) * √(b - t)
  have hc : ContinuousOn g (Icc a b) := by unfold g; fun_prop
  have hi : IntervalIntegrable (fun t => (t - a) / √(b - t)) volume a b :=
    integrable_div_sqrt_sub hab le_rfl (by fun_prop)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt g ((t - a) / √(b - t)) t := by
    have hbt : 0 < b - t := sub_pos.mpr ht.2
    have hs : 0 < √(b - t) := sqrt_pos.mpr hbt
    have h₁ : HasDerivAt (fun x => 3 * a - 2 * b - x) (-1) t :=
      (hasDerivAt_id' t).const_sub _
    have h₂ : HasDerivAt (fun x => b - x) (-1) t := (hasDerivAt_id' t).const_sub _
    have h := (h₁.const_mul (2 / 3 : ℝ)).fun_mul (h₂.sqrt hbt.ne')
    refine h.congr_deriv ?_
    field_simp [hs.ne']
    nlinarith [sq_sqrt hbt.le]
  rw [integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi]
  simp only [g, sub_self, sqrt_zero]
  ring
private theorem final_point_bound (hp : Function.Periodic p (2 * π))
    (hup : ∀ t ∈ Icc 0 π, p t ≤ 3 / 2 * t) (hb : b ≤ 15 / 2)
    {t : ℝ} (ht : t ∈ Ioo (2 * π) b) :
    p t * k b t ≤ 27 / 16 * ((t - 2 * π) / √(b - t)) := by
  have hu : t - 2 * π ∈ Icc 0 π :=
    ⟨sub_nonneg.mpr ht.1.le, by linarith [pi_gt_three, ht.2]⟩
  have h := hup _ hu
  rw [hp.sub_eq] at h
  have ht0 : 0 < t := two_pi_pos.trans ht.1
  have hb0 : 0 < b := ht0.trans ht.2
  have hk : (b + 4) / (t + 4) ≤ 9 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pi_gt_d2, ht.1]
  calc
    p t * k b t = (p t * ((b + 4) / (t + 4))) / √(b - t) := by
      simp only [k, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm]
    _ ≤ (3 / 2 * (t - 2 * π) * (9 / 8)) / √(b - t) :=
      div_le_div_of_nonneg_right
        (mul_le_mul h hk (by positivity) (mul_nonneg (by norm_num) hu.1)) (sqrt_nonneg _)
    _ = _ := by ring
private theorem final_half_bound (hc : Continuous p) (hp : Function.Periodic p (2 * π))
    (hup : ∀ t ∈ Icc 0 π, p t ≤ 3 / 2 * t) (hb : b ∈ Icc (2 * π) (15 / 2)) :
    (∫ t in 2 * π..b, p t * k b t) < 31 / 10 := by
  have h := integrable_mul_k hc two_pi_pos.le hb.1 le_rfl
  have hi : IntervalIntegrable (fun t => (t - 2 * π) / √(b - t)) volume (2 * π) b :=
    integrable_div_sqrt_sub hb.1 le_rfl (by fun_prop)
  refine lt_of_le_of_lt (integral_mono_on_of_le_Ioo hb.1 h (hi.const_mul (27 / 16))
    (fun _ ht => final_point_bound hp hup hb.2 ht)) ?_
  rw [intervalIntegral.integral_const_mul, integral_linear_div_sqrt hb.1]
  have hd : b - 2 * π ≤ 11 / 9 := by linarith [pi_gt_d2, hb.2]
  have hs : √(b - 2 * π) ≤ 10 / 9 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  linarith only [mul_le_mul hd hs (sqrt_nonneg _) (by norm_num)]
theorem neg_integral_p_short (hc : Continuous p) (ho : Function.Odd p)
    (hp : Function.Periodic p (2 * π))
    (hlow : ∀ t ∈ Icc 0 π, exp 1 / 2 * sin t ≤ p t)
    (hup : ∀ t ∈ Icc 0 π, p t ≤ 3 / 2 * t)
    (hb : b ∈ Icc (2 * π) (15 / 2)) :
    -(11 / 10 : ℝ) < -(∫ t in π..b, p t * k b t) := by
  have hi := integrable_mul_k hc pi_pos.le (show π ≤ 2 * π by linarith [pi_pos]) hb.1
  have hj := integrable_mul_k hc two_pi_pos.le hb.1 le_rfl
  rw [← integral_add_adjacent_intervals hi hj]
  linarith only [first_half_bound hc ho hp hlow hb, final_half_bound hc hp hup hb]
end Krzyz.Abel
end

-- === MOD 99: Krzyz.AbelSine ===
noncomputable section
open Set MeasureTheory Real
open Krzyz.Profile (R R_pos R_lt_pi)
namespace Krzyz.Abel
lemma sin_comparison {x : ℝ} (hx : 0 < x) (hπ : x ≤ π / 2) :
    0 < (x ^ 2 - 2) * sin x + 2 * x * cos x := by
  let f (y : ℝ) := (y ^ 2 - 2) * sin y + 2 * y * cos y
  have hd (y : ℝ) : HasDerivAt f (y ^ 2 * cos y) y := by
    have h := hasDerivAt_id' y
    refine ((((h.fun_pow 2).sub_const 2).fun_mul (hasDerivAt_sin y)).fun_add
      ((h.const_mul 2).fun_mul (hasDerivAt_cos y))).congr_deriv ?_
    norm_num
    ring
  have hm : StrictMonoOn f (Icc 0 (π / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y _ =>
      (hd y).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro y hy
    rw [(hd y).deriv]
    exact mul_pos (sq_pos_of_pos hy.1)
      (cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], hy.2⟩)
  have h0 : f 0 = 0 := by simp [f]
  exact h0 ▸ hm (left_mem_Icc.mpr (by positivity)) (show x ∈ Icc 0 (π / 2) from ⟨hx.le, hπ⟩) hx
lemma cot_half_mul_sin {x : ℝ} (hx : 0 < x) (hπ : x ≤ π) :
    cot (x / 2) * sin x = 1 + cos x := by
  have hs := (sin_pos_of_pos_of_lt_pi (show 0 < x / 2 by positivity)
    (by linarith [pi_pos])).ne'
  have h : 2 * (x / 2) = x := by ring
  have hd := sin_two_mul (x / 2)
  have hc := cos_two_mul (x / 2)
  rw [h] at hd hc
  rw [cot_eq_cos_div_sin, hd, hc]
  field_simp
  ring
theorem sin_lower_strict {t ξ : ℝ} (ht : R ≤ t) (hξ : 0 < ξ) (hπ : ξ ≤ π / 2)
    (he : t = ξ + cot (ξ / 2)) : 2 / t + 2 / t ^ 3 < sin ξ := by
  have ht0 := R_pos.trans_le ht
  have hs := sin_pos_of_pos_of_lt_pi hξ (by linarith [pi_pos])
  have hts : t * sin ξ = ξ * sin ξ + (1 + cos ξ) := by
    rw [he, add_mul, cot_half_mul_sin hξ (by linarith [pi_pos])]
  have hid : (t * (t * sin ξ - 2) - sin ξ) * sin ξ =
      ((ξ ^ 2 - 2) * sin ξ + 2 * ξ * cos ξ) * sin ξ := by
    linear_combination
      (t * sin ξ + ξ * sin ξ - 1 + cos ξ) * hts + sin_sq_add_cos_sq ξ
  have hbound : sin ξ < t * (t * sin ξ - 2) := by
    apply sub_pos.mp
    apply pos_of_mul_pos_left _ hs.le
    rw [hid]
    exact mul_pos (sin_comparison hξ hπ) hs
  have htwo : 2 < t * sin ξ := by
    exact sub_pos.mp (pos_of_mul_pos_right (hs.trans hbound) ht0.le)
  have h := htwo.trans (mul_lt_mul_of_pos_left hbound ht0)
  field_simp
  linarith
theorem sin_lower {t ξ : ℝ} (ht : R ≤ t) (hξ : 0 < ξ) (hπ : ξ ≤ π / 2)
    (he : t = ξ + cot (ξ / 2)) : 2 / t + 2 / t ^ 3 ≤ sin ξ :=
  (sin_lower_strict ht hξ hπ he).le
public def realPhase (x : ℝ) : ℝ := x + cot (x / 2)
theorem Q_ofReal (x : ℝ) : Phase.Q Profile.atoms 1 x = (realPhase x : ℂ) := by
  rw [Profile.Q_eq, realPhase]
  push_cast
  rfl
theorem realPhase_half_pi : realPhase (π / 2) = R := by
  apply Complex.ofReal_injective
  rw [← Q_ofReal, Profile.Q_pi_div_two]
theorem realPhase_pi : realPhase π = π := by
  simp [realPhase, cot_eq_cos_div_sin]
theorem hasDerivAt_realPhase {x : ℝ} (hx : cos x ≠ 1) :
    HasDerivAt realPhase (-cos x / (1 - cos x)) x := by
  have h := (Profile.hasDerivAt_Q_model ((Profile.regular_real_iff x).mpr hx)).real_of_complex
  have he : -Complex.cos x / (1 - Complex.cos x) = ((-cos x / (1 - cos x) : ℝ) : ℂ) := by
    push_cast
    rfl
  simpa only [he, Q_ofReal, Complex.ofReal_re] using h
private lemma cos_nonpos_on_large {x : ℝ} (hx : x ∈ Icc (π / 2) π) : cos x ≤ 0 :=
  cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2, pi_pos])
private lemma large_deriv {x : ℝ} (hx : x ∈ Icc (π / 2) π) :
    HasDerivAt realPhase (-cos x / (1 - cos x)) x :=
  hasDerivAt_realPhase (by linarith [cos_nonpos_on_large hx])
theorem realPhase_strictMonoOn : StrictMonoOn realPhase (Icc (π / 2) π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (large_deriv hx).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  have hc := cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2, pi_pos])
  rw [(large_deriv (Ioo_subset_Icc_self hx)).deriv]
  exact div_pos (neg_pos.mpr hc) (by linarith)
theorem realPhase_mapsTo : MapsTo realPhase (Icc (π / 2) π) (Icc R π) := by
  intro x hx
  have h := realPhase_strictMonoOn.monotoneOn
  have hπ : π / 2 ≤ π := by linarith [pi_pos]
  exact ⟨realPhase_half_pi ▸ h (left_mem_Icc.mpr hπ) hx hx.1,
    realPhase_pi ▸ h hx (right_mem_Icc.mpr hπ) hx.2⟩
private def primitive_m99 (x : ℝ) : ℝ := -cos x - log (1 - cos x)
private lemma primitive_deriv {x : ℝ} (hx : x ∈ Icc (π / 2) π) :
    HasDerivAt primitive_m99 (sin x * (-cos x / (1 - cos x))) x := by
  have hc : 1 - cos x ≠ 0 := by linarith [cos_nonpos_on_large hx]
  have h := hasDerivAt_cos x
  refine ((h.fun_neg.fun_sub ((h.const_sub 1).log hc)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  field_simp [hc]
  ring
private lemma integral_primitive :
    (∫ x in π / 2..π, sin x * (-cos x / (1 - cos x))) = 1 - log 2 := by
  have hπ : π / 2 ≤ π := by linarith [pi_pos]
  have hcont : ContinuousOn (fun x : ℝ => sin x * (-cos x / (1 - cos x))) (Icc (π / 2) π) :=
    continuous_sin.continuousOn.mul
      (continuous_cos.neg.continuousOn.div (continuous_const.sub continuous_cos).continuousOn
        (fun _ hx => by linarith [cos_nonpos_on_large hx]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := primitive_m99) (fun _ hx => primitive_deriv (by rwa [uIcc_of_le hπ] at hx))
    (hcont.intervalIntegrable_of_Icc hπ)]
  simp [primitive_m99, show (1 : ℝ) + 1 = 2 by norm_num]
theorem integral_p_of_phase {p : ℝ → ℝ}
    (hp : ∀ x ∈ Icc (π / 2) π, p (x + cot (x / 2)) = sin x) :
    (∫ t in R..π, p t) = 1 - log 2 := by
  have hπ : π / 2 ≤ π := by linarith [pi_pos]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := π / 2) (b := π) (f := realPhase)
    (f' := fun x => -cos x / (1 - cos x)) (g := p)
    (by
      rw [uIcc_of_le hπ]
      exact fun x hx => (large_deriv hx).continuousAt.continuousWithinAt)
    (by
      rw [min_eq_left hπ, max_eq_right hπ]
      exact fun _ hx => large_deriv (Ioo_subset_Icc_self hx))
    (by
      rw [min_eq_left hπ, max_eq_right hπ]
      intro x hx
      have hc := cos_nonpos_on_large (Ioo_subset_Icc_self hx)
      exact div_nonneg (neg_nonneg.mpr hc) (by linarith))
  rw [realPhase_half_pi, realPhase_pi] at hsub
  rw [← hsub, ← integral_primitive]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hπ]
  intro x hx
  simp only [Function.comp_apply, realPhase, hp x hx]
theorem integral_sin {X : ℝ → ℝ} (hX : MapsTo X (Icc R π) (Icc (π / 2) π))
    (he : ∀ t ∈ Icc R π, t = X t + cot (X t / 2)) :
    (∫ t in R..π, sin (X t)) = 1 - log 2 := by
  apply integral_p_of_phase
  intro x hx
  have hm := realPhase_mapsTo hx
  have hinv : X (realPhase x) = x :=
    realPhase_strictMonoOn.injOn (hX hm) hx (he _ hm).symm
  exact congrArg sin hinv
theorem integral_p {p X : ℝ → ℝ} (hX : MapsTo X (Icc R π) (Icc (π / 2) π))
    (he : ∀ t ∈ Icc R π, t = X t + cot (X t / 2))
    (hp : EqOn p (fun t => sin (X t)) (Icc R π)) :
    (∫ t in R..π, p t) = 1 - log 2 := by
  rw [intervalIntegral.integral_congr (show EqOn p (fun t => sin (X t)) (uIcc R π) by
    rwa [uIcc_of_le R_lt_pi.le]), integral_sin hX he]
theorem intervalIntegrable_p {p X : ℝ → ℝ} (hX : MapsTo X (Icc R π) (Icc (π / 2) π))
    (he : ∀ t ∈ Icc R π, t = X t + cot (X t / 2))
    (hp : EqOn p (fun t => sin (X t)) (Icc R π)) :
    IntervalIntegrable p volume R π := by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
  rw [integral_p hX he hp]
  have hl := log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
  exact ne_of_gt (by linarith)
end Krzyz.Abel
end

-- === MOD 100: Krzyz.RadialIntegral ===
noncomputable section
open Set MeasureTheory Complex Filter Topology
namespace Krzyz.Abel
variable {X : ℂ → ℂ} {q : ℂ} {t : ℝ}
theorem z_radial (q : ℂ) {t : ℝ} (ht : 0 < t) : z (radial q t) = (t : ℂ) * z q := by
  have he : I * radial q t = (Real.log t : ℂ) + I * q := by
    rw [radial]
    linear_combination -(Real.log t : ℂ) * I_sq
  rw [z, he, exp_add, ← ofReal_exp, Real.exp_log ht, z]
theorem radial_mem_upper (hq : 0 ≤ q.im) (ht : t ∈ Ioo 0 1) : radial q t ∈ Krzyz.Slit.upper := by
  change 0 < (radial q t).im
  rw [radial, sub_im, mul_I_im, ofReal_re]
  exact sub_pos.mpr ((Real.log_neg ht.1 ht.2).trans_le hq)
theorem radial_mem_closure_upper (hq : 0 ≤ q.im) (ht : t ∈ Ioc 0 1) :
    radial q t ∈ closure Krzyz.Slit.upper := by
  rw [Krzyz.Slit.upper, closure_setOfPred_lt_im]
  change 0 ≤ (radial q t).im
  rw [radial, sub_im, mul_I_im, ofReal_re]
  exact sub_nonneg.mpr ((Real.log_nonpos ht.1.le ht.2).trans hq)
private lemma continuousOn_radial (q : ℂ) : ContinuousOn (radial q) (Ioc 0 1) := by
  have hl : ContinuousOn Real.log (Ioc 0 1) :=
    continuousOn_id.log fun _ ht => ht.1.ne'
  exact continuousOn_const.sub ((continuous_ofReal.comp_continuousOn hl).mul continuousOn_const)
theorem intervalIntegrable_w_radial (hX : ModelInverse X) (hq : 0 ≤ q.im) :
    IntervalIntegrable (fun t => w X (radial q t)) volume 0 1 := by
  have hx := hX.cont.comp (continuousOn_radial q) (fun _ ht => radial_mem_closure_upper hq ht)
  have hc : ContinuousOn (fun t => w X (radial q t)) (Ioc 0 1) :=
    continuous_exp.comp_continuousOn (continuousOn_const.mul hx)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (hc.aestronglyMeasurable measurableSet_Ioc) 1 ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
  have hp := radial_mem_closure_upper hq ht
  rw [Krzyz.Slit.upper, closure_setOfPred_lt_im] at hp
  rw [w, z, norm_exp, I_mul_re, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (hX.height _ hp)
private lemma hasDerivAt_V (hX : ModelInverse X) {p : ℂ} (hp : p ∈ Krzyz.Slit.upper) :
    HasDerivAt (V X) (w X p + (Real.exp 1 : ℂ) * z p - v X p) p := by
  have hs := Profile.hasDerivAt_sin_primary hX.primary hp
  have hc := (Complex.hasDerivAt_cos p).const_mul (I * (Real.exp 1 : ℂ))
  refine ((hs.sub hc).sub_const I).congr_deriv ?_
  rw [w, z, z, mul_comm I (X p), mul_comm I p, exp_mul_I, exp_mul_I, v, V]
  linear_combination -(1 + (Real.exp 1 : ℂ) * cos p) * I_sq
private def radialPrimitive (X : ℂ → ℂ) (q : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) * v X (radial q t) - (Real.exp 1 : ℂ) / 2 * z q * (t : ℂ) ^ 2
private lemma hasDerivAt_radialPrimitive (hX : ModelInverse X) (hq : 0 ≤ q.im)
    (ht : t ∈ Ioo 0 1) :
    HasDerivAt (radialPrimitive X q) (w X (radial q t)) t := by
  have hr : HasDerivAt (radial q) (-((t : ℂ)⁻¹ * I)) t := by
    rw [← ofReal_inv]
    exact ((Real.hasDerivAt_log ht.1.ne').ofReal_comp.mul_const I).const_sub q
  have hv : HasDerivAt (fun s => v X (radial q s))
      ((w X (radial q t) + (Real.exp 1 : ℂ) * z (radial q t) - v X (radial q t)) / t) t := by
    refine (((hasDerivAt_V hX (radial_mem_upper hq ht)).comp t hr).const_mul I).congr_deriv ?_
    rw [div_eq_mul_inv]
    linear_combination -(w X (radial q t) + (Real.exp 1 : ℂ) * z (radial q t) -
      v X (radial q t)) * (t : ℂ)⁻¹ * I_sq
  have hi : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  refine ((hi.mul hv).sub ((hi.pow 2).const_mul ((Real.exp 1 : ℂ) / 2 * z q))).congr_deriv ?_
  rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr ht.1.ne'), z_radial q ht.1]
  norm_num
  ring
private lemma v_expansion (X : ℂ → ℂ) (p : ℂ) :
    v X p = (w X p - (w X p)⁻¹) / 2 + (Real.exp 1 : ℂ) / 2 * (z p + (z p)⁻¹) + 1 := by
  have hc (a : ℂ) : cos a = (z a + (z a)⁻¹) / 2 := by
    rw [Complex.cos, z, neg_mul, exp_neg, mul_comm I]
  have hv : v X p = w X p - cos (X p) + (Real.exp 1 : ℂ) * cos p + 1 := by
    rw [v, V, w, z, mul_comm I (X p), exp_mul_I]
    linear_combination -(1 + (Real.exp 1 : ℂ) * cos p) * I_sq
  rw [hv, hc, hc, w]
  ring
private lemma radialPrimitive_eq
    (hw : ∀ p : ℂ, 0 ≤ p.im →
      w X p = z p * exp (-((1 + w X p) / (1 - w X p))))
    (hq : 0 ≤ q.im) (ht : t ∈ Ioo 0 1) :
    radialPrimitive X q t =
      (t : ℂ) * (1 + w X (radial q t) / 2) +
      ((Real.exp 1 : ℂ) - exp ((1 + w X (radial q t)) / (1 - w X (radial q t)))) /
        (2 * z q) := by
  have hp : 0 < (radial q t).im := radial_mem_upper hq ht
  have he := congrArg Inv.inv (hw _ hp.le)
  rw [mul_inv, exp_neg, inv_inv] at he
  have hz : z q ≠ 0 := exp_ne_zero _
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
  rw [radialPrimitive, v_expansion, he, z_radial q ht.1]
  field_simp
  ring
private lemma tendsto_radialPrimitive_zero
    (hw : ∀ p : ℂ, 0 ≤ p.im →
      w X p = z p * exp (-((1 + w X p) / (1 - w X p))))
    (hbound : ∀ p : ℂ, 0 ≤ p.im → ‖w X p‖ ≤ ‖z p‖) (hq : 0 ≤ q.im) :
    Tendsto (radialPrimitive X q) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hwt : Tendsto (fun t => w X (radial q t)) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun t : ℝ => ‖(t : ℂ) * z q‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul, norm_zero] using (ht.mul_const (z q)).norm
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht'
    have hp : 0 < (radial q t).im := radial_mem_upper hq ht'
    rw [← z_radial q ht'.1]
    exact hbound _ hp.le
  have h1 := ht.mul ((hwt.div_const 2).const_add 1)
  have he := ((hwt.const_add 1).div (hwt.const_sub 1) (by simp)).cexp
  have h2 := (he.const_sub (Real.exp 1 : ℂ)).div_const (2 * z q)
  have h := h1.add h2
  simp only [zero_div, add_zero, sub_zero, div_one, zero_mul, ofReal_exp,
    ofReal_one, sub_self, Pi.div_apply] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht'
  simpa only [ofReal_exp, ofReal_one] using (radialPrimitive_eq hw hq ht').symm
private lemma tendsto_radialPrimitive_one (hX : ModelInverse X) (hq : 0 ≤ q.im) :
    Tendsto (radialPrimitive X q) (𝓝[<] 1) (𝓝 (radialPrimitive X q 1)) := by
  have hr := continuousOn_radial q
  have hx : ContinuousOn (fun t => X (radial q t)) (Ioc 0 1) :=
    hX.cont.comp hr (fun _ ht => radial_mem_closure_upper hq ht)
  have hc : ContinuousOn (radialPrimitive X q) (Ioc 0 1) := by
    have ht : ContinuousOn (fun t : ℝ => (t : ℂ)) (Ioc 0 1) := continuous_ofReal.continuousOn
    have hs := continuous_sin.comp_continuousOn hx
    have hv : ContinuousOn (fun t => v X (radial q t)) (Ioc 0 1) :=
      continuousOn_const.mul ((hs.sub (continuousOn_const.mul
        (continuous_cos.comp_continuousOn hr))).sub continuousOn_const)
    exact (ht.mul hv).sub (continuousOn_const.mul (ht.pow 2))
  refine (hc 1 ⟨zero_lt_one, le_rfl⟩).tendsto.mono_left ?_
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
    (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Ioc_self))
theorem radial_integral (hX : ModelInverse X)
    (hw : ∀ p : ℂ, 0 ≤ p.im →
      w X p = z p * exp (-((1 + w X p) / (1 - w X p))))
    (hbound : ∀ p : ℂ, 0 ≤ p.im → ‖w X p‖ ≤ ‖z p‖) (hq : 0 ≤ q.im) :
    v X q = (Real.exp 1 : ℂ) / 2 * z q + ∫ t in (0 : ℝ)..1, w X (radial q t) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun _ ht => hasDerivAt_radialPrimitive hX hq ht) (intervalIntegrable_w_radial hX hq)
    (tendsto_radialPrimitive_zero hw hbound hq) (tendsto_radialPrimitive_one hX hq)
  rw [h, sub_zero]
  simp [radialPrimitive, radial]
end Krzyz.Abel
end

-- === MOD 101: Krzyz.RatioConvex ===
noncomputable section
open Set Filter Real
open scoped Topology
namespace Krzyz.Abel
private theorem exp_eq_quotient_inv (x : ℝ) :
    exp ((1 - x) / (1 + x)) = (quotient x)⁻¹ := by
  rw [quotient, ← Real.exp_neg, ← neg_div, neg_sub]
theorem T_mul_quotient (x : ℝ) : T x * quotient x = x := by
  have hq : quotient x ≠ 0 := Real.exp_ne_zero _
  rw [T, exp_eq_quotient_inv, mul_assoc, inv_mul_cancel₀ hq, mul_one]
theorem hasDerivAt_T {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt T (exp ((1 - x) / (1 + x)) * (1 + x ^ 2) / (1 + x) ^ 2) x := by
  have h := hasDerivAt_id' x
  have hd : 1 + x ≠ 0 := by positivity
  have he := ((h.const_sub 1).fun_div (h.const_add 1) hd).exp
  apply (h.fun_mul he).congr_deriv
  field_simp
  ring
theorem continuousOn_T : ContinuousOn T (Icc 0 1) :=
  fun _ hx => (hasDerivAt_T hx.1).continuousAt.continuousWithinAt
theorem strictMonoOn_T : StrictMonoOn T (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuousOn_T
  intro x hx
  have hx0 := (interior_subset hx).1
  rw [(hasDerivAt_T hx0).deriv]
  positivity
theorem hasDerivAt_quotient {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt quotient (2 * quotient x / (1 + x) ^ 2) x := by
  have h := hasDerivAt_id' x
  have hd : 1 + x ≠ 0 := by positivity
  apply ((h.sub_const 1).fun_div (h.const_add 1) hd).exp.congr_deriv
  unfold quotient
  ring
theorem continuousOn_quotient : ContinuousOn quotient (Icc 0 1) :=
  fun _ hx => (hasDerivAt_quotient hx.1).continuousAt.continuousWithinAt
private theorem hasDerivAt_ratioSlope {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y => 2 * quotient y ^ 2 / (1 + y ^ 2))
      (4 * quotient x ^ 2 * (1 - x) * (x ^ 2 + x + 2) /
        ((1 + x) ^ 2 * (1 + x ^ 2) ^ 2)) x := by
  have h := hasDerivAt_quotient hx
  have ha := (h.fun_pow 2).const_mul 2
  have hb := ((hasDerivAt_id' x).fun_pow 2).const_add 1
  have hd : 1 + x ^ 2 ≠ 0 := by positivity
  apply (ha.fun_div hb hd).congr_deriv
  norm_num
  field_simp
  ring
private theorem monotoneOn_ratioSlope :
    MonotoneOn (fun x => 2 * quotient x ^ 2 / (1 + x ^ 2)) (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x hx => (hasDerivAt_ratioSlope hx.1).continuousAt.continuousWithinAt
  · exact fun x hx =>
      (hasDerivAt_ratioSlope (interior_subset hx).1).differentiableAt.differentiableWithinAt
  intro x hx
  obtain ⟨hx0, hx1⟩ := interior_subset hx
  rw [(hasDerivAt_ratioSlope hx0).deriv]
  have : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  positivity
variable {u : ℝ → ℝ} (hu : ∀ r ∈ Icc (0 : ℝ) 1, u r ∈ Icc 0 1)
    (hT : ∀ r ∈ Icc (0 : ℝ) 1, T (u r) = r)
include hT in
theorem u_eq_mul_quotient {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    u r = r * quotient (u r) := by
  simpa only [hT r hr] using (T_mul_quotient (u r)).symm
include hu hT
theorem strictMonoOn_u : StrictMonoOn u (Icc 0 1) := by
  intro x hx y hy hxy
  apply (strictMonoOn_T.lt_iff_lt (hu x hx) (hu y hy)).mp
  rwa [hT x hx, hT y hy]
theorem continuousOn_u : ContinuousOn u (Icc 0 1) := by
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact eventually_mem_nhdsWithin.mono fun y hy => ha0.trans_le (hu y hy).1
    have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, ha.le.trans (hu x hx).2⟩
    have hax := strictMonoOn_T ha' (hu x hx) ha
    rw [hT x hx] at hax
    have he : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] x, T a < y :=
      eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hax)
    filter_upwards [he, eventually_mem_nhdsWithin] with y hay hy
    apply (strictMonoOn_T.lt_iff_lt ha' (hu y hy)).mp
    rwa [hT y hy]
  · intro b hb
    rcases lt_or_ge 1 b with hb1 | hb1
    · exact eventually_mem_nhdsWithin.mono fun y hy => lt_of_le_of_lt (hu y hy).2 hb1
    have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨(hu x hx).1.trans hb.le, hb1⟩
    have hxb := strictMonoOn_T (hu x hx) hb' hb
    rw [hT x hx] at hxb
    have he : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] x, y < T b :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hxb)
    filter_upwards [he, eventually_mem_nhdsWithin] with y hyb hy
    apply (strictMonoOn_T.lt_iff_lt (hu y hy) hb').mp
    rwa [hT y hy]
theorem continuousOn_quotient_u :
    ContinuousOn (fun r => quotient (u r)) (Icc 0 1) :=
  continuousOn_quotient.comp' (continuousOn_u hu hT) (fun x hx => hu x hx)
theorem hasDerivAt_quotient_u {r : ℝ} (hr : r ∈ interior (Icc (0 : ℝ) 1)) :
    HasDerivAt (fun t => quotient (u t))
      (2 * quotient (u r) ^ 2 / (1 + u r ^ 2)) r := by
  have hn := mem_interior_iff_mem_nhds.mp hr
  have hx := (hu r (interior_subset hr)).1
  have h := hasDerivAt_T hx
  have hd : exp ((1 - u r) / (1 + u r)) * (1 + u r ^ 2) / (1 + u r) ^ 2 ≠ 0 := by
    positivity
  have hi := h.of_local_left_inverse ((continuousOn_u hu hT).continuousAt hn) hd
    ((eventually_mem_set.mpr hn).mono hT)
  apply ((hasDerivAt_quotient hx).comp r hi).congr_deriv
  rw [exp_eq_quotient_inv]
  have hq : quotient (u r) ≠ 0 := Real.exp_ne_zero _
  field_simp
theorem monotoneOn_quotient_u :
    MonotoneOn (fun r => quotient (u r)) (Icc 0 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (continuousOn_quotient_u hu hT)
    (f' := fun r => 2 * quotient (u r) ^ 2 / (1 + u r ^ 2))
  · exact fun _ hr => (hasDerivAt_quotient_u hu hT hr).hasDerivWithinAt
  · intro r _
    positivity
theorem convexOn_quotient_u :
    ConvexOn ℝ (Icc 0 1) (fun r => quotient (u r)) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (continuousOn_quotient_u hu hT)
  · exact fun _ hr =>
      (hasDerivAt_quotient_u hu hT hr).differentiableAt.differentiableWithinAt
  intro x hx y hy hxy
  rw [(hasDerivAt_quotient_u hu hT hx).deriv, (hasDerivAt_quotient_u hu hT hy).deriv]
  exact monotoneOn_ratioSlope (hu x (interior_subset hx)) (hu y (interior_subset hy))
    ((strictMonoOn_u hu hT).monotoneOn (interior_subset hx) (interior_subset hy) hxy)
end Krzyz.Abel
end

-- === MOD 102: Krzyz.MajorW ===
noncomputable section
open Set Complex
open scoped Real ComplexConjugate
namespace Krzyz.Abel
private lemma cayley_re_m102 (a : ℂ) :
    ((1 + a) / (1 - a)).re = (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 := by
  rw [div_re, ← add_div, Complex.sq_norm, Complex.sq_norm]
  congr 1
  simp only [add_re, sub_re, add_im, sub_im, one_re, one_im, normSq_apply]
  ring
private lemma cayley_bound {a : ℂ} (ha : ‖a‖ ≤ 1) (hne : a ≠ 1) :
    (1 - ‖a‖) / (1 + ‖a‖) ≤ ((1 + a) / (1 - a)).re := by
  have hp : 0 < ‖1 - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hn : ‖1 - a‖ ≤ 1 + ‖a‖ := by simpa using norm_sub_le 1 a
  rw [cayley_re_m102]
  calc
    _ = (1 - ‖a‖ ^ 2) / (1 + ‖a‖) ^ 2 := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left
      (by nlinarith [norm_nonneg a]) (sq_pos_of_pos hp)
      (pow_le_pow_left₀ hp.le hn 2)
namespace ModelInverse
variable {X : ℂ → ℂ} (hX : ModelInverse X)
include hX
theorem w_ne_one {q : ℂ} (hq : 0 ≤ q.im) : w X q ≠ 1 := by
  simpa only [Profile.node_eq, one_mul, Phase.lift, Nat.cast_one, div_one, w, z]
    using hX.regular q hq 0
theorem w_eq {q : ℂ} (hq : 0 ≤ q.im) :
    w X q = z q * Complex.exp (-((1 + w X q) / (1 - w X q))) := by
  have he := hX.value q hq
  simp only [Phase.Q, Phase.Y, Fin.sum_univ_one, Profile.mass_eq,
    ofReal_one, one_mul, Phase.term, Profile.node_eq, herglotz, Phase.lift,
    Nat.cast_one, div_one] at he
  have hi : I * X q = I * q + -((1 + w X q) / (1 - w X q)) := by
    have hj := congrArg (I * ·) he
    rw [mul_sub, ← mul_assoc, I_mul_I, neg_one_mul] at hj
    exact sub_eq_iff_eq_add.mp hj
  exact (congrArg Complex.exp hi).trans (Complex.exp_add _ _)
theorem norm_w_le_one {q : ℂ} (hq : 0 ≤ q.im) : ‖w X q‖ ≤ 1 := by
  rw [w, z, norm_exp, I_mul_re, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (hX.height q hq)
private lemma norm_w_mul {q : ℂ} (hq : 0 ≤ q.im) :
    ‖w X q‖ * Real.exp ((1 + w X q) / (1 - w X q)).re = ‖z q‖ := by
  have hn := congrArg norm (hX.w_eq hq)
  rw [norm_mul, norm_exp, neg_re, Real.exp_neg] at hn
  rw [hn, mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
theorem T_norm_w_le {q : ℂ} (hq : 0 ≤ q.im) : T ‖w X q‖ ≤ ‖z q‖ := by
  rw [T, ← hX.norm_w_mul hq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le
    (cayley_bound (hX.norm_w_le_one hq) (hX.w_ne_one hq))) (norm_nonneg _)
theorem norm_w_le {q : ℂ} (hq : 0 ≤ q.im) : ‖w X q‖ ≤ ‖z q‖ := by
  refine le_trans ?_ (hX.T_norm_w_le hq)
  have hn : 0 ≤ (1 - ‖w X q‖) / (1 + ‖w X q‖) :=
    div_nonneg (sub_nonneg.mpr (hX.norm_w_le_one hq)) (by positivity)
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr hn)
omit hX in
private lemma radial_real_upper {t r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    radial (t : ℂ) r ∈ Krzyz.Slit.upper := by
  simpa [Krzyz.Slit.upper, radial] using Real.log_neg hr.1 hr.2
omit hX in
private lemma radial_real_nonneg {t r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    0 ≤ (radial (t : ℂ) r).im := by
  simpa [radial] using Real.log_nonpos hr.1.le hr.2
omit hX in
private lemma norm_z_radial_real (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖z (radial (t : ℂ) r)‖ = r := by
  simp [z, norm_exp, radial, Real.exp_log hr]
theorem re_X_radial_pi {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (X (radial (π : ℂ) r)).re = π := by
  rcases hr.2.eq_or_lt with he | hl
  · simp [he, radial, hX.pi]
  let q := radial (π : ℂ) r
  have hq : q ∈ Krzyz.Slit.upper := radial_real_upper ⟨hr.1, hl⟩
  have hrq : q.re = π := by simp [q, radial]
  have hu := hX.primary.2 q hq
  have hp : -conj (X q) + (Phase.period 1 : ℂ) ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper] using hu.1
  have h : Phase.Q Profile.atoms 1 (-conj (X q) + (Phase.period 1 : ℂ)) = q := by
    rw [Phase.periodic _ (by decide), Profile.Q_neg, Phase.conj_Q, hu.2.1]
    apply Complex.ext
    · simp [Phase.period, hrq]
      ring
    · simp
  have he := congrArg Complex.re (hu.2.2.1 _ hp h)
  simp [Phase.period] at he
  change (X q).re = π
  linarith
theorem w_radial_pi {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    w X (radial (π : ℂ) r) = -(U X r : ℂ) := by
  rw [U, if_neg hr.1.ne']
  apply Complex.ext
  · simp [w, z, norm_exp, exp_re, hX.re_X_radial_pi hr]
  · simp [w, z, exp_im, hX.re_X_radial_pi hr]
theorem U_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : U X r ∈ Icc (0 : ℝ) 1 := by
  rcases hr.1.eq_or_lt with he | hp
  · simp [← he, U]
  rw [U, if_neg hp.ne']
  exact ⟨norm_nonneg _, hX.norm_w_le_one (radial_real_nonneg ⟨hp, hr.2⟩)⟩
theorem T_U {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : T (U X r) = r := by
  rcases hr.1.eq_or_lt with he | hp
  · simp [← he, U, T]
  have hi : r ∈ Ioc (0 : ℝ) 1 := ⟨hp, hr.2⟩
  have h := hX.norm_w_mul (q := radial (π : ℂ) r) (radial_real_nonneg hi)
  have hn : ‖w X (radial (π : ℂ) r)‖ = U X r := by rw [U, if_neg hp.ne']
  rw [norm_z_radial_real _ hp, hn, hX.w_radial_pi hi, sub_neg_eq_add, ← sub_eq_add_neg,
    ← ofReal_one, ← ofReal_sub, ← ofReal_add, ← ofReal_div, ofReal_re] at h
  exact h
private lemma im_w_of_real {t : ℝ} (ht : t ∈ Icc (0 : ℝ) π) :
    0 ≤ (w X (t : ℂ)).im := by
  rw [w, z, exp_im, I_mul_im]
  exact mul_nonneg (Real.exp_nonneg _) (Real.sin_nonneg_of_mem_Icc (hX.arc t ht))
theorem im_w_radial_ne_zero {t r : ℝ} (ht : t ∈ Ioo (0 : ℝ) π)
    (hr : r ∈ Ioc (0 : ℝ) 1) : (w X (radial t r)).im ≠ 0 := by
  let q := radial (t : ℂ) r
  have hq : 0 ≤ q.im := radial_real_nonneg hr
  have hrq : q.re = t := by simp [q, radial]
  intro he
  change (w X q).im = 0 at he
  rw [w, z, exp_im, I_mul_im, mul_eq_zero] at he
  have hs := he.resolve_left (Real.exp_pos _).ne'
  have hv := Profile.Q_re (X q)
  rw [hX.value q hq, hrq, hs, zero_div, add_zero] at hv
  exact (Real.sin_pos_of_mem_Ioo ht).ne' (hv.symm ▸ hs)
private lemma im_w_radial_zero_angle {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (w X (radial (0 : ℂ) r)).im = 0 := by
  let q := radial (0 : ℂ) r
  have hq : q ∈ Krzyz.Slit.upper := by simpa [q] using radial_real_upper (t := 0) hr
  have hrq : q.re = 0 := by simp [q, radial]
  have hu := hX.primary.2 q hq
  have hp : -conj (X q) ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper] using hu.1
  have h : Phase.Q Profile.atoms 1 (-conj (X q)) = q := by
    rw [Profile.Q_neg, Phase.conj_Q, hu.2.1]
    exact Complex.ext (by simp [hrq]) (by simp)
  have he := congrArg Complex.re (hu.2.2.1 _ hp h)
  simp only [neg_re, conj_re] at he
  have hrx : (X q).re = 0 := by linarith
  change (w X q).im = 0
  simp [w, z, exp_im, hrx]
theorem im_w_radial_nonneg {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) π)
    (hr : r ∈ Ioc (0 : ℝ) 1) : 0 ≤ (w X (radial t r)).im := by
  rcases hr.2.eq_or_lt with he | hl
  · simpa [he, radial] using hX.im_w_of_real ht
  rcases ht.1.eq_or_lt with he | hp
  · rw [← he, ofReal_zero, hX.im_w_radial_zero_angle ⟨hr.1, hl⟩]
  rcases ht.2.eq_or_lt with he | ht'
  · rw [he, hX.w_radial_pi hr]
    simp
  have hlog : ContinuousOn Real.log (Icc r 1) :=
    Real.continuousOn_log.mono fun _ hs => (hr.1.trans_le hs.1).ne'
  have hg : ContinuousOn (radial t) (Icc r 1) :=
    continuousOn_const.sub ((continuous_ofReal.comp_continuousOn hlog).mul continuousOn_const)
  have hm : MapsTo (radial t) (Icc r 1) (closure Krzyz.Slit.upper) := by
    intro s hs
    rw [Krzyz.Slit.upper, closure_setOfPred_lt_im]
    exact radial_real_nonneg ⟨hr.1.trans_le hs.1, hs.2⟩
  have hc : ContinuousOn (fun s => (w X (radial t s)).im) (Icc r 1) :=
    continuous_im.comp_continuousOn
      (continuous_exp.comp_continuousOn (continuousOn_const.mul (hX.cont.comp hg hm)))
  have h1 : 0 ≤ (w X (radial t 1)).im := by
    simpa [radial] using hX.im_w_of_real ht
  by_contra! hn
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hr.2 hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hn.le, h1⟩)
  exact hX.im_w_radial_ne_zero ⟨hp, ht'⟩ ⟨hr.1.trans_le hs.1, hs.2⟩ he
end ModelInverse
end Krzyz.Abel
end

-- === MOD 103: Krzyz.VBounds ===
noncomputable section
open Set MeasureTheory Real
open Complex (I)
namespace Krzyz.Abel
variable {X : ℂ → ℂ}
private lemma radius_mem (y : ℝ) (hy : 0 ≤ y) : exp (-y) ∈ Ioc (0 : ℝ) 1 :=
  ⟨exp_pos _, exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩
private lemma radius_product {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : r * t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hr.1 ht.1, (mul_le_of_le_one_left ht.1 hr.2).trans ht.2⟩
private lemma radial_upper {q : ℂ} (hq : 0 ≤ q.im) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ (radial q t).im := by
  rw [radial, Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re]
  exact sub_nonneg.mpr ((log_nonpos ht.1.le ht.2).trans hq)
private lemma radius_radial (q : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖z (radial q t)‖ = exp (-q.im) * t := by
  rw [z, Complex.norm_exp, Complex.I_mul_re, radial, Complex.sub_im,
    Complex.mul_I_im, Complex.ofReal_re, neg_sub, sub_eq_add_neg,
    add_comm, exp_add, exp_log ht]
private lemma pi_radial (y : ℝ) {t : ℝ} (ht : 0 < t) :
    radial ((π : ℂ) + y * I) t = radial (π : ℂ) (exp (-y) * t) := by
  rw [radial, radial, log_mul (exp_pos _).ne' ht.ne', log_exp,
    Complex.ofReal_add, Complex.ofReal_neg]
  ring
private lemma z_pi_height (y : ℝ) :
    z ((π : ℂ) + y * I) = -(exp (-y) : ℂ) := by
  rw [z, mul_add, mul_comm I (π : ℂ), ← mul_assoc, mul_comm I (y : ℂ),
    mul_assoc, Complex.I_mul_I, mul_neg_one, Complex.exp_add,
    Complex.exp_pi_mul_I, Complex.ofReal_exp, Complex.ofReal_neg, neg_one_mul]
private lemma upper_height (x y : ℝ) (hy : 0 ≤ y) :
    0 ≤ ((x : ℂ) + y * I).im := by simp [hy]
section Ray
variable
    (hv : ∀ q : ℂ, 0 ≤ q.im → v X q = (Real.exp 1 : ℂ) / 2 * z q +
      ∫ t in (0 : ℝ)..1, w X (radial q t))
    (hwπ : ∀ t ∈ Ioc (0 : ℝ) 1, w X (radial (π : ℂ) t) = -(U X t : ℂ))
include hv hwπ in
private lemma v_pi_height (y : ℝ) (hy : 0 ≤ y) :
    v X ((π : ℂ) + y * I) =
      -↑(exp 1 / 2 * exp (-y) + ∫ t in (0 : ℝ)..1, U X (exp (-y) * t)) := by
  have heq : (∫ t in (0 : ℝ)..1, w X (radial ((π : ℂ) + y * I) t)) =
      ∫ t in (0 : ℝ)..1, -(U X (exp (-y) * t) : ℂ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    dsimp only
    rw [pi_radial y ht.1]
    have hr := radius_mem y hy
    exact hwπ _ ⟨mul_pos hr.1 ht.1, (mul_le_of_le_one_left ht.1.le hr.2).trans ht.2.le⟩
  rw [hv _ (upper_height π y hy), z_pi_height, heq,
    intervalIntegral.integral_neg, intervalIntegral.integral_ofReal,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring
include hv hwπ in
private lemma integral_U (hX : ModelInverse X) :
    (∫ t in (0 : ℝ)..1, U X t) = exp 1 / 2 - 1 := by
  have heq := v_pi_height hv hwπ 0 le_rfl
  simp only [Complex.ofReal_zero, zero_mul, add_zero, neg_zero, exp_zero, mul_one,
    one_mul, v, V, hX.pi, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    sin_pi, cos_pi, Complex.ofReal_neg, Complex.ofReal_one, zero_sub] at heq
  have hr := congrArg Complex.re heq
  simp only [mul_neg_one, neg_neg, Complex.I_mul_re, Complex.sub_im,
    Complex.I_mul_im, Complex.I_im, Complex.ofReal_re, Complex.neg_re] at hr
  linarith
end Ray
private lemma radial_U_integrable (hc : ContinuousOn (U X) (Icc 0 1))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t => U X (r * t)) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    (hc.comp (continuousOn_id.const_mul r) (fun _ ht => radius_product hr ht))
private lemma radial_U_lower (hU0 : U X 0 = 0)
    (hc : ContinuousOn (U X) (Icc 0 1))
    (hm : MonotoneOn (fun r => quotient (U X r)) (Icc 0 1))
    (hid : ∀ r ∈ Icc (0 : ℝ) 1, U X r = r * quotient (U X r))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    C * r ≤ exp 1 / 2 * r + ∫ t in (0 : ℝ)..1, U X (r * t) := by
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1, r * exp (-1) * t ≤ U X (r * t) := by
    intro t ht
    have hrt := radius_product hr ht
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h := hm h0 hrt hrt.1
    simp only [hU0, quotient, zero_sub, add_zero, div_one] at h
    rw [hid _ hrt, mul_right_comm]
    exact mul_le_mul_of_nonneg_left h hrt.1
  have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on zero_le_one
    (hi.const_mul (r * exp (-1))) (radial_U_integrable hc hr) hstep
  rw [intervalIntegral.integral_const_mul, integral_id] at hle
  rw [C, cosh_eq]
  linarith
private lemma radial_U_upper (hU0 : U X 0 = 0)
    (hc : ContinuousOn (U X) (Icc 0 1))
    (hcv : ConvexOn ℝ (Icc 0 1) (fun r => quotient (U X r)))
    (hid : ∀ r ∈ Icc (0 : ℝ) 1, U X r = r * quotient (U X r))
    (h1 : (∫ t in (0 : ℝ)..1, U X t) = exp 1 / 2 - 1)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    exp 1 / 2 * r + (∫ t in (0 : ℝ)..1, U X (r * t)) ≤
      C * r + (exp 1 - 1 - C) * r ^ 2 := by
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1,
      U X (r * t) ≤ r * (1 - r) * exp (-1) * t + r ^ 2 * U X t := by
    intro t ht
    have hrt := radius_product hr ht
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h := hcv.2 h0 ht (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, hU0, quotient,
      zero_sub, add_zero, div_one] at h
    rw [hid _ hrt]
    refine (mul_le_mul_of_nonneg_left h hrt.1).trans_eq ?_
    conv_rhs => rw [hid _ ht, quotient]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have ha := hi.const_mul (r * (1 - r) * exp (-1))
  have hb := (hc.intervalIntegrable_of_Icc zero_le_one (μ := volume)).const_mul (r ^ 2)
  have hle := intervalIntegral.integral_mono_on zero_le_one
    (radial_U_integrable hc hr) (ha.add hb) hstep
  rw [intervalIntegral.integral_add ha hb, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, h1] at hle
  rw [C, cosh_eq]
  linarith
theorem bounds_V (hX : ModelInverse X)
    (hv : ∀ q : ℂ, 0 ≤ q.im → v X q = (Real.exp 1 : ℂ) / 2 * z q +
      ∫ t in (0 : ℝ)..1, w X (radial q t))
    (hw : ∀ q : ℂ, 0 ≤ q.im → ‖w X q‖ ≤ U X ‖z q‖)
    (hwπ : ∀ t ∈ Ioc (0 : ℝ) 1, w X (radial (π : ℂ) t) = -(U X t : ℂ))
    (hU0 : U X 0 = 0)
    (hc : ContinuousOn (U X) (Icc 0 1))
    (hm : MonotoneOn (fun r => quotient (U X r)) (Icc 0 1))
    (hcv : ConvexOn ℝ (Icc 0 1) (fun r => quotient (U X r)))
    (hid : ∀ r ∈ Icc (0 : ℝ) 1, U X r = r * quotient (U X r)) :
    Bounds (V X) := by
  constructor
  · intro x y hy
    let q : ℂ := (x : ℂ) + y * I
    have hq : 0 ≤ q.im := upper_height x y hy
    have him : q.im = y := by simp [q]
    have hr : exp (-y) ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (radius_mem y hy)
    have hnorm : ‖(exp 1 : ℂ) / 2 * z q‖ = exp 1 / 2 * exp (-y) := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
        z, Complex.norm_exp, Complex.I_mul_re, him]
      simp
    have hle : ‖∫ t in (0 : ℝ)..1, w X (radial q t)‖ ≤
        ∫ t in (0 : ℝ)..1, U X (exp (-y) * t) := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
        (radial_U_integrable hc hr)
      apply Filter.Eventually.of_forall
      intro t ht
      have h := hw _ (radial_upper hq ht)
      rw [radius_radial q ht.1, him] at h
      exact h
    have he : exp (-2 * y) = exp (-y) ^ 2 := by
      rw [sq, ← exp_add]
      congr 1
      ring
    change ‖V X q‖ ≤ majorant y
    have hV : ‖V X q‖ = ‖v X q‖ := by rw [v, norm_mul, Complex.norm_I, one_mul]
    rw [hV, hv _ hq, majorant, he]
    exact (norm_add_le _ _).trans ((add_le_add hnorm.le hle).trans
      (radial_U_upper hU0 hc hcv hid (integral_U hv hwπ hX) hr))
  · intro y hy
    have h := congrArg Complex.im (v_pi_height hv hwπ y hy)
    simpa only [v, Complex.I_mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero] using h
  · intro y hy
    have h := congrArg Complex.re (v_pi_height hv hwπ y hy)
    simp only [v, Complex.I_mul_re, Complex.neg_re, Complex.ofReal_re, neg_inj] at h
    rw [h]
    exact radial_U_lower hU0 hc hm hid (Ioc_subset_Icc_self (radius_mem y hy))
theorem sin_re_lower
    (hv : ∀ q : ℂ, 0 ≤ q.im → v X q = (Real.exp 1 : ℂ) / 2 * z q +
      ∫ t in (0 : ℝ)..1, w X (radial q t))
    (hint : ∀ q : ℂ, 0 ≤ q.im →
      IntervalIntegrable (fun t : ℝ => w X (radial q t)) volume 0 1)
    (hwim : ∀ t ∈ Icc (0 : ℝ) π, ∀ r ∈ Ioc (0 : ℝ) 1,
      0 ≤ (w X (radial t r)).im) :
    ∀ t ∈ Icc (0 : ℝ) π, exp 1 / 2 * sin t ≤ (Complex.sin (X t)).re := by
  intro t ht
  have ht0 : 0 ≤ (t : ℂ).im := by simp
  have hn : 0 ≤ (∫ r in (0 : ℝ)..1, w X (radial t r)).im := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcomm : (∫ r in Ioc (0 : ℝ) 1, (w X (radial t r)).im) =
        (∫ r in Ioc (0 : ℝ) 1, w X (radial t r)).im := integral_im (hint t ht0).1
    rw [← hcomm]
    apply integral_nonneg_of_ae
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
      (fun r hr => hwim t ht r hr))
  have hvim : (v X t).im = (Complex.sin (X t)).re := by
    rw [v, Complex.I_mul_im, V, Complex.sub_re, Complex.sub_re,
      ← Complex.ofReal_cos, mul_assoc, ← Complex.ofReal_mul, Complex.I_mul_re,
      Complex.ofReal_im, neg_zero, sub_zero, Complex.I_re, sub_zero]
  have hz : ((exp 1 : ℂ) / 2 * z t).im = exp 1 / 2 * sin t := by
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_div, Complex.mul_im,
      Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re, z, Complex.exp_im,
      Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_im, neg_zero, exp_zero,
      one_mul, Complex.ofReal_re]
  rw [← hvim, hv t ht0, Complex.add_im, hz]
  exact le_add_of_nonneg_right hn
end Krzyz.Abel
end

-- === MOD 104: Krzyz.ModelMean ===
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped Interval
open Krzyz.Slit (upper)
namespace Krzyz.Abel
private theorem horizontal_mean_eq (F : ℂ → ℂ)
    (hd : DiffContOnCl ℂ F Krzyz.Slit.upper) (p : ℝ)
    (hper : ∀ q ∈ closure Krzyz.Slit.upper, F (q + p) = F q)
    (Y : ℝ) (hY : 0 ≤ Y) :
    (∫ t : ℝ in (0 : ℝ)..p, F (t : ℂ)) =
      ∫ t : ℝ in (0 : ℝ)..p, F ((t : ℂ) + (Y : ℂ) * I) := by
  have hclosed : (⟨(0 : ℝ), 0⟩ : ℂ) ∈ closure Krzyz.Slit.upper := by
    rw [Krzyz.Slit.upper, closure_setOfPred_lt_im]
    simp
  have hbox : ([[((0 : ℂ)).re, (((p : ℂ) + (Y : ℂ) * I)).re]] ×ℂ
      [[((0 : ℂ)).im, (((p : ℂ) + (Y : ℂ) * I)).im]]) ⊆ closure Krzyz.Slit.upper := by
    intro q hq
    rw [Krzyz.Slit.upper, closure_setOfPred_lt_im]
    have hv : q.im ∈ uIcc (0 : ℝ) Y := by simpa using hq.2
    rw [uIcc_of_le hY] at hv
    exact hv.1
  have hrect := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    F (0 : ℂ) ((p : ℂ) + (Y : ℂ) * I)
    (hd.continuousOn.mono hbox) (hd.differentiableOn.mono (by
      intro q hq
      change 0 < q.im
      have hv : q.im ∈ Ioo (min (0 : ℝ) Y) (max (0 : ℝ) Y) := by
        simpa using hq.2
      simpa [min_eq_left hY] using hv.1))
  have hside : (∫ y : ℝ in (0 : ℝ)..Y, F ((p : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ in (0 : ℝ)..Y, F ((0 : ℂ) + (y : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy0 : 0 ≤ y := (by simpa [uIcc_of_le hY] using hy : y ∈ Icc (0 : ℝ) Y).1
    have hq : (y : ℂ) * I ∈ closure Krzyz.Slit.upper := by
      rw [Krzyz.Slit.upper, closure_setOfPred_lt_im]
      simpa using hy0
    simpa [add_comm] using hper ((y : ℂ) * I) hq
  have hrect' :
      (∫ t : ℝ in (0 : ℝ)..p, F (t : ℂ)) -
      (∫ t : ℝ in (0 : ℝ)..p, F ((t : ℂ) + (Y : ℂ) * I)) +
      I * (∫ y : ℝ in (0 : ℝ)..Y, F ((p : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in (0 : ℝ)..Y, F ((0 : ℂ) + (y : ℂ) * I)) = 0 := by
    simpa [smul_eq_mul] using hrect
  rw [hside] at hrect'
  apply sub_eq_zero.mp
  simpa using hrect'
private theorem ModelInverse.diffCont_V {X : ℂ → ℂ} (hm : ModelInverse X) :
    DiffContOnCl ℂ (V X) Krzyz.Slit.upper := by
  have hX : DiffContOnCl ℂ X Krzyz.Slit.upper :=
    ⟨hm.primary.1.differentiableOn, hm.cont⟩
  have hsin : DiffContOnCl ℂ (fun q => Complex.sin (X q)) Krzyz.Slit.upper := by
    have hs : Differentiable ℂ (fun z : ℂ => Complex.sin z) := by fun_prop
    exact hs.comp_diffContOnCl hX
  have hrest : DiffContOnCl ℂ
      (fun q : ℂ => I * (Real.exp 1 : ℂ) * Complex.cos q + I) Krzyz.Slit.upper := by
    have hd : Differentiable ℂ
        (fun q : ℂ => I * (Real.exp 1 : ℂ) * Complex.cos q + I) := by fun_prop
    exact hd.diffContOnCl
  convert hsin.sub hrest using 1
  ext q
  simp only [Pi.sub_apply, V]
  ring
private theorem ModelInverse.periodic_X_closed {X : ℂ → ℂ} (hm : ModelInverse X) :
    ∀ q ∈ closure Krzyz.Slit.upper,
      X (q + (Phase.period 1 : ℂ)) = X q + (Phase.period 1 : ℂ) := by
  have hsub : ∀ q ∈ closure Krzyz.Slit.upper, q + (Phase.period 1 : ℂ) ∈ closure Krzyz.Slit.upper := by
    intro q hq
    rw [Krzyz.Slit.upper, closure_setOfPred_lt_im] at hq ⊢
    simpa using hq
  have hEq : Set.EqOn (fun q : ℂ => X (q + (Phase.period 1 : ℂ)))
      (fun q => X q + (Phase.period 1 : ℂ)) Krzyz.Slit.upper := by
    intro q hq
    exact (hm.primary.2 q hq).2.2.2
  have hc₁ : ContinuousOn (fun q : ℂ => X (q + (Phase.period 1 : ℂ)))
      (closure Krzyz.Slit.upper) :=
    hm.cont.comp (continuous_id.add_const _).continuousOn hsub
  have hc₂ : ContinuousOn (fun q : ℂ => X q + (Phase.period 1 : ℂ))
      (closure Krzyz.Slit.upper) := hm.cont.add continuousOn_const
  exact hEq.of_subset_closure hc₁ hc₂ subset_closure subset_rfl
private theorem ModelInverse.periodic_V_closed {X : ℂ → ℂ} (hm : ModelInverse X) :
    ∀ q ∈ closure Krzyz.Slit.upper,
      V X (q + (Phase.period 1 : ℂ)) = V X q := by
  intro q hq
  have hX := hm.periodic_X_closed q hq
  unfold V
  rw [hX]
  simp [Phase.period, Complex.sin_add_two_pi, Complex.cos_add_two_pi]
private theorem majorant_tendsto_zero : Tendsto majorant atTop (𝓝 0) := by
  have h₁ : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h₂ : Tendsto (fun y : ℝ => Real.exp (-(2 * y))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id)
  have h := (h₁.const_mul C).add (h₂.const_mul (Real.exp 1 - 1 - C))
  have h' : Tendsto (fun y : ℝ => C * Real.exp (-y) +
      (Real.exp 1 - 1 - C) * Real.exp (-(2*y))) atTop (𝓝 0) := by
    simpa using h
  change Tendsto (fun y : ℝ => C * Real.exp (-y) +
    (Real.exp 1 - 1 - C) * Real.exp (-2*y)) atTop (𝓝 0)
  convert h' using 1
  funext y
  congr 2
  ring_nf
theorem ModelInverse.mean_V_zero {X : ℂ → ℂ} (hm : ModelInverse X)
    (hb : Bounds (V X)) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi, V X (t : ℂ)) = 0 := by
  let p : ℝ := Phase.period 1
  have hEq (Y : ℝ) (hY : 0 ≤ Y) :
      (∫ t : ℝ in (0 : ℝ)..p, V X (t : ℂ)) =
        ∫ t : ℝ in (0 : ℝ)..p, V X ((t : ℂ) + (Y : ℂ) * I) :=
    horizontal_mean_eq (V X) hm.diffCont_V p hm.periodic_V_closed Y hY
  have hBound (Y : ℝ) (hY : 0 ≤ Y) :
      ‖∫ t : ℝ in (0 : ℝ)..p, V X (t : ℂ)‖ ≤ majorant Y * |p| := by
    rw [hEq Y hY]
    simpa only [sub_zero] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := p) (fun t _ => hb.norm t Y hY))
  have hlim : Tendsto (fun Y : ℝ => majorant Y * |p|) atTop (𝓝 0) := by
    simpa using majorant_tendsto_zero.mul_const |p|
  have hle : ‖∫ t : ℝ in (0 : ℝ)..p, V X (t : ℂ)‖ ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono fun Y hY => hBound Y hY)
  have hz : (∫ t : ℝ in (0 : ℝ)..p, V X (t : ℂ)) = 0 :=
    norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  simpa only [p, Phase.period, Nat.cast_one, mul_one] using hz
theorem ModelInverse.sine_mean {X : ℂ → ℂ} (hm : ModelInverse X)
    (hb : Bounds (V X)) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (Complex.sin (X t)).im / Real.exp 1 - Real.cos t) =
      2 * Real.pi / Real.exp 1 := by
  let p : ℝ := 2 * Real.pi
  have hclose (t : ℝ) : (t : ℂ) ∈ closure Krzyz.Slit.upper := by
    rw [Krzyz.Slit.upper, closure_setOfPred_lt_im]
    simp
  have hc : Continuous (fun t : ℝ => V X (t : ℂ)) := by
    exact hm.diffCont_V.continuousOn.comp_continuous continuous_ofReal hclose
  have hInt : IntervalIntegrable (fun t : ℝ => V X (t : ℂ)) volume 0 p :=
    hc.intervalIntegrable 0 p
  have hIm : IntervalIntegrable (fun t : ℝ => (V X (t : ℂ)).im) volume 0 p :=
    (Complex.continuous_im.comp hc).intervalIntegrable 0 p
  have hIm0 : (∫ t : ℝ in (0 : ℝ)..p, (V X (t : ℂ)).im) = 0 := by
    have he := intervalIntegral.intervalIntegral_im hInt
    simp only [RCLike.im_eq_complex_im] at he
    rw [he, hm.mean_V_zero hb]
    rfl
  have hpoint (t : ℝ) :
      (Complex.sin (X t)).im / Real.exp 1 - Real.cos t =
        (V X (t : ℂ)).im * (Real.exp 1)⁻¹ + (Real.exp 1)⁻¹ := by
    have he : (V X (t : ℂ)).im =
        (Complex.sin (X t)).im - Real.exp 1 * Real.cos t - 1 := by
      simp only [V, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re,
        Complex.cos_ofReal_im, zero_mul, one_mul, zero_add]
      ring
    rw [he]
    field_simp [Real.exp_ne_zero]
    ring
  calc
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (Complex.sin (X t)).im / Real.exp 1 - Real.cos t) =
      ∫ t : ℝ in (0 : ℝ)..p,
        (V X (t : ℂ)).im * (Real.exp 1)⁻¹ + (Real.exp 1)⁻¹ := by
        congr 1
        funext t
        exact hpoint t
    _ = (∫ t : ℝ in (0 : ℝ)..p, (V X (t : ℂ)).im) *
        (Real.exp 1)⁻¹ + (∫ _t : ℝ in (0 : ℝ)..p, (Real.exp 1)⁻¹) := by
        rw [intervalIntegral.integral_add (hIm.mul_const _) intervalIntegrable_const,
          intervalIntegral.integral_mul_const]
    _ = 2 * Real.pi / Real.exp 1 := by
      rw [hIm0, intervalIntegral.integral_const]
      simp [p, div_eq_mul_inv]
end Krzyz.Abel
end

-- === MOD 105: Krzyz.ModelBounds ===
noncomputable section
open Set Real
namespace Krzyz.Abel.ModelInverse
variable {X : ℂ → ℂ} (hX : ModelInverse X)
include hX
theorem v_integral {q : ℂ} (hq : 0 ≤ q.im) :
    v X q = (exp 1 : ℂ) / 2 * z q + ∫ t in (0 : ℝ)..1, w X (radial q t) :=
  radial_integral hX (fun _ hp => hX.w_eq hp) (fun _ hp => hX.norm_w_le hp) hq
theorem norm_w_le_U {q : ℂ} (hq : 0 ≤ q.im) : ‖w X q‖ ≤ U X ‖z q‖ := by
  have hz : ‖z q‖ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨norm_nonneg _, ?_⟩
    rw [z, Complex.norm_exp, Complex.I_mul_re, exp_le_one_iff]
    exact neg_nonpos.mpr hq
  have hw : ‖w X q‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hX.norm_w_le_one hq⟩
  apply (strictMonoOn_T.le_iff_le hw (hX.U_mem hz)).mp
  rw [hX.T_U hz]
  exact hX.T_norm_w_le hq
theorem bounds : Bounds (V X) := by
  have hu : ∀ r ∈ Icc (0 : ℝ) 1, U X r ∈ Icc (0 : ℝ) 1 := fun _ hr => hX.U_mem hr
  have ht : ∀ r ∈ Icc (0 : ℝ) 1, T (U X r) = r := fun _ hr => hX.T_U hr
  exact bounds_V hX (fun _ hq => hX.v_integral hq) (fun _ hq => hX.norm_w_le_U hq)
    (fun _ hr => hX.w_radial_pi hr) (by simp [U]) (continuousOn_u hu ht)
    (monotoneOn_quotient_u hu ht) (convexOn_quotient_u hu ht)
    (fun _ hr => u_eq_mul_quotient ht hr)
theorem sine_lower :
    ∀ t ∈ Icc (0 : ℝ) π, exp 1 / 2 * sin t ≤ (Complex.sin (X t)).re :=
  sin_re_lower (fun _ hq => hX.v_integral hq)
    (fun _ hq => intervalIntegrable_w_radial hX hq)
    (fun _ ht _ hr => hX.im_w_radial_nonneg ht hr)
theorem regular_V : DiffContOnCl ℂ (V X) Krzyz.Slit.upper := by
  have hx : DiffContOnCl ℂ X Krzyz.Slit.upper := ⟨hX.primary.1.differentiableOn, hX.cont⟩
  have hc := Complex.differentiable_cos.const_mul (Complex.I * (exp 1 : ℂ))
  exact ((Complex.differentiable_sin.comp_diffContOnCl hx).sub hc.diffContOnCl).sub
    (differentiable_const Complex.I).diffContOnCl
end Krzyz.Abel.ModelInverse
end

-- === MOD 106: Krzyz.AbelEstimate ===
noncomputable section
open Real Set MeasureTheory
open Krzyz.Profile (R R_pos R_lt_pi)
namespace Krzyz.Abel
variable {s p : ℝ → ℝ} {b : ℝ}
lemma intervalIntegrable_k (hc : Continuous s) (hb : R ≤ b) :
    IntervalIntegrable (fun t => s t * k b t) volume R b := by
  have hd : ContinuousOn (fun t => s t * (b + 4) / (t + 4)) (Icc R b) :=
    (hc.continuousOn.mul continuousOn_const).div (by fun_prop)
      (fun t ht => ne_of_gt (by linarith [R_pos, ht.1]))
  convert! AbelPrefix.intervalIntegrable_div_sqrt_sub hb hd using 1
  ext t
  unfold k
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
lemma J_pos_initial (hs : Continuous s) (hp : Continuous p)
    (hl : R < b) (hr : b ≤ 2 * π)
    (hsp : ∀ t ∈ Ioc R (2 * π), p t < s t) :
    0 < J s p b := by
  rw [J, intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]
  have hpos (t : ℝ) (ht : t ∈ Ioo R b) : 0 < (s t - p t) * k b t := by
    have he := sub_pos.mpr (hsp t ⟨ht.1, ht.2.le.trans hr⟩)
    have ht₀ := R_pos.trans ht.1
    have hb₀ := R_pos.trans hl
    have hd := sub_pos.mpr ht.2
    unfold k
    positivity
  have hi : IntegrableOn (fun t => (s t - p t) * k b t) (Ioo R b) := by
    have h := intervalIntegrable_iff.mp (intervalIntegrable_k (hs.sub hp) hl.le)
    exact h.mono_set (Ioo_subset_Ioc_self.trans Ioc_subset_uIoc)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hpos t ht).le) hi).mpr ?_
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hl)).trans_le
    (measure_mono fun t ht => ⟨(hpos t ht).ne', ht⟩)
theorem J_pos {X : ℂ → ℂ} (hX : ModelInverse X)
    (hs : Continuous s) (hc : Continuous p) (ho : Function.Odd p)
    (hp : Function.Periodic p (2 * π)) (hval : ∀ t : ℝ, (Complex.sin (X t)).re = p t)
    (hu : ∀ t ∈ Icc 0 π, p t ≤ 3/2 * t)
    (hint : (∫ t in R..π, p t) = 1 - log 2)
    (hslo : ∀ t ∈ Ici R, 2/t + 2/t^3 ≤ s t)
    (hat : p R = s R) (hsp : ∀ t ∈ Ioc R (2*π), p t < s t)
    (hb : R < b) : 0 < J s p b := by
  rcases le_total b (2 * π) with h | h
  · exact J_pos_initial hs hc hb h hsp
  have hcomp (t) (ht : t ∈ Icc R π) : p t ≤ s t := by
    rcases ht.1.eq_or_lt with rfl | hR
    · exact hat.le
    exact (hsp t ⟨hR, ht.2.trans (by linarith [pi_pos])⟩).le
  have hj := J_lower h hs.continuousOn hc.continuousOn
    (fun _ ht => hslo _ ht.1) hcomp hint positive_correction_gt
  rcases le_total b 7.5 with he | he
  · have hl : ∀ t ∈ Icc 0 π, exp 1 / 2 * sin t ≤ p t :=
      fun t ht => (hX.sine_lower t ht).trans_eq (hval t)
    have hw := neg_integral_p_short hc ho hp hl hu ⟨h, by linarith⟩
    have hf := (F_two_pi_gt F_eq).trans_le (strictMonoOn_F.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h)
    linarith
  have hh (t : ℝ) : (V X t).re = p t := by
    simp only [V, Complex.sub_re, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_cos, hval, Complex.ofReal_im, Complex.I_re]
    ring
  have hw := trace_weight_lt hX.regular_V hX.bounds hh he
  have hπ : 2 * π ≤ 7.5 := by linarith [Real.pi_lt_d2]
  have hf := (F_75_gt F_eq).trans_le
    (strictMonoOn_F.monotoneOn (mem_Ici.mpr hπ) (mem_Ici.mpr h) he)
  linarith
end Krzyz.Abel
end

-- === MOD 107: Krzyz.ProfileAbel ===
noncomputable section
open Set Real
open scoped ComplexConjugate
namespace Krzyz.Profile
open Phase
variable {g : Graph atoms 1} (s : g.SlitData (-(π/2)) 0 (π/2) 0)
    {X : ℂ → ℂ} {t b : ℝ}
public def primarySine (g : Graph atoms 1) (t : ℝ) := (Complex.sin (g.X₀ t)).re
public def slitSine (t : ℝ) := (Complex.sin (s.Z t)).re
theorem L_sine (t : ℝ) :
    L s t = (slitSine s t - primarySine g t) / exp 1 := rfl
lemma primarySine_cont (g : Graph atoms 1) : Continuous (primarySine g) :=
  Complex.continuous_re.comp (Complex.continuous_sin.comp g.X₀_continuous)
lemma slitSine_cont : Continuous (slitSine s) :=
  Complex.continuous_re.comp (Complex.continuous_sin.comp s.continuous_trace)
lemma primarySine_odd (g : Graph atoms 1) : Function.Odd (primarySine g) := by
  intro t
  simp only [primarySine, X₀_odd, Complex.sin_neg, Complex.sin_conj, Complex.neg_re,
    Complex.conj_re]
lemma primarySine_periodic (g : Graph atoms 1) : Function.Periodic (primarySine g) (2 * π) := by
  intro t
  simp only [primarySine, X₀_translate, Complex.sin_add_two_pi]
lemma primarySine_deriv (g : Graph atoms 1) (t : ℝ) :
    HasDerivAt (primarySine g) ((Complex.cos (g.X₀ t)).re - 1) t := by
  have hs := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sin_X₀ g t)
  simp only [Complex.reCLM_apply, Complex.sub_re, Complex.one_re] at hs
  exact hs
theorem primarySine_upper (g : Graph atoms 1) :
    ∀ t ∈ Icc 0 π, primarySine g t ≤ 3/2 * t := by
  refine Abel.upper_of_deriv_le (primarySine_cont g) (primarySine_odd g)
    (fun t _ => (primarySine_deriv g t).differentiableAt.differentiableWithinAt) ?_
  intro t _
  rw [(primarySine_deriv g t).deriv]
  exact p_slope_le (by rw [g.X₀_value]; exact Complex.ofReal_im t)
lemma slitSine_lower (ht : R ≤ t) : 2/t + 2/t^3 ≤ slitSine s t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    have he : R = π / 2 + cot (π / 4) := by
      have h : cot (π / 4) = 1 := by
        rw [cot_eq_cos_div_sin, cos_pi_div_four, sin_pi_div_four, div_self (by positivity)]
      rw [h]
      unfold R
      ring
    have hv : slitSine s R = sin (π/2) := by
      rw [← slit_χ_right g, slitSine, s.boundary _ ⟨s.order.le, le_rfl⟩,
        Complex.sin_conj, Complex.conj_re, Graph.X₀, g.χ.symm_apply_apply,
        graphPoint, s.arc.zeroRight]
      simp
    rw [hv]
    exact Abel.sin_lower le_rfl (by positivity) le_rfl (by
      rw [show π/2/2 = π/4 by ring]; exact he)
  obtain ⟨hz, hx, he⟩ := Z_right s h
  rw [slitSine, sin_re, hz, Real.cosh_zero, mul_one]
  exact Abel.sin_lower ht hx.1 hx.2.le he
theorem primarySine_integral
    (hgap : ∀ t ∈ Icc R π, (g.X₀ t).im = 0 ∧ (g.X₀ t).re ∈ Icc (π/2) π ∧
      t = (g.X₀ t).re + cot ((g.X₀ t).re / 2)) :
    (∫ t in R..π, primarySine g t) = 1 - log 2 := by
  apply Abel.integral_p (X := fun t => (g.X₀ t).re) (fun _ ht => (hgap _ ht).2.1)
    (fun _ ht => (hgap _ ht).2.2)
  intro t ht
  rw [primarySine, sin_re, (hgap _ ht).1, Real.cosh_zero, mul_one]
lemma sine_at_R : primarySine g R = slitSine s R := by
  have h := L_zero s (t := R) ⟨by linarith [R_pos], le_rfl⟩
  rw [L_sine] at h
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (Real.exp_pos 1).ne')).symm
lemma sine_lt (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t)
    (ht : t ∈ Ioc R (2 * π)) : primarySine g t < slitSine s t := by
  rcases le_total t π with h|h
  · have hR : R ≤ 2 * π - R + 3 / 10 := by linarith [R_lt_pi]
    have hp := L_increasing s ⟨le_rfl, hR⟩
      ⟨ht.1.le, by linarith [R_lt_pi]⟩ ht.1
    rw [L_zero s (t := R) ⟨by linarith [R_pos], le_rfl⟩, L_sine] at hp
    exact sub_pos.mp ((div_pos_iff_of_pos_right (exp_pos 1)).mp hp)
  have ht₀ : 0 < t := pi_pos.trans_le h
  have hpos : 0 < slitSine s t :=
    (show 0 < 2/t + 2/t^3 by positivity).trans_le (slitSine_lower s ht.1.le)
  have ht' : 2*π - t ∈ Icc 0 π := ⟨by linarith [ht.2], by linarith⟩
  have hp := hX.sine_lower _ ht'
  rw [htX] at hp
  have ha : 0 ≤ primarySine g (2 * π - t) :=
    (mul_nonneg (by positivity) (sin_nonneg_of_mem_Icc ht')).trans hp
  rw [show 2*π - t = -t + 2*π by ring, primarySine_periodic, primarySine_odd] at ha
  exact (neg_nonneg.mp ha).trans_lt hpos
theorem J_pos (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t)
    (hgap : ∀ t ∈ Icc R π, (g.X₀ t).im = 0 ∧ (g.X₀ t).re ∈ Icc (π/2) π ∧
      t = (g.X₀ t).re + cot ((g.X₀ t).re / 2)) (hb : R < b) :
    0 < Abel.J (slitSine s) (primarySine g) b :=
  Abel.J_pos hX (slitSine_cont s) (primarySine_cont g) (primarySine_odd g)
    (primarySine_periodic g) (fun t => by rw [htX]; rfl) (primarySine_upper g)
    (primarySine_integral hgap) (fun _ ht => slitSine_lower s ht)
    (sine_at_R s) (fun _ ht => sine_lt s hX htX ht) hb
theorem abel_positive (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t)
    (hgap : ∀ t ∈ Icc R π, (g.X₀ t).im = 0 ∧ (g.X₀ t).re ∈ Icc (π/2) π ∧
      t = (g.X₀ t).re + cot ((g.X₀ t).re / 2)) (hb : R < b) :
    0 < AbelPrefix.transform (fun t => L s t / (t + 4)) R b := by
  have he : Abel.J (slitSine s) (primarySine g) b = ((b + 4) * exp 1) *
      AbelPrefix.transform (fun t => L s t / (t + 4)) R b := by
    rw [Abel.J, AbelPrefix.transform, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Abel.k, L_sine]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp
  have hp := J_pos s hX htX hgap hb
  rw [he] at hp
  have hb' := R_pos.trans hb
  exact pos_of_mul_pos_right hp (by positivity)
end Krzyz.Profile
end

-- === MOD 108: Krzyz.Representatives ===
noncomputable section
open Set
namespace Krzyz.Phase.Graph
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} (g : Graph a n)
lemma χ_add_zsmul (x : ℝ) (k : ℤ) :
    g.χ (x + k • period n) = g.χ x + k • period n := by
  have hp : Function.Periodic (fun t => g.χ t - t) (period n) := by
    intro t
    simp only [g.translate, add_sub_add_right_eq_sub]
  have he := hp.zsmul k x
  linarith
lemma χ_symm_add_zsmul (q : ℝ) (k : ℤ) :
    g.χ.symm (q + k • period n) = g.χ.symm q + k • period n := by
  apply g.χ.injective
  rw [g.χ.apply_symm_apply, g.χ_add_zsmul, g.χ.apply_symm_apply]
lemma χ_symm_sub_zsmul (q : ℝ) (k : ℤ) :
    g.χ.symm (q - k • period n) = g.χ.symm q - k • period n := by
  simpa only [neg_smul, sub_eq_add_neg] using g.χ_symm_add_zsmul q (-k)
lemma X₀_add_zsmul (q : ℝ) (k : ℤ) :
    g.X₀ (q + k • period n) = g.X₀ q + ↑(k • period n) := by
  simp only [X₀, g.χ_symm_add_zsmul, graphPoint, g.per.zsmul k _, Complex.ofReal_add]
  ring
lemma X₀_im_periodic : Function.Periodic (fun q => (g.X₀ q).im) (period n) := by
  intro q
  have h := g.X₀_add_zsmul q 1
  simp only [one_smul] at h
  simp [h]
public structure Reps (g : Graph a n) where
  cut : ℝ
  zero : g.w cut = 0
  l : Fin N → ℝ
  u : Fin N → ℝ
  r : Fin N → ℝ
  arc : ∀ i, Arc a n g.w (l i) (u i) (r i)
  node : ∀ i, a.node i * lift n (u i) = 1
  left : ∀ i, cut ≤ l i
  right : ∀ i, r i ≤ cut + period n
lemma exists_zero : ∃ cut, g.w cut = 0 := by
  by_cases h : 0 < g.w 0
  · obtain ⟨l, u, r, ha, -⟩ := g.cover h
    exact ⟨l, ha.zeroLeft⟩
  · exact ⟨0, le_antisymm (not_lt.mp h) (g.nonneg _)⟩
theorem exists_reps_at {cut : ℝ} (hz : g.w cut = 0) : ∃ s : g.Reps, s.cut = cut := by
  have hp (i : Fin N) : ∃ l u r : ℝ, Arc a n g.w l u r ∧ a.node i * lift n u = 1 ∧
      cut ≤ l ∧ r ≤ cut + period n := by
    have hu : ‖(a.node i)⁻¹‖ = 1 := by rw [norm_inv, a.unit, inv_one]
    obtain ⟨u, huc, hlift⟩ := exists_lift_Ico g.hn cut hu
    have he : a.node i * lift n u = 1 := by
      rw [hlift, mul_inv_cancel₀]
      exact norm_ne_zero_iff.mp (by rw [a.unit]; exact one_ne_zero)
    obtain ⟨l, r, ha⟩ := g.arc_at (not_regularAt_iff.mpr ⟨i, he⟩)
    refine ⟨l, u, r, ha, he, ?_, ?_⟩
    · exact le_of_not_gt fun h => (ha.positive _ ⟨h, huc.1.trans_lt ha.right⟩).ne' hz
    · exact le_of_not_gt fun h =>
        (ha.positive _ ⟨ha.left.trans huc.2, h⟩).ne' ((g.per cut).trans hz)
  choose l u r ha he hl hr using hp
  exact ⟨⟨cut, hz, l, u, r, ha, he, hl, hr⟩, rfl⟩
theorem nonempty_reps : Nonempty g.Reps := by
  obtain ⟨_, hz⟩ := g.exists_zero
  obtain ⟨s, -⟩ := g.exists_reps_at hz
  exact ⟨s⟩
namespace Reps
variable {g : Graph a n} (s : g.Reps)
public def L (i : Fin N) : ℝ := g.χ (s.l i)
public def R (i : Fin N) : ℝ := g.χ (s.r i)
public def c : ℝ := g.χ s.cut
public def pieces (i : Fin N) : Set ℝ := Ioo (s.L i) (s.R i)
lemma L_lt_R (i : Fin N) : s.L i < s.R i :=
  g.χ.strictMono ((s.arc i).left.trans (s.arc i).right)
lemma c_le_L (i : Fin N) : s.c ≤ s.L i := g.χ.monotone (s.left i)
lemma R_le (i : Fin N) : s.R i ≤ s.c + period n := by
  rw [R, c, ← g.translate]
  exact g.χ.monotone (s.right i)
lemma inside (i : Fin N) : s.pieces i ⊆ Ioc s.c (s.c + period n) :=
  fun _ hx => ⟨(s.c_le_L i).trans_lt hx.1, hx.2.le.trans (s.R_le i)⟩
lemma mem_pieces_iff (i : Fin N) (q : ℝ) :
    q ∈ s.pieces i ↔ g.χ.symm q ∈ Ioo (s.l i) (s.r i) := by
  simp only [pieces, L, R, mem_Ioo, OrderIso.lt_symm_apply, OrderIso.symm_apply_lt]
lemma zero_c : (g.X₀ s.c).im = 0 := by
  rw [g.X₀_im, c, g.χ.symm_apply_apply, s.zero]
lemma zero_L (i : Fin N) : (g.X₀ (s.L i)).im = 0 := by
  rw [g.X₀_im, L, g.χ.symm_apply_apply, (s.arc i).zeroLeft]
lemma zero_R (i : Fin N) : (g.X₀ (s.R i)).im = 0 := by
  rw [g.X₀_im, R, g.χ.symm_apply_apply, (s.arc i).zeroRight]
lemma positive {i : Fin N} {q : ℝ} (hq : q ∈ s.pieces i) : 0 < (g.X₀ q).im := by
  rw [g.X₀_im]
  exact (s.arc i).positive _ ((s.mem_pieces_iff i q).mp hq)
lemma u_mem (i : Fin N) : s.u i ∈ Ico s.cut (s.cut + period n) :=
  ⟨(s.left i).trans (s.arc i).left.le, (s.arc i).right.trans_le (s.right i)⟩
lemma u_injective : Function.Injective s.u := by
  intro i j he
  have hi := s.node i
  rw [he] at hi
  exact a.distinct ((inv_eq_of_mul_eq_one_left hi).symm.trans
    (inv_eq_of_mul_eq_one_left (s.node j)))
theorem pairwise : Pairwise (Function.onFun Disjoint s.pieces) := by
  intro i j hne
  refine disjoint_left.mpr fun {q} hi hj => hne (s.u_injective ?_)
  exact ((s.arc i).unique (s.arc j) ((s.mem_pieces_iff i q).mp hi)
    ((s.mem_pieces_iff j q).mp hj)).2.1
theorem arc_eq_translate {l u r : ℝ} (ha : Arc a n g.w l u r) :
    ∃ (i : Fin N) (k : ℤ), l = s.l i + k • period n ∧
      u = s.u i + k • period n ∧ r = s.r i + k • period n := by
  obtain ⟨i, hi⟩ := not_regularAt_iff.mp ha.pole
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico (period_pos g.hn) u s.cut
  have he : u = s.u i + k • period n := by
    apply sub_eq_iff_eq_add.mp
    apply lift_injOn_Ico g.hn s.cut hk (s.u_mem i)
    exact (((real_lift_periodic g.hn).zsmul k).sub_eq u).trans
      ((inv_eq_of_mul_eq_one_right hi).symm.trans (inv_eq_of_mul_eq_one_right (s.node i)))
  have hb := (s.arc i).translate g.hn g.per k
  rw [← he] at hb
  obtain ⟨hl, hr⟩ := ha.unique_pole hb
  exact ⟨i, k, hl, he, hr⟩
theorem mem_translate_iff (i : Fin N) (k : ℤ) (q : ℝ) :
    q - k • period n ∈ s.pieces i ↔
      g.χ.symm q ∈ Ioo (s.l i + k • period n) (s.r i + k • period n) := by
  rw [s.mem_pieces_iff, g.χ_symm_sub_zsmul, mem_Ioo, mem_Ioo,
    lt_sub_iff_add_lt, sub_lt_iff_lt_add]
theorem positive_iff (q : ℝ) : 0 < (g.X₀ q).im ↔
    ∃ (i : Fin N) (k : ℤ), q - k • period n ∈ s.pieces i := by
  rw [g.X₀_im]
  constructor
  · intro h
    obtain ⟨l, u, r, ha, hm⟩ := g.cover h
    obtain ⟨i, k, hl, -, hr⟩ := s.arc_eq_translate ha
    exact ⟨i, k, (s.mem_translate_iff i k q).mpr (by rw [← hl, ← hr]; exact hm)⟩
  · rintro ⟨i, k, hm⟩
    exact ((s.arc i).translate g.hn g.per k).positive _ ((s.mem_translate_iff i k q).mp hm)
theorem positive_iff_mul (q : ℝ) : 0 < (g.X₀ q).im ↔
    ∃ (i : Fin N) (k : ℤ), q - k * period n ∈ s.pieces i := by
  simpa only [zsmul_eq_mul] using s.positive_iff q
theorem translate_unique {q : ℝ} {i j : Fin N} {k m : ℤ}
    (hi : q - k • period n ∈ s.pieces i) (hj : q - m • period n ∈ s.pieces j) :
    i = j ∧ k = m := by
  have he := (existsUnique_sub_zsmul_mem_Ioc (period_pos g.hn) q s.c).unique
    (s.inside i hi) (s.inside j hj)
  subst m
  exact ⟨of_not_not fun hne => disjoint_left.mp (s.pairwise hne) hi hj, rfl⟩
theorem positive_iff_existsUnique (q : ℝ) : 0 < (g.X₀ q).im ↔
    ∃! b : Fin N × ℤ, q - b.2 • period n ∈ s.pieces b.1 := by
  rw [s.positive_iff]
  constructor
  · rintro ⟨i, k, h⟩
    refine ⟨(i, k), h, fun b hb => ?_⟩
    exact Prod.ext (s.translate_unique hb h).1 (s.translate_unique hb h).2
  · rintro ⟨⟨i, k⟩, h, -⟩
    exact ⟨i, k, h⟩
theorem pairwise_translates : Pairwise (Function.onFun Disjoint
    (fun b : Fin N × ℤ => Ioo (s.L b.1 + b.2 • period n) (s.R b.1 + b.2 • period n))) := by
  intro b b' hne
  refine disjoint_left.mpr fun {q} hb hb' => ?_
  have hp (i : Fin N) (k : ℤ) :
      q ∈ Ioo (s.L i + k • period n) (s.R i + k • period n) ↔ q - k • period n ∈ s.pieces i := by
    rw [pieces, mem_Ioo, mem_Ioo, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  obtain ⟨hi, hk⟩ := s.translate_unique ((hp b.1 b.2).mp hb) ((hp b'.1 b'.2).mp hb')
  exact hne (Prod.ext hi hk)
theorem positive_iff_of_mem {q : ℝ} (hq : q ∈ Ioc s.c (s.c + period n)) :
    0 < (g.X₀ q).im ↔ ∃ i, q ∈ s.pieces i := by
  constructor
  · intro h
    obtain ⟨i, k, hi⟩ := (s.positive_iff q).mp h
    have he : k = 0 := (existsUnique_sub_zsmul_mem_Ioc (period_pos g.hn) q s.c).unique
      (s.inside i hi) (by simpa using hq)
    exact ⟨i, by simpa [he] using hi⟩
  · rintro ⟨i, hi⟩
    exact s.positive hi
theorem remainder_eq :
    Ioc s.c (s.c + period n) \ ⋃ i, s.pieces i =
      {q ∈ Ioc s.c (s.c + period n) | (g.X₀ q).im = 0} := by
  ext q
  simp only [mem_sdiff, mem_iUnion, mem_ofPred_eq]
  refine and_congr_right fun hq => ?_
  rw [← s.positive_iff_of_mem hq, not_lt, g.X₀_im]
  exact ⟨fun h => le_antisymm h (g.nonneg _), fun h => h.le⟩
public def endpoints : Set ℝ :=
  range (fun b : Fin N × ℤ => s.L b.1 + b.2 • period n) ∪
  range (fun b : Fin N × ℤ => s.R b.1 + b.2 • period n)
theorem countable_endpoints : s.endpoints.Countable :=
  (countable_range _).union (countable_range _)
theorem mem_endpoints_iff (q : ℝ) : q ∈ s.endpoints ↔
    ∃ l u r, Arc a n g.w l u r ∧ (q = g.χ l ∨ q = g.χ r) := by
  constructor
  · rintro (⟨⟨i, k⟩, rfl⟩ | ⟨⟨i, k⟩, rfl⟩)
    · exact ⟨_, _, _, (s.arc i).translate g.hn g.per k, Or.inl (g.χ_add_zsmul _ _).symm⟩
    · exact ⟨_, _, _, (s.arc i).translate g.hn g.per k, Or.inr (g.χ_add_zsmul _ _).symm⟩
  · rintro ⟨l, u, r, ha, he⟩
    obtain ⟨i, k, hl, -, hr⟩ := s.arc_eq_translate ha
    rw [hl, hr, g.χ_add_zsmul, g.χ_add_zsmul] at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨(i, k), rfl⟩
    · exact Or.inr ⟨(i, k), rfl⟩
lemma zero_of_mem_endpoints {q : ℝ} (hq : q ∈ s.endpoints) : (g.X₀ q).im = 0 := by
  rw [g.X₀_im]
  obtain ⟨l, u, r, ha, rfl | rfl⟩ := (s.mem_endpoints_iff q).mp hq
  · rw [g.χ.symm_apply_apply, ha.zeroLeft]
  · rw [g.χ.symm_apply_apply, ha.zeroRight]
end Reps
end Krzyz.Phase.Graph
end

-- === MOD 109: Krzyz.Matching ===
noncomputable section
open Set Filter Topology Complex
open Krzyz.Slit (upper)
namespace Krzyz.Phase
variable {N n : ℕ} {f X W : ℂ → ℂ} {a : Atoms N f}
theorem model_Q_upper (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ Krzyz.Slit.upper) :
    Q (modelAtoms hn) n z = Q Profile.atoms 1 z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have he : lift n z ^ n = lift 1 z := by
    rw [lift, lift, ← exp_nat_mul, Nat.cast_one, div_one]
    congr 1
    field_simp
  have havg := average_kernel hn (lift_disk hn hz)
  rw [he] at havg
  rw [Q, Q, Y, Y]
  congr 2
  rw [Fin.sum_univ_one, Profile.mass_eq, Profile.node_eq, ofReal_one, one_mul]
  simpa only [term, herglotz, modelAtoms, one_mul] using havg
theorem IsPrimary.model (hW : IsPrimary Profile.atoms 1 W) (hn : 1 ≤ n) :
    IsPrimary (modelAtoms hn) n W := by
  refine ⟨hW.1, ?_⟩
  intro q hq
  obtain ⟨hw, hval, huniq, -⟩ := hW.2 q hq
  refine ⟨hw, (model_Q_upper hn hw).trans hval, ?_, ?_⟩
  · intro z hz he
    exact huniq z hz ((model_Q_upper hn hz).symm.trans he)
  · have hq' : q + (period n : ℂ) ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper] using hq
    have hw' : W q + (period n : ℂ) ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper] using hw
    apply ((hW.2 _ hq').2.2.1 _ hw' ?_).symm
    rw [← model_Q_upper hn hw', periodic _ hn, model_Q_upper hn hw, hval]
namespace Graph
theorem extended_primary (g : Graph a n) (hX : IsPrimary a n X) :
    IsPrimary a n (Slit.extend X g.X₀) := by
  constructor
  · intro q hq
    apply (hX.1 q hq).congr
    filter_upwards [Slit.upper_open.mem_nhds hq] with z hz
    exact (Slit.extend_of_mem X g.X₀ hz).symm
  · intro q hq
    have hq' : q + (period n : ℂ) ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper] using hq
    rw [Slit.extend_of_mem _ _ hq, Slit.extend_of_mem _ _ hq']
    exact hX.2 q hq
theorem extended_regular (g : Graph a n) (hX : IsPrimary a n X) :
    DiffContOnCl ℂ (Slit.extend X g.X₀) Krzyz.Slit.upper :=
  Slit.diffContOnCl_extend hX.1 (g.X₀_approach hX)
variable {M m : ℕ} {f' : ℂ → ℂ} {d : Atoms M f'} {g : Graph a n} {h : Graph d m}
  {l u r p v q x : ℝ}
private theorem image_positive (ha : Arc a n g.w l u r) (hx : x ∈ Ioo (g.χ l) (g.χ r)) :
    0 < (g.X₀ x).im := by
  rw [g.X₀_im]
  apply ha.positive
  simpa only [mem_Ioo, OrderIso.lt_symm_apply, OrderIso.symm_apply_lt] using hx
private theorem image_included
    (hsame : ∀ t, 0 < (g.X₀ t).im → 0 < (h.X₀ t).im)
    (ha : Arc a n g.w l u r) (hb : Arc d m h.w p v q)
    (hx : x ∈ Ioo (g.χ l) (g.χ r)) (hy : x ∈ Ioo (h.χ p) (h.χ q)) :
    h.χ p ≤ g.χ l ∧ g.χ r ≤ h.χ q := by
  constructor
  · by_contra! hlt
    have hp := hsame _ (image_positive ha ⟨hlt, hy.1.trans hx.2⟩)
    rw [h.X₀_im, h.χ.symm_apply_apply, hb.zeroLeft] at hp
    exact (lt_irrefl _) hp
  · by_contra! hlt
    have hp := hsame _ (image_positive ha ⟨hx.1.trans hy.2, hlt⟩)
    rw [h.X₀_im, h.χ.symm_apply_apply, hb.zeroRight] at hp
    exact (lt_irrefl _) hp
theorem image_eq_of_same
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im)
    (ha : Arc a n g.w l u r) (hb : Arc d m h.w p v q)
    (hx : x ∈ Ioo (g.χ l) (g.χ r)) (hy : x ∈ Ioo (h.χ p) (h.χ q)) :
    g.χ l = h.χ p ∧ g.χ r = h.χ q := by
  obtain ⟨h₁, h₂⟩ := image_included (fun t => (hsame t).mp) ha hb hx hy
  obtain ⟨h₃, h₄⟩ := image_included (fun t => (hsame t).mpr) hb ha hy hx
  exact ⟨le_antisymm h₃ h₁, le_antisymm h₂ h₄⟩
private theorem slit_at (g : Graph a n) (hx : 0 < (g.X₀ x).im) :
    ∃ l u r j, Nonempty (g.SlitData l u r j) ∧ x ∈ Ioo (g.χ l) (g.χ r) := by
  rw [g.X₀_im] at hx
  obtain ⟨l, u, r, ha, hin⟩ := g.cover hx
  obtain ⟨j, hj⟩ := not_regularAt_iff.mp ha.pole
  refine ⟨l, u, r, j, ⟨g.slitData ha hj⟩, ?_⟩
  simpa only [mem_Ioo, OrderIso.lt_symm_apply, OrderIso.symm_apply_lt] using hin
private theorem matchingAt
    (hX : IsPrimary a n X) (hW : IsPrimary d m W)
    (hX₀ : ∀ t : ℝ, X t = g.X₀ t) (hW₀ : ∀ t : ℝ, W t = h.X₀ t)
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im) (hx : ((X - W) x).im ≠ 0) :
    ∃ Z, HalfPlane.MatchingAt (X - W) Z x := by
  have hp : 0 < (g.X₀ x).im := by
    by_contra hnp
    have hnq := mt (hsame x).mpr hnp
    have hg : (g.X₀ x).im = 0 := le_antisymm (not_lt.mp hnp) (by rw [g.X₀_im]; exact g.nonneg _)
    have hh : (h.X₀ x).im = 0 := le_antisymm (not_lt.mp hnq) (by rw [h.X₀_im]; exact h.nonneg _)
    exact hx (by rw [Pi.sub_apply, hX₀, hW₀, sub_im, hg, hh, sub_zero])
  obtain ⟨l, u, r, j, ⟨s⟩, hs⟩ := g.slit_at hp
  obtain ⟨p, v, q, i, ⟨s'⟩, hs'⟩ := h.slit_at ((hsame x).mp hp)
  obtain ⟨hl, hr⟩ := image_eq_of_same hsame s.arc s'.arc hs hs'
  refine ⟨s.Z - s'.Z, s.diffContOnCl.sub s'.diffContOnCl, ?_, ?_, ?_,
    (s.germs hX hs).sub (s'.germs hW hs')⟩
  · obtain ⟨B, -, hB⟩ := s.bounded
    obtain ⟨C, -, hC⟩ := s'.bounded
    refine ⟨B + C, fun z hz => (abs_im_le_norm _).trans ?_⟩
    exact (norm_sub_le _ _).trans (add_le_add (hB z (le_of_lt hz)) (hC z (le_of_lt hz)))
  · intro y
    rw [Pi.sub_apply, sub_im, s.im_trace, s'.im_trace, ← hl, ← hr]
    by_cases hy : y ∈ Ioo (g.χ l) (g.χ r)
    · right
      rw [if_pos hy, if_pos hy, Pi.sub_apply, hX₀, hW₀, sub_im]
      ring
    · left
      rw [if_neg hy, if_neg hy, sub_zero]
  · refine ⟨g.χ l, ?_⟩
    rw [Pi.sub_apply, sub_im, s.im_trace, s'.im_trace, ← hl, ← hr]
    simp
theorem matched_of_same (g : Graph a n) (h : Graph d m)
    (hX : IsPrimary a n X) (hW : IsPrimary d m W)
    (hper : Function.Periodic (fun t => (h.X₀ t).im) (period n))
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im) :
    HalfPlane.Matched (Slit.extend X g.X₀ - Slit.extend W h.X₀) (period n) := by
  refine ⟨period_pos g.hn, ?_, (g.extended_regular hX).sub (h.extended_regular hW), ?_, ?_⟩
  · intro y
    simp only [Pi.sub_apply, sub_im, Slit.extend_ofReal]
    exact congrArg₂ (· - ·) (g.X₀_im_periodic y) (hper y)
  · obtain ⟨B, hB⟩ := g.displacement hX
    obtain ⟨C, hC⟩ := h.displacement hW
    refine ⟨B + C, fun z hz => (abs_im_le_norm _).trans ?_⟩
    rw [Pi.sub_apply, Slit.extend_of_mem _ _ hz, Slit.extend_of_mem _ _ hz,
      ← sub_sub_sub_cancel_right (X z) (W z) z]
    exact (norm_sub_le _ _).trans (add_le_add (hB z hz) (hC z hz))
  · exact fun _ hx => matchingAt (g.extended_primary hX) (h.extended_primary hW)
      (Slit.extend_ofReal _ _) (Slit.extend_ofReal _ _) hsame hx
theorem matchArcs (g : Graph a n) (h : Graph Profile.atoms 1)
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im) :
    ∃ X W, IsPrimary a n X ∧ IsPrimary (modelAtoms g.hn) n W ∧
      HalfPlane.Matched (X - W) (period n) := by
  obtain ⟨X, hX⟩ := primary a g.hn
  obtain ⟨W, hW⟩ := primary Profile.atoms (show 1 ≤ 1 from le_rfl)
  have hper : Function.Periodic (fun t => (h.X₀ t).im) (period n) := by
    rw [show period n = n * period 1 by simp [period, mul_comm]]
    exact h.X₀_im_periodic.nat_mul n
  exact ⟨_, _, g.extended_primary hX, (h.extended_primary hW).model g.hn,
    g.matched_of_same h hX hW hper hsame⟩
theorem match_mass_of_same (g : Graph a n) (h : Graph Profile.atoms 1)
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im) :
    ∀ j, a.mass j = 1 / (n : ℝ) := by
  obtain ⟨_, _, hX, hW, hm⟩ := g.matchArcs h hsame
  exact recover_masses g.hn hX hW hm
end Graph
end Krzyz.Phase
end

-- === MOD 110: Krzyz.ProfileInverse ===
noncomputable section
open Set Complex
open scoped Real
namespace Krzyz.Profile
open Krzyz.Phase
open Krzyz.Slit (upper)
theorem exists_model_inverse (g : Graph atoms 1) :
    ∃ X : ℂ → ℂ, Abel.ModelInverse X ∧ ∀ t : ℝ, X t = g.X₀ t := by
  obtain ⟨X, hX⟩ := primary atoms g.hn
  let Y : ℂ → ℂ := Slit.extend X g.X₀
  have hY : Abel.ModelInverse Y := by
    refine ⟨g.extended_primary hX, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Slit.continuousOn_extend hX.1.continuousOn (g.X₀_approach hX)
    · intro q hq
      by_cases hpos : 0 < q.im
      · have hmem : q ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper] using hpos
        change 0 ≤ (Slit.extend X g.X₀ q).im
        rw [Slit.extend_of_mem X g.X₀ hmem]
        exact ((hX.2 q hmem).1).le
      · have hzero : q.im = 0 := le_antisymm (le_of_not_gt hpos) hq
        have hreal : q = (q.re : ℂ) := Complex.ext rfl hzero
        change 0 ≤ (Slit.extend X g.X₀ q).im
        rw [hreal, Slit.extend_ofReal]
        simpa [Graph.X₀, graphPoint] using (g.nonneg (g.χ.symm q.re))
    · intro q hq
      by_cases hpos : 0 < q.im
      · have hmem : q ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper] using hpos
        change Q atoms 1 (Slit.extend X g.X₀ q) = q
        rw [Slit.extend_of_mem X g.X₀ hmem]
        exact (hX.2 q hmem).2.1
      · have hzero : q.im = 0 := le_antisymm (le_of_not_gt hpos) hq
        have hreal : q = (q.re : ℂ) := Complex.ext rfl hzero
        change Q atoms 1 (Slit.extend X g.X₀ q) = q
        rw [hreal, Slit.extend_ofReal]
        exact g.X₀_value q.re
    · intro q hq
      by_cases hpos : 0 < q.im
      · have hmem : q ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper] using hpos
        change RegularAt atoms 1 (Slit.extend X g.X₀ q)
        rw [Slit.extend_of_mem X g.X₀ hmem]
        have hXupper : 0 < (X q).im := by
          simpa [Krzyz.Slit.upper] using (hX.2 q hmem).1
        apply regular_nonreal atoms g.hn
        exact ne_of_gt hXupper
      · have hzero : q.im = 0 := le_antisymm (le_of_not_gt hpos) hq
        have hreal : q = (q.re : ℂ) := Complex.ext rfl hzero
        change RegularAt atoms 1 (Slit.extend X g.X₀ q)
        rw [hreal, Slit.extend_ofReal]
        exact g.X₀_regular q.re
    · have hsymm : g.χ.symm π = π := by
        apply g.χ.injective
        rw [g.χ.apply_symm_apply, chi_pi]
      have hreg : RegularAt atoms 1 π :=
        (Profile.regular_real_iff π).mpr (by norm_num [Real.cos_pi])
      have hslope : realSlope atoms 1 π ≤ 0 := by
        have hneg : realSlope atoms 1 π < 0 :=
          (Profile.realSlope_neg_iff hreg).mpr (by simp)
        exact hneg.le
      have hw : g.w π = 0 := (g.inactive π).mpr ⟨hreg, hslope⟩
      change Slit.extend X g.X₀ (π : ℂ) = (π : ℂ)
      rw [Slit.extend_ofReal]
      simp [Graph.X₀, hsymm, graphPoint, hw]
    · intro t ht
      have hzero : g.χ 0 = 0 := by
        have h : g.χ 0 = -g.χ 0 := by simpa using chi_odd g 0
        linarith
      have hleft : 0 ≤ g.χ.symm t := by
        have harg : g.χ 0 ≤ t := by simpa [hzero] using ht.1
        have h := g.χ.symm.monotone harg
        simpa using h
      have hright : g.χ.symm t ≤ π := by
        have harg : t ≤ g.χ π := by simpa [chi_pi] using ht.2
        have h := g.χ.symm.monotone harg
        simpa using h
      change (Slit.extend X g.X₀ t).re ∈ Icc 0 π
      simpa [Slit.extend_ofReal, Graph.X₀, graphPoint] using
        (show g.χ.symm t ∈ Icc 0 π from ⟨hleft, hright⟩)
  exact ⟨Y, hY, fun t => by simp [Y, Slit.extend_ofReal]⟩
theorem X₀_gap (g : Graph atoms 1) {t : ℝ} (ht : t ∈ Icc R π) :
    (g.X₀ t).im = 0 ∧
      (g.X₀ t).re ∈ Icc (π / 2) π ∧
      t = (g.X₀ t).re + Real.cot ((g.X₀ t).re / 2) := by
  have hχ : π / 2 ≤ g.χ.symm t ∧ g.χ.symm t ≤ π := by
    constructor
    · have harg : g.χ (π / 2) ≤ t := by
        simpa [chi_pos_endpoint] using ht.1
      have h := g.χ.symm.monotone harg
      simpa using h
    · have harg : t ≤ g.χ π := by
        simpa [chi_pi] using ht.2
      have h := g.χ.symm.monotone harg
      simpa using h
  have hcos : Real.cos (g.χ.symm t) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hχ.1 (by linarith [hχ.2])
  have hreg : RegularAt atoms 1 (g.χ.symm t) := by
    apply (Profile.regular_real_iff _).mpr
    intro heq
    rw [heq] at hcos
    norm_num at hcos
  have hslope : realSlope atoms 1 (g.χ.symm t) ≤ 0 := by
    by_contra h
    have hpos : 0 < realSlope atoms 1 (g.χ.symm t) := lt_of_not_ge h
    have hcpos := (Profile.realSlope_pos_iff hreg).mp hpos
    linarith
  have hw : g.w (g.χ.symm t) = 0 :=
    (g.inactive (g.χ.symm t)).mpr ⟨hreg, hslope⟩
  have him : (g.X₀ t).im = 0 := by simpa [Graph.X₀_im] using hw
  have hre : (g.X₀ t).re ∈ Icc (π / 2) π := by
    simpa [Graph.X₀, graphPoint] using hχ
  have hreal : g.X₀ t = (g.χ.symm t : ℂ) := Graph.X₀_real g him
  have hval := g.X₀_value t
  rw [hreal, Profile.Q_eq] at hval
  have hrealval := congrArg Complex.re hval
  have harg : (g.χ.symm t : ℂ) / 2 = ((g.χ.symm t / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, ← ofReal_cot] at hrealval
  have hfinal : (g.χ.symm t) + Real.cot (g.χ.symm t / 2) = t := by
    simpa only [add_re, ofReal_re] using hrealval
  refine ⟨him, hre, ?_⟩
  simpa [Graph.X₀, graphPoint] using hfinal.symm
end Krzyz.Profile
end

-- === MOD 111: Krzyz.AverageDensity ===
noncomputable section
open Set Filter Topology MeasureTheory
namespace Krzyz.Average.Regularity
variable {l r x y t : ℝ}
lemma weight_pos (hx : x ∈ Ioo l r) : 0 < W l r x :=
  Real.sqrt_pos.2 (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
lemma exterior_pos (hlr : l < r) (ht : t ∈ outside l r) : 0 < S l r t := by
  apply Real.sqrt_pos.2
  rcases ht with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (lt_trans h hlr))
  · exact mul_pos (sub_pos.mpr (lt_trans hlr h)) (sub_pos.mpr h)
lemma separated (hx : x ∈ Ioo l r) (ht : t ∈ outside l r) : x - t ≠ 0 := by
  rcases ht with h | h
  · exact (sub_pos.mpr (lt_trans h hx.1)).ne'
  · exact (sub_neg.mpr (lt_trans hx.2 h)).ne
lemma positive (hx : x ∈ Ioo l r) (ht : t ∈ outside l r) : 0 < density l r x t :=
  div_pos (weight_pos hx) (mul_pos (mul_pos Real.pi_pos (abs_pos.mpr (separated hx ht)))
    (exterior_pos (lt_trans hx.1 hx.2) ht))
lemma ae_exterior : ∀ᵐ t ∂volume.restrict (outside l r), t ∈ outside l r :=
  ae_restrict_mem (measurableSet_Iio.union measurableSet_Ioi)
lemma integrable_of_mass (hm : ∫ t in outside l r, density l r x t = 1) :
    Integrable (density l r x) (volume.restrict (outside l r)) := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans hm)
lemma integrable_mul {F : ℝ → ℝ} {M : ℝ}
    (hm : ∫ t in outside l r, density l r x t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) :
    Integrable (fun t => density l r x t * F t) (volume.restrict (outside l r)) :=
  (integrable_of_mass hm).mul_bdd (c := M) hF.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hB t)
lemma compare_density (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (ht : t ∈ outside l r)
    {C : ℝ} (hc : |y - t| ≤ C * |x - t|) :
    density l r x t ≤ (W l r x * C / W l r y) * density l r y t := by
  have hπ := Real.pi_pos
  have hs := exterior_pos (lt_trans hx.1 hx.2) ht
  have hxt := abs_pos.mpr (separated hx ht)
  have hyt := abs_pos.mpr (separated hy ht)
  have hwx := weight_pos hx
  have hwy := weight_pos hy
  unfold density
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hc hwx.le]
public def speed (l r x : ℝ) := (1 / (x - l) + 1 / (r - x)) / 2
public def drift (l r x : ℝ) := (1 / (x - l) - 1 / (r - x)) / 2
public def rate (l r x t : ℝ) := drift l r x + 1 / (t - x)
lemma speed_pos (hx : x ∈ Ioo l r) : 0 < speed l r x :=
  half_pos (add_pos (one_div_pos.mpr (sub_pos.mpr hx.1)) (one_div_pos.mpr (sub_pos.mpr hx.2)))
lemma abs_rate_le (hx : x ∈ Ioo l r) (ht : t ∈ outside l r) :
    |rate l r x t| ≤ speed l r x := by
  have ha : 0 < x - l := sub_pos.mpr hx.1
  have hb : 0 < r - x := sub_pos.mpr hx.2
  have h : -(1 / (x - l)) ≤ 1 / (t - x) ∧ 1 / (t - x) ≤ 1 / (r - x) := by
    rcases ht with h | h
    · have hc : x - l ≤ x - t := sub_le_sub_left (le_of_lt h) _
      rw [show t - x = -(x - t) by ring, div_neg]
      exact ⟨neg_le_neg (one_div_le_one_div_of_le ha hc),
        le_trans (neg_nonpos.mpr (one_div_pos.mpr (ha.trans_le hc)).le) (one_div_pos.mpr hb).le⟩
    · have hc : r - x ≤ t - x := sub_le_sub_right (le_of_lt h) _
      exact ⟨le_trans (neg_nonpos.mpr (one_div_pos.mpr ha).le)
        (one_div_pos.mpr (hb.trans_le hc)).le, one_div_le_one_div_of_le hb hc⟩
  unfold rate drift speed
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
lemma weight_derivative (hx : x ∈ Ioo l r) :
    HasDerivAt (W l r) (W l r x * drift l r x) x := by
  have ha := sub_pos.mpr hx.1
  have hb := sub_pos.mpr hx.2
  have d := (((hasDerivAt_id' x).sub_const l).mul
    ((hasDerivAt_id' x).const_sub r)).sqrt (mul_pos ha hb).ne'
  have hw := weight_pos hx
  have hw2 : W l r x ^ 2 = (x - l) * (r - x) := Real.sq_sqrt (mul_pos ha hb).le
  convert! d using 1
  change W l r x * drift l r x = (1 * (r - x) + (x - l) * -1) / (2 * W l r x)
  unfold drift
  field_simp
  rw [hw2]
  ring
private lemma abs_derivative (hne : x - t ≠ 0) :
    HasDerivAt (fun y => |y - t|) (|x - t| / (x - t)) x := by
  rcases lt_or_gt_of_ne hne with h | h
  · have d := (hasDerivAt_abs_neg h).comp x ((hasDerivAt_id' x).sub_const t)
    simpa only [Function.comp_def, abs_of_neg h, neg_div, div_self hne, mul_one] using d
  · have d := (hasDerivAt_abs_pos h).comp x ((hasDerivAt_id' x).sub_const t)
    simpa [Function.comp_def, abs_of_pos h, hne] using d
lemma density_derivative (hx : x ∈ Ioo l r) (ht : t ∈ outside l r) :
    HasDerivAt (fun y => density l r y t) (density l r x t * rate l r x t) x := by
  have hne := separated hx ht
  let D (y : ℝ) := Real.pi * |y - t| * S l r t
  have hd : D x ≠ 0 := (mul_pos (mul_pos Real.pi_pos (abs_pos.mpr hne))
    (exterior_pos (lt_trans hx.1 hx.2) ht)).ne'
  have d : HasDerivAt D (D x / (x - t)) x := by
    refine (((abs_derivative hne).const_mul Real.pi).mul_const (S l r t)).congr_deriv ?_
    unfold D
    ring
  refine (((weight_derivative hx).fun_div d hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  symm
  change W l r x / D x * (drift l r x + 1 / (t - x)) =
    (W l r x * drift l r x * D x - W l r x * (D x / (x - t))) / D x ^ 2
  rw [show t - x = -(x - t) by ring]
  field_simp
  ring
end Krzyz.Average.Regularity
end

-- === MOD 112: Krzyz.AverageDifferentiation ===
noncomputable section
open Set Filter Topology MeasureTheory
namespace Krzyz.Average
variable {l r x y t M : ℝ} {F : ℝ → ℝ}
namespace Regularity
private lemma near_exterior
    (hy : |y - x| < min (x - l) (r - x) / 2) (ht : t ∈ outside l r) :
    |x - t| ≤ 2 * |y - t| := by
  have hd : min (x - l) (r - x) ≤ |x - t| := by
    rcases ht with h | h
    · exact (min_le_left _ _).trans ((sub_le_sub_left (le_of_lt h) _).trans (le_abs_self _))
    · rw [abs_sub_comm]
      exact (min_le_right _ _).trans ((sub_le_sub_right (le_of_lt h) _).trans (le_abs_self _))
  rw [abs_sub_comm y x] at hy
  linarith [abs_sub_le x y t]
private def window (l r x : ℝ) := {y | y ∈ Ioo l r ∧
    |y - x| < min (x - l) (r - x) / 2 ∧ W l r y < 2 * W l r x ∧ speed l r y < 2 * speed l r x}
private lemma window_mem (hx : x ∈ Ioo l r) : window l r x ∈ 𝓝 x := by
  have hs : ContinuousAt (speed l r) x := by
    have h1 := (sub_pos.mpr hx.1).ne'
    have h2 := (sub_pos.mpr hx.2).ne'
    unfold speed
    fun_prop (disch := assumption)
  have hw := (weight_derivative hx).continuousAt
  have hd := half_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  filter_upwards [Ioo_mem_nhds hx.1 hx.2, Metric.ball_mem_nhds x hd,
    hw.tendsto.eventually (gt_mem_nhds (show W l r x < 2 * W l r x by linarith [weight_pos hx])),
    hs.tendsto.eventually (gt_mem_nhds (show speed l r x < 2 * speed l r x by
      linarith [speed_pos hx]))] with y hy hdist hw' hs'
  exact ⟨hy, by simpa [Metric.mem_ball, Real.dist_eq] using hdist, hw', hs'⟩
private lemma bound_window (hx : x ∈ Ioo l r) (hy : y ∈ window l r x)
    (ht : t ∈ outside l r) (hB : ∀ t, |F t| ≤ M) :
    ‖density l r y t * rate l r y t * F t‖ ≤ (8 * speed l r x * M) * density l r x t := by
  obtain ⟨hy, hd, hw, hs⟩ := hy
  have hp := positive hx ht
  have hq := positive hy ht
  have hm : 0 ≤ M := (abs_nonneg _).trans (hB t)
  have hs' := speed_pos hx
  have hxy : density l r y t ≤ 4 * density l r x t := by
    refine (compare_density hy hx ht (near_exterior hd ht)).trans ?_
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (weight_pos hx)).mpr (by linarith)) hp.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hq]
  calc
    _ ≤ (4 * density l r x t) * (2 * speed l r x) * M := by
      gcongr
      · exact (abs_rate_le hy ht).trans hs.le
      · exact hB t
    _ = _ := by ring
lemma derivative_integral (hx : x ∈ Ioo l r) (hm : ∫ t in outside l r, density l r x t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) :
    HasDerivAt (H l r F) (∫ t in outside l r, density l r x t * rate l r x t * F t) x := by
  have hd (y : ℝ) : Measurable (density l r y) := by unfold density S; fun_prop
  have hr : Measurable (rate l r x) := by unfold rate; fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (outside l r))
    (F := fun y t => density l r y t * F t)
    (F' := fun y t => density l r y t * rate l r y t * F t)
    (bound := fun t => (8 * speed l r x * M) * density l r x t)
    (window_mem hx)
    (Eventually.of_forall fun y => ((hd y).mul hF.measurable).aestronglyMeasurable)
    (integrable_mul hm hF hB)
    (((hd x).mul hr).mul hF.measurable).aestronglyMeasurable
    (ae_exterior.mono fun _ ht _ hy => bound_window hx hy ht hB)
    ((integrable_of_mass hm).const_mul _)
    (ae_exterior.mono fun t ht _ hy => (density_derivative hy.1 ht).mul_const (F t))
  apply h.2.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact if_pos hy
variable (hm : ∀ y ∈ Ioo l r, ∫ t in outside l r, density l r y t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
include hm hF hB
lemma const_sub (c : ℝ) :
    H l r (fun t => c - F t) = fun z => c - H l r F z := by
  funext z
  by_cases hz : z ∈ Ioo l r
  · simp only [H, if_pos hz, mul_sub]
    rw [integral_sub ((integrable_of_mass (hm z hz)).mul_const c)
      (integrable_mul (hm z hz) hF hB), integral_mul_const, hm z hz, one_mul]
  · simp [H, hz]
lemma integral_deriv_le (hx : x ∈ Ioo l r) (hpos : ∀ t, 0 ≤ F t) :
    |deriv (H l r F) x| ≤ speed l r x * H l r F x := by
  rw [(derivative_integral hx (hm x hx) hF hB).deriv]
  have hm' := (integrable_mul (hm x hx) hF hB).const_mul (speed l r x)
  have he : ∫ t in outside l r, speed l r x * (density l r x t * F t) =
      speed l r x * H l r F x := by rw [integral_const_mul, H, if_pos hx]
  rw [← he, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hm'
  filter_upwards [ae_exterior] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (positive hx ht), abs_of_nonneg (hpos t)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_rate_le hx ht) (positive hx ht).le) (hpos t)).trans_eq
    (by ring)
end Regularity
open Regularity
variable (hm : ∀ y ∈ Ioo l r, ∫ t in outside l r, density l r y t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
include hm hF hB
theorem H_differentiableAt_of_mass (hx : x ∈ Ioo l r) :
    DifferentiableAt ℝ (H l r F) x :=
  (derivative_integral hx (hm x hx) hF hB).differentiableAt
theorem H_le_of_mass {c : ℝ} (hc : ∀ t, F t ≤ c) (x : ℝ) : H l r F x ≤ c := by
  have he := congrFun (const_sub hm hF hB c) x
  rw [← sub_nonneg, ← he, H]
  split
  · rename_i hx
    exact integral_nonneg_of_ae (ae_exterior.mono fun t ht =>
      mul_nonneg (positive hx ht).le (sub_nonneg.mpr (hc t)))
  · exact sub_nonneg.mpr (hc x)
theorem abs_deriv_H_le_of_mass (h1 : ∀ t, F t ≤ 1) (hx : x ∈ Ioo l r) :
    |deriv (H l r F) x| ≤ (1 / (x - l) + 1 / (r - x)) / 2 * (1 - H l r F x) := by
  have hb : ∀ t, |1 - F t| ≤ 1 + M := by
    intro t
    exact (abs_sub _ _).trans (add_le_add (by simp) (hB t))
  have h := integral_deriv_le (F := fun t => 1 - F t) hm (continuous_const.sub hF) hb hx
    (fun t => sub_nonneg.mpr (h1 t))
  have d := ((H_differentiableAt_of_mass hm hF hB hx).hasDerivAt.const_sub (1 : ℝ)).deriv
  rw [const_sub hm hF hB 1, d, abs_neg] at h
  exact h
end Krzyz.Average
end

-- === MOD 113: Krzyz.AverageContinuity ===
noncomputable section
open Set Filter Topology MeasureTheory
namespace Krzyz.Average
variable {l r e x y t M ε δ : ℝ} {F : ℝ → ℝ}
namespace Regularity
private lemma weight_zero (hlr : l < r) (he : e ∉ Ioo l r) : W l r e = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  by_cases h : e ≤ l
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (h.trans hlr.le))
  · have hr : r ≤ e := le_of_not_gt fun h' => he ⟨lt_of_not_ge h, h'⟩
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hlr.le.trans hr)) (sub_nonpos.mpr hr)
private lemma ratio_away (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (hδ : 0 < δ)
    (he : |x - e| < δ / 2) (ht : δ ≤ |t - e|) :
    |y - t| ≤ (1 + (r - l) / (δ / 2)) * |x - t| := by
  have hd : δ / 2 ≤ |x - t| := by
    have h := abs_sub_le t x e
    rw [abs_sub_comm t x] at h
    linarith
  have hxy : |y - x| ≤ r - l := abs_le.mpr
    ⟨by linarith [hy.1, hx.2], by linarith [hx.1, hy.2]⟩
  have hrl : 0 < r - l := sub_pos.mpr (lt_trans hx.1 hx.2)
  have hbound := mul_le_mul_of_nonneg_left hd (div_nonneg hrl.le (half_pos hδ).le)
  rw [div_mul_cancel₀ _ (half_pos hδ).ne'] at hbound
  linarith [abs_sub_le y x t]
private lemma oscillation (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (ht : t ∈ outside l r)
    (hB : ∀ t, |F t| ≤ M) (hε : 0 < ε) (hδ : 0 < δ)
    (hlocal : ∀ t, |t - e| < δ → |F t - F e| < ε) (he : |x - e| < δ / 2) :
    ‖density l r x t * (F e - F t)‖ ≤ ε * density l r x t +
      ((1 + (r - l) / (δ / 2)) / W l r y * (2 * M) * W l r x) * density l r y t := by
  have hp := positive hx ht
  have hq := positive hy ht
  have hw := weight_pos hx
  have hv := weight_pos hy
  have hm := (abs_nonneg (F t)).trans (hB t)
  have hr := sub_pos.mpr (lt_trans hx.1 hx.2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, abs_sub_comm (F e)]
  rcases lt_or_ge |t - e| δ with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hlocal t h).le hp.le
  · apply le_add_of_nonneg_of_le (mul_nonneg hε.le hp.le)
    have hd := compare_density hx hy ht (ratio_away hx hy hδ he h)
    have hdiff : |F t - F e| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hB t, hB e])
    calc
      _ ≤ (W l r x * (1 + (r - l) / (δ / 2)) / W l r y * density l r y t) *
          (2 * M) := mul_le_mul hd hdiff (abs_nonneg _) (hp.le.trans hd)
      _ = _ := by ring
variable (hm : ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
include hm hF hB
private lemma average_oscillation (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r)
    (hε : 0 < ε) (hδ : 0 < δ) (hlocal : ∀ t, |t - e| < δ → |F t - F e| < ε)
    (he : |x - e| < δ / 2) :
    |H l r F x - F e| ≤ ε + (1 + (r - l) / (δ / 2)) / W l r y * (2 * M) * W l r x := by
  let C := (1 + (r - l) / (δ / 2)) / W l r y * (2 * M) * W l r x
  let g (t : ℝ) := ε * density l r x t + C * density l r y t
  have hg : Integrable g (volume.restrict (outside l r)) :=
    ((integrable_of_mass (hm x hx)).const_mul ε).add ((integrable_of_mass (hm y hy)).const_mul C)
  have hi : ∫ t in outside l r, g t = ε + C := by
    unfold g
    rw [integral_add ((integrable_of_mass (hm x hx)).const_mul ε)
      ((integrable_of_mass (hm y hy)).const_mul C), integral_const_mul, integral_const_mul,
      hm x hx, hm y hy, mul_one, mul_one]
  rw [abs_sub_comm, ← congrFun (const_sub hm hF hB (F e)) x, H, if_pos hx, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg ?_).trans_eq hi
  exact ae_exterior.mono fun _ ht => oscillation hx hy ht hB hε hδ hlocal he
lemma continuousAt_exterior (hlr : l < r) (he : e ∉ Ioo l r) : ContinuousAt (H l r F) e := by
  have hy : (l + r) / 2 ∈ Ioo l r := ⟨by linarith, by linarith⟩
  refine Metric.continuousAt_iff.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := e)) _ (half_pos hε)
  simp only [Real.dist_eq] at hlocal
  let C := (1 + (r - l) / (δ / 2)) / W l r ((l + r) / 2) * (2 * M)
  have hc : ContinuousAt (fun x => C * W l r x) e := by unfold W; fun_prop
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.mp hc _ (half_pos hε)
  simp only [weight_zero hlr he, mul_zero, Real.dist_eq, sub_zero] at hη'
  refine ⟨min (δ / 2) η, lt_min (half_pos hδ) hη, ?_⟩
  intro x hx
  rw [Real.dist_eq] at hx
  obtain ⟨hd, hsmall⟩ := lt_min_iff.mp hx
  have hf : H l r F e = F e := if_neg he
  rw [hf, Real.dist_eq]
  by_cases hin : x ∈ Ioo l r
  · have hav := average_oscillation (e := e) hm hF hB hin hy (half_pos hε) hδ (@hlocal) hd
    have hbound : C * W l r x < ε / 2 := lt_of_le_of_lt (le_abs_self _) (hη' hsmall)
    exact hav.trans_lt (by change ε / 2 + C * W l r x < ε; linarith)
  · rw [H, if_neg hin]
    exact (hlocal (hd.trans (half_lt_self hδ))).trans (half_lt_self hε)
end Regularity
theorem H_continuous_of_mass (hm : ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) : Continuous (H l r F) := by
  by_cases hlr : l < r
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ Ioo l r
    · exact (H_differentiableAt_of_mass hm hF hB hx).continuousAt
    · exact Regularity.continuousAt_exterior hm hF hB hlr hx
  · have he : H l r F = F := by
      funext x
      exact if_neg (fun hx : x ∈ Ioo l r => hlr (lt_trans hx.1 hx.2))
    exact he.symm ▸ hF
end Krzyz.Average
end

-- === MOD 114: Krzyz.Minimum ===
noncomputable section
open Set Filter Topology MeasureTheory Real
namespace Krzyz.Average
variable {l r x M : ℝ} {F : ℝ → ℝ}
theorem short_side_of_negative_min
    (hm : ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) (h1 : ∀ t, F t ≤ 1)
    (hx : x ∈ Ioo l r) (hs : 0 < sin x)
    (hneg : -cos x < H l r F x)
    (hmin : IsLocalMin (fun y => -cos y - H l r F y) x) :
    min (x - l) (r - x) < (1 + cos x) / sin x := by
  have hd := (H_differentiableAt_of_mass hm hF hB hx).hasDerivAt
  have heq : deriv (H l r F) x = sin x := by
    have h := hmin.hasDerivAt_eq_zero ((hasDerivAt_cos x).neg.sub hd)
    linarith
  have hab := abs_deriv_H_le_of_mass hm hF hB h1 hx
  rw [heq, abs_of_pos hs] at hab
  have ha := sub_pos.mpr hx.1
  have hb := sub_pos.mpr hx.2
  let d := min (x - l) (r - x)
  have hpos : 0 < d := lt_min ha hb
  have hrec : (1 / (x - l) + 1 / (r - x)) / 2 ≤ 1 / d := by
    linarith [one_div_le_one_div_of_le hpos (min_le_left _ _),
      one_div_le_one_div_of_le hpos (min_le_right _ _)]
  have hm1 : 0 ≤ 1 - H l r F x := sub_nonneg.mpr (H_le_of_mass hm hF hB h1 x)
  have hsin : sin x < (1 + cos x) / d := by
    refine (hab.trans (mul_le_mul_of_nonneg_right hrec hm1)).trans_lt ?_
    rw [one_div, inv_mul_eq_div]
    exact div_lt_div_of_pos_right (by linarith) hpos
  rw [lt_div_iff₀ hpos, mul_comm] at hsin
  exact (lt_div_iff₀ hs).mpr hsin
private lemma sin_one_lower : (91 : ℝ) / 109 < sin 1 := by
  have hs : 23 / 48 < sin (1 / 2) := by
    linarith [sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by norm_num)]
  have hc : 1339 / 1536 ≤ cos (1 / 2) := by
    have h := (abs_le.mp (cos_bound (x := 1 / 2) (by norm_num))).1
    norm_num at h
    linarith
  have he := sin_two_mul (1 / 2)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at he
  have hprod := mul_lt_mul_of_pos_right hs
    (show 0 < cos (1 / 2) by linarith)
  linarith
theorem gap_ratio_lt (hr : 1 + π / 2 < x) (hx : x < π) :
    (1 + cos x) / sin x < 3 / 10 := by
  have hcos := cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ 1 + π / 2 by positivity) hx.le hr.le
  rw [cos_add_pi_div_two] at hcos
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < x by linarith [pi_pos]) hx
  have h1 : 0 < 1 + cos x := by
    have h := neg_one_le_cos x
    by_contra! hn
    have heq : cos x = -1 := by linarith
    nlinarith [sin_sq_add_cos_sq x]
  have hn : 91 + 109 * cos x < 0 := by linarith [sin_one_lower]
  have hsquare : (1 + cos x) ^ 2 < (3 / 10 * sin x) ^ 2 := by
    nlinarith [mul_neg_of_pos_of_neg h1 hn, sin_sq_add_cos_sq x]
  rw [div_lt_iff₀ hs]
  nlinarith
variable {ψ : ℝ → ℝ}
variable (hm : ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
include hm hF hB
theorem exists_negative_min (hψ : Continuous ψ) (hp : ∀ y, 0 ≤ ψ y)
    (hneg : F x + ψ x - H l r F x < 0) :
    ∃ z ∈ Ioo l r, F z + ψ z - H l r F z < 0 ∧
      IsLocalMin (fun y => F y + ψ y - H l r F y) z := by
  have inside (y : ℝ) (h : F y + ψ y - H l r F y < 0) : y ∈ Ioo l r := by
    by_contra hy
    rw [H, if_neg hy] at h
    linarith [hp y]
  have hx := inside x hneg
  have hc : Continuous (fun y => F y + ψ y - H l r F y) :=
    (hF.add hψ).sub (H_continuous_of_mass hm hF hB)
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨z, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx'⟩ hc.continuousOn
  have hz : F z + ψ z - H l r F z < 0 := lt_of_le_of_lt (hmin hx') hneg
  have hi := inside z hz
  exact ⟨z, hi, hz, hmin.isLocalMin (Icc_mem_nhds hi.1 hi.2)⟩
theorem short_side_of_gap_min (h1 : ∀ t, F t ≤ 1)
    (hx : x ∈ Ioo l r) (hgap : x ∈ Ioc (1 + π / 2) π)
    (hψ : ∀ᶠ y in 𝓝 x, ψ y = 0) (hcos : ∀ᶠ y in 𝓝 x, F y = -cos y)
    (hneg : F x + ψ x - H l r F x < 0)
    (hmin : IsLocalMin (fun y => F y + ψ y - H l r F y) x) :
    min (x - l) (r - x) < 3 / 10 := by
  have ha : -cos x < H l r F x := by
    rw [hψ.self_of_nhds, hcos.self_of_nhds, add_zero] at hneg
    exact sub_neg.mp hneg
  have hπ : x < π := by
    rcases hgap.2.eq_or_lt with he | he
    · rw [he, cos_pi, neg_neg] at ha
      exact False.elim (ha.not_ge (H_le_of_mass hm hF hB h1 π))
    · exact he
  have hs := sin_pos_of_pos_of_lt_pi (lt_trans (by positivity) hgap.1) hπ
  refine (short_side_of_negative_min hm hF hB h1 hx hs ha ?_).trans (gap_ratio_lt hgap.1 hπ)
  apply hmin.congr
  filter_upwards [hψ, hcos] with y hψy hFy
  simp [hψy, hFy]
end Krzyz.Average
end

-- === MOD 115: Krzyz.AverageRegularity ===
noncomputable section
open Set MeasureTheory
namespace Krzyz.Average
variable {l r x M : ℝ} {F : ℝ → ℝ}
theorem H_continuous (l r : ℝ) (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) :
    Continuous (H l r F) :=
  H_continuous_of_mass (fun _ hy => (primitive_mass hy).2) hF hB
theorem H_differentiableAt (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) (hx : x ∈ Ioo l r) :
    DifferentiableAt ℝ (H l r F) x :=
  H_differentiableAt_of_mass (fun _ hy => (primitive_mass hy).2) hF hB hx
theorem H_le (l r : ℝ) (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    {c : ℝ} (hc : ∀ t, F t ≤ c) (x : ℝ) : H l r F x ≤ c :=
  H_le_of_mass (fun _ hy => (primitive_mass hy).2) hF hB hc x
theorem abs_deriv_H_le (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    (h1 : ∀ t, F t ≤ 1) (hx : x ∈ Ioo l r) :
    |deriv (H l r F) x| ≤ (1 / (x - l) + 1 / (r - x)) / 2 * (1 - H l r F x) :=
  abs_deriv_H_le_of_mass (fun _ hy => (primitive_mass hy).2) hF hB h1 hx
variable {ψ : ℝ → ℝ}
theorem exists_negative_min_of_failure (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    (hψ : Continuous ψ) (hp : ∀ y, 0 ≤ ψ y) (hneg : F x + ψ x - H l r F x < 0) :
    ∃ z ∈ Ioo l r, F z + ψ z - H l r F z < 0 ∧
      IsLocalMin (fun y => F y + ψ y - H l r F y) z :=
  exists_negative_min (fun _ hy => (primitive_mass hy).2) hF hB hψ hp hneg
open Filter Topology Real in
theorem short_side_of_gap_failure (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    (h1 : ∀ t, F t ≤ 1) (hx : x ∈ Ioo l r) (hgap : x ∈ Ioc (1 + π / 2) π)
    (hψ : ∀ᶠ y in 𝓝 x, ψ y = 0) (hcos : ∀ᶠ y in 𝓝 x, F y = -cos y)
    (hneg : F x + ψ x - H l r F x < 0)
    (hmin : IsLocalMin (fun y => F y + ψ y - H l r F y) x) :
    min (x - l) (r - x) < 3 / 10 :=
  short_side_of_gap_min (fun _ hy => (primitive_mass hy).2) hF hB h1 hx hgap hψ hcos hneg hmin
end Krzyz.Average
end

-- === MOD 116: Krzyz.CompareData ===
noncomputable section
open MeasureTheory Real Set
open Krzyz.Profile (R)
namespace Krzyz.Average
public def central (ψ : ℝ → ℝ) : ℝ → ℝ := (Ioo (-R) R).indicator ψ
public def diff (L : ℝ → ℝ) (l r x t : ℝ) : ℝ :=
  (L t - L x) / ((t - x) * W l r t)
public def correction (F ψ : ℝ → ℝ) (l r x : ℝ) : ℝ :=
  F x + ψ x - H l r F x
public def Formula (F ψ L : ℝ → ℝ) : Prop :=
  ∀ ⦃l r x : ℝ⦄, x ∈ Ioo l r →
    IntegrableOn (diff L l r x) (Ioo l r) ∧
    (F x + central ψ x) - H l r (fun t => F t + central ψ t) x =
      W l r x / π * (∫ t in Ioo l r, diff L l r x t)
public def RightTail (L : ℝ → ℝ) : Prop :=
  ∀ ⦃l r x : ℝ⦄, l < x → -4 ≤ x → x < R → R < r →
    0 < ∫ t in Ioo R r, L t / ((t - x) * W l r t)
public structure Test (F ψ L : ℝ → ℝ) : Prop where
  eq : ∀ x, F x = ψ x - Real.cos x
  cont : Continuous ψ
  even : Function.Even ψ
  period : Function.Periodic ψ (2 * π)
  nonneg : ∀ t, 0 ≤ ψ t
  active : ∀ t, 0 < ψ t ↔ ∃ k : ℤ, t - (k : ℝ) * (2 * π) ∈ Ioo (-R) R
  odd : Function.Odd L
  flat : ∀ t ∈ Icc (-R) R, L t = 0
  increasing : StrictMonoOn L (Icc R (2 * π - R + 3 / 10))
  formula : Formula F ψ L
  tail : RightTail L
end Krzyz.Average
end

namespace OMA.R_mo_297054_R4_H2_R1

def H1 : Prop := Krzyz.AbelPrefix._milestoneProp_2

def H2 : Prop := Krzyz.AbelPrefix._milestoneProp_2 → Krzyz.Conjecture

theorem main : H1 → H2 → OMA.R_mo_297054_R4.H2 := by
  intro h1 h2 _
  exact h2 (@h1)

end OMA.R_mo_297054_R4_H2_R1

section

/-!
Adapted under the MIT License from Mira-Cult/math, "Lean proof of the Krzyż coefficient conjecture"
(https://github.com/Mira-Cult/math/tree/85b63806bb4c38a7615f8bb7b33cc95835236d92/notes/analysis/krzyz/lean).
Original MIT License notice:
  Copyright (c) 2026 Mira and the respective contributors
  Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
  associated documentation files (the "Software"), to deal in the Software without restriction, including
  without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
  following conditions: The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.
Statement mo-297054 credited to @Dugongue.
This closed 5-file atomic reduction tree partitions the 150-module formal proof of Krzyż's conjecture
into 2 reductions and 3 leaf proofs (each <= 420 KB).
-/

noncomputable section
namespace Krzyz.AbelPrefix
open MeasureTheory Set
open scoped Topology

private theorem _proof_2 {R b : ℝ} (hRb : R < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hB : ∀ u ∈ Ioc R b, 0 < transform p R u)
    {d : ℝ} (hd : d ∈ Ioc R b) : 0 < ∫ t in R..d, p t / Real.sqrt (b-t) := by

  apply weighted_prefix_pos_of_kernel_all hRb hp hB
  · intro D t hRt ht hDb
    exact kernel_eq ht hDb
  · exact hd

end Krzyz.AbelPrefix
end

theorem omaChildProof0 : OMA.R_mo_297054_R4_H2_R1.H1 := by
  exact @Krzyz.AbelPrefix._proof_2

end

section

/-!
Adapted under the MIT License from Mira-Cult/math, "Lean proof of the Krzyż coefficient conjecture"
(https://github.com/Mira-Cult/math/tree/85b63806bb4c38a7615f8bb7b33cc95835236d92/notes/analysis/krzyz/lean).
Original MIT License notice:
  Copyright (c) 2026 Mira and the respective contributors
  Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
  associated documentation files (the "Software"), to deal in the Software without restriction, including
  without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
  following conditions: The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.
Statement mo-297054 credited to @Dugongue.
This closed 5-file atomic reduction tree partitions the 150-module formal proof of Krzyż's conjecture
into 2 reductions and 3 leaf proofs (each <= 420 KB).
-/

-- === MOD 117: Krzyz.AverageCorrection ===
noncomputable section
open Set MeasureTheory Real Filter
open Krzyz.Profile (R R_pos)
namespace Krzyz.Average.Test
variable {F ψ L : ℝ → ℝ} {l r x : ℝ}
private theorem periodic_bound {f : ℝ → ℝ} (hp : Function.Periodic f (2 * π))
    (hc : Continuous f) : ∃ M : ℝ, ∀ t, |f t| ≤ M := by
  obtain ⟨v, _, hv⟩ := (hp.compact_of_continuous two_pi_pos.ne' hc).exists_isMaxOn
    (range_nonempty f) continuous_abs.continuousOn
  exact ⟨|v|, fun t => hv (mem_range_self t)⟩
variable (h : Test F ψ L)
include h
theorem cont_F : Continuous F := by
  rw [show F = fun x => ψ x - cos x from funext h.eq]
  exact h.cont.sub continuous_cos
theorem period_F : Function.Periodic F (2 * π) := by
  intro t
  rw [h.eq, h.eq, h.period t, cos_add_two_pi]
theorem even_F : Function.Even F := by
  intro t
  rw [h.eq, h.eq, h.even t, cos_neg]
theorem central_pos (hx : x ∈ Ioo (-R) R) : 0 < ψ x :=
  (h.active x).mpr ⟨0, by simpa using hx⟩
theorem psi_sub_central_nonneg (x : ℝ) : 0 ≤ ψ x - central ψ x := by
  by_cases hx : x ∈ Ioo (-R) R
  · simp [central, hx]
  · simpa [central, hx] using h.nonneg x
private theorem integrable_central (hx : x ∈ Ioo l r) :
    IntegrableOn (fun t => density l r x t * central ψ t) (outside l r) := by
  obtain ⟨M, hM⟩ := periodic_bound h.period h.cont
  have hi := Regularity.integrable_mul (primitive_mass hx).2 h.cont hM
  have heq : (fun t => density l r x t * central ψ t) =
      (Ioo (-R) R).indicator (fun t => density l r x t * ψ t) := by
    funext t
    exact (indicator_mul_right _ (density l r x) ψ).symm
  rw [heq]
  exact hi.indicator measurableSet_Ioo
theorem correction_eq (hx : x ∈ Ioo l r) :
    correction F ψ l r x = ψ x - central ψ x + H l r (central ψ) x +
      W l r x / π * ∫ t in Ioo l r, diff L l r x t := by
  obtain ⟨M, hM⟩ := periodic_bound h.period_F h.cont_F
  have hi := Regularity.integrable_mul (primitive_mass hx).2 h.cont_F hM
  have hs : H l r (fun t => F t + central ψ t) x = H l r F x + H l r (central ψ) x := by
    simp only [H, if_pos hx, mul_add]
    exact integral_add hi (h.integrable_central hx)
  rw [← (h.formula hx).2, hs, correction]
  ring
private theorem ae_central_nonneg (hx : x ∈ Ioo l r) :
    0 ≤ᵐ[volume.restrict (outside l r)] (fun t => density l r x t * central ψ t) := by
  filter_upwards [Regularity.ae_exterior] with t ht
  apply mul_nonneg (Regularity.positive hx ht).le
  by_cases ht' : t ∈ Ioo (-R) R
  · simpa [central, ht'] using h.nonneg t
  · simp [central, ht']
theorem H_central_nonneg (hx : x ∈ Ioo l r) : 0 ≤ H l r (central ψ) x := by
  rw [H, if_pos hx]
  exact integral_nonneg_of_ae (h.ae_central_nonneg hx)
theorem H_central_pos (hx : x ∈ Ioo l r) (ho : l > -R ∨ r < R) :
    0 < H l r (central ψ) x := by
  have hne : (Ioo (-R) R ∩ outside l r).Nonempty := by
    have hR : -R < R := neg_lt_self R_pos
    rcases ho with hl | hr
    · obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hR hl)
      exact ⟨t, ⟨ht, (lt_min_iff.mp ht').1⟩, Or.inl (lt_min_iff.mp ht').2⟩
    · obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hR hr)
      exact ⟨t, ⟨(max_lt_iff.mp ht).1, ht'⟩, Or.inr (max_lt_iff.mp ht).2⟩
  have hop : IsOpen (Ioo (-R) R ∩ outside l r) :=
    isOpen_Ioo.inter (isOpen_Iio.union isOpen_Ioi)
  rw [H, if_pos hx, setIntegral_pos_iff_support_of_nonneg_ae
    (h.ae_central_nonneg hx) (h.integrable_central hx)]
  refine (hop.measure_pos volume hne).trans_le (measure_mono ?_)
  rintro t ⟨ht, ht'⟩
  refine ⟨Function.mem_support.mpr ?_, ht'⟩
  exact (mul_pos (Regularity.positive hx ht')
    (show 0 < central ψ t by simpa [central, ht] using h.central_pos ht)).ne'
theorem correction_model (hx : x ∈ Ioo (-R) R) : correction F ψ (-R) R x = 0 := by
  have hz : H (-R) R (central ψ) x = 0 := by
    rw [H, if_pos hx]
    have he : (fun t => density (-R) R x t * central ψ t) =ᵐ[volume.restrict (outside (-R) R)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [Regularity.ae_exterior] with t ht
      have ht' : t ∉ Ioo (-R) R := by
        intro hi
        rcases ht with hl | hr
        · exact hi.1.not_ge (le_of_lt hl)
        · exact hi.2.not_ge (le_of_lt hr)
      simp [central, ht']
    rw [integral_congr_ae he, integral_zero]
  have hD : (∫ t in Ioo (-R) R, diff L (-R) R x t) = 0 := by
    have he : EqOn (diff L (-R) R x) (fun _ => (0 : ℝ)) (Ioo (-R) R) := by
      intro t ht
      simp [diff, h.flat t (Ioo_subset_Icc_self ht), h.flat x (Ioo_subset_Icc_self hx)]
    rw [setIntegral_congr_fun measurableSet_Ioo he, integral_zero]
  rw [h.correction_eq hx, hz, hD]
  simp [central, hx]
theorem F_le_one (x : ℝ) : F x ≤ 1 := by
  obtain ⟨v, ⟨y, rfl⟩, hmax⟩ :=
    (h.period_F.compact_of_continuous two_pi_pos.ne' h.cont_F).exists_isMaxOn
      (range_nonempty F) continuous_id.continuousOn
  have hle (t : ℝ) : F t ≤ F y := hmax (mem_range_self t)
  refine (hle x).trans ?_
  by_contra! hy
  have hpos : 0 < ψ y := by linarith [h.eq y, neg_one_le_cos y]
  obtain ⟨k, hk⟩ := (h.active y).mp hpos
  have he := h.correction_model hk
  rw [correction, (h.period_F.int_mul k).sub_eq, (h.period.int_mul k).sub_eq] at he
  obtain ⟨M, hM⟩ := periodic_bound h.period_F h.cont_F
  have hH := H_le (-R) R h.cont_F hM hle (y - (k : ℝ) * (2 * π))
  linarith
end Krzyz.Average.Test
end

-- === MOD 118: Krzyz.PatchSign ===
noncomputable section
open MeasureTheory Set
open Krzyz.Profile (R)
namespace Krzyz.Average.Test
variable {F ψ L : ℝ → ℝ} (h : Test F ψ L) {l r x : ℝ}
include h
theorem left (hxr : x < r) (h4 : x ≤ 4) (hR : -R < x) (hl : l < -R) :
    0 < ∫ t in Ioo l (-R), L t / ((t - x) * W l r t) := by
  have hp := h.tail (l := -r) (r := -l) (x := -x) (neg_lt_neg hxr)
    (neg_le_neg h4) (neg_lt.mp hR) (lt_neg.mp hl)
  rw [← integral_indicator measurableSet_Ioo] at hp ⊢
  rw [← integral_neg_eq_self]
  refine hp.trans_eq ?_
  congr 1
  funext t
  have hm : -t ∈ Ioo l (-R) ↔ t ∈ Ioo R (-l) := by
    rw [mem_Ioo, mem_Ioo, neg_lt_neg_iff, lt_neg, and_comm]
  have hw : W l r (-t) = W (-r) (-l) t := by
    unfold W
    congr 1
    ring
  simp only [indicator, hm, hw, h.odd t, show -t - x = -(t - -x) by ring, neg_mul,
    neg_div_neg_eq]
private theorem patch_split (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) :
    (∫ t in Ioo l r, diff L l r x t) =
      (∫ t in Ioo l (-R), L t / ((t - x) * W l r t)) +
      ∫ t in Ioo R r, L t / ((t - x) * W l r t) := by
  have hL : Ioo l (-R) ⊆ Ioo l r :=
    fun _ ht => ⟨ht.1, ht.2.trans (hx'.1.trans hx.2)⟩
  have hR : Ioo R r ⊆ Ioo l r :=
    fun _ ht => ⟨(hx.1.trans hx'.2).trans ht.1, ht.2⟩
  have hd : Disjoint (Ioo l (-R)) (Ioo R r) := by
    refine disjoint_left.mpr fun t ht hm => ?_
    exact (ht.2.trans (hx'.1.trans hx'.2)).not_ge hm.1.le
  have hzero : L x = 0 := h.flat x (Ioo_subset_Icc_self hx')
  have hz : ∀ t ∈ Ioo l r \ (Ioo l (-R) ∪ Ioo R r), diff L l r x t = 0 := by
    intro t ht
    have hm : t ∈ Icc (-R) R :=
      ⟨le_of_not_gt fun hlt => ht.2 (Or.inl ⟨ht.1.1, hlt⟩),
       le_of_not_gt fun hrt => ht.2 (Or.inr ⟨hrt, ht.1.2⟩)⟩
    simp [diff, hzero, h.flat t hm]
  have hi := (h.formula hx).1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (union_subset hL hR) hz,
    setIntegral_union hd measurableSet_Ioo (hi.mono_set hL) (hi.mono_set hR)]
  simp only [diff, hzero, sub_zero]
private theorem patch_sign (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) :
    0 ≤ (∫ t in Ioo l r, diff L l r x t) ∧
    (l < -R ∨ R < r → 0 < ∫ t in Ioo l r, diff L l r x t) := by
  have h4 := Profile.R_lt_pi.trans Real.pi_lt_four
  have hleft := h.left (l := l) hx.2 (hx'.2.trans h4).le hx'.1
  have hright := h.tail (r := r) hx.1 ((neg_lt_neg h4).trans hx'.1).le hx'.2
  rw [h.patch_split hx hx']
  by_cases hl : l < -R
  · by_cases hr : R < r
    · have hp := add_pos (hleft hl) (hright hr)
      exact ⟨hp.le, fun _ => hp⟩
    · rw [Ioo_eq_empty hr, setIntegral_empty, add_zero]
      exact ⟨(hleft hl).le, fun _ => hleft hl⟩
  · rw [Ioo_eq_empty hl, setIntegral_empty, zero_add]
    by_cases hr : R < r
    · exact ⟨(hright hr).le, fun _ => hright hr⟩
    · rw [Ioo_eq_empty hr, setIntegral_empty]
      exact ⟨le_rfl, fun he => False.elim (he.elim hl hr)⟩
theorem patch_nonneg (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) :
    0 ≤ ∫ t in Ioo l r, diff L l r x t :=
  (h.patch_sign hx hx').1
theorem patch_pos (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) (he : l < -R ∨ R < r) :
    0 < ∫ t in Ioo l r, diff L l r x t :=
  (h.patch_sign hx hx').2 he
end Krzyz.Average.Test
end

-- === MOD 119: Krzyz.GapSign ===
noncomputable section
open MeasureTheory Real Set
open Krzyz.Profile (R)
namespace Krzyz.Average.Test
variable {F ψ L : ℝ → ℝ} {l r x t : ℝ}
private lemma diff_nonneg_of_mono {A : Set ℝ} (hm : MonotoneOn L A)
    (hx : x ∈ A) (ht : t ∈ A) (hi : t ∈ Ioo l r) :
    0 ≤ diff L l r x t := by
  have hw := (Regularity.weight_pos hi).le
  rcases le_total x t with h | h
  · exact div_nonneg (sub_nonneg.mpr (hm hx ht h)) (mul_nonneg (sub_nonneg.mpr h) hw)
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm ht hx h))
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw)
variable (h : Test F ψ L)
include h
theorem gap_nonneg
    (hleft : ∀ ⦃l r x : ℝ⦄, x < r → x ≤ 4 → -R < x → l < -R →
      0 < ∫ t in Ioo l (-R), L t / ((t - x) * W l r t))
    (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo R (2 * π - R)) (hs : r < x + 3 / 10) :
    0 ≤ ∫ t in Ioo l r, diff L l r x t := by
  have hxn : -R < x := by linarith [hx'.1, Profile.R_pos]
  have hxr : x ≤ 2 * π - R + 3 / 10 := by linarith [hx'.2]
  have hm := Gap.monotoneOn_of_flat h.flat h.increasing
  have hrest (t : ℝ) (ht : t ∈ Ioo l r) (hn : -R ≤ t) : 0 ≤ diff L l r x t :=
    diff_nonneg_of_mono hm ⟨hxn.le, hxr⟩ ⟨hn, by linarith [ht.2, hx'.2]⟩ ht
  by_cases hl : l < -R
  · have hx4 : x ≤ 4 := by
      have hh := hx'.2
      unfold R at hh
      linarith [pi_lt_d2]
    have hp : 0 < L x := Gap.positive_in_gap
      (h.flat R ⟨by linarith [Profile.R_pos], le_rfl⟩) h.increasing ⟨hx'.1, hx'.2.le⟩
    let g (t : ℝ) := L t / ((t - x) * W l r t)
    have htail : 0 < ∫ t in Ioo l (-R), g t := hleft hx.2 hx4 hxn hl
    have hg : IntegrableOn g (Ioo l (-R)) := by
      by_contra hbad
      rw [integral_undef hbad] at htail
      exact (lt_irrefl _) htail
    have hi : IntegrableOn ((Ioo l (-R)).indicator g) (Ioo l r) :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr hg).integrableOn
    have hsub : Ioo l (-R) ⊆ Ioo l r := Ioo_subset_Ioo_right (hxn.trans hx.2).le
    have hc : ∀ t ∈ Ioo l r, (Ioo l (-R)).indicator g t ≤ diff L l r x t := by
      intro t ht
      by_cases hlt : t < -R
      · rw [indicator_of_mem (show t ∈ Ioo l (-R) from ⟨ht.1, hlt⟩)]
        exact div_le_div_of_nonpos_of_le
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hlt.trans hxn).le)
            (Regularity.weight_pos ht).le) (sub_le_self _ hp.le)
      · rw [indicator_of_notMem (show t ∉ Ioo l (-R) from fun h => hlt h.2)]
        exact hrest t ht (le_of_not_gt hlt)
    have hle := setIntegral_mono_on hi (h.formula hx).1 measurableSet_Ioo hc
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub] at hle
    exact htail.le.trans hle
  · exact setIntegral_nonneg measurableSet_Ioo
      fun t ht => hrest t ht ((le_of_not_gt hl).trans ht.1.le)
theorem gap_pos (hx : x ∈ Ioo l r) (hsub : Ioo l r ⊆ Icc R (2 * π - R)) :
    0 < ∫ t in Ioo l r, diff L l r x t := by
  have hi : StrictMonoOn L (Ioo l r) :=
    h.increasing.mono (hsub.trans (Icc_subset_Icc_right (by linarith)))
  have ha : 0 ≤ᵐ[volume.restrict (Ioo l r)] diff L l r x :=
    ae_restrict_of_forall_mem measurableSet_Ioo
      fun _ ht => diff_nonneg_of_mono hi.monotoneOn hx ht ht
  apply (setIntegral_pos_iff_support_of_nonneg_ae ha (h.formula hx).1).mpr
  refine lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hx.2)) (measure_mono ?_)
  intro t ht
  have ht' : t ∈ Ioo l r := ⟨hx.1.trans ht.1, ht.2⟩
  have hp : 0 < diff L l r x t := div_pos (sub_pos.mpr (hi hx ht' ht.1))
    (mul_pos (sub_pos.mpr ht.1) (Regularity.weight_pos ht'))
  exact ⟨Function.mem_support.mpr hp.ne', ht'⟩
end Krzyz.Average.Test
end

-- === MOD 120: Krzyz.ReduceGap ===
noncomputable section
open Set Filter Topology MeasureTheory Real
namespace Krzyz.Average
variable {F ψ : ℝ → ℝ} {l r x c : ℝ}
theorem H_add_period (hp : Function.Periodic F c) (l r x : ℝ) :
    H (l + c) (r + c) F (x + c) = H l r F x := by
  have hi : x + c ∈ Ioo (l + c) (r + c) ↔ x ∈ Ioo l r := by simp
  have ho : (fun t => t + c) ⁻¹' outside (l + c) (r + c) = outside l r := by
    ext t
    simp [outside]
  simp only [H, hi, hp x]
  split
  · rw [← (measurePreserving_add_right volume c).setIntegral_preimage_emb
        (MeasurableEquiv.addRight c).measurableEmbedding, ho]
    simp only [density, W, S, add_sub_add_right_eq_sub, hp _]
  · rfl
private theorem density_neg (l r x t : ℝ) :
    density (-r) (-l) (-x) (-t) = density l r x t := by
  unfold density W S
  rw [show (-x - -r) * (-l - -x) = (x - l) * (r - x) by ring,
    show (-t - -r) * (-t - -l) = (t - l) * (t - r) by ring,
    show -x - -t = -(x - t) by ring, abs_neg]
theorem H_neg (he : Function.Even F) (l r x : ℝ) :
    H (-r) (-l) F (-x) = H l r F x := by
  have hi : -x ∈ Ioo (-r) (-l) ↔ x ∈ Ioo l r := by simp [and_comm]
  have ho : Neg.neg ⁻¹' outside (-r) (-l) = outside l r := by
    ext t
    simp [outside, or_comm]
  simp only [H, hi, he x]
  split
  · rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding, ho]
    simp only [density_neg, he _]
  · rfl
theorem comparison_add_period (hpF : Function.Periodic F c) (hp : Function.Periodic ψ c)
    (l r x : ℝ) :
    F (x + c) + ψ (x + c) - H (l + c) (r + c) F (x + c) =
      F x + ψ x - H l r F x := by
  rw [H_add_period hpF, hpF x, hp x]
theorem comparison_neg (heF : Function.Even F) (he : Function.Even ψ) (l r x : ℝ) :
    F (-x) + ψ (-x) - H (-r) (-l) F (-x) = F x + ψ x - H l r F x := by
  rw [H_neg heF, heF x, he x]
private def NegativeMinimum (F ψ : ℝ → ℝ) (l r x : ℝ) : Prop :=
  x ∈ Ioo l r ∧ F x + ψ x - H l r F x < 0 ∧
    IsLocalMin (fun y => F y + ψ y - H l r F y) x
private theorem NegativeMinimum.translate (hm : NegativeMinimum F ψ l r x)
    (hpF : Function.Periodic F c) (hp : Function.Periodic ψ c) :
    NegativeMinimum F ψ (l + c) (r + c) (x + c) := by
  obtain ⟨hx, hn, hm⟩ := hm
  refine ⟨by simpa using hx, by rwa [comparison_add_period hpF hp], ?_⟩
  have hc : ContinuousAt (fun y => y - c) (x + c) := by fun_prop
  have ha : IsLocalMin (fun y => F y + ψ y - H l r F y) (x + c - c) := by
    simpa using hm
  apply (ha.comp_continuous (g := fun y => y - c) (b := x + c) hc).congr
  apply Eventually.of_forall
  intro y
  simpa only [Function.comp_apply, sub_add_cancel] using
    (comparison_add_period hpF hp l r (y - c)).symm
private theorem NegativeMinimum.reflect (hm : NegativeMinimum F ψ l r x)
    (heF : Function.Even F) (he : Function.Even ψ) :
    NegativeMinimum F ψ (-r) (-l) (-x) := by
  obtain ⟨hx, hn, hm⟩ := hm
  refine ⟨⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩, by rwa [comparison_neg heF he], ?_⟩
  have hc : ContinuousAt (fun y => -y) (-x) := by fun_prop
  have ha : IsLocalMin (fun y => F y + ψ y - H l r F y) (- -x) := by
    simpa using hm
  apply (ha.comp_continuous hc).congr
  apply Eventually.of_forall
  intro y
  simpa only [Function.comp_apply, neg_neg] using (comparison_neg heF he l r (-y)).symm
private theorem NegativeMinimum.reduce (hm : NegativeMinimum F ψ l r x)
    (hpF : Function.Periodic F (2 * π)) (hp : Function.Periodic ψ (2 * π))
    (heF : Function.Even F) (he : Function.Even ψ) :
    ∃ a b z, z ∈ Icc 0 π ∧ NegativeMinimum F ψ a b z := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos x (-π)
  let c := -(k • (2 * π))
  have hz : x + c ∈ Ioc (-π) π := by
    rw [show -π + 2 * π = π by ring, sub_eq_add_neg] at hk
    exact hk
  have hn := hm.translate (hpF.zsmul k).neg (hp.zsmul k).neg
  rcases le_total 0 (x + c) with h | h
  · exact ⟨l + c, r + c, x + c, ⟨h, hz.2⟩, hn⟩
  · exact ⟨-(r + c), -(l + c), -(x + c), ⟨neg_nonneg.mpr h, by linarith [hz.1]⟩,
      hn.reflect heF he⟩
private theorem zero_in_gap (hψ : ∀ y, 0 ≤ ψ y)
    (hs : ∀ y, 0 < ψ y ↔ ∃ k : ℤ,
      y - (k : ℝ) * (2 * π) ∈ Ioo (-(1 + π / 2)) (1 + π / 2))
    (hx : x ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2))) : ψ x = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (hψ x)
  intro hpos
  obtain ⟨k, hk⟩ := (hs x).mp hpos
  rcases le_or_gt k 0 with h | h
  · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast h
    linarith [mul_nonpos_of_nonpos_of_nonneg hk0 two_pi_pos.le, hx.1, hk.2]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right hk1 two_pi_pos.le, hx.2, hk.1]
private theorem gap_start_lt
    (hK : Continuous (fun y => F y + ψ y - H l r F y))
    (hs : ∀ y, 0 < ψ y ↔ ∃ k : ℤ,
      y - (k : ℝ) * (2 * π) ∈ Ioo (-(1 + π / 2)) (1 + π / 2))
    (hint : ∀ y, y ∈ Ioo l r → 0 < ψ y → 0 ≤ F y + ψ y - H l r F y)
    (hx : x ∈ Ioo l r) (hx0 : 0 ≤ x) (hn : F x + ψ x - H l r F x < 0) :
    1 + π / 2 < x := by
  by_contra! hle
  have hneg : ∀ᶠ y in 𝓝 x, F y + ψ y - H l r F y < 0 :=
    hK.continuousAt.eventually_lt continuousAt_const hn
  have hlo : -(1 + π / 2) < x := by linarith [pi_pos]
  have he : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo l r ∧ y ∈ Ioo (-(1 + π / 2)) (1 + π / 2) ∧
      F y + ψ y - H l r F y < 0 := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlo), hneg.filter_mono nhdsWithin_le_nhds]
      with y hy hi hj hn'
    exact ⟨hi, ⟨hj, lt_of_lt_of_le hy hle⟩, hn'⟩
  obtain ⟨y, hy, hpatch, hny⟩ := he.exists
  have hp : 0 < ψ y := (hs y).mpr ⟨0, by simpa using hpatch⟩
  exact hny.not_ge (hint y hy hp)
theorem comparison_of_short_right
    (hm : ∀ l r : ℝ, ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : ∀ x, F x = ψ x - cos x) (hc : Continuous ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (he : Function.Even ψ) (hp : Function.Periodic ψ (2 * π))
    (hs : ∀ x, 0 < ψ x ↔ ∃ k : ℤ,
      x - (k : ℝ) * (2 * π) ∈ Ioo (-(1 + π / 2)) (1 + π / 2))
    (h1 : ∀ x, F x ≤ 1)
    (hint : ∀ l r x, x ∈ Ioo l r → 0 < ψ x → 0 ≤ F x + ψ x - H l r F x)
    (hshort : ∀ l r x, x ∈ Ioo l r →
      x ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2)) →
      r < x + 3 / 10 → 0 ≤ F x + ψ x - H l r F x) :
    ∀ l r x, x ∈ Ioo l r → 0 ≤ F x + ψ x - H l r F x := by
  have hFc : Continuous F := by
    rw [show F = fun t => ψ t - cos t from funext hF]
    exact hc.sub continuous_cos
  have hB (t : ℝ) : |F t| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [hF t, hψ t, cos_le_one t], h1 t⟩
  have heF : Function.Even F := by
    intro t
    rw [hF, hF, he t, cos_neg]
  have hpF : Function.Periodic F (2 * π) := by
    intro t
    rw [hF, hF, hp t, cos_add_two_pi]
  intro a b y _
  by_contra! hneg
  obtain ⟨z, hz, hzn, hzm⟩ := exists_negative_min (hm a b) hFc hB hc hψ hneg
  have hmin : NegativeMinimum F ψ a b z := ⟨hz, hzn, hzm⟩
  obtain ⟨l, r, x, hxπ, hx, hn, hmin'⟩ := hmin.reduce hpF hp heF he
  have hK : Continuous (fun t => F t + ψ t - H l r F t) :=
    (hFc.add hc).sub (H_continuous_of_mass (hm l r) hFc hB)
  have hR := gap_start_lt hK hs (hint l r) hx hxπ.1 hn
  have hg : x ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2)) :=
    ⟨hR, by linarith [hxπ.2]⟩
  have hzero : ∀ᶠ t in 𝓝 x, ψ t = 0 := by
    filter_upwards [Ioo_mem_nhds hg.1 hg.2] with t ht
    exact zero_in_gap hψ hs ht
  have hcos : ∀ᶠ t in 𝓝 x, F t = -cos t := by
    filter_upwards [hzero] with t ht
    rw [hF, ht, zero_sub]
  have hd := short_side_of_gap_min (hm l r) hFc hB h1 hx ⟨hR, hxπ.2⟩ hzero hcos hn hmin'
  rcases min_lt_iff.mp hd with hleft | hright
  ·
    have hi : -x + 2 * π ∈ Ioo (-r + 2 * π) (-l + 2 * π) :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hj : -x + 2 * π ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2)) :=
      ⟨by linarith [hg.2], by linarith [hg.1]⟩
    have h := hshort _ _ _ hi hj (by linarith)
    rw [comparison_add_period hpF hp, comparison_neg heF he] at h
    exact hn.not_ge h
  · exact hn.not_ge (hshort _ _ _ hx hg (by linarith))
end Krzyz.Average
end

-- === MOD 121: Krzyz.StrictGap ===
noncomputable section
open Set Real
namespace Krzyz.Average
variable {F ψ : ℝ → ℝ} {l r c R T : ℝ}
theorem tight_add_period_iff (hpF : Function.Periodic F c) (hp : Function.Periodic ψ c)
    (l r : ℝ) :
    (∀ x ∈ Ioo (l + c) (r + c), F x + ψ x - H (l + c) (r + c) F x = 0) ↔
      ∀ x ∈ Ioo l r, F x + ψ x - H l r F x = 0 := by
  constructor
  · intro h x hx
    have heq := h (x + c) (by simpa using hx)
    rwa [comparison_add_period hpF hp] at heq
  · intro h x hx
    have hy : x - c ∈ Ioo l r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa only [sub_add_cancel] using
      (comparison_add_period hpF hp l r (x - c)).trans (h (x - c) hy)
theorem exists_sub_period_patch_or_gap (hT : 0 < T) (hR : 0 < R) (hlr : l < r) :
    ∃ k : ℤ,
      (Ioo (l - (k : ℝ) * T) (r - (k : ℝ) * T) ∩ Ioo (-R) R).Nonempty ∨
        Ioo (l - (k : ℝ) * T) (r - (k : ℝ) * T) ⊆ Icc R (T - R) := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico hT l (-R)
  rw [zsmul_eq_mul] at hk
  rcases lt_or_ge (l - (k : ℝ) * T) R with hleft | hleft
  · refine ⟨k, Or.inl ?_⟩
    rw [Ioo_inter_Ioo, nonempty_Ioo, max_eq_left hk.1]
    exact lt_min (sub_lt_sub_right hlr _) hleft
  rcases le_or_gt (r - (k : ℝ) * T) (T - R) with hright | hright
  · exact ⟨k, Or.inr fun _ hx => ⟨hleft.trans hx.1.le, hx.2.le.trans hright⟩⟩
  refine ⟨k + 1, Or.inl ?_⟩
  rw [Ioo_inter_Ioo, nonempty_Ioo, Int.cast_add, Int.cast_one, add_mul, one_mul]
  rw [max_eq_right (by linarith [hk.2])]
  exact lt_min (by linarith) (by linarith)
theorem match_of_tight
    (hpF : Function.Periodic F (2 * π)) (hp : Function.Periodic ψ (2 * π))
    (hint : ∀ a b : ℝ, a < b → (Ioo a b ∩ Ioo (-(1 + π / 2)) (1 + π / 2)).Nonempty →
      (a ≠ -(1 + π / 2) ∨ b ≠ 1 + π / 2) →
      ∃ x ∈ Ioo a b, 0 < F x + ψ x - H a b F x)
    (hgap : ∀ a b : ℝ, a < b → Ioo a b ⊆ Icc (1 + π / 2) (2 * π - (1 + π / 2)) →
      ∃ x ∈ Ioo a b, 0 < F x + ψ x - H a b F x)
    (hlr : l < r) (heq : ∀ x ∈ Ioo l r, F x + ψ x - H l r F x = 0) :
    ∃ k : ℤ, l = -(1 + π / 2) + (k : ℝ) * (2 * π) ∧
      r = 1 + π / 2 + (k : ℝ) * (2 * π) := by
  obtain ⟨k, hk⟩ := exists_sub_period_patch_or_gap two_pi_pos
    (show 0 < 1 + π / 2 by positivity) hlr
  let a := l - (k : ℝ) * (2 * π)
  let b := r - (k : ℝ) * (2 * π)
  have hab : a < b := sub_lt_sub_right hlr _
  have ht : ∀ x ∈ Ioo a b, F x + ψ x - H a b F x = 0 :=
    (tight_add_period_iff (hpF.int_mul k) (hp.int_mul k) a b).mp (by simpa [a, b] using heq)
  have hno : ¬ ∃ x ∈ Ioo a b, 0 < F x + ψ x - H a b F x := by
    rintro ⟨x, hx, hpos⟩
    exact hpos.ne (ht x hx).symm
  rcases hk with hi | hg
  · have he : a = -(1 + π / 2) ∧ b = 1 + π / 2 := by
      by_contra! hne
      apply hno
      apply hint a b hab hi
      tauto
    exact ⟨k, sub_eq_iff_eq_add.mp he.1, sub_eq_iff_eq_add.mp he.2⟩
  · exact (hno (hgap a b hab hg)).elim
end Krzyz.Average
end

-- === MOD 122: Krzyz.Comparison ===
noncomputable section
open MeasureTheory Real Set
open Krzyz.Profile (R)
namespace Krzyz.Average.Test
variable {F ψ L : ℝ → ℝ} (h : Test F ψ L) {l r x : ℝ}
include h
private theorem of_diff_nonneg (hx : x ∈ Ioo l r)
    (hd : 0 ≤ ∫ t in Ioo l r, diff L l r x t) :
    0 ≤ correction F ψ l r x := by
  rw [h.correction_eq hx]
  exact add_nonneg (add_nonneg (h.psi_sub_central_nonneg x) (h.H_central_nonneg hx))
    (mul_nonneg (div_pos (Regularity.weight_pos hx) pi_pos).le hd)
private theorem of_diff_pos (hx : x ∈ Ioo l r)
    (hd : 0 < ∫ t in Ioo l r, diff L l r x t) :
    0 < correction F ψ l r x := by
  rw [h.correction_eq hx]
  exact add_pos_of_nonneg_of_pos (add_nonneg (h.psi_sub_central_nonneg x) (h.H_central_nonneg hx))
    (mul_pos (div_pos (Regularity.weight_pos hx) pi_pos) hd)
private theorem lower_on_patch (hx : x ∈ Ioo l r) (ha : 0 < ψ x) :
    0 ≤ correction F ψ l r x := by
  obtain ⟨k, hk⟩ := (h.active x).mp ha
  let c := (k : ℝ) * (2 * π)
  have ht : x - c ∈ Ioo (l - c) (r - c) := by simpa using hx
  have ht' := h.of_diff_nonneg ht (h.patch_nonneg ht hk)
  rw [correction, ← comparison_add_period (h.period_F.int_mul k).neg (h.period.int_mul k).neg]
  exact ht'
theorem lower (l r x : ℝ) (hx : x ∈ Ioo l r) : 0 ≤ correction F ψ l r x := by
  refine comparison_of_short_right (fun _ _ _ ht => (primitive_mass ht).2)
    h.eq h.cont h.nonneg h.even h.period h.active h.F_le_one
    (fun _ _ _ ht ha => h.lower_on_patch ht ha) ?_ l r x hx
  intro a b y hy hy' hs
  exact h.of_diff_nonneg hy (h.gap_nonneg (@Test.left _ _ _ h) hy hy' hs)
private theorem strict_on_patch (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R)
    (hne : l ≠ -R ∨ r ≠ R) : 0 < correction F ψ l r x := by
  by_cases ho : l > -R ∨ r < R
  · rw [h.correction_eq hx]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (h.psi_sub_central_nonneg x) (h.H_central_pos hx ho))
      (mul_nonneg (div_pos (Regularity.weight_pos hx) pi_pos).le (h.patch_nonneg hx hx'))
  · have ht : l < -R ∨ R < r := by
      rcases hne with hl | hr
      · exact Or.inl (lt_of_le_of_ne (le_of_not_gt (not_or.mp ho).1) hl)
      · exact Or.inr (lt_of_le_of_ne (le_of_not_gt (not_or.mp ho).2) hr.symm)
    exact h.of_diff_pos hx (h.patch_pos hx hx' ht)
theorem tight (hlr : l < r) (he : ∀ x ∈ Ioo l r, correction F ψ l r x = 0) :
    ∃ k : ℤ, l = -R + (k : ℝ) * (2 * π) ∧ r = R + (k : ℝ) * (2 * π) := by
  refine match_of_tight h.period_F h.period ?_ ?_ hlr he
  · rintro a b _ ⟨y, hy, hy'⟩ hne
    exact ⟨y, hy, h.strict_on_patch hy hy' hne⟩
  · intro a b hab hg
    obtain ⟨y, hy⟩ := nonempty_Ioo.mpr hab
    exact ⟨y, hy, h.of_diff_pos hy (h.gap_pos hy hg)⟩
theorem tight_iff (hlr : l < r) :
    (∀ x ∈ Ioo l r, correction F ψ l r x = 0) ↔
      ∃ k : ℤ, l = -R + (k : ℝ) * (2 * π) ∧ r = R + (k : ℝ) * (2 * π) := by
  refine ⟨h.tight hlr, ?_⟩
  rintro ⟨k, rfl, rfl⟩
  exact (tight_add_period_iff (h.period_F.int_mul k) (h.period.int_mul k) (-R) R).mpr
    (fun _ hx => h.correction_model hx)
theorem strict_somewhere (hlr : l < r)
    (hne : ¬ ∃ k : ℤ, l = -R + (k : ℝ) * (2 * π) ∧ r = R + (k : ℝ) * (2 * π)) :
    ∃ x ∈ Ioo l r, 0 < correction F ψ l r x := by
  by_contra! hn
  exact hne (h.tight hlr fun x hx => le_antisymm (hn x hx) (h.lower l r x hx))
end Krzyz.Average.Test
end

-- === MOD 123: Krzyz.Critical ===
noncomputable section
open Set Filter Topology Complex Asymptotics MeasureTheory
open Krzyz.Slit (upper upper_open)
namespace Krzyz.Phase.Graph
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} (g : Graph a n)
    {t : ℝ}
theorem critical_real (hzero : deriv (Q a n) (g.X₀ t) = 0) :
    g.X₀ t = (g.χ.symm t : ℂ) :=
  g.X₀_real (of_not_not fun h => nonreal_deriv_ne_zero a g.hn g.circle h hzero)
theorem critical_order (hzero : deriv (Q a n) (g.X₀ t) = 0) :
    iteratedDeriv 3 (Q a n) (g.X₀ t) ≠ 0 := by
  have h := g.X₀_regular t
  rw [g.critical_real hzero] at h ⊢
  exact iteratedDeriv_three_Q_ne_zero a g.hn g.hN h
theorem isolated (t : ℝ) :
    ∀ᶠ s in 𝓝 t, deriv (Q a n) (g.X₀ s) = 0 → s = t := by
  have ha := (analytic_Q a (g.X₀_regular t)).deriv
  have h := ha.eventually_eq_zero_or_eventually_ne_zero
  rcases h with h | h
  · have hne := g.critical_order h.self_of_nhds
    have he : deriv (Q a n) =ᶠ[𝓝 (g.X₀ t)] fun _ => (0 : ℂ) := h
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq] at hne
    simp at hne
  have he : ∀ᶠ z in 𝓝 (g.X₀ t), z ≠ g.X₀ t → deriv (Q a n) z ≠ 0 :=
    eventually_nhdsWithin_iff.mp h
  filter_upwards [(g.X₀_continuous.tendsto t).eventually he] with s hs
  intro hz
  exact g.X₀_inj (of_not_not fun hn => hs hn hz)
theorem finite_critical (c d : ℝ) :
    {t ∈ uIcc c d | deriv (Q a n) (g.X₀ t) = 0}.Finite := by
  let U (x : ℝ) := {t | deriv (Q a n) (g.X₀ t) = 0 → t = x}
  obtain ⟨s, -, hs⟩ := isCompact_uIcc.elim_nhds_subcover (s := uIcc c d)
    U (fun x _ => g.isolated x)
  refine s.finite_toSet.subset ?_
  intro t ht
  obtain ⟨x, hx, htx⟩ := mem_iUnion₂.mp (hs ht.1)
  exact (show t = x from htx ht.2).symm ▸ hx
theorem countable_critical : {t | deriv (Q a n) (g.X₀ t) = 0}.Countable := by
  refine (countable_iUnion fun m : ℕ => (g.finite_critical (-m) m).countable).mono ?_
  intro t ht
  obtain ⟨m, hm⟩ := exists_nat_gt |t|
  exact mem_iUnion.mpr ⟨m, Icc_subset_uIcc (abs_le.mp hm.le), ht⟩
theorem critical_bound {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (hzero : deriv (Q a n) (g.X₀ t) = 0) :
    deriv X =O[𝓝[Krzyz.Slit.upper] (t : ℂ)] (fun z => ‖z - t‖ ^ (-2/3 : ℝ)) := by
  have hb : Endpoint.Branch (Q a n) X (g.X₀ t) (𝓝[Krzyz.Slit.upper] (t : ℂ)) := by
    refine ⟨g.X₀_approach hX t, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine ⟨(hX.1 z hz).differentiableAt, ?_⟩
    filter_upwards [upper_open.mem_nhds hz] with w hw using (hX.2 w hw).2.1
  have ht : Tendsto id (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝[≠] (Q a n (g.X₀ t))) := by
    rw [g.X₀_value]
    apply tendsto_id.mono_right (nhdsWithin_mono _ ?_)
    intro z hz he
    change z = (t : ℂ) at he
    subst z
    simp [Krzyz.Slit.upper] at hz
  have hd := (Endpoint.estimates hb ht (analytic_Q a (g.X₀_regular t)) hzero
    (Or.inr (g.critical_order hzero))).2
  rw [g.X₀_value] at hd
  exact hd
theorem integrable_D (c d : ℝ) : IntervalIntegrable g.D volume c d := by
  obtain ⟨X, hX⟩ := primary a g.hn
  have hc : ContinuousOn (deriv X) Krzyz.Slit.upper :=
    fun _ hz => (hX.1 _ hz).deriv.continuousAt.continuousWithinAt
  classical
  let S := (g.finite_critical c d).toFinset
  refine (Slit.line_limit_interval (f := g.D) hc S c d ?_ ?_).1
  · intro t ht hn
    exact g.derivative_limit hX fun he =>
      hn ((g.finite_critical c d).mem_toFinset.mpr ⟨ht, he⟩)
  intro t _ h
  exact ⟨-2/3, by norm_num, g.critical_bound hX
    (((g.finite_critical c d).mem_toFinset.mp h).2)⟩
theorem integrable_ρ (c d : ℝ) : IntegrableOn g.ρ (Ioo c d) := by
  have hi := intervalIntegrable_iff.mp (g.integrable_D c d)
  exact IntegrableOn.mono_set hi.re (Ioo_subset_Ioc_self.trans Ioc_subset_uIoc)
end Krzyz.Phase.Graph
end

-- === MOD 124: Krzyz.Fold ===
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace Krzyz.Period
section Translates
variable {T c : ℝ} {s : Set ℝ}
theorem tsum_lintegral_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (f : ℝ → ℝ≥0∞) :
    (∑' k : ℤ, ∫⁻ x in s, f (x - k • T)) = ∫⁻ x, f x := by
  let e : ℤ ≃ AddSubgroup.zmultiples T :=
    Equiv.ofInjective (fun k : ℤ => k • T) (zsmul_left_strictMono hT).injective
  rw [Measure.restrict_congr_set hs, (isAddFundamentalDomain_Ioc hT c volume).lintegral_eq_tsum' f,
    ← e.tsum_eq]
  apply tsum_congr
  intro k
  change (∫⁻ x in Ioc c (c + T), f (x - k • T)) =
    ∫⁻ x in Ioc c (c + T), f (-(k • T) + x)
  simp_rw [sub_eq_add_neg, add_comm _ (-(k • T))]
variable {E : Type*} [NormedAddCommGroup E] {h : ℝ → E}
theorem tsum_integral_translates [NormedSpace ℝ E] (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hh : Integrable h) :
    (∑' k : ℤ, ∫ x in s, h (x - k • T)) = ∫ x, h x := by
  let e : ℤ ≃ AddSubgroup.zmultiples T :=
    Equiv.ofInjective (fun k : ℤ => k • T) (zsmul_left_strictMono hT).injective
  rw [Measure.restrict_congr_set hs, (isAddFundamentalDomain_Ioc hT c volume).integral_eq_tsum' h hh,
    ← e.tsum_eq]
  apply tsum_congr
  intro k
  change (∫ x in Ioc c (c + T), h (x - k • T)) =
    ∫ x in Ioc c (c + T), h (-(k • T) + x)
  simp_rw [sub_eq_add_neg, add_comm _ (-(k • T))]
private lemma measurable_translate (hh : Integrable h) (k : ℤ) :
    AEStronglyMeasurable (fun x => h (x - k • T)) (volume.restrict s) :=
  ((measurePreserving_sub_right volume (k • T)).integrable_comp_of_integrable hh
    |>.integrableOn (s := s)).aestronglyMeasurable
theorem lintegral_tsum_enorm_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hh : Integrable h) :
    (∫⁻ x in s, ∑' k : ℤ, ‖h (x - k • T)‖ₑ) = ∫⁻ x, ‖h x‖ₑ := by
  rw [lintegral_tsum (fun k : ℤ => (measurable_translate (s := s) (T := T) hh k).enorm)]
  exact tsum_lintegral_translates hT hs (fun x => ‖h x‖ₑ)
theorem ae_summable_norm_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hh : Integrable h) :
    ∀ᵐ x ∂volume.restrict s, Summable (fun k : ℤ => ‖h (x - k • T)‖) := by
  have hi : (∫⁻ x in s, ∑' k : ℤ, ‖h (x - k • T)‖ₑ) < ∞ := by
    rw [lintegral_tsum_enorm_translates hT hs hh]
    exact hh.2
  have hm : AEMeasurable (fun x => ∑' k : ℤ, ‖h (x - k • T)‖ₑ) (volume.restrict s) :=
    AEMeasurable.tsum (fun k : ℤ =>
      (measurable_translate (s := s) (T := T) hh k).enorm)
  exact (ae_lt_top' hm hi.ne).mono fun _ hx => tsum_enorm_ne_top_iff_summable_norm.mp hx.ne
theorem integrableOn_tsum_translates [CompleteSpace E] (hT : 0 < T)
    (hs : s =ᵐ[volume] Ioc c (c + T)) (hh : Integrable h) :
    IntegrableOn (fun x => ∑' k : ℤ, h (x - k • T)) s := by
  refine ⟨AEStronglyMeasurable.tsum (fun k : ℤ =>
    measurable_translate (s := s) (T := T) hh k), ?_⟩
  calc
    (∫⁻ x in s, ‖∑' k : ℤ, h (x - k • T)‖ₑ) ≤
        (∫⁻ x in s, ∑' k : ℤ, ‖h (x - k • T)‖ₑ) :=
      lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = ∫⁻ x, ‖h x‖ₑ := lintegral_tsum_enorm_translates hT hs hh
    _ < ∞ := hh.2
theorem integral_tsum_translates [NormedSpace ℝ E] [CompleteSpace E] (hT : 0 < T)
    (hs : s =ᵐ[volume] Ioc c (c + T)) (hh : Integrable h) :
    (∫ x in s, ∑' k : ℤ, h (x - k • T)) = ∫ x, h x := by
  rw [integral_tsum (fun k : ℤ => measurable_translate (s := s) (T := T) hh k)]
  · exact tsum_integral_translates hT hs hh
  · rw [tsum_lintegral_translates hT hs (fun x => ‖h x‖ₑ)]
    exact (show (∫⁻ x, ‖h x‖ₑ) < ∞ from hh.2).ne
theorem ae_summable_norm_translates_line (hT : 0 < T) (hh : Integrable h) :
    ∀ᵐ x, Summable (fun k : ℤ => ‖h (x - k • T)‖) := by
  have hall : ∀ᵐ x, ∀ m : ℤ, x ∈ Ioc (m • T) (m • T + T) →
      Summable (fun k : ℤ => ‖h (x - k • T)‖) := by
    refine ae_all_iff.mpr fun m => (ae_restrict_iff' measurableSet_Ioc).mp ?_
    exact ae_summable_norm_translates hT (Filter.EventuallyEq.refl _ _) hh
  refine hall.mono fun x hx => ?_
  obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ioc hT x 0
  rw [mem_Ioc, zero_add, sub_pos, sub_le_iff_le_add, add_comm T] at hm
  exact hx m hm
theorem ae_tsum_all_translates [CompleteSpace E] {ι : Type*} [Fintype ι]
    {g : ι → ℝ → E} (hT : 0 < T) (hi : ∀ i, Integrable (g i)) :
    ∀ᵐ x, (∑' b : ι × ℤ, g b.1 (x - b.2 • T)) = ∑ i, ∑' k : ℤ, g i (x - k • T) := by
  have hall : ∀ᵐ x, ∀ i, Summable (fun k : ℤ => ‖g i (x - k • T)‖) :=
    ae_all_iff.mpr fun i => ae_summable_norm_translates_line hT (hi i)
  refine hall.mono fun x hx => ?_
  have hsum : Summable (fun b : ι × ℤ => g b.1 (x - b.2 • T)) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨hx, (hasSum_fintype _).summable⟩
  rw [hsum.tsum_prod, tsum_fintype]
theorem ae_density_of_ungrouped {ι : Type*} [Fintype ι] {ρ : ℝ → ℝ}
    {g : ι → ℝ → ℝ} {bad : Set ℝ} (hT : 0 < T) (hi : ∀ i, Integrable (g i))
    (hb : bad.Countable)
    (hd : ∀ x ∉ bad, ρ x + ∑' b : ι × ℤ, g b.1 (x - b.2 • T) = 1) :
    ∀ᵐ x, ρ x + ∑ i, ∑' k : ℤ, g i (x - k • T) = 1 := by
  refine ((ae_tsum_all_translates hT hi).and (hb.ae_notMem volume)).mono fun x hx => ?_
  rw [← hx.1]
  exact hd x hx.2
end Translates
section PeriodicTest
variable {T c : ℝ} {s : Set ℝ} {f h : ℝ → ℝ}
theorem integrable_periodic_mul {μ : Measure ℝ} (hT : 0 < T) (hc : Continuous f)
    (hp : Function.Periodic f T) (hh : Integrable h μ) :
    Integrable (fun x => f x * h x) μ := by
  obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous hT.ne' hc).exists_norm_le
  exact hh.bdd_mul hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC _ (mem_range_self x))
theorem integral_mul_tsum_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hc : Continuous f) (hp : Function.Periodic f T) (hh : Integrable h) :
    (∫ x in s, f x * ∑' k : ℤ, h (x - k • T)) = ∫ x, f x * h x := by
  rw [← integral_tsum_translates hT hs (integrable_periodic_mul hT hc hp hh)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by rw [(hp.zsmul k).sub_eq x]
end PeriodicTest
section Density
variable {N : ℕ} (p : Period N) {T c : ℝ} {h : Fin N → ℝ → ℝ}
public def DensityIdentity (T : ℝ) (h : Fin N → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict p.domain, p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1
theorem densityIdentity_of_countable {bad : Set ℝ} (hb : bad.Countable)
    (hd : ∀ x ∈ p.domain, x ∉ bad → p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1) :
    p.DensityIdentity T h :=
  (ae_restrict_iff' p.measurable).2
    ((hb.ae_notMem volume).mono fun x hx hdom => hd x hdom hx)
theorem integrableOn_density_of_translates (hT : 0 < T)
    (hs : p.domain =ᵐ[volume] Ioc c (c + T)) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) : IntegrableOn p.ρ p.domain := by
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) p.domain := by
    rw [IntegrableOn, Measure.restrict_congr_set hs]
    exact integrable_const _
  have hsum := integrable_finsetSum Finset.univ
    (fun i _ => integrableOn_tsum_translates hT hs (hi i))
  exact (hone.sub hsum).congr (hd.mono fun _ hx => (eq_sub_iff_add_eq.mpr hx).symm)
theorem integrableOn_density_mul_F (hT : 0 < T) (hc : Continuous p.F)
    (hp : Function.Periodic p.F T) (hr : IntegrableOn p.ρ p.domain) :
    IntegrableOn (fun x => p.ρ x * p.F x) p.domain := by
  simp_rw [mul_comm (p.ρ _)]
  exact integrable_periodic_mul hT hc hp hr
theorem integral_eq_sum_of_translates (hT : 0 < T)
    (hs : p.domain =ᵐ[volume] Ioc c (c + T)) (hc : Continuous p.F)
    (hp : Function.Periodic p.F T) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) :
    (∫ x in p.domain, p.F x) = (∫ x in p.domain, p.ρ x * p.F x) +
      ∑ i, ∫ x, p.F x * h i x := by
  let g : Fin N → ℝ → ℝ := fun i x => p.F x * ∑' k : ℤ, h i (x - k • T)
  have hg (i : Fin N) : IntegrableOn (g i) p.domain :=
    integrable_periodic_mul hT hc hp (integrableOn_tsum_translates hT hs (hi i))
  have hr := p.integrableOn_density_mul_F hT hc hp
    (p.integrableOn_density_of_translates hT hs hi hd)
  calc
    _ = ∫ x in p.domain, p.ρ x * p.F x + ∑ i, g i x := by
      apply integral_congr_ae
      refine hd.mono fun x hx => ?_
      dsimp only [g]
      rw [← Finset.mul_sum, mul_comm (p.ρ x), ← mul_add, hx, mul_one]
    _ = _ := by
      rw [integral_add hr (integrable_finsetSum Finset.univ fun i _ => hg i),
        integral_finsetSum Finset.univ fun i _ => hg i]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
        integral_mul_tsum_translates hT hs hc hp (hi i))
public def TracePairing (h : Fin N → ℝ → ℝ) : Prop :=
  ∀ i, (∫ x, p.F x * h i x) = ∫ x in p.pieces i, p.ρ x * (p.F x - p.H i x)
theorem balance_of_translates (hT : 0 < T) (hs : p.domain =ᵐ[volume] Ioc c (c + T))
    (hc : Continuous p.F) (hp : Function.Periodic p.F T) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) (hj : p.TracePairing h) :
    (∫ x in p.domain, p.F x) = (∫ x in p.domain, p.ρ x * p.F x) +
      ∑ i, ∫ x in p.pieces i, p.ρ x * (p.F x - p.H i x) := by
  rw [p.integral_eq_sum_of_translates hT hs hc hp hi hd]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => hj i)
theorem densityIdentity_of_translated_exceptions {bad : Set ℝ} (hb : bad.Countable)
    (hd : ∀ x ∈ p.domain, (∀ k : ℤ, x - k • T ∉ bad) →
      p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1) : p.DensityIdentity T h := by
  apply p.densityIdentity_of_countable (bad := ⋃ k : ℤ, (fun x => x + k • T) '' bad)
    (countable_iUnion fun _ => hb.image _)
  intro x hx hx'
  apply hd x hx
  intro k hbad
  exact hx' (mem_iUnion.mpr ⟨k, x - k • T, hbad, sub_add_cancel _ _⟩)
theorem integrableOn_correction (hr : IntegrableOn p.ρ p.domain)
    (hf : IntegrableOn (fun x => p.ρ x * p.F x) p.domain) (i : Fin N)
    (hc : ContinuousOn (p.H i) (p.pieces i))
    (hb : ∃ C, ∀ x ∈ p.pieces i, ‖p.H i x‖ ≤ C) :
    IntegrableOn (fun x => p.ρ x * (p.F x - p.H i x)) (p.pieces i) := by
  obtain ⟨C, hC⟩ := hb
  have hm := (p.isOpen i).measurableSet
  have hH : IntegrableOn (fun x => p.ρ x * p.H i x) (p.pieces i) :=
    (hr.mono_set (p.inside i)).mul_bdd (hc.aestronglyMeasurable hm)
      ((ae_restrict_mem hm).mono hC)
  simp_rw [mul_sub]
  exact (hf.mono_set (p.inside i)).sub hH
theorem moments_of_translates {n : ℕ} {M : ℝ} (hT : 0 < T)
    (hs : p.domain =ᵐ[volume] Ioc c (c + T)) (hc : Continuous p.F)
    (hp : Function.Periodic p.F T) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) (hj : p.TracePairing h)
    (hcor : ∀ i, IntegrableOn (fun x => p.ρ x * (p.F x - p.H i x)) (p.pieces i))
    (hmean : (∫ x in p.domain, p.F x) = 2 * Real.pi * (n : ℝ) / Real.exp 1)
    (hcoeff : (∫ x in p.domain, p.ρ x * Real.cos x) = -(Real.pi * (n : ℝ) * M)) :
    p.Moments n M := by
  have hr := p.integrableOn_density_of_translates hT hs hi hd
  have hf := p.integrableOn_density_mul_F hT hc hp hr
  have hcos : IntegrableOn (fun x => p.ρ x * Real.cos x) p.domain :=
    hr.mul_bdd Real.continuous_cos.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one x)
  refine ⟨?_, hcos, hcor, hmean, hcoeff, p.balance_of_translates hT hs hc hp hi hd hj⟩
  have e : (fun x => p.ρ x * p.ψ x) = fun x => p.ρ x * p.F x + p.ρ x * Real.cos x := by
    funext x
    rw [← mul_add, F, sub_add_cancel]
  rw [e]
  exact hf.add hcos
end Density
section Shift
variable {T c : ℝ} {s : Set ℝ}
theorem periodic_tsum_translates {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (T : ℝ) (h : ℝ → E) : Function.Periodic (fun x => ∑' k : ℤ, h (x - k • T)) T := by
  intro x
  refine Eq.trans ?_ ((Equiv.subRight (1 : ℤ)).tsum_eq (fun k : ℤ => h (x - k • T)))
  apply tsum_congr
  intro k
  change h (x + T - k • T) = h (x - (k - 1) • T)
  rw [sub_smul, one_smul, sub_sub_eq_add_sub]
theorem setIntegral_eq_of_periodic_ae {f g : ℝ → ℝ} (hT : 0 ≤ T)
    (hs : s =ᵐ[volume] Ioc c (c + T)) (hfg : f =ᵐ[volume] g)
    (hg : Function.Periodic g T) :
    (∫ x in s, f x) = ∫ x in (0 : ℝ)..T, f x := by
  rw [Measure.restrict_congr_set hs, ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hT),
    intervalIntegral.integral_congr_ae_restrict (hfg.restrict), hg.intervalIntegral_add_eq c 0,
    zero_add]
  exact intervalIntegral.integral_congr_ae_restrict hfg.symm.restrict
theorem integral_density_mul_of_periodic {N : ℕ} {h : Fin N → ℝ → ℝ} {ρ g : ℝ → ℝ}
    (hT : 0 ≤ T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hd : ∀ᵐ x, ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1)
    (hg : Function.Periodic g T) :
    (∫ x in s, ρ x * g x) = ∫ x in (0 : ℝ)..T, ρ x * g x := by
  let r := fun x => 1 - ∑ i, ∑' k : ℤ, h i (x - k • T)
  have hr : Function.Periodic r T := by
    intro x
    exact congrArg (1 - ·) (Finset.sum_congr rfl fun i _ => periodic_tsum_translates T (h i) x)
  apply setIntegral_eq_of_periodic_ae hT hs _ (hr.mul hg)
  exact hd.mono fun x hx => congrArg (· * g x) (eq_sub_iff_add_eq.mpr hx)
theorem mean_of_short_period {n : ℕ} {f : ℝ → ℝ}
    (hs : s =ᵐ[volume] Ioc c (c + 2 * Real.pi * n)) (hc : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi))
    (hm : (∫ x in (0 : ℝ)..2 * Real.pi, f x) = 2 * Real.pi / Real.exp 1) :
    (∫ x in s, f x) = 2 * Real.pi * (n : ℝ) / Real.exp 1 := by
  have e : (n : ℤ) • (2 * Real.pi) = 2 * Real.pi * n := by
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm]
  have hp' := hp.zsmul n
  rw [e] at hp'
  rw [setIntegral_eq_of_periodic_ae (by positivity) hs (Filter.EventuallyEq.refl _ _) hp']
  have h := hp.intervalIntegral_add_zsmul_eq n 0 (fun a b => hc.intervalIntegrable a b)
  rw [e, zero_add, zero_add, hm, zsmul_eq_mul, Int.cast_natCast] at h
  rw [h]
  ring
end Shift
theorem moments_of_short_period {N n : ℕ} (p : Period N) {c M : ℝ}
    {h : Fin N → ℝ → ℝ} (hn : 1 ≤ n)
    (hs : p.domain =ᵐ[volume] Ioc c (c + 2 * Real.pi * n))
    (hc : Continuous p.F) (hp : Function.Periodic p.F (2 * Real.pi))
    (hi : ∀ i, Integrable (h i))
    (hd : ∀ᵐ x, p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • (2 * Real.pi * n)) = 1)
    (hj : p.TracePairing h)
    (hH : ∀ i, ContinuousOn (p.H i) (p.pieces i))
    (hb : ∀ i, ∃ C, ∀ x ∈ p.pieces i, ‖p.H i x‖ ≤ C)
    (hmean : (∫ x in (0 : ℝ)..2 * Real.pi, p.F x) = 2 * Real.pi / Real.exp 1)
    (hcoeff : (∫ x in (0 : ℝ)..2 * Real.pi * n, p.ρ x * Real.cos x) =
      -(Real.pi * (n : ℝ) * M)) : p.Moments n M := by
  have hT : 0 < 2 * Real.pi * n := by positivity
  have hper : Function.Periodic p.F (2 * Real.pi * n) := by
    simpa only [nsmul_eq_mul, mul_comm (n : ℝ)] using hp.nsmul n
  have hcos : Function.Periodic Real.cos (2 * Real.pi * n) := by
    simpa only [nsmul_eq_mul, mul_comm (n : ℝ)] using Real.cos_periodic.nsmul n
  have hd' : p.DensityIdentity (2 * Real.pi * n) h := ae_restrict_of_ae hd
  have hr := p.integrableOn_density_of_translates hT hs hi hd'
  have hf := p.integrableOn_density_mul_F hT hc hper hr
  exact p.moments_of_translates hT hs hc hper hi hd' hj
    (fun i => p.integrableOn_correction hr hf i (hH i) (hb i))
    (mean_of_short_period hs hc hp hmean)
    ((integral_density_mul_of_periodic hT.le hs hd hcos).trans hcoeff)
end Krzyz.Period
end

-- === MOD 125: Krzyz.Data ===
noncomputable section
open Set MeasureTheory
namespace Krzyz.Phase.Graph.Reps
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)
public def data (ψ : ℝ → ℝ) : Period N where
  domain := Ioc s.c (s.c + period n)
  measurable := measurableSet_Ioc
  pieces := s.pieces
  inside := s.inside
  isOpen := fun _ => isOpen_Ioo
  pairwise := s.pairwise
  ρ := g.ρ
  ψ := ψ
  H := fun i => Average.H (s.L i) (s.R i) (fun x => ψ x - Real.cos x)
theorem comparison {ψ : ℝ → ℝ} (hp : ∀ t, 0 ≤ ψ t)
    (hlower : ∀ l r x : ℝ, x ∈ Ioo l r →
      0 ≤ Average.correction (fun t => ψ t - Real.cos t) ψ l r x) :
    (s.data ψ).Comparison where
  density _ _ hx := g.ρ_pos (g.regular_above (s.positive hx))
  outside x _ := mul_nonneg (g.ρ_nonneg x) (hp x)
  lower i x hx := hlower (s.L i) (s.R i) x hx
end Krzyz.Phase.Graph.Reps
end

-- === MOD 126: Krzyz.HarmonicSeries ===
noncomputable section
open Complex Filter Topology Set Metric
namespace Krzyz.HarmonicSeries
open Krzyz.Slit (upper upper_open)
theorem derivative_identity_core (X S : ℂ → ℂ)
    (hX : DiffContOnCl ℂ X Krzyz.Slit.upper) (hS : DiffContOnCl ℂ S Krzyz.Slit.upper)
    (hbound : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(X z - z + S z).im| ≤ C)
    (htrace : ∀ t : ℝ, (X t - t + S t).im = 0)
    (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) : deriv X z + deriv S z = 1 := by
  let D : ℂ → ℂ := fun z => X z - z + S z
  have hD : DiffContOnCl ℂ D Krzyz.Slit.upper := by
    exact (hX.sub differentiable_id.diffContOnCl).add hS
  obtain ⟨c, hc⟩ := Krzyz.HalfPlane.real_constant hD hbound htrace
  have hEq : D =ᶠ[𝓝 z] fun _ => (c : ℂ) := by
    filter_upwards [upper_open.mem_nhds hz] with w hw
    exact hc w hw
  have hzero : deriv D z = 0 := by rw [hEq.deriv_eq]; simp
  have hx := hX.differentiableAt upper_open hz
  have hs := hS.differentiableAt upper_open hz
  have hder : deriv D z = deriv X z - 1 + deriv S z := by
    change deriv ((X - id) + S) z = deriv X z - 1 + deriv S z
    rw [deriv_add (hx.sub differentiableAt_id) hs,
      deriv_sub hx differentiableAt_id, deriv_id]
  rw [hder] at hzero
  linear_combination hzero
public def shifted (T : ℝ) (k : ℤ) (z : ℂ) : ℂ := z - ((k : ℝ) * T : ℂ)
public def term (Z : ℂ → ℂ) (T : ℝ) (k : ℤ) (z : ℂ) : ℂ :=
  Z (shifted T k z) - ((Z (shifted T k 0)).re : ℂ)
public def series (Z : ℂ → ℂ) (T : ℝ) (z : ℂ) : ℂ := ∑' k : ℤ, term Z T k z
public def totalSeries {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  ∑ i, series (Z i) T z
private lemma shifted_im (T : ℝ) (k : ℤ) (z : ℂ) : (shifted T k z).im = z.im := by
  simp [shifted]
private lemma term_diffContOnCl (Z : ℂ → ℂ) (T : ℝ) (k : ℤ)
    (hZ : DiffContOnCl ℂ Z Krzyz.Slit.upper) : DiffContOnCl ℂ (term Z T k) Krzyz.Slit.upper := by
  have hshift : DiffContOnCl ℂ (shifted T k) Krzyz.Slit.upper := by
    exact (differentiable_id.sub_const _).diffContOnCl
  have hmap : MapsTo (shifted T k) Krzyz.Slit.upper Krzyz.Slit.upper := by
    intro z hz
    simpa [Krzyz.Slit.upper, shifted_im] using hz
  exact (hZ.comp hshift hmap).sub_const _
public def LocalMajorant (Z : ℂ → ℂ) (T : ℝ) : Prop :=
  ∀ z : ℂ, 0 ≤ z.im → ∃ r > (0 : ℝ), ∃ u : ℤ → ℝ,
    Summable u ∧ ∀ k : ℤ, ∀ w ∈ ball z r, 0 ≤ w.im → ‖term Z T k w‖ ≤ u k
private lemma series_diffContOnCl (Z : ℂ → ℂ) (T : ℝ)
    (hZ : DiffContOnCl ℂ Z Krzyz.Slit.upper) (hM : LocalMajorant Z T) :
    DiffContOnCl ℂ (series Z T) Krzyz.Slit.upper := by
  have hdiff : DifferentiableOn ℂ (series Z T) Krzyz.Slit.upper := by
    apply differentiableOn_of_locally_differentiableOn
    intro z hz
    obtain ⟨r, hr, u, hu, hm⟩ := hM z hz.le
    refine ⟨ball z r, isOpen_ball, mem_ball_self hr, ?_⟩
    apply differentiableOn_tsum_of_summable_norm hu
    · intro k
      exact (term_diffContOnCl Z T k hZ).differentiableOn.mono inter_subset_left
    · exact upper_open.inter isOpen_ball
    · intro k w hw
      exact hm k w hw.2 (by exact hw.1.le)
  have hcont : ContinuousOn (series Z T) (closure Krzyz.Slit.upper) := by
    apply continuousOn_of_locally_continuousOn
    intro z hz
    have hi : 0 ≤ z.im := by simpa [Krzyz.Slit.upper, closure_setOfPred_lt_im] using hz
    obtain ⟨r, hr, u, hu, hm⟩ := hM z hi
    refine ⟨ball z r, isOpen_ball, mem_ball_self hr, ?_⟩
    apply continuousOn_tsum
    · intro k
      exact (term_diffContOnCl Z T k hZ).continuousOn.mono inter_subset_left
    · exact hu
    · intro k w hw
      have hwi : 0 ≤ w.im := by simpa [Krzyz.Slit.upper, closure_setOfPred_lt_im] using hw.1
      exact hm k w hw.2 hwi
  exact ⟨hdiff, hcont⟩
private lemma totalSeries_diffContOnCl {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (hM : ∀ i, LocalMajorant (Z i) T) :
    DiffContOnCl ℂ (totalSeries Z T) Krzyz.Slit.upper := by
  constructor
  · exact DifferentiableOn.fun_sum (fun i _ =>
      (series_diffContOnCl (Z i) T (hZ i) (hM i)).differentiableOn)
  · exact continuousOn_finsetSum _ (fun i _ =>
      (series_diffContOnCl (Z i) T (hZ i) (hM i)).continuousOn)
private lemma deriv_term (Z : ℂ → ℂ) (T : ℝ) (k : ℤ)
    (hZ : DiffContOnCl ℂ Z Krzyz.Slit.upper) (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) :
    deriv (term Z T k) z = deriv Z (shifted T k z) := by
  have hsh : shifted T k z ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper, shifted_im] using hz
  have hZ' := (hZ.differentiableAt upper_open hsh).hasDerivAt
  have hshift : HasDerivAt (shifted T k) 1 z := by
    change HasDerivAt (fun x : ℂ => x - ((k : ℝ) * T : ℂ)) 1 z
    exact (hasDerivAt_id z).sub_const _
  have hterm : HasDerivAt (term Z T k) (deriv Z (shifted T k z)) z := by
    change HasDerivAt
      (fun x : ℂ => Z (shifted T k x) - ((Z (shifted T k 0)).re : ℂ))
      (deriv Z (shifted T k z)) z
    simpa only [Function.comp_def, mul_one] using
      (hZ'.comp z hshift).sub_const ((Z (shifted T k 0)).re : ℂ)
  exact hterm.deriv
private lemma hasSum_deriv_series (Z : ℂ → ℂ) (T : ℝ)
    (hZ : DiffContOnCl ℂ Z Krzyz.Slit.upper) (hM : LocalMajorant Z T)
    (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) :
    HasSum (fun k : ℤ => deriv Z (shifted T k z)) (deriv (series Z T) z) := by
  obtain ⟨r, hr, u, hu, hm⟩ := hM z hz.le
  have hsum := Complex.hasSum_deriv_of_summable_norm (U := Krzyz.Slit.upper ∩ ball z r)
    (F := fun k : ℤ => term Z T k) hu
    (fun k => (term_diffContOnCl Z T k hZ).differentiableOn.mono inter_subset_left)
    (upper_open.inter isOpen_ball)
    (fun k w hw => hm k w hw.2 hw.1.le)
    ⟨hz, mem_ball_self hr⟩
  have heq : (fun k : ℤ => deriv (term Z T k) z) =
      (fun k : ℤ => deriv Z (shifted T k z)) := by
    funext k
    exact deriv_term Z T k hZ z hz
  rw [heq] at hsum
  exact hsum
private lemma deriv_totalSeries {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) :
    deriv (totalSeries Z T) z =
      ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z) := by
  change deriv (fun z => ∑ i, series (Z i) T z) z = _
  rw [deriv_fun_sum (fun i _ =>
    (series_diffContOnCl (Z i) T (hZ i) (hM i)).differentiableAt upper_open hz)]
  apply Finset.sum_congr rfl
  intro i _
  exact (hasSum_deriv_series (Z i) T (hZ i) (hM i) z hz).tsum_eq.symm
private lemma series_summable_at (Z : ℂ → ℂ) (T : ℝ)
    (hM : LocalMajorant Z T) (t : ℝ) :
    Summable (fun k : ℤ => term Z T k t) := by
  obtain ⟨r, hr, u, hu, hm⟩ := hM t (by simp)
  exact Summable.of_norm_bounded hu (fun k => hm k t (mem_ball_self hr) (by simp))
private lemma totalSeries_boundary_im {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hM : ∀ i, LocalMajorant (Z i) T) (t : ℝ) :
    (totalSeries Z T t).im =
      ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im := by
  simp only [totalSeries, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [series, Complex.im_tsum (series_summable_at (Z i) T (hM i) t)]
  congr 1
  funext k
  simp [term]
theorem periodic_derivative_identity {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hX : DiffContOnCl ℂ X Krzyz.Slit.upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hBX : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(X z - z).im| ≤ C)
    (hBS : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(totalSeries Z T z).im| ≤ C)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) :
    deriv X z + ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z) = 1 := by
  have hS := totalSeries_diffContOnCl Z T hZ hM
  have hbound : ∃ C : ℝ, ∀ w ∈ Krzyz.Slit.upper,
      |(X w - w + totalSeries Z T w).im| ≤ C := by
    obtain ⟨C, hC⟩ := hBX
    obtain ⟨B, hB⟩ := hBS
    refine ⟨C + B, ?_⟩
    intro w hw
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add (hC w hw) (hB w hw))
  have hboundary : ∀ t : ℝ, (X t - t + totalSeries Z T t).im = 0 := by
    intro t
    rw [Complex.add_im, totalSeries_boundary_im Z T hM t]
    exact htrace t
  have hcore := derivative_identity_core X (totalSeries Z T) hX hS hbound hboundary z hz
  rwa [deriv_totalSeries Z T hZ hM z hz] at hcore
theorem periodic_derivative_tendsto {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hX : DiffContOnCl ℂ X Krzyz.Slit.upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hBX : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(X z - z).im| ≤ C)
    (hBS : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(totalSeries Z T z).im| ≤ C)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (t : ℝ) :
    Tendsto (fun z : ℂ => deriv X z +
      ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z))
      (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (1 : ℂ)) := by
  apply tendsto_def.mpr
  intro S hS
  filter_upwards [self_mem_nhdsWithin] with z hz
  change deriv X z + (∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z)) ∈ S
  rw [periodic_derivative_identity X Z T hX hZ hM hBX hBS htrace z hz]
  exact mem_of_mem_nhds hS
public def LocalDerivativeMajorantAt {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ) (t : ℝ) : Prop :=
  ∀ i, ∃ r > (0 : ℝ), ∃ u : ℤ → ℝ, Summable u ∧
    ∀ k : ℤ, ∀ z ∈ ball (t : ℂ) r, z ∈ Krzyz.Slit.upper →
      ‖deriv (Z i) (shifted T k z)‖ ≤ u k
private lemma tendsto_deriv_series_at {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (t : ℝ) (d : Fin N → ℤ → ℂ)
    (hDM : LocalDerivativeMajorantAt Z T t)
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (d i k))) :
    Tendsto (fun z : ℂ => ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z))
      (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (∑ i, ∑' k : ℤ, d i k)) := by
  apply tendsto_finsetSum
  intro i _
  obtain ⟨r, hr, u, hu, hm⟩ := hDM i
  apply tendsto_tsum_of_dominated_convergence hu (hDlim i)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (t : ℂ) hr),
    self_mem_nhdsWithin] with z hzball hzupper
  exact fun k => hm k z hzball hzupper
theorem periodic_derivative_boundary_real {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hX : DiffContOnCl ℂ X Krzyz.Slit.upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hBX : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(X z - z).im| ≤ C)
    (hBS : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(totalSeries Z T z).im| ≤ C)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (t : ℝ) (dX : ℂ) (d : Fin N → ℤ → ℂ)
    (hXlim : Tendsto (fun z : ℂ => deriv X z) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 dX))
    (hDM : LocalDerivativeMajorantAt Z T t)
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (d i k))) :
    dX.re + ∑ i, ∑' k : ℤ, (d i k).re = 1 := by
  let : NeBot (𝓝[Krzyz.Slit.upper] (t : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (Krzyz.HalfPlane.real_mem t)
  have hlimit := hXlim.add (tendsto_deriv_series_at Z T t d hDM hDlim)
  have hconst := periodic_derivative_tendsto X Z T hX hZ hM hBX hBS htrace t
  have heq : dX + ∑ i, ∑' k : ℤ, d i k = 1 := tendsto_nhds_unique hlimit hconst
  have hre := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.re_sum, Complex.one_re] at hre
  have hsum (i : Fin N) : Summable (fun k : ℤ => d i k) := by
    obtain ⟨r, hr, u, hu, hm⟩ := hDM i
    have hbound (k : ℤ) : ‖d i k‖ ≤ u k := by
      apply le_of_tendsto (tendsto_norm.comp (hDlim i k))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (t : ℂ) hr),
        self_mem_nhdsWithin] with z hzball hzupper
      exact hm k z hzball hzupper
    exact hu.of_norm_bounded hbound
  simpa only [Complex.re_tsum (hsum _)] using hre
public def partialSum {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (S : Finset ℤ) (z : ℂ) : ℂ :=
  ∑ i, ∑ k ∈ S, term (Z i) T k z
private lemma partial_diffContOnCl {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper) (S : Finset ℤ) :
    DiffContOnCl ℂ (partialSum Z T S) Krzyz.Slit.upper := by
  constructor
  · exact DifferentiableOn.fun_sum (fun i _ =>
      DifferentiableOn.fun_sum (fun k _ =>
        (term_diffContOnCl (Z i) T k (hZ i)).differentiableOn))
  · exact continuousOn_finsetSum _ (fun i _ =>
      continuousOn_finsetSum _ (fun k _ =>
        (term_diffContOnCl (Z i) T k (hZ i)).continuousOn))
private lemma partial_im {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (S : Finset ℤ) (z : ℂ) :
    (partialSum Z T S z).im = ∑ i, ∑ k ∈ S, (Z i (shifted T k z)).im := by
  simp [partialSum, term, Complex.im_sum]
private lemma series_summable_on_closed (Z : ℂ → ℂ) (T : ℝ)
    (hM : LocalMajorant Z T) (z : ℂ) (hz : 0 ≤ z.im) :
    Summable (fun k : ℤ => term Z T k z) := by
  obtain ⟨r, hr, u, hu, hm⟩ := hM z hz
  exact hu.of_norm_bounded (fun k => hm k z (mem_ball_self hr) hz)
private lemma partial_tendsto_total {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hM : ∀ i, LocalMajorant (Z i) T) (z : ℂ) (hz : 0 ≤ z.im) :
    Tendsto (fun S : Finset ℤ => partialSum Z T S z) atTop (𝓝 (totalSeries Z T z)) := by
  apply tendsto_finsetSum
  intro i _
  exact (series_summable_on_closed (Z i) T (hM i) z hz).hasSum
theorem totalSeries_im_bounded_of_partial {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hZbound : ∀ i, ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(Z i z).im| ≤ C)
    (B : ℝ) (hpartial : ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum Z T S t).im| ≤ B) :
    ∀ z ∈ Krzyz.Slit.upper, |(totalSeries Z T z).im| ≤ B := by
  classical
  choose C hC using hZbound
  have hpart (S : Finset ℤ) (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) :
      |(partialSum Z T S z).im| ≤ B := by
    have hD := partial_diffContOnCl Z T hZ S
    have hinside : ∃ A : ℝ, ∀ w ∈ Krzyz.Slit.upper, (partialSum Z T S w).im ≤ A := by
      refine ⟨∑ i, ∑ k ∈ S, C i, ?_⟩
      intro w hw
      rw [partial_im]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      have hs : shifted T k w ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper, shifted_im] using hw
      exact (le_abs_self _).trans (hC i _ hs)
    have hline : ∀ t : ℝ, (partialSum Z T S t).im ≤ B :=
      fun t => (le_abs_self _).trans (hpartial S t)
    have hplus := Krzyz.HalfPlane.weak hD hinside hline (show 0 ≤ z.im from hz.le)
    have hminus : ∃ A : ℝ, ∀ w ∈ Krzyz.Slit.upper, ((-partialSum Z T S) w).im ≤ A := by
      refine ⟨∑ i, ∑ k ∈ S, C i, ?_⟩
      intro w hw
      rw [Pi.neg_apply, Complex.neg_im, partial_im]
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      have hs : shifted T k w ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper, shifted_im] using hw
      exact (neg_le_abs _).trans (hC i _ hs)
    have hlineNeg : ∀ t : ℝ, ((-partialSum Z T S) t).im ≤ B := by
      intro t
      simpa using (neg_le_abs (partialSum Z T S t).im).trans (hpartial S t)
    have hneg := Krzyz.HalfPlane.weak hD.neg hminus hlineNeg (show 0 ≤ z.im from hz.le)
    apply abs_le.mpr
    constructor
    · simp only [Pi.neg_apply, Complex.neg_im] at hneg
      linarith
    · exact hplus
  intro z hz
  have hlim := partial_tendsto_total Z T hM z hz.le
  have hlimabs : Tendsto (fun S : Finset ℤ => |(partialSum Z T S z).im|)
      atTop (𝓝 |(totalSeries Z T z).im|) :=
    (continuous_abs.comp continuous_im).continuousAt.tendsto.comp hlim
  exact le_of_tendsto hlimabs (Eventually.of_forall fun S => hpart S z hz)
public structure FarBounds (Z : ℂ → ℂ) where
  C : ℝ
  R : ℝ
  Cpos : 0 < C
  Rpos : 0 < R
  differentiable : ∀ q : ℂ, R ≤ ‖q‖ → DifferentiableAt ℂ Z q
  deriv_le : ∀ q : ℂ, R ≤ ‖q‖ → ‖deriv Z q‖ ≤ C / ‖q‖ ^ 2
  im_le : ∀ q : ℂ, R ≤ ‖q‖ → |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2
private lemma norm_shifted_zero (T : ℝ) (hT : 0 ≤ T) (k : ℤ) :
    ‖shifted T k 0‖ = |(k : ℝ)| * T := by
  simp [shifted, Complex.norm_real, abs_of_nonneg hT]
private lemma far_norm_in_ball (T M : ℝ) (hT : 0 ≤ T) (_hM : 0 ≤ M)
    (k : ℤ) (hfar : 2 * M ≤ |(k : ℝ)| * T)
    {q : ℂ} (hq : q ∈ closedBall (shifted T k 0) M) :
    |(k : ℝ)| * T / 2 ≤ ‖q‖ := by
  have hd : ‖q - shifted T k 0‖ ≤ M := by
    simpa [mem_closedBall, dist_eq_norm] using hq
  have hn : ‖shifted T k 0‖ ≤ ‖q - shifted T k 0‖ + ‖q‖ := by
    calc
      ‖shifted T k 0‖ = ‖-(q - shifted T k 0) + q‖ := by congr 1; abel
      _ ≤ ‖-(q - shifted T k 0)‖ + ‖q‖ := norm_add_le _ _
      _ = ‖q - shifted T k 0‖ + ‖q‖ := by rw [norm_neg]
  rw [norm_shifted_zero T hT k] at hn
  linarith
private lemma term_far_bound (Z : ℂ → ℂ) (b : FarBounds Z)
    (T M : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (k : ℤ) (hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T)
    (w : ℂ) (hw : ‖w‖ ≤ M) :
    ‖term Z T k w‖ ≤
      (b.C / (|(k : ℝ)| * T / 2) ^ 2) * M +
        b.C / (|(k : ℝ)| * T) ^ 2 := by
  let p := shifted T k 0
  let q := shifted T k w
  let r := |(k : ℝ)| * T
  have hrpos : 0 < r := by dsimp [r] at *; linarith [b.Rpos]
  have hhalf : 0 < r / 2 := by linarith
  have hrM : 2 * M ≤ r := by dsimp [r] at *; linarith [b.Rpos]
  have hrR : b.R ≤ r / 2 := by dsimp [r] at *; linarith [hM]
  have hp : p ∈ closedBall p M := by simp [hM]
  have hq : q ∈ closedBall p M := by
    simp only [mem_closedBall, dist_eq_norm]
    have heq : q - p = w := by dsimp [q, p, shifted]; ring
    simpa [heq] using hw
  have hfar (x : ℂ) (hx : x ∈ closedBall p M) : r / 2 ≤ ‖x‖ :=
    far_norm_in_ball T M hT.le hM k hrM hx
  have hZdiff (x : ℂ) (hx : x ∈ closedBall p M) : DifferentiableAt ℂ Z x :=
    b.differentiable x (hrR.trans (hfar x hx))
  have hZderiv (x : ℂ) (hx : x ∈ closedBall p M) :
      ‖deriv Z x‖ ≤ b.C / (r / 2) ^ 2 := by
    have h0 := b.deriv_le x (hrR.trans (hfar x hx))
    have hsq : (r / 2) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [hfar x hx]
    exact h0.trans (div_le_div_of_nonneg_left b.Cpos.le (sq_pos_of_pos hhalf) hsq)
  have hmean : ‖Z q - Z p‖ ≤ (b.C / (r / 2) ^ 2) * ‖q - p‖ :=
    (convex_closedBall p M).norm_image_sub_le_of_norm_deriv_le hZdiff hZderiv hp hq
  have hdist : ‖q - p‖ ≤ M := by simpa [mem_closedBall, dist_eq_norm] using hq
  have hmean' : ‖Z q - Z p‖ ≤ (b.C / (r / 2) ^ 2) * M :=
    hmean.trans (mul_le_mul_of_nonneg_left hdist (div_nonneg b.Cpos.le (sq_nonneg _)))
  have him : |(Z p).im| ≤ b.C / r ^ 2 := by
    have h0 := b.im_le p (hrR.trans (hfar p hp))
    have hpim : p.im = 0 := by simp [p, shifted]
    have hpnorm : ‖p‖ = r := norm_shifted_zero T hT.le k
    simpa [hpim, hpnorm] using h0
  have hiden : Z p - ((Z p).re : ℂ) = ((Z p).im : ℂ) * I := by
    apply Complex.ext <;> simp
  have hnorm : ‖Z p - ((Z p).re : ℂ)‖ = |(Z p).im| := by
    rw [hiden, norm_mul]
    simp
  calc
    ‖term Z T k w‖ = ‖(Z q - Z p) + (Z p - ((Z p).re : ℂ))‖ := by
      unfold term
      change ‖Z q - ((Z p).re : ℂ)‖ = _
      congr 1
      abel
    _ ≤ ‖Z q - Z p‖ + ‖Z p - ((Z p).re : ℂ)‖ := norm_add_le _ _
    _ = ‖Z q - Z p‖ + |(Z p).im| := by rw [hnorm]
    _ ≤ (b.C / (r / 2) ^ 2) * M + b.C / r ^ 2 := add_le_add hmean' him
    _ = (b.C / (|(k : ℝ)| * T / 2) ^ 2) * M +
          b.C / (|(k : ℝ)| * T) ^ 2 := rfl
private lemma term_far_pseries (Z : ℂ → ℂ) (b : FarBounds Z)
    (T M : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (k : ℤ) (hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T)
    (w : ℂ) (hw : ‖w‖ ≤ M) :
    ‖term Z T k w‖ ≤ ((4 * b.C * M + b.C) / T ^ 2) / (k : ℝ) ^ 2 := by
  have h := term_far_bound Z b T M hT hM k hlarge w hw
  have hk : (k : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero, zero_mul] at hlarge
    linarith [b.Rpos]
  have hT0 : T ≠ 0 := hT.ne'
  calc
    ‖term Z T k w‖ ≤ (b.C / (|(k : ℝ)| * T / 2) ^ 2) * M +
        b.C / (|(k : ℝ)| * T) ^ 2 := h
    _ = ((4 * b.C * M + b.C) / T ^ 2) / (k : ℝ) ^ 2 := by
      rw [mul_pow, sq_abs]
      field_simp
      simp only [sq_abs]
      ring
theorem localMajorant_of_farBounds (Z : ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (hZ : DiffContOnCl ℂ Z Krzyz.Slit.upper) (b : FarBounds Z) : LocalMajorant Z T := by
  intro z hz
  let M : ℝ := ‖z‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcast : Tendsto (fun k : ℤ => (k : ℝ)) cofinite (Bornology.cobounded ℝ) := by
    rw [Int.cofinite_eq]
    exact tendsto_intCast_atBot_sup_atTop_cobounded
  have hnorm : Tendsto (fun k : ℤ => |(k : ℝ)|) cofinite atTop := by
    simpa [Real.norm_eq_abs] using tendsto_norm_atTop_iff_cobounded.mpr hcast
  have hev : ∀ᶠ k : ℤ in cofinite, 2 * (M + b.R) ≤ |(k : ℝ)| * T := by
    have he := (tendsto_atTop.1 hnorm) (2 * (M + b.R) / T)
    filter_upwards [he] with k hk
    exact (div_le_iff₀ hT).mp hk
  have hbad : {k : ℤ | ¬ 2 * (M + b.R) ≤ |(k : ℝ)| * T}.Finite :=
    Filter.eventually_cofinite.mp hev
  let F : Finset ℤ := hbad.toFinset
  let K : Set ℂ := closedBall z 1 ∩ closure Krzyz.Slit.upper
  have hK : IsCompact K :=
    (isCompact_closedBall z 1).inter_right isClosed_closure
  have hBk (k : ℤ) : ∃ B : ℝ, ∀ w ∈ K, ‖term Z T k w‖ ≤ B := by
    have ht : ContinuousOn (term Z T k) K :=
      (term_diffContOnCl Z T k hZ).continuousOn.mono (by
        intro w hw
        exact hw.2)
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
      (hK.image_of_continuousOn ht).isBounded
    refine ⟨B, ?_⟩
    intro w hw
    exact hB _ ⟨w, hw, rfl⟩
  choose B hB using hBk
  let D : ℝ := (4 * b.C * M + b.C) / T ^ 2
  let u : ℤ → ℝ := fun k => if k ∈ F then B k else D / (k : ℝ) ^ 2
  have hp : Summable (fun k : ℤ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hpD : Summable (fun k : ℤ => D / (k : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using hp.mul_left D
  have hu : Summable u := by
    apply hpD.congr_cofinite
    filter_upwards [F.eventually_cofinite_notMem] with k hk
    simp [u, hk]
  refine ⟨1, by norm_num, u, hu, ?_⟩
  intro k w hw hwi
  have hwclosed : w ∈ K := by
    have hwball : w ∈ closedBall z 1 := ball_subset_closedBall hw
    have hwupper : w ∈ closure Krzyz.Slit.upper := by
      simpa [Krzyz.Slit.upper, closure_setOfPred_lt_im] using hwi
    exact ⟨hwball, hwupper⟩
  by_cases hk : k ∈ F
  · simpa [u, hk] using hB k w hwclosed
  · have hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T := by
      by_contra hnot
      exact hk (hbad.mem_toFinset.mpr hnot)
    have hwM : ‖w‖ ≤ M := by
      have hd : ‖w - z‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
      calc
        ‖w‖ = ‖(w - z) + z‖ := by simp
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ M := by dsimp [M]; linarith
    simpa [u, hk, D] using term_far_pseries Z b T M hT hM k hlarge w hwM
private lemma deriv_far_pseries (Z : ℂ → ℂ) (b : FarBounds Z)
    (T M : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (k : ℤ) (hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T)
    (z : ℂ) (hz : ‖z‖ ≤ M) :
    ‖deriv Z (shifted T k z)‖ ≤ (4 * b.C / T ^ 2) / (k : ℝ) ^ 2 := by
  let q := shifted T k z
  let p := shifted T k 0
  let r := |(k : ℝ)| * T
  have hM2 : 2 * M ≤ r := by dsimp [r] at *; linarith [b.Rpos]
  have hR2 : b.R ≤ r / 2 := by dsimp [r] at *; linarith [hM]
  have hq : q ∈ closedBall p M := by
    have heq : q - p = z := by dsimp [q, p, shifted]; ring
    simpa [mem_closedBall, dist_eq_norm, heq] using hz
  have hnorm : r / 2 ≤ ‖q‖ := far_norm_in_ball T M hT.le hM k hM2 hq
  have hrpos : 0 < r / 2 := lt_of_lt_of_le b.Rpos hR2
  have h0 := b.deriv_le q (hR2.trans hnorm)
  have hsq : (r / 2) ^ 2 ≤ ‖q‖ ^ 2 := by nlinarith
  have h1 : ‖deriv Z q‖ ≤ b.C / (r / 2) ^ 2 :=
    h0.trans (div_le_div_of_nonneg_left b.Cpos.le (sq_pos_of_pos hrpos) hsq)
  have hk : (k : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero, zero_mul] at hlarge
    linarith [b.Rpos]
  have hT0 : T ≠ 0 := hT.ne'
  calc
    ‖deriv Z (shifted T k z)‖ ≤ b.C / (r / 2) ^ 2 := h1
    _ = (4 * b.C / T ^ 2) / (k : ℝ) ^ 2 := by
      dsimp [r]
      rw [div_pow, mul_pow]
      field_simp
      simp only [sq_abs]
      ring
theorem localDerivativeMajorantAt_of_farBounds {N : ℕ}
    (Z : Fin N → ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (b : ∀ i, FarBounds (Z i)) (t : ℝ) (d : Fin N → ℤ → ℂ)
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (d i k))) :
    LocalDerivativeMajorantAt Z T t := by
  intro i
  let M : ℝ := ‖(t : ℂ)‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcast : Tendsto (fun k : ℤ => (k : ℝ)) cofinite (Bornology.cobounded ℝ) := by
    rw [Int.cofinite_eq]
    exact tendsto_intCast_atBot_sup_atTop_cobounded
  have hnorm : Tendsto (fun k : ℤ => |(k : ℝ)|) cofinite atTop := by
    simpa [Real.norm_eq_abs] using tendsto_norm_atTop_iff_cobounded.mpr hcast
  have hev : ∀ᶠ k : ℤ in cofinite, 2 * (M + (b i).R) ≤ |(k : ℝ)| * T := by
    have he := (tendsto_atTop.1 hnorm) (2 * (M + (b i).R) / T)
    filter_upwards [he] with k hk
    exact (div_le_iff₀ hT).mp hk
  have hbad : {k : ℤ | ¬ 2 * (M + (b i).R) ≤ |(k : ℝ)| * T}.Finite :=
    Filter.eventually_cofinite.mp hev
  let F : Finset ℤ := hbad.toFinset
  have hnear (k : ℤ) : ∀ᶠ z : ℂ in 𝓝[Krzyz.Slit.upper] (t : ℂ),
      ‖deriv (Z i) (shifted T k z)‖ ≤ ‖d i k‖ + 1 := by
    have he := (tendsto_norm.comp (hDlim i k)).eventually
      (eventually_lt_nhds (by linarith : ‖d i k‖ < ‖d i k‖ + 1))
    exact he.mono (fun _ hz => hz.le)
  have hfinite : ∀ᶠ z : ℂ in 𝓝[Krzyz.Slit.upper] (t : ℂ), ∀ k ∈ F,
      ‖deriv (Z i) (shifted T k z)‖ ≤ ‖d i k‖ + 1 :=
    (Filter.eventually_all_finset F).mpr (fun k _ => hnear k)
  obtain ⟨r, hr, hrbound⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp hfinite)
  let r' : ℝ := min r 1
  have hr' : 0 < r' := lt_min hr (by norm_num)
  let D : ℝ := 4 * (b i).C / T ^ 2
  let u : ℤ → ℝ := fun k => if k ∈ F then ‖d i k‖ + 1 else D / (k : ℝ) ^ 2
  have hp : Summable (fun k : ℤ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hpD : Summable (fun k : ℤ => D / (k : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using hp.mul_left D
  have hu : Summable u := by
    apply hpD.congr_cofinite
    filter_upwards [F.eventually_cofinite_notMem] with k hk
    simp [u, hk]
  refine ⟨r', hr', u, hu, ?_⟩
  intro k z hz hzupper
  have hzball : z ∈ ball (t : ℂ) r := ball_subset_ball (min_le_left _ _) hz
  by_cases hk : k ∈ F
  · simpa [u, hk] using hrbound z hzball hzupper k hk
  · have hlarge : 2 * (M + (b i).R) ≤ |(k : ℝ)| * T := by
      by_contra hnot
      exact hk (hbad.mem_toFinset.mpr hnot)
    have hzM : ‖z‖ ≤ M := by
      have hd : ‖z - (t : ℂ)‖ < 1 := by
        have hz1 : z ∈ ball (t : ℂ) 1 := ball_subset_ball (min_le_right _ _) hz
        simpa [mem_ball, dist_eq_norm] using hz1
      calc
        ‖z‖ = ‖(z - (t : ℂ)) + (t : ℂ)‖ := by simp
        _ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ)‖ := norm_add_le _ _
        _ ≤ M := by dsimp [M]; linarith
    simpa [u, hk, D] using deriv_far_pseries (Z i) (b i) T M hT hM k hlarge z hzM
theorem periodic_derivative_identity_of_farBounds {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (hX : DiffContOnCl ℂ X Krzyz.Slit.upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (b : ∀ i, FarBounds (Z i))
    (hBX : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(X z - z).im| ≤ C)
    (hZbound : ∀ i, ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(Z i z).im| ≤ C)
    (B : ℝ) (hpartial : ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum Z T S t).im| ≤ B)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) :
    deriv X z + ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z) = 1 := by
  have hM : ∀ i, LocalMajorant (Z i) T :=
    fun i => localMajorant_of_farBounds (Z i) T hT (hZ i) (b i)
  have hBS : ∃ C : ℝ, ∀ w ∈ Krzyz.Slit.upper, |(totalSeries Z T w).im| ≤ C :=
    ⟨B, totalSeries_im_bounded_of_partial Z T hZ hM hZbound B hpartial⟩
  exact periodic_derivative_identity X Z T hX hZ hM hBX hBS htrace z hz
theorem periodic_derivative_boundary_real_of_farBounds {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (hX : DiffContOnCl ℂ X Krzyz.Slit.upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (b : ∀ i, FarBounds (Z i))
    (hBX : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(X z - z).im| ≤ C)
    (hZbound : ∀ i, ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(Z i z).im| ≤ C)
    (B : ℝ) (hpartial : ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum Z T S t).im| ≤ B)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (t : ℝ) (dX : ℂ) (d : Fin N → ℤ → ℂ)
    (hXlim : Tendsto (fun z : ℂ => deriv X z) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 dX))
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (d i k))) :
    dX.re + ∑ i, ∑' k : ℤ, (d i k).re = 1 := by
  have hM : ∀ i, LocalMajorant (Z i) T :=
    fun i => localMajorant_of_farBounds (Z i) T hT (hZ i) (b i)
  have hBS : ∃ C : ℝ, ∀ w ∈ Krzyz.Slit.upper, |(totalSeries Z T w).im| ≤ C :=
    ⟨B, totalSeries_im_bounded_of_partial Z T hZ hM hZbound B hpartial⟩
  have hDM := localDerivativeMajorantAt_of_farBounds Z T hT b t d hDlim
  exact periodic_derivative_boundary_real X Z T hX hZ hM hBX hBS htrace
    t dX d hXlim hDM hDlim
end Krzyz.HarmonicSeries
end

-- === MOD 127: Krzyz.DensityIdentity ===
noncomputable section
open Set Filter Topology Complex MeasureTheory
open Krzyz.Slit (upper upper_open)
open Krzyz.HarmonicSeries
open scoped Classical
namespace Krzyz.Phase.Graph.Reps
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)
public def slit (i : Fin N) : SlitData g (s.l i) (s.u i) (s.r i) i :=
  g.slitData (s.arc i) (s.node i)
public def realTrace (i : Fin N) (x : ℝ) : ℝ := ((s.slit i).h₀ x).re
theorem integrable_realTrace (i : Fin N) : Integrable (s.realTrace i) :=
  (s.slit i).integrable.re
theorem realTrace_of_mem (i : Fin N) {x : ℝ} (hx : x ∈ s.pieces i) :
    s.realTrace i x = g.ρ x :=
  (s.slit i).h₀_re x hx
private lemma shifted_real (T : ℝ) (k : ℤ) (t : ℝ) :
    shifted T k t = ((t - k • T : ℝ) : ℂ) := by
  simp [shifted, zsmul_eq_mul]
private lemma shifted_trace_im (i : Fin N) (k : ℤ) (t : ℝ) :
    ((s.slit i).Z (shifted (period n) k t)).im =
      if t - k • period n ∈ s.pieces i then -(g.X₀ t).im else 0 := by
  have he : (g.X₀ (t - k • period n)).im = (g.X₀ t).im :=
    (g.X₀_im_periodic.zsmul k).sub_eq t
  rw [shifted_real, (s.slit i).im_trace, he]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
private lemma trace_support (t : ℝ) :
    ∃ (i : Fin N) (k : ℤ), ∀ j m,
      ((s.slit j).Z (shifted (period n) m t)).im =
        if m = k then (if j = i then -(g.X₀ t).im else 0) else 0 := by
  by_cases ht : 0 < (g.X₀ t).im
  · obtain ⟨⟨i, k⟩, h, hu⟩ := (s.positive_iff_existsUnique t).mp ht
    refine ⟨i, k, fun j m => ?_⟩
    rw [s.shifted_trace_im]
    by_cases hj : t - m • period n ∈ s.pieces j
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (j, m) hj)
      simp only [if_pos hj, ↓reduceIte]
    · rw [if_neg hj]
      split
      · split
        · subst_vars
          exact (hj h).elim
        · rfl
      · rfl
  · have he : (g.X₀ t).im = 0 :=
      le_antisymm (not_lt.mp ht) (by rw [g.X₀_im]; exact g.nonneg _)
    refine ⟨⟨0, g.hN⟩, 0, fun j m => ?_⟩
    simp [s.shifted_trace_im, he]
theorem trace_cancellation (t : ℝ) :
    (g.X₀ t).im + ∑ i, ∑' k : ℤ, ((s.slit i).Z (shifted (period n) k t)).im = 0 := by
  obtain ⟨i, k, h⟩ := s.trace_support t
  simp [h]
private lemma partial_bound :
    ∃ B : ℝ, ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum (fun i => (s.slit i).Z) (period n) S t).im| ≤ B := by
  obtain ⟨B, hB⟩ := (g.per.isBounded_of_continuous (period_pos g.hn).ne' g.cont).exists_norm_le
  refine ⟨B, fun S t => ?_⟩
  have ht : |(g.X₀ t).im| ≤ B := by
    rw [g.X₀_im, ← Real.norm_eq_abs]
    exact hB _ (mem_range_self _)
  obtain ⟨i, k, h⟩ := s.trace_support t
  by_cases hk : k ∈ S
  · simpa [partialSum, HarmonicSeries.term, Complex.im_sum, h, hk] using ht
  · simpa [partialSum, HarmonicSeries.term, Complex.im_sum, h, hk] using
      (abs_nonneg _).trans ht
private lemma farBounds (i : Fin N) : Nonempty (FarBounds (s.slit i).Z) := by
  obtain ⟨C, R, hC, hR, hb⟩ := (s.slit i).bounds_with_deriv
  exact ⟨⟨C, R, hC, hR, fun q hq => (hb q hq).1, fun q hq => (hb q hq).2.2.1,
    fun q hq => (hb q hq).2.2.2⟩⟩
private lemma im_bound_m127 (i : Fin N) :
    ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |((s.slit i).Z z).im| ≤ C := by
  obtain ⟨C, _, hc⟩ := (s.slit i).bounded
  exact ⟨C, fun z hz => (abs_im_le_norm _).trans (hc z (le_of_lt hz))⟩
private lemma shifted_deriv_limit {t : ℝ} (ht : t ∉ s.endpoints) (i : Fin N) (k : ℤ) :
    Tendsto (fun z => deriv (s.slit i).Z (shifted (period n) k z)) (𝓝[Krzyz.Slit.upper] (t : ℂ))
      (𝓝 ((s.slit i).h₀ (t - k • period n))) := by
  have hl : t - k • period n ≠ s.L i :=
    fun he => ht (Or.inl ⟨(i, k), (sub_eq_iff_eq_add.mp he).symm⟩)
  have hr : t - k • period n ≠ s.R i :=
    fun he => ht (Or.inr ⟨(i, k), (sub_eq_iff_eq_add.mp he).symm⟩)
  have hshift : Tendsto (shifted (period n) k) (𝓝[Krzyz.Slit.upper] (t : ℂ))
      (𝓝[Krzyz.Slit.upper] ((t - k • period n : ℝ) : ℂ)) := by
    rw [← shifted_real, tendsto_nhdsWithin_iff]
    refine ⟨((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [Krzyz.Slit.upper, shifted] using hz
  exact ((s.slit i).deriv_limit _ hl hr).comp hshift
private lemma extended_deriv_limit {X : ℂ → ℂ} (hX : IsPrimary a n X) {t : ℝ}
    (ht : deriv (Q a n) (g.X₀ t) ≠ 0) :
    Tendsto (deriv (Slit.extend X g.X₀)) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (g.D t)) := by
  apply (g.derivative_limit hX ht).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have he : Slit.extend X g.X₀ =ᶠ[𝓝 z] X := by
    filter_upwards [upper_open.mem_nhds hz] with w hw using Slit.extend_of_mem _ _ hw
  exact he.deriv_eq.symm
private lemma extended_im_bound {X : ℂ → ℂ} (hX : IsPrimary a n X) :
    ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(Slit.extend X g.X₀ z - z).im| ≤ C := by
  obtain ⟨C, hC⟩ := g.displacement hX
  refine ⟨C, fun z hz => ?_⟩
  rw [Slit.extend_of_mem _ _ hz]
  exact (abs_im_le_norm _).trans (hC z hz)
theorem density_at {t : ℝ} (hreg : deriv (Q a n) (g.X₀ t) ≠ 0) (ht : t ∉ s.endpoints) :
    g.ρ t + ∑ i, ∑' k : ℤ, s.realTrace i (t - k • period n) = 1 := by
  obtain ⟨X, hX⟩ := primary a g.hn
  obtain ⟨B, hB⟩ := s.partial_bound
  refine periodic_derivative_boundary_real_of_farBounds (Slit.extend X g.X₀)
    (fun i => (s.slit i).Z) (period n) (period_pos g.hn)
    (Slit.diffContOnCl_extend hX.1 (g.X₀_approach hX)) (fun i => (s.slit i).diffContOnCl)
    (fun i => Classical.choice (s.farBounds i)) (extended_im_bound (g := g) hX) s.im_bound_m127
    B hB ?_ t (g.D t) (fun i k => (s.slit i).h₀ (t - k • period n))
    (extended_deriv_limit hX hreg) (s.shifted_deriv_limit ht)
  intro x
  simpa only [Slit.extend_ofReal, sub_im, ofReal_im, sub_zero] using s.trace_cancellation x
theorem density :
    ∀ᵐ x : ℝ, g.ρ x + ∑ i, ∑' k : ℤ, s.realTrace i (x - k • period n) = 1 := by
  filter_upwards [g.countable_critical.ae_notMem volume, s.countable_endpoints.ae_notMem volume]
    with t hc ht
  exact s.density_at hc ht
theorem mem_endpoints_iff_critical (t : ℝ) :
    t ∈ s.endpoints ↔ deriv (Q a n) (g.X₀ t) = 0 := by
  constructor
  · intro ht
    have he := g.X₀_real (s.zero_of_mem_endpoints ht)
    have hr := g.X₀_regular t
    rw [he] at hr ⊢
    have hs : realSlope a n (g.χ.symm t) = 0 := by
      obtain ⟨l, u, r, ha, h⟩ := (s.mem_endpoints_iff t).mp ht
      rcases h with hl | hr
      · rw [hl, g.χ.symm_apply_apply]
        exact g.endpoint_slope ha (by simp)
      · rw [hr, g.χ.symm_apply_apply]
        exact g.endpoint_slope ha (by simp)
    rw [deriv_Q_eq_realSlope a g.hn hr, hs]
    simp
  · intro hc
    let x := g.χ.symm t
    have hz : g.w x = 0 := by
      rw [show x = g.χ.symm t from rfl, ← g.X₀_im, g.critical_real hc, ofReal_im]
    have hx : RegularAt a n x := ((g.inactive x).mp hz).1
    have hs : realSlope a n x = 0 := by
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt g.hn
      rw [g.critical_real hc, deriv_Q_eq_realSlope a g.hn hx] at hc
      simpa [hn] using hc
    obtain ⟨u, v, hgap, hux, hxv⟩ := exists_gap a g.hn g.hN hx
    obtain ⟨p, r, ha⟩ := g.arc_at hgap.2.1
    obtain ⟨l, q, hb⟩ := g.arc_at hgap.2.2.1
    have hr : r ≤ x := le_of_not_gt fun h => (ha.positive x ⟨ha.left.trans hux, h⟩).ne' hz
    have hl : x ≤ l := le_of_not_gt fun h => (hb.positive x ⟨h, hxv.trans hb.right⟩).ne' hz
    have hf := strictConvexOn_realSlope a g.hn g.hN (convex_Ioo u v) hgap.2.2.2
    have he : x = r ∨ x = l := by
      rcases strictConvex_zeros hf ⟨hux, hxv⟩ ⟨ha.right, hr.trans_lt hxv⟩
        ⟨hux.trans_le hl, hb.left⟩ hs (g.endpoint_slope ha (by simp))
        (g.endpoint_slope hb (by simp)) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (le_antisymm (hl.trans h.ge) hr)
    have ht : t = g.χ x := (g.χ.apply_symm_apply t).symm
    apply (s.mem_endpoints_iff t).mpr
    rcases he with h | h
    · exact ⟨p, u, r, ha, Or.inr (ht.trans (congrArg g.χ h))⟩
    · exact ⟨l, v, q, hb, Or.inl (ht.trans (congrArg g.χ h))⟩
theorem density_of_notMem_endpoints {t : ℝ} (ht : t ∉ s.endpoints) :
    g.ρ t + ∑ i, ∑' k : ℤ, s.realTrace i (t - k • period n) = 1 :=
  s.density_at (fun h => ht ((s.mem_endpoints_iff_critical t).mpr h)) ht
end Krzyz.Phase.Graph.Reps
end

-- === MOD 128: Krzyz.Fubini ===
noncomputable section
open Set Filter MeasureTheory
namespace Krzyz.Average
variable {l r M : ℝ} {ρ F h : ℝ → ℝ}
private theorem measurable_density_pair (l r : ℝ) :
    Measurable (fun p : ℝ × ℝ => density l r p.1 p.2) := by
  have hW : Continuous (fun p : ℝ × ℝ => W l r p.1) :=
    ((continuous_fst.sub continuous_const).mul (continuous_const.sub continuous_fst)).sqrt
  have hS : Continuous (fun p : ℝ × ℝ => S l r p.2) :=
    ((continuous_snd.sub continuous_const).mul (continuous_snd.sub continuous_const)).sqrt
  have hd : Continuous (fun p : ℝ × ℝ => Real.pi * |p.1 - p.2| * S l r p.2) :=
    (continuous_const.mul (continuous_fst.sub continuous_snd).abs).mul hS
  exact hW.measurable.div hd.measurable
theorem integrable_density_prod (hρ : IntegrableOn ρ (Ioo l r))
    (hm : ∀ x ∈ Ioo l r, IntegrableOn (density l r x) (outside l r) ∧
      (∫ t in outside l r, density l r x t) = 1) :
    Integrable (fun p : ℝ × ℝ => ρ p.1 * density l r p.1 p.2)
      ((volume.restrict (Ioo l r)).prod (volume.restrict (outside l r))) := by
  change Integrable ρ (volume.restrict (Ioo l r)) at hρ
  have hi : ∀ᵐ x ∂volume.restrict (Ioo l r), x ∈ Ioo l r :=
    ae_restrict_mem measurableSet_Ioo
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => ρ p.1 * density l r p.1 p.2)
      ((volume.restrict (Ioo l r)).prod (volume.restrict (outside l r))) :=
    hρ.aestronglyMeasurable.comp_fst.mul (measurable_density_pair l r).aestronglyMeasurable
  apply (integrable_prod_iff hmeas).mpr
  constructor
  · filter_upwards [hi] with x hx
    have hi' : Integrable (density l r x) (volume.restrict (outside l r)) := (hm x hx).1
    exact hi'.const_mul (ρ x)
  · apply hρ.norm.congr
    filter_upwards [hi] with x hx
    change ‖ρ x‖ = ∫ t in outside l r, ‖ρ x * density l r x t‖
    calc
      _ = ∫ t in outside l r, ‖ρ x‖ * density l r x t := by
        rw [integral_const_mul, (hm x hx).2, mul_one]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [Regularity.ae_exterior (l := l) (r := r)] with t ht
        rw [norm_mul, Real.norm_eq_abs (density l r x t), abs_of_pos (Regularity.positive hx ht)]
theorem fubini (_hlr : l < r) (hρ : IntegrableOn ρ (Ioo l r))
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    (hm : ∀ x ∈ Ioo l r, IntegrableOn (density l r x) (outside l r) ∧
      (∫ t in outside l r, density l r x t) = 1)
    (hin : ∀ x ∈ Ioo l r, h x = ρ x)
    (hout : ∀ t ∈ outside l r,
      IntegrableOn (fun x => ρ x * density l r x t) (Ioo l r) ∧
      h t = -(∫ x in Ioo l r, ρ x * density l r x t)) :
    Integrable (fun t => F t * h t) ∧
    IntegrableOn (fun x => ρ x * (F x - H l r F x)) (Ioo l r) ∧
    (∫ t, F t * h t) = ∫ x in Ioo l r, ρ x * (F x - H l r F x) := by
  let μ : Measure ℝ := volume.restrict (Ioo l r)
  let ν : Measure ℝ := volume.restrict (outside l r)
  change Integrable ρ μ at hρ
  have hi : ∀ᵐ x ∂μ, x ∈ Ioo l r := ae_restrict_mem measurableSet_Ioo
  have hext : ∀ᵐ t ∂ν, t ∈ outside l r := Regularity.ae_exterior
  have hf (x : ℝ) : ‖F x‖ ≤ M := by rw [Real.norm_eq_abs]; exact hB _
  let K (p : ℝ × ℝ) := ρ p.1 * density l r p.1 p.2 * F p.2
  have hK : Integrable K (μ.prod ν) :=
    (integrable_density_prod hρ hm).mul_bdd (g := fun p : ℝ × ℝ => F p.2) (c := M)
      (hF.comp continuous_snd).aestronglyMeasurable (Eventually.of_forall (fun p => hf p.2))
  have e1 : (fun x => ∫ t, K (x, t) ∂ν) =ᵐ[μ] fun x => ρ x * H l r F x := by
    filter_upwards [hi] with x hx
    simp only [K, H, if_pos hx, mul_assoc, integral_const_mul, ν]
  have e2 : (fun t => F t * h t) =ᵐ[ν] fun t => -(∫ x, K (x, t) ∂μ) := by
    filter_upwards [hext] with t ht
    simp only [K, μ, (hout t ht).2, mul_neg, integral_mul_const]
    rw [mul_comm]
  have hExt : IntegrableOn (fun t => F t * h t) (outside l r) :=
    hK.integral_prod_right.neg.congr e2.symm
  have e0 : (fun x => F x * h x) =ᵐ[μ] fun x => ρ x * F x := by
    filter_upwards [hi] with x hx
    rw [hin x hx, mul_comm]
  have h0 := hρ.mul_bdd (c := M) hF.aestronglyMeasurable (Eventually.of_forall hf)
  have hInt : IntegrableOn (fun x => F x * h x) (Ioo l r) := h0.congr e0.symm
  have c : (Icc l r)ᶜ = outside l r := by
    ext x
    simp only [mem_compl_iff, mem_Icc, outside, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have heq : Ioo l r =ᵐ[volume] Icc l r := Ioo_ae_eq_Icc
  have htotal : Integrable (fun x => F x * h x) := by
    rw [← integrableOn_univ, ← union_compl_self (Icc l r), integrableOn_union, c]
    exact ⟨hInt.congr_set_ae heq.symm, hExt⟩
  have h1 := hK.integral_prod_left.congr e1
  have hR : IntegrableOn (fun x => ρ x * (F x - H l r F x)) (Ioo l r) := by
    simp only [mul_sub]
    exact h0.sub h1
  refine ⟨htotal, hR, ?_⟩
  rw [← integral_add_compl (s := Icc l r) measurableSet_Icc htotal, c,
    setIntegral_congr_set heq.symm, integral_congr_ae e0, integral_congr_ae e2,
    integral_neg, ← integral_prod_symm K hK, integral_prod K hK, integral_congr_ae e1]
  simp only [mul_sub]
  rw [integral_sub h0 h1, sub_eq_add_neg]
end Krzyz.Average
end

-- === MOD 129: Krzyz.Horizontal ===
noncomputable section
open Complex Metric Set Filter Topology
namespace Krzyz.Phase
variable {n N : ℕ} {f : ℂ → ℂ}
private def line_m129 (y t : ℝ) : ℂ := (t : ℂ) + (y : ℂ) * I
private lemma line_im (y t : ℝ) : (line_m129 y t).im = y := by simp [line_m129]
private lemma line_add_period (y t : ℝ) (n : ℕ) :
    line_m129 y (t + period n) = line_m129 y t + period n := by
  simp [line_m129]
  ring
private lemma lift_line_circle (hn : 1 ≤ n) (y θ : ℝ) :
    lift n (line_m129 y ((n : ℝ) * θ)) =
      circleMap 0 (Real.exp (-y / n)) θ := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold lift line_m129 circleMap
  push_cast
  have he : I * ((n : ℂ) * (θ : ℂ) + (y : ℂ) * I) / n =
      ((-y / n : ℝ) : ℂ) + (θ : ℂ) * I := by
    push_cast
    field_simp
    rw [mul_add, ← mul_assoc I I (y : ℂ), I_mul_I]
    ring
  rw [he, Complex.exp_add]
  push_cast
  ring
private lemma lift_pow (hn : 1 ≤ n) (z : ℂ) :
    (lift n z) ^ n = exp (I * z) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold lift
  rw [← Complex.exp_nat_mul]
  congr 1
  field_simp
private lemma line_exp_periodic (n : ℕ) (y t : ℝ) :
    exp (I * line_m129 y (t + period n)) = exp (I * line_m129 y t) := by
  rw [line_add_period, mul_add, Complex.exp_add]
  have h : exp (I * (period n : ℂ)) = 1 := by
    unfold period
    push_cast
    simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_nat_mul_two_pi_mul_I n
  simp [h]
private lemma circle_minus_integrand (hn : 1 ≤ n) (y θ : ℝ) (f : ℂ → ℂ) :
    deriv (circleMap 0 (Real.exp (-y / n))) θ *
      ((1 / circleMap 0 (Real.exp (-y / n)) θ ^ (n + 1)) *
        f (circleMap 0 (Real.exp (-y / n)) θ)) =
      I * (exp (-(I * line_m129 y ((n : ℝ) * θ))) *
        f (lift n (line_m129 y ((n : ℝ) * θ)))) := by
  let z := line_m129 y ((n : ℝ) * θ)
  have he : circleMap 0 (Real.exp (-y / n)) θ = lift n z :=
    (lift_line_circle hn y θ).symm
  have hz : lift n z ≠ 0 := by unfold lift; exact exp_ne_zero _
  rw [deriv_circleMap, he]
  have hpow : (lift n z) ^ n = exp (I * z) := lift_pow hn z
  have he' : exp (-(I * z)) = (lift n z ^ n)⁻¹ := by rw [hpow, exp_neg]
  change lift n z * I * ((1 / lift n z ^ (n + 1)) * f (lift n z)) =
    I * (exp (-(I * z)) * f (lift n z))
  rw [he']
  field_simp [hz]
  rw [pow_succ]
  ring
private lemma circle_plus_integrand (hn : 1 ≤ n) (y θ : ℝ) (f : ℂ → ℂ) :
    deriv (circleMap 0 (Real.exp (-y / n))) θ *
      ((circleMap 0 (Real.exp (-y / n)) θ ^ (n - 1) /
        f (circleMap 0 (Real.exp (-y / n)) θ))) =
      I * (exp (I * line_m129 y ((n : ℝ) * θ)) /
        f (lift n (line_m129 y ((n : ℝ) * θ)))) := by
  let z := line_m129 y ((n : ℝ) * θ)
  have he : circleMap 0 (Real.exp (-y / n)) θ = lift n z :=
    (lift_line_circle hn y θ).symm
  have hz : lift n z ≠ 0 := by unfold lift; exact exp_ne_zero _
  rw [deriv_circleMap, he, ← lift_pow hn z]
  have hn' : n - 1 + 1 = n := by omega
  change lift n z * I * (lift n z ^ (n - 1) / f (lift n z)) =
    I * (lift n z ^ n / f (lift n z))
  rw [show lift n z ^ n = lift n z ^ (n - 1) * lift n z by rw [← pow_succ, hn']]
  ring
private lemma atoms_analyticOn (a : Atoms N f) :
    AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := by
  have h := Krzyz.Trace.atomFn_analyticOn a.node a.mass a.unit (ξ := (1 : ℂ))
  apply h.congr Metric.isOpen_ball
  intro z hz
  simpa [Krzyz.Trace.atomFn, Krzyz.herglotz] using (a.repr z hz).symm
private lemma base_minus_theta (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y) :
    (∫ θ : ℝ in 0..2 * Real.pi,
      exp (-(I * line_m129 y ((n : ℝ) * θ))) * f (lift n (line_m129 y ((n : ℝ) * θ)))) =
      (2 * Real.pi : ℂ) * coeff n f := by
  let r := Real.exp (-y / n)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    unfold r
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hy) (by positivity)
  have hd : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) r) :=
    (atoms_analyticOn a).differentiableOn.diffContOnCl_ball
      (Metric.closedBall_subset_ball hr1)
  have hc := hd.circleIntegral_one_div_sub_center_pow_smul hr n
  have he : (∮ z in C((0 : ℂ), r), (1 / (z - 0) ^ (n + 1)) • f z) =
      I * ∫ θ : ℝ in 0..2 * Real.pi,
        exp (-(I * line_m129 y ((n : ℝ) * θ))) * f (lift n (line_m129 y ((n : ℝ) * θ))) := by
    rw [circleIntegral]
    simp only [sub_zero, smul_eq_mul]
    simp_rw [show r = Real.exp (-y / n) from rfl,
      circle_minus_integrand hn]
    rw [← intervalIntegral.integral_const_mul]
  rw [he] at hc
  have hcoeff : I * (∫ θ : ℝ in 0..2 * Real.pi,
      exp (-(I * line_m129 y ((n : ℝ) * θ))) * f (lift n (line_m129 y ((n : ℝ) * θ)))) =
      (2 * Real.pi * I) * coeff n f := by
    calc
      _ = (2 * Real.pi * I / n.factorial) * iteratedDeriv n f 0 := by
        simpa [smul_eq_mul] using hc
      _ = (2 * Real.pi * I) * coeff n f := by unfold coeff; ring
  apply (mul_left_cancel₀ I_ne_zero)
  simpa [mul_assoc, mul_comm, mul_left_comm] using hcoeff
private def minusFn (n : ℕ) (y : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  exp (-(I * line_m129 y t)) * f (lift n (line_m129 y t))
private lemma minusFn_periodic (hn : 1 ≤ n) (y : ℝ) (f : ℂ → ℂ) :
    Function.Periodic (minusFn n y f) (period n) := by
  intro t
  simp only [minusFn, line_add_period, lift_periodic hn]
  have he := line_exp_periodic n y t
  rw [line_add_period] at he
  rw [exp_neg, exp_neg, he]
private lemma base_minus (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y)
    (c : ℝ) :
    (∫ t : ℝ in c..c + period n, minusFn n y f t) =
      (period n : ℂ) * coeff n f := by
  have hsub := intervalIntegral.smul_integral_comp_mul_left (minusFn n y f) (n : ℝ)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hsub' : (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        minusFn n y f ((n : ℝ) * θ)) =
      ∫ t : ℝ in 0..period n, minusFn n y f t := by
    rw [Complex.real_smul] at hsub
    simpa [mul_zero, period, mul_comm, mul_left_comm, mul_assoc] using hsub
  have hper := (minusFn_periodic hn y f).intervalIntegral_add_eq c 0
  calc
    (∫ t : ℝ in c..c + period n, minusFn n y f t) =
        ∫ t : ℝ in 0..period n, minusFn n y f t := by simpa using hper
    _ = (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        minusFn n y f ((n : ℝ) * θ)) := hsub'.symm
    _ = (period n : ℂ) * coeff n f := by
      rw [show (∫ θ : ℝ in 0..2 * Real.pi,
        minusFn n y f ((n : ℝ) * θ)) = (2 * Real.pi : ℂ) * coeff n f from
        base_minus_theta a hn y hy]
      simp [period]
      ring
private lemma atoms_ne_zero (a : Atoms N f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z ≠ 0 := by
  rw [a.repr z hz]
  exact exp_ne_zero _
private lemma base_plus_theta (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y) :
    (∫ θ : ℝ in 0..2 * Real.pi,
      exp (I * line_m129 y ((n : ℝ) * θ)) /
        f (lift n (line_m129 y ((n : ℝ) * θ)))) = 0 := by
  let r := Real.exp (-y / n)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    unfold r
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hy) (by positivity)
  have hd0 : DifferentiableOn ℂ (fun z : ℂ => z ^ (n - 1) / f z)
      (Metric.ball (0 : ℂ) 1) := by
    apply DifferentiableOn.div (by fun_prop) (atoms_analyticOn a).differentiableOn
    exact fun z hz => atoms_ne_zero a hz
  have hd : DiffContOnCl ℂ (fun z : ℂ => z ^ (n - 1) / f z)
      (Metric.ball (0 : ℂ) r) :=
    hd0.diffContOnCl_ball (Metric.closedBall_subset_ball hr1)
  have hc := hd.circleIntegral_eq_zero hr.le
  have he : (∮ z in C((0 : ℂ), r), z ^ (n - 1) / f z) =
      I * ∫ θ : ℝ in 0..2 * Real.pi,
        exp (I * line_m129 y ((n : ℝ) * θ)) /
          f (lift n (line_m129 y ((n : ℝ) * θ))) := by
    rw [circleIntegral]
    simp only [smul_eq_mul]
    simp_rw [show r = Real.exp (-y / n) from rfl, circle_plus_integrand hn]
    rw [← intervalIntegral.integral_const_mul]
  rw [he] at hc
  exact (mul_eq_zero.mp hc).resolve_left I_ne_zero
private def plusFn (n : ℕ) (y : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  exp (I * line_m129 y t) / f (lift n (line_m129 y t))
private lemma plusFn_periodic (hn : 1 ≤ n) (y : ℝ) (f : ℂ → ℂ) :
    Function.Periodic (plusFn n y f) (period n) := by
  intro t
  simp only [plusFn, line_add_period, lift_periodic hn]
  rw [← line_add_period]
  exact congrArg (fun z => z / f (lift n (line_m129 y t))) (line_exp_periodic n y t)
private lemma base_plus (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y)
    (c : ℝ) :
    (∫ t : ℝ in c..c + period n, plusFn n y f t) = 0 := by
  have hsub := intervalIntegral.smul_integral_comp_mul_left (plusFn n y f) (n : ℝ)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hsub' : (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        plusFn n y f ((n : ℝ) * θ)) =
      ∫ t : ℝ in 0..period n, plusFn n y f t := by
    rw [Complex.real_smul] at hsub
    simpa [mul_zero, period, mul_comm, mul_left_comm, mul_assoc] using hsub
  have hper := (plusFn_periodic hn y f).intervalIntegral_add_eq c 0
  calc
    (∫ t : ℝ in c..c + period n, plusFn n y f t) =
        ∫ t : ℝ in 0..period n, plusFn n y f t := by simpa using hper
    _ = (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        plusFn n y f ((n : ℝ) * θ)) := hsub'.symm
    _ = 0 := by rw [show (∫ θ : ℝ in 0..2 * Real.pi,
        plusFn n y f ((n : ℝ) * θ)) = 0 from base_plus_theta a hn y hy]; ring
private lemma upper_ball_of_bounds (K : Set ℂ) (δ M : ℝ) (hδ : 0 < δ)
    (hb : ∀ z ∈ K, δ ≤ z.im ∧ ‖z‖ ≤ M) :
    ∃ H R : ℝ, 0 < R ∧ K ⊆ Metric.ball ((H : ℂ) * I) R ∧
      Metric.ball ((H : ℂ) * I) R ⊆ Krzyz.Slit.upper := by
  let H := M ^ 2 / δ + δ + 1
  let R := H - δ / 2
  have hHδ : M ^ 2 < H * δ := by
    dsimp [H]
    have he : δ ≠ 0 := ne_of_gt hδ
    field_simp
    nlinarith [sq_nonneg δ]
  have hR : 0 < R := by
    dsimp [R, H]
    have hM : 0 ≤ M ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
    linarith
  refine ⟨H, R, hR, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzim, hznorm⟩ := hb z hz
    have hsq : ‖z - (H : ℂ) * I‖ ^ 2 = ‖z‖ ^ 2 + H ^ 2 - 2 * H * z.im := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    have hnormsq : ‖z‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg z]
    have hlt : ‖z - (H : ℂ) * I‖ ^ 2 < R ^ 2 := by
      rw [hsq]
      dsimp [R]
      nlinarith [sq_nonneg δ]
    have hnorm : ‖z - (H : ℂ) * I‖ < R := by nlinarith [norm_nonneg (z - (H : ℂ) * I)]
    simpa [Metric.mem_ball, dist_eq_norm] using hnorm
  · intro z hz
    have hn : ‖z - (H : ℂ) * I‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hi := abs_im_le_norm (z - (H : ℂ) * I)
    have hi' : |z.im - H| < R := by
      simpa [Complex.sub_im, Complex.mul_im] using lt_of_le_of_lt hi hn
    have hh : δ / 2 < z.im := by
      have := (abs_lt.mp hi').1
      dsimp [R] at this
      linarith
    exact lt_of_lt_of_le (by linarith : 0 < δ / 2) (le_of_lt hh)
private lemma primary_im_ge (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {q : ℂ}
    (hq : q ∈ Krzyz.Slit.upper) : q.im ≤ (X q).im := by
  obtain ⟨hXu, hQ, _, _⟩ := hX.2 q hq
  have hY : 0 ≤ (Y a n (X q)).im := by
    simpa only [Y, diskY, term] using
      im_diskY a (lift_disk hn hXu)
  have hqi := congrArg Complex.im hQ
  change (X q).im - (Y a n (X q)).im = q.im at hqi
  linarith
private lemma primary_path_ball (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) (y : ℝ) (hy : 0 < y) (c : ℝ) :
    ∃ H R : ℝ, 0 < R ∧
      (∀ t ∈ Icc c (c + period n), X (line_m129 y t) ∈ Metric.ball ((H : ℂ) * I) R) ∧
      (∀ t ∈ Icc (X (line_m129 y c)).re ((X (line_m129 y c)).re + period n),
        line_m129 (X (line_m129 y c)).im t ∈ Metric.ball ((H : ℂ) * I) R) ∧
      Metric.ball ((H : ℂ) * I) R ⊆ Krzyz.Slit.upper := by
  let z₀ := X (line_m129 y c)
  let S : Set ℂ := (fun t : ℝ => X (line_m129 y t)) '' Icc c (c + period n)
  let T : Set ℂ := (line_m129 z₀.im) '' Icc z₀.re (z₀.re + period n)
  let K := S ∪ T
  have hline (h : ℝ) : Continuous (line_m129 h) := by unfold line_m129; fun_prop
  have hXline : Continuous (fun t : ℝ => X (line_m129 y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hX.1 _ (by simpa [Krzyz.Slit.upper, line_im] using hy)).continuousAt.comp
      (hline y).continuousAt
  have hK : IsCompact K :=
    (isCompact_Icc.image hXline).union
      (isCompact_Icc.image (hline z₀.im))
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
  have hbounds : ∀ z ∈ K, y ≤ z.im ∧ ‖z‖ ≤ M := by
    intro z hz
    have hznorm : ‖z‖ ≤ M := by
      have hball := hM hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hball
    constructor
    · rcases hz with hS | hT
      · obtain ⟨t, ht, rfl⟩ := hS
        simpa [line_im] using primary_im_ge a hn hX
          (by simpa [Krzyz.Slit.upper, line_im] using hy : line_m129 y t ∈ Krzyz.Slit.upper)
      · obtain ⟨t, ht, rfl⟩ := hT
        have hq : line_m129 y c ∈ Krzyz.Slit.upper := by
          simpa [Krzyz.Slit.upper, line_im] using hy
        simpa [line_im, z₀] using primary_im_ge a hn hX hq
    · exact hznorm
  obtain ⟨H, R, hR, hKB, hBU⟩ := upper_ball_of_bounds K y M hy hbounds
  refine ⟨H, R, hR, ?_, ?_, hBU⟩
  · intro t ht
    exact hKB (Or.inl ⟨t, ht, rfl⟩)
  · intro t ht
    exact hKB (Or.inr ⟨t, ht, rfl⟩)
private lemma hasDerivAt_comp_line {A : ℂ → ℂ} {A' : ℂ} (y t : ℝ)
    (hA : HasDerivAt A A' (line_m129 y t)) :
    HasDerivAt (fun s : ℝ => A (line_m129 y s)) A' t := by
  have h := hA.comp (t : ℂ) ((hasDerivAt_id' (t : ℂ)).add_const ((y : ℂ) * I))
  convert h.comp_ofReal using 1 <;> simp [line_m129]
private def minusG (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (-(I * z)) * f (lift n z)
private def plusG (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (I * z) / f (lift n z)
private lemma minusG_analyticOn (a : Atoms N f) (hn : 1 ≤ n) :
    AnalyticOnNhd ℂ (minusG n f) Krzyz.Slit.upper := by
  intro z hz
  have hf : AnalyticAt ℂ (fun z => f (lift n z)) z :=
    ((atoms_analyticOn a) _ (lift_disk hn hz)).comp (analytic_lift n z)
  exact ((analyticAt_const.mul analyticAt_id).neg.cexp').mul hf
private lemma plusG_analyticOn (a : Atoms N f) (hn : 1 ≤ n) :
    AnalyticOnNhd ℂ (plusG n f) Krzyz.Slit.upper := by
  intro z hz
  have hf : AnalyticAt ℂ (fun z => f (lift n z)) z :=
    ((atoms_analyticOn a) _ (lift_disk hn hz)).comp (analytic_lift n z)
  exact ((analyticAt_const.mul analyticAt_id).cexp').div hf
    (atoms_ne_zero a (lift_disk hn hz))
private lemma minusG_primary (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {q : ℂ}
    (hq : q ∈ Krzyz.Slit.upper) :
    minusG n f (X q) = exp (-(I * q)) := by
  obtain ⟨hz, heq, _, _⟩ := hX.2 q hq
  have he : -(I * q) = -(I * X q) + I * Y a n (X q) := by
    conv_lhs => rw [← heq]
    unfold Q
    ring
  rw [he, Complex.exp_add, phase_eq a hn hz]
  rfl
private lemma plusG_primary (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {q : ℂ}
    (hq : q ∈ Krzyz.Slit.upper) :
    plusG n f (X q) = exp (I * q) := by
  obtain ⟨hz, heq, _, _⟩ := hX.2 q hq
  have he : I * q = I * X q - I * Y a n (X q) := by
    conv_lhs => rw [← heq]
    unfold Q
    ring
  rw [he, Complex.exp_sub, phase_eq a hn hz]
  rfl
private lemma primary_integral_eq_base (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) (G : ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G Krzyz.Slit.upper)
    (y : ℝ) (hy : 0 < y) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      G (X (line_m129 y t)) * deriv X (line_m129 y t)) =
    ∫ t : ℝ in (X (line_m129 y c)).re..(X (line_m129 y c)).re + period n,
      G (line_m129 (X (line_m129 y c)).im t) := by
  obtain ⟨H, R, hR, hpath, hstraight, hBU⟩ := primary_path_ball a hn hX y hy c
  let B := Metric.ball ((H : ℂ) * I) R
  obtain ⟨F, hF⟩ := (hG.differentiableOn.mono hBU).isExactOn_ball
  have hline (h : ℝ) : Continuous (line_m129 h) := by unfold line_m129; fun_prop
  have hqu (t : ℝ) : line_m129 y t ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, line_im] using hy
  have hXline : Continuous (fun t : ℝ => X (line_m129 y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hX.1 _ (hqu t)).continuousAt.comp (hline y).continuousAt
  have hGpath : Continuous (fun t : ℝ => G (X (line_m129 y t))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((hG _ (hX.2 _ (hqu t)).1).continuousAt.comp
      (hX.1 _ (hqu t)).continuousAt).comp (hline y).continuousAt
  have hdXpath : Continuous (fun t : ℝ => deriv X (line_m129 y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((hX.1 _ (hqu t)).deriv.continuousAt).comp (hline y).continuousAt
  have hintpath : IntervalIntegrable
      (fun t : ℝ => G (X (line_m129 y t)) * deriv X (line_m129 y t)) MeasureTheory.volume c (c + period n) :=
    (hGpath.mul hdXpath).intervalIntegrable _ _
  have hderivpath (t : ℝ) (ht : t ∈ uIcc c (c + period n)) :
      HasDerivAt (fun s : ℝ => F (X (line_m129 y s)))
        (G (X (line_m129 y t)) * deriv X (line_m129 y t)) t := by
    have ht' : t ∈ Icc c (c + period n) := by
      have hle : c ≤ c + period n :=
        le_add_of_nonneg_right (by unfold period; positivity)
      simpa only [uIcc_of_le hle] using ht
    have hFX : HasDerivAt (fun q : ℂ => F (X q))
        (G (X (line_m129 y t)) * deriv X (line_m129 y t)) (line_m129 y t) :=
      (hF _ (hpath t ht')).comp (line_m129 y t) ((hX.1 _ (hqu t)).differentiableAt.hasDerivAt)
    exact hasDerivAt_comp_line y t hFX
  have hpathint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivpath hintpath
  let z₀ := X (line_m129 y c)
  have hz₀u : z₀ ∈ Krzyz.Slit.upper := (hX.2 _ (hqu c)).1
  have hz₀pos : 0 < z₀.im := hz₀u
  have hGstraight : Continuous (fun t : ℝ => G (line_m129 z₀.im t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hG _ (by simpa [Krzyz.Slit.upper, line_im] using hz₀pos)).continuousAt.comp
      (hline z₀.im).continuousAt
  have hintstraight : IntervalIntegrable (fun t : ℝ => G (line_m129 z₀.im t)) MeasureTheory.volume
      z₀.re (z₀.re + period n) := hGstraight.intervalIntegrable _ _
  have hderivstraight (t : ℝ) (ht : t ∈ uIcc z₀.re (z₀.re + period n)) :
      HasDerivAt (fun s : ℝ => F (line_m129 z₀.im s)) (G (line_m129 z₀.im t)) t := by
    have ht' : t ∈ Icc z₀.re (z₀.re + period n) := by
      have hle : z₀.re ≤ z₀.re + period n :=
        le_add_of_nonneg_right (by unfold period; positivity)
      simpa only [uIcc_of_le hle] using ht
    exact hasDerivAt_comp_line z₀.im t (hF _ (hstraight t ht'))
  have hstraightint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    hderivstraight hintstraight
  have hstart : line_m129 z₀.im z₀.re = z₀ := by simp [line_m129]
  have hend : line_m129 z₀.im (z₀.re + period n) = z₀ + period n := by
    rw [line_add_period, hstart]
  have hXend : X (line_m129 y (c + period n)) = z₀ + period n := by
    rw [line_add_period]
    exact (hX.2 _ (hqu c)).2.2.2
  rw [hXend] at hpathint
  rw [hstart, hend] at hstraightint
  exact hpathint.trans hstraightint.symm
theorem horizontal_minus (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (y : ℝ) (hy : 0 < y) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (-(I * ((t : ℂ) + (y : ℂ) * I)))) =
      (period n : ℂ) * coeff n f := by
  let z₀ := X (line_m129 y c)
  have hq (t : ℝ) : line_m129 y t ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, line_im] using hy
  have hz₀ : 0 < z₀.im := (hX.2 _ (hq c)).1
  calc
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (-(I * ((t : ℂ) + (y : ℂ) * I)))) =
      ∫ t : ℝ in c..c + period n,
        minusG n f (X (line_m129 y t)) * deriv X (line_m129 y t) := by
        congr 1
        funext t
        change deriv X (line_m129 y t) * exp (-(I * line_m129 y t)) =
          minusG n f (X (line_m129 y t)) * deriv X (line_m129 y t)
        rw [minusG_primary a hn hX (hq t)]
        ring
    _ = ∫ t : ℝ in z₀.re..z₀.re + period n, minusG n f (line_m129 z₀.im t) :=
      primary_integral_eq_base a hn hX (minusG n f) (minusG_analyticOn a hn) y hy c
    _ = (period n : ℂ) * coeff n f := by
      simpa only [minusG, minusFn] using base_minus a hn z₀.im hz₀ z₀.re
theorem horizontal_plus (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (y : ℝ) (hy : 0 < y) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (I * ((t : ℂ) + (y : ℂ) * I))) = 0 := by
  let z₀ := X (line_m129 y c)
  have hq (t : ℝ) : line_m129 y t ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, line_im] using hy
  have hz₀ : 0 < z₀.im := (hX.2 _ (hq c)).1
  calc
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (I * ((t : ℂ) + (y : ℂ) * I))) =
      ∫ t : ℝ in c..c + period n,
        plusG n f (X (line_m129 y t)) * deriv X (line_m129 y t) := by
        congr 1
        funext t
        change deriv X (line_m129 y t) * exp (I * line_m129 y t) =
          plusG n f (X (line_m129 y t)) * deriv X (line_m129 y t)
        rw [plusG_primary a hn hX (hq t)]
        ring
    _ = ∫ t : ℝ in z₀.re..z₀.re + period n, plusG n f (line_m129 z₀.im t) :=
      primary_integral_eq_base a hn hX (plusG n f) (plusG_analyticOn a hn) y hy c
    _ = 0 := by simpa only [plusG, plusFn] using base_plus a hn z₀.im hz₀ z₀.re
end Krzyz.Phase
end

-- === MOD 130: Krzyz.CoeffMoment ===
noncomputable section
open Set Filter Topology Complex Asymptotics MeasureTheory
open scoped Interval
open Krzyz.Slit (upper)
namespace Krzyz.Phase
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f}
private theorem weighted_limit (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (σ : ℂ) (c : ℝ) :
    IntervalIntegrable (fun t : ℝ => g.D t * exp (σ * (t : ℂ))) volume
        c (c + period n) ∧
    Tendsto (fun y : ℝ => ∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (σ * ((t : ℂ) + (y : ℂ) * I))) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ in c..c + period n,
        g.D t * exp (σ * (t : ℂ)))) := by
  have hc : ContinuousOn (fun z : ℂ => deriv X z * exp (σ * z)) Krzyz.Slit.upper := by
    apply ContinuousOn.mul
    · exact fun _ hz => (hX.1 _ hz).deriv.continuousAt.continuousWithinAt
    · exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  classical
  let S := (g.finite_critical c (c + period n)).toFinset
  apply Krzyz.Slit.line_limit_interval hc S c (c + period n)
  · intro t ht hn
    have hd : Tendsto (deriv X) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (g.D t)) :=
      g.derivative_limit hX fun he =>
        hn ((g.finite_critical c (c + period n)).mem_toFinset.mpr ⟨ht, he⟩)
    have he : Tendsto (fun z : ℂ => exp (σ * z))
        (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (exp (σ * (t : ℂ)))) := by
      have hcont : Continuous (fun z : ℂ => exp (σ * z)) := by fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hd.mul he
  · intro t _ ht
    have hb := g.critical_bound hX
      (((g.finite_critical c (c + period n)).mem_toFinset.mp ht).2)
    have he : Tendsto (fun z : ℂ => exp (σ * z))
        (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (exp (σ * (t : ℂ)))) := by
      have hcont : Continuous (fun z : ℂ => exp (σ * z)) := by fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨-2/3, by norm_num, ?_⟩
    simpa only [mul_one] using hb.mul (he.isBigO_one ℝ)
private theorem boundary_minus (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      g.D t * exp (-(I * (t : ℂ)))) =
      (period n : ℂ) * coeff n f := by
  have ht := (weighted_limit g hX (-I) c).2
  have ht' : Tendsto (fun y : ℝ => ∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (-I * ((t : ℂ) + (y : ℂ) * I))) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ in c..c + period n,
        g.D t * exp (-(I * (t : ℂ))))) := by
    simpa only [neg_mul] using ht
  refine tendsto_nhds_unique_of_eventuallyEq ht' tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simpa only [neg_mul] using horizontal_minus a g.hn hX y hy c
private theorem boundary_plus (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      g.D t * exp (I * (t : ℂ))) = 0 := by
  have ht := (weighted_limit g hX I c).2
  refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact horizontal_plus a g.hn hX y hy c
private theorem exp_sum_cos (t : ℝ) :
    exp (-(I * (t : ℂ))) + exp (I * (t : ℂ)) =
      2 * (Real.cos t : ℂ) := by
  calc
    _ = 2 * Complex.cos (t : ℂ) := by rw [Complex.cos]; ring_nf
    _ = 2 * (Real.cos t : ℂ) := by rw [Complex.ofReal_cos]
private theorem boundary_cos_complex (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      g.D t * (Real.cos t : ℂ)) =
      ((period n : ℂ) * coeff n f) / 2 := by
  have hiMinus := (weighted_limit g hX (-I) c).1
  have hiPlus := (weighted_limit g hX I c).1
  have hiMinus' : IntervalIntegrable
      (fun t : ℝ => g.D t * exp (-(I * (t : ℂ)))) volume
      c (c + period n) := by simpa only [neg_mul] using hiMinus
  have he :
      (∫ t : ℝ in c..c + period n,
        g.D t * exp (-(I * (t : ℂ)))) +
      (∫ t : ℝ in c..c + period n,
        g.D t * exp (I * (t : ℂ))) =
      (2 : ℂ) * (∫ t : ℝ in c..c + period n,
        g.D t * (Real.cos t : ℂ)) := by
    rw [← intervalIntegral.integral_add hiMinus' hiPlus]
    conv_lhs =>
      congr
      intro t
      rw [← mul_add, exp_sum_cos]
      ring_nf
    rw [intervalIntegral.integral_mul_const]
    ring
  rw [boundary_minus g hX c, boundary_plus g hX c, add_zero] at he
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  simpa only [mul_comm (2 : ℂ) (∫ t : ℝ in c..c + period n,
    g.D t * (Real.cos t : ℂ))] using he.symm
theorem Graph.cosine_moment (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (h₀ : Normalized n f) (c : ℝ) :
    (∫ t : ℝ in c..c + period n, g.ρ t * Real.cos t) =
      -(Real.pi * n * ‖coeff n f‖) := by
  have hc : Continuous (fun t : ℝ => (Real.cos t : ℂ)) := by fun_prop
  have hi : IntervalIntegrable (fun t : ℝ => g.D t * (Real.cos t : ℂ))
      volume c (c + period n) :=
    (g.integrable_D c (c + period n)).mul_continuousOn hc.continuousOn
  have he := congrArg Complex.re (boundary_cos_complex g hX c)
  have he' : (∫ t : ℝ in c..c + period n,
      (g.D t * (Real.cos t : ℂ)).re) =
      (((period n : ℂ) * coeff n f) / 2).re := by
    have hre := intervalIntegral.intervalIntegral_re hi
    simp only [RCLike.re_eq_complex_re] at hre
    rw [hre]
    exact he
  have hp (t : ℝ) : (g.D t * (Real.cos t : ℂ)).re =
      g.ρ t * Real.cos t := by
    simp only [Graph.ρ, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  simp_rw [hp] at he'
  rw [h₀.2] at he'
  have hs : (∫ t : ℝ in c..c + period n, g.ρ t * Real.cos t) =
      -(2 * Real.pi * n * ‖coeff n f‖) / 2 := by simpa [period] using he'
  calc
    _ = -(2 * Real.pi * n * ‖coeff n f‖) / 2 := hs
    _ = -(Real.pi * n * ‖coeff n f‖) := by ring
end Krzyz.Phase
end

-- === MOD 131: Krzyz.Moments ===
noncomputable section
open Set MeasureTheory Real
namespace Krzyz.Phase.Graph.Reps
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)
    {ψ L : ℝ → ℝ}
theorem abs_test_le_one (h : Average.Test (fun x => ψ x - cos x) ψ L) (x : ℝ) :
    |ψ x - cos x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [h.nonneg x, Real.cos_le_one x], h.F_le_one x⟩
theorem continuous_average (h : Average.Test (fun x => ψ x - cos x) ψ L) (i : Fin N) :
    Continuous ((s.data ψ).H i) :=
  Average.H_continuous _ _ h.cont_F (abs_test_le_one h)
theorem continuous_K (h : Average.Test (fun x => ψ x - cos x) ψ L) (i : Fin N) :
    ContinuousOn ((s.data ψ).K i) (s.pieces i) :=
  ((h.cont_F.add h.cont).sub (s.continuous_average h i)).continuousOn
theorem pairing (h : Average.Test (fun x => ψ x - cos x) ψ L) :
    (s.data ψ).TracePairing s.realTrace := by
  intro i
  exact (Average.fubini (h := s.realTrace i) (s.L_lt_R i)
    (g.integrable_ρ (s.L i) (s.R i)) h.cont_F (abs_test_le_one h)
    (fun _ hx => Average.primitive_mass hx) (fun _ hx => s.realTrace_of_mem i hx)
    (fun _ ht => (s.slit i).hilbert ht)).2.2
theorem moments (hnorm : Normalized n f) (h : Average.Test (fun x => ψ x - cos x) ψ L)
    (hmean : (∫ x in (0 : ℝ)..2 * π, ψ x - cos x) = 2 * π / exp 1) :
    (s.data ψ).Moments n ‖coeff n f‖ := by
  obtain ⟨X, hX⟩ := primary a g.hn
  have hcoeff := g.cosine_moment hX hnorm 0
  rw [zero_add] at hcoeff
  refine Period.moments_of_short_period (s.data ψ) (c := s.c) g.hn
    Filter.EventuallyEq.rfl h.cont_F h.period_F s.integrable_realTrace s.density
    (s.pairing h) (fun i => (s.continuous_average h i).continuousOn) ?_ hmean hcoeff
  intro i
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := s.L i) (b := s.R i)).exists_bound_of_continuousOn
    (s.continuous_average h i).continuousOn
  exact ⟨C, fun x hx => hc x (Ioo_subset_Icc_self hx)⟩
end Krzyz.Phase.Graph.Reps
end

-- === MOD 132: Krzyz.Patches ===
noncomputable section
open Set MeasureTheory Real
namespace Krzyz.Phase.Graph.Reps
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n}
variable (s : g.Reps)
theorem patches {ψ : ℝ → ℝ}
    (hψ : ∀ t, 0 < ψ t ↔ ∃ k : ℤ, t - (k : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R)
    (hc : ∀ i, ContinuousOn ((s.data ψ).K i) (s.pieces i))
    (hm : ∀ i, (∀ t ∈ s.pieces i, (s.data ψ).K i t = 0) →
      ∃ k : ℤ, s.L i = -Profile.R + (k : ℝ) * (2 * π) ∧
        s.R i = Profile.R + (k : ℝ) * (2 * π))
    (hl : (s.data ψ).Comparison) : Nonempty ((s.data ψ).ModelPatches n) := by
  classical
  let T : ℝ := 2 * Real.pi
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico
    (show 0 < T by positivity) s.c 0
  rw [zsmul_eq_mul] at hk
  have hfloorLo : (k : ℝ) * T ≤ s.c := by
    dsimp [T] at hk ⊢
    simp only [mem_Ico] at hk
    linarith [hk.1]
  have hfloorHi : s.c < (k : ℝ) * T + T := by
    dsimp [T] at hk ⊢
    simp only [mem_Ico] at hk
    linarith [hk.2]
  have hT : 0 < T := by dsimp [T]; positivity
  have hRpos : 0 < Profile.R := Profile.R_pos
  have hRltT : Profile.R < T := by dsimp [T]; linarith [Profile.R_lt_pi]
  have hRltTR : Profile.R < T - Profile.R := by
    dsimp [T]
    linarith [Profile.R_lt_pi]
  let start : ℤ := if s.c = (k : ℝ) * T then k else k + 1
  let κ : Fin n → ℤ := fun j => start + (j.1 : ℤ)
  let center : Fin n → ℝ := fun j => (κ j : ℝ) * T
  let width : Fin n → ℝ := fun j => min (Profile.R / 2)
    ((s.c + period n - center j) / 2)
  let critical : Set ℝ := {x | deriv (Q a n) (g.X₀ x) = 0}
  let patch : Fin n → Set ℝ := fun j => Ioo (center j) (center j + width j) \ critical
  have hstartLower : s.c ≤ (start : ℝ) * T := by
    dsimp [start]
    split_ifs with heq
    · rw [heq]
    · push_cast
      linarith [hfloorHi]
  have hstartUpper : (start : ℝ) * T < s.c + T := by
    dsimp [start]
    split_ifs with heq
    · rw [heq]
      linarith [hT]
    · push_cast
      have hlt : (k : ℝ) * T < s.c := lt_of_le_of_ne hfloorLo (Ne.symm heq)
      nlinarith [hT]
  have hcritical : critical.Countable := g.countable_critical
  have hcriticalZero : volume critical = 0 := hcritical.measure_zero volume
  have hcenterEq' (j : Fin n) : center j = (start : ℝ) * T + (j.1 : ℝ) * T := by
    dsimp [center, κ]
    push_cast
    ring
  have hcenterLower (j : Fin n) : s.c ≤ center j := by
    rw [hcenterEq']
    have hj : 0 ≤ (j.1 : ℝ) := Nat.cast_nonneg _
    nlinarith [hstartLower, hT]
  have hcenterUpper (j : Fin n) : center j < s.c + period n := by
    rw [hcenterEq']
    have hj : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
    have hmul := mul_le_mul_of_nonneg_right hj hT.le
    change (start : ℝ) * T + (j.1 : ℝ) * T < s.c + 2 * Real.pi * (n : ℝ)
    dsimp [T] at hstartUpper hmul ⊢
    nlinarith
  have hwidthPos (j : Fin n) : 0 < width j := by
    dsimp [width]
    apply lt_min
    · positivity
    · exact div_pos (sub_pos.mpr (hcenterUpper j)) (by norm_num)
  have hwidthR (j : Fin n) : width j < Profile.R := by
    dsimp [width]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hRpos])
  have hwidthRoom (j : Fin n) : width j < s.c + period n - center j := by
    dsimp [width]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hcenterUpper j])
  have hwidthTR (j : Fin n) : width j < T - Profile.R :=
    (hwidthR j).trans hRltTR
  have hκ_injective : Function.Injective κ := by
    intro j₁ j₂ he
    apply Fin.ext
    dsimp [κ] at he
    omega
  have hmodelCenter (i : Fin N) (m : ℤ)
      (hL : s.L i = -Profile.R + (m : ℝ) * T)
      (hR : s.R i = Profile.R + (m : ℝ) * T)
      (j : Fin n) {x : ℝ} (hxPiece : x ∈ s.pieces i) (hxPatch : x ∈ patch j) :
      κ j = m := by
    have hp := (show x ∈ Ioo (center j) (center j + width j) ∧ x ∉ critical by
      simpa [patch] using hxPatch).1
    have hxPiece' : x ∈ Ioo (-Profile.R + (m : ℝ) * T)
        (Profile.R + (m : ℝ) * T) := by
      change x ∈ Ioo (s.L i) (s.R i) at hxPiece
      simpa [hL, hR, add_comm, add_left_comm, add_assoc] using hxPiece
    have hwidthTR' := hwidthTR j
    have hRltT' := hRltT
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hInt : κ j + 1 ≤ m := by omega
      have hReal : (κ j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hInt
      have hdist : center j + T ≤ (m : ℝ) * T := by
        calc
          center j + T = ((κ j : ℝ) + 1) * T := by dsimp [center]; ring
          _ ≤ (m : ℝ) * T := mul_le_mul_of_nonneg_right hReal hT.le
      have hupper : center j + width j < (m : ℝ) * T - Profile.R := by
        calc
          center j + width j < center j + (T - Profile.R) := by linarith
          _ = center j + T - Profile.R := by ring
          _ ≤ (m : ℝ) * T - Profile.R := by linarith
      linarith [hp.2, hxPiece'.1]
    · have hInt : m + 1 ≤ κ j := by omega
      have hReal : (m : ℝ) + 1 ≤ (κ j : ℝ) := by exact_mod_cast hInt
      have hlower : (m : ℝ) * T + Profile.R < center j := by
        calc
          (m : ℝ) * T + Profile.R < ((m : ℝ) + 1) * T := by nlinarith [hRltT]
          _ ≤ (κ j : ℝ) * T := mul_le_mul_of_nonneg_right hReal hT.le
          _ = center j := by dsimp [center]
      linarith [hp.1, hxPiece'.2]
  refine ⟨{
    patch := patch
    positive := ?_
    inside := ?_
    weight := ?_
    continuous := hc
    strict := ?_
  }⟩
  · intro j
    change 0 < volume (Ioo (center j) (center j + width j) \ critical)
    rw [measure_sdiff_null hcriticalZero]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith [hwidthPos j])
  · intro j x hx
    change x ∈ Ioc s.c (s.c + period n)
    have hxi : x ∈ Ioo (center j) (center j + width j) :=
      (show x ∈ Ioo (center j) (center j + width j) ∧ x ∉ critical by
        simpa [patch] using hx).1
    exact ⟨(hcenterLower j).trans_lt hxi.1,
      le_of_lt (lt_trans hxi.2 (by linarith [hwidthRoom j]))⟩
  · intro j x hx
    change 0 < g.ρ x * ψ x
    have hx' : x ∈ Ioo (center j) (center j + width j) ∧ x ∉ critical := by
      simpa [patch] using hx
    have hψx : 0 < ψ x := (hψ x).2 ⟨κ j, by
      change x - center j ∈ Ioo (-Profile.R) Profile.R
      constructor
      · have hleft : 0 < x - center j := sub_pos.mpr hx'.1.1
        linarith [hRpos]
      · have hright : x - center j < width j := by linarith [hx'.1.2]
        exact hright.trans (hwidthR j)
      ⟩
    have hderiv : deriv (Q a n) (g.X₀ x) ≠ 0 := by
      intro hzero
      exact hx'.2 hzero
    exact mul_pos (g.ρ_pos hderiv) hψx
  · intro i j k hjk hij hik
    by_contra hno
    have hzero : ∀ t ∈ s.pieces i, (s.data ψ).K i t = 0 := by
      intro t ht
      have hnonneg := hl.lower i t ht
      by_contra hne
      exact hno ⟨t, ht, (hnonneg.lt_of_ne (Ne.symm hne))⟩
    obtain ⟨m, hL, hR⟩ := hm i hzero
    rcases hij with ⟨x, hxPiece, hxPatch⟩
    rcases hik with ⟨y, hyPiece, hyPatch⟩
    have hjm := hmodelCenter i m (by simpa [T] using hL) (by simpa [T] using hR)
      j hxPiece hxPatch
    have hkm := hmodelCenter i m (by simpa [T] using hL) (by simpa [T] using hR)
      k hyPiece hyPatch
    exact hjk (hκ_injective (hjm.trans hkm.symm))
end Krzyz.Phase.Graph.Reps
end

-- === MOD 133: Krzyz.Height ===
noncomputable section
namespace Krzyz.Height
public def kernel (b a : ℝ) : ℝ := Real.sinh b / (b * (Real.cosh b - a))
lemma denominator_pos {b a : ℝ} (hb : 0 < b) (ha : a ≤ 1) :
    0 < b * (Real.cosh b - a) := by
  apply mul_pos hb
  have hcosh : 1 < Real.cosh b := (Real.one_lt_cosh).2 hb.ne'
  linarith
lemma kernel_hasDerivAt (a b : ℝ) (hb : 0 < b) (ha : a ≤ 1) :
    HasDerivAt (fun x : ℝ => kernel x a)
      (((Real.cosh b) * (b * (Real.cosh b - a)) -
        (Real.sinh b) * (Real.cosh b - a + b * Real.sinh b)) /
        (b * (Real.cosh b - a)) ^ 2) b := by
  have hnum := Real.hasDerivAt_sinh b
  have hden : HasDerivAt (fun x : ℝ => x * (Real.cosh x - a))
      (Real.cosh b - a + b * Real.sinh b) b :=
    ((hasDerivAt_id' b).fun_mul ((Real.hasDerivAt_cosh b).sub_const a)).congr_deriv (by ring)
  have hden0 : b * (Real.cosh b - a) ≠ 0 := (denominator_pos hb ha).ne'
  exact (hnum.fun_div hden hden0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
lemma kernel_deriv_formula (a b : ℝ) (hb : 0 < b) (ha : a ≤ 1) :
    deriv (fun x : ℝ => kernel x a) b =
      (b * (1 - a * Real.cosh b) - Real.sinh b * (Real.cosh b - a)) /
        (b * (Real.cosh b - a)) ^ 2 := by
  rw [(kernel_hasDerivAt a b hb ha).deriv]
  congr 1
  nlinarith [Real.cosh_sq_sub_sinh_sq b]
lemma kernel_deriv_neg {a b : ℝ} (hb : 0 < b) (ha₀ : -1 ≤ a) (ha₁ : a ≤ 1) :
    deriv (fun x : ℝ => kernel x a) b < 0 := by
  rw [kernel_deriv_formula a b hb ha₁]
  have hcosh : 1 < Real.cosh b := (Real.one_lt_cosh).2 hb.ne'
  have hsinh : b < Real.sinh b := (Real.self_lt_sinh_iff).2 hb
  have hden : 0 < b * (Real.cosh b - a) := denominator_pos hb ha₁
  have hca : 0 < Real.cosh b - a := by linarith
  have hbase : 1 - a * Real.cosh b ≤ Real.cosh b - a := by
    have h1 : 0 ≤ 1 + a := by linarith
    have h2 : 0 ≤ Real.cosh b - 1 := by linarith
    have hmul := mul_nonneg h1 h2
    nlinarith
  have hnum : b * (1 - a * Real.cosh b) - Real.sinh b * (Real.cosh b - a) < 0 := by
    have hfirst : b * (1 - a * Real.cosh b) ≤ b * (Real.cosh b - a) :=
      mul_le_mul_of_nonneg_left hbase (le_of_lt hb)
    have hsecond : b * (Real.cosh b - a) < Real.sinh b * (Real.cosh b - a) :=
      mul_lt_mul_of_pos_right hsinh hca
    linarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hden)
lemma kernel_strictAntiOn (a : ℝ) (ha₀ : -1 ≤ a) (ha₁ : a ≤ 1) :
    StrictAntiOn (fun b : ℝ => kernel b a) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
  · intro b hb
    exact (kernel_hasDerivAt a b hb (by linarith)).continuousAt.continuousWithinAt
  · intro b hb
    have hb' : 0 < b := by simpa [Set.mem_Ioi] using hb
    exact kernel_deriv_neg hb' ha₀ ha₁
public def scaledKernel (n y a : ℝ) : ℝ := kernel (y / n) a / n
lemma scaledKernel_eq {n y a : ℝ} (hn : 0 < n) :
    scaledKernel n y a = Real.sinh (y / n) / (y * (Real.cosh (y / n) - a)) := by
  unfold scaledKernel kernel
  rw [div_div, div_mul_eq_mul_div, div_mul_cancel₀ _ hn.ne']
public def weightedRatio {ι : Type*} (s : Finset ι) (weight c : ι → ℝ)
    (n y : ℝ) : ℝ := ∑ i ∈ s, weight i * scaledKernel n y (c i)
variable {ι : Type*} {s : Finset ι} {weight c : ι → ℝ} {n y : ℝ}
lemma weightedRatio_hasDerivAt (hn : 0 < n) (hy : 0 < y) (ha : ∀ i ∈ s, c i ≤ 1) :
    HasDerivAt (fun z : ℝ => weightedRatio s weight c n z)
      (∑ i ∈ s, weight i *
        ((deriv (fun b => kernel b (c i)) (y / n) * (1 / n)) / n)) y := by
  unfold weightedRatio
  apply HasDerivAt.fun_sum
  intro i hi
  have hd := (kernel_hasDerivAt (c i) (y / n) (div_pos hy hn) (ha i hi)).differentiableAt
  have hlin : HasDerivAt (fun z : ℝ => z / n) (1 / n) y :=
    (hasDerivAt_id' y).div_const n
  exact ((hd.hasDerivAt.comp y hlin).div_const n).const_mul (weight i)
lemma weightedRatio_deriv_neg (hs : s.Nonempty) (hn : 0 < n) (hy : 0 < y)
    (hw : ∀ i ∈ s, 0 < weight i)
    (ha₀ : ∀ i ∈ s, -1 ≤ c i) (ha₁ : ∀ i ∈ s, c i ≤ 1) :
    deriv (fun z => weightedRatio s weight c n z) y < 0 := by
  rw [(weightedRatio_hasDerivAt hn hy ha₁).deriv]
  apply Finset.sum_neg _ hs
  intro i hi
  have hk := kernel_deriv_neg (div_pos hy hn) (ha₀ i hi) (ha₁ i hi)
  exact mul_neg_of_pos_of_neg (hw i hi) (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos hk (one_div_pos.mpr hn)) hn)
theorem crossing_transverse_slope_pos (hs : s.Nonempty) (hn : 0 < n) (hy : 0 < y)
    (hw : ∀ i ∈ s, 0 < weight i)
    (ha₀ : ∀ i ∈ s, -1 ≤ c i) (ha₁ : ∀ i ∈ s, c i ≤ 1)
    (hc : weightedRatio s weight c n y = 1) :
    0 < deriv (fun z => z - z * weightedRatio s weight c n z) y := by
  have hr := (weightedRatio_hasDerivAt (weight := weight) hn hy ha₁).differentiableAt
  have hd := (hasDerivAt_id' y).fun_sub ((hasDerivAt_id' y).fun_mul hr.hasDerivAt)
  rw [hd.deriv, hc]
  linarith [mul_neg_of_pos_of_neg hy (weightedRatio_deriv_neg hs hn hy hw ha₀ ha₁)]
end Krzyz.Height
end

-- === MOD 134: Krzyz.Vertical ===
noncomputable section
open Filter Topology Complex
open scoped ComplexConjugate
namespace Krzyz.Phase
private lemma cayley_re_vertical (w : ℂ) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_re]
  simp only [one_re, one_im, sub_re, add_re, sub_im, add_im, normSq_apply]
  ring
lemma lift_vertical (n : ℕ) (x y : ℝ) :
    lift n ((x : ℂ) + (y : ℂ) * I) =
      lift n (x : ℂ) * (Real.exp (-y / n) : ℂ) := by
  have harg : I * ((x : ℂ) + (y : ℂ) * I) / (n : ℂ) =
      I * (x : ℂ) / (n : ℂ) + ((-y / n : ℝ) : ℂ) := by
    push_cast
    rw [mul_add, add_div]
    have hiy : I * ((y : ℂ) * I) = -(y : ℂ) := by
      calc
        I * ((y : ℂ) * I) = I * (I * (y : ℂ)) := by rw [mul_comm (y : ℂ) I]
        _ = (I * I) * (y : ℂ) := by rw [← mul_assoc]
        _ = -(y : ℂ) := by rw [I_mul_I]; simp
    rw [hiy]
  simp only [lift, harg, Complex.exp_add, Complex.ofReal_exp]
private lemma normSq_one_sub_eq {r : ℂ} (hr : Complex.normSq r = 1) (b : ℝ) :
    Complex.normSq (1 - (Real.exp (-b) : ℂ) * r) =
      2 * Real.exp (-b) * (Real.cosh b - r.re) := by
  rw [Complex.normSq_sub]
  rw [Complex.normSq_one, Complex.normSq_mul, Complex.normSq_ofReal, hr]
  simp only [one_mul]
  have hc : (conj ((Real.exp (-b) : ℂ) * r)).re = Real.exp (-b) * r.re := by
    rw [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp
  rw [hc]
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp
private lemma sinh_factor_vertical (b : ℝ) :
    Real.sinh b * (2 * Real.exp (-b)) = 1 - Real.exp (-b) ^ 2 := by
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp
lemma term_vertical_ratio {v r : ℂ} {n : ℕ} {x y : ℝ}
    (hr : ‖r‖ = 1)
    (hrx : r = v * lift n (x : ℂ)) (hy : 0 < y) (hn : 1 ≤ n) :
    (term n v ((x : ℂ) + (y : ℂ) * I)).re / y =
      Krzyz.Height.scaledKernel n y r.re := by
  let b : ℝ := y / n
  have hnpos : 0 < n := by omega
  have hb : 0 < b := div_pos hy (by positivity)
  have hw : v * lift n ((x : ℂ) + (y : ℂ) * I) =
      (Real.exp (-b) : ℂ) * r := by
    rw [lift_vertical]
    calc
      v * (lift n (x : ℂ) * (Real.exp (-y / n) : ℂ)) =
          (v * lift n (x : ℂ)) * (Real.exp (-y / n) : ℂ) := by rw [mul_assoc]
      _ = r * (Real.exp (-y / n) : ℂ) := by rw [hrx]
      _ = (Real.exp (-b) : ℂ) * r := by
        have harg : -y / (n : ℝ) = -(y / n) := by ring
        rw [harg]
        exact mul_comm _ _
  have hnormw : ‖v * lift n ((x : ℂ) + (y : ℂ) * I)‖ = Real.exp (-b) := by
    rw [hw, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hr]
    ring
  have hnormwSq : ‖v * lift n ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 = Real.exp (-b) ^ 2 := by
    rw [hnormw]
  have hden : ‖1 - v * lift n ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      2 * Real.exp (-b) * (Real.cosh b - r.re) := by
    have hrs : Complex.normSq r = 1 := by rw [Complex.normSq_eq_norm_sq, hr]; norm_num
    rw [← Complex.normSq_eq_norm_sq, hw, normSq_one_sub_eq hrs b]
  have hnum : 1 - ‖v * lift n ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      2 * Real.exp (-b) * Real.sinh b := by
    rw [hnormwSq]
    calc
      1 - Real.exp (-b) ^ 2 = Real.sinh b * (2 * Real.exp (-b)) := (sinh_factor_vertical b).symm
      _ = 2 * Real.exp (-b) * Real.sinh b := by ring
  have hposden : 0 < Real.cosh b - r.re := by
    have hrre : r.re ≤ 1 := by
      have := Complex.re_le_norm r
      simpa [hr] using this
    have hc : 1 < Real.cosh b := (Real.one_lt_cosh).2 hb.ne'
    linarith
  rw [term, Krzyz.herglotz, cayley_re_vertical, hnum, hden]
  have he : Real.exp (-b) ≠ 0 := (Real.exp_pos _).ne'
  have hy0 : y ≠ 0 := hy.ne'
  rw [Krzyz.Height.scaledKernel_eq (by positivity)]
  simp only [b]
  field_simp [he, hy0, hposden.ne']
theorem vertical_ratio_eq_weighted {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x y : ℝ) (hy : 0 < y) :
    (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y =
      Krzyz.Height.weightedRatio Finset.univ a.mass
        (fun j => (a.node j * lift n (x : ℂ)).re) (n : ℝ) y := by
  rw [Y, I_mul_im, re_sum, Finset.sum_div]
  unfold Krzyz.Height.weightedRatio
  apply Finset.sum_congr rfl
  intro j hj
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  let r : ℂ := a.node j * lift n (x : ℂ)
  have hr : ‖r‖ = 1 := by
    dsimp [r]
    rw [norm_mul, a.unit, lift_norm]
    simp
  have h := term_vertical_ratio hr rfl hy hn
  calc
    a.mass j * (term n (a.node j) ((x : ℂ) + (y : ℂ) * I)).re / y =
        a.mass j * ((term n (a.node j) ((x : ℂ) + (y : ℂ) * I)).re / y) := by rw [mul_div_assoc]
    _ = a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y r.re := by rw [h]
    _ = a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y
          (a.node j * lift n (x : ℂ)).re := by rfl
theorem vertical_ratio_strictAntiOn {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    StrictAntiOn (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) (Set.Ioi 0) := by
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hnonempty : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hs : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  have hmass : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 < a.mass j := fun j _ => a.positive j
  have hc : ∀ j ∈ (Finset.univ : Finset (Fin N)), -1 ≤ c j ∧ c j ≤ 1 := by
    intro j hj
    have hr : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    have habs := Complex.abs_re_le_norm (a.node j * lift n (x : ℂ))
    rw [hr] at habs
    exact abs_le.mp habs
  have hStrict : StrictAntiOn
      (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c (n : ℝ) y)
      (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    · intro y hy
      have hder := Krzyz.Height.weightedRatio_hasDerivAt
        (s := Finset.univ) (weight := a.mass) (c := c) (n := (n : ℝ))
        (y := y) (by positivity) hy (fun j hj => (hc j hj).2)
      exact hder.continuousAt.continuousWithinAt
    · intro y hy
      have hy' : 0 < y := by simpa [Set.mem_Ioi] using hy
      exact Krzyz.Height.weightedRatio_deriv_neg
        (s := Finset.univ) (weight := a.mass) (c := c) (n := (n : ℝ))
        (y := y) hs (by positivity) hy' hmass (fun j hj => (hc j hj).1) (fun j hj => (hc j hj).2)
  intro y hy z hz hyz
  change (Y a n ((x : ℂ) + (z : ℂ) * I)).im / z <
    (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y
  rw [vertical_ratio_eq_weighted hn a x z (by simpa [Set.mem_Ioi] using hz),
    vertical_ratio_eq_weighted hn a x y (by simpa [Set.mem_Ioi] using hy)]
  exact hStrict hy hz hyz
private lemma cosh_div_tendsto_atTop {n : ℝ} (hn : 0 < n) :
    Tendsto (fun y : ℝ => Real.cosh (y / n)) atTop atTop := by
  apply tendsto_atTop_mono' atTop
    (Filter.Eventually.of_forall fun y => ?_)
    ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hn)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  change Real.exp (y / n) / 2 ≤ Real.cosh (y / n)
  rw [Real.cosh_eq]
  have he : 0 < Real.exp (-(y / n)) := Real.exp_pos _
  linarith
private lemma scaledKernel_tendsto_zero {n c : ℝ} (hn : 0 < n) (hc : c ≤ 1) :
    Tendsto (fun y : ℝ => Krzyz.Height.scaledKernel n y c) atTop (𝓝 0) := by
  have hcosh := cosh_div_tendsto_atTop hn
  have hbound : ∀ᶠ y : ℝ in atTop,
      0 ≤ Krzyz.Height.scaledKernel n y c ∧
        Krzyz.Height.scaledKernel n y c ≤ 2 / y := by
    filter_upwards [hcosh.eventually_ge_atTop 2, Filter.eventually_gt_atTop 0] with y hy2 hy0
    have hb : 0 < y / n := div_pos hy0 hn
    have hcosh2 : 2 ≤ Real.cosh (y / n) := hy2
    have hsinh0 : 0 ≤ Real.sinh (y / n) := Real.sinh_nonneg_iff.mpr hb.le
    have hsinh : Real.sinh (y / n) ≤ Real.cosh (y / n) := by
      rw [Real.sinh_eq, Real.cosh_eq]
      nlinarith [Real.exp_pos (y / n), Real.exp_pos (-(y / n))]
    have hden : 0 < y * (Real.cosh (y / n) - c) :=
      mul_pos hy0 (by linarith [Real.one_lt_cosh.mpr hb.ne'])
    rw [Krzyz.Height.scaledKernel_eq hn]
    constructor
    · exact div_nonneg hsinh0 hden.le
    · apply (div_le_div_iff₀ hden hy0).2
      have hfactor : Real.cosh (y / n) ≤ 2 * (Real.cosh (y / n) - c) := by linarith
      calc
        Real.sinh (y / n) * y ≤ Real.cosh (y / n) * y := by nlinarith
        _ ≤ 2 * (Real.cosh (y / n) - c) * y := by gcongr
        _ = 2 * (y * (Real.cosh (y / n) - c)) := by ring
  have hinv : Tendsto (fun y : ℝ => 2 / y) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (2 : ℝ))
  apply squeeze_zero'
  · exact hbound.mono fun _ h => h.1
  · exact hbound.mono fun _ h => h.2
  · exact hinv
private lemma sinh_div_scaled_tendsto_one {n : ℝ} (hn : 0 < n) :
    Tendsto (fun y : ℝ => Real.sinh (y / n) / (y / n))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hleft : (𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have ht : Tendsto (fun y : ℝ => y / n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [id_eq] using (tendsto_id.div_const n).mono_left hleft
  have heq := Real.isEquivalent_sinh.comp_tendsto ht
  have hne : ∀ᶠ y in 𝓝[>] (0 : ℝ), y / n ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (div_pos (Set.mem_Ioi.mp hy) hn).ne'
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one
    (u := Real.sinh ∘ fun y : ℝ => y / n) (v := id ∘ fun y => y / n) hne).mp heq
  convert hratio using 1
  funext y
  rfl
theorem scaledKernel_tendsto_nhdsGT_zero {n c : ℝ} (hn : 0 < n) (hc : c < 1) :
    Tendsto (fun y : ℝ => Krzyz.Height.scaledKernel n y c)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (n * (1 - c)))) := by
  have ht : Tendsto (fun y : ℝ => y / n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [id_eq] using (tendsto_id.div_const n).mono_left
      (nhdsWithin_le_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ))
  have hcosh : Tendsto (fun y : ℝ => Real.cosh (y / n)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def, Real.cosh_zero] using
      (Real.continuous_cosh.continuousAt.tendsto.comp ht)
  have hden : Tendsto (fun y : ℝ => n * (Real.cosh (y / n) - c))
      (𝓝[>] (0 : ℝ)) (𝓝 (n * (1 - c))) := by
    simpa using tendsto_const_nhds.mul (hcosh.sub tendsto_const_nhds)
  have hquot := (sinh_div_scaled_tendsto_one hn).div hden
      (mul_ne_zero hn.ne' (sub_ne_zero.mpr (Ne.symm hc.ne)))
  have hEq : (fun y : ℝ => Krzyz.Height.scaledKernel n y c) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun y => (Real.sinh (y / n) / (y / n)) / (n * (Real.cosh (y / n) - c))) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hypos : 0 < y := Set.mem_Ioi.mp hy
    have hcd : Real.cosh (y / n) - c ≠ 0 := by
      have : 1 < Real.cosh (y / n) := (Real.one_lt_cosh).2 (div_pos hypos hn).ne'
      linarith
    rw [Krzyz.Height.scaledKernel_eq hn]
    field_simp [ne_of_gt hypos, hn.ne', hcd]
  exact hquot.congr' hEq.symm
theorem scaledKernel_tendsto_atTop_nhdsGT_zero {n : ℝ} (hn : 0 < n) :
    Tendsto (fun y : ℝ => Krzyz.Height.scaledKernel n y 1)
      (𝓝[>] (0 : ℝ)) atTop := by
  apply tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hypos : 0 < y := Set.mem_Ioi.mp hy
  have hb : 0 < y / n := div_pos hypos hn
  have hexp : Real.exp (-(y / n)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le)
  have hfactor : Real.cosh (y / n) - 1 ≤ Real.sinh (y / n) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    linarith
  have hden : 0 < y * (Real.cosh (y / n) - 1) :=
    mul_pos hypos (by linarith [Real.one_lt_cosh.mpr hb.ne'])
  rw [Krzyz.Height.scaledKernel_eq hn]
  rw [← one_div]
  apply (div_le_div_iff₀ hypos hden).2
  nlinarith
theorem vertical_ratio_tendsto_zero_atTop {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x : ℝ) :
    Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y)
      atTop (𝓝 0) := by
  have hwt : Tendsto (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun j => (a.node j * lift n (x : ℂ)).re) (n : ℝ) y) atTop (𝓝 0) := by
    unfold Krzyz.Height.weightedRatio
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j hj => by
      have hc : (a.node j * lift n (x : ℂ)).re ≤ 1 := by
        have hnorm : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
          rw [norm_mul, a.unit, lift_norm]
          simp
        exact (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hnorm)).2
      simpa using (scaledKernel_tendsto_zero (n := (n : ℝ))
        (c := (a.node j * lift n (x : ℂ)).re) (by positivity) hc).const_mul (a.mass j)
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Finset.sum_const_zero] using hsum
  have heq : (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun j => (a.node j * lift n (x : ℂ)).re) (n : ℝ) y) =ᶠ[atTop]
      (fun y => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with y hy
    exact (vertical_ratio_eq_weighted hn a x y hy).symm
  exact hwt.congr' heq
theorem vertical_ratio_tendsto_boundary {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x : ℝ)
    (hreg : ∀ j : Fin N, (a.node j * lift n (x : ℂ)).re < 1) :
    Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j : Fin N, a.mass j *
        (1 / ((n : ℝ) * (1 - (a.node j * lift n (x : ℂ)).re))))) := by
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hwt : Tendsto (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c
      (n : ℝ) y) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j : Fin N, a.mass j * (1 / ((n : ℝ) * (1 - c j))))) := by
    unfold Krzyz.Height.weightedRatio
    simpa using (tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j hj => by
      simpa [c] using (scaledKernel_tendsto_nhdsGT_zero (n := (n : ℝ))
        (c := c j) (by positivity) (hreg j)).const_mul (a.mass j))
  have heq : (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c
      (n : ℝ) y) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun y => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (vertical_ratio_eq_weighted hn a x y (Set.mem_Ioi.mp hy)).symm
  have h := hwt.congr' heq
  convert h using 1
end Krzyz.Phase
end

-- === MOD 135: Krzyz.GraphHeight ===
noncomputable section
open Filter Topology Set Complex
open scoped ComplexConjugate
namespace Krzyz.Height
theorem existsUnique_positive_level_one {R : ℝ → ℝ}
    (hcont : ∀ y, 0 < y → ContinuousAt R y)
    (hanti : StrictAntiOn R (Ioi 0))
    (hnear : ∀ᶠ y in 𝓝[>] (0 : ℝ), 1 < R y)
    (hinf : Tendsto R atTop (𝓝 0)) :
    ∃! y : ℝ, 0 < y ∧ R y = 1 := by
  obtain ⟨y₀, hy₀, hy₀pos⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hfar : ∀ᶠ y in atTop, R y < 1 := hinf.eventually_lt_const (by norm_num)
  obtain ⟨y₁, hy₁, hy₁pos⟩ := (hfar.and (eventually_gt_atTop y₀)).exists
  have hy₀pos' : 0 < y₀ := mem_Ioi.mp hy₀pos
  have hy₀₁ : y₀ < y₁ := hy₁pos
  have hcontOn : ContinuousOn R (Icc y₀ y₁) := by
    intro y hy
    exact (hcont y (lt_of_lt_of_le hy₀pos' hy.1)).continuousWithinAt
  have hval : 1 ∈ Icc (R y₁) (R y₀) := ⟨le_of_lt hy₁, le_of_lt hy₀⟩
  obtain ⟨y, hyIcc, hyval⟩ := (intermediate_value_Icc' hy₀₁.le hcontOn) hval
  have hypos : 0 < y := lt_of_lt_of_le hy₀pos' hyIcc.1
  refine ⟨y, ⟨hypos, hyval⟩, ?_⟩
  intro z hz
  rcases hz with ⟨hzpos, hzval⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict := hanti (mem_Ioi.mpr hzpos) (mem_Ioi.mpr hypos) hlt
    rw [hyval, hzval] at hstrict
    linarith
  · have hstrict := hanti (mem_Ioi.mpr hypos) (mem_Ioi.mpr hzpos) hgt
    rw [hzval, hyval] at hstrict
    linarith
theorem existsUnique_positive_level_one_of_limit {R : ℝ → ℝ} {L : ℝ}
    (hcont : ∀ y, 0 < y → ContinuousAt R y)
    (hanti : StrictAntiOn R (Ioi 0))
    (hzero : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 L)) (hL : 1 < L)
    (hinf : Tendsto R atTop (𝓝 0)) :
    ∃! y : ℝ, 0 < y ∧ R y = 1 :=
  existsUnique_positive_level_one hcont hanti (hzero.eventually_const_lt hL) hinf
theorem strictAnti_lt_of_nhdsGT_limit {R : ℝ → ℝ} {L y : ℝ}
    (hanti : StrictAntiOn R (Ioi 0))
    (hzero : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 L)) (hy : 0 < y) : R y < L := by
  let z := y / 2
  have hz : 0 < z := by dsimp [z]; positivity
  have hzy : z < y := by dsimp [z]; linarith
  have hzle : R z ≤ L := by
    by_contra hnle
    have hLz : L < R z := lt_of_not_ge hnle
    let m := (L + R z) / 2
    have hLm : L < m := by dsimp [m]; linarith
    have hmz : m < R z := by dsimp [m]; linarith
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), R t < m := hzero.eventually_lt_const hLm
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < z :=
      (eventually_lt_nhds hz).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨hRt, htz⟩, htpos⟩ := (hnear.and hsmall).and self_mem_nhdsWithin |>.exists
    have hdec := hanti (mem_Ioi.mpr htpos) (mem_Ioi.mpr hz) htz
    linarith
  have hdec := hanti (mem_Ioi.mpr hz) (mem_Ioi.mpr hy) hzy
  exact lt_of_lt_of_le hdec hzle
theorem strictAnti_level_one_signs {R : ℝ → ℝ} {w : ℝ}
    (hanti : StrictAntiOn R (Ioi 0)) (hw : 0 < w) (hroot : R w = 1) :
    ∀ y, 0 < y → (R y < 1 ↔ w < y) ∧ (1 < R y ↔ y < w) := by
  intro y hy
  constructor
  · constructor
    · intro hRy
      by_contra hnot
      have hyw : y ≤ w := le_of_not_gt hnot
      rcases lt_or_eq_of_le hyw with hlt | heq
      · have hdec := hanti (mem_Ioi.mpr hy) (mem_Ioi.mpr hw) hlt
        rw [hroot] at hdec
        linarith
      · rw [heq, hroot] at hRy
        linarith
    · intro hwy
      have hdec := hanti (mem_Ioi.mpr hw) (mem_Ioi.mpr hy) hwy
      rw [hroot] at hdec
      exact hdec
  · constructor
    · intro hRy
      by_contra hnot
      have hwy : w ≤ y := le_of_not_gt hnot
      rcases lt_or_eq_of_le hwy with hlt | heq
      · have hdec := hanti (mem_Ioi.mpr hw) (mem_Ioi.mpr hy) hlt
        rw [hroot] at hdec
        linarith
      · rw [← heq, hroot] at hRy
        linarith
    · intro hyw
      have hdec := hanti (mem_Ioi.mpr hy) (mem_Ioi.mpr hw) hyw
      rw [hroot] at hdec
      exact hdec
end Krzyz.Height
namespace Krzyz.Phase
variable {n N : ℕ} {f : ℂ → ℂ}
public def verticalRatio (a : Atoms N f) (n : ℕ) (x y : ℝ) : ℝ :=
  (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y
private lemma cayley_re_graph (w : ℂ) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_re]
  simp only [one_re, one_im, sub_re, add_re, sub_im, add_im, normSq_apply]
  ring
private lemma term_re_real_axis {n : ℕ} {v : ℂ} (hv : ‖v‖ = 1) (x : ℝ) :
    (term n v (x : ℂ)).re = 0 := by
  rw [term, herglotz, cayley_re_graph]
  have hw : ‖v * lift n (x : ℂ)‖ = 1 := by
    rw [norm_mul, hv, lift_norm]
    simp
  rw [hw]
  norm_num
theorem Y_im_real_axis_eq_zero {n N : ℕ} {f : ℂ → ℂ}
    (a : Atoms N f) (x : ℝ) : (Y a n (x : ℂ)).im = 0 := by
  rw [Y, I_mul_im, re_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Complex.mul_re]
  simp only [ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [term_re_real_axis (a.unit j) x]
  simp
private lemma q_im_eq_height_mul_ratio {n N : ℕ} {f : ℂ → ℂ}
    (a : Atoms N f) (x y : ℝ) (hy : 0 < y) :
    (Q a n ((x : ℂ) + (y : ℂ) * I)).im =
      y * (1 - verticalRatio a n x y) := by
  have hY : (Y a n ((x : ℂ) + (y : ℂ) * I)).im =
      y * ((Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) := by
    field_simp [ne_of_gt hy]
  rw [Q]
  simp only [sub_im, ofReal_im, add_im, mul_im, ofReal_re, I_re, I_im,
    zero_mul, mul_one]
  rw [hY]
  simp [verticalRatio]
  ring
private lemma slope_term_re_of_unit {r : ℂ} (hr : ‖r‖ = 1) (hreg : r ≠ 1) :
    (-2 * r / (1 - r) ^ 2).re = 1 / (1 - r.re) := by
  have hnorm : r.re ^ 2 + r.im ^ 2 = 1 := by
    have hs := Complex.normSq_eq_norm_sq r
    rw [hr] at hs
    have hs' : r.re * r.re + r.im * r.im = 1 := by simpa [Complex.normSq_apply] using hs
    nlinarith [hs']
  have hidentity : (1 - r) ^ 2 = -2 * r * (1 - r.re) := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, one_re, one_im, ofReal_re, ofReal_im]
      nlinarith [hnorm]
    · simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, one_re, one_im, ofReal_re, ofReal_im]
      nlinarith [hnorm]
  have hc : 1 - r.re ≠ 0 := by
    intro hh
    have him : r.im = 0 := by nlinarith [hnorm]
    have hre : r.re = 1 := by linarith
    apply hreg
    apply Complex.ext <;> simp [hre, him]
  have hd : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hreg))
  have hval : -2 * r / (1 - r) ^ 2 = (1 / (1 - r.re) : ℂ) := by
    rw [hidentity]
    have hr0 : r ≠ 0 := by intro h; simp [h] at hr
    have hcC : (1 - (r.re : ℂ)) ≠ 0 := by exact_mod_cast hc
    field_simp [hr0, hcC]
  have hrhs : (1 / (1 - (r.re : ℂ)) : ℂ) = ((1 / (1 - r.re) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hRe := congrArg Complex.re hval
  rw [hrhs, Complex.ofReal_re] at hRe
  exact hRe
private lemma re_lt_one_of_unit_ne_one {r : ℂ} (hr : ‖r‖ = 1) (h : r ≠ 1) : r.re < 1 := by
  have habs := Complex.abs_re_le_norm r
  rw [hr] at habs
  have hre : r.re ≤ 1 := (abs_le.mp habs).2
  by_contra hnlt
  have hre' : r.re = 1 := le_antisymm hre (le_of_not_gt hnlt)
  have hnorm : r.re ^ 2 + r.im ^ 2 = 1 := by
    have hs := Complex.normSq_eq_norm_sq r
    rw [hr] at hs
    have hs' : r.re * r.re + r.im * r.im = 1 := by simpa [Complex.normSq_apply] using hs
    nlinarith [hs']
  have him : r.im = 0 := by rw [hre'] at hnorm; nlinarith [hnorm]
  apply h
  apply Complex.ext <;> simp [hre', him]
theorem vertical_boundary_ratio_eq_slope {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x : ℝ) (hreg : RegularAt a n (x : ℂ)) :
    (∑ j : Fin N, a.mass j *
      (1 / ((n : ℝ) * (1 - (a.node j * lift n (x : ℂ)).re)))) =
      1 + (slope a n (lift n (x : ℂ))).re / n := by
  have hunit (j : Fin N) : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
    rw [norm_mul, a.unit, lift_norm]
    simp
  have hc (j : Fin N) : (a.node j * lift n (x : ℂ)).re < 1 :=
    re_lt_one_of_unit_ne_one (hunit j) (hreg j)
  have hslope : (slope a n (lift n (x : ℂ))).re =
      (∑ j : Fin N, a.mass j *
        (1 / (1 - (a.node j * lift n (x : ℂ)).re))) - n := by
    unfold slope
    rw [sub_re, re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [slope_term_re_of_unit (hunit j) (hreg j)]
  have hcomm (j : Fin N) :
      (a.node j * lift n (x : ℂ)).re = (lift n (x : ℂ) * a.node j).re := by
    rw [Complex.mul_re, Complex.mul_re]
    ring
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  calc
    _ = (∑ j : Fin N, a.mass j *
        (1 / (1 - (a.node j * lift n (x : ℂ)).re))) / n := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have hden : 1 - (a.node j * lift n (x : ℂ)).re ≠ 0 :=
        ne_of_gt (by linarith [hc j])
      field_simp [hn0, hden]
    _ = 1 + (slope a n (lift n (x : ℂ))).re / n := by
      rw [hslope]
      simp_rw [hcomm]
      field_simp [hn0]
      ring
theorem vertical_ratio_tendsto_boundary_of_regular {n N : ℕ} {f : ℂ → ℂ}
    (hn : 1 ≤ n) (a : Atoms N f) (x : ℝ) (hreg : RegularAt a n (x : ℂ)) :
    Tendsto (verticalRatio a n x) (𝓝[>] (0 : ℝ))
      (𝓝 (1 + (slope a n (lift n (x : ℂ))).re / n)) := by
  have hc (j : Fin N) : (a.node j * lift n (x : ℂ)).re < 1 := by
    have hunit : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    exact re_lt_one_of_unit_ne_one hunit (hreg j)
  have h := vertical_ratio_tendsto_boundary hn a x hc
  rw [vertical_boundary_ratio_eq_slope hn a x hreg] at h
  change Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y)
    (𝓝[>] (0 : ℝ)) _
  exact h
theorem vertical_ratio_tendsto_atTop_of_pole {n N : ℕ} {f : ℂ → ℂ}
    (hn : 1 ≤ n) (a : Atoms N f) (x : ℝ)
    (hpole : ¬ RegularAt a n (x : ℂ)) :
    Tendsto (verticalRatio a n x) (𝓝[>] (0 : ℝ)) atTop := by
  obtain ⟨j, hj⟩ : ∃ j : Fin N, a.node j * lift n (x : ℂ) = 1 := by
    by_contra h
    apply hpole
    intro k
    exact fun hk => h ⟨k, hk⟩
  have hnorm (k : Fin N) : ‖a.node k * lift n (x : ℂ)‖ = 1 := by
    rw [norm_mul, a.unit, lift_norm]
    simp
  have hc_le (k : Fin N) : -1 ≤ (a.node k * lift n (x : ℂ)).re ∧
      (a.node k * lift n (x : ℂ)).re ≤ 1 := by
    have habs := Complex.abs_re_le_norm (a.node k * lift n (x : ℂ))
    rw [hnorm k] at habs
    exact abs_le.mp habs
  have hnReal : (0 : ℝ) < n := by positivity
  have hjmass : 0 < a.mass j := a.positive j
  have hterm : Tendsto (fun y : ℝ => a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y 1)
      (𝓝[>] (0 : ℝ)) atTop :=
    Tendsto.const_mul_atTop hjmass (scaledKernel_tendsto_atTop_nhdsGT_zero hnReal)
  have hlower : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
      a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y 1 ≤
        Krzyz.Height.weightedRatio Finset.univ a.mass
          (fun k => (a.node k * lift n (x : ℂ)).re) (n : ℝ) y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hypos : 0 < y := Set.mem_Ioi.mp hy
    have hcj : (a.node j * lift n (x : ℂ)).re = 1 := by rw [hj]; simp
    have hnonneg (k : Fin N) : 0 ≤ a.mass k *
        Krzyz.Height.scaledKernel (n : ℝ) y ((a.node k * lift n (x : ℂ)).re) := by
      rw [Krzyz.Height.scaledKernel_eq hnReal]
      have hb : 0 < y / n := div_pos hypos hnReal
      have hden : 0 < y * (Real.cosh (y / n) - (a.node k * lift n (x : ℂ)).re) :=
        mul_pos hypos (by linarith [(Real.one_lt_cosh).2 hb.ne', (hc_le k).2])
      exact mul_nonneg (a.positive k).le (div_nonneg (Real.sinh_nonneg_iff.mpr hb.le) hden.le)
    unfold Krzyz.Height.weightedRatio
    rw [← hcj]
    exact Finset.single_le_sum (fun k hk => hnonneg k) (Finset.mem_univ j)
  have hwt : Tendsto (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun k => (a.node k * lift n (x : ℂ)).re) (n : ℝ) y) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) hlower hterm
  have heq : (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun k => (a.node k * lift n (x : ℂ)).re) (n : ℝ) y) =ᶠ[𝓝[>] (0 : ℝ)]
      (verticalRatio a n x) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (vertical_ratio_eq_weighted hn a x y (Set.mem_Ioi.mp hy)).symm
  exact hwt.congr' heq
theorem existsUnique_vertical_crossing (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x L : ℝ)
    (hzero : Tendsto (verticalRatio a n x) (𝓝[>] (0 : ℝ)) (𝓝 L)) (hL : 1 < L) :
    ∃! y : ℝ, 0 < y ∧ (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hc : ∀ j : Fin N, c j ≤ 1 := by
    intro j
    have hnorm : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hnorm)).2
  have hcont : ∀ y, 0 < y → ContinuousAt (verticalRatio a n x) y := by
    intro y hy
    have hW := (Krzyz.Height.weightedRatio_hasDerivAt (s := Finset.univ)
      (weight := a.mass) (c := c) (n := (n : ℝ)) (y := y) (by positivity) hy
      (fun j hj => hc j)).continuousAt
    have heq : (fun t : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c (n : ℝ) t) =ᶠ[𝓝 y]
        (verticalRatio a n x) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      simpa [verticalRatio, c] using (vertical_ratio_eq_weighted hn a x t ht).symm
    exact hW.congr heq
  have hanti : StrictAntiOn (verticalRatio a n x) (Ioi 0) := by
    change StrictAntiOn (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
    exact vertical_ratio_strictAntiOn hn hN a x
  have hinf : Tendsto (verticalRatio a n x) atTop (𝓝 0) := by
    change Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) atTop (𝓝 0)
    exact vertical_ratio_tendsto_zero_atTop hn a x
  obtain ⟨y, ⟨hy, hratio⟩, hunique⟩ :=
    Krzyz.Height.existsUnique_positive_level_one_of_limit hcont hanti hzero hL hinf
  have hcross : (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
    have hratio' : (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y = 1 := by
      simpa [verticalRatio] using hratio
    have hY : (Y a n ((x : ℂ) + (y : ℂ) * I)).im = y := by
      simpa using (div_eq_iff (ne_of_gt hy)).mp hratio'
    simp [Q, hY]
  refine ⟨y, ⟨hy, hcross⟩, ?_⟩
  intro z hz
  have hz' : verticalRatio a n x z = 1 := by
    dsimp [verticalRatio]
    have hY : (Y a n ((x : ℂ) + (z : ℂ) * I)).im = z := by
      have hqim := hz.2
      change ((x : ℂ) + (z : ℂ) * I).im -
        (Y a n ((x : ℂ) + (z : ℂ) * I)).im = 0 at hqim
      simp at hqim
      linarith
    rw [hY]
    exact div_self (ne_of_gt hz.1)
  exact hunique z ⟨hz.1, hz'⟩
theorem existsUnique_vertical_crossing_of_regular_slope_pos (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) (hreg : RegularAt a n (x : ℂ))
    (hslope : 0 < (slope a n (lift n (x : ℂ))).re) :
    ∃! y : ℝ, 0 < y ∧ (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
  have hzero := vertical_ratio_tendsto_boundary_of_regular hn a x hreg
  have hnReal : 0 < (n : ℝ) := by positivity
  have hL : 1 < 1 + (slope a n (lift n (x : ℂ))).re / n := by
    have := div_pos hslope hnReal
    linarith
  exact existsUnique_vertical_crossing hn hN a x _ hzero hL
theorem existsUnique_vertical_crossing_of_pole (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) (hpole : ¬ RegularAt a n (x : ℂ)) :
    ∃! y : ℝ, 0 < y ∧ (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
  have htop := vertical_ratio_tendsto_atTop_of_pole hn a x hpole
  have hnear : ∀ᶠ y in 𝓝[>] (0 : ℝ), 1 < verticalRatio a n x y := by
    filter_upwards [htop.eventually_ge_atTop 2] with y hy
    linarith
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hc : ∀ j : Fin N, c j ≤ 1 := by
    intro j
    have hnorm : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hnorm)).2
  have hcont : ∀ y, 0 < y → ContinuousAt (verticalRatio a n x) y := by
    intro y hy
    have hW := (Krzyz.Height.weightedRatio_hasDerivAt (s := Finset.univ)
      (weight := a.mass) (c := c) (n := (n : ℝ)) (y := y) (by positivity) hy
      (fun j hj => hc j)).continuousAt
    have heq : (fun t : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c (n : ℝ) t) =ᶠ[𝓝 y]
        (verticalRatio a n x) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      simpa [verticalRatio, c] using (vertical_ratio_eq_weighted hn a x t ht).symm
    exact hW.congr heq
  have hanti : StrictAntiOn (verticalRatio a n x) (Ioi 0) := by
    change StrictAntiOn (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
    exact vertical_ratio_strictAntiOn hn hN a x
  obtain ⟨y, ⟨hy, hratio⟩, hunique⟩ :=
    Krzyz.Height.existsUnique_positive_level_one hcont hanti hnear
      (vertical_ratio_tendsto_zero_atTop hn a x)
  have hcross : (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
    have hratio' : (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y = 1 := by
      simpa [verticalRatio] using hratio
    have hY : (Y a n ((x : ℂ) + (y : ℂ) * I)).im = y := by
      simpa using (div_eq_iff (ne_of_gt hy)).mp hratio'
    simp [Q, hY]
  refine ⟨y, ⟨hy, hcross⟩, ?_⟩
  intro z hz
  have hz' : verticalRatio a n x z = 1 := by
    dsimp [verticalRatio]
    have hY : (Y a n ((x : ℂ) + (z : ℂ) * I)).im = z := by
      have hqim := hz.2
      change ((x : ℂ) + (z : ℂ) * I).im -
        (Y a n ((x : ℂ) + (z : ℂ) * I)).im = 0 at hqim
      simp at hqim
      linarith
    rw [hY]
    exact div_self (ne_of_gt hz.1)
  exact hunique z ⟨hz.1, hz'⟩
public noncomputable def verticalHeight (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) : ℝ := by
  classical
  exact if hpole : ¬ RegularAt a n (x : ℂ) then
    Classical.choose (existsUnique_vertical_crossing_of_pole hn hN a x hpole).exists
  else if hslope : 0 < (slope a n (lift n (x : ℂ))).re then
    Classical.choose
      (existsUnique_vertical_crossing_of_regular_slope_pos hn hN a x (Classical.not_not.mp hpole) hslope).exists
  else 0
theorem verticalHeight_pos_iff (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    0 < verticalHeight hn hN a x ↔
      ¬ RegularAt a n (x : ℂ) ∨ 0 < (slope a n (lift n (x : ℂ))).re := by
  classical
  by_cases hpole : ¬ RegularAt a n (x : ℂ)
  · have hpos := (Classical.choose_spec
      (existsUnique_vertical_crossing_of_pole hn hN a x hpole).exists).1
    simp [verticalHeight, hpole, hpos]
  · by_cases hslope : 0 < (slope a n (lift n (x : ℂ))).re
    · have hreg : RegularAt a n (x : ℂ) := Classical.not_not.mp hpole
      have hpos := (Classical.choose_spec
        (existsUnique_vertical_crossing_of_regular_slope_pos hn hN a x hreg hslope).exists).1
      simp [verticalHeight, hpole, hslope, hpos]
    · simp [verticalHeight, hpole, hslope]
theorem verticalHeight_nonneg (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) : 0 ≤ verticalHeight hn hN a x := by
  classical
  by_cases hpole : ¬ RegularAt a n (x : ℂ)
  · exact le_of_lt ((verticalHeight_pos_iff hn hN a x).2 (Or.inl hpole))
  · by_cases hslope : 0 < (slope a n (lift n (x : ℂ))).re
    · exact le_of_lt ((verticalHeight_pos_iff hn hN a x).2 (Or.inr hslope))
    · simp [verticalHeight, hpole, hslope]
theorem verticalHeight_crosses (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    (Q a n ((x : ℂ) + (verticalHeight hn hN a x : ℂ) * I)).im = 0 := by
  classical
  by_cases hpole : ¬ RegularAt a n (x : ℂ)
  · simpa [verticalHeight, hpole] using
      (Classical.choose_spec (existsUnique_vertical_crossing_of_pole hn hN a x hpole).exists).2
  · have hreg : RegularAt a n (x : ℂ) := Classical.not_not.mp hpole
    by_cases hslope : 0 < (slope a n (lift n (x : ℂ))).re
    · simpa [verticalHeight, hpole, hslope] using
        (Classical.choose_spec
          (existsUnique_vertical_crossing_of_regular_slope_pos hn hN a x hreg hslope).exists).2
    · have hw : verticalHeight hn hN a x = 0 := by simp [verticalHeight, hpole, hslope]
      rw [hw]
      simpa [Q] using Y_im_real_axis_eq_zero a x
theorem verticalHeight_signs (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) {z : ℂ} (hz : 0 < z.im) :
    (0 < (Q a n z).im ↔ verticalHeight hn hN a z.re < z.im) ∧
    ((Q a n z).im < 0 ↔ z.im < verticalHeight hn hN a z.re) := by
  rw [← Complex.re_add_im z]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, add_zero, zero_add, sub_zero]
  by_cases hpos : 0 < verticalHeight hn hN a z.re
  · have hw := hpos
    have hcross := verticalHeight_crosses hn hN a z.re
    have hroot : verticalRatio a n z.re (verticalHeight hn hN a z.re) = 1 := by
      have hq := q_im_eq_height_mul_ratio (n := n) a z.re
        (verticalHeight hn hN a z.re) hw
      rw [hcross] at hq
      have hfac := (mul_eq_zero.mp hq.symm).resolve_left (ne_of_gt hw)
      linarith
    have hanti : StrictAntiOn (verticalRatio a n z.re) (Ioi 0) := by
      change StrictAntiOn (fun y : ℝ => (Y a n ((z.re : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
      exact vertical_ratio_strictAntiOn hn hN a z.re
    have hside := Krzyz.Height.strictAnti_level_one_signs hanti hw hroot z.im hz
    rw [q_im_eq_height_mul_ratio (n := n) a z.re z.im hz]
    have hpositive : 0 < z.im * (1 - verticalRatio a n z.re z.im) ↔
        verticalRatio a n z.re z.im < 1 := by
      rw [mul_pos_iff_of_pos_left hz, sub_pos]
    have hnegative : z.im * (1 - verticalRatio a n z.re z.im) < 0 ↔
        1 < verticalRatio a n z.re z.im := by
      constructor
      · intro hneg
        have hfactor : 1 - verticalRatio a n z.re z.im < 0 := by
          by_contra hnot
          exact (not_lt_of_ge (mul_nonneg hz.le (le_of_not_gt hnot))) hneg
        linarith
      · intro hratio
        exact mul_neg_of_pos_of_neg hz (by linarith)
    exact ⟨hpositive.trans hside.1, hnegative.trans hside.2⟩
  · have hw : verticalHeight hn hN a z.re = 0 := by
      apply le_antisymm (le_of_not_gt hpos)
      exact verticalHeight_nonneg hn hN a z.re
    have hreg : RegularAt a n (z.re : ℂ) := by
      by_contra hpole
      have := (verticalHeight_pos_iff hn hN a z.re).2 (Or.inl hpole)
      exact hpos this
    have hslope : ¬ 0 < (slope a n (lift n (z.re : ℂ))).re := by
      intro hs
      have := (verticalHeight_pos_iff hn hN a z.re).2 (Or.inr hs)
      exact hpos this
    have hlim := vertical_ratio_tendsto_boundary_of_regular hn a z.re hreg
    have hlimle : 1 + (slope a n (lift n (z.re : ℂ))).re / n ≤ 1 := by
      have hnR : 0 < (n : ℝ) := by positivity
      have hs : (slope a n (lift n (z.re : ℂ))).re ≤ 0 := le_of_not_gt hslope
      have hd : (slope a n (lift n (z.re : ℂ))).re / n ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hs hnR.le
      linarith
    have hanti : StrictAntiOn (verticalRatio a n z.re) (Ioi 0) := by
      change StrictAntiOn (fun y : ℝ => (Y a n ((z.re : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
      exact vertical_ratio_strictAntiOn hn hN a z.re
    have hratio : verticalRatio a n z.re z.im < 1 :=
      (Krzyz.Height.strictAnti_lt_of_nhdsGT_limit hanti hlim hz).trans_le hlimle
    rw [q_im_eq_height_mul_ratio a z.re z.im hz]
    have hqpos : 0 < z.im * (1 - verticalRatio a n z.re z.im) :=
      mul_pos hz (sub_pos.mpr hratio)
    constructor
    · constructor
      · intro _
        simpa [hw] using hz
      · intro _
        exact hqpos
    · constructor
      · intro hneg
        exact False.elim ((not_lt_of_ge hqpos.le) hneg)
      · intro hlt
        have hlt' : z.im < 0 := by simpa [hw] using hlt
        exact False.elim ((not_lt_of_ge hz.le) hlt')
theorem verticalHeight_continuousAt (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) : ContinuousAt (verticalHeight hn hN a) x := by
  apply Metric.continuousAt_iff'.2
  intro ε hε
  have hQcont (y : ℝ) (hy : 0 < y) :
      ContinuousAt (fun t : ℝ => (Q a n ((t : ℂ) + (y : ℂ) * I)).im) x := by
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hz : 0 < z.im := by dsimp [z]; simp [hy]
    have hreg := regular_nonreal a hn (ne_of_gt hz)
    have hcurve : ContinuousAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) x := by
      exact continuous_ofReal.continuousAt.add continuousAt_const
    have hq : ContinuousAt (Q a n) ((x : ℂ) + (y : ℂ) * I) :=
      (analytic_Q a hreg).continuousAt
    have hImQ : ContinuousAt (fun w : ℂ => (Q a n w).im)
        ((x : ℂ) + (y : ℂ) * I) :=
      Complex.continuous_im.continuousAt.comp hq
    have hfinal : ContinuousAt
        (fun t : ℝ => (fun w : ℂ => (Q a n w).im) ((t : ℂ) + (y : ℂ) * I)) x := by
      exact ContinuousAt.comp' (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * I)
        (x := x) hImQ hcurve
    simpa only [Function.comp_def] using hfinal
  by_cases hw : 0 < verticalHeight hn hN a x
  · let δ := min (ε / 2) (verticalHeight hn hN a x / 2)
    let lo := verticalHeight hn hN a x - δ
    let hi := verticalHeight hn hN a x + ε / 2
    have hδpos : 0 < δ := by
      dsimp [δ]
      exact lt_min (by positivity) (by positivity)
    have hδeps : δ < ε := by
      have hδle : δ ≤ ε / 2 := min_le_left _ _
      dsimp [δ]
      linarith
    have hδheight : δ < verticalHeight hn hN a x := by
      have hδle : δ ≤ verticalHeight hn hN a x / 2 := min_le_right _ _
      dsimp [δ]
      linarith
    have hlo : 0 < lo := by dsimp [lo]; linarith
    have hlo_lt : lo < verticalHeight hn hN a x := by dsimp [lo]; linarith
    have hlo_eps : verticalHeight hn hN a x - ε < lo := by
      dsimp [lo]
      linarith
    have hhi : verticalHeight hn hN a x < hi := by dsimp [hi]; linarith
    have hhi_eps : hi < verticalHeight hn hN a x + ε := by dsimp [hi]; linarith
    have hhiPos : 0 < hi := by dsimp [hi]; linarith
    have hloIm : 0 < ((x : ℂ) + (lo : ℂ) * I).im := by simp [hlo]
    have hhiIm : 0 < ((x : ℂ) + (hi : ℂ) * I).im := by
      simpa using hhiPos
    have hnegBase : (Q a n ((x : ℂ) + (lo : ℂ) * I)).im < 0 := by
      have hparts : ((x : ℂ) + (lo : ℂ) * I).re = x ∧
          ((x : ℂ) + (lo : ℂ) * I).im = lo := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (x : ℂ) + (lo : ℂ) * I) hloIm).2
      have hlt : ((x : ℂ) + (lo : ℂ) * I).im <
          verticalHeight hn hN a ((x : ℂ) + (lo : ℂ) * I).re := by
        rw [hparts.2, hparts.1]
        exact hlo_lt
      exact hsign.mpr hlt
    have hposBase : 0 < (Q a n ((x : ℂ) + (hi : ℂ) * I)).im := by
      have hparts : ((x : ℂ) + (hi : ℂ) * I).re = x ∧
          ((x : ℂ) + (hi : ℂ) * I).im = hi := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (x : ℂ) + (hi : ℂ) * I) hhiIm).1
      have hlt : verticalHeight hn hN a ((x : ℂ) + (hi : ℂ) * I).re <
          ((x : ℂ) + (hi : ℂ) * I).im := by
        rw [hparts.1, hparts.2]
        exact hhi
      exact hsign.mpr hlt
    have hnegNear := (hQcont lo hlo).eventually (Iio_mem_nhds hnegBase)
    have hposNear := (hQcont hi (lt_trans hw hhi)).eventually (Ioi_mem_nhds hposBase)
    filter_upwards [hnegNear, hposNear] with t htlo hthi
    have hloT : 0 < ((t : ℂ) + (lo : ℂ) * I).im := by simp [hlo]
    have hhiT : 0 < ((t : ℂ) + (hi : ℂ) * I).im := hhiIm
    have hlow : lo < verticalHeight hn hN a t := by
      have hparts : ((t : ℂ) + (lo : ℂ) * I).re = t ∧
          ((t : ℂ) + (lo : ℂ) * I).im = lo := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (t : ℂ) + (lo : ℂ) * I) hloT).2.mp htlo
      rw [hparts.1, hparts.2] at hsign
      exact hsign
    have hhigh : verticalHeight hn hN a t < hi := by
      have hparts : ((t : ℂ) + (hi : ℂ) * I).re = t ∧
          ((t : ℂ) + (hi : ℂ) * I).im = hi := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (t : ℂ) + (hi : ℂ) * I)
        hhiT).1.mp hthi
      rw [hparts.1, hparts.2] at hsign
      exact hsign
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hw0 : verticalHeight hn hN a x = 0 := by
      apply le_antisymm (le_of_not_gt hw)
      exact verticalHeight_nonneg hn hN a x
    let y := ε / 2
    have hy : 0 < y := by dsimp [y]; positivity
    have hposBase : 0 < (Q a n ((x : ℂ) + (y : ℂ) * I)).im := by
      have hxim : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
      have hparts : ((x : ℂ) + (y : ℂ) * I).re = x ∧
          ((x : ℂ) + (y : ℂ) * I).im = y := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (x : ℂ) + (y : ℂ) * I) hxim).1
      have hlt : verticalHeight hn hN a ((x : ℂ) + (y : ℂ) * I).re <
          ((x : ℂ) + (y : ℂ) * I).im := by
        rw [hparts.1, hparts.2, hw0]
        exact hy
      exact hsign.mpr hlt
    have hposNear := (hQcont y hy).eventually (Ioi_mem_nhds hposBase)
    filter_upwards [hposNear] with t ht
    have hyt : 0 < ((t : ℂ) + (y : ℂ) * I).im := by simp [hy]
    have hbound : verticalHeight hn hN a t < y := by
      have hparts : ((t : ℂ) + (y : ℂ) * I).re = t ∧
          ((t : ℂ) + (y : ℂ) * I).im = y := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (t : ℂ) + (y : ℂ) * I) hyt).1.mp ht
      rw [hparts.1, hparts.2] at hsign
      exact hsign
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [hw0]
      have hwt := verticalHeight_nonneg hn hN a t
      linarith
    · rw [hw0]
      dsimp [y] at hbound
      linarith
theorem verticalHeight_eq_of_q_im_profile (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x₁ x₂ : ℝ)
    (hprofile : ∀ y : ℝ,
      (Q a n ((x₁ : ℂ) + (y : ℂ) * I)).im =
        (Q a n ((x₂ : ℂ) + (y : ℂ) * I)).im) :
    verticalHeight hn hN a x₁ = verticalHeight hn hN a x₂ := by
  let w₁ := verticalHeight hn hN a x₁
  let w₂ := verticalHeight hn hN a x₂
  have hnonneg₁ : 0 ≤ w₁ := verticalHeight_nonneg hn hN a x₁
  have hnonneg₂ : 0 ≤ w₂ := verticalHeight_nonneg hn hN a x₂
  have hcross₁ : (Q a n ((x₁ : ℂ) + (w₁ : ℂ) * I)).im = 0 := by
    exact verticalHeight_crosses hn hN a x₁
  have hcross₂ : (Q a n ((x₂ : ℂ) + (w₂ : ℂ) * I)).im = 0 := by
    exact verticalHeight_crosses hn hN a x₂
  by_cases h₁ : 0 < w₁
  · by_cases h₂ : 0 < w₂
    · rcases lt_trichotomy w₁ w₂ with hlt | heq | hgt
      · have hsign := verticalHeight_signs hn hN a
          (z := (x₁ : ℂ) + (w₂ : ℂ) * I) (by simpa using h₂)
        have hpos := hsign.1.mpr (by simpa [w₁] using hlt)
        have hprof := hprofile w₂
        rw [hcross₂] at hprof
        linarith
      · simpa [w₁, w₂] using heq
      · have hsign := verticalHeight_signs hn hN a
          (z := (x₁ : ℂ) + (w₂ : ℂ) * I) (by simpa using h₂)
        have hneg := hsign.2.mpr (by simpa [w₁] using hgt)
        have hprof := hprofile w₂
        rw [hcross₂] at hprof
        linarith
    · have hz₂ : w₂ = 0 := le_antisymm (le_of_not_gt h₂) hnonneg₂
      have hprofile₁ := hprofile w₁
      rw [hcross₁] at hprofile₁
      have hsign := verticalHeight_signs hn hN a
        (z := (x₂ : ℂ) + (w₁ : ℂ) * I) (by simpa using h₁)
      have hpos := hsign.1.mpr (by simpa [w₂, hz₂] using h₁)
      linarith
  · have hz₁ : w₁ = 0 := le_antisymm (le_of_not_gt h₁) hnonneg₁
    by_cases h₂ : 0 < w₂
    · have hprofile₂ := hprofile w₂
      rw [hcross₂] at hprofile₂
      have hsign := verticalHeight_signs hn hN a
        (z := (x₁ : ℂ) + (w₂ : ℂ) * I) (by simpa using h₂)
      have hpos := hsign.1.mpr (by simpa [w₁, hz₁] using h₂)
      linarith
    · have hz₂ : w₂ = 0 := le_antisymm (le_of_not_gt h₂) hnonneg₂
      simp [w₁, w₂, hz₁, hz₂]
theorem verticalHeight_continuous (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) : Continuous (verticalHeight hn hN a) := by
  rw [continuous_iff_continuousAt]
  exact fun x => verticalHeight_continuousAt hn hN a x
theorem verticalHeight_regular (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    RegularAt a n ((x : ℂ) + (verticalHeight hn hN a x : ℂ) * I) := by
  have hw := verticalHeight_nonneg hn hN a x
  by_cases hpos : 0 < verticalHeight hn hN a x
  · apply regular_nonreal a hn
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, zero_mul,
      mul_one, add_zero]
    simpa using ne_of_gt hpos
  · have hw0 : verticalHeight hn hN a x = 0 := le_antisymm (le_of_not_gt hpos) hw
    have hreg : RegularAt a n (x : ℂ) := by
      by_contra hpole
      exact (not_lt_of_ge (le_of_not_gt hpos))
        ((verticalHeight_pos_iff hn hN a x).2 (Or.inl hpole))
    simpa [hw0] using hreg
theorem verticalHeight_periodic (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    verticalHeight hn hN a (x + period n) = verticalHeight hn hN a x := by
  apply verticalHeight_eq_of_q_im_profile hn hN a (x + period n) x
  intro y
  have harg : ((x + period n : ℝ) : ℂ) + (y : ℂ) * I =
      ((x : ℂ) + (y : ℂ) * I) + (period n : ℂ) := by
    push_cast
    ring
  rw [harg, periodic a hn ((x : ℂ) + (y : ℂ) * I)]
  simp
end Krzyz.Phase
end

-- === MOD 136: Krzyz.Blaschke ===
noncomputable section
open Complex Filter Topology
open scoped ComplexConjugate
namespace Krzyz.Trace
public def blaschke (s z : ℂ) : ℂ := (z - s) / (1 - star s * z)
public def blaschkeInv (s z : ℂ) : ℂ := (1 - star s * z) / (z - s)
public def blaschkeSlope (s p : ℂ) : ℂ := p * (1 - star s * s) / (1 - star s * p) ^ 2
public def blaschkeInvSlope (s p : ℂ) : ℂ := -p * (1 - star s * s) / (p - s) ^ 2
public def reParts {N : ℕ} (C : ℂ) (b u : Fin N → ℂ) : Direction N where
  c := C.re
  b := fun j => (b j).re
  u := fun j => (u j).re
public def imParts {N : ℕ} (C : ℂ) (b u : Fin N → ℂ) : Direction N where
  c := C.im
  b := fun j => (b j).im
  u := fun j => (u j).im
lemma reParts_complex (w : ℂ) : (w.re : ℂ) + I * (w.im : ℂ) = w := by
  calc
    (w.re : ℂ) + I * (w.im : ℂ) = (w.re : ℂ) + (w.im : ℂ) * I := by ring
    _ = w := Complex.re_add_im w
lemma imParts_complex (w : ℂ) : (w.re : ℂ) - I * (w.im : ℂ) = star w := by
  calc
    (w.re : ℂ) - I * (w.im : ℂ) = star ((w.re : ℂ) + I * (w.im : ℂ)) := by
      simp [Complex.conj_I]
      ring
    _ = star w := congrArg star (reParts_complex w)
lemma field_re_im_parts {N : ℕ} (v : Fin N → ℂ) (m : Fin N → ℝ)
    (C : ℂ) (b u : Fin N → ℂ) (z : ℂ) :
    field v m (reParts C b u) z + I * field v m (imParts C b u) z =
      C + ∑ j, ((m j : ℂ) * b j * U (v j) z + I * u j * herglotz (v j) z) := by
  have hsum :
      (∑ j, ((m j : ℂ) * (b j).re * U (v j) z + I * (u j).re * herglotz (v j) z)) +
        I * ∑ j, ((m j : ℂ) * (b j).im * U (v j) z + I * (u j).im * herglotz (v j) z) =
      ∑ j, (((m j : ℂ) * (b j).re * U (v j) z + I * (u j).re * herglotz (v j) z) +
        I * ((m j : ℂ) * (b j).im * U (v j) z + I * (u j).im * herglotz (v j) z)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ((C.re : ℂ) + I * (C.im : ℂ)) +
        ((∑ j, ((m j : ℂ) * (b j).re * U (v j) z + I * (u j).re * herglotz (v j) z)) +
          I * ∑ j, ((m j : ℂ) * (b j).im * U (v j) z + I * (u j).im * herglotz (v j) z)) := by
      simp only [field, reParts, imParts, mul_add, Finset.mul_sum]
      abel
    _ = C + ∑ j, ((m j : ℂ) * b j * U (v j) z + I * u j * herglotz (v j) z) := by
      rw [reParts_complex, hsum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      calc
        _ = (m j : ℂ) * ((b j).re + I * (b j).im) * U (v j) z +
            I * ((u j).re + I * (u j).im) * herglotz (v j) z := by
          ring_nf
        _ = _ := by rw [reParts_complex (b j), reParts_complex (u j)]
lemma field_re_im_parts_minus {N : ℕ} (v : Fin N → ℂ) (m : Fin N → ℝ)
    (C : ℂ) (b u : Fin N → ℂ) (z : ℂ) :
    field v m (reParts C b u) z - I * field v m (imParts C b u) z =
      star C + ∑ j, ((m j : ℂ) * star (b j) * U (v j) z +
        I * star (u j) * herglotz (v j) z) := by
  have h := field_re_im_parts v m (star C) (fun j => star (b j))
    (fun j => star (u j)) z
  have hparts :
      field v m (reParts C b u) z - I * field v m (imParts C b u) z =
        field v m (reParts (star C) (fun j => star (b j)) (fun j => star (u j))) z +
          I * field v m (imParts (star C) (fun j => star (b j)) (fun j => star (u j))) z := by
    simp [field, reParts, imParts, Complex.conj_re, Complex.conj_im,
      Finset.sum_add_distrib]
    ring
  exact hparts.trans h
lemma blaschkeSlope_conj_U {s v : ℂ} (hs : s ≠ 0) (hv : ‖v‖ = 1)
    (hden : 1 - star s * v⁻¹ ≠ 0) :
    blaschkeSlope s v⁻¹ =
      -((1 - star s * s) / (2 * star s)) * star (U v s) := by
  have hvconj : star v = v⁻¹ := (Complex.inv_eq_conj hv).symm
  have hden' : 1 - v⁻¹ * star s ≠ 0 := by simpa [mul_comm] using hden
  unfold blaschkeSlope U
  simp [hvconj]
  field_simp [hs, hden, hden']
lemma inv_of_unit_product {p v : ℂ} (hpv : p * v = 1) : p⁻¹ = v := by
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp] at hpv
    simp at hpv
  calc
    p⁻¹ = p⁻¹ * (p * v) := by rw [hpv]; simp
    _ = (p⁻¹ * p) * v := by ring
    _ = v := by simp [hp0]
lemma herglotz_inv_form {p v z : ℂ} (hpv : p * v = 1)
    (hvz : 1 - v * z ≠ 0) (hpz : p - z ≠ 0) :
    herglotz v z = (p + z) / (p - z) := by
  have hp0 : p ≠ 0 := by
    intro hp
    have : p * v = 0 := by simp [hp]
    exact absurd (hpv.symm.trans this) (by norm_num)
  have hpInv := inv_of_unit_product hpv
  have hzInv : 1 - p⁻¹ * z ≠ 0 := by simpa [hpInv] using hvz
  unfold herglotz
  rw [← hpInv]
  field_simp [hp0, hvz, hzInv, hpz]
lemma U_inv_form {p v z : ℂ} (hpv : p * v = 1)
    (_hvz : 1 - v * z ≠ 0) (hpz : p - z ≠ 0) :
    U v z = -2 * p * z / (p - z) ^ 2 := by
  have hp0 : p ≠ 0 := by
    intro hp
    have : p * v = 0 := by simp [hp]
    exact absurd (hpv.symm.trans this) (by norm_num)
  have hpInv := inv_of_unit_product hpv
  have hden : 1 - v * z = (p - z) / p := by
    field_simp [hp0]
    linear_combination -z * hpv
  have hdenInv : 1 - p⁻¹ * z = (p - z) / p := by simpa [hpInv] using hden
  unfold U
  rw [← hpInv, hdenInv]
  field_simp [hp0, hpz, _hvz]
lemma blaschke_atom_identity {s p v z : ℂ} (hp : p = v⁻¹) (hv0 : v ≠ 0)
    (hz1 : 1 - star s * z ≠ 0) (hp1 : 1 - star s * p ≠ 0)
    (hvz : 1 - v * z ≠ 0) :
    (blaschke s z - blaschke s p) * U v z - blaschkeSlope s p * herglotz v z =
      -blaschkeSlope s p * herglotz (star s) z := by
  have hz1' : 1 - z * star s ≠ 0 := by simpa [mul_comm] using hz1
  have hp1' : 1 - p * star s ≠ 0 := by simpa [mul_comm] using hp1
  have hvz' : 1 - z * v ≠ 0 := by simpa [mul_comm] using hvz
  have hpv : p * v = 1 := by rw [hp]; simp [hv0]
  have hpz : p - z ≠ 0 := by
    intro h
    apply hvz
    have hpz' : p = z := sub_eq_zero.mp h
    have this : v * p = v * z := congrArg (fun w : ℂ => v * w) hpz'
    have hvp : v * p = 1 := by simpa [mul_comm] using hpv
    rw [hvp] at this
    exact sub_eq_zero.mpr this
  rw [U_inv_form hpv hvz hpz, herglotz_inv_form hpv hvz hpz]
  unfold blaschke blaschkeSlope herglotz
  field_simp [hz1, hp1, hvz, hz1', hp1', hvz', hpz]; ring
lemma blaschkeInv_atom_identity {s p v z : ℂ} (hp : p = v⁻¹) (hv0 : v ≠ 0)
    (hs : s ≠ 0) (hzs : z - s ≠ 0) (hps : p - s ≠ 0) (hvz : 1 - v * z ≠ 0)
    (hz1 : 1 - star s * z ≠ 0) :
    (blaschkeInv s z - blaschkeInv s p) * U v z -
      blaschkeInvSlope s p * herglotz v z =
      -blaschkeInvSlope s p * herglotz s⁻¹ z := by
  have hz1' : 1 - z * star s ≠ 0 := by simpa [mul_comm] using hz1
  have hvz' : 1 - z * v ≠ 0 := by simpa [mul_comm] using hvz
  have hsz : s - z ≠ 0 := by simpa using neg_ne_zero.mpr hzs
  have hpv : p * v = 1 := by rw [hp]; simp [hv0]
  have hpz : p - z ≠ 0 := by
    intro h
    apply hvz
    have hpz' : p = z := sub_eq_zero.mp h
    have this : v * p = v * z := congrArg (fun w : ℂ => v * w) hpz'
    have hvp : v * p = 1 := by simpa [mul_comm] using hpv
    rw [hvp] at this
    exact sub_eq_zero.mpr this
  have hsInv : 1 - s⁻¹ * z ≠ 0 := by
    intro h
    apply hzs
    have hzEq : s⁻¹ * z = 1 := (sub_eq_zero.mp h).symm
    have hzEq' : z = s := by
      calc
        z = (s * s⁻¹) * z := by simp [hs]
        _ = s * (s⁻¹ * z) := by ring
        _ = s := by rw [hzEq]; simp
    exact sub_eq_zero.mpr hzEq'
  rw [U_inv_form hpv hvz hpz, herglotz_inv_form hpv hvz hpz]
  have hHs : herglotz s⁻¹ z = (s + z) / (s - z) := by
    unfold herglotz
    field_simp [hs, hsInv, hsz]
  rw [hHs]
  unfold blaschkeInv blaschkeInvSlope
  field_simp [hs, hzs, hsz, hps, hvz, hz1, hz1', hvz', hpz]; ring
lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have he : w = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖w‖ = 1 := by rw [he]; simp
  linarith
theorem pair_of_A_zero {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (v : Fin N → ℂ) (m : Fin N → ℝ) (s : ℂ)
    (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 < m j)
    (hs : ‖s‖ < 1) (hA : A n v m s = 0) :
    ∃ d e, Pair n v m d e := by
  have hnpos : 0 < n := by omega
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
  have hs0 : s ≠ 0 := by
    intro hs0
    have hzero : (0 : ℂ) - (n : ℂ) = 0 := by simpa [A, U, hs0] using hA
    have hEq : (0 : ℂ) = (n : ℂ) := sub_eq_zero.mp hzero
    exact hnC hEq.symm
  have hSumU : ∑ j, (m j : ℂ) * U (v j) s = (n : ℂ) := by
    have h' : (∑ j, (m j : ℂ) * U (v j) s) - (n : ℂ) = 0 := by
      simpa [A] using hA
    exact sub_eq_zero.mp h'
  have hSumUstar : ∑ j, (m j : ℂ) * star (U (v j) s) = (n : ℂ) := by
    have h := congrArg star hSumU
    simpa using h
  let r : ℝ := ‖s‖ / 2
  have hsNormPos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrlt : r < 1 := by dsimp [r]; linarith
  have hrltS : r < ‖s‖ := by dsimp [r]; linarith
  let c : ℂ := star s
  let D : ℂ := 1 - c * s
  let C : ℂ := (n : ℂ) * (1 + c * s) / (2 * c)
  let b : Fin N → ℂ := fun j => blaschke s ((v j)⁻¹)
  let ell : Fin N → ℂ := fun j => blaschkeSlope s ((v j)⁻¹)
  let w : Fin N → ℂ := fun j => -I * (m j : ℂ) * ell j
  let Splus : ℂ := ∑ j, (m j : ℂ) * ell j
  let bm : Fin N → ℂ := fun j => blaschkeInv s ((v j)⁻¹)
  let ellm : Fin N → ℂ := fun j => blaschkeInvSlope s ((v j)⁻¹)
  let Sminus : ℂ := ∑ j, (m j : ℂ) * ellm j
  let d : Direction N := reParts C b w
  let e : Direction N := imParts C b w
  have hc0 : c ≠ 0 := by simpa [c] using star_ne_zero.mpr hs0
  have hcNorm : ‖c‖ < 1 := by simpa [c] using hs
  have hv0 (j : Fin N) : v j ≠ 0 := norm_pos_iff.mp (by rw [hv j]; exact zero_lt_one)
  have hpUnit (j : Fin N) : ‖(v j)⁻¹‖ = 1 := by simp [hv j]
  have hdenAtom (j : Fin N) : 1 - c * (v j)⁻¹ ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    rw [norm_mul, hpUnit]
    simpa using hcNorm
  have hEll (j : Fin N) : ell j = -(D / (2 * c)) * star (U (v j) s) := by
    dsimp [ell, D, c]
    exact blaschkeSlope_conj_U hs0 (hv j) (by simpa [c] using hdenAtom j)
  have hvS (j : Fin N) : 1 - v j * s ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    rw [norm_mul, hv j, one_mul]
    exact hs
  have hPoleS (j : Fin N) : (v j)⁻¹ - s ≠ 0 := by
    intro h
    have hEq := congrArg norm (sub_eq_zero.mp h)
    rw [hpUnit j] at hEq
    linarith
  have hEllm (j : Fin N) : ellm j = (D / (2 * s)) * U (v j) s := by
    have hpv : (v j)⁻¹ * v j = 1 := by simp [hv0 j]
    have hform := U_inv_form hpv (hvS j) (by
      simpa using hPoleS j)
    dsimp [ellm, blaschkeInvSlope, D, c]
    rw [hform]
    field_simp [hs0, hPoleS j]
  have hSumPlus : Splus = -(n : ℂ) * D / (2 * c) := by
    dsimp [Splus]
    calc
      ∑ j, (m j : ℂ) * ell j =
          ∑ j, (-(D / (2 * c))) * ((m j : ℂ) * star (U (v j) s)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hEll j]
        ring
      _ = (-(D / (2 * c))) * ∑ j, (m j : ℂ) * star (U (v j) s) := by
        rw [Finset.mul_sum]
      _ = -(n : ℂ) * D / (2 * c) := by rw [hSumUstar]; ring
  have hSumMinus : Sminus = (n : ℂ) * D / (2 * s) := by
    dsimp [Sminus]
    calc
      ∑ j, (m j : ℂ) * ellm j =
          ∑ j, (D / (2 * s)) * ((m j : ℂ) * U (v j) s) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hEllm j]
        ring
      _ = (D / (2 * s)) * ∑ j, (m j : ℂ) * U (v j) s := by
        rw [Finset.mul_sum]
      _ = (n : ℂ) * D / (2 * s) := by rw [hSumU]; ring
  have hBconj (j : Fin N) : bm j = star (b j) := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpInv := inv_of_unit_product hpv
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hnum : 1 - c * p = p * (v j - c) := by
      calc
        1 - c * p = p * v j - p * c := by rw [hpv]; ring
        _ = p * (v j - c) := by ring
    have hpsv : p * (s * v j) = s := by
      calc
        p * (s * v j) = s * (p * v j) := by ring
        _ = s := by rw [hpv]; ring
    have hden : p - s = p * (1 - s * v j) := by
      calc
        p - s = p - p * (s * v j) := by rw [hpsv]
        _ = p * (1 - s * v j) := by ring
    have hden1 : 1 - s * v j ≠ 0 := by
      apply one_sub_ne_zero_of_norm_lt_one
      rw [norm_mul, hv j]
      simpa using hs
    change (1 - c * p) / (p - s) = star ((p - s) / (1 - c * p))
    simp [c, hpStar]
    have hnum' : 1 - star s * p = p * (v j - star s) := by simpa [c] using hnum
    have hcross : (1 - star s * p) * (1 - s * v j) =
        (v j - star s) * (p - s) := by
      calc
        (1 - star s * p) * (1 - s * v j) =
            p * (v j - star s) * (1 - s * v j) := by rw [hnum']
        _ = (v j - star s) * (p * (1 - s * v j)) := by ring
        _ = (v j - star s) * (p - s) := by rw [hden]
    have hps : p - s ≠ 0 := by simpa [p] using hPoleS j
    field_simp [hden1, hps]
    simpa [mul_comm] using hcross
  have hEllm_conj (j : Fin N) : ellm j = -star (ell j) := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpInv := inv_of_unit_product hpv
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hpsv : p * (s * v j) = s := by
      calc
        p * (s * v j) = s * (p * v j) := by ring
        _ = s := by rw [hpv]; ring
    have hden : p - s = p * (1 - s * v j) := by
      calc
        p - s = p - p * (s * v j) := by rw [hpsv]
        _ = p * (1 - s * v j) := by ring
    have hden1 : 1 - s * v j ≠ 0 := by
      apply one_sub_ne_zero_of_norm_lt_one
      rw [norm_mul, hv j]
      simpa using hs
    change -p * (1 - c * s) / (p - s) ^ 2 =
      -star (p * (1 - c * s) / (1 - c * p) ^ 2)
    simp [c, hpStar]
    rw [hden]
    field_simp [hp0, hden1, hs0]
    have hpdv : p * (1 - star s * s) * v j = 1 - star s * s := by
      calc
        p * (1 - star s * s) * v j = (1 - star s * s) * (p * v j) := by ring
        _ = 1 - star s * s := by rw [hpv]; ring
    simpa using (congrArg (fun x : ℂ => -x) hpdv).symm
  have hzden (z : ℂ) (hzr : ‖z‖ < r) : 1 - c * z ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    have hz1 : ‖z‖ < 1 := lt_trans hzr hrlt
    rw [norm_mul]
    nlinarith [norm_nonneg c, norm_nonneg z]
  have hvz (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) : 1 - v j * z ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    have hz1 : ‖z‖ < 1 := lt_trans hzr hrlt
    simpa [norm_mul, hv j] using hz1
  have hpz (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) : (v j)⁻¹ - z ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    rw [hpUnit j] at he
    have hz1 : ‖z‖ < 1 := lt_trans hzr hrlt
    linarith
  have hzs (z : ℂ) (hzr : ‖z‖ < r) : z - s ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    have hlt : ‖z‖ < ‖s‖ := lt_trans hzr hrltS
    linarith
  have hinvNorm (z : ℂ) (hzr : ‖z‖ < r) : ‖s⁻¹ * z‖ < 1 := by
    have hratio : ‖s⁻¹ * z‖ = ‖z‖ / ‖s‖ := by
      rw [norm_mul, norm_inv]
      simp [div_eq_mul_inv, mul_comm]
    rw [hratio]
    apply (div_lt_one hsNormPos).2
    exact lt_trans hzr hrltS
  have hsInvDen (z : ℂ) (hzr : ‖z‖ < r) : 1 - s⁻¹ * z ≠ 0 :=
    one_sub_ne_zero_of_norm_lt_one (hinvNorm z hzr)
  have hstarC : star C = (n : ℂ) * (1 + s * c) / (2 * s) := by
    dsimp [C, c]
    simp [map_div₀, map_mul, map_add, map_one, map_ofNat]
  have hremPlus (z : ℂ) (hzr : ‖z‖ < r) :
      C = -Splus * herglotz c z - (n : ℂ) * blaschke s z := by
    rw [hSumPlus]
    dsimp [C, D]
    unfold blaschke herglotz
    have hden : 1 - z * star s ≠ 0 := by
      simpa [c, mul_comm] using hzden z hzr
    have hden' : star s - star s * star s * z ≠ 0 := by
      have := mul_ne_zero (star_ne_zero.mpr hs0) hden
      convert this using 1
      ring
    have hdenComm : 1 - z * c ≠ 0 := by simpa [mul_comm] using hzden z hzr
    have hdenC : c - c * c * z ≠ 0 := by
      have := mul_ne_zero hc0 (hzden z hzr)
      convert this using 1
      ring
    field_simp [hc0, hden, hden', hdenComm, hzden z hzr, hdenC]
    ring
  have hremMinus (z : ℂ) (hzr : ‖z‖ < r) :
      star C = -Sminus * herglotz s⁻¹ z - (n : ℂ) * blaschkeInv s z := by
    rw [hSumMinus, hstarC]
    have hH : herglotz s⁻¹ z = (s + z) / (s - z) := by
      have h := herglotz_inv_form (p := s) (v := s⁻¹) (z := z)
        (by simp [hs0]) (by simpa [mul_comm] using hsInvDen z hzr)
        (by have h := hzs z hzr; simpa using neg_ne_zero.mpr h)
      exact h
    rw [hH]
    dsimp [D, c]
    unfold blaschkeInv
    have hden : 1 - star s * z ≠ 0 := by
      simpa [c, mul_comm] using hzden z hzr
    have hsz : s - z ≠ 0 := by
      have h := hzs z hzr
      simpa using neg_ne_zero.mpr h
    field_simp [hs0, hzs z hzr, hsz, hden]
    simp only [starRingEnd_apply]
    ring
  have hAtomPlus (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) :
      b j * U (v j) z + ell j * herglotz (v j) z =
        blaschke s z * U (v j) z + ell j * herglotz c z := by
    have hp := blaschke_atom_identity (s := s) (p := (v j)⁻¹) (v := v j) (z := z)
      rfl (hv0 j) (hzden z hzr) (hdenAtom j) (hvz j z hzr)
    dsimp [b, ell, c] at hp ⊢
    linear_combination -hp
  have hAtomMinus (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) :
      blaschkeInv s z * U (v j) z + ellm j * herglotz s⁻¹ z =
        bm j * U (v j) z + ellm j * herglotz (v j) z := by
    have hp := blaschkeInv_atom_identity (s := s) (p := (v j)⁻¹) (v := v j) (z := z)
      rfl (hv0 j) hs0 (hzs z hzr) (hPoleS j) (hvz j z hzr) (hzden z hzr)
    dsimp [bm, ellm]
    linear_combination hp
  have hsumPlusField (z : ℂ) (hzr : ‖z‖ < r) :
      ∑ j, ((m j : ℂ) * b j * U (v j) z + I * w j * herglotz (v j) z) =
        blaschke s z * (∑ j, (m j : ℂ) * U (v j) z) + Splus * herglotz c z := by
    calc
      ∑ j, ((m j : ℂ) * b j * U (v j) z + I * w j * herglotz (v j) z) =
          ∑ j, ((m j : ℂ) * (b j * U (v j) z + ell j * herglotz (v j) z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [w]
        ring_nf
        simp [Complex.I_sq]
      _ = ∑ j, ((m j : ℂ) * (blaschke s z * U (v j) z + ell j * herglotz c z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hAtomPlus j z hzr]
      _ = (∑ j, (m j : ℂ) * (blaschke s z * U (v j) z)) +
          ∑ j, (m j : ℂ) * (ell j * herglotz c z) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
      _ = blaschke s z * (∑ j, (m j : ℂ) * U (v j) z) + Splus * herglotz c z := by
        congr 1
        · calc
            (∑ j, (m j : ℂ) * (blaschke s z * U (v j) z)) =
                ∑ j, blaschke s z * ((m j : ℂ) * U (v j) z) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
            _ = blaschke s z * ∑ j, (m j : ℂ) * U (v j) z := by rw [← Finset.mul_sum]
        · calc
            (∑ j, (m j : ℂ) * (ell j * herglotz c z)) =
                (∑ j, (m j : ℂ) * ell j) * herglotz c z := by
                  calc
                    _ = ∑ j, ((m j : ℂ) * ell j) * herglotz c z := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      ring
                    _ = _ := by rw [← Finset.sum_mul]
            _ = Splus * herglotz c z := by rfl
  have hsumMinusField (z : ℂ) (hzr : ‖z‖ < r) :
      ∑ j, ((m j : ℂ) * star (b j) * U (v j) z + I * star (w j) * herglotz (v j) z) =
        blaschkeInv s z * (∑ j, (m j : ℂ) * U (v j) z) +
          Sminus * herglotz s⁻¹ z := by
    calc
      ∑ j, ((m j : ℂ) * star (b j) * U (v j) z + I * star (w j) * herglotz (v j) z) =
          ∑ j, ((m j : ℂ) * (bm j * U (v j) z + ellm j * herglotz (v j) z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hBconj j, hEllm_conj j]
        have hstarw : star (w j) = I * (m j : ℂ) * star (ell j) := by
          dsimp [w]
          simp [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
        have hIprod : I * (I * (m j : ℂ) * star (ell j)) =
            -((m j : ℂ) * star (ell j)) := by
          calc
            I * (I * (m j : ℂ) * star (ell j)) =
                (I * I) * ((m j : ℂ) * star (ell j)) := by ring
            _ = (-1) * ((m j : ℂ) * star (ell j)) := by
              rw [← pow_two, Complex.I_sq]
            _ = _ := by ring
        rw [hstarw, hIprod]
        ring
      _ = ∑ j, ((m j : ℂ) * (blaschkeInv s z * U (v j) z + ellm j * herglotz s⁻¹ z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← hAtomMinus j z hzr]
      _ = (∑ j, (m j : ℂ) * (blaschkeInv s z * U (v j) z)) +
          ∑ j, (m j : ℂ) * (ellm j * herglotz s⁻¹ z) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
      _ = blaschkeInv s z * (∑ j, (m j : ℂ) * U (v j) z) +
          Sminus * herglotz s⁻¹ z := by
        congr 1
        · calc
            (∑ j, (m j : ℂ) * (blaschkeInv s z * U (v j) z)) =
                ∑ j, blaschkeInv s z * ((m j : ℂ) * U (v j) z) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
            _ = blaschkeInv s z * ∑ j, (m j : ℂ) * U (v j) z := by rw [← Finset.mul_sum]
        · calc
            (∑ j, (m j : ℂ) * (ellm j * herglotz s⁻¹ z)) =
                (∑ j, (m j : ℂ) * ellm j) * herglotz s⁻¹ z := by
                  calc
                    _ = ∑ j, ((m j : ℂ) * ellm j) * herglotz s⁻¹ z := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      ring
                    _ = _ := by rw [← Finset.sum_mul]
            _ = Sminus * herglotz s⁻¹ z := by rfl
  have hfieldPlus (z : ℂ) (hzr : ‖z‖ < r) :
      field v m d z + I * field v m e z = A n v m z * blaschke s z := by
    change field v m (reParts C b w) z + I * field v m (imParts C b w) z = _
    rw [field_re_im_parts, hsumPlusField z hzr, hremPlus z hzr]
    unfold A
    ring
  have hfieldMinus (z : ℂ) (hzr : ‖z‖ < r) :
      field v m d z - I * field v m e z = A n v m z * blaschkeInv s z := by
    change field v m (reParts C b w) z - I * field v m (imParts C b w) z = _
    rw [field_re_im_parts_minus, hsumMinusField z hzr, hremMinus z hzr]
    unfold A
    ring
  let q : Fin N → ℝ := fun j =>
    (1 - ‖s‖ ^ 2) / Complex.normSq ((v j)⁻¹ - s)
  have hDreal : D = ((1 - ‖s‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [D, c]
    change 1 - star s * s = _
    have hss : star s * s = (Complex.normSq s : ℂ) := by
      have h := Complex.mul_conj (star s)
      simpa using h
    rw [hss, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hqpos (j : Fin N) : 0 < q j := by
    dsimp [q]
    apply div_pos
    · nlinarith [norm_nonneg s, hs]
    · exact Complex.normSq_pos.mpr (hPoleS j)
  have hBnorm (j : Fin N) : ‖b j‖ = 1 := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hnum : 1 - c * p = p * star (p - s) := by
      calc
        1 - c * p = p * v j - p * c := by rw [hpv]; ring
        _ = p * (v j - c) := by ring
        _ = p * star (p - s) := by simp [hpStar, c]
    have hdenNorm : ‖1 - c * p‖ = ‖p - s‖ := by
      calc
        ‖1 - c * p‖ = ‖p‖ * ‖star (p - s)‖ := by rw [hnum, norm_mul]
        _ = ‖p - s‖ := by rw [norm_star, hpUnit j]; norm_num
    have hnorm : ‖blaschke s p‖ = 1 := by
      unfold blaschke
      rw [norm_div, hdenNorm]
      exact div_self (ne_of_gt (norm_pos_iff.mpr (hPoleS j)))
    simpa [b, p] using hnorm
  have hEllQ (j : Fin N) : ell j = (q j : ℂ) * b j := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hden : 1 - c * p = p * star (p - s) := by
      calc
        1 - c * p = p * v j - p * c := by rw [hpv]; ring
        _ = p * (v j - c) := by ring
        _ = p * star (p - s) := by simp [hpStar, c]
    have hsq : (p - s) * star (p - s) = (Complex.normSq (p - s) : ℂ) :=
      Complex.mul_conj (p - s)
    have hqnorm : (q j : ℂ) * (Complex.normSq (p - s) : ℂ) = D := by
      dsimp [q, p]
      rw [hDreal]
      push_cast
      have hnzR : Complex.normSq ((v j)⁻¹ - s) ≠ 0 :=
        (Complex.normSq_pos.mpr (hPoleS j)).ne'
      have hnzC : (Complex.normSq ((v j)⁻¹ - s) : ℂ) ≠ 0 := by
        exact_mod_cast hnzR
      field_simp [hnzR, hnzC]
    have hden0 : 1 - c * p ≠ 0 := by simpa [p] using hdenAtom j
    have hdenfac : p * star (p - s) ≠ 0 := by rw [← hden]; exact hden0
    have hDidentity : 1 - star s * s = D := rfl
    have hstarD : star (p - s) ≠ 0 := star_ne_zero.mpr (hPoleS j)
    change blaschkeSlope s p = (q j : ℂ) * blaschke s p
    unfold blaschkeSlope blaschke
    rw [hDidentity]
    rw [hden]
    field_simp [hp0, hdenfac, hstarD]
    calc
      D = (q j : ℂ) * (Complex.normSq (p - s) : ℂ) := hqnorm.symm
      _ = (q j : ℂ) * ((p - s) * star (p - s)) := by rw [← hsq]
      _ = (p - s) * star (p - s) * (q j : ℂ) := by ring
  have hW (j : Fin N) : w j = -I * ((m j * q j : ℝ) : ℂ) * b j := by
    dsimp [w]
    rw [hEllQ j]
    push_cast
    ring
  have hunit (j : Fin N) : d.b j ^ 2 + e.b j ^ 2 = 1 := by
    change (b j).re ^ 2 + (b j).im ^ 2 = 1
    have hsq : Complex.normSq (b j) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hBnorm j]
      norm_num
    rw [Complex.normSq_apply] at hsq
    nlinarith [hsq]
  have htangent (j : Fin N) : d.b j * d.u j + e.b j * e.u j = 0 := by
    change (b j).re * (w j).re + (b j).im * (w j).im = 0
    rw [hW j]
    simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hWnorm (j : Fin N) : ‖w j‖ = m j * q j := by
    have hpos : 0 < m j * q j := mul_pos (hm j) (hqpos j)
    calc
      ‖w j‖ = ‖-I‖ * ‖((m j * q j : ℝ) : ℂ)‖ * ‖b j‖ := by
        rw [hW j, norm_mul, norm_mul]
      _ = m j * q j := by
        rw [norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos, hBnorm j]
        norm_num
  have hcoords (j : Fin N) : (w j).re ^ 2 + (w j).im ^ 2 = ‖w j‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hpositiveAt (j : Fin N) : 0 < d.u j ^ 2 + e.u j ^ 2 := by
    change 0 < (w j).re ^ 2 + (w j).im ^ 2
    rw [hcoords j, hWnorm j]
    nlinarith [mul_pos (hm j) (hqpos j)]
  let j₀ : Fin N := ⟨0, by omega⟩
  have hpositive : 0 < ∑ j, (d.u j ^ 2 + e.u j ^ 2) := by
    have hle : d.u j₀ ^ 2 + e.u j₀ ^ 2 ≤ ∑ j, (d.u j ^ 2 + e.u j ^ 2) :=
      Finset.single_le_sum (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ j₀)
    linarith [hpositiveAt j₀]
  have hBprod (z : ℂ) (hzr : ‖z‖ < r) :
      blaschke s z * blaschkeInv s z = 1 := by
    have hden : 1 - z * star s ≠ 0 := by
      simpa [c, mul_comm] using hzden z hzr
    unfold blaschke blaschkeInv
    field_simp [hzs z hzr, hden]
  have hsquare (z : ℂ) (hzr : ‖z‖ < r) :
      field v m d z ^ 2 + field v m e z ^ 2 = A n v m z ^ 2 := by
    calc
      field v m d z ^ 2 + field v m e z ^ 2 =
          (field v m d z + I * field v m e z) *
            (field v m d z - I * field v m e z) := by
        rw [← sq_sub_sq, mul_pow, Complex.I_sq]
        ring
      _ = (A n v m z * blaschke s z) *
          (A n v m z * blaschkeInv s z) := by
        rw [hfieldPlus z hzr, hfieldMinus z hzr]
      _ = A n v m z ^ 2 := by
        calc
          _ = A n v m z ^ 2 * (blaschke s z * blaschkeInv s z) := by ring
          _ = _ := by rw [hBprod z hzr]; ring
  refine ⟨d, e, ?_⟩
  refine { unit := hunit, tangent := htangent, positive := hpositive, square := ?_ }
  apply Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hrpos)
  intro z hz
  have hzr : ‖z‖ < r := by
    have hdist : dist z 0 < r := Metric.mem_ball.mp hz
    simpa [dist_zero_right] using hdist
  exact hsquare z hzr
end Krzyz.Trace
end

-- === MOD 137: Krzyz.Second ===
noncomputable section
namespace Krzyz.Trace
open Filter
open scoped Topology
public def realTrace (F : ℂ → ℂ) : ℝ → ℝ := fun t => (F (t : ℂ)).re
lemma trace_deriv_eventually (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) :
    deriv (realTrace F) =ᶠ[𝓝 (0 : ℝ)] realTrace (deriv F) := by
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) :=
    by
      have hc : Continuous (fun t : ℝ => (t : ℂ)) := by fun_prop
      exact hc.continuousAt.tendsto
  have hdiff := hcast.eventually hF.hasFPowerSeriesAt.eventually_differentiableAt
  filter_upwards [hdiff] with t ht
  have hd := ht.hasDerivAt.real_of_complex
  change deriv (fun x : ℝ => (F (x : ℂ)).re) t = (deriv F (t : ℂ)).re
  exact hd.deriv
lemma iteratedDeriv_two_realTrace (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) :
    iteratedDeriv 2 (realTrace F) 0 = (iteratedDeriv 2 F 0).re := by
  have hiter : iteratedDeriv 2 F 0 = deriv (deriv F) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hlhs : iteratedDeriv 2 (realTrace F) 0 =
      deriv (deriv (realTrace F)) 0 := by
    simp [iteratedDeriv_succ]
  calc
    iteratedDeriv 2 (realTrace F) 0 = deriv (deriv (realTrace F)) 0 := hlhs
    _ = deriv (realTrace (deriv F)) 0 :=
      (trace_deriv_eventually F hF).deriv_eq
    _ = (deriv (deriv F) 0).re := by
      have h := (trace_deriv_eventually (deriv F) hF.deriv).self_of_nhds
      simpa [realTrace] using h
    _ = (iteratedDeriv 2 F 0).re := (congrArg Complex.re hiter).symm
lemma iteratedDeriv_two_affine_sq (a b : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => (a + b * t) ^ 2) 0 = 2 * b ^ 2 := by
  let q : ℝ → ℝ := fun y => y ^ 2
  let p : ℝ → ℝ := fun t => a + b * t
  have hp1 : deriv p = fun _ => b := by
    funext t
    simp [p]
  have hp2 : iteratedDeriv 2 p 0 = 0 := by
    simp [iteratedDeriv_succ, hp1]
  have hq2 : iteratedDeriv 2 q (p 0) = 2 := by
    simp [q, iteratedDeriv_pow]
  have hq1 : deriv q (p 0) = 2 * p 0 := by
    simp [q]
  have hcomp := iteratedDeriv_scomp_two
    (hg := (by fun_prop : ContDiffAt ℝ 2 q (p 0)))
    (hf := (by fun_prop : ContDiffAt ℝ 2 p 0))
  simpa [q, p, Function.comp_def, hp1, hp2, hq1, hq2,
    mul_comm, mul_left_comm, mul_assoc] using hcomp
lemma iteratedDeriv_two_penalty {N : ℕ} (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) :
    iteratedDeriv 2 (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 =
      2 * δ * ∑ j : Fin N, (u j) ^ 2 := by
  let c : ℝ := 1 / (n : ℝ)
  have hsum : iteratedDeriv 2 (fun t : ℝ => ∑ j : Fin N,
      (m j + t * u j - c) ^ 2) 0 =
      ∑ j : Fin N, 2 * (u j) ^ 2 := by
    rw [iteratedDeriv_fun_sum]
    · apply Finset.sum_congr rfl
      intro j hj
      have hrewrite : (fun t : ℝ => (m j + t * u j - c) ^ 2) =
          (fun t : ℝ => ((m j - c) + u j * t) ^ 2) := by
        funext t
        congr 1
        ring
      rw [hrewrite]
      simpa using iteratedDeriv_two_affine_sq (m j - c) (u j)
    · intro j hj
      fun_prop
  have hsumC2 : ContDiffAt ℝ 2
      (fun t : ℝ => ∑ j : Fin N, (m j + t * u j - c) ^ 2) 0 := by
    fun_prop
  rw [show (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) =
        (fun t : ℝ => δ * ∑ j : Fin N, (m j + t * u j - c) ^ 2) by
          funext t; simp [c]]
  rw [iteratedDeriv_const_mul δ hsumC2, hsum, ← Finset.mul_sum]
  ring
public def objective {N : ℕ} (F : ℂ → ℂ) (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) : ℝ → ℝ :=
  fun t => -(realTrace F t) + δ * ∑ j : Fin N,
    (m j + t * u j - 1 / (n : ℝ)) ^ 2
lemma objective_contDiffAt {N : ℕ} (F : ℂ → ℂ) (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) (hF : AnalyticAt ℂ F 0) :
    ContDiffAt ℝ 2 (objective F n δ m u) 0 := by
  have htrace : ContDiffAt ℝ 2 (realTrace F) 0 :=
    hF.contDiffAt.real_of_complex
  change ContDiffAt ℝ 2 (fun t : ℝ => -(realTrace F t) +
    δ * ∑ j : Fin N, (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0
  have hpen : ContDiffAt ℝ 2 (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 := by fun_prop
  exact htrace.neg.add hpen
lemma objective_iteratedDeriv_two {N : ℕ} (F : ℂ → ℂ) (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) (hF : AnalyticAt ℂ F 0) :
    iteratedDeriv 2 (objective F n δ m u) 0 =
      -(iteratedDeriv 2 F 0).re + 2 * δ * ∑ j : Fin N, (u j) ^ 2 := by
  have htrace : ContDiffAt ℝ 2 (realTrace F) 0 :=
    hF.contDiffAt.real_of_complex
  have hpen : ContDiffAt ℝ 2 (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 := by fun_prop
  have h := iteratedDeriv_add htrace.neg hpen
  calc
    iteratedDeriv 2 (objective F n δ m u) 0 =
        iteratedDeriv 2 ((fun t : ℝ => -(realTrace F t)) +
          (fun t : ℝ => δ * ∑ j : Fin N,
            (m j + t * u j - 1 / (n : ℝ)) ^ 2)) 0 := by
          rfl
    _ = iteratedDeriv 2 (fun t : ℝ => -(realTrace F t)) 0 +
          iteratedDeriv 2 (fun t : ℝ => δ * ∑ j : Fin N,
            (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 := h
    _ = -(iteratedDeriv 2 F 0).re + 2 * δ * ∑ j : Fin N, (u j) ^ 2 := by
          rw [iteratedDeriv_fun_neg, iteratedDeriv_two_realTrace F hF,
            iteratedDeriv_two_penalty]
lemma localMax_iteratedDeriv_two_nonpos {f : ℝ → ℝ}
    (hcont : ContDiffAt ℝ 2 f 0) (hmax : IsLocalMax f 0) :
    iteratedDeriv 2 f 0 ≤ 0 := by
  by_contra hnot
  have hpos : 0 < deriv (deriv f) 0 := by
    have hnot' : ¬ deriv (deriv f) 0 ≤ 0 := by
      simpa [iteratedDeriv_succ] using hnot
    exact lt_of_not_ge hnot'
  have hmin : IsLocalMin f 0 :=
    isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hcont.continuousAt
  have heq : f =ᶠ[𝓝 (0 : ℝ)] fun _ : ℝ => f 0 := by
    filter_upwards [hmax, hmin] with t htmax htmin
    exact le_antisymm htmax htmin
  have hzero : iteratedDeriv 2 f 0 = 0 := by
    simpa [iteratedDeriv_const] using heq.iteratedDeriv_eq 2
  have hiter : iteratedDeriv 2 f 0 = deriv (deriv f) 0 := by
    simp [iteratedDeriv_succ]
  rw [hiter] at hzero
  linarith
theorem no_simultaneous_local_maxima {N : ℕ} {F G : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (hFG : iteratedDeriv 2 F 0 + iteratedDeriv 2 G 0 = 0)
    (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (m u v : Fin N → ℝ)
    (hmass : 0 < ∑ j : Fin N, ((u j) ^ 2 + (v j) ^ 2))
    (hmaxF : IsLocalMax (objective F n δ m u) 0)
    (hmaxG : IsLocalMax (objective G n δ m v) 0) : False := by
  have hcontF := objective_contDiffAt F n δ m u hF
  have hcontG := objective_contDiffAt G n δ m v hG
  have hsecondF := localMax_iteratedDeriv_two_nonpos hcontF hmaxF
  have hsecondG := localMax_iteratedDeriv_two_nonpos hcontG hmaxG
  have hFGre : (iteratedDeriv 2 F 0).re + (iteratedDeriv 2 G 0).re = 0 := by
    have h := congrArg Complex.re hFG
    simpa using h
  have hcancel : -(iteratedDeriv 2 F 0).re - (iteratedDeriv 2 G 0).re = 0 := by
    linarith
  have hmass' : 0 < (∑ j : Fin N, (u j) ^ 2) +
      ∑ j : Fin N, (v j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact hmass
  have hsum : iteratedDeriv 2 (objective F n δ m u) 0 +
      iteratedDeriv 2 (objective G n δ m v) 0 =
      2 * δ * ((∑ j : Fin N, (u j) ^ 2) +
        ∑ j : Fin N, (v j) ^ 2) := by
    rw [objective_iteratedDeriv_two F n δ m u hF,
      objective_iteratedDeriv_two G n δ m v hG]
    linarith
  have hpositive : 0 < iteratedDeriv 2 (objective F n δ m u) 0 +
      iteratedDeriv 2 (objective G n δ m v) 0 := by
    rw [hsum]
    positivity
  have hnonpos : iteratedDeriv 2 (objective F n δ m u) 0 +
      iteratedDeriv 2 (objective G n δ m v) 0 ≤ 0 :=
    add_nonpos hsecondF hsecondG
  exact (not_lt_of_ge hnonpos) hpositive
end Krzyz.Trace
end

-- === MOD 138: Krzyz.Mixed ===
noncomputable section
open Set Function
open Filter
open scoped ContDiff Topology
namespace Krzyz.Trace
public abbrev E := ℂ × ℂ
public def dir₁ : E := (1, 0)
public def dir₂ : E := (0, 1)
public def coordDeriv (v : E) (n : ℕ) (g : E → ℂ) : E → ℂ :=
  fun p => iteratedFDeriv ℂ n g p (fun _ : Fin n => v)
public def line₂ (t z : ℂ) : E := (t, z)
public def line₁ (z t : ℂ) : E := (z, t)
private def evalDir (v : E) (n : ℕ) :
    (E [×n]→L[ℂ] ℂ) →L[ℂ] ℂ :=
  ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ (fun _ => v)
public def consDir (v w : E) (n : ℕ) : Fin (n + 1) → E :=
  Fin.cons w (fun _ => v)
lemma consDir_same (v : E) (n : ℕ) :
    consDir v v n = (fun _ : Fin (n + 1) => v) := by
  funext i
  cases i using Fin.cases <;> rfl
lemma partial_analyticAt {v : E} {n : ℕ} {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) : AnalyticAt ℂ (coordDeriv v n g) p := by
  obtain ⟨s, hs, hgs⟩ := hg.exists_mem_nhds_analyticOnNhd
  have hp : p ∈ s := mem_of_mem_nhds hs
  have hder : AnalyticOnNhd ℂ (iteratedFDeriv ℂ n g) s := hgs.iteratedFDeriv n
  have heval : AnalyticOnNhd ℂ (fun q => evalDir v n (iteratedFDeriv ℂ n g q)) s :=
    (evalDir v n).comp_analyticOnNhd hder
  change AnalyticAt ℂ (fun q => iteratedFDeriv ℂ n g q (fun _ => v)) p
  simpa [evalDir] using heval p hp
lemma fderiv_coordDeriv_apply {v w : E} {n : ℕ} {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) :
    fderiv ℂ (coordDeriv v n g) p w =
      iteratedFDeriv ℂ (n + 1) g p (consDir v w n) := by
  have hIter : AnalyticAt ℂ (iteratedFDeriv ℂ n g) p := by
    obtain ⟨s, hs, hgs⟩ := hg.exists_mem_nhds_analyticOnNhd
    have hp : p ∈ s := mem_of_mem_nhds hs
    exact hgs.iteratedFDeriv n p hp
  have hcomp := fderiv_comp p (evalDir v n).differentiableAt hIter.differentiableAt
  have hfd := fderiv_iteratedFDeriv (𝕜 := ℂ) (f := g) (n := n)
  change fderiv ℂ ((evalDir v n) ∘ iteratedFDeriv ℂ n g) p w = _
  rw [hcomp, hfd]
  simp [evalDir, consDir]
lemma coordDeriv_one_eq_fderiv {v : E} {g : E → ℂ} {p : E} :
    coordDeriv v 1 g p = fderiv ℂ g p v := by
  change iteratedFDeriv ℂ 1 g p (fun _ : Fin 1 => v) = _
  rw [iteratedFDeriv_one_apply]
lemma fderiv_coordDeriv_same {v : E} {n : ℕ} {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) :
    fderiv ℂ (coordDeriv v n g) p v = coordDeriv v (n + 1) g p := by
  rw [fderiv_coordDeriv_apply (v := v) (w := v) (n := n) hg]
  rw [consDir_same]
  rfl
lemma coordDeriv_succ_eq_on {s : Set E} (_hs : IsOpen s) {v : E} {n : ℕ}
    {g : E → ℂ} (hg : AnalyticOnNhd ℂ g s) :
    Set.EqOn (coordDeriv v (n + 1) g) (coordDeriv v 1 (coordDeriv v n g)) s := by
  intro p hp
  rw [coordDeriv_one_eq_fderiv]
  exact (fderiv_coordDeriv_same (v := v) (n := n) (hg p hp)).symm
lemma coordDeriv_one_commute {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) :
    coordDeriv dir₁ 1 (coordDeriv dir₂ 1 g) p =
      coordDeriv dir₂ 1 (coordDeriv dir₁ 1 g) p := by
  have hs : IsSymmSndFDerivAt ℂ g p :=
    hg.contDiffAt.isSymmSndFDerivAt_of_omega
  have hswap := hs.iteratedFDeriv_cons (v := dir₁) (w := dir₂)
  have hleft : consDir dir₂ dir₁ 1 = ![dir₁, dir₂] := by
    funext i
    fin_cases i <;> rfl
  have hright : consDir dir₁ dir₂ 1 = ![dir₂, dir₁] := by
    funext i
    fin_cases i <;> rfl
  rw [coordDeriv_one_eq_fderiv,
    fderiv_coordDeriv_apply (v := dir₂) (w := dir₁) (n := 1) hg,
    hleft]
  rw [coordDeriv_one_eq_fderiv,
    fderiv_coordDeriv_apply (v := dir₁) (w := dir₂) (n := 1) hg,
    hright]
  exact hswap
lemma coordDeriv_one_commute_n {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (n : ℕ) :
    Set.EqOn (coordDeriv dir₁ 1 (coordDeriv dir₂ n g))
      (coordDeriv dir₂ n (coordDeriv dir₁ 1 g)) s := by
  induction n with
  | zero =>
      intro p hp
      have h0 : coordDeriv dir₂ 0 g = g := by
        funext q
        simp [coordDeriv]
      rw [h0]
      simp [coordDeriv]
  | succ n ih =>
      intro p hp
      have hGn : AnalyticAt ℂ (coordDeriv dir₂ n g) p :=
        partial_analyticAt (v := dir₂) (n := n) (hg p hp)
      have hEqStep : Set.EqOn (coordDeriv dir₂ (n + 1) g)
          (coordDeriv dir₂ 1 (coordDeriv dir₂ n g)) s := by
        intro q hq
        rw [coordDeriv_one_eq_fderiv]
        exact (fderiv_coordDeriv_same (v := dir₂) (n := n) (hg q hq)).symm
      have hEqStepAt : coordDeriv dir₂ (n + 1) g =ᶠ[𝓝 p]
          coordDeriv dir₂ 1 (coordDeriv dir₂ n g) := by
        filter_upwards [IsOpen.mem_nhds hs hp] with q hq
        exact hEqStep hq
      have hEqIHAt : coordDeriv dir₁ 1 (coordDeriv dir₂ n g) =ᶠ[𝓝 p]
          coordDeriv dir₂ n (coordDeriv dir₁ 1 g) := by
        filter_upwards [IsOpen.mem_nhds hs hp] with q hq
        exact ih hq
      have hD1 : AnalyticAt ℂ (coordDeriv dir₁ 1 g) p :=
        partial_analyticAt (v := dir₁) (n := 1) (hg p hp)
      rw [coordDeriv_one_eq_fderiv]
      rw [hEqStepAt.fderiv_eq]
      rw [← coordDeriv_one_eq_fderiv]
      rw [coordDeriv_one_commute hGn]
      rw [coordDeriv_one_eq_fderiv]
      rw [hEqIHAt.fderiv_eq]
      rw [fderiv_coordDeriv_same (v := dir₂) (n := n) hD1]
lemma coordDeriv_congr_eventuallyEq {g h : E → ℂ} {p : E}
    (heq : g =ᶠ[𝓝 p] h) (v : E) (n : ℕ) :
    coordDeriv v n g p = coordDeriv v n h p := by
  have hIter := heq.iteratedFDeriv ℂ n
  have hp := hIter.eq_of_nhds
  exact congrArg (fun T => T (fun _ : Fin n => v)) hp
lemma coordDeriv_two_commute_n {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (n : ℕ) :
    Set.EqOn (coordDeriv dir₁ 2 (coordDeriv dir₂ n g))
      (coordDeriv dir₂ n (coordDeriv dir₁ 2 g)) s := by
  have hg₂ : AnalyticOnNhd ℂ (coordDeriv dir₂ n g) s := fun p hp =>
    partial_analyticAt (v := dir₂) (n := n) (hg p hp)
  have hg₁ : AnalyticOnNhd ℂ (coordDeriv dir₁ 1 g) s := fun p hp =>
    partial_analyticAt (v := dir₁) (n := 1) (hg p hp)
  have hcomm := coordDeriv_one_commute_n hs hg n
  have hcomm₁ := coordDeriv_one_commute_n hs hg₁ n
  intro p hp
  have hcommAt : coordDeriv dir₁ 1 (coordDeriv dir₂ n g) =ᶠ[𝓝 p]
      coordDeriv dir₂ n (coordDeriv dir₁ 1 g) := by
    filter_upwards [IsOpen.mem_nhds hs hp] with q hq
    exact hcomm hq
  have hsuccL := coordDeriv_succ_eq_on hs hg₂ (n := 1) (v := dir₁)
  have hsuccLat : coordDeriv dir₁ 2 (coordDeriv dir₂ n g) p =
      coordDeriv dir₁ 1 (coordDeriv dir₁ 1 (coordDeriv dir₂ n g)) p := by
    exact hsuccL hp
  have hder : coordDeriv dir₁ 1 (coordDeriv dir₁ 1 (coordDeriv dir₂ n g)) p =
      coordDeriv dir₁ 1 (coordDeriv dir₂ n (coordDeriv dir₁ 1 g)) p := by
    rw [coordDeriv_one_eq_fderiv]
    rw [coordDeriv_one_eq_fderiv]
    have hd := congrArg (fun T : E →L[ℂ] ℂ => T dir₁) hcommAt.fderiv_eq
    exact hd
  have hsuccR := coordDeriv_succ_eq_on hs hg (n := 1) (v := dir₁)
  have hsuccRat : coordDeriv dir₁ 2 g p = coordDeriv dir₁ 1 (coordDeriv dir₁ 1 g) p :=
    hsuccR hp
  have heqInner : coordDeriv dir₁ 2 g =ᶠ[𝓝 p]
      (coordDeriv dir₁ 1 (coordDeriv dir₁ 1 g)) := by
    filter_upwards [IsOpen.mem_nhds hs hp] with q hq
    exact hsuccR hq
  have hinner := coordDeriv_congr_eventuallyEq heqInner dir₂ n
  calc
    coordDeriv dir₁ 2 (coordDeriv dir₂ n g) p =
        coordDeriv dir₁ 1 (coordDeriv dir₁ 1 (coordDeriv dir₂ n g)) p := hsuccLat
    _ = coordDeriv dir₁ 1 (coordDeriv dir₂ n (coordDeriv dir₁ 1 g)) p := hder
    _ = coordDeriv dir₂ n (coordDeriv dir₁ 1 (coordDeriv dir₁ 1 g)) p := hcomm₁ hp
    _ = coordDeriv dir₂ n (coordDeriv dir₁ 2 g) p := hinner.symm
lemma hasFDerivAt_line₂ (t z : ℂ) :
    HasFDerivAt (line₂ t) (ContinuousLinearMap.inr ℂ ℂ ℂ) z := by
  have hlin : ContinuousLinearMap.prod (0 : ℂ →L[ℂ] ℂ)
      (ContinuousLinearMap.id ℂ ℂ) = ContinuousLinearMap.inr ℂ ℂ ℂ := by
    ext <;> simp
  rw [← hlin]
  exact (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
lemma hasFDerivAt_line₁ (t z : ℂ) :
    HasFDerivAt (fun w => line₁ w t) (ContinuousLinearMap.inl ℂ ℂ ℂ) z := by
  have hlin : (ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ) =
      ContinuousLinearMap.inl ℂ ℂ ℂ := by
    ext <;> simp
  rw [← hlin]
  exact (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z)
lemma deriv_coordDeriv_line₂ {n : ℕ} {g : E → ℂ} {t z : ℂ}
    (hg : AnalyticAt ℂ g (line₂ t z)) :
    deriv (fun y => coordDeriv dir₂ n g (line₂ t y)) z =
      coordDeriv dir₂ (n + 1) g (line₂ t z) := by
  have hpart := (partial_analyticAt (v := dir₂) (n := n) hg).differentiableAt.hasFDerivAt
  have hcomp := hpart.comp z (hasFDerivAt_line₂ t z)
  change deriv (coordDeriv dir₂ n g ∘ line₂ t) z = _
  rw [hcomp.hasDerivAt.deriv]
  change fderiv ℂ (coordDeriv dir₂ n g) (line₂ t z) dir₂ = _
  rw [fderiv_coordDeriv_apply (v := dir₂) (w := dir₂) hg]
  rw [consDir_same]
  rfl
lemma deriv_coordDeriv_line₁ {n : ℕ} {g : E → ℂ} {t z : ℂ}
    (hg : AnalyticAt ℂ g (line₁ z t)) :
    deriv (fun y => coordDeriv dir₁ n g (line₁ y t)) z =
      coordDeriv dir₁ (n + 1) g (line₁ z t) := by
  have hpart := (partial_analyticAt (v := dir₁) (n := n) hg).differentiableAt.hasFDerivAt
  have hcomp := hpart.comp z (hasFDerivAt_line₁ t z)
  change deriv (coordDeriv dir₁ n g ∘ fun y => line₁ y t) z = _
  rw [hcomp.hasDerivAt.deriv]
  change fderiv ℂ (coordDeriv dir₁ n g) (line₁ z t) dir₁ = _
  rw [fderiv_coordDeriv_apply (v := dir₁) (w := dir₁) hg]
  rw [consDir_same]
  rfl
lemma iteratedDeriv_line₂_eq {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (t z : ℂ) (hz : line₂ t z ∈ s) (n : ℕ) :
    iteratedDeriv n (fun y => g (line₂ t y)) z =
      coordDeriv dir₂ n g (line₂ t z) := by
  let V : Set ℂ := (line₂ t) ⁻¹' s
  have hcont : Continuous (line₂ t) := by
    change Continuous (fun y : ℂ => (t, y))
    exact continuous_const.prodMk continuous_id
  have hV : IsOpen V := hcont.isOpen_preimage s hs
  have ih : ∀ n, ∀ y ∈ V,
      iteratedDeriv n (fun y => g (line₂ t y)) y = coordDeriv dir₂ n g (line₂ t y) := by
    intro m
    induction m with
    | zero =>
        intro y hy
        simp [coordDeriv]
    | succ m ihm =>
        intro y hy
        have hEq : Set.EqOn (iteratedDeriv m (fun y => g (line₂ t y)))
            (fun y => coordDeriv dir₂ m g (line₂ t y)) V :=
          fun x hx => ihm x hx
        have hEq' := hEq.iteratedDeriv_of_isOpen hV 1
        rw [iteratedDeriv_succ, ← iteratedDeriv_one, hEq' hy,
          iteratedDeriv_one]
        exact deriv_coordDeriv_line₂ (hg (line₂ t y) hy)
  exact ih n z hz
lemma iteratedDeriv_line₁_eq {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (z t : ℂ) (hz : line₁ z t ∈ s) (n : ℕ) :
    iteratedDeriv n (fun y => g (line₁ y t)) z =
      coordDeriv dir₁ n g (line₁ z t) := by
  let V : Set ℂ := (fun y => line₁ y t) ⁻¹' s
  have hcont : Continuous (fun y : ℂ => line₁ y t) := by
    change Continuous (fun y : ℂ => (y, t))
    exact continuous_id.prodMk continuous_const
  have hV : IsOpen V := hcont.isOpen_preimage s hs
  have ih : ∀ n, ∀ y ∈ V,
      iteratedDeriv n (fun y => g (line₁ y t)) y = coordDeriv dir₁ n g (line₁ y t) := by
    intro m
    induction m with
    | zero =>
        intro y hy
        simp [coordDeriv]
    | succ m ihm =>
        intro y hy
        have hEq : Set.EqOn (iteratedDeriv m (fun y => g (line₁ y t)))
            (fun y => coordDeriv dir₁ m g (line₁ y t)) V :=
          fun x hx => ihm x hx
        have hEq' := hEq.iteratedDeriv_of_isOpen hV 1
        rw [iteratedDeriv_succ, ← iteratedDeriv_one, hEq' hy,
          iteratedDeriv_one]
        exact deriv_coordDeriv_line₁ (hg (line₁ y t) hy)
  exact ih n z hz
theorem coeff_analyticAt_uncurry {n : ℕ} {F : ℂ → ℂ → ℂ}
    (h : AnalyticAt ℂ (Function.uncurry F) ((0, 0) : E)) :
    AnalyticAt ℂ (fun t => coeff n (F t)) 0 := by
  let U : E → ℂ := Function.uncurry F
  obtain ⟨r, hr, hU⟩ := h.exists_ball_analyticOnNhd
  let s : Set E := Metric.ball (0 : E) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hzero : (0 : E) ∈ s := Metric.mem_ball_self hr
  have hcoord : AnalyticAt ℂ (coordDeriv dir₂ n U) 0 :=
    partial_analyticAt (v := dir₂) (n := n) (g := U) (hU 0 hzero)
  have hline : AnalyticAt ℂ (fun t : ℂ => (t, (0 : ℂ))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hcomp : AnalyticAt ℂ
      (fun t => coordDeriv dir₂ n U (t, (0 : ℂ))) 0 := by
    convert (AnalyticAt.comp (g := coordDeriv dir₂ n U)
      (f := fun t : ℂ => (t, (0 : ℂ))) (x := 0) hcoord hline) using 1
    rfl
  have hfac : (n.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmodel : AnalyticAt ℂ
      (fun t => coordDeriv dir₂ n U (t, (0 : ℂ)) /
        (n.factorial : ℂ)) 0 := by
    exact hcomp.div analyticAt_const hfac
  have hEq : (fun t => coeff n (F t)) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => coordDeriv dir₂ n U (t, (0 : ℂ)) /
        (n.factorial : ℂ)) := by
    have hT : {t : ℂ | (t, (0 : ℂ)) ∈ s} ∈ 𝓝 (0 : ℂ) := by
      have hcont : Continuous (fun t : ℂ => (t, (0 : ℂ))) := by
        exact continuous_id.prodMk continuous_const
      exact hcont.continuousAt.preimage_mem_nhds (hs.mem_nhds hzero)
    filter_upwards [hT] with t ht
    have hslice := iteratedDeriv_line₂_eq hs hU t 0 (by simpa [line₂] using ht) n
    change iteratedDeriv n (fun z => F t z) 0 / (n.factorial : ℂ) = _
    simpa [coeff, U, Function.uncurry, line₂] using
      congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hslice
  exact (analyticAt_congr hEq).2 hmodel
lemma coeff_eventually_eq_partial {n : ℕ} {F : ℂ → ℂ → ℂ}
    (h : AnalyticAt ℂ (Function.uncurry F) ((0, 0) : E)) :
    (fun t => coeff n (F t)) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => coordDeriv dir₂ n (Function.uncurry F) (t, (0 : ℂ)) /
        (n.factorial : ℂ)) := by
  obtain ⟨r, hr, hU⟩ := h.exists_ball_analyticOnNhd
  let s : Set E := Metric.ball (0 : E) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hzero : (0 : E) ∈ s := Metric.mem_ball_self hr
  have hT : {t : ℂ | (t, (0 : ℂ)) ∈ s} ∈ 𝓝 (0 : ℂ) := by
    have hcont : Continuous (fun t : ℂ => (t, (0 : ℂ))) :=
      continuous_id.prodMk continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (hs.mem_nhds hzero)
  filter_upwards [hT] with t ht
  have hslice := iteratedDeriv_line₂_eq hs hU t 0 (by simpa [line₂] using ht) n
  change iteratedDeriv n (fun z => F t z) 0 / (n.factorial : ℂ) = _
  simpa [coeff, Function.uncurry, line₂] using
    congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hslice
theorem iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two
    {n : ℕ} {F : ℂ → ℂ → ℂ}
    (h : AnalyticAt ℂ (Function.uncurry F) ((0, 0) : E)) :
    iteratedDeriv 2 (fun t => coeff n (F t)) 0 =
      coeff n (fun z => iteratedDeriv 2 (fun t => F t z) 0) := by
  obtain ⟨r, hr, hU⟩ := h.exists_ball_analyticOnNhd
  let s : Set E := Metric.ball (0 : E) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hzero : (0 : E) ∈ s := Metric.mem_ball_self hr
  have hleftEvent := coeff_eventually_eq_partial (n := n) h
  have hleft := hleftEvent.iteratedDeriv_eq 2
  have hG₂ : AnalyticOnNhd ℂ (coordDeriv dir₂ n (Function.uncurry F)) s := by
    intro p hp
    exact partial_analyticAt (v := dir₂) (n := n) (hU p hp)
  have hleftSlice := iteratedDeriv_line₁_eq hs hG₂ 0 0 hzero 2
  have hleftCalc : iteratedDeriv 2 (fun t => coeff n (F t)) 0 =
      coordDeriv dir₁ 2 (coordDeriv dir₂ n (Function.uncurry F)) (0, 0) /
        (n.factorial : ℂ) := by
    rw [hleft, iteratedDeriv_div_const]
    have hs := congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hleftSlice
    simpa [line₁] using hs
  have hrightEvent :
      (fun z => iteratedDeriv 2 (fun t => F t z) 0) =ᶠ[𝓝 (0 : ℂ)]
        (fun z => coordDeriv dir₁ 2 (Function.uncurry F) ((0 : ℂ), z)) := by
    have hT : {z : ℂ | ((0 : ℂ), z) ∈ s} ∈ 𝓝 (0 : ℂ) := by
      have hcont : Continuous (fun z : ℂ => ((0 : ℂ), z)) :=
        continuous_const.prodMk continuous_id
      exact hcont.continuousAt.preimage_mem_nhds (hs.mem_nhds hzero)
    filter_upwards [hT] with z hz
    have hslice := iteratedDeriv_line₁_eq hs hU 0 z (by simpa [line₁] using hz) 2
    simpa [Function.uncurry, line₁] using hslice
  have hright := hrightEvent.iteratedDeriv_eq n
  have hG₁ : AnalyticOnNhd ℂ (coordDeriv dir₁ 2 (Function.uncurry F)) s := by
    intro p hp
    exact partial_analyticAt (v := dir₁) (n := 2) (hU p hp)
  have hrightSlice := iteratedDeriv_line₂_eq hs hG₁ 0 0 hzero n
  have hrightCalc : coeff n (fun z => iteratedDeriv 2 (fun t => F t z) 0) =
      coordDeriv dir₂ n (coordDeriv dir₁ 2 (Function.uncurry F)) (0, 0) /
        (n.factorial : ℂ) := by
    change iteratedDeriv n (fun z => iteratedDeriv 2 (fun t => F t z) 0) 0 /
      (n.factorial : ℂ) = _
    rw [hright]
    have hs := congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hrightSlice
    simpa [line₂] using hs
  have hcomm := coordDeriv_two_commute_n hs hU n hzero
  have hp : (0 : E) = ((0 : ℂ), (0 : ℂ)) := by ext <;> simp
  rw [hp] at hcomm
  have hcomm' : coordDeriv dir₁ 2 (coordDeriv dir₂ n (Function.uncurry F)) (0, 0) =
      coordDeriv dir₂ n (coordDeriv dir₁ 2 (Function.uncurry F)) (0, 0) := hcomm
  rw [hleftCalc, hrightCalc, hcomm']
end Krzyz.Trace
end

-- === MOD 139: Krzyz.SumVariations ===
noncomputable section
open Complex Filter Topology
namespace Krzyz.Trace
variable {n N : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ} {d e : Direction N}
lemma field_spin (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ) (z : ℂ) :
    field v m (spin n N) z = A n v m z := by
  simp [field, spin, A, sub_eq_add_neg, add_comm]
lemma Pair.accelerations (p : Pair n v m d e) (z : ℂ) :
    acceleration v m d z + acceleration v m e z = acceleration v m (spin n N) z := by
  unfold acceleration
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hunit : (d.b j : ℂ) ^ 2 + (e.b j : ℂ) ^ 2 = 1 := by exact_mod_cast p.unit j
  have htangent : (d.b j : ℂ) * d.u j + (e.b j : ℂ) * e.u j = 0 := by exact_mod_cast p.tangent j
  simp only [spin, ofReal_zero, ofReal_one]
  calc
    _ = 2 * (d.b j * (d.u j : ℂ) + e.b j * (e.u j : ℂ)) * U (v j) z +
        I * m j * ((d.b j : ℂ) ^ 2 + (e.b j : ℂ) ^ 2) * U (v j) z * herglotz (v j) z := by ring
    _ = _ := by rw [hunit, htangent]; ring
public def secondFn (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z : ℂ) : ℂ :=
  iteratedDeriv 2 (fun t => family ξ v m d t z) 0
lemma regular_near (v : Fin N → ℂ) : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, v j * z ≠ 1 := by
  apply eventually_all.mpr
  intro j
  exact (continuousAt_const.mul (continuousAt_id' _) : ContinuousAt
    (fun z : ℂ => v j * z) 0).eventually_ne (by simp)
theorem Pair.sum_second (p : Pair n v m d e) (ξ : ℂ) :
    (fun z => secondFn ξ v m d z + secondFn ξ v m e z) =ᶠ[𝓝 (0 : ℂ)]
      secondFn ξ v m (spin n N) := by
  filter_upwards [regular_near v, p.square] with z hz hsq
  simp only [secondFn, second_at_zero _ _ _ hz, field_spin]
  rw [← add_mul, sub_add_sub_comm, ← mul_add, p.accelerations, hsq]
end Krzyz.Trace
end

-- === MOD 140: Krzyz.CoeffTrace ===
noncomputable section
open Set Filter Topology Complex
namespace Krzyz.Trace
variable {n N : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ} {d e : Direction N}
lemma analytic_secondFn (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) :
    AnalyticAt ℂ (secondFn ξ v m d) 0 := by
  have hswap : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.2, q.1)) (0, 0) :=
    analyticAt_snd.prod analyticAt_fst
  have h : AnalyticAt ℂ (Function.uncurry (fun z t => family ξ v m d t z))
      ((0, 0) : ℂ × ℂ) :=
    AnalyticAt.comp (g := Function.uncurry (family ξ v m d)) (f := fun q : ℂ × ℂ => (q.2, q.1)) (x := (0,0)) (analytic_family ξ v m d) hswap
  have hc := coeff_analyticAt_uncurry (n := 2) h
  have he : secondFn ξ v m d = fun z => (2 : ℂ) *
      coeff 2 (fun t => family ξ v m d t z) := by
    funext z
    unfold secondFn coeff
    norm_num
    ring
  rw [he]
  exact analyticAt_const.mul hc
theorem Pair.coeff_trace (h : Pair n v m d e) (ξ : ℂ) :
    iteratedDeriv 2 (fun t => coeff n (family ξ v m d t)) 0 +
    iteratedDeriv 2 (fun t => coeff n (family ξ v m e t)) 0 = 0 := by
  have hspin : (fun t => coeff n (family ξ v m (spin n N) t)) =
      fun _ => coeff n (atomFn ξ v m) := funext (spin_coeff ξ v m n)
  have hsum : coeff n (fun z => secondFn ξ v m d z + secondFn ξ v m e z) =
      coeff n (secondFn ξ v m (spin n N)) :=
    congrArg (fun a : ℂ => a / (n.factorial : ℂ)) ((h.sum_second ξ).iteratedDeriv_eq n)
  rw [iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two (analytic_family ξ v m d),
    iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two (analytic_family ξ v m e)]
  change coeff n (secondFn ξ v m d) + coeff n (secondFn ξ v m e) = 0
  rw [← coeff_add (analytic_secondFn ξ v m d) (analytic_secondFn ξ v m e), hsum]
  unfold secondFn
  rw [← iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two (analytic_family ξ v m (spin n N)),
    hspin]
  simp [iteratedDeriv_const]
theorem no_pair_at_max {L δ : ℝ} {p : Params N} (hδ : 0 < δ)
    (hp : IsMaxOn (perturbed n δ) (domain N L) p) (hv : ∀ j, ‖p.1 j‖ = 1)
    (hm : ∀ j, 0 < p.2 j) (hL : ∑ j, p.2 j < L)
    (h : Pair n p.1 p.2 d e) : False := by
  obtain ⟨ξ, -, hmax⟩ := path_max hp hv hm hL
  exact no_simultaneous_local_maxima
    (coeff_analyticAt_uncurry (n := n) (analytic_family ξ p.1 p.2 d))
    (coeff_analyticAt_uncurry (n := n) (analytic_family ξ p.1 p.2 e))
    (h.coeff_trace ξ) n δ hδ p.2 d.u e.u h.positive (hmax d) (hmax e)
end Krzyz.Trace
end

-- === MOD 141: Krzyz.Sequence ===
noncomputable section
open Set Filter Topology
namespace Krzyz.Perturb
theorem on_compact_set {K : Type*} [TopologicalSpace K]
    [FirstCountableTopology K] {S : Set K} (hc : IsCompact S) (hne : S.Nonempty)
    {J H : K → ℝ} (hJ : Continuous J) (hH : Continuous H) :
    ∃ (x : K) (u : ℕ → K) (t : ℕ → ℝ), x ∈ S ∧ IsMaxOn J S x ∧
      (∀ y ∈ S, IsMaxOn J S y → H y ≤ H x) ∧
      Tendsto u atTop (𝓝 x) ∧
      (∀ i, u i ∈ S) ∧ (∀ i, 0 < t i) ∧
      ∀ i, IsMaxOn (fun z => J z + t i * H z) S (u i) := by
  let : CompactSpace ↥S := isCompact_iff_compactSpace.mp hc
  let : Nonempty ↥S := hne.to_subtype
  let δ (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hδ : ∀ i, 0 < δ i := fun i => by unfold δ; positivity
  obtain ⟨p, a, φ, hp, -, hlim, hy, hymax⟩ :=
    exists_lexicographic_perturbation_limit
      (fun q : S => J q.val) (fun q : S => H q.val)
      (hJ.comp continuous_subtype_val) (hH.comp continuous_subtype_val)
      δ hδ tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨a.val, fun i => (p (φ i)).val, δ ∘ φ, a.property, ?_, ?_,
    (continuous_subtype_val.tendsto a).comp hlim, fun i => (p (φ i)).property,
    fun i => hδ (φ i), ?_⟩
  · exact isMaxOn_iff.mpr fun q hq => hy (mem_univ (⟨q, hq⟩ : S))
  · intro q hq hm
    exact hymax ⟨q, hq⟩ (isMaxOn_iff.mpr (fun r _ => hm r.property))
  · exact fun i => isMaxOn_iff.mpr fun q hq => hp (φ i) (mem_univ (⟨q, hq⟩ : S))
end Krzyz.Perturb
end

-- === MOD 142: Krzyz.Select ===
noncomputable section
open Set Filter Topology Complex
namespace Krzyz.Trace
variable {N n : ℕ} {L : ℝ}
public def InteriorExclusion (n N : ℕ) : Prop :=
  ∀ {L δ : ℝ} {p : Params N}, 0 < δ → IsMaxOn (perturbed n δ) (domain N L) p →
    (∀ j, ‖p.1 j‖ = 1) → (∀ j, 0 < p.2 j) → (∑ j, p.2 j) < L →
    ∀ z : ℂ, ‖z‖ < 1 → A n p.1 p.2 z ≠ 0
theorem limit_selection (cut : Cutoff n L) (hn : 1 ≤ n) (hN : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k)
    (hexcl : InteriorExclusion n N) :
    ∃ p ∈ domain N L, IsMaxOn (gain n) (domain N L) p ∧
      (∀ q ∈ domain N L, IsMaxOn (gain n) (domain N L) q → deviation n q ≤ deviation n p) ∧
      ∀ z : ℂ, ‖z‖ < 1 → A n p.1 p.2 z ≠ 0 := by
  have hne : (domain N L).Nonempty := by
    obtain ⟨f, hf, -, ⟨a⟩⟩ := hd
    exact ⟨(a.node, a.mass), cut.mem hn hf a⟩
  obtain ⟨y, p, t, hy, hgain, hdev, hlim, hp, ht, hpmax⟩ :=
    Perturb.on_compact_set (compact_domain N L) hne (continuous_gain n N)
      (continuous_deviation n N)
  refine ⟨y, hy, hgain, hdev, ?_⟩
  obtain ⟨hi, hs⟩ := interior_of_gain_max cut hn hN hd hmin hy hgain
  have hv (j : Fin N) : Tendsto (fun k => (p k).1 j) atTop (𝓝 (y.1 j)) :=
    ((continuous_apply j).comp continuous_fst).tendsto y |>.comp hlim
  have hm (j : Fin N) : Tendsto (fun k => (p k).2 j) atTop (𝓝 (y.2 j)) :=
    ((continuous_apply j).comp continuous_snd).tendsto y |>.comp hlim
  have hmpos : ∀ᶠ k in atTop, ∀ j, 0 < (p k).2 j :=
    eventually_all.mpr fun j => (hm j).eventually (lt_mem_nhds (hi j))
  have hsum : Tendsto (fun k => ∑ j, (p k).2 j) atTop (𝓝 (∑ j, y.2 j)) :=
    tendsto_finsetSum _ fun j _ => hm j
  apply A_no_interior_zero_limit n hn (fun k => (p k).1)
    (fun k => (p k).2) y.1 y.2 (fun k => (hp k).1) hv hm
  filter_upwards [hmpos, hsum.eventually (gt_mem_nhds hs)] with k hk hlt
  exact hexcl (ht k) (hpmax k) (hp k).1 hk hlt
end Krzyz.Trace
end

-- === MOD 143: Krzyz.Optimal ===
noncomputable section
open Complex
namespace Krzyz
public structure Optimal (n N : ℕ) where
  f : ℂ → ℂ
  extremal : IsExtremal n f
  normalized : Normalized n f
  a : Atoms N f
  maximal : ∀ g, IsExtremal n g → Normalized n g →
    ∀ b : Atoms N g, b.objective n ≤ a.objective n
  circle : ∀ z, Phase.slope a n z = 0 → ‖z‖ = 1
variable {n N : ℕ}
theorem Optimal.gap (o : Optimal n N) (hn : 1 ≤ n) (hN : 1 ≤ N) {u v : ℝ}
    (hg : Phase.Gap o.a n u v) : ∃ x ∈ Set.Ioo u v, Phase.realSlope o.a n x = 0 :=
  hg.exists_slope_zero hn hN o.circle
namespace Trace
theorem exists_optimal_of_exclusion (hn : 1 ≤ n) (hN : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k)
    (hexcl : InteriorExclusion n N) : Nonempty (Optimal n N) := by
  obtain ⟨L, cut⟩ := exists_cutoff n
  obtain ⟨p, hp, hmax, hdev, hno⟩ := limit_selection cut hn hN hd hmin hexcl
  obtain ⟨he, -⟩ := extremal_of_gain_max cut hn hd hp hmax
  obtain ⟨c, hc, hf, h0⟩ := normalize_nodes hn he
  let v (j : Fin N) := p.1 j * c
  have hu (j) : ‖v j‖ = 1 := by simp only [v, norm_mul, hp.1, hc, one_mul]
  obtain ⟨hpos, hinj⟩ := support_full hN hu hp.2.1 hf h0 hmin
  let a : Atoms N (atomFn 1 v p.2) := ⟨v, hinj, hu, p.2, hpos, fun z _ => by
    simp only [atomFn, one_mul]; rfl⟩
  refine ⟨⟨_, hf, h0, a, ?_, ?_⟩⟩
  · intro g hg _ b
    exact hdev (b.node, b.mass) (cut.mem hn hg b) (max_of_representation hn hg b L)
  intro z hz
  have hz' : A n p.1 p.2 (c * z) = 0 := by
    change A n v p.2 z = 0 at hz
    simpa only [A, v, U, mul_assoc] using hz
  have h := A_zero_norm_one n p.1 p.2 hp.1 hno (c * z) hz'
  simpa [norm_mul, hc] using h
end Trace
end Krzyz
end

-- === MOD 144: Krzyz.Exclusion ===
section
namespace Krzyz
variable {n N : ℕ}
theorem Trace.interior_exclusion (hn : 1 ≤ n) (hN : 1 ≤ N) : InteriorExclusion n N := by
  intro L δ p hδ hmax hv hm hL z hz he
  obtain ⟨d, e, pair⟩ := pair_of_A_zero hn hN p.1 p.2 z hv hm hz he
  exact no_pair_at_max hδ hmax hv hm hL pair
theorem exists_optimal (hn : 1 ≤ n) (hN : 1 ≤ N) (hle : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k) :
    Nonempty (Optimal n N) :=
  Trace.exists_optimal_of_exclusion hn hle hd hmin (Trace.interior_exclusion hn hN)
end Krzyz
end

-- === MOD 145: Krzyz.SelectedGraph ===
noncomputable section
open Set Complex
namespace Krzyz
variable {N n : ℕ} {f : ℂ → ℂ}
namespace Phase
public def Graph.of_circle (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hc : ∀ z, slope a n z = 0 → ‖z‖ = 1) : Graph a n where
  hn := hn
  hN := hN
  circle := hc
  w := verticalHeight hn hN a
  cont := verticalHeight_continuous hn hN a
  per := verticalHeight_periodic hn hN a
  nonneg := verticalHeight_nonneg hn hN a
  regular := verticalHeight_regular hn hN a
  real := verticalHeight_crosses hn hN a
  sign := fun _ => verticalHeight_signs hn hN a
  active := verticalHeight_pos_iff hn hN a
end Phase
public structure PeriodData (o : Optimal n N) where
  p : Period N
  moments : p.Moments n ‖coeff n o.f‖
  comparison : p.Comparison
  patches : p.ModelPatches n
  matchArcs : ∀ hn : 1 ≤ n, N = n → p.outside = 0 →
    (∀ i, ∀ x ∈ p.pieces i, p.K i x = 0) →
    ∃ X W, Phase.IsPrimary o.a n X ∧ Phase.IsPrimary (Phase.modelAtoms hn) n W ∧
      HalfPlane.Matched (X - W) (Phase.period n)
public def PeriodData.selected {o : Optimal n N} (d : PeriodData o) : Selected n N :=
  ⟨o.f, o.extremal, o.normalized, o.a, o.maximal, d.p, d.moments,
   d.comparison, d.patches, d.matchArcs⟩
public def PeriodConstruction (n : ℕ) : Prop :=
  ∀ {N : ℕ}, N ≤ n → ∀ (o : Optimal n N) (g : Phase.Graph o.a n),
    g.Reps → Nonempty (PeriodData o)
theorem phase_of_period (hn : 1 ≤ n) (hp : PeriodConstruction n) : PhaseConstruction n := by
  intro N hN hle hd hmin
  obtain ⟨o⟩ := exists_optimal hn hN hle hd hmin
  let g := Phase.Graph.of_circle o.a hn hN o.circle
  obtain ⟨s⟩ := g.nonempty_reps
  obtain ⟨d⟩ := hp hle o g s
  exact ⟨d.selected⟩
theorem conjecture_of_period
    (attainment : ∀ n : ℕ, 2 ≤ n → Published.Attainment n)
    (representation : ∀ n : ℕ, 2 ≤ n → Published.Representation n)
    (periods : ∀ n : ℕ, 2 ≤ n → PeriodConstruction n) : Conjecture :=
  conjecture_of_phase attainment representation fun n hn =>
    phase_of_period (by omega) (periods n hn)
end Krzyz
end

-- === MOD 146: Krzyz.TightPeriod ===
noncomputable section
open Set Real
namespace Krzyz.Phase.Graph.Reps
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)
private theorem mem_model (i : Fin N) (k m : ℤ) (t : ℝ)
    (hl : s.L i = -Profile.R + (k : ℝ) * (2 * π))
    (hr : s.R i = Profile.R + (k : ℝ) * (2 * π)) :
    t - m • period n ∈ s.pieces i ↔
      t - ((k + n * m : ℤ) : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R := by
  rw [pieces, mem_Ioo, mem_Ioo, hl, hr, zsmul_eq_mul, period]
  push_cast
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
private theorem shift_of_cast {k j : ℤ} (hc : (k : ZMod n) = (j : ZMod n)) :
    ∃ m : ℤ, k + n * m = j := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k j n).mp hc
  exact ⟨m, by rw [← hm, add_sub_cancel]⟩
theorem residue_bijective (he : N = n) (k : Fin N → ℤ)
    (hl : ∀ i, s.L i = -Profile.R + (k i : ℝ) * (2 * π))
    (hr : ∀ i, s.R i = Profile.R + (k i : ℝ) * (2 * π)) :
    Function.Bijective (fun i => (k i : ZMod n)) := by
  let : NeZero n := ⟨Nat.ne_of_gt g.hn⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_fin, ZMod.card, he]⟩
  intro i j hij
  obtain ⟨m, hm⟩ := shift_of_cast (k := k i) (j := k j) (n := n) hij
  let t := (k j : ℝ) * (2 * π)
  have ht : t - (k j : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R := by
    rw [show t = (k j : ℝ) * (2 * π) from rfl, sub_self]
    exact ⟨neg_lt_zero.mpr Profile.R_pos, Profile.R_pos⟩
  have hi : t - m • period n ∈ s.pieces i := by
    rw [s.mem_model i (k i) m t (hl i) (hr i), hm]
    exact ht
  have hj : t - (0 : ℤ) • period n ∈ s.pieces j := by
    rw [s.mem_model j (k j) 0 t (hl j) (hr j), mul_zero, add_zero]
    exact ht
  exact (s.translate_unique hi hj).1
theorem same_of_matched (h : Graph Profile.atoms 1)
    (hheight : ∀ t, 0 < (h.X₀ t).im ↔
      ∃ k : ℤ, t - (k : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R)
    (he : N = n)
    (hmatch : ∀ i, ∃ k : ℤ, s.L i = -Profile.R + (k : ℝ) * (2 * π) ∧
      s.R i = Profile.R + (k : ℝ) * (2 * π)) :
    ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im := by
  choose k hl hr using hmatch
  have hsurj := (s.residue_bijective he k hl hr).2
  intro t
  rw [s.positive_iff t, hheight t]
  constructor
  · rintro ⟨i, m, hi⟩
    exact ⟨k i + n * m, (s.mem_model i (k i) m t (hl i) (hr i)).mp hi⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := hsurj (j : ZMod n)
    obtain ⟨m, hm⟩ := shift_of_cast (k := k i) (j := j) (n := n) hi
    refine ⟨i, m, (s.mem_model i (k i) m t (hl i) (hr i)).mpr ?_⟩
    rw [hm]
    exact hj
end Krzyz.Phase.Graph.Reps
end

-- === MOD 147: Krzyz.Realization ===
noncomputable section
open Set Real
namespace Krzyz
theorem period_of_test (model : Phase.Graph Profile.atoms 1) {L : ℝ → ℝ}
    (h : Average.Test (fun t => Profile.ψ model t - cos t) (Profile.ψ model) L)
    (hmean : (∫ t in (0 : ℝ)..2 * π, Profile.ψ model t - cos t) = 2 * π / exp 1)
    (n : ℕ) : PeriodConstruction n := by
  intro N _ o g s
  have hc := s.comparison h.nonneg h.lower
  have hm : ∀ i, (∀ t ∈ s.pieces i, (s.data (Profile.ψ model)).K i t = 0) →
      ∃ k : ℤ, s.L i = -Profile.R + (k : ℝ) * (2 * π) ∧
        s.R i = Profile.R + (k : ℝ) * (2 * π) :=
    fun i hi => h.tight (s.L_lt_R i) hi
  obtain ⟨patches⟩ := s.patches h.active (s.continuous_K h) hm hc
  refine ⟨⟨s.data (Profile.ψ model), s.moments o.normalized h hmean, hc, patches, ?_⟩⟩
  intro hn he _ ht
  exact g.matchArcs model (s.same_of_matched model (Profile.X₀_im_pos_iff model) he
    (fun i => hm i (ht i)))
end Krzyz
end

-- === MOD 148: Krzyz.ModelTest ===
noncomputable section
open Set MeasureTheory Real
namespace Krzyz
namespace Profile
open Phase
variable {g : Graph atoms 1} (s : g.SlitData (-(π/2)) 0 (π/2) 0) {X : ℂ → ℂ}
theorem right_tail (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t) :
    Average.RightTail (L s) := by
  intro l r x hlx hx4 hxR hRr
  let p (t : ℝ) := L s t / (t + 4)
  have h4 : ∀ t ∈ Icc R r, t + 4 ≠ 0 := by
    intro t ht
    exact ne_of_gt (by linarith [ht.1, R_pos])
  have hp : ContinuousOn p (Icc R r) :=
    (L_continuous s).continuousOn.div (by fun_prop) h4
  have hB : ∀ u ∈ Ioc R r, 0 < AbelPrefix.transform p R u :=
    fun _ hu => abel_positive s hX htX (fun _ ht => X₀_gap g ht) hu.1
  have hpos := Weighted.tailWeight_integral_pos hlx hx4 hxR hRr
    (AbelPrefix.intervalIntegrable_div_sqrt_sub hRr.le hp)
    (fun _ ht => AbelPrefix.weighted_prefix_nonneg hRr hp hB ht) (hB r ⟨hRr, le_rfl⟩)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hRr.le]
  refine lt_of_lt_of_eq hpos (intervalIntegral.integral_congr ?_)
  rw [uIcc_of_le hRr.le]
  intro t ht
  have ht4 := h4 t ht
  have htl : 0 ≤ t - l := sub_nonneg.mpr ((hlx.trans hxR).le.trans ht.1)
  simp only [p, Weighted.tailWeight, Average.W, Real.sqrt_mul htl]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp
theorem test (hX : Abel.ModelInverse X) (htail : Average.RightTail (L s)) :
    Average.Test (fun t => ψ g t - Real.cos t) (ψ g) (L s) :=
  ⟨fun _ => rfl, ψ_continuous g, ψ_even g, ψ_periodic g, ψ_nonneg g,
    ψ_pos_iff_translated_interval g, L_odd s, fun _ ht => L_zero s ht, L_increasing s,
    fun ⦃_ _ _⦄ hx => primitive s hX.primary hX.bounds hx, htail⟩
theorem mean (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t) :
    (∫ t in (0 : ℝ)..2 * π, ψ g t - Real.cos t) = 2 * π / exp 1 := by
  have he := hX.sine_mean hX.bounds
  simp_rw [htX] at he
  exact he
end Profile
theorem period_construction (n : ℕ) : PeriodConstruction n := by
  let g := Phase.Graph.of_circle Profile.atoms (n := 1) le_rfl le_rfl Profile.slope_roots
  let s := g.slitData (Profile.central_arc g) (j := 0) (by simp [Profile.node_eq, Phase.lift])
  obtain ⟨X, hX, htX⟩ := Profile.exists_model_inverse g
  intro N hN
  exact period_of_test g (Profile.test s hX (Profile.right_tail s hX htX)) (Profile.mean hX htX) n hN
end Krzyz
end

-- === MOD 149: Krzyz.Conclusion ===
noncomputable section
namespace Krzyz
theorem classical_attainment {n : ℕ} (hn : 1 ≤ n) : Published.Attainment n :=
  Jet.attainment hn Jet.atomic_jets
theorem classical_representation {n : ℕ} (hn : 1 ≤ n) : Published.Representation n :=
  Jet.representation hn Jet.atomic_jets
theorem krzyz : Conjecture := by
  intro n hn f hf
  exact conclusion_of_phase hn (Jet.exists_extremal hn Jet.atomic_jets)
    (Jet.represents_maxima hn Jet.atomic_jets) (phase_of_period hn (period_construction n)) hf
theorem coefficient_maximum {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest {x : ℝ | ∃ f : ℂ → ℂ, Admissible f ∧ ‖coeff n f‖ = x} (2 / Real.exp 1) := by
  refine ⟨⟨model n 1 1, model_admissible hn norm_one norm_one, ?_⟩, ?_⟩
  · exact norm_coeff_of_rotation hn ⟨1, 1, norm_one, norm_one, fun _ _ => rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (krzyz n hn f hf).1
theorem closed_bound {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : Published.Class f) :
    ‖coeff n f‖ ≤ 2 / Real.exp 1 ∧
      (‖coeff n f‖ = 2 / Real.exp 1 ↔ IsRotation n f) := by
  rcases Published.strict_or_zero hn hf with ha|hz
  · exact krzyz n hn f ha
  have hl : ‖coeff n f‖ < 2 / Real.exp 1 := by rw [hz, norm_zero]; positivity
  exact ⟨hl.le, fun he => (hl.ne he).elim, norm_coeff_of_rotation hn⟩
end Krzyz
end

theorem omaChildProof1 : OMA.R_mo_297054_R4_H2_R1.H2 := fun _ => Krzyz.krzyz

end

theorem OMA.solution : OMA.R_mo_297054_R4.H2 :=
  OMA.R_mo_297054_R4_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1
