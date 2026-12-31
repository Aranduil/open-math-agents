import OMAStatements.S_mo_53095
import Mathlib.NumberTheory.LSeries.Dirichlet

namespace OMA.S_mo_53095

open Complex Finset

theorem sum_gcd_fiber {d b m : ℕ} (h : Fin d → ℤ) (hb : 0 < b) (hm : m ≠ 0) :
    ∑ a : Grid d (b * m) with gridGcd a = b, phase h a = discrepancy h m := by
  let e (u : Grid d m) : Grid d (b * m) := fun i ↦
    ⟨b * (u i).val, Nat.mul_lt_mul_of_pos_left (u i).isLt hb⟩
  have he (u) : gridGcd (e u) = b * gridGcd u := by
    simp [e, gridGcd, Finset.gcd_mul_left, Nat.gcd_mul_left]
  rw [discrepancy, if_neg hm, ← sum_filter]
  symm
  refine sum_bij (fun u _ ↦ e u) (fun u hu ↦ ?_) (fun u _ v _ huv ↦ ?_) (fun a ha ↦ ?_)
    fun u _ ↦ ?_
  · simp_all
  · exact funext fun i ↦ Fin.ext <| Nat.eq_of_mul_eq_mul_left hb <|
      congrArg Fin.val (congrFun huv i)
  · replace ha := (mem_filter.1 ha).2
    have hd (i) : b ∣ (a i).val :=
      ha.symm.dvd.trans <| (Nat.gcd_dvd_right _ _).trans <| Finset.gcd_dvd (mem_univ i)
    have hu : e (fun i ↦ ⟨(a i).val / b, Nat.div_lt_of_lt_mul (a i).isLt⟩) = a :=
      funext fun i ↦ Fin.ext (Nat.mul_div_cancel' (hd i))
    refine ⟨_, mem_filter.2 ⟨mem_univ _, Nat.eq_of_mul_eq_mul_left hb ?_⟩, hu⟩
    rw [← he, hu, ha, mul_one]
  · refine prod_congr rfl fun i _ ↦ ?_
    simp [e, mul_left_comm _ (b : ℂ), mul_div_mul_left, hb.ne']

theorem convolution_eq_sum {d q : ℕ} (h : Fin d → ℤ) (hq : q ≠ 0) :
    LSeries.convolution 1 (discrepancy h) q = ∑ a : Grid d q, phase h a := by
  rw [← sum_fiberwise_of_maps_to (t := q.divisors) (g := gridGcd)
      fun (a : Grid d q) _ ↦ Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left _ _, hq⟩,
    LSeries.convolution_def]
  simp only [Pi.one_apply, one_mul]
  rw [Nat.sum_divisorsAntidiagonal fun _ y ↦ discrepancy h y]
  refine sum_congr rfl fun b hb ↦ ?_
  have hb' := Nat.pos_of_mem_divisors hb
  obtain ⟨⟨m, rfl⟩, -⟩ := Nat.mem_divisors.1 hb
  rw [Nat.mul_div_cancel_left m hb', sum_gcd_fiber h hb' (right_ne_zero_of_mul hq)]

theorem sum_grid_eq_zero {d q : ℕ} (h : Fin d → ℤ) (i : Fin d) (hq : q ≠ 0)
    (hi : ¬ (q : ℤ) ∣ h i) : ∑ a : Grid d q, phase h a = 0 := by
  refine (Fintype.prod_sum fun j (a : Fin q) ↦
    exp (2 * Real.pi * I * (h j * a.val / q))).symm.trans (prod_eq_zero (mem_univ i) ?_)
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hw : exp (2 * Real.pi * I * (h i / q)) ≠ 1 := fun he ↦ by
    obtain ⟨j, hj⟩ := exp_eq_one_iff.1 he
    rw [mul_comm (j : ℂ), mul_right_inj' two_pi_I_ne_zero, div_eq_iff hq', mul_comm] at hj
    exact hi ⟨j, mod_cast hj⟩
  have hwq : exp (2 * Real.pi * I * (h i / q)) ^ q = 1 := by
    rw [← exp_nat_mul]
    exact exp_eq_one_iff.2 ⟨h i, by field_simp⟩
  calc
    _ = ∑ a : Fin q, exp (2 * Real.pi * I * (h i / q)) ^ a.val := sum_congr rfl fun a _ ↦ by
      rw [← exp_nat_mul]
      ring_nf
    _ = 0 := by
      rw [Fin.sum_univ_eq_sum_range (_ ^ ·), geom_sum_eq hw, hwq, sub_self, zero_div]

theorem summable_discrepancy {d : ℕ} (h : Fin d → ℤ) {s : ℂ}
    (hs : (d : ℝ) + 1 < s.re) : LSeriesSummable (discrepancy h) s := by
  refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun q hq ↦ ?_⟩
  have hn (a : Grid d q) : ‖phase h a‖ = 1 := by
    simp [phase, norm_exp, mul_re, mul_im, div_natCast_im]
  rw [discrepancy, if_neg hq]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ (1 : ℝ)) fun a _ ↦ ?_).trans (by simp)
  split_ifs <;> simp [hn]

theorem dirichlet_product {d : ℕ} (h : Fin d → ℤ) {s : ℂ} (hs : (d : ℝ) + 1 < s.re) :
    riemannZeta s * LSeries (discrepancy h) s =
      LSeries (fun q ↦ ∑ a : Grid d q, phase h a) s := by
  have hs' : 1 < s.re := by linarith [d.cast_nonneg (α := ℝ)]
  rw [← LSeries_one_eq_riemannZeta hs', ← LSeries_convolution'
    (LSeriesSummable_one_iff.2 hs') (summable_discrepancy h hs)]
  exact LSeries_congr (convolution_eq_sum h) s

noncomputable def Z : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1

theorem Z_eq {s : ℂ} (hs : s ≠ 1) : Z s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs ..

theorem differentiable_Z : Differentiable ℂ Z := fun s ↦ by
  have hd (z : ℂ) (hz : z ≠ 1) : DifferentiableAt ℂ Z z :=
    ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq
      ((eventually_ne_nhds hz).mono fun _ ↦ Z_eq)
  rcases eq_or_ne s 1 with rfl | hs
  · exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (eventually_mem_nhdsWithin.mono hd)
      (continuousAt_update_same.2 riemannZeta_residue_one)).differentiableAt
  · exact hd s hs

theorem continuation_of_rh (hr : RiemannHypothesis) {d : ℕ}
    (h : Fin d → ℤ) (hh : h ≠ 0) : HasContinuation h := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hh
  have hnz (s : ℂ) (hs : 1 / 2 < s.re) : Z s ≠ 0 := by
    rcases eq_or_ne s 1 with rfl | h1
    · simp [Z]
    rw [Z_eq h1]
    refine mul_ne_zero (sub_ne_zero.2 h1) fun hz ↦ ?_
    have := hr s hz (by rintro ⟨n, rfl⟩; norm_num at hs; linarith [n.cast_nonneg (α := ℝ)]) h1
    linarith
  let P (s : ℂ) := ∑ q ∈ range ((h i).natAbs + 1),
    LSeries.term (fun q ↦ ∑ a : Grid d q, phase h a) s q
  refine ⟨fun s ↦ (s - 1) * P s / Z s, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · exact (((differentiableAt_id.sub_const 1).mul (DifferentiableAt.fun_sum fun q _ ↦
      (LSeries.hasDerivAt_term _ q s).differentiableAt)).div (differentiable_Z s)
      (hnz s hs)).differentiableWithinAt
  · change (d : ℝ) + 1 < s.re at hs
    have hs' : 1 < s.re := by linarith [d.cast_nonneg (α := ℝ)]
    have hs1 : s ≠ 1 := by rintro rfl; simp at hs'
    have hP : LSeries (fun q ↦ ∑ a : Grid d q, phase h a) s = P s := tsum_eq_sum fun q hq ↦ by
      rw [mem_range] at hq
      rw [LSeries.term_of_ne_zero (show q ≠ 0 by omega),
        sum_grid_eq_zero h i (show q ≠ 0 by omega), zero_div]
      exact fun hd ↦ hi (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))
    dsimp only
    rw [← hP, ← dirichlet_product h hs, Z_eq hs1, ← mul_assoc]
    exact mul_div_cancel_left₀ _ (mul_ne_zero (sub_ne_zero.2 hs1)
      (riemannZeta_ne_zero_of_one_lt_re hs'))

theorem rh_of_zeroFree (hf : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    RiemannHypothesis := fun s hz hnt hs1 ↦ by
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num [riemannZeta_zero] at hz
    have hg : Gammaℝ s ≠ 0 := by
      rw [Ne, Gammaℝ_eq_zero_iff]
      rintro ⟨_ | n, hn⟩
      · exact hs0 (by simpa using hn)
      · exact hnt ⟨n, by simpa using hn⟩
    have h1 : 1 / 2 < (1 - s).re := by rw [sub_re, one_re]; linarith
    rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff, or_iff_left hg] at hz
    refine (hf _ h1 (by simpa using hs0) ?_).elim
    rw [riemannZeta_def_of_ne_zero (ne_zero_of_re_pos (show 0 < (1 - s).re by linarith)),
      completedRiemannZeta_one_sub, hz, zero_div]
  · exact heq
  · exact (hf s hgt hs1 hz).elim

theorem rh_of_unit_continuation {d : ℕ} (h : Fin d → ℤ) (i : Fin d)
    (hi : h i = 1) (hc : HasContinuation h) : RiemannHypothesis := by
  obtain ⟨F, hF, hEq⟩ := hc
  have hdelta {q : ℕ} (hq : q ≠ 0) : ∑ a : Grid d q, phase h a = LSeries.delta q := by
    rcases eq_or_ne q 1 with rfl | hq'
    · simp [phase, LSeries.delta]
    rw [LSeries.delta, if_neg hq', sum_grid_eq_zero h i hq]
    rw [hi]
    exact_mod_cast mt Nat.dvd_one.1 hq'
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  have hglobal := ((differentiable_Z.differentiableOn.mul hF).analyticOnNhd
    hU).eqOn_of_preconnected_of_eventuallyEq
    ((differentiable_id.sub_const 1).differentiableOn.analyticOnNhd hU)
    (convex_halfSpace_re_gt _).isPreconnected (z₀ := d + 2)
    (by simp; linarith [d.cast_nonneg (α := ℝ)]) ?_
  · refine rh_of_zeroFree fun s hs hs1 hz ↦ hs1 (sub_eq_zero.1 ?_)
    have he : Z s * F s = s - 1 := hglobal hs
    rw [← he, Z_eq hs1, hz, mul_zero, zero_mul]
  · filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (d : ℝ) + 1 < (d + 2 : ℂ).re by simp)] with s (hs : (d : ℝ) + 1 < s.re)
    have hs' : 1 < s.re := by linarith [d.cast_nonneg (α := ℝ)]
    have hs1 : s ≠ 1 := by rintro rfl; simp at hs'
    change Z s * F s = s - 1
    rw [Z_eq hs1, hEq hs, mul_assoc, dirichlet_product h hs, LSeries_congr hdelta, LSeries_delta,
      Pi.one_apply, mul_one]

end OMA.S_mo_53095

open OMA.S_mo_53095 in
theorem OMA.solution : type_of% @OMA.S_mo_53095.main := by
  intro d hd
  have i : Fin d := ⟨0, by omega⟩
  exact ⟨fun hr ↦ continuation_of_rh hr, fun H ↦ rh_of_unit_continuation 1 i rfl
    (H 1 fun h ↦ one_ne_zero (congrFun h i))⟩
