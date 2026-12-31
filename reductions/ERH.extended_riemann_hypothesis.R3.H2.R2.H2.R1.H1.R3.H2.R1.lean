/-
Author: Xavier Butler (with AI research assistance).
Substantive reduction for `ERH.extended_riemann_hypothesis.R3.H2.R2.H2.R1.H1.R3.H2`:
1. Unconditionally proves for EVERY number field `K` and EVERY entire `F` that the centered
   product `G(z) = F(c + z) * F(c - z)` is even, so all odd derivatives `iteratedDeriv (2*j+1) G 0`
   vanish identically, collapsing every partial sum `∑ k ∈ range n` to the pure even-index partial
   sum `∑ j ∈ range ((n + 1) / 2)` (closing `n = 0` unconditionally for all `K`).
2. Unconditionally proves for every degree-1 number field (`Module.finrank ℚ K = 1`, `K ≃+* ℚ`)
   that `F` agrees globally with `z*(z-1)*completedRiemannZeta₀ z - (z-1) + z`, satisfies the
   reflection symmetry `F (1 - star s) = star (F s)`, and is therefore real on the critical line
   `c = 1/2 + t * I`, closing BOTH `n = 1` and `n = 2` (`(G 0).re = (F c).re ^ 2 ≥ 0`)
   unconditionally.
Splits the remaining even-index Taylor partial-sum positivity frontier into degree-1 fields at
order `2 ≤ m` (`H1`) vs higher-degree number fields `2 ≤ [K : ℚ]` at order `1 ≤ m` (`H2`).
-/

import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R3
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R3_H2_R1

open Complex Filter Set Finset NumberField NumberField.InfinitePlace
open scoped Topology NumberField

private lemma int_ideal_eq_span_absNorm (I : Ideal ℤ) :
    I = Ideal.span {(Ideal.absNorm I : ℤ)} := by
  obtain ⟨a, rfl⟩ := (inferInstance : I.IsPrincipal).principal
  rw [Ideal.absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply, Int.span_natAbs]

private lemma int_ideals_absNorm_card (n : ℕ) :
    Nat.card {I : Ideal ℤ // Ideal.absNorm I = n} = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨Ideal.span {(n : ℤ)}, by simp⟩, ?_⟩
  intro J
  apply Subtype.ext
  simpa only [J.property] using int_ideal_eq_span_absNorm J.val

private noncomputable def finrankOneRingEquiv (K : Type) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) : ℚ ≃+* K := by
  have hbij : Function.Bijective (algebraMap ℚ K) := by
    have hinj : Function.Injective (Algebra.linearMap ℚ K) := (algebraMap ℚ K).injective
    have hsurj : Function.Surjective (Algebra.linearMap ℚ K) := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, h1]
    exact ⟨hinj, hsurj⟩
  exact RingEquiv.ofBijective (algebraMap ℚ K) hbij

private noncomputable def finrankOneRingOfIntegersEquiv (K : Type) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) : 𝓞 K ≃+* ℤ := by
  let e : K ≃+* ℚ := (finrankOneRingEquiv K h1).symm
  let eO : 𝓞 K ≃+* 𝓞 ℚ :=
    { toFun := fun x => ⟨e x.1, by
        have hx : IsIntegral ℤ x.1 := x.2
        exact hx.map (RingHom.toIntAlgHom e.toRingHom)⟩
      invFun := fun y => ⟨e.symm y.1, by
        have hy : IsIntegral ℤ y.1 := y.2
        exact hy.map (RingHom.toIntAlgHom e.symm.toRingHom)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add e x.1 y.1) }
  exact eO.trans Rat.ringOfIntegersEquiv

private lemma finrankOne_ideals_absNorm_card (K : Type) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) (n : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} = 1 := by
  let e := finrankOneRingOfIntegersEquiv K h1
  let i : Ideal (𝓞 K) ≃ Ideal ℤ := (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.toEquiv
  have hi (J : Ideal (𝓞 K)) : Ideal.absNorm J = Ideal.absNorm (i J) :=
    Nat.card_congr (Ideal.quotientEquiv J (i J) e rfl).toEquiv
  exact (Nat.card_congr (i.subtypeEquiv (p := fun J => Ideal.absNorm J = n)
    (q := fun J => Ideal.absNorm J = n) (fun J => by rw [hi J]))).trans (int_ideals_absNorm_card n)

private lemma finrankOne_dedekindZeta_eq_riemannZeta (K : Type) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s := by
  calc dedekindZeta K s
      = LSeries (1 : ℕ → ℂ) s := by
        unfold dedekindZeta
        congr 1
        ext n
        simp [finrankOne_ideals_absNorm_card K h1 n]
    _ = riemannZeta s := LSeries_one_eq_riemannZeta hs

private lemma iteratedDeriv_even_neg {G : ℂ → ℂ} (hG : ∀ z : ℂ, G (-z) = G z) :
    ∀ k : ℕ, ∀ z : ℂ, iteratedDeriv k G (-z) = (-1 : ℂ) ^ k * iteratedDeriv k G z := by
  intro k
  induction k with
  | zero =>
    intro z
    simp [hG z]
  | succ n ih =>
    intro z
    have hfun : (fun w : ℂ => iteratedDeriv n G (-w)) =
        fun w : ℂ => (-1 : ℂ) ^ n * iteratedDeriv n G w := funext ih
    have hderiv_lhs : deriv (fun w : ℂ => iteratedDeriv n G (-w)) z =
        -iteratedDeriv (n + 1) G (-z) := by
      rw [iteratedDeriv_succ, deriv_comp_neg]
    have hderiv_rhs : deriv (fun w : ℂ => (-1 : ℂ) ^ n * iteratedDeriv n G w) z =
        (-1 : ℂ) ^ n * iteratedDeriv (n + 1) G z := by
      rw [iteratedDeriv_succ, deriv_const_mul_field]
    have heq := congrArg (fun f => deriv f z) hfun
    rw [hderiv_lhs, hderiv_rhs] at heq
    calc iteratedDeriv (n + 1) G (-z)
        = -(-iteratedDeriv (n + 1) G (-z)) := (neg_neg _).symm
      _ = -((-1 : ℂ) ^ n * iteratedDeriv (n + 1) G z) := by rw [heq]
      _ = (-1 : ℂ) ^ (n + 1) * iteratedDeriv (n + 1) G z := by
        rw [pow_succ]
        ring

private lemma iteratedDeriv_odd_zero_of_even {G : ℂ → ℂ} (hG : ∀ z : ℂ, G (-z) = G z) (j : ℕ) :
    iteratedDeriv (2 * j + 1) G 0 = 0 := by
  have h := iteratedDeriv_even_neg hG (2 * j + 1) 0
  rw [neg_zero, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul] at h
  have h2 : (2 : ℂ) * iteratedDeriv (2 * j + 1) G 0 = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma sum_range_collapse_even {G : ℂ → ℂ} (hG : ∀ z : ℂ, G (-z) = G z) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k.factorial : ℂ)⁻¹ * iteratedDeriv k G 0).re =
      ∑ j ∈ Finset.range ((n + 1) / 2),
        ((((2 * j).factorial : ℂ)⁻¹ * iteratedDeriv (2 * j) G 0).re) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have h1 : (2 * j + 1) / 2 = j := by omega
      have h2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      rw [h1, h2, Finset.sum_range_succ]
    · have h1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have h2 : (2 * j + 1 + 1 + 1) / 2 = j + 1 := by omega
      rw [h1, h2, iteratedDeriv_odd_zero_of_even hG j, mul_zero, zero_re, add_zero]

private lemma finrankOne_real_on_critical_line (K : Type) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hFg : F =ᶠ[𝓝 (2 : ℂ)] fun s : ℂ =>
      s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
        Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s)
    (t : ℚ) : (F (1 / 2 + (t : ℂ) * I)).im = 0 := by
  let e : ℚ ≃+* K := finrankOneRingEquiv K h1
  have hdisc : discr K = 1 := by
    rw [← NumberField.discr_eq_discr_of_algEquiv ℚ e.toRatAlgEquiv, NumberField.discr_rat]
  have hrank := card_add_two_mul_card_eq_rank K
  have hc : nrComplexPlaces K = 0 := by omega
  have hr : nrRealPlaces K = 1 := by omega
  let H : ℂ → ℂ := fun z => z * (z - 1) * completedRiemannZeta₀ z - (z - 1) + z
  have hH_diff : Differentiable ℂ H := by
    have hmul : Differentiable ℂ (fun z : ℂ => z * (z - 1)) :=
      differentiable_id.mul (differentiable_id.sub_const 1)
    exact ((hmul.mul differentiable_completedZeta₀).sub (differentiable_id.sub_const 1)).add
      differentiable_id
  have hopen1 : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hFH_ev : F =ᶠ[𝓝 (2 : ℂ)] H := by
    filter_upwards [hFg, hopen1] with z hz hzr
    rw [hz]
    have hz0 : z ≠ 0 := by intro h; rw [h, zero_re] at hzr; norm_num at hzr
    have hz1 : z ≠ 1 := by intro h; rw [h, one_re] at hzr; norm_num at hzr
    have hG : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
    have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    simp only [H, hdisc, hc, hr, pow_one, pow_zero, mul_one, Int.natAbs_one, Nat.cast_one,
      Real.log_one, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [finrankOne_dedekindZeta_eq_riemannZeta K h1 hzr, riemannZeta_def_of_ne_zero hz0,
      completedRiemannZeta_eq]
    field_simp
    ring
  have hFH : ∀ z : ℂ, F z = H z := fun z =>
    (hF.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hH_diff.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) hFH_ev (Set.mem_univ z)
  have hH_fe : ∀ z : ℂ, H (1 - z) = H z := by
    intro z
    dsimp only [H]
    rw [completedRiemannZeta₀_one_sub z]
    ring
  have hH_conj : ∀ z : ℂ, H ((starRingEnd ℂ) z) = (starRingEnd ℂ) (H z) := by
    let Ψ : ℂ → ℂ := (starRingEnd ℂ) ∘ H ∘ (starRingEnd ℂ)
    have hΨ : Differentiable ℂ Ψ := fun x => by
      have hx := (hH_diff ((starRingEnd ℂ) x)).conj_conj
      rw [Complex.conj_conj] at hx
      exact hx
    have hev : Ψ =ᶠ[𝓝 (2 : ℂ)] H := by
      filter_upwards [hopen1] with w hw
      have hw' : 1 < ((starRingEnd ℂ) w).re := by simpa using hw
      have hH_eq : ∀ u : ℂ, 1 < u.re → H u = u * (u - 1) * Gammaℝ u * riemannZeta u := by
        intro u hu
        have hu0 : u ≠ 0 := by intro h; rw [h, zero_re] at hu; norm_num at hu
        have hu1 : u ≠ 1 := by intro h; rw [h, one_re] at hu; norm_num at hu
        have hGu : Gammaℝ u ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
        have h1u : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
        dsimp only [H]
        rw [riemannZeta_def_of_ne_zero hu0, completedRiemannZeta_eq]
        field_simp
        ring
      have hGℝ : Gammaℝ ((starRingEnd ℂ) w) = (starRingEnd ℂ) (Gammaℝ w) := by
        have hw2 : (starRingEnd ℂ) w / 2 = (starRingEnd ℂ) (w / 2) := by
          rw [map_div₀, map_ofNat]
        rw [Gammaℝ_def, Gammaℝ_def, map_mul, hw2, Complex.Gamma_conj]
        congr 1
        have harg : (Real.pi : ℂ).arg ≠ Real.pi := by
          rw [Complex.arg_ofReal_of_nonneg (le_of_lt Real.pi_pos)]
          exact Real.pi_ne_zero.symm
        have hcp := Complex.cpow_conj (Real.pi : ℂ) (-w / 2) harg
        rw [Complex.conj_ofReal] at hcp
        simpa only [map_div₀, map_neg, map_ofNat] using hcp
      have hζ : riemannZeta ((starRingEnd ℂ) w) = (starRingEnd ℂ) (riemannZeta w) := by
        rw [← LSeries_one_eq_riemannZeta hw, ← LSeries_one_eq_riemannZeta hw', LSeries, LSeries,
          Complex.conj_tsum]
        refine tsum_congr fun n => ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term]
        · simp only [LSeries.term, hn, ↓reduceIte, Pi.one_apply, map_div₀, map_one]
          congr 1
          have harg : (n : ℂ).arg ≠ Real.pi := by
            rw [Complex.natCast_arg]
            exact Real.pi_ne_zero.symm
          have hcp := Complex.cpow_conj (n : ℂ) w harg
          simpa only [Complex.conj_natCast] using hcp
      simp only [Ψ, Function.comp_apply]
      rw [hH_eq _ hw', hH_eq _ hw, hGℝ, hζ, map_mul, map_mul, map_mul, map_sub, map_one,
        Complex.conj_conj, Complex.conj_conj, Complex.conj_conj]
    have hall := (hΨ.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hH_diff.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) hev
    intro z
    have hpt := hall (Set.mem_univ ((starRingEnd ℂ) z))
    simp only [Ψ, Function.comp_apply, Complex.conj_conj] at hpt
    exact hpt.symm
  let c : ℂ := 1 / 2 + (t : ℂ) * I
  have hc_symm : 1 - (starRingEnd ℂ) c = c := by
    apply Complex.ext
    · simp [c]
      norm_num
    · simp [c]
  have hreal : (starRingEnd ℂ) (F c) = F c := by
    rw [hFH c, ← hH_conj c, ← hH_fe ((starRingEnd ℂ) c), hc_symm]
  have him := congrArg Complex.im hreal
  simp only [Complex.conj_im] at him
  linarith

/-- Even-index critical-line Taylor partial-sum positivity for degree-1 fields (`[K : ℚ] = 1`)
at even truncation orders `2 ≤ m`. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 1 →
  let E := fun s : ℂ =>
    s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
  ∀ F : ℂ → ℂ, Differentiable ℂ F → F =ᶠ[𝓝 (2 : ℂ)] E →
    ∀ t : ℚ, ∀ m : ℕ, 2 ≤ m →
      let c : ℂ := 1 / 2 + (t : ℂ) * I
      let G := fun z : ℂ => F (c + z) * F (c - z)
      0 ≤ ∑ j ∈ Finset.range m, (((2 * j).factorial : ℂ)⁻¹ * iteratedDeriv (2 * j) G 0).re

/-- Even-index critical-line Taylor partial-sum positivity for higher-degree number fields
(`2 ≤ [K : ℚ]`) at positive even truncation orders `1 ≤ m`. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K], 2 ≤ Module.finrank ℚ K →
  let E := fun s : ℂ =>
    s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
  ∀ F : ℂ → ℂ, Differentiable ℂ F → F =ᶠ[𝓝 (2 : ℂ)] E →
    ∀ t : ℚ, ∀ m : ℕ, 1 ≤ m →
      let c : ℂ := 1 / 2 + (t : ℂ) * I
      let G := fun z : ℂ => F (c + z) * F (c - z)
      0 ≤ ∑ j ∈ Finset.range m, (((2 * j).factorial : ℂ)⁻¹ * iteratedDeriv (2 * j) G 0).re

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R3.H2 := by
  intro h1 h2 K _ _
  dsimp only
  intro F hF hFg t n
  let c : ℂ := 1 / 2 + (t : ℂ) * I
  let G : ℂ → ℂ := fun z => F (c + z) * F (c - z)
  have hGeven : ∀ z : ℂ, G (-z) = G z := by
    intro z
    dsimp only [G]
    rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
  change 0 ≤ ∑ k ∈ Finset.range n, ((k.factorial : ℂ)⁻¹ * iteratedDeriv k G 0).re
  rw [sum_range_collapse_even hGeven n]
  set m : ℕ := (n + 1) / 2
  rcases eq_or_ne m 0 with hm0 | hmpos
  · simp [hm0]
  · have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    have hcases : Module.finrank ℚ K = 1 ∨ 2 ≤ Module.finrank ℚ K := by omega
    rcases hcases with hd1 | hd2
    · by_cases hm1 : m = 1
      · rw [hm1]
        simp only [Finset.range_one, Finset.sum_singleton, mul_zero, Nat.factorial_zero,
          Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero, G, add_zero, sub_zero]
        have him := finrankOne_real_on_critical_line K hd1 F hF hFg t
        rw [Complex.mul_re, him, mul_zero, sub_zero]
        exact mul_self_nonneg _
      · exact h1 K hd1 F hF hFg t m (by omega)
    · exact h2 K hd2 F hF hFg t m (by omega)

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R3_H2_R1
