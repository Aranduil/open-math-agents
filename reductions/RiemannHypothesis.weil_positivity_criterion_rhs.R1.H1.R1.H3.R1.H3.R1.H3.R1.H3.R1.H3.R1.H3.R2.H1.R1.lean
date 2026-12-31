/-
Author: Xavier Butler (with AI research assistance).
Substantive reduction for
`RiemannHypothesis.weil_positivity_criterion_rhs.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R2.H1`:
for the completed xi function `f(s) = 1 + s*(s-1)*completedRiemannZeta₀ s` and centered product
`F(t, z) = f(c + 3/2 z) * f(c - 3/2 z)` at `c = 1/2 + t * I`, proves unconditionally:
1. `f` is entire and satisfies both the functional equation `f (1 - s) = f s` and Schwarz
   reflection `f (star s) = star (f s)`, hence on the critical line `c = 1/2 + t * I`:
   `(f c).im = 0`, `(deriv f c).re = 0`, and `(iteratedDeriv 2 f c).im = 0`.
2. By the Leibniz and chain rules, the degree-two Taylor section admits the exact identity:
   `(F t 0).re + (iteratedDeriv 2 (F t) 0).re / 2 =
     (f c).re ^ 2 + (9 / 4) * (deriv f c).im ^ 2 + (9 / 4) * (f c).re * (iteratedDeriv 2 f c).re`.
3. Consequently, every critical-line zero `f c = 0` and every non-concave point
   `0 ≤ (f c).re * (iteratedDeriv 2 f c).re` is discharged unconditionally, reducing `H1` strictly
   to strictly concave-towards-zero points `(f c).re * (iteratedDeriv 2 f c).re < 0`, split into
   bounded heights `20 < q ≤ 100` (`H1`) and asymptotic heights `100 < q` (`H2`).
-/

import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R2
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R2_H1_R1

open Complex Filter Set
open scoped Topology

private noncomputable def xiFn (s : ℂ) : ℂ :=
  1 + s * (s - 1) * completedRiemannZeta₀ s

private lemma xiFn_differentiable : Differentiable ℂ xiFn := by
  unfold xiFn
  have h1 : Differentiable ℂ (fun s : ℂ => s * (s - 1)) :=
    differentiable_id.mul (differentiable_id.sub_const 1)
  exact (differentiable_const 1).add (h1.mul differentiable_completedZeta₀)

private lemma xiFn_one_sub (s : ℂ) : xiFn (1 - s) = xiFn s := by
  unfold xiFn
  rw [completedRiemannZeta₀_one_sub s]
  ring

private lemma xiFn_conj (s : ℂ) : xiFn ((starRingEnd ℂ) s) = (starRingEnd ℂ) (xiFn s) := by
  let Ψ : ℂ → ℂ := (starRingEnd ℂ) ∘ xiFn ∘ (starRingEnd ℂ)
  have hΨ : Differentiable ℂ Ψ := fun x => by
    have hx := (xiFn_differentiable ((starRingEnd ℂ) x)).conj_conj
    rw [Complex.conj_conj] at hx
    exact hx
  have hopen1 : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hxi_eq : ∀ u : ℂ, 1 < u.re → xiFn u = u * (u - 1) * Gammaℝ u * riemannZeta u := by
    intro u hu
    have hu0 : u ≠ 0 := by intro h; rw [h, zero_re] at hu; norm_num at hu
    have hu1 : u ≠ 1 := by intro h; rw [h, one_re] at hu; norm_num at hu
    have hGu : Gammaℝ u ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
    have h1u : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
    unfold xiFn
    rw [riemannZeta_def_of_ne_zero hu0, completedRiemannZeta_eq]
    field_simp
    ring
  have hev : Ψ =ᶠ[𝓝 (2 : ℂ)] xiFn := by
    filter_upwards [hopen1] with w hw
    have hw' : 1 < ((starRingEnd ℂ) w).re := by simpa using hw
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
    rw [hxi_eq _ hw', hxi_eq _ hw, hGℝ, hζ, map_mul, map_mul, map_mul, map_sub, map_one,
      Complex.conj_conj, Complex.conj_conj, Complex.conj_conj]
  have hall := (hΨ.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (xiFn_differentiable.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) hev
  have hpt := hall (Set.mem_univ ((starRingEnd ℂ) s))
  simp only [Ψ, Function.comp_apply, Complex.conj_conj] at hpt
  exact hpt.symm

private lemma xiFn_refl (s : ℂ) : xiFn (1 - (starRingEnd ℂ) s) = (starRingEnd ℂ) (xiFn s) := by
  rw [xiFn_one_sub, xiFn_conj]

private lemma xiFn_crit_parity (t : ℝ) :
    let c : ℂ := 1 / 2 + (t : ℂ) * I
    (xiFn c).im = 0 ∧ (deriv xiFn c).re = 0 ∧ (iteratedDeriv 2 xiFn c).im = 0 := by
  intro c
  let g : ℂ → ℂ := fun z => xiFn (c + z)
  have hg_symm : ∀ z : ℂ, g (-z) = (starRingEnd ℂ) (g ((starRingEnd ℂ) z)) := by
    intro z
    have harg : 1 - (starRingEnd ℂ) (c + (starRingEnd ℂ) z) = c + (-z) := by
      apply Complex.ext
      · simp [c]
        ring
      · simp [c]
        ring
    dsimp only [g]
    rw [← xiFn_refl, harg]
  have hg0 : g 0 = (starRingEnd ℂ) (g 0) := by
    simpa only [neg_zero, map_zero] using hg_symm 0
  have him0 : (xiFn c).im = 0 := by
    have h := congrArg Complex.im hg0
    simp only [g, add_zero, Complex.conj_im] at h
    linarith
  have hg_deriv : ∀ z : ℂ, deriv g z = deriv xiFn (c + z) := by
    intro z
    have h := ((xiFn_differentiable (c + z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_add c)).deriv
    simpa only [g, mul_one, Function.comp_def] using h
  have hg_deriv_symm : ∀ z : ℂ,
      -deriv g (-z) = (starRingEnd ℂ) (deriv g ((starRingEnd ℂ) z)) := by
    intro z
    have hfun : (fun w : ℂ => g (-w)) = (starRingEnd ℂ) ∘ g ∘ (starRingEnd ℂ) :=
      funext hg_symm
    have hlhs : deriv (fun w : ℂ => g (-w)) z = -deriv g (-z) := deriv_comp_neg g z
    have hrhs : deriv ((starRingEnd ℂ) ∘ g ∘ (starRingEnd ℂ)) z =
        (starRingEnd ℂ) (deriv g ((starRingEnd ℂ) z)) := by
      have h := congrFun (deriv_conj_conj (f := g)) z
      simpa only [Function.comp_def] using h
    rw [← hlhs, hfun, hrhs]
  have hre1 : (deriv xiFn c).re = 0 := by
    have h := congrArg Complex.re (hg_deriv_symm 0)
    rw [neg_zero, map_zero, hg_deriv 0, add_zero, neg_re, Complex.conj_re] at h
    linarith
  have hg2_deriv : deriv (deriv g) 0 = iteratedDeriv 2 xiFn c := by
    have hfun : deriv g = fun z => deriv xiFn (c + z) := funext hg_deriv
    rw [hfun, iteratedDeriv_succ, iteratedDeriv_one]
    have hd2 : Differentiable ℂ (deriv xiFn) :=
      fun z => ((xiFn_differentiable.differentiableOn.analyticOnNhd isOpen_univ).deriv z
        (Set.mem_univ z)).differentiableAt
    have h := ((hd2 (c + 0)).hasDerivAt.comp 0 ((hasDerivAt_id' (0 : ℂ)).const_add c)).deriv
    simpa only [add_zero, mul_one, Function.comp_def] using h
  have him2 : (iteratedDeriv 2 xiFn c).im = 0 := by
    have hfun : (fun w : ℂ => deriv g (-w)) =
        fun w => -((starRingEnd ℂ) (deriv g ((starRingEnd ℂ) w))) := by
      ext w
      have h := hg_deriv_symm w
      linear_combination -h
    have hlhs : deriv (fun w : ℂ => deriv g (-w)) 0 = -deriv (deriv g) 0 := by
      simpa only [neg_zero] using deriv_comp_neg (deriv g) 0
    have hrhs : deriv (fun w : ℂ => -((starRingEnd ℂ) (deriv g ((starRingEnd ℂ) w)))) 0 =
        -((starRingEnd ℂ) (deriv (deriv g) 0)) := by
      rw [deriv.fun_neg]
      have h := congrFun (deriv_conj_conj (f := deriv g)) 0
      simpa only [map_zero, Function.comp_def] using congrArg Neg.neg h
    have heq := congrArg (fun fn => deriv fn 0) hfun
    rw [hlhs, hrhs] at heq
    have h2 : deriv (deriv g) 0 = (starRingEnd ℂ) (deriv (deriv g) 0) := by
      linear_combination -heq
    rw [hg2_deriv] at h2
    have him := congrArg Complex.im h2
    simp only [Complex.conj_im] at him
    linarith
  exact ⟨him0, hre1, him2⟩

private lemma prod_second_deriv (t : ℝ) :
    let c : ℂ := 1 / 2 + (t : ℂ) * I
    let F : ℂ → ℂ := fun z => xiFn (c + (3 / 2 : ℂ) * z) * xiFn (c - (3 / 2 : ℂ) * z)
    iteratedDeriv 2 F 0 =
      (9 / 2 : ℂ) * (xiFn c * iteratedDeriv 2 xiFn c - (deriv xiFn c) ^ 2) := by
  intro c F
  have hξ : Differentiable ℂ xiFn := xiFn_differentiable
  have hξ' : Differentiable ℂ (deriv xiFn) :=
    fun z => ((hξ.differentiableOn.analyticOnNhd isOpen_univ).deriv z (Set.mem_univ z)).differentiableAt
  let u : ℂ → ℂ := fun z => xiFn (c + (3 / 2 : ℂ) * z)
  let v : ℂ → ℂ := fun z => xiFn (c - (3 / 2 : ℂ) * z)
  have hu : ∀ z, HasDerivAt u ((3 / 2 : ℂ) * deriv xiFn (c + (3 / 2 : ℂ) * z)) z := by
    intro z
    have hlin : HasDerivAt (fun w : ℂ => c + (3 / 2 : ℂ) * w) (3 / 2 : ℂ) z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (3 / 2 : ℂ)).const_add c
    have h := (hξ (c + (3 / 2 : ℂ) * z)).hasDerivAt.comp z hlin
    simpa only [u, Function.comp_def, mul_comm] using h
  have hv : ∀ z, HasDerivAt v (-(3 / 2 : ℂ) * deriv xiFn (c - (3 / 2 : ℂ) * z)) z := by
    intro z
    have hlin : HasDerivAt (fun w : ℂ => c - (3 / 2 : ℂ) * w) (-(3 / 2 : ℂ)) z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (3 / 2 : ℂ)).const_sub c
    have h := (hξ (c - (3 / 2 : ℂ) * z)).hasDerivAt.comp z hlin
    simpa only [v, Function.comp_def, mul_comm] using h
  have hF1 : deriv F = fun z =>
      (3 / 2 : ℂ) * (deriv xiFn (c + (3 / 2 : ℂ) * z) * xiFn (c - (3 / 2 : ℂ) * z) -
        xiFn (c + (3 / 2 : ℂ) * z) * deriv xiFn (c - (3 / 2 : ℂ) * z)) := by
    ext z
    have hm : HasDerivAt F
        (((3 / 2 : ℂ) * deriv xiFn (c + (3 / 2 : ℂ) * z)) * v z +
          u z * (-(3 / 2 : ℂ) * deriv xiFn (c - (3 / 2 : ℂ) * z))) z :=
      (hu z).mul (hv z)
    rw [hm.deriv]
    dsimp only [u, v]
    ring
  have hu' : HasDerivAt (fun z => deriv xiFn (c + (3 / 2 : ℂ) * z))
      ((3 / 2 : ℂ) * deriv (deriv xiFn) c) 0 := by
    have hlin : HasDerivAt (fun w : ℂ => c + (3 / 2 : ℂ) * w) (3 / 2 : ℂ) 0 := by
      simpa only [mul_one] using ((hasDerivAt_id' (0 : ℂ)).const_mul (3 / 2 : ℂ)).const_add c
    have h := (hξ' (c + (3 / 2 : ℂ) * 0)).hasDerivAt.comp 0 hlin
    simp only [Function.comp_def, mul_zero, add_zero] at h
    rwa [mul_comm] at h
  have hv' : HasDerivAt (fun z => deriv xiFn (c - (3 / 2 : ℂ) * z))
      (-(3 / 2 : ℂ) * deriv (deriv xiFn) c) 0 := by
    have hlin : HasDerivAt (fun w : ℂ => c - (3 / 2 : ℂ) * w) (-(3 / 2 : ℂ)) 0 := by
      simpa only [mul_one] using ((hasDerivAt_id' (0 : ℂ)).const_mul (3 / 2 : ℂ)).const_sub c
    have h := (hξ' (c - (3 / 2 : ℂ) * 0)).hasDerivAt.comp 0 hlin
    simp only [Function.comp_def, mul_zero, sub_zero] at h
    rwa [mul_comm] at h
  have hu0 : HasDerivAt u ((3 / 2 : ℂ) * deriv xiFn c) 0 := by
    simpa only [mul_zero, add_zero] using hu 0
  have hv0 : HasDerivAt v (-(3 / 2 : ℂ) * deriv xiFn c) 0 := by
    simpa only [mul_zero, sub_zero] using hv 0
  have h1 : HasDerivAt (fun z => deriv xiFn (c + (3 / 2 : ℂ) * z) * xiFn (c - (3 / 2 : ℂ) * z))
      (((3 / 2 : ℂ) * deriv (deriv xiFn) c) * xiFn c +
        deriv xiFn c * (-(3 / 2 : ℂ) * deriv xiFn c)) 0 := by
    simpa only [u, v, mul_zero, add_zero, sub_zero] using hu'.fun_mul hv0
  have h2 : HasDerivAt (fun z => xiFn (c + (3 / 2 : ℂ) * z) * deriv xiFn (c - (3 / 2 : ℂ) * z))
      (((3 / 2 : ℂ) * deriv xiFn c) * deriv xiFn c +
        xiFn c * (-(3 / 2 : ℂ) * deriv (deriv xiFn) c)) 0 := by
    simpa only [u, v, mul_zero, add_zero, sub_zero] using hu0.fun_mul hv'
  have hsub := (h1.fun_sub h2).const_mul (3 / 2 : ℂ)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hF1, hsub.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  ring

private lemma deg2_exact_identity (t : ℝ) :
    let c : ℂ := 1 / 2 + (t : ℂ) * I
    let F : ℂ → ℂ := fun z => xiFn (c + (3 / 2 : ℂ) * z) * xiFn (c - (3 / 2 : ℂ) * z)
    (F 0).re + (iteratedDeriv 2 F 0).re / 2 =
      (xiFn c).re ^ 2 + (9 / 4 : ℝ) * (deriv xiFn c).im ^ 2 +
        (9 / 4 : ℝ) * (xiFn c).re * (iteratedDeriv 2 xiFn c).re := by
  intro c F
  obtain ⟨h0, h1, h2⟩ := xiFn_crit_parity t
  change (xiFn c).im = 0 at h0
  change (deriv xiFn c).re = 0 at h1
  change (iteratedDeriv 2 xiFn c).im = 0 at h2
  have hF0 : (F 0).re = (xiFn c).re ^ 2 := by
    simp only [F, mul_zero, add_zero, sub_zero, Complex.mul_re, h0, sq]
  have hF2 := prod_second_deriv t
  have hF2re : (iteratedDeriv 2 F 0).re =
      (9 / 2 : ℝ) * ((xiFn c).re * (iteratedDeriv 2 xiFn c).re + (deriv xiFn c).im ^ 2) := by
    rw [hF2]
    have h92 : ((9 / 2 : ℂ)) = ((9 / 2 : ℝ) : ℂ) := by norm_num
    rw [h92, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.mul_re, sq, Complex.mul_re, h0, h1, h2]
    ring
  rw [hF0, hF2re]
  ring

/-- Degree-two critical-line Weil positivity restricted to strictly concave-towards-zero
points (`(f c).re * (iteratedDeriv 2 f c).re < 0`) at bounded rational heights `20 < q ≤ 100`. -/
def H1 : Prop :=
  let f := fun s : ℂ => 1 + s * (s - 1) * completedRiemannZeta₀ s
  let F := fun (t : ℝ) (z : ℂ) => f ((1 / 2 + (t : ℂ) * Complex.I) + 3 / 2 * z) *
    f ((1 / 2 + (t : ℂ) * Complex.I) - 3 / 2 * z)
  ∀ q : ℚ, 20 < q → q ≤ 100 →
    (f (1 / 2 + ((q : ℝ) : ℂ) * Complex.I)).re *
      (iteratedDeriv 2 f (1 / 2 + ((q : ℝ) : ℂ) * Complex.I)).re < 0 →
    0 ≤ (F q 0).re + (iteratedDeriv 2 (F q) 0).re / 2

/-- Degree-two critical-line Weil positivity restricted to strictly concave-towards-zero
points (`(f c).re * (iteratedDeriv 2 f c).re < 0`) at asymptotic rational heights `100 < q`. -/
def H2 : Prop :=
  let f := fun s : ℂ => 1 + s * (s - 1) * completedRiemannZeta₀ s
  let F := fun (t : ℝ) (z : ℂ) => f ((1 / 2 + (t : ℂ) * Complex.I) + 3 / 2 * z) *
    f ((1 / 2 + (t : ℂ) * Complex.I) - 3 / 2 * z)
  ∀ q : ℚ, 100 < q →
    (f (1 / 2 + ((q : ℝ) : ℂ) * Complex.I)).re *
      (iteratedDeriv 2 f (1 / 2 + ((q : ℝ) : ℂ) * Complex.I)).re < 0 →
    0 ≤ (F q 0).re + (iteratedDeriv 2 (F q) 0).re / 2

theorem main : H1 → H2 →
    OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R2.H1 := by
  intro h1 h2 q hq
  by_cases hneg :
      (xiFn (1 / 2 + ((q : ℝ) : ℂ) * I)).re *
        (iteratedDeriv 2 xiFn (1 / 2 + ((q : ℝ) : ℂ) * I)).re < 0
  · by_cases hle : q ≤ 100
    · exact h1 q hq hle hneg
    · exact h2 q (lt_of_not_ge hle) hneg
  · have hnonneg : 0 ≤ (xiFn (1 / 2 + ((q : ℝ) : ℂ) * I)).re *
        (iteratedDeriv 2 xiFn (1 / 2 + ((q : ℝ) : ℂ) * I)).re := le_of_not_gt hneg
    have hid := deg2_exact_identity (q : ℝ)
    change 0 ≤ (xiFn ((1 / 2 + ((q : ℝ) : ℂ) * I) + 3 / 2 * 0) *
        xiFn ((1 / 2 + ((q : ℝ) : ℂ) * I) - 3 / 2 * 0)).re +
      (iteratedDeriv 2 (fun z : ℂ => xiFn ((1 / 2 + ((q : ℝ) : ℂ) * I) + 3 / 2 * z) *
        xiFn ((1 / 2 + ((q : ℝ) : ℂ) * I) - 3 / 2 * z)) 0).re / 2
    rw [hid]
    have hsq1 : 0 ≤ (xiFn (1 / 2 + ((q : ℝ) : ℂ) * I)).re ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (deriv xiFn (1 / 2 + ((q : ℝ) : ℂ) * I)).im ^ 2 := sq_nonneg _
    nlinarith

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R2_H1_R1
