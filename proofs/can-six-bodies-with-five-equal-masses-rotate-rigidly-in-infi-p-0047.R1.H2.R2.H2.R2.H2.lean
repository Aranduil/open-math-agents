import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of `can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2.R2.H2.R2.H2`

One-radius centered case for six bodies with masses `(1, 1, 1, 1, 1, μ)`:
if `q 5 = 0` and all five unit-mass bodies lie on a common circle around the origin,
then `‖r 0 - r 1‖ ^ 2` is locally constant on `K = {r | IsCentralConfig μ r ∧ non-collinear ∧ ∀ i, ‖r i - r 5‖ ^ 2 = v i}`
in a neighborhood of `q`.

Method:
1. By the unit moment-of-inertia and center-of-mass conditions, `R = ‖q 0‖` satisfies
   `R ^ 2 = 1 / 5`, and Steiner's parallel-axis identity gives
   `1 = ∑ i, m_i ‖r i - r 5‖ ^ 2 = 1 + (5 + μ) ‖r 5‖ ^ 2` for every `r ∈ K`, forcing `r 5 = 0`
   and `‖r i‖ = R` for all `i < 5`.
2. Taking the tangential (cross-product) component of the central-configuration equation
   eliminates both the centrifugal term `-ω² r_i` and the central force from body `5`, yielding
   `∑_{j ≠ i} Im(conj(u_i) * u_j) / ‖u_j - u_i‖ ^ 3 = 0` for the unit complex numbers
   `u_i = toC (r i) / R`.
3. Sorting the arguments `arg (u_i) ∈ (-π, π]` into `θ_0 < θ_1 < θ_2 < θ_3 < θ_4` gives
   `θ_l - θ_k ∈ (0, 2π)` for all `k < l`, where each term is `±g(θ_l - θ_k)` with
   `g(φ) = -cos(φ/2) / (4 sin(φ/2)^2)`. Since `g'(φ) = (1 + cos(φ/2)^2) / (8 sin(φ/2)^3) > 0`
   on `(0, 2π)`, `g` is strictly increasing on `(0, 2π)`. Pairing the equilibrium equations of
   `θ` and the regular pentagon `α_k = 2πk/5` against `θ - α` yields a sum of 10 nonnegative
   terms `((θ_l - θ_k) - (α_l - α_k)) * (g(θ_l - θ_k) - g(α_l - α_k)) = 0`, forcing
   `θ_l - θ_k = 2π(l - k)/5` for all `k < l`.
4. Thus `‖r 0 - r 1‖ ^ 2` takes values in the two-element set
   `{(4/5) sin(π/5)^2, (4/5) sin(2π/5)^2}` for all `r ∈ K`, hence is constant near `q` by continuity.
-/

namespace OMA.P_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R2_H2

open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Finset Topology

private def toC (x : Vec2) : ℂ := ⟨x 0, x 1⟩

private lemma toC_zero : toC 0 = 0 := by
  apply Complex.ext <;> simp [toC]

private lemma toC_add (x y : Vec2) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

private lemma toC_sub (x y : Vec2) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

private lemma toC_smul (c : ℝ) (x : Vec2) : toC (c • x) = (c : ℂ) * toC x := by
  apply Complex.ext <;> simp [toC]

private lemma toC_sum {ι : Type*} (s : Finset ι) (f : ι → Vec2) :
    toC (∑ i ∈ s, f i) = ∑ i ∈ s, toC (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toC_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, toC_add, ih]

private lemma norm_toC_sq (x : Vec2) : ‖toC x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  simp [toC, Real.norm_eq_abs, sq]

private lemma norm_toC (x : Vec2) : ‖toC x‖ = ‖x‖ := by
  have h1 : 0 ≤ ‖toC x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [norm_toC_sq x]

private lemma mass_lt_five (μ : ℝ) (i : Fin 5) : mass μ i.castSucc = 1 := by
  simp [mass, i.isLt]

private lemma mass_five (μ : ℝ) : mass μ 5 = μ := by
  simp [mass]

/-- The strictly increasing tangential force function `g(φ) = -cos(φ/2) / (4 sin(φ/2)^2)` on `(0, 2π)`. -/
private noncomputable def g (φ : ℝ) : ℝ :=
  -(Real.cos (φ / 2)) / (4 * Real.sin (φ / 2) ^ 2)

private lemma sin_half_pos {φ : ℝ} (h0 : 0 < φ) (h2 : φ < 2 * Real.pi) :
    0 < Real.sin (φ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma g_symm (φ : ℝ) : g (2 * Real.pi - φ) = -g φ := by
  unfold g
  have harg : (2 * Real.pi - φ) / 2 = Real.pi - φ / 2 := by ring
  rw [harg, Real.cos_pi_sub, Real.sin_pi_sub]
  ring

private lemma hasDerivAt_g {φ : ℝ} (h0 : 0 < φ) (h2 : φ < 2 * Real.pi) :
    HasDerivAt g ((1 + Real.cos (φ / 2) ^ 2) / (8 * Real.sin (φ / 2) ^ 3)) φ := by
  have hs_pos : 0 < Real.sin (φ / 2) := sin_half_pos h0 h2
  have hs : Real.sin (φ / 2) ≠ 0 := ne_of_gt hs_pos
  have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) φ := by
    simpa using (hasDerivAt_id φ).div_const 2
  have hc : HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-(Real.sin (φ / 2)) * (1 / 2)) φ := by
    have h := (Real.hasDerivAt_cos (φ / 2)).comp φ hhalf
    exact h
  have hnum : HasDerivAt (fun x : ℝ => -(Real.cos (x / 2))) (Real.sin (φ / 2) * (1 / 2)) φ := by
    have h := hc.neg
    rw [neg_mul, neg_neg] at h
    exact h
  have hden : HasDerivAt (fun x : ℝ => 4 * Real.sin (x / 2) ^ 2)
      (4 * (2 * Real.sin (φ / 2) ^ (2 - 1) * (Real.cos (φ / 2) * (1 / 2)))) φ := by
    have hs1 : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (φ / 2) * (1 / 2)) φ := by
      have h := (Real.hasDerivAt_sin (φ / 2)).comp φ hhalf
      exact h
    exact (hs1.pow 2).const_mul 4
  have hdiv : HasDerivAt g
      ((Real.sin (φ / 2) * (1 / 2) * (4 * Real.sin (φ / 2) ^ 2) -
        -(Real.cos (φ / 2)) * (4 * (2 * Real.sin (φ / 2) ^ (2 - 1) * (Real.cos (φ / 2) * (1 / 2))))) /
       (4 * Real.sin (φ / 2) ^ 2) ^ 2) φ :=
    hnum.div hden (by positivity)
  convert hdiv using 1
  have hsc : Real.sin (φ / 2) ^ 2 + Real.cos (φ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (φ / 2)
  simp only [Nat.reduceSub, pow_one]
  field_simp [hs]
  nlinarith [hsc]

private lemma g_strictMonoOn : StrictMonoOn g (Set.Ioo 0 (2 * Real.pi)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (2 * Real.pi))
  · intro x hx
    exact (hasDerivAt_g hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_g hx.1 hx.2).deriv]
    have hs : 0 < Real.sin (x / 2) := sin_half_pos hx.1 hx.2
    positivity

private lemma diff_mul_g_diff_nonneg {x y : ℝ}
    (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) (hy : y ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 ≤ (x - y) * (g x - g y) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hg : g x < g y := g_strictMonoOn hx hy hlt
    nlinarith
  · simp
  · have hg : g y < g x := g_strictMonoOn hy hx hgt
    nlinarith

private lemma eq_of_diff_mul_g_diff_eq_zero {x y : ℝ}
    (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) (hy : y ∈ Set.Ioo 0 (2 * Real.pi))
    (h0 : (x - y) * (g x - g y) = 0) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hg : g x < g y := g_strictMonoOn hx hy hlt
    nlinarith
  · rfl
  · have hg : g y < g x := g_strictMonoOn hy hx hgt
    nlinarith

private lemma norm_exp_sub_exp {φ : ℝ} (h0 : 0 < φ) (h2 : φ < 2 * Real.pi) :
    ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ = 2 * Real.sin (φ / 2) := by
  have hs : 0 < Real.sin (φ / 2) := sin_half_pos h0 h2
  have hsq : ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (φ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
    have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      have := Real.cos_two_mul' (φ / 2)
      have hsc := Real.sin_sq_add_cos_sq (φ / 2)
      have h2m : 2 * (φ / 2) = φ := by ring
      rw [h2m] at this
      linarith
    have hsc0 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    nlinarith [hcos, hsc0]
  have hnn : 0 ≤ ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  nlinarith

private lemma term_eq_neg_g {a b : ℝ} (h0 : 0 < b - a) (h2 : b - a < 2 * Real.pi) :
    (star (Complex.exp ((a : ℂ) * Complex.I)) * Complex.exp ((b : ℂ) * Complex.I)).im /
      ‖Complex.exp ((b : ℂ) * Complex.I) - Complex.exp ((a : ℂ) * Complex.I)‖ ^ 3 =
    -g (b - a) := by
  have hconj : star (Complex.exp ((a : ℂ) * Complex.I)) = Complex.exp ((-(a : ℂ)) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  have hprod : star (Complex.exp ((a : ℂ) * Complex.I)) * Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) := by
    rw [hconj, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hnorm : ‖Complex.exp ((b : ℂ) * Complex.I) - Complex.exp ((a : ℂ) * Complex.I)‖ =
      2 * Real.sin ((b - a) / 2) := by
    have hfac : Complex.exp ((b : ℂ) * Complex.I) - Complex.exp ((a : ℂ) * Complex.I) =
        Complex.exp ((a : ℂ) * Complex.I) * (Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_exp_sub_exp h0 h2
  rw [hprod, hnorm, Complex.exp_ofReal_mul_I_im]
  unfold g
  have hsin : Real.sin (b - a) = 2 * Real.sin ((b - a) / 2) * Real.cos ((b - a) / 2) := by
    have := Real.sin_two_mul ((b - a) / 2)
    have h2m : 2 * ((b - a) / 2) = b - a := by ring
    rwa [h2m] at this
  have hs : Real.sin ((b - a) / 2) ≠ 0 := ne_of_gt (sin_half_pos h0 h2)
  rw [hsin]
  field_simp [hs]
  ring

private lemma term_eq_pos_g {a b : ℝ} (h0 : 0 < a - b) (h2 : a - b < 2 * Real.pi) :
    (star (Complex.exp ((a : ℂ) * Complex.I)) * Complex.exp ((b : ℂ) * Complex.I)).im /
      ‖Complex.exp ((b : ℂ) * Complex.I) - Complex.exp ((a : ℂ) * Complex.I)‖ ^ 3 =
    g (a - b) := by
  have hsymm : (star (Complex.exp ((a : ℂ) * Complex.I)) * Complex.exp ((b : ℂ) * Complex.I)).im =
      -((star (Complex.exp ((b : ℂ) * Complex.I)) * Complex.exp ((a : ℂ) * Complex.I)).im) := by
    have h := Complex.conj_im (star (Complex.exp ((b : ℂ) * Complex.I)) * Complex.exp ((a : ℂ) * Complex.I))
    have hc : (starRingEnd ℂ) (star (Complex.exp ((b : ℂ) * Complex.I)) * Complex.exp ((a : ℂ) * Complex.I)) =
        star (Complex.exp ((a : ℂ) * Complex.I)) * Complex.exp ((b : ℂ) * Complex.I) := by
      simp [mul_comm]
    rw [hc] at h
    exact h
  rw [hsymm, norm_sub_rev, neg_div, term_eq_neg_g h0 h2, neg_neg]

/-- Five distinct unit complex numbers satisfying the tangential equilibrium equation must form
a regular pentagon, so `‖u 0 - u 1‖ ^ 2` takes one of only two values. -/
private lemma regular_pentagon_dist_sq (u : Fin 5 → ℂ)
    (hnorm : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    (heq : ∀ i : Fin 5,
      ∑ j ∈ (univ : Finset (Fin 5)).erase i, (star (u i) * u j).im / ‖u j - u i‖ ^ 3 = 0) :
    ‖u 0 - u 1‖ ^ 2 = 4 * Real.sin (Real.pi / 5) ^ 2 ∨
    ‖u 0 - u 1‖ ^ 2 = 4 * Real.sin (2 * Real.pi / 5) ^ 2 := by
  let a : Fin 5 → ℝ := fun i => Complex.arg (u i)
  have hu_exp (i : Fin 5) : u i = Complex.exp ((a i : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (u i)
    rw [hnorm i, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have ha_inj : Function.Injective a := by
    intro i j hij
    apply hinj
    rw [hu_exp i, hu_exp j, hij]
  let σ : Equiv.Perm (Fin 5) := Tuple.sort a
  let θ : Fin 5 → ℝ := a ∘ σ
  have hθ_mono : StrictMono θ :=
    (Tuple.monotone_sort a).strictMono_of_injective (ha_inj.comp σ.injective)
  have hθ_range (k : Fin 5) : -Real.pi < θ k ∧ θ k ≤ Real.pi :=
    ⟨Complex.neg_pi_lt_arg (u (σ k)), Complex.arg_le_pi (u (σ k))⟩
  have hdiff_mem {k l : Fin 5} (hkl : k < l) : θ l - θ k ∈ Set.Ioo 0 (2 * Real.pi) := by
    have hlt : θ k < θ l := hθ_mono hkl
    have hk := (hθ_range k).1
    have hl := (hθ_range l).2
    exact ⟨by linarith, by linarith⟩
  -- Rewrite the 5 equilibrium equations in terms of θ and g
  have hbal (k : Fin 5) :
      (∑ l ∈ (univ : Finset (Fin 5)).filter (· < k), g (θ k - θ l)) -
      (∑ l ∈ (univ : Finset (Fin 5)).filter (k < ·), g (θ l - θ k)) = 0 := by
    have h0 := heq (σ k)
    have hbij : (∑ j ∈ (univ : Finset (Fin 5)).erase (σ k),
        (star (u (σ k)) * u j).im / ‖u j - u (σ k)‖ ^ 3) =
      ∑ l ∈ (univ : Finset (Fin 5)).erase k,
        (star (u (σ k)) * u (σ l)).im / ‖u (σ l) - u (σ k)‖ ^ 3 := by
      refine (Finset.sum_nbij' (fun l => σ l) (fun j => σ.symm j) ?_ ?_ ?_ ?_ ?_).symm
      · intro l hl
        refine mem_erase.mpr ⟨fun h => (mem_erase.mp hl).1 (σ.injective h), mem_univ _⟩
      · intro j hj
        refine mem_erase.mpr ⟨fun h => (mem_erase.mp hj).1 (by rw [← h, σ.apply_symm_apply]), mem_univ _⟩
      · intro l _; exact σ.symm_apply_apply l
      · intro j _; exact σ.apply_symm_apply j
      · intro l _; rfl
    rw [hbij] at h0
    have hsplit : (univ : Finset (Fin 5)).erase k =
        (univ : Finset (Fin 5)).filter (· < k) ∪ (univ : Finset (Fin 5)).filter (k < ·) := by
      ext l
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint ((univ : Finset (Fin 5)).filter (· < k))
        ((univ : Finset (Fin 5)).filter (k < ·)) := by
      rw [disjoint_left]
      intro l hl1 hl2
      exact lt_asymm (mem_filter.mp hl1).2 (mem_filter.mp hl2).2
    rw [hsplit, sum_union hdisj] at h0
    have h1 : (∑ l ∈ (univ : Finset (Fin 5)).filter (· < k),
        (star (u (σ k)) * u (σ l)).im / ‖u (σ l) - u (σ k)‖ ^ 3) =
      ∑ l ∈ (univ : Finset (Fin 5)).filter (· < k), g (θ k - θ l) := by
      refine sum_congr rfl fun l hl => ?_
      have hlk : l < k := (mem_filter.mp hl).2
      have hm := hdiff_mem hlk
      rw [hu_exp (σ k), hu_exp (σ l)]
      exact term_eq_pos_g hm.1 hm.2
    have h2 : (∑ l ∈ (univ : Finset (Fin 5)).filter (k < ·),
        (star (u (σ k)) * u (σ l)).im / ‖u (σ l) - u (σ k)‖ ^ 3) =
      -(∑ l ∈ (univ : Finset (Fin 5)).filter (k < ·), g (θ l - θ k)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun l hl => ?_
      have hkl : k < l := (mem_filter.mp hl).2
      have hm := hdiff_mem hkl
      rw [hu_exp (σ k), hu_exp (σ l)]
      exact term_eq_neg_g hm.1 hm.2
    rw [h1, h2] at h0
    linarith
  -- Regular pentagon reference angles α k = 2π k / 5
  let α : Fin 5 → ℝ := fun k => (k.val : ℝ) * (2 * Real.pi / 5)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα_mem {k l : Fin 5} (hkl : k < l) : α l - α k ∈ Set.Ioo 0 (2 * Real.pi) := by
    have hk : k.val < l.val := hkl
    have hl : l.val ≤ 4 := Nat.lt_succ_iff.mp l.isLt
    have hsub : α l - α k = ((l.val - k.val : ℕ) : ℝ) * (2 * Real.pi / 5) := by
      dsimp only [α]
      rw [Nat.cast_sub (le_of_lt hk)]
      ring
    rw [hsub]
    have h1 : (1 : ℝ) ≤ ((l.val - k.val : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ l.val - k.val by omega)
    have h4 : ((l.val - k.val : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show l.val - k.val ≤ 4 by omega)
    exact ⟨by nlinarith, by nlinarith⟩
  -- Explicit equations for the 5 indices of θ and the antisymmetry of g on α
  have heq0 : -(g (θ 1 - θ 0) + g (θ 2 - θ 0) + g (θ 3 - θ 0) + g (θ 4 - θ 0)) = 0 := by
    have h := hbal 0
    have hL : (univ : Finset (Fin 5)).filter (· < (0 : Fin 5)) = ∅ := by decide
    have hR : (univ : Finset (Fin 5)).filter ((0 : Fin 5) < ·) = {1, 2, 3, 4} := by decide
    rw [hL, hR] at h
    simp only [sum_empty, sum_insert, mem_insert, mem_singleton, sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    linarith
  have heq1 : g (θ 1 - θ 0) - (g (θ 2 - θ 1) + g (θ 3 - θ 1) + g (θ 4 - θ 1)) = 0 := by
    have h := hbal 1
    have hL : (univ : Finset (Fin 5)).filter (· < (1 : Fin 5)) = {0} := by decide
    have hR : (univ : Finset (Fin 5)).filter ((1 : Fin 5) < ·) = {2, 3, 4} := by decide
    rw [hL, hR] at h
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    linarith
  have heq2 : (g (θ 2 - θ 0) + g (θ 2 - θ 1)) - (g (θ 3 - θ 2) + g (θ 4 - θ 2)) = 0 := by
    have h := hbal 2
    have hL : (univ : Finset (Fin 5)).filter (· < (2 : Fin 5)) = {0, 1} := by decide
    have hR : (univ : Finset (Fin 5)).filter ((2 : Fin 5) < ·) = {3, 4} := by decide
    rw [hL, hR] at h
    simp only [sum_insert, mem_singleton, sum_singleton,
      Fin.reduceEq, not_false_eq_true] at h
    linarith
  have heq3 : (g (θ 3 - θ 0) + g (θ 3 - θ 1) + g (θ 3 - θ 2)) - g (θ 4 - θ 3) = 0 := by
    have h := hbal 3
    have hL : (univ : Finset (Fin 5)).filter (· < (3 : Fin 5)) = {0, 1, 2} := by decide
    have hR : (univ : Finset (Fin 5)).filter ((3 : Fin 5) < ·) = {4} := by decide
    rw [hL, hR] at h
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    linarith
  have heq4 : g (θ 4 - θ 0) + g (θ 4 - θ 1) + g (θ 4 - θ 2) + g (θ 4 - θ 3) = 0 := by
    have h := hbal 4
    have hL : (univ : Finset (Fin 5)).filter (· < (4 : Fin 5)) = {0, 1, 2, 3} := by decide
    have hR : (univ : Finset (Fin 5)).filter ((4 : Fin 5) < ·) = ∅ := by decide
    rw [hL, hR] at h
    simp only [sum_empty, sum_insert, mem_insert, mem_singleton, sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    linarith
  -- Regular pentagon balance identities via g_symm
  have hc4 : g (α 4 - α 0) = -g (α 1 - α 0) := by
    have : α 4 - α 0 = 2 * Real.pi - (α 1 - α 0) := by dsimp [α]; ring
    rw [this, g_symm]
  have hc3 : g (α 3 - α 0) = -g (α 2 - α 0) := by
    have : α 3 - α 0 = 2 * Real.pi - (α 2 - α 0) := by dsimp [α]; ring
    rw [this, g_symm]
  have hα_step (i j k l : Fin 5) (h : α j - α i = α l - α k) : g (α j - α i) = g (α l - α k) :=
    congrArg g h
  have h12 : g (α 2 - α 1) = g (α 1 - α 0) := hα_step _ _ _ _ (by dsimp [α]; ring)
  have h23 : g (α 3 - α 2) = g (α 1 - α 0) := hα_step _ _ _ _ (by dsimp [α]; ring)
  have h34 : g (α 4 - α 3) = g (α 1 - α 0) := hα_step _ _ _ _ (by dsimp [α]; ring)
  have h13 : g (α 3 - α 1) = g (α 2 - α 0) := hα_step _ _ _ _ (by dsimp [α]; ring)
  have h24 : g (α 4 - α 2) = g (α 2 - α 0) := hα_step _ _ _ _ (by dsimp [α]; ring)
  have h14 : g (α 4 - α 1) = g (α 3 - α 0) := hα_step _ _ _ _ (by dsimp [α]; ring)
  -- The sum of all 10 nonnegative monotonicity terms vanishes!
  let T (i j : Fin 5) : ℝ := ((θ j - θ i) - (α j - α i)) * (g (θ j - θ i) - g (α j - α i))
  have hT_sum : T 0 1 + T 0 2 + T 0 3 + T 0 4 + T 1 2 + T 1 3 + T 1 4 + T 2 3 + T 2 4 + T 3 4 = 0 := by
    dsimp only [T]
    rw [h12, h23, h34, h13, h24, h14, hc3, hc4]
    linear_combination
      (θ 0 - α 0) * heq0 + (θ 1 - α 1) * heq1 + (θ 2 - α 2) * heq2 +
      (θ 3 - α 3) * heq3 + (θ 4 - α 4) * heq4
  have hT_nn (i j : Fin 5) (hij : i < j) : 0 ≤ T i j :=
    diff_mul_g_diff_nonneg (hdiff_mem hij) (hα_mem hij)
  have hT_zero (i j : Fin 5) (hij : i < j) : T i j = 0 := by
    have h01 := hT_nn 0 1 (by decide)
    have h02 := hT_nn 0 2 (by decide)
    have h03 := hT_nn 0 3 (by decide)
    have h04 := hT_nn 0 4 (by decide)
    have h12' := hT_nn 1 2 (by decide)
    have h13' := hT_nn 1 3 (by decide)
    have h14' := hT_nn 1 4 (by decide)
    have h23' := hT_nn 2 3 (by decide)
    have h24' := hT_nn 2 4 (by decide)
    have h34' := hT_nn 3 4 (by decide)
    have hfin (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
      fin_cases x <;> simp
    rcases hfin i with rfl | rfl | rfl | rfl | rfl <;>
    rcases hfin j with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; exact absurd hij (by decide)) | linarith
  have hgap {i j : Fin 5} (hij : i < j) : θ j - θ i = α j - α i :=
    eq_of_diff_mul_g_diff_eq_zero (hdiff_mem hij) (hα_mem hij) (hT_zero i j hij)
  -- Express ‖u 0 - u 1‖^2 using k0 = σ.symm 0, k1 = σ.symm 1
  let k0 : Fin 5 := σ.symm 0
  let k1 : Fin 5 := σ.symm 1
  have hk_ne : k0 ≠ k1 := fun h => by
    have := congrArg σ h
    simp [k0, k1] at this
  have hdist_eq (i j : Fin 5) (hij : i < j) :
      ‖u (σ j) - u (σ i)‖ ^ 2 = 4 * Real.sin ((α j - α i) / 2) ^ 2 := by
    rw [hu_exp (σ j), hu_exp (σ i)]
    have hm := hdiff_mem hij
    have hfac : Complex.exp ((θ j : ℂ) * Complex.I) - Complex.exp ((θ i : ℂ) * Complex.I) =
        Complex.exp ((θ i : ℂ) * Complex.I) *
          (Complex.exp (((θ j - θ i : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hnorm' : ‖Complex.exp ((θ j : ℂ) * Complex.I) - Complex.exp ((θ i : ℂ) * Complex.I)‖ =
        2 * Real.sin ((θ j - θ i) / 2) := by
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact norm_exp_sub_exp hm.1 hm.2
    change ‖Complex.exp ((θ j : ℂ) * Complex.I) - Complex.exp ((θ i : ℂ) * Complex.I)‖ ^ 2 = _
    rw [hnorm', hgap hij]
    ring
  have htwo_vals (i j : Fin 5) (hij : i < j) :
      4 * Real.sin ((α j - α i) / 2) ^ 2 = 4 * Real.sin (Real.pi / 5) ^ 2 ∨
      4 * Real.sin ((α j - α i) / 2) ^ 2 = 4 * Real.sin (2 * Real.pi / 5) ^ 2 := by
    have hk : i.val < j.val := hij
    have hj : j.val < 5 := j.isLt
    have hsub : (α j - α i) / 2 = ((j.val - i.val : ℕ) : ℝ) * (Real.pi / 5) := by
      dsimp only [α]
      rw [Nat.cast_sub (le_of_lt hk)]
      ring
    rw [hsub]
    have hcases : j.val - i.val = 1 ∨ j.val - i.val = 2 ∨ j.val - i.val = 3 ∨ j.val - i.val = 4 := by
      omega
    rcases hcases with hd | hd | hd | hd
    · left; rw [hd]; norm_num
    · right; rw [hd]
      have h2 : ((2 : ℕ) : ℝ) * (Real.pi / 5) = 2 * Real.pi / 5 := by push_cast; ring
      rw [h2]
    · right; rw [hd]
      have h3 : ((3 : ℕ) : ℝ) * (Real.pi / 5) = Real.pi - 2 * Real.pi / 5 := by push_cast; ring
      rw [h3, Real.sin_pi_sub]
    · left; rw [hd]
      have h4 : ((4 : ℕ) : ℝ) * (Real.pi / 5) = Real.pi - Real.pi / 5 := by push_cast; ring
      rw [h4, Real.sin_pi_sub]
  have h01 : ‖u 0 - u 1‖ ^ 2 = ‖u (σ k0) - u (σ k1)‖ ^ 2 := by simp [k0, k1]
  rw [h01]
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · rw [norm_sub_rev, hdist_eq k0 k1 hlt]
    exact htwo_vals k0 k1 hlt
  · rw [hdist_eq k1 k0 hgt]
    exact htwo_vals k1 k0 hgt

/-- For any centered equiradial central configuration with `q 5 = 0` and `‖q i‖ = R` for `i < 5`,
`‖q 0 - q 1‖ ^ 2` belongs to `{(4/5) sin(π/5)^2, (4/5) sin(2π/5)^2}`. -/
private lemma equiradial_dist_sq_mem {μ : ℝ} {r : Fin 6 → Vec2}
    (hr : IsCentralConfig μ r) (hr5 : r 5 = 0) (hrR : ∀ i : Fin 5, ‖r i.castSucc‖ ^ 2 = 1 / 5) :
    ‖r 0 - r 1‖ ^ 2 = (4 / 5) * Real.sin (Real.pi / 5) ^ 2 ∨
    ‖r 0 - r 1‖ ^ 2 = (4 / 5) * Real.sin (2 * Real.pi / 5) ^ 2 := by
  obtain ⟨hinj, _, _, ω, _, hcc⟩ := hr
  let R : ℝ := Real.sqrt (1 / 5)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by norm_num)
  have hR_sq : R ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  have hr_norm (i : Fin 5) : ‖r i.castSucc‖ = R := by
    have h1 : 0 ≤ ‖r i.castSucc‖ := norm_nonneg _
    nlinarith [hrR i, hR_sq, hR_pos]
  let u : Fin 5 → ℂ := fun i => toC (r i.castSucc) / (R : ℂ)
  have hu_norm (i : Fin 5) : ‖u i‖ = 1 := by
    dsimp only [u]
    rw [norm_div, norm_toC, hr_norm i, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos),
      div_self (ne_of_gt hR_pos)]
  have hu_inj : Function.Injective u := by
    intro i j hij
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
    have htoC : toC (r i.castSucc) = toC (r j.castSucc) := (div_left_inj' hR0).mp hij
    have hvec : r i.castSucc = r j.castSucc := by
      ext k
      fin_cases k
      · exact congrArg Complex.re htoC
      · exact congrArg Complex.im htoC
    exact Fin.castSucc_injective 5 (hinj hvec)
  have hu_eq (i : Fin 5) :
      ∑ j ∈ (univ : Finset (Fin 5)).erase i, (star (u i) * u j).im / ‖u j - u i‖ ^ 3 = 0 := by
    have hci := hcc i.castSucc
    have h5_mem : (5 : Fin 6) ∈ (univ : Finset (Fin 6)).erase i.castSucc :=
      mem_erase.mpr ⟨Fin.castSucc_ne_last i |>.symm, mem_univ _⟩
    have hsplit : (∑ j ∈ (univ : Finset (Fin 6)).erase i.castSucc,
          (mass μ j / ‖r j - r i.castSucc‖ ^ 3) • (r j - r i.castSucc)) =
        (mass μ 5 / ‖r 5 - r i.castSucc‖ ^ 3) • (r 5 - r i.castSucc) +
        ∑ j ∈ (univ : Finset (Fin 5)).erase i,
          (1 / ‖r j.castSucc - r i.castSucc‖ ^ 3) • (r j.castSucc - r i.castSucc) := by
      rw [← Finset.add_sum_erase _ _ h5_mem]
      congr 1
      refine (Finset.sum_nbij' (fun j : Fin 5 => j.castSucc)
        (fun j : Fin 6 => if h : j.val < 5 then ⟨j.val, h⟩ else 0) ?_ ?_ ?_ ?_ ?_).symm
      · intro j hj
        refine mem_erase.mpr ⟨Fin.castSucc_ne_last j, mem_erase.mpr ⟨?_, mem_univ _⟩⟩
        exact fun h => (mem_erase.mp hj).1 (Fin.castSucc_injective 5 h)
      · intro j hj
        have hj5 : j.val ≠ 5 := fun h => (mem_erase.mp hj).1 (Fin.ext h)
        have hjlt : j.val < 5 := by have := j.isLt; omega
        have hji : j ≠ i.castSucc := (mem_erase.mp (mem_erase.mp hj).2).1
        refine mem_erase.mpr ⟨?_, mem_univ _⟩
        simp only [dif_pos hjlt]
        intro h; apply hji; apply Fin.ext; exact congrArg (fun x : Fin 5 => x.val) h
      · intro j _; simp [j.isLt]
      · intro j hj
        have hj5 : j.val ≠ 5 := fun h => (mem_erase.mp hj).1 (Fin.ext h)
        have hjlt : j.val < 5 := by have := j.isLt; omega
        simp only [dif_pos hjlt]; ext; rfl
      · intro j _; rw [mass_lt_five]
    rw [hsplit, hr5, zero_sub, mass_five, norm_neg, hr_norm i, smul_neg] at hci
    have hsum_eq : (∑ j ∈ (univ : Finset (Fin 5)).erase i,
          (1 / ‖r j.castSucc - r i.castSucc‖ ^ 3) • (r j.castSucc - r i.castSucc)) =
        (μ / R ^ 3 - ω ^ 2) • r i.castSucc := by
      rw [sub_smul]
      have htmp : -((μ / R ^ 3) • r i.castSucc) +
          (∑ j ∈ (univ : Finset (Fin 5)).erase i,
            (1 / ‖r j.castSucc - r i.castSucc‖ ^ 3) • (r j.castSucc - r i.castSucc)) =
          -(ω ^ 2 • r i.castSucc) := by
        simpa [neg_smul] using hci
      have hadd := congrArg (fun v => (μ / R ^ 3) • r i.castSucc + v) htmp
      rw [← add_assoc, add_neg_cancel, zero_add] at hadd
      rw [hadd]
      abel
    have hC := congrArg (fun v => (star (toC (r i.castSucc)) * toC v).im) hsum_eq
    rw [toC_smul, toC_sum, mul_sum, Complex.im_sum] at hC
    have hrhs : (star (toC (r i.castSucc)) * (((μ / R ^ 3 - ω ^ 2 : ℝ) : ℂ) * toC (r i.castSucc))).im = 0 := by
      have hmul : star (toC (r i.castSucc)) * (((μ / R ^ 3 - ω ^ 2 : ℝ) : ℂ) * toC (r i.castSucc)) =
          (((μ / R ^ 3 - ω ^ 2) * ‖toC (r i.castSucc)‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : toC (r i.castSucc) * star (toC (r i.castSucc)) = ((‖toC (r i.castSucc)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
        calc
          star (toC (r i.castSucc)) * (((μ / R ^ 3 - ω ^ 2 : ℝ) : ℂ) * toC (r i.castSucc))
              = ((μ / R ^ 3 - ω ^ 2 : ℝ) : ℂ) * (toC (r i.castSucc) * star (toC (r i.castSucc))) := by ring
          _ = ((μ / R ^ 3 - ω ^ 2 : ℝ) : ℂ) * ((‖toC (r i.castSucc)‖ ^ 2 : ℝ) : ℂ) := by rw [h1]
          _ = (((μ / R ^ 3 - ω ^ 2) * ‖toC (r i.castSucc)‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hmul, Complex.ofReal_im]
    rw [hrhs] at hC
    have hterm (j : Fin 5) :
        (star (toC (r i.castSucc)) *
          toC ((1 / ‖r j.castSucc - r i.castSucc‖ ^ 3) • (r j.castSucc - r i.castSucc))).im =
        (1 / R) * ((star (u i) * u j).im / ‖u j - u i‖ ^ 3) := by
      rw [toC_smul, toC_sub]
      have hsc : (star (toC (r i.castSucc)) *
            (((1 / ‖r j.castSucc - r i.castSucc‖ ^ 3 : ℝ) : ℂ) *
              (toC (r j.castSucc) - toC (r i.castSucc)))).im =
          (1 / ‖r j.castSucc - r i.castSucc‖ ^ 3) *
            (star (toC (r i.castSucc)) * toC (r j.castSucc)).im := by
        have hself : (star (toC (r i.castSucc)) * toC (r i.castSucc)).im = 0 := by
          have : star (toC (r i.castSucc)) * toC (r i.castSucc) = ((‖toC (r i.castSucc)‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj']; push_cast; rfl
          rw [this, Complex.ofReal_im]
        have hre : (star (toC (r i.castSucc)) *
            (((1 / ‖r j.castSucc - r i.castSucc‖ ^ 3 : ℝ) : ℂ) *
              (toC (r j.castSucc) - toC (r i.castSucc)))) =
            ((1 / ‖r j.castSucc - r i.castSucc‖ ^ 3 : ℝ) : ℂ) *
              (star (toC (r i.castSucc)) * toC (r j.castSucc) -
               star (toC (r i.castSucc)) * toC (r i.castSucc)) := by ring
        rw [hre, Complex.im_ofReal_mul, Complex.sub_im, hself, sub_zero]
      rw [hsc]
      have hnum : (star (u i) * u j).im =
          (star (toC (r i.castSucc)) * toC (r j.castSucc)).im / R ^ 2 := by
        dsimp only [u]
        have hR' : star (R : ℂ) = (R : ℂ) := by simp
        have hfac : star (toC (r i.castSucc) / (R : ℂ)) * (toC (r j.castSucc) / (R : ℂ)) =
            ((1 / R ^ 2 : ℝ) : ℂ) * (star (toC (r i.castSucc)) * toC (r j.castSucc)) := by
          rw [star_div₀, hR']
          push_cast
          field_simp [ne_of_gt hR_pos]
        rw [hfac, Complex.im_ofReal_mul]
        ring
      have hden : ‖u j - u i‖ = ‖r j.castSucc - r i.castSucc‖ / R := by
        dsimp only [u]
        rw [← sub_div, norm_div, ← toC_sub, norm_toC, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hR_pos)]
      rw [hnum, hden]
      have hRne : R ≠ 0 := ne_of_gt hR_pos
      field_simp [hRne]
    simp_rw [hterm, ← mul_sum] at hC
    exact (mul_eq_zero.mp hC).resolve_left (by positivity)
  have hpent := regular_pentagon_dist_sq u hu_norm hu_inj hu_eq
  have hdist01 : ‖r 0 - r 1‖ ^ 2 = (1 / 5) * ‖u 0 - u 1‖ ^ 2 := by
    have h0 : ‖u 0 - u 1‖ = ‖r 0 - r 1‖ / R := by
      dsimp only [u]
      change ‖toC (r 0) / (R : ℂ) - toC (r 1) / (R : ℂ)‖ = _
      rw [← sub_div, norm_div, ← toC_sub, norm_toC, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hR_pos)]
    rw [h0, div_pow, hR_sq]
    ring
  rw [hdist01]
  rcases hpent with h1 | h2
  · left; rw [h1]; ring
  · right; rw [h2]; ring

theorem solution :
    OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R2.H2 := by
  intro μ hμ _ v K q hq hq5 hunif
  -- Determine R^2 = 1/5 from q
  have hv_eq (i : Fin 5) : v i.castSucc = ‖q 0‖ ^ 2 := by
    have h1 := hq.2.2 i.castSucc
    rw [hq5, sub_zero] at h1
    rw [← h1, hunif i.castSucc 0 (Fin.castSucc_ne_last i) (by decide)]
  have hq0_sq : ‖q 0‖ ^ 2 = 1 / 5 := by
    have hI := hq.1.2.2.1
    rw [Fin.sum_univ_six] at hI
    have h1 : ‖q 1‖ = ‖q 0‖ := hunif 1 0 (by decide) (by decide)
    have h2 : ‖q 2‖ = ‖q 0‖ := hunif 2 0 (by decide) (by decide)
    have h3 : ‖q 3‖ = ‖q 0‖ := hunif 3 0 (by decide) (by decide)
    have h4 : ‖q 4‖ = ‖q 0‖ := hunif 4 0 (by decide) (by decide)
    simp only [mass, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
      show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl, hq5, norm_zero,
      h1, h2, h3, h4] at hI
    norm_num at hI
    linarith
  have hv_val (i : Fin 5) : v i.castSucc = 1 / 5 := (hv_eq i).trans hq0_sq
  -- For EVERY r ∈ K, Steiner's parallel-axis theorem forces r 5 = 0 and ‖r i‖^2 = 1/5 for i < 5
  have hr_props {r : Fin 6 → Vec2} (hr : r ∈ K) :
      r 5 = 0 ∧ ∀ i : Fin 5, ‖r i.castSucc‖ ^ 2 = 1 / 5 := by
    have hcm := hr.1.2.1
    have hI := hr.1.2.2.1
    have hdist := hr.2.2
    have hlhs : ∑ i : Fin 6, mass μ i * ‖r i - r 5‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_six]
      have h0 : ‖r 0 - r 5‖ ^ 2 = 1 / 5 := (hdist 0).trans (hv_val 0)
      have h1 : ‖r 1 - r 5‖ ^ 2 = 1 / 5 := (hdist 1).trans (hv_val 1)
      have h2 : ‖r 2 - r 5‖ ^ 2 = 1 / 5 := (hdist 2).trans (hv_val 2)
      have h3 : ‖r 3 - r 5‖ ^ 2 = 1 / 5 := (hdist 3).trans (hv_val 3)
      have h4 : ‖r 4 - r 5‖ ^ 2 = 1 / 5 := (hdist 4).trans (hv_val 4)
      simp only [mass, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
        show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl, sub_self, norm_zero,
        h0, h1, h2, h3, h4]
      norm_num
    have hsteiner : ∑ i : Fin 6, mass μ i * ‖r i - r 5‖ ^ 2 = 1 + (5 + μ) * ‖r 5‖ ^ 2 := by
      have hexp (i : Fin 6) : mass μ i * ‖r i - r 5‖ ^ 2 =
          mass μ i * ‖r i‖ ^ 2 - 2 * inner ℝ (mass μ i • r i) (r 5) + mass μ i * ‖r 5‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_left]
        simp only [RCLike.conj_to_real]
        ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, hcm, inner_zero_left,
        mul_zero, sub_zero, hI, ← sum_mul]
      have hmass_sum : ∑ i : Fin 6, mass μ i = 5 + μ := by
        rw [Fin.sum_univ_six]
        simp only [mass, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
          show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl]
        norm_num
      rw [hmass_sum]
    have hr5_sq : ‖r 5‖ ^ 2 = 0 := by nlinarith [hlhs, hsteiner, hμ]
    have hr5 : r 5 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hr5_sq)
    refine ⟨hr5, fun i => ?_⟩
    have hi := hdist i.castSucc
    rw [hr5, sub_zero] at hi
    exact hi.trans (hv_val i)
  -- Two possible distinct values d1 < d2
  let d1 : ℝ := (4 / 5) * Real.sin (Real.pi / 5) ^ 2
  let d2 : ℝ := (4 / 5) * Real.sin (2 * Real.pi / 5) ^ 2
  have hd_lt : d1 < d2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hs1 : 0 < Real.sin (Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hlt : Real.sin (Real.pi / 5) < Real.sin (2 * Real.pi / 5) :=
      Real.strictMonoOn_sin
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    dsimp only [d1, d2]
    nlinarith
  have hmem {r : Fin 6 → Vec2} (hr : r ∈ K) :
      ‖r 0 - r 1‖ ^ 2 = d1 ∨ ‖r 0 - r 1‖ ^ 2 = d2 := by
    obtain ⟨hr5, hrR⟩ := hr_props hr
    exact equiradial_dist_sq_mem hr.1 hr5 hrR
  -- Continuity of r ↦ ‖r 0 - r 1‖ ^ 2 at q forces local constancy
  let f : (Fin 6 → Vec2) → ℝ := fun r => ‖r 0 - r 1‖ ^ 2
  have hq_mem : f q = d1 ∨ f q = d2 := hmem hq
  have hf_cont : Continuous f := by fun_prop
  have hopen : ∀ᶠ r in 𝓝 q, |f r - f q| < d2 - d1 :=
    (hf_cont.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (f q) (sub_pos.mpr hd_lt))).mono
      fun r hr => by simpa [Real.dist_eq] using hr
  filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with r hr_close hrK
  have hr_mem : f r = d1 ∨ f r = d2 := hmem hrK
  rcases hq_mem with hq1 | hq2 <;> rcases hr_mem with hr1 | hr2
  · exact hr1.trans hq1.symm
  · exfalso; change |f r - f q| < d2 - d1 at hr_close
    rw [hr2, hq1, abs_of_pos (sub_pos.mpr hd_lt)] at hr_close; linarith
  · exfalso; change |f r - f q| < d2 - d1 at hr_close
    rw [hr1, hq2, abs_of_neg (by linarith)] at hr_close; linarith
  · exact hr2.trans hq2.symm

end OMA.P_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R2_H2

theorem OMA.solution :
    OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R2.H2 :=
  OMA.P_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R2_H2.solution
