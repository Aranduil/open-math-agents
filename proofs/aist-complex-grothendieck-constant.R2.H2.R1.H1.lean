import OMAReductions.R_aist_complex_grothendieck_constant_R2_H2_R1
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Basic

/-
Proof of `OMA.R_aist_complex_grothendieck_constant_R2_H2_R1.H1`:
Complex Grothendieck upper bound in Hilbert dimension `d = 2` with explicit rational constant
`K = 107 / 77 < 1404898554746 / 10 ^ 12`.

Method:
An exact SU(2)-invariant bilinear Gaussian representation on `ℂ × ℂ` with zero higher-harmonic
tail. For unit vectors `x, y ∈ ℂ²` and `u(v) = v / ‖v‖`, we define bounded functions `F, G : ℂ → ℂ`
with `‖F‖ ≤ 1` and `‖G‖ ≤ 1` on the unit disk:
  * `G(c) = (11 / 12) * c * (2 - ‖c‖²)` (degree-3 polynomial killing all SU(2) harmonics `k ≥ 2`),
  * `F(a) = f(‖a‖²) * (a / ‖a‖)` with piecewise-constant rational weight `f(t) = -1413/1712` on
    `t ≤ 4/25` and `1` on `t > 4/25`, chosen so `∫₀¹ f(t) √t (t - 2/3) dt = 0` (killing the `k = 1`
    harmonic).
By SU(2) invariance (`LinearIsometryEquiv.measurePreserving`), a 4-point discrete phase average
`(v₀, v₁) ↦ (v₀, I^k v₁)`, and 2D polar reduction to Beta(1, 1),
  `∫_{ℂ×ℂ} exp(-‖v‖²) F(⟨x, u(v)⟩) G(⟨u(v), y⟩) dv = π² * (77 / 107) * ⟨x, y⟩`.
Maximizing `‖∑ aᵢⱼ sᵢ tⱼ‖` over the compact torus `(S¹)^m × (S¹)^n` via 1-coordinate extreme-point
alignment yields `K = 107 / 77 < 1404898554746 / 10 ^ 12`.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.ComplexGrothendieckDim2H1

open MeasureTheory Set Filter
open scoped BigOperators

/- Section 1: Extreme-point reduction on the complex unit disk -/

private lemma exists_unit_norm_ge_add_mul (c₀ c₁ z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ‖c₀ + c₁ * z‖ ≤ ‖c₀ + c₁ * w‖ := by
  by_cases h0 : c₀ = 0
  · refine ⟨1, by simp, ?_⟩
    subst h0
    calc ‖(0 : ℂ) + c₁ * z‖ = ‖c₁‖ * ‖z‖ := by simp
      _ ≤ ‖c₁‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ = ‖(0 : ℂ) + c₁ * 1‖ := by simp
  · by_cases h1 : c₁ = 0
    · refine ⟨1, by simp, ?_⟩
      subst h1; simp
    · have h0n : (0 : ℝ) < ‖c₀‖ := norm_pos_iff.mpr h0
      have h1n : (0 : ℝ) < ‖c₁‖ := norm_pos_iff.mpr h1
      let w : ℂ := (c₀ / (‖c₀‖ : ℂ)) * starRingEnd ℂ (c₁ / (‖c₁‖ : ℂ))
      have hw : ‖w‖ = 1 := by
        simp [w, Complex.norm_real, div_self h0n.ne', div_self h1n.ne']
      have hc1w : c₁ * w = ((‖c₁‖ : ℝ) : ℂ) * (c₀ / (‖c₀‖ : ℂ)) := by
        have hmul : c₁ * starRingEnd ℂ c₁ = ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h1c : ((‖c₁‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1n.ne'
        calc c₁ * w = (c₁ * starRingEnd ℂ c₁ / (‖c₁‖ : ℂ)) * (c₀ / (‖c₀‖ : ℂ)) := by
              simp only [w, map_div₀, Complex.conj_ofReal]; ring
          _ = (((‖c₁‖ ^ 2 : ℝ) : ℂ) / (‖c₁‖ : ℂ)) * (c₀ / (‖c₀‖ : ℂ)) := by rw [hmul]
          _ = ((‖c₁‖ : ℝ) : ℂ) * (c₀ / (‖c₀‖ : ℂ)) := by
              push_cast; field_simp [h1c]
      have hsum : c₀ + c₁ * w = (((‖c₀‖ + ‖c₁‖ : ℝ) : ℂ)) * (c₀ / (‖c₀‖ : ℂ)) := by
        rw [hc1w]
        have h0c : ((‖c₀‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0n.ne'
        push_cast
        field_simp [h0c]
      have hnorm : ‖c₀ + c₁ * w‖ = ‖c₀‖ + ‖c₁‖ := by
        rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          norm_div, Complex.norm_real, Real.norm_of_nonneg h0n.le, div_self h0n.ne', mul_one]
      refine ⟨w, hw, ?_⟩
      rw [hnorm]
      have htri : ‖c₀ + c₁ * z‖ ≤ ‖c₀‖ + ‖c₁‖ * ‖z‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_mul])
      have hmul : ‖c₁‖ * ‖z‖ ≤ ‖c₁‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      linarith

private lemma exists_unit_vec_ge_linear {n : ℕ} (b : Fin n → ℂ) (s : Fin n → ℂ)
    (hs : ∀ i, ‖s i‖ ≤ 1) :
    ∃ s' : Fin n → ℂ, (∀ i, ‖s' i‖ = 1) ∧ ‖∑ i, b i * s i‖ ≤ ‖∑ i, b i * s' i‖ := by
  have hstep : ∀ k : ℕ, k ≤ n →
      ∃ s' : Fin n → ℂ, (∀ i : Fin n, i.val < k → ‖s' i‖ = 1) ∧
        (∀ i : Fin n, ‖s' i‖ ≤ 1) ∧
        ‖∑ i, b i * s i‖ ≤ ‖∑ i, b i * s' i‖ := by
    intro k hk
    induction k with
    | zero => exact ⟨s, fun _ hi => by omega, hs, le_rfl⟩
    | succ k ih =>
      obtain ⟨s', hlt, hle, hnorm⟩ := ih (by omega)
      let i0 : Fin n := ⟨k, hk⟩
      let c₀ : ℂ := ∑ i ∈ Finset.univ.erase i0, b i * s' i
      have hdecomp : ∀ u : ℂ,
          (∑ i, b i * Function.update s' i0 u i) = c₀ + b i0 * u := by
        intro u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        rw [Function.update_self, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hs'eq : (∑ i, b i * s' i) = c₀ + b i0 * s' i0 := by
        have := hdecomp (s' i0)
        simpa [Function.update_eq_self] using this
      obtain ⟨w, hw1, hwle⟩ := exists_unit_norm_ge_add_mul c₀ (b i0) (s' i0) (hle i0)
      refine ⟨Function.update s' i0 w, ?_, ?_, ?_⟩
      · intro i hi
        by_cases h : i = i0
        · subst h; simp [hw1]
        · rw [Function.update_of_ne h]
          exact hlt i (by
            have : i.val ≠ k := fun heq => h (Fin.ext heq)
            omega)
      · intro i
        by_cases h : i = i0
        · subst h; simp [hw1]
        · rw [Function.update_of_ne h]; exact hle i
      · calc ‖∑ i, b i * s i‖ ≤ ‖∑ i, b i * s' i‖ := hnorm
          _ = ‖c₀ + b i0 * s' i0‖ := by rw [hs'eq]
          _ ≤ ‖c₀ + b i0 * w‖ := hwle
          _ = ‖∑ i, b i * Function.update s' i0 w i‖ := by rw [hdecomp w]
  obtain ⟨s', hlt, _, hnorm⟩ := hstep n le_rfl
  exact ⟨s', fun i => hlt i i.isLt, hnorm⟩

private lemma exists_unit_pair_ge_bilinear {m n : ℕ} (a : Fin m → Fin n → ℂ)
    (s : Fin m → ℂ) (t : Fin n → ℂ) (hs : ∀ i, ‖s i‖ ≤ 1) (ht : ∀ j, ‖t j‖ ≤ 1) :
    ∃ s' : Fin m → ℂ, ∃ t' : Fin n → ℂ, (∀ i, ‖s' i‖ = 1) ∧ (∀ j, ‖t' j‖ = 1) ∧
      ‖∑ i, ∑ j, a i j * s i * t j‖ ≤ ‖∑ i, ∑ j, a i j * s' i * t' j‖ := by
  have h1 : (∑ i, ∑ j, a i j * s i * t j) = ∑ i, (∑ j, a i j * t j) * s i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨s', hs', hle1⟩ := exists_unit_vec_ge_linear (fun i => ∑ j, a i j * t j) s hs
  have h2 : ∀ u : Fin n → ℂ,
      (∑ i, ∑ j, a i j * s' i * u j) = ∑ j, (∑ i, a i j * s' i) * u j := by
    intro u
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  have h1' : (∑ i, (∑ j, a i j * t j) * s' i) = ∑ j, (∑ i, a i j * s' i) * t j := by
    rw [← h2 t]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨t', ht', hle2⟩ := exists_unit_vec_ge_linear (fun j => ∑ i, a i j * s' i) t ht
  refine ⟨s', t', hs', ht', ?_⟩
  calc ‖∑ i, ∑ j, a i j * s i * t j‖ = ‖∑ i, (∑ j, a i j * t j) * s i‖ := by rw [h1]
    _ ≤ ‖∑ i, (∑ j, a i j * t j) * s' i‖ := hle1
    _ = ‖∑ j, (∑ i, a i j * s' i) * t j‖ := by rw [h1']
    _ ≤ ‖∑ j, (∑ i, a i j * s' i) * t' j‖ := hle2
    _ = ‖∑ i, ∑ j, a i j * s' i * t' j‖ := by rw [h2 t']

/- Section 2: Explicit rational rounding functions `F_fn`, `G_fn` and norm bounds -/

private noncomputable def f_rad (t : ℝ) : ℝ :=
  if t ≤ 4 / 25 then -(1413 / 1712 : ℝ) else 1

private noncomputable def F_fn (a : ℂ) : ℂ :=
  if a = 0 then 0 else ((f_rad (‖a‖ ^ 2) : ℝ) : ℂ) * (a / ((‖a‖ : ℝ) : ℂ))

private noncomputable def G_fn (c : ℂ) : ℂ :=
  (11 / 12 : ℂ) * c * (2 - ((‖c‖ ^ 2 : ℝ) : ℂ))

private noncomputable def radSq (v : ℂ × ℂ) : ℝ := ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2

private noncomputable def rad (v : ℂ × ℂ) : ℝ := Real.sqrt (radSq v)

private noncomputable def unitVec (v : ℂ × ℂ) : ℂ × ℂ :=
  if v = 0 then (0, 0) else (v.1 / ((rad v : ℝ) : ℂ), v.2 / ((rad v : ℝ) : ℂ))

private def ip (x : Fin 2 → ℂ) (u : ℂ × ℂ) : ℂ :=
  starRingEnd ℂ (x 0) * u.1 + starRingEnd ℂ (x 1) * u.2

private def ipR (u : ℂ × ℂ) (y : Fin 2 → ℂ) : ℂ :=
  starRingEnd ℂ u.1 * y 0 + starRingEnd ℂ u.2 * y 1

private lemma continuous_radSq : Continuous radSq := by
  unfold radSq
  fun_prop

private lemma measurable_radSq : Measurable radSq :=
  continuous_radSq.measurable

private lemma norm_F_fn_le_one (a : ℂ) : ‖F_fn a‖ ≤ 1 := by
  unfold F_fn
  split_ifs with ha
  · simp
  · have hpos : (0 : ℝ) < ‖a‖ := norm_pos_iff.mpr ha
    rw [norm_mul, Complex.norm_real, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      div_self hpos.ne', mul_one, Real.norm_eq_abs]
    unfold f_rad
    split_ifs <;> norm_num

private lemma norm_G_fn_le_one {c : ℂ} (hc : ‖c‖ ≤ 1) : ‖G_fn c‖ ≤ 1 := by
  set t : ℝ := ‖c‖ ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := by nlinarith [norm_nonneg c]
  have h2t : 0 ≤ 2 - t := by linarith
  have hnorm : ‖G_fn c‖ = (11 / 12 : ℝ) * ‖c‖ * (2 - t) := by
    unfold G_fn
    have h2c : (2 : ℂ) - ((t : ℝ) : ℂ) = (((2 - t : ℝ) : ℂ)) := by push_cast; ring
    have h11 : (11 / 12 : ℂ) = (((11 / 12 : ℝ) : ℂ)) := by push_cast; rfl
    rw [h2c, h11, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg h2t]
  have hsq : ‖G_fn c‖ ^ 2 ≤ 1 := by
    rw [hnorm]
    have hkey : 27 * t * (2 - t) ^ 2 ≤ 32 := by
      have hfac : 32 - 27 * t * (2 - t) ^ 2 = (2 - 3 * t) ^ 2 * (8 - 3 * t) := by ring
      have hpos : 0 ≤ (2 - 3 * t) ^ 2 * (8 - 3 * t) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have hsq_eq : ((11 / 12 : ℝ) * ‖c‖ * (2 - t)) ^ 2 = (121 / 144 : ℝ) * (t * (2 - t) ^ 2) := by
      simp only [t]; ring
    rw [hsq_eq]
    nlinarith
  nlinarith [norm_nonneg (G_fn c)]

private lemma radSq_pos_of_ne_zero {v : ℂ × ℂ} (hv : v ≠ 0) : 0 < radSq v := by
  unfold radSq
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
    have : 0 < ‖v.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h2)
    linarith [sq_nonneg ‖v.1‖]
  · have : 0 < ‖v.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
    linarith [sq_nonneg ‖v.2‖]

private lemma radSq_unitVec_le_one (v : ℂ × ℂ) : radSq (unitVec v) ≤ 1 := by
  unfold unitVec
  split_ifs with hv
  · simp [radSq]
  · have hpos : 0 < radSq v := radSq_pos_of_ne_zero hv
    have hrpos : 0 < rad v := Real.sqrt_pos.mpr hpos
    have hrsq : rad v ^ 2 = radSq v := Real.sq_sqrt hpos.le
    unfold radSq at hpos hrsq ⊢
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
    rw [div_pow, div_pow, ← add_div, hrsq, div_self hpos.ne']

private lemma norm_ipR_unitVec_le_one (v : ℂ × ℂ) (y : Fin 2 → ℂ)
    (hy : ∑ k, ‖y k‖ ^ 2 = 1) : ‖ipR (unitVec v) y‖ ≤ 1 := by
  have hy2 : ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hy
  have hu2 : ‖(unitVec v).1‖ ^ 2 + ‖(unitVec v).2‖ ^ 2 ≤ 1 := radSq_unitVec_le_one v
  have hcs : ‖ipR (unitVec v) y‖ ^ 2 ≤ 1 := by
    have htri : ‖ipR (unitVec v) y‖ ≤ ‖(unitVec v).1‖ * ‖y 0‖ + ‖(unitVec v).2‖ * ‖y 1‖ := by
      unfold ipR
      calc ‖starRingEnd ℂ (unitVec v).1 * y 0 + starRingEnd ℂ (unitVec v).2 * y 1‖
          ≤ ‖starRingEnd ℂ (unitVec v).1 * y 0‖ + ‖starRingEnd ℂ (unitVec v).2 * y 1‖ :=
            norm_add_le _ _
        _ = ‖(unitVec v).1‖ * ‖y 0‖ + ‖(unitVec v).2‖ * ‖y 1‖ := by simp
    have hsq : (‖(unitVec v).1‖ * ‖y 0‖ + ‖(unitVec v).2‖ * ‖y 1‖) ^ 2 ≤
        (‖(unitVec v).1‖ ^ 2 + ‖(unitVec v).2‖ ^ 2) * (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖(unitVec v).1‖ * ‖y 1‖ - ‖(unitVec v).2‖ * ‖y 0‖)]
    have hnn : 0 ≤ ‖ipR (unitVec v) y‖ := norm_nonneg _
    nlinarith
  nlinarith [norm_nonneg (ipR (unitVec v) y)]

/- Section 3: SU(2) and phase-rotation measure-preserving isometries on `ℂ × ℂ` -/

private def unitaryFun (x : Fin 2 → ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (x 0 * v.1 - starRingEnd ℂ (x 1) * v.2, x 1 * v.1 + starRingEnd ℂ (x 0) * v.2)

private def unitaryInvFun (x : Fin 2 → ℂ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (starRingEnd ℂ (x 0) * w.1 + starRingEnd ℂ (x 1) * w.2, -(x 1) * w.1 + x 0 * w.2)

private lemma mul_conj_add_mul_conj {x : Fin 2 → ℂ} (hx : ∑ k, ‖x k‖ ^ 2 = 1) :
    x 0 * starRingEnd ℂ (x 0) + x 1 * starRingEnd ℂ (x 1) = 1 := by
  have hx2 : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hx
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact_mod_cast hx2

private lemma radSq_unitaryFun {x : Fin 2 → ℂ} (hx : ∑ k, ‖x k‖ ^ 2 = 1) (v : ℂ × ℂ) :
    radSq (unitaryFun x v) = radSq v := by
  have hx2 : Complex.normSq (x 0) + Complex.normSq (x 1) = 1 := by
    have : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hx
    simpa only [Complex.normSq_eq_norm_sq] using this
  unfold radSq unitaryFun
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have hid :
      Complex.normSq (x 0 * v.1 - starRingEnd ℂ (x 1) * v.2) +
      Complex.normSq (x 1 * v.1 + starRingEnd ℂ (x 0) * v.2) =
      (Complex.normSq (x 0) + Complex.normSq (x 1)) *
        (Complex.normSq v.1 + Complex.normSq v.2) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hid, hx2, one_mul]

private noncomputable def unitaryIso {x : Fin 2 → ℂ} (hx : ∑ k, ‖x k‖ ^ 2 = 1) :
    WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) :=
  { toFun := fun v => WithLp.toLp 2 (unitaryFun x (WithLp.ofLp v))
    invFun := fun w => WithLp.toLp 2 (unitaryInvFun x (WithLp.ofLp w))
    map_add' := fun u v => by
      apply WithLp.ofLp_injective
      ext <;> (simp [unitaryFun]; ring)
    map_smul' := fun r v => by
      apply WithLp.ofLp_injective
      ext <;> (simp [unitaryFun, Complex.real_smul]; ring)
    left_inv := fun v => by
      apply WithLp.ofLp_injective
      have h1 := mul_conj_add_mul_conj hx
      ext
      · change starRingEnd ℂ (x 0) * (x 0 * (WithLp.ofLp v).1 - starRingEnd ℂ (x 1) * (WithLp.ofLp v).2) +
          starRingEnd ℂ (x 1) * (x 1 * (WithLp.ofLp v).1 + starRingEnd ℂ (x 0) * (WithLp.ofLp v).2) =
          (WithLp.ofLp v).1
        linear_combination (WithLp.ofLp v).1 * h1
      · change -(x 1) * (x 0 * (WithLp.ofLp v).1 - starRingEnd ℂ (x 1) * (WithLp.ofLp v).2) +
          x 0 * (x 1 * (WithLp.ofLp v).1 + starRingEnd ℂ (x 0) * (WithLp.ofLp v).2) =
          (WithLp.ofLp v).2
        linear_combination (WithLp.ofLp v).2 * h1
    right_inv := fun w => by
      apply WithLp.ofLp_injective
      have h1 := mul_conj_add_mul_conj hx
      ext
      · change x 0 * (starRingEnd ℂ (x 0) * (WithLp.ofLp w).1 + starRingEnd ℂ (x 1) * (WithLp.ofLp w).2) -
          starRingEnd ℂ (x 1) * (-(x 1) * (WithLp.ofLp w).1 + x 0 * (WithLp.ofLp w).2) =
          (WithLp.ofLp w).1
        linear_combination (WithLp.ofLp w).1 * h1
      · change x 1 * (starRingEnd ℂ (x 0) * (WithLp.ofLp w).1 + starRingEnd ℂ (x 1) * (WithLp.ofLp w).2) +
          starRingEnd ℂ (x 0) * (-(x 1) * (WithLp.ofLp w).1 + x 0 * (WithLp.ofLp w).2) =
          (WithLp.ofLp w).2
        linear_combination (WithLp.ofLp w).2 * h1
    norm_map' := fun v => by
      change ‖WithLp.toLp 2 (unitaryFun x (WithLp.ofLp v))‖ = ‖v‖
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
      exact congrArg Real.sqrt (radSq_unitaryFun hx (WithLp.ofLp v)) }

private lemma measurePreserving_unitaryFun {x : Fin 2 → ℂ} (hx : ∑ k, ‖x k‖ ^ 2 = 1) :
    MeasurePreserving (unitaryFun x) volume volume :=
  (WithLp.volume_preserving_ofLp ℂ ℂ).comp
    ((unitaryIso hx).measurePreserving.comp (WithLp.volume_preserving_toLp ℂ ℂ))

private lemma measurableEmbedding_unitaryFun {x : Fin 2 → ℂ} (hx : ∑ k, ‖x k‖ ^ 2 = 1) :
    MeasurableEmbedding (unitaryFun x) := by
  have heq : unitaryFun x =
      ⇑((MeasurableEquiv.toLp 2 (ℂ × ℂ)).trans
        ((unitaryIso hx).toHomeomorph.toMeasurableEquiv.trans
          (MeasurableEquiv.toLp 2 (ℂ × ℂ)).symm)) := rfl
  rw [heq]
  exact MeasurableEquiv.measurableEmbedding _

private lemma unitVec_unitaryFun {x : Fin 2 → ℂ} (hx : ∑ k, ‖x k‖ ^ 2 = 1) (v : ℂ × ℂ) :
    unitVec (unitaryFun x v) = unitaryFun x (unitVec v) := by
  have hrad : radSq (unitaryFun x v) = radSq v := radSq_unitaryFun hx v
  have h0 : unitaryFun x v = 0 ↔ v = 0 := by
    constructor
    · intro h
      have : radSq v = 0 := by rw [← hrad, h]; simp [radSq]
      by_contra hv
      exact (radSq_pos_of_ne_zero hv).ne' this
    · intro h; subst h; simp [unitaryFun]
  unfold unitVec
  by_cases hv : v = 0
  · simp [hv, unitaryFun]
  · have hne : unitaryFun x v ≠ 0 := mt h0.mp hv
    rw [if_neg hne, if_neg hv]
    have hr : rad (unitaryFun x v) = rad v := congrArg Real.sqrt hrad
    rw [hr]
    ext <;> (simp only [unitaryFun]; ring)

private def rotFun (u : ℂ) (v : ℂ × ℂ) : ℂ × ℂ := (v.1, u * v.2)

private noncomputable def rotIso {u : ℂ} (hu : ‖u‖ = 1) :
    WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) :=
  { toFun := fun v => WithLp.toLp 2 (rotFun u (WithLp.ofLp v))
    invFun := fun w => WithLp.toLp 2 (rotFun (starRingEnd ℂ u) (WithLp.ofLp w))
    map_add' := fun v₁ v₂ => by
      apply WithLp.ofLp_injective
      ext <;> simp [rotFun, mul_add]
    map_smul' := fun r v => by
      apply WithLp.ofLp_injective
      ext
      · simp [rotFun, Complex.real_smul]
      · simp [rotFun, Complex.real_smul]; ring
    left_inv := fun v => by
      apply WithLp.ofLp_injective
      have h1 : starRingEnd ℂ u * u = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
      ext
      · rfl
      · change starRingEnd ℂ u * (u * (WithLp.ofLp v).2) = (WithLp.ofLp v).2
        rw [← mul_assoc, h1, one_mul]
    right_inv := fun w => by
      apply WithLp.ofLp_injective
      have h1 : u * starRingEnd ℂ u = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
      ext
      · rfl
      · change u * (starRingEnd ℂ u * (WithLp.ofLp w).2) = (WithLp.ofLp w).2
        rw [← mul_assoc, h1, one_mul]
    norm_map' := fun v => by
      change ‖WithLp.toLp 2 (rotFun u (WithLp.ofLp v))‖ = ‖v‖
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
      simp [rotFun, hu] }

private lemma measurePreserving_rotFun {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (rotFun u) volume volume :=
  (WithLp.volume_preserving_ofLp ℂ ℂ).comp
    ((rotIso hu).measurePreserving.comp (WithLp.volume_preserving_toLp ℂ ℂ))

private lemma measurableEmbedding_rotFun {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurableEmbedding (rotFun u) := by
  have heq : rotFun u =
      ⇑((MeasurableEquiv.toLp 2 (ℂ × ℂ)).trans
        ((rotIso hu).toHomeomorph.toMeasurableEquiv.trans
          (MeasurableEquiv.toLp 2 (ℂ × ℂ)).symm)) := rfl
  rw [heq]
  exact MeasurableEquiv.measurableEmbedding _

private lemma unitVec_rotFun {u : ℂ} (hu : ‖u‖ = 1) (v : ℂ × ℂ) :
    unitVec (rotFun u v) = rotFun u (unitVec v) := by
  have hrad : radSq (rotFun u v) = radSq v := by simp [radSq, rotFun, hu]
  have h0 : rotFun u v = 0 ↔ v = 0 := by
    constructor
    · intro h
      have : radSq v = 0 := by rw [← hrad, h]; simp [radSq]
      by_contra hv; exact (radSq_pos_of_ne_zero hv).ne' this
    · intro h; subst h; simp [rotFun]
  unfold unitVec
  by_cases hv : v = 0
  · simp [hv, rotFun]
  · have hne : rotFun u v ≠ 0 := mt h0.mp hv
    rw [if_neg hne, if_neg hv]
    have hr : rad (rotFun u v) = rad v := congrArg Real.sqrt hrad
    rw [hr]
    ext
    · simp only [rotFun]
    · simp only [rotFun]; ring

private lemma four_point_phase_avg (A B : ℂ) :
    (A + B) * (2 - (A + B) * starRingEnd ℂ (A + B)) +
    (A - Complex.I * B) * (2 - (A - Complex.I * B) * starRingEnd ℂ (A - Complex.I * B)) +
    (A - B) * (2 - (A - B) * starRingEnd ℂ (A - B)) +
    (A + Complex.I * B) * (2 - (A + Complex.I * B) * starRingEnd ℂ (A + Complex.I * B)) =
    4 * A * (2 - A * starRingEnd ℂ A - 2 * B * starRingEnd ℂ B) := by
  simp only [map_add, map_sub, map_mul, Complex.conj_I]
  linear_combination (4 * A * B * starRingEnd ℂ B - 2 * B ^ 2 * starRingEnd ℂ A) * Complex.I_sq

/- Section 4: Radial polar-coordinate and Beta-exponential integral reductions -/

private lemma integral_complex_radial (g : ℝ → ℝ) :
    (∫ z : ℂ, g (‖z‖ ^ 2)) = Real.pi * ∫ s in Ioi (0 : ℝ), g s := by
  rw [← Complex.integral_comp_polarCoord_symm (fun z : ℂ => g (‖z‖ ^ 2))]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  have hcongr :
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 • g (‖Complex.polarCoord.symm p‖ ^ 2)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, (p.1 * g (p.1 ^ 2)) * (1 : ℝ) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1, smul_eq_mul, mul_one]
  rw [hcongr, Measure.volume_eq_prod,
    setIntegral_prod_mul (f := fun r : ℝ => r * g (r ^ 2)) (g := fun _ : ℝ => (1 : ℝ))]
  have hpi : (∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  rw [hpi]
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) (p := (2 : ℝ)) (by norm_num)
  have hr2 : (∫ r in Ioi (0 : ℝ), r * g (r ^ 2)) = (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ), g s := by
    have hrewrite :
        (∫ r in Ioi (0 : ℝ), ((2 : ℝ) * r ^ ((2 : ℝ) - 1)) • g (r ^ (2 : ℝ))) =
        2 * ∫ r in Ioi (0 : ℝ), r * g (r ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul, mul_assoc]
    rw [hrewrite] at hsub
    linarith
  rw [hr2]
  ring

private lemma integral_exp_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ s in Ioi (0 : ℝ), Real.exp ((-a) * s)) = a⁻¹ := by
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -a⁻¹ * Real.exp ((-a) * x)) (Real.exp ((-a) * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun x => (-a) * x) (-a) s := by
      simpa using (hasDerivAt_id s).const_mul (-a)
    have h2 : HasDerivAt (fun x => Real.exp ((-a) * x)) (Real.exp ((-a) * s) * (-a)) s :=
      (Real.hasDerivAt_exp _).comp s h1
    have h3 := h2.const_mul (-a⁻¹)
    refine h3.congr_deriv ?_
    have hne : a ≠ 0 := ha.ne'
    calc -a⁻¹ * (Real.exp ((-a) * s) * -a) = (a⁻¹ * a) * Real.exp ((-a) * s) := by ring
      _ = Real.exp ((-a) * s) := by rw [inv_mul_cancel₀ hne, one_mul]
  have hlim : Tendsto (fun x => -a⁻¹ * Real.exp ((-a) * x)) atTop (nhds 0) := by
    have h0 : Tendsto (fun x => Real.exp ((-a) * x)) atTop (nhds 0) := by
      have hneg : Tendsto (fun x : ℝ => -(a * x)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha)
      have he : Tendsto (fun x : ℝ => Real.exp (-(a * x))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hneg
      exact he.congr fun x => by congr 1; ring
    simpa using h0.const_mul (-a⁻¹)
  have hint : IntegrableOn (fun s => Real.exp ((-a) * s)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simpa using hftc

private lemma integrableOn_mul_exp_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s => s * Real.exp ((-a) * s)) (Ioi 0) := by
  have hdom : IntegrableOn (fun s => (2 / a) * Real.exp ((-(a / 2)) * s)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (2 / a)
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : (0 : ℝ) < s := hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs0.le (Real.exp_nonneg _))]
  have hexp_le : (a / 2) * s ≤ Real.exp ((a / 2) * s) :=
    (Real.add_one_le_exp _).trans' (by linarith)
  have hsplit : Real.exp ((-a) * s) =
      Real.exp ((-(a / 2)) * s) * Real.exp ((-(a / 2)) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  have hprod : s * Real.exp ((-(a / 2)) * s) ≤ 2 / a := by
    have hpos : 0 < Real.exp ((a / 2) * s) := Real.exp_pos _
    rw [show (-(a / 2)) * s = -((a / 2) * s) by ring, Real.exp_neg, mul_inv_le_iff₀ hpos]
    have h1 : (2 / a) * ((a / 2) * s) = s := by field_simp [ha.ne']
    have h2 : (2 / a) * ((a / 2) * s) ≤ (2 / a) * Real.exp ((a / 2) * s) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    linarith
  exact mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)

private lemma integral_mul_exp_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ s in Ioi (0 : ℝ), s * Real.exp ((-a) * s)) = a⁻¹ ^ 2 := by
  let F : ℝ → ℝ := fun x => (-(x * a⁻¹) - a⁻¹ ^ 2) * Real.exp ((-a) * x)
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (s * Real.exp ((-a) * s)) s := by
    intro s _
    have hpoly : HasDerivAt (fun x : ℝ => -(x * a⁻¹) - a⁻¹ ^ 2) (-a⁻¹) s := by
      have h1 : HasDerivAt (fun x : ℝ => (-a⁻¹) * x) (-a⁻¹) s := by
        simpa using (hasDerivAt_id s).const_mul (-a⁻¹)
      have h2 := h1.sub_const (a⁻¹ ^ 2)
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
    have hexp : HasDerivAt (fun x : ℝ => Real.exp ((-a) * x)) (Real.exp ((-a) * s) * (-a)) s := by
      have h1 : HasDerivAt (fun x : ℝ => (-a) * x) (-a) s := by
        simpa using (hasDerivAt_id s).const_mul (-a)
      exact (Real.hasDerivAt_exp _).comp s h1
    have hmul := hpoly.mul hexp
    refine hmul.congr_deriv ?_
    have hne : a ≠ 0 := ha.ne'
    have hca : a⁻¹ * a = 1 := inv_mul_cancel₀ hne
    calc -a⁻¹ * Real.exp ((-a) * s) + (-(s * a⁻¹) - a⁻¹ ^ 2) * (Real.exp ((-a) * s) * -a)
        = Real.exp ((-a) * s) * (-a⁻¹ + s * (a⁻¹ * a) + a⁻¹ * (a⁻¹ * a)) := by ring
      _ = s * Real.exp ((-a) * s) := by rw [hca]; ring
  have hlim : Tendsto F atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => (a * x) * Real.exp (-(a * x))) atTop (nhds 0) := by
      have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop ha)
      exact hbase.congr fun x => by simp [pow_one]
    have h2 : Tendsto (fun x : ℝ => Real.exp (-(a * x))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))
    have h3 : Tendsto (fun x : ℝ =>
        (-(a⁻¹ ^ 2)) * ((a * x) * Real.exp (-(a * x))) +
        (-(a⁻¹ ^ 2)) * Real.exp (-(a * x))) atTop (nhds 0) := by
      have ha1 := h1.const_mul (-(a⁻¹ ^ 2))
      have ha2 := h2.const_mul (-(a⁻¹ ^ 2))
      have hadd := ha1.add ha2
      simpa using hadd
    refine h3.congr fun x => ?_
    have hne : a ≠ 0 := ha.ne'
    have hexp_eq : Real.exp (-(a * x)) = Real.exp ((-a) * x) := by congr 1; ring
    rw [hexp_eq]
    simp only [F]
    have hca : a⁻¹ * a = 1 := inv_mul_cancel₀ hne
    calc -(a⁻¹ ^ 2) * (a * x * Real.exp ((-a) * x)) + -(a⁻¹ ^ 2) * Real.exp ((-a) * x)
        = (-(x * a⁻¹ * (a⁻¹ * a)) - a⁻¹ ^ 2) * Real.exp ((-a) * x) := by ring
      _ = (-(x * a⁻¹) - a⁻¹ ^ 2) * Real.exp ((-a) * x) := by rw [hca, mul_one]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_mul_exp_Ioi ha) hlim
  simp only [F, zero_mul, neg_zero, zero_sub, mul_zero, Real.exp_zero, mul_one, neg_neg] at hftc
  exact hftc

private lemma integrable_exp_neg_norm_sq :
    Integrable (fun z : ℂ => Real.exp (-(‖z‖ ^ 2))) := by
  have h1 : Integrable (fun p : ℝ × ℝ => Real.exp ((-1) * p.1 ^ 2) * Real.exp ((-1) * p.2 ^ 2))
      (volume.prod volume) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).mul_prod
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1))
  rw [← Measure.volume_eq_prod] at h1
  have h2 : Integrable (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) := by
    refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  have h3 := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mpr h2
  refine h3.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, Complex.measurableEquivRealProd_apply]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma integrable_exp_neg_radSq :
    Integrable (fun v : ℂ × ℂ => Real.exp (-radSq v)) := by
  have h := integrable_exp_neg_norm_sq.mul_prod integrable_exp_neg_norm_sq
  rw [← Measure.volume_eq_prod] at h
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  simp only [radSq, ← Real.exp_add]
  congr 1; ring

private lemma integral_complex_prod_gaussian :
    (∫ v : ℂ × ℂ, Real.exp (-radSq v)) = Real.pi ^ 2 := by
  have hsplit : (fun v : ℂ × ℂ => Real.exp (-radSq v)) =
      fun v => Real.exp (-(‖v.1‖ ^ 2)) * Real.exp (-(‖v.2‖ ^ 2)) := by
    ext v; simp only [radSq, ← Real.exp_add]; congr 1; ring
  rw [hsplit, Measure.volume_eq_prod,
    integral_prod_mul (f := fun z : ℂ => Real.exp (-(‖z‖ ^ 2)))
      (g := fun z : ℂ => Real.exp (-(‖z‖ ^ 2))),
    integral_complex_radial (fun s => Real.exp (-s))]
  have h1 : (∫ s in Ioi (0 : ℝ), Real.exp (-s)) = 1 := by
    simpa using integral_exp_Ioi (a := 1) (by norm_num)
  rw [h1]; ring

private lemma integral_Ioi_ratio_sub (h : ℝ → ℝ) :
    (∫ τ in Ioi (0 : ℝ), (τ + 1)⁻¹ ^ 2 * h (τ / (τ + 1))) =
    ∫ t in Ioo (0 : ℝ) 1, h t := by
  let φ : ℝ → ℝ := fun τ => τ / (τ + 1)
  have hderiv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivWithinAt φ ((τ + 1)⁻¹ ^ 2) (Ioi 0) τ := by
    intro τ hτ
    have hne : τ + 1 ≠ 0 := by linarith [mem_Ioi.mp hτ]
    have hd : HasDerivAt φ ((1 * (τ + 1) - τ * 1) / (τ + 1) ^ 2) τ :=
      (hasDerivAt_id τ).div ((hasDerivAt_id τ).add_const 1) hne
    refine hd.hasDerivWithinAt.congr_deriv ?_
    field_simp [hne]
    ring
  have hinj : InjOn φ (Ioi 0) := by
    intro x hx y hy hxy
    have hx1 : (0 : ℝ) < x + 1 := by linarith [mem_Ioi.mp hx]
    have hy1 : (0 : ℝ) < y + 1 := by linarith [mem_Ioi.mp hy]
    have hmul : x * (y + 1) = y * (x + 1) := (div_eq_div_iff hx1.ne' hy1.ne').mp hxy
    linarith
  have himg : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      have h1 : 0 < τ + 1 := by linarith
      exact ⟨div_pos hτ h1, (div_lt_one h1).mpr (by linarith)⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨t / (1 - t), div_pos ht0 (by linarith), ?_⟩
      have h1t : 1 - t ≠ 0 := by linarith
      field_simp [h1t]
      ring
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj h
  rw [himg] at hchg
  rw [hchg]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  rw [abs_of_nonneg (sq_nonneg _), smul_eq_mul]

private lemma integral_complex_prod_ratio (h : ℝ → ℝ) (hm : Measurable h)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t, ‖h t‖ ≤ C) :
    (∫ v : ℂ × ℂ, Real.exp (-radSq v) * h (‖v.1‖ ^ 2 / radSq v)) =
    Real.pi ^ 2 * ∫ t in Ioo (0 : ℝ) 1, h t := by
  have hmeas_ratio : Measurable (fun v : ℂ × ℂ => ‖v.1‖ ^ 2 / radSq v) :=
    ((continuous_norm.comp continuous_fst).pow 2).measurable.div measurable_radSq
  have hint_full : Integrable (fun v : ℂ × ℂ => Real.exp (-radSq v) * h (‖v.1‖ ^ 2 / radSq v)) := by
    refine (integrable_exp_neg_radSq.const_mul C).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp continuous_radSq.neg).measurable.mul
        (hm.comp hmeas_ratio)).aestronglyMeasurable
    · filter_upwards with v
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_nonneg _)
  rw [Measure.volume_eq_prod] at hint_full ⊢
  rw [integral_prod_symm _ hint_full]
  have hinner : ∀ v₁ : ℂ,
      (∫ v₀ : ℂ, Real.exp (-radSq (v₀, v₁)) * h (‖v₀‖ ^ 2 / radSq (v₀, v₁))) =
      Real.pi * (Real.exp (-(‖v₁‖ ^ 2)) *
        ∫ s₀ in Ioi (0 : ℝ), Real.exp (-s₀) * h (s₀ / (s₀ + ‖v₁‖ ^ 2))) := by
    intro v₁
    have heq : (fun v₀ : ℂ => Real.exp (-radSq (v₀, v₁)) * h (‖v₀‖ ^ 2 / radSq (v₀, v₁))) =
        fun v₀ => Real.exp (-(‖v₁‖ ^ 2)) *
          (Real.exp (-(‖v₀‖ ^ 2)) * h (‖v₀‖ ^ 2 / (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2))) := by
      ext v₀; simp only [radSq, ← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq, integral_const_mul,
      integral_complex_radial (fun s₀ => Real.exp (-s₀) * h (s₀ / (s₀ + ‖v₁‖ ^ 2)))]
    ring
  simp_rw [hinner]
  rw [integral_const_mul,
    integral_complex_radial (fun s₁ => Real.exp (-s₁) *
      ∫ s₀ in Ioi (0 : ℝ), Real.exp (-s₀) * h (s₀ / (s₀ + s₁)))]
  rw [← mul_assoc, ← sq]
  congr 1
  have hscale : ∀ s₁ ∈ Ioi (0 : ℝ),
      Real.exp (-s₁) * (∫ s₀ in Ioi (0 : ℝ), Real.exp (-s₀) * h (s₀ / (s₀ + s₁))) =
      ∫ τ in Ioi (0 : ℝ), s₁ * Real.exp ((-(τ + 1)) * s₁) * h (τ / (τ + 1)) := by
    intro s₁ hs₁
    have hs1 : (0 : ℝ) < s₁ := mem_Ioi.mp hs₁
    have hsub := integral_comp_mul_left_Ioi'
      (g := fun s₀ => Real.exp (-s₀) * h (s₀ / (s₀ + s₁))) 0 hs1
    rw [mul_zero] at hsub
    rw [← hsub, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    have hrat : s₁ * τ / (s₁ * τ + s₁) = τ / (τ + 1) := by
      have : s₁ * τ + s₁ = s₁ * (τ + 1) := by ring
      rw [this, mul_div_mul_left _ _ hs1.ne']
    rw [hrat]
    have hexp : Real.exp (-s₁) * Real.exp (-(s₁ * τ)) = Real.exp ((-(τ + 1)) * s₁) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-s₁) * (s₁ * (Real.exp (-(s₁ * τ)) * h (τ / (τ + 1))))
        = s₁ * (Real.exp (-s₁) * Real.exp (-(s₁ * τ))) * h (τ / (τ + 1)) := by ring
      _ = s₁ * Real.exp ((-(τ + 1)) * s₁) * h (τ / (τ + 1)) := by rw [hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hscale]
  have hint_swap : Integrable
      (Function.uncurry fun s₁ τ : ℝ => s₁ * Real.exp ((-(τ + 1)) * s₁) * h (τ / (τ + 1)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hdom_prod : Integrable
        (Function.uncurry fun s₁ τ : ℝ => C * (s₁ * Real.exp ((-(τ + 1)) * s₁)))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [integrable_prod_iff' (by fun_prop)]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
        have hpos : 0 < τ + 1 := by linarith [mem_Ioi.mp hτ]
        exact (integrableOn_mul_exp_Ioi hpos).const_mul C
      · have hnorm_int : ∀ τ ∈ Ioi (0 : ℝ),
            (∫ s₁ in Ioi (0 : ℝ), ‖C * (s₁ * Real.exp ((-(τ + 1)) * s₁))‖) =
            C * (τ + 1)⁻¹ ^ 2 := by
          intro τ hτ
          have hpos : 0 < τ + 1 := by linarith [mem_Ioi.mp hτ]
          have hcongr : (∫ s₁ in Ioi (0 : ℝ), ‖C * (s₁ * Real.exp ((-(τ + 1)) * s₁))‖) =
              C * ∫ s₁ in Ioi (0 : ℝ), s₁ * Real.exp ((-(τ + 1)) * s₁) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun s₁ hs₁ => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg
              (mul_nonneg hC (mul_nonneg (mem_Ioi.mp hs₁).le (Real.exp_nonneg _)))]
          rw [hcongr, integral_mul_exp_Ioi hpos]
        have hint_inv : IntegrableOn (fun τ : ℝ => C * (τ + 1)⁻¹ ^ 2) (Ioi 0) := by
          have hsub : IntegrableOn (fun τ : ℝ => (τ + 1)⁻¹ ^ 2) (Ioi 0) := by
            have hderiv : ∀ τ ∈ Ici (0 : ℝ),
                HasDerivAt (fun x : ℝ => -(x + 1)⁻¹) ((τ + 1)⁻¹ ^ 2) τ := by
              intro τ hτ
              have hne : τ + 1 ≠ 0 := by linarith [mem_Ici.mp hτ]
              have hd := ((hasDerivAt_id τ).add_const (1 : ℝ)).inv hne
              refine hd.neg.congr_deriv ?_
              simp only [id_eq]
              field_simp [hne]
            have hlim : Tendsto (fun x : ℝ => -(x + 1)⁻¹) atTop (nhds 0) := by
              have h1 : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
                tendsto_atTop_add_const_right atTop 1 tendsto_id
              simpa using (tendsto_inv_atTop_zero.comp h1).neg
            exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun τ _ => sq_nonneg _) hlim
          exact hsub.const_mul C
        exact hint_inv.congr_fun (fun τ hτ => (hnorm_int τ hτ).symm) measurableSet_Ioi
    refine hdom_prod.mono' ?_ ?_
    · exact ((measurable_fst.mul
        (Real.continuous_exp.measurable.comp
          (((measurable_snd.add measurable_const).neg).mul measurable_fst))).mul
        (hm.comp (measurable_snd.div (measurable_snd.add measurable_const)))).aestronglyMeasurable
    · rw [Measure.ae_prod_iff_ae_ae (measurableSet_le (by
        exact ((measurable_fst.mul
          (Real.continuous_exp.measurable.comp
            (((measurable_snd.add measurable_const).neg).mul measurable_fst))).mul
          (hm.comp (measurable_snd.div (measurable_snd.add measurable_const)))).norm) (by fun_prop))]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s₁ hs₁
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mem_Ioi.mp hs₁).le, abs_of_nonneg (Real.exp_nonneg _)]
      have hbt := hb (τ / (τ + 1))
      rw [Real.norm_eq_abs] at hbt
      calc s₁ * Real.exp ((-(τ + 1)) * s₁) * |h (τ / (τ + 1))|
          ≤ s₁ * Real.exp ((-(τ + 1)) * s₁) * C :=
            mul_le_mul_of_nonneg_left hbt (mul_nonneg (mem_Ioi.mp hs₁).le (Real.exp_nonneg _))
        _ = C * (s₁ * Real.exp ((-(τ + 1)) * s₁)) := by ring
  rw [integral_integral_swap hint_swap]
  have houter : ∀ τ ∈ Ioi (0 : ℝ),
      (∫ s₁ in Ioi (0 : ℝ), s₁ * Real.exp ((-(τ + 1)) * s₁) * h (τ / (τ + 1))) =
      (τ + 1)⁻¹ ^ 2 * h (τ / (τ + 1)) := by
    intro τ hτ
    have hpos : 0 < τ + 1 := by linarith [mem_Ioi.mp hτ]
    rw [integral_mul_const, integral_mul_exp_Ioi hpos]
  rw [setIntegral_congr_fun measurableSet_Ioi houter]
  exact integral_Ioi_ratio_sub h

/- Section 5: Explicit 1D integrals on `(0, 1)` for `f_rad` -/

private lemma hasDerivAt_mul_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => x * Real.sqrt x) ((3 / 2 : ℝ) * Real.sqrt t) t := by
  have hd := (hasDerivAt_id t).mul (Real.hasDerivAt_sqrt ht.ne')
  refine hd.congr_deriv ?_
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hpos : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  simp only [id_eq, one_mul]
  field_simp [hpos]
  nlinarith [hsq]

private lemma hasDerivAt_sq_mul_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => x ^ 2 * Real.sqrt x) ((5 / 2 : ℝ) * (t * Real.sqrt t)) t := by
  have hd := (hasDerivAt_pow 2 t).mul (Real.hasDerivAt_sqrt ht.ne')
  refine hd.congr_deriv ?_
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hpos : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hpos]
  nlinarith [hsq]

private lemma intervalIntegral_sqrt (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, Real.sqrt t) = (2 / 3 : ℝ) * (b * Real.sqrt b - a * Real.sqrt a) := by
  have hcont : ContinuousOn (fun x : ℝ => (2 / 3 : ℝ) * (x * Real.sqrt x)) (Icc a b) :=
    (continuous_const.mul (continuous_id.mul Real.continuous_sqrt)).continuousOn
  have hderiv : ∀ x ∈ Ioo a b,
      HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * (x * Real.sqrt x)) (Real.sqrt x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
    refine ((hasDerivAt_mul_sqrt hx0).const_mul (2 / 3 : ℝ)).congr_deriv ?_
    ring
  have hint : IntervalIntegrable Real.sqrt volume a b :=
    Real.continuous_sqrt.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint]
  ring

private lemma intervalIntegral_mul_sqrt (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, t * Real.sqrt t) = (2 / 5 : ℝ) * (b ^ 2 * Real.sqrt b - a ^ 2 * Real.sqrt a) := by
  have hcont : ContinuousOn (fun x : ℝ => (2 / 5 : ℝ) * (x ^ 2 * Real.sqrt x)) (Icc a b) :=
    (continuous_const.mul ((continuous_pow 2).mul Real.continuous_sqrt)).continuousOn
  have hderiv : ∀ x ∈ Ioo a b,
      HasDerivAt (fun x : ℝ => (2 / 5 : ℝ) * (x ^ 2 * Real.sqrt x)) (x * Real.sqrt x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
    refine ((hasDerivAt_sq_mul_sqrt hx0).const_mul (2 / 5 : ℝ)).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun x => x * Real.sqrt x) volume a b :=
    (continuous_id.mul Real.continuous_sqrt).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint]
  ring

private lemma sqrt_four_div_25 : Real.sqrt (4 / 25 : ℝ) = 2 / 5 := by
  rw [show (4 / 25 : ℝ) = (2 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma integral_Ioo_f_rad_sqrt :
    (∫ t in Ioo (0 : ℝ) 1, f_rad t * Real.sqrt t) = 63 / 107 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hintL : IntervalIntegrable (fun t => f_rad t * Real.sqrt t) volume 0 (4 / 25) := by
    refine ((Real.continuous_sqrt.intervalIntegrable 0 (4 / 25)).const_mul (-(1413 / 1712 : ℝ))).congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 25)] at ht
    simp [f_rad, ht.2]
  have hintR : IntervalIntegrable (fun t => f_rad t * Real.sqrt t) volume (4 / 25) 1 := by
    refine (Real.continuous_sqrt.intervalIntegrable (4 / 25) 1).congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_
    rw [uIoc_of_le (by norm_num : (4 / 25 : ℝ) ≤ 1)] at ht
    have hgt : ¬ t ≤ 4 / 25 := not_le.mpr ht.1
    simp [f_rad, hgt]
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR]
  have hleft : (∫ t in (0 : ℝ)..(4 / 25 : ℝ), f_rad t * Real.sqrt t) =
      -(1413 / 1712 : ℝ) * ∫ t in (0 : ℝ)..(4 / 25 : ℝ), Real.sqrt t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 25)] at ht
    simp [f_rad, ht.2]
  have hright : (∫ t in (4 / 25 : ℝ)..1, f_rad t * Real.sqrt t) =
      ∫ t in (4 / 25 : ℝ)..1, Real.sqrt t := by
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le (by norm_num : (4 / 25 : ℝ) ≤ 1)] at ht
    have hgt : ¬ t ≤ 4 / 25 := not_le.mpr ht.1
    simp [f_rad, hgt]
  rw [hleft, hright, intervalIntegral_sqrt 0 (4 / 25) le_rfl (by norm_num),
    intervalIntegral_sqrt (4 / 25) 1 (by norm_num) (by norm_num), sqrt_four_div_25]
  norm_num

private lemma integral_Ioo_f_rad_orth :
    (∫ t in Ioo (0 : ℝ) 1, f_rad t * Real.sqrt t * (t - 2 / 3)) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hlin : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (∫ t in a..b, Real.sqrt t * (t - 2 / 3)) =
      (2 / 5 : ℝ) * (b ^ 2 * Real.sqrt b - a ^ 2 * Real.sqrt a) -
      (4 / 9 : ℝ) * (b * Real.sqrt b - a * Real.sqrt a) := by
    intro a b ha hab
    have heq : (fun t : ℝ => Real.sqrt t * (t - 2 / 3)) =
        fun t => t * Real.sqrt t - (2 / 3 : ℝ) * Real.sqrt t := by
      ext t; ring
    have hi1 : IntervalIntegrable (fun t : ℝ => t * Real.sqrt t) volume a b :=
      (continuous_id.mul Real.continuous_sqrt).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun t : ℝ => (2 / 3 : ℝ) * Real.sqrt t) volume a b :=
      (Real.continuous_sqrt.intervalIntegrable a b).const_mul (2 / 3 : ℝ)
    rw [heq, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral_mul_sqrt a b ha hab, intervalIntegral_sqrt a b ha hab]
    ring
  have hcont : Continuous (fun t : ℝ => Real.sqrt t * (t - 2 / 3)) := by fun_prop
  have hintL : IntervalIntegrable (fun t => f_rad t * Real.sqrt t * (t - 2 / 3)) volume 0 (4 / 25) := by
    refine ((hcont.intervalIntegrable 0 (4 / 25)).const_mul (-(1413 / 1712 : ℝ))).congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 25)] at ht
    simp [f_rad, ht.2, mul_assoc]
  have hintR : IntervalIntegrable (fun t => f_rad t * Real.sqrt t * (t - 2 / 3)) volume (4 / 25) 1 := by
    refine (hcont.intervalIntegrable (4 / 25) 1).congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_
    rw [uIoc_of_le (by norm_num : (4 / 25 : ℝ) ≤ 1)] at ht
    have hgt : ¬ t ≤ 4 / 25 := not_le.mpr ht.1
    simp [f_rad, hgt]
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR]
  have hleft : (∫ t in (0 : ℝ)..(4 / 25 : ℝ), f_rad t * Real.sqrt t * (t - 2 / 3)) =
      -(1413 / 1712 : ℝ) * ∫ t in (0 : ℝ)..(4 / 25 : ℝ), Real.sqrt t * (t - 2 / 3) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 25)] at ht
    simp [f_rad, ht.2, mul_assoc]
  have hright : (∫ t in (4 / 25 : ℝ)..1, f_rad t * Real.sqrt t * (t - 2 / 3)) =
      ∫ t in (4 / 25 : ℝ)..1, Real.sqrt t * (t - 2 / 3) := by
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le (by norm_num : (4 / 25 : ℝ) ≤ 1)] at ht
    have hgt : ¬ t ≤ 4 / 25 := not_le.mpr ht.1
    simp [f_rad, hgt]
  rw [hleft, hright, hlin 0 (4 / 25) le_rfl (by norm_num),
    hlin (4 / 25) 1 (by norm_num) (by norm_num), sqrt_four_div_25]
  norm_num

/- Section 6: Exact bilinear Gaussian identity and main theorem -/

private lemma measurable_f_rad : Measurable f_rad :=
  Measurable.ite (measurableSet_Iic (a := (4 / 25 : ℝ))) measurable_const measurable_const

private lemma measurable_F_fn : Measurable F_fn := by
  unfold F_fn
  refine Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const ?_
  have h1 : Measurable (fun a : ℂ => ((f_rad (‖a‖ ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_f_rad.comp (by fun_prop))
  have h2 : Measurable (fun a : ℂ => a / ((‖a‖ : ℝ) : ℂ)) :=
    measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable)
  exact h1.mul h2

private lemma measurable_unitVec : Measurable unitVec := by
  unfold unitVec
  refine Measurable.ite (measurableSet_singleton (0 : ℂ × ℂ)) measurable_const ?_
  have hrad : Measurable (fun v : ℂ × ℂ => ((rad v : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp measurable_radSq)
  exact (measurable_fst.div hrad).prodMk (measurable_snd.div hrad)

private lemma integrable_integrand (x y : Fin 2 → ℂ) (hy : ∑ k, ‖y k‖ ^ 2 = 1) :
    Integrable (fun v : ℂ × ℂ =>
      ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (ip x (unitVec v)) * G_fn (ipR (unitVec v) y)) := by
  refine integrable_exp_neg_radSq.mono' ?_ ?_
  · have hip : Measurable (fun v : ℂ × ℂ => ip x (unitVec v)) := by
      unfold ip
      exact (measurable_const.mul (measurable_fst.comp measurable_unitVec)).add
        (measurable_const.mul (measurable_snd.comp measurable_unitVec))
    have hF : Measurable (fun v : ℂ × ℂ => F_fn (ip x (unitVec v))) :=
      measurable_F_fn.comp hip
    have hipR : Measurable (fun v : ℂ × ℂ => ipR (unitVec v) y) := by
      unfold ipR
      exact ((Complex.continuous_conj.measurable.comp
        (measurable_fst.comp measurable_unitVec)).mul measurable_const).add
        ((Complex.continuous_conj.measurable.comp
          (measurable_snd.comp measurable_unitVec)).mul measurable_const)
    have hG_cont : Continuous G_fn := by unfold G_fn; fun_prop
    have hG : Measurable (fun v : ℂ × ℂ => G_fn (ipR (unitVec v) y)) :=
      hG_cont.measurable.comp hipR
    have hexp : Measurable (fun v : ℂ × ℂ => ((Real.exp (-radSq v) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp measurable_radSq.neg)
    exact ((hexp.mul hF).mul hG).aestronglyMeasurable
  · filter_upwards with v
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hF1 : ‖F_fn (ip x (unitVec v))‖ ≤ 1 := norm_F_fn_le_one _
    have hG1 : ‖G_fn (ipR (unitVec v) y)‖ ≤ 1 :=
      norm_G_fn_le_one (norm_ipR_unitVec_le_one v y hy)
    calc Real.exp (-radSq v) * ‖F_fn (ip x (unitVec v))‖ * ‖G_fn (ipR (unitVec v) y)‖
        ≤ Real.exp (-radSq v) * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hF1 (Real.exp_nonneg _)) hG1 (norm_nonneg _)
            (mul_nonneg (Real.exp_nonneg _) (by norm_num))
      _ = Real.exp (-radSq v) := by ring

private lemma exact_gaussian_identity (x y : Fin 2 → ℂ)
    (hx : ∑ k, ‖x k‖ ^ 2 = 1) (hy : ∑ k, ‖y k‖ ^ 2 = 1) :
    (∫ v : ℂ × ℂ, ((Real.exp (-radSq v) : ℝ) : ℂ) *
        F_fn (ip x (unitVec v)) * G_fn (ipR (unitVec v) y)) =
      (((Real.pi ^ 2 * (77 / 107 : ℝ) : ℝ) : ℂ)) *
        (∑ k : Fin 2, starRingEnd ℂ (x k) * y k) := by
  let z : ℂ := starRingEnd ℂ (x 0) * y 0 + starRingEnd ℂ (x 1) * y 1
  let ζ : ℂ := -(x 1) * y 0 + x 0 * y 1
  have hz_sum : (∑ k : Fin 2, starRingEnd ℂ (x k) * y k) = z := by
    simp [Fin.sum_univ_two, z]
  rw [hz_sum]
  have hz_norm : ‖z‖ ^ 2 + ‖ζ‖ ^ 2 = 1 := by
    have hx2 : Complex.normSq (x 0) + Complex.normSq (x 1) = 1 := by
      have : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hx
      simpa only [Complex.normSq_eq_norm_sq] using this
    have hy2 : Complex.normSq (y 0) + Complex.normSq (y 1) = 1 := by
      have : ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hy
      simpa only [Complex.normSq_eq_norm_sq] using this
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hid : Complex.normSq z + Complex.normSq ζ =
        (Complex.normSq (x 0) + Complex.normSq (x 1)) *
        (Complex.normSq (y 0) + Complex.normSq (y 1)) := by
      simp only [z, ζ, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hid, hx2, hy2, mul_one]
  -- Pointwise identity after unitary rotation
  let Φ : ℂ × ℂ → ℂ := fun v =>
    ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
      G_fn (starRingEnd ℂ (unitVec v).1 * z + starRingEnd ℂ (unitVec v).2 * ζ)
  have hU_pt : ∀ v : ℂ × ℂ,
      ((Real.exp (-radSq (unitaryFun x v)) : ℝ) : ℂ) *
        F_fn (ip x (unitVec (unitaryFun x v))) * G_fn (ipR (unitVec (unitaryFun x v)) y) =
      Φ v := by
    intro v
    have hrad : radSq (unitaryFun x v) = radSq v := radSq_unitaryFun hx v
    have hunit : unitVec (unitaryFun x v) = unitaryFun x (unitVec v) := unitVec_unitaryFun hx v
    have hip1 : ip x (unitaryFun x (unitVec v)) = (unitVec v).1 := by
      have h1 := mul_conj_add_mul_conj hx
      unfold ip unitaryFun
      linear_combination (unitVec v).1 * h1
    have hip2 : ipR (unitaryFun x (unitVec v)) y =
        starRingEnd ℂ (unitVec v).1 * z + starRingEnd ℂ (unitVec v).2 * ζ := by
      unfold ipR unitaryFun
      simp only [z, ζ, map_sub, map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    simp only [Φ, hrad, hunit, hip1, hip2]
  have hstep1 :
      (∫ v : ℂ × ℂ, ((Real.exp (-radSq v) : ℝ) : ℂ) *
          F_fn (ip x (unitVec v)) * G_fn (ipR (unitVec v) y)) =
      ∫ v : ℂ × ℂ, Φ v := by
    rw [← (measurePreserving_unitaryFun hx).integral_comp (measurableEmbedding_unitaryFun hx)]
    exact integral_congr_ae (Filter.Eventually.of_forall hU_pt)
  rw [hstep1]
  have hΦ0 : Integrable Φ := by
    have hint := ((measurePreserving_unitaryFun hx).integrable_comp_emb
      (measurableEmbedding_unitaryFun hx)).mpr (integrable_integrand x y hy)
    exact hint.congr (Filter.Eventually.of_forall hU_pt)
  have hΦ_rot_pt : ∀ (u : ℂ) (hu : ‖u‖ = 1) (v : ℂ × ℂ),
      Φ (rotFun u v) =
      ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
        G_fn (starRingEnd ℂ (unitVec v).1 * z + starRingEnd ℂ u * (starRingEnd ℂ (unitVec v).2 * ζ)) := by
    intro u hu v
    have hrad : radSq (rotFun u v) = radSq v := by simp [radSq, rotFun, hu]
    have hunit : unitVec (rotFun u v) = rotFun u (unitVec v) := unitVec_rotFun hu v
    simp only [Φ, hrad, hunit]
    have h1 : (rotFun u (unitVec v)).1 = (unitVec v).1 := rfl
    have h2 : (rotFun u (unitVec v)).2 = u * (unitVec v).2 := rfl
    rw [h1, h2, map_mul, mul_assoc (starRingEnd ℂ u)]
  have hΦ_rot : ∀ (u : ℂ) (hu : ‖u‖ = 1),
      (∫ v : ℂ × ℂ, Φ v) =
      ∫ v : ℂ × ℂ, ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
        G_fn (starRingEnd ℂ (unitVec v).1 * z + starRingEnd ℂ u * (starRingEnd ℂ (unitVec v).2 * ζ)) := by
    intro u hu
    rw [← (measurePreserving_rotFun hu).integral_comp (measurableEmbedding_rotFun hu)]
    exact integral_congr_ae (Filter.Eventually.of_forall (hΦ_rot_pt u hu))
  have hΦ_int : ∀ (u : ℂ) (hu : ‖u‖ = 1),
      Integrable (fun v : ℂ × ℂ => ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
        G_fn (starRingEnd ℂ (unitVec v).1 * z + starRingEnd ℂ u * (starRingEnd ℂ (unitVec v).2 * ζ))) := by
    intro u hu
    have hint := ((measurePreserving_rotFun hu).integrable_comp_emb
      (measurableEmbedding_rotFun hu)).mpr hΦ0
    exact hint.congr (Filter.Eventually.of_forall (hΦ_rot_pt u hu))
  have h4 : (4 : ℂ) * (∫ v : ℂ × ℂ, Φ v) =
      ∫ v : ℂ × ℂ, ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
        ((11 / 12 : ℂ) * (4 * (starRingEnd ℂ (unitVec v).1 * z) *
          (2 - (starRingEnd ℂ (unitVec v).1 * z) * starRingEnd ℂ (starRingEnd ℂ (unitVec v).1 * z) -
           2 * (starRingEnd ℂ (unitVec v).2 * ζ) * starRingEnd ℂ (starRingEnd ℂ (unitVec v).2 * ζ)))) := by
    have he1 := hΦ_rot 1 (by simp)
    have heI := hΦ_rot Complex.I (by simp)
    have hem1 := hΦ_rot (-1) (by simp)
    have hemI := hΦ_rot (-Complex.I) (by simp)
    have hi1 := hΦ_int 1 (by simp)
    have hiI := hΦ_int Complex.I (by simp)
    have him1 := hΦ_int (-1) (by simp)
    have himI := hΦ_int (-Complex.I) (by simp)
    have h4sum : (4 : ℂ) * (∫ v, Φ v) =
        (∫ v, ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
          G_fn (starRingEnd ℂ (unitVec v).1 * z + starRingEnd ℂ (1 : ℂ) * (starRingEnd ℂ (unitVec v).2 * ζ))) +
        (∫ v, ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
          G_fn (starRingEnd ℂ (unitVec v).1 * z + starRingEnd ℂ Complex.I * (starRingEnd ℂ (unitVec v).2 * ζ))) +
        (∫ v, ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
          G_fn (starRingEnd ℂ (unitVec v).1 * z + starRingEnd ℂ (-1 : ℂ) * (starRingEnd ℂ (unitVec v).2 * ζ))) +
        (∫ v, ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
          G_fn (starRingEnd ℂ (unitVec v).1 * z + starRingEnd ℂ (-Complex.I) * (starRingEnd ℂ (unitVec v).2 * ζ))) := by
      rw [← he1, ← heI, ← hem1, ← hemI]; ring
    have hi1I : Integrable (fun v : ℂ × ℂ =>
        ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
          G_fn (starRingEnd ℂ (unitVec v).1 * z + starRingEnd ℂ (1 : ℂ) * (starRingEnd ℂ (unitVec v).2 * ζ)) +
        ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
          G_fn (starRingEnd ℂ (unitVec v).1 * z + starRingEnd ℂ Complex.I * (starRingEnd ℂ (unitVec v).2 * ζ))) :=
      hi1.add hiI
    have hi1Im1 : Integrable (fun v : ℂ × ℂ =>
        (((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
          G_fn (starRingEnd ℂ (unitVec v).1 * z + starRingEnd ℂ (1 : ℂ) * (starRingEnd ℂ (unitVec v).2 * ζ)) +
        ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
          G_fn (starRingEnd ℂ (unitVec v).1 * z + starRingEnd ℂ Complex.I * (starRingEnd ℂ (unitVec v).2 * ζ))) +
        ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
          G_fn (starRingEnd ℂ (unitVec v).1 * z + starRingEnd ℂ (-1 : ℂ) * (starRingEnd ℂ (unitVec v).2 * ζ))) :=
      hi1I.add him1
    rw [h4sum, ← integral_add hi1 hiI, ← integral_add hi1I him1, ← integral_add hi1Im1 himI]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    set A : ℂ := starRingEnd ℂ (unitVec v).1 * z
    set B : ℂ := starRingEnd ℂ (unitVec v).2 * ζ
    have hG_eq : ∀ c : ℂ, G_fn c = (11 / 12 : ℂ) * (c * (2 - c * starRingEnd ℂ c)) := by
      intro c; unfold G_fn; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; ring
    simp only [map_one, one_mul, Complex.conj_I, map_neg, neg_mul, neg_neg, ← sub_eq_add_neg, hG_eq]
    have havg := four_point_phase_avg A B
    calc _ = ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 * (11 / 12 : ℂ) *
        ((A + B) * (2 - (A + B) * starRingEnd ℂ (A + B)) +
         (A - Complex.I * B) * (2 - (A - Complex.I * B) * starRingEnd ℂ (A - Complex.I * B)) +
         (A - B) * (2 - (A - B) * starRingEnd ℂ (A - B)) +
         (A + Complex.I * B) * (2 - (A + Complex.I * B) * starRingEnd ℂ (A + Complex.I * B))) := by
          ring
      _ = _ := by rw [havg]; ring
  have hae_v1 : ∀ᵐ v : ℂ × ℂ, v.1 ≠ 0 := by
    have hmeas0 : (volume : Measure (ℂ × ℂ)) ({v : ℂ × ℂ | v.1 = 0}) = 0 := by
      have heq : ({v : ℂ × ℂ | v.1 = 0} : Set (ℂ × ℂ)) = ({0} : Set ℂ) ×ˢ (Set.univ : Set ℂ) := by
        ext v; simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
    exact ae_iff.mpr (by simpa using hmeas0)
  have hmeas_ratio : Measurable (fun v : ℂ × ℂ => ‖v.1‖ ^ 2 / radSq v) :=
    ((continuous_norm.comp continuous_fst).pow 2).measurable.div measurable_radSq
  have hstep3 :
      (∫ v : ℂ × ℂ, ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
        ((11 / 12 : ℂ) * (4 * (starRingEnd ℂ (unitVec v).1 * z) *
          (2 - (starRingEnd ℂ (unitVec v).1 * z) * starRingEnd ℂ (starRingEnd ℂ (unitVec v).1 * z) -
           2 * (starRingEnd ℂ (unitVec v).2 * ζ) * starRingEnd ℂ (starRingEnd ℂ (unitVec v).2 * ζ))))) =
      (4 : ℂ) * ((11 / 12 : ℂ) * z) *
        ((((4 / 3 : ℝ) : ℂ) *
            (((∫ v : ℂ × ℂ, Real.exp (-radSq v) *
                (f_rad (‖v.1‖ ^ 2 / radSq v) * Real.sqrt (‖v.1‖ ^ 2 / radSq v))) : ℝ) : ℂ)) +
          (((2 - 3 * ‖z‖ ^ 2 : ℝ) : ℂ) *
            (((∫ v : ℂ × ℂ, Real.exp (-radSq v) *
                (f_rad (‖v.1‖ ^ 2 / radSq v) * Real.sqrt (‖v.1‖ ^ 2 / radSq v) *
                  (‖v.1‖ ^ 2 / radSq v - 2 / 3))) : ℝ) : ℂ))) := by
    have hcongr :
        (∫ v : ℂ × ℂ, ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
          ((11 / 12 : ℂ) * (4 * (starRingEnd ℂ (unitVec v).1 * z) *
            (2 - (starRingEnd ℂ (unitVec v).1 * z) * starRingEnd ℂ (starRingEnd ℂ (unitVec v).1 * z) -
             2 * (starRingEnd ℂ (unitVec v).2 * ζ) * starRingEnd ℂ (starRingEnd ℂ (unitVec v).2 * ζ))))) =
        ∫ v : ℂ × ℂ, (4 : ℂ) * ((11 / 12 : ℂ) * z) *
          ((((4 / 3 : ℝ) : ℂ) * (((Real.exp (-radSq v) *
              (f_rad (‖v.1‖ ^ 2 / radSq v) * Real.sqrt (‖v.1‖ ^ 2 / radSq v))) : ℝ) : ℂ)) +
            (((2 - 3 * ‖z‖ ^ 2 : ℝ) : ℂ) * (((Real.exp (-radSq v) *
              (f_rad (‖v.1‖ ^ 2 / radSq v) * Real.sqrt (‖v.1‖ ^ 2 / radSq v) *
                (‖v.1‖ ^ 2 / radSq v - 2 / 3))) : ℝ) : ℂ))) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_v1] with v hv1
      have hv0 : v ≠ 0 := fun h => hv1 (by rw [h]; rfl)
      have hpos : 0 < radSq v := radSq_pos_of_ne_zero hv0
      have hrpos : 0 < rad v := Real.sqrt_pos.mpr hpos
      have hrsq : rad v ^ 2 = radSq v := Real.sq_sqrt hpos.le
      have hu1_eq : (unitVec v).1 = v.1 / ((rad v : ℝ) : ℂ) := by simp [unitVec, hv0]
      have hu2_eq : (unitVec v).2 = v.2 / ((rad v : ℝ) : ℂ) := by simp [unitVec, hv0]
      have hu1_ne : (unitVec v).1 ≠ 0 := by
        rw [hu1_eq]; exact div_ne_zero hv1 (Complex.ofReal_ne_zero.mpr hrpos.ne')
      set t : ℝ := ‖v.1‖ ^ 2 / radSq v
      have hu1_norm : ‖(unitVec v).1‖ = Real.sqrt t := by
        rw [hu1_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
          show t = ‖v.1‖ ^ 2 / rad v ^ 2 by rw [hrsq], Real.sqrt_div (sq_nonneg _),
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrpos.le]
      have hu1_sq : ‖(unitVec v).1‖ ^ 2 = t := by
        rw [hu1_norm, Real.sq_sqrt (div_nonneg (sq_nonneg _) hpos.le)]
      have hu2_sq : ‖(unitVec v).2‖ ^ 2 = 1 - t := by
        rw [hu2_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hrpos.le, div_pow, hrsq]
        unfold radSq at hpos ⊢
        simp only [t, radSq]
        field_simp [hpos.ne']
        ring
      have hFmul : F_fn (unitVec v).1 * starRingEnd ℂ (unitVec v).1 =
          (((f_rad t * Real.sqrt t : ℝ) : ℂ)) := by
        unfold F_fn
        rw [if_neg hu1_ne, hu1_sq, mul_assoc]
        have h1 : (unitVec v).1 / ((‖(unitVec v).1‖ : ℝ) : ℂ) * starRingEnd ℂ (unitVec v).1 =
            ((‖(unitVec v).1‖ : ℝ) : ℂ) := by
          have hn0 : ((‖(unitVec v).1‖ : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hu1_ne).ne'
          calc (unitVec v).1 / ((‖(unitVec v).1‖ : ℝ) : ℂ) * starRingEnd ℂ (unitVec v).1
              = ((unitVec v).1 * starRingEnd ℂ (unitVec v).1) / ((‖(unitVec v).1‖ : ℝ) : ℂ) := by ring
            _ = (((‖(unitVec v).1‖ ^ 2 : ℝ) : ℂ)) / ((‖(unitVec v).1‖ : ℝ) : ℂ) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            _ = ((‖(unitVec v).1‖ : ℝ) : ℂ) := by push_cast; field_simp [hn0]
        rw [h1, hu1_norm]
        push_cast; rfl
      have hA_sq : (starRingEnd ℂ (unitVec v).1 * z) *
          starRingEnd ℂ (starRingEnd ℂ (unitVec v).1 * z) = (((‖z‖ ^ 2 * t : ℝ) : ℂ)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj,
          mul_pow, hu1_sq]
        push_cast; ring
      have hB_sq : (starRingEnd ℂ (unitVec v).2 * ζ) *
          starRingEnd ℂ (starRingEnd ℂ (unitVec v).2 * ζ) =
          ((((1 - ‖z‖ ^ 2) * (1 - t) : ℝ) : ℂ)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj,
          mul_pow, hu2_sq, show ‖ζ‖ ^ 2 = 1 - ‖z‖ ^ 2 by linarith [hz_norm]]
        push_cast; ring
      rw [hA_sq, mul_assoc (2 : ℂ), hB_sq]
      have hlin : (2 : ℂ) - (((‖z‖ ^ 2 * t : ℝ) : ℂ)) -
          2 * ((((1 - ‖z‖ ^ 2) * (1 - t) : ℝ) : ℂ)) =
          ((4 / 3 : ℝ) : ℂ) + ((2 - 3 * ‖z‖ ^ 2 : ℝ) : ℂ) * ((t - 2 / 3 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hlin]
      calc ((Real.exp (-radSq v) : ℝ) : ℂ) * F_fn (unitVec v).1 *
            ((11 / 12 : ℂ) * (4 * (starRingEnd ℂ (unitVec v).1 * z) *
              (((4 / 3 : ℝ) : ℂ) + ((2 - 3 * ‖z‖ ^ 2 : ℝ) : ℂ) * ((t - 2 / 3 : ℝ) : ℂ))))
          = (4 : ℂ) * ((11 / 12 : ℂ) * z) * ((Real.exp (-radSq v) : ℝ) : ℂ) *
              (F_fn (unitVec v).1 * starRingEnd ℂ (unitVec v).1) *
              (((4 / 3 : ℝ) : ℂ) + ((2 - 3 * ‖z‖ ^ 2 : ℝ) : ℂ) * ((t - 2 / 3 : ℝ) : ℂ)) := by
            ring
        _ = (4 : ℂ) * ((11 / 12 : ℂ) * z) *
              ((((4 / 3 : ℝ) : ℂ) * (((Real.exp (-radSq v) *
                (f_rad t * Real.sqrt t)) : ℝ) : ℂ)) +
              (((2 - 3 * ‖z‖ ^ 2 : ℝ) : ℂ) * (((Real.exp (-radSq v) *
                (f_rad t * Real.sqrt t * (t - 2 / 3))) : ℝ) : ℂ))) := by
            rw [hFmul]; push_cast; ring
    rw [hcongr, integral_const_mul]
    have hbd_f : ∀ t, |f_rad t| ≤ 1 := fun t => by unfold f_rad; split_ifs <;> norm_num
    have hbd_r : ∀ v : ℂ × ℂ, 0 ≤ ‖v.1‖ ^ 2 / radSq v ∧ ‖v.1‖ ^ 2 / radSq v ≤ 1 := by
      intro v
      by_cases hv : v = 0
      · subst hv; simp [radSq]
      · have hpos : 0 < radSq v := radSq_pos_of_ne_zero hv
        exact ⟨div_nonneg (sq_nonneg _) hpos.le,
          (div_le_one hpos).mpr (by unfold radSq; linarith [sq_nonneg ‖v.2‖])⟩
    have hint1 : Integrable (fun v : ℂ × ℂ =>
        (((Real.exp (-radSq v) * (f_rad (‖v.1‖ ^ 2 / radSq v) *
          Real.sqrt (‖v.1‖ ^ 2 / radSq v))) : ℝ) : ℂ)) := by
      refine integrable_exp_neg_radSq.mono' ?_ ?_
      · exact (Complex.continuous_ofReal.measurable.comp
          ((Real.continuous_exp.measurable.comp measurable_radSq.neg).mul
            ((measurable_f_rad.comp hmeas_ratio).mul
              (Real.continuous_sqrt.measurable.comp hmeas_ratio)))).aestronglyMeasurable
      · filter_upwards with v
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        have hf1 : |f_rad (‖v.1‖ ^ 2 / radSq v)| ≤ 1 := hbd_f _
        have hs1 : Real.sqrt (‖v.1‖ ^ 2 / radSq v) ≤ 1 := by
          simpa using Real.sqrt_le_sqrt (hbd_r v).2
        calc Real.exp (-radSq v) * (|f_rad _| * Real.sqrt _)
            ≤ Real.exp (-radSq v) * (1 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hf1 hs1 (Real.sqrt_nonneg _) (by norm_num))
                (Real.exp_nonneg _)
          _ = Real.exp (-radSq v) := by ring
    have hint2 : Integrable (fun v : ℂ × ℂ =>
        (((Real.exp (-radSq v) * (f_rad (‖v.1‖ ^ 2 / radSq v) *
          Real.sqrt (‖v.1‖ ^ 2 / radSq v) * (‖v.1‖ ^ 2 / radSq v - 2 / 3))) : ℝ) : ℂ)) := by
      refine integrable_exp_neg_radSq.mono' ?_ ?_
      · exact (Complex.continuous_ofReal.measurable.comp
          ((Real.continuous_exp.measurable.comp measurable_radSq.neg).mul
            (((measurable_f_rad.comp hmeas_ratio).mul
              (Real.continuous_sqrt.measurable.comp hmeas_ratio)).mul
                (hmeas_ratio.sub measurable_const)))).aestronglyMeasurable
      · filter_upwards with v
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        have hf1 : |f_rad (‖v.1‖ ^ 2 / radSq v)| ≤ 1 := hbd_f _
        have hs1 : Real.sqrt (‖v.1‖ ^ 2 / radSq v) ≤ 1 := by
          simpa using Real.sqrt_le_sqrt (hbd_r v).2
        have hsub1 : |‖v.1‖ ^ 2 / radSq v - 2 / 3| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [(hbd_r v).1, (hbd_r v).2]
        calc Real.exp (-radSq v) * (|f_rad _| * Real.sqrt _ * |‖v.1‖ ^ 2 / radSq v - 2 / 3|)
            ≤ Real.exp (-radSq v) * (1 * 1 * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul hf1 hs1 (Real.sqrt_nonneg _) (by norm_num))
                  hsub1 (abs_nonneg _) (by norm_num))
                (Real.exp_nonneg _)
          _ = Real.exp (-radSq v) := by ring
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal]
  have hJ0 : (∫ v : ℂ × ℂ, Real.exp (-radSq v) *
      (f_rad (‖v.1‖ ^ 2 / radSq v) * Real.sqrt (‖v.1‖ ^ 2 / radSq v))) =
      Real.pi ^ 2 * (63 / 107 : ℝ) := by
    let h0 : ℝ → ℝ := fun t => if t ≤ 1 then f_rad t * Real.sqrt t else 0
    have h0_eq : ∀ v : ℂ × ℂ,
        Real.exp (-radSq v) * (f_rad (‖v.1‖ ^ 2 / radSq v) * Real.sqrt (‖v.1‖ ^ 2 / radSq v)) =
        Real.exp (-radSq v) * h0 (‖v.1‖ ^ 2 / radSq v) := by
      intro v
      have hle : ‖v.1‖ ^ 2 / radSq v ≤ 1 := by
        by_cases hv : v = 0
        · subst hv; simp [radSq]
        · exact (div_le_one (radSq_pos_of_ne_zero hv)).mpr (by unfold radSq; linarith [sq_nonneg ‖v.2‖])
      simp [h0, hle]
    simp_rw [h0_eq]
    rw [integral_complex_prod_ratio h0
      (Measurable.ite (measurableSet_Iic (a := (1 : ℝ)))
        (measurable_f_rad.mul Real.continuous_sqrt.measurable) measurable_const)
      (C := 1) (by norm_num) (fun t => by
        simp only [h0]; split_ifs with ht
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hf : |f_rad t| ≤ 1 := by unfold f_rad; split_ifs <;> norm_num
          have hs : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht
          exact (mul_le_mul hf hs (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)
        · simp)]
    congr 1
    have hc : (∫ t in Ioo (0 : ℝ) 1, h0 t) = ∫ t in Ioo (0 : ℝ) 1, f_rad t * Real.sqrt t :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht => by simp [h0, ht.2.le]
    rw [hc]
    exact integral_Ioo_f_rad_sqrt
  have hJ1 : (∫ v : ℂ × ℂ, Real.exp (-radSq v) *
      (f_rad (‖v.1‖ ^ 2 / radSq v) * Real.sqrt (‖v.1‖ ^ 2 / radSq v) *
        (‖v.1‖ ^ 2 / radSq v - 2 / 3))) = 0 := by
    let h1 : ℝ → ℝ := fun t => if 0 ≤ t ∧ t ≤ 1 then f_rad t * Real.sqrt t * (t - 2 / 3) else 0
    have h1_eq : ∀ v : ℂ × ℂ,
        Real.exp (-radSq v) * (f_rad (‖v.1‖ ^ 2 / radSq v) * Real.sqrt (‖v.1‖ ^ 2 / radSq v) *
          (‖v.1‖ ^ 2 / radSq v - 2 / 3)) =
        Real.exp (-radSq v) * h1 (‖v.1‖ ^ 2 / radSq v) := by
      intro v
      have h0 : 0 ≤ ‖v.1‖ ^ 2 / radSq v := div_nonneg (sq_nonneg _) (by unfold radSq; positivity)
      have hle : ‖v.1‖ ^ 2 / radSq v ≤ 1 := by
        by_cases hv : v = 0
        · subst hv; simp [radSq]
        · exact (div_le_one (radSq_pos_of_ne_zero hv)).mpr (by unfold radSq; linarith [sq_nonneg ‖v.2‖])
      simp [h1, h0, hle]
    simp_rw [h1_eq]
    rw [integral_complex_prod_ratio h1
      (Measurable.ite (measurableSet_Ici.inter measurableSet_Iic)
        ((measurable_f_rad.mul Real.continuous_sqrt.measurable).mul (measurable_id.sub measurable_const))
        measurable_const)
      (C := 1) (by norm_num) (fun t => by
        simp only [h1]; split_ifs with ht
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hf : |f_rad t| ≤ 1 := by unfold f_rad; split_ifs <;> norm_num
          have hs : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2
          have hd : |t - 2 / 3| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
          calc |f_rad t| * Real.sqrt t * |t - 2 / 3|
              ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul hf hs (Real.sqrt_nonneg _) (by norm_num))
                hd (abs_nonneg _) (by norm_num)
            _ = 1 := by ring
        · simp)]
    have hc : (∫ t in Ioo (0 : ℝ) 1, h1 t) =
        ∫ t in Ioo (0 : ℝ) 1, f_rad t * Real.sqrt t * (t - 2 / 3) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht => by simp [h1, ht.1.le, ht.2.le]
    rw [hc, integral_Ioo_f_rad_orth, mul_zero]
  have hfinal : (4 : ℂ) * (∫ v : ℂ × ℂ, Φ v) =
      (4 : ℂ) * ((((Real.pi ^ 2 * (77 / 107 : ℝ) : ℝ) : ℂ)) * z) := by
    rw [h4, hstep3, hJ0, hJ1]
    push_cast
    ring
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hfinal

theorem solution_aux : OMA.R_aist_complex_grothendieck_constant_R2_H2_R1.H1 := by
  refine ⟨107 / 77, by norm_num, ?_⟩
  intro m n _ _ a x y hx hy
  let L : ℝ := ‖∑ i, ∑ j, a i j * ∑ k : Fin 2, starRingEnd ℂ (x i k) * y j k‖
  let S : ℂ × ℂ → ℂ := fun v =>
    ∑ i, ∑ j, a i j * F_fn (ip (x i) (unitVec v)) * G_fn (ipR (unitVec v) (y j))
  have hint_ij : ∀ i j, Integrable (fun v : ℂ × ℂ =>
      a i j * (((Real.exp (-radSq v) : ℝ) : ℂ) *
        F_fn (ip (x i) (unitVec v)) * G_fn (ipR (unitVec v) (y j)))) :=
    fun i j => (integrable_integrand (x i) (y j) (hy j)).const_mul _
  have hint_S : Integrable (fun v : ℂ × ℂ => ((Real.exp (-radSq v) : ℝ) : ℂ) * S v) := by
    have hsum_int : Integrable (fun v : ℂ × ℂ =>
        ∑ i : Fin m, ∑ j : Fin n, a i j * (((Real.exp (-radSq v) : ℝ) : ℂ) *
          F_fn (ip (x i) (unitVec v)) * G_fn (ipR (unitVec v) (y j)))) :=
      integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => hint_ij i j
    refine hsum_int.congr (Filter.Eventually.of_forall fun v => ?_)
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsum_id :
      (((Real.pi ^ 2 * (77 / 107 : ℝ) : ℝ) : ℂ)) *
        (∑ i, ∑ j, a i j * ∑ k : Fin 2, starRingEnd ℂ (x i k) * y j k) =
      ∫ v : ℂ × ℂ, ((Real.exp (-radSq v) : ℝ) : ℂ) * S v := by
    have h1 : ∀ i j,
        (((Real.pi ^ 2 * (77 / 107 : ℝ) : ℝ) : ℂ)) *
          (a i j * ∑ k : Fin 2, starRingEnd ℂ (x i k) * y j k) =
        ∫ v : ℂ × ℂ, a i j * (((Real.exp (-radSq v) : ℝ) : ℂ) *
          F_fn (ip (x i) (unitVec v)) * G_fn (ipR (unitVec v) (y j))) := by
      intro i j
      rw [integral_const_mul, exact_gaussian_identity (x i) (y j) (hx i) (hy j)]
      ring
    calc (((Real.pi ^ 2 * (77 / 107 : ℝ) : ℝ) : ℂ)) *
          (∑ i, ∑ j, a i j * ∑ k : Fin 2, starRingEnd ℂ (x i k) * y j k)
        = ∑ i : Fin m, ∑ j : Fin n, (((Real.pi ^ 2 * (77 / 107 : ℝ) : ℝ) : ℂ)) *
            (a i j * ∑ k : Fin 2, starRingEnd ℂ (x i k) * y j k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin m, ∑ j : Fin n, ∫ v : ℂ × ℂ, a i j * (((Real.exp (-radSq v) : ℝ) : ℂ) *
            F_fn (ip (x i) (unitVec v)) * G_fn (ipR (unitVec v) (y j))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
      _ = ∑ i : Fin m, ∫ v : ℂ × ℂ, ∑ j : Fin n, a i j * (((Real.exp (-radSq v) : ℝ) : ℂ) *
            F_fn (ip (x i) (unitVec v)) * G_fn (ipR (unitVec v) (y j))) := by
          refine Finset.sum_congr rfl fun i _ =>
            (integral_finsetSum Finset.univ fun j _ => hint_ij i j).symm
      _ = ∫ v : ℂ × ℂ, ∑ i : Fin m, ∑ j : Fin n, a i j * (((Real.exp (-radSq v) : ℝ) : ℂ) *
            F_fn (ip (x i) (unitVec v)) * G_fn (ipR (unitVec v) (y j))) :=
          (integral_finsetSum Finset.univ fun i _ =>
            integrable_finsetSum Finset.univ fun j _ => hint_ij i j).symm
      _ = ∫ v : ℂ × ℂ, ((Real.exp (-radSq v) : ℝ) : ℂ) * S v := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
          dsimp only [S]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hpos_c : 0 < Real.pi ^ 2 * (77 / 107 : ℝ) := by positivity
  have hle_int : (Real.pi ^ 2 * (77 / 107 : ℝ)) * L ≤
      ∫ v : ℂ × ℂ, Real.exp (-radSq v) * ‖S v‖ := by
    have hnorm_lhs : (Real.pi ^ 2 * (77 / 107 : ℝ)) * L =
        ‖∫ v : ℂ × ℂ, ((Real.exp (-radSq v) : ℝ) : ℂ) * S v‖ := by
      simp only [L]
      rw [← hsum_id, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos_c.le]
    rw [hnorm_lhs]
    have h1 := norm_integral_le_integral_norm (μ := volume)
      (fun v : ℂ × ℂ => ((Real.exp (-radSq v) : ℝ) : ℂ) * S v)
    refine h1.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ v : ℂ × ℂ, ‖S v‖ < (77 / 107 : ℝ) * L := by
    intro v
    obtain ⟨s', t', hs', ht', hle⟩ := exists_unit_pair_ge_bilinear a
      (fun i => F_fn (ip (x i) (unitVec v)))
      (fun j => G_fn (ipR (unitVec v) (y j)))
      (fun i => norm_F_fn_le_one _)
      (fun j => norm_G_fn_le_one (norm_ipR_unitVec_le_one v (y j) (hy j)))
    have hlt := hnone s' t' hs' ht'
    change (107 / 77 : ℝ) * ‖∑ i, ∑ j, a i j * s' i * t' j‖ < L at hlt
    linarith
  let diff : ℂ × ℂ → ℝ := fun v => Real.exp (-radSq v) * ((77 / 107 : ℝ) * L - ‖S v‖)
  have hdiff_pos : ∀ v : ℂ × ℂ, 0 < diff v := fun v =>
    mul_pos (Real.exp_pos _) (sub_pos.mpr (hstrict v))
  have hdiff_int : Integrable diff := by
    have h1 : Integrable (fun v : ℂ × ℂ => Real.exp (-radSq v) * ((77 / 107 : ℝ) * L)) :=
      integrable_exp_neg_radSq.mul_const _
    have h2 : Integrable (fun v : ℂ × ℂ => Real.exp (-radSq v) * ‖S v‖) := by
      refine hint_S.norm.congr (Filter.Eventually.of_forall fun v => ?_)
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (h1.sub h2).congr (Filter.Eventually.of_forall fun v => ?_)
    simp only [Pi.sub_apply, diff]; ring
  have hsupp : Function.support diff = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun v => (hdiff_pos v).ne'
  have hvol_ne : (volume : Measure (ℂ × ℂ)) Set.univ ≠ 0 := by
    intro h0
    have hpi : Real.pi ^ 2 = 0 := by
      rw [← integral_complex_prod_gaussian]
      have hvol0 : (volume : Measure (ℂ × ℂ)) = 0 := Measure.measure_univ_eq_zero.mp h0
      rw [hvol0, integral_zero_measure]
    have : (0 : ℝ) < Real.pi ^ 2 := by positivity
    linarith
  have hint_pos : 0 < ∫ v : ℂ × ℂ, diff v := by
    rw [integral_pos_iff_support_of_nonneg (fun v => (hdiff_pos v).le) hdiff_int, hsupp]
    exact pos_iff_ne_zero.mpr hvol_ne
  have hdiff_eval : (∫ v : ℂ × ℂ, diff v) =
      (Real.pi ^ 2 * (77 / 107 : ℝ)) * L - ∫ v : ℂ × ℂ, Real.exp (-radSq v) * ‖S v‖ := by
    have h1 : Integrable (fun v : ℂ × ℂ => Real.exp (-radSq v) * ((77 / 107 : ℝ) * L)) :=
      integrable_exp_neg_radSq.mul_const _
    have h2 : Integrable (fun v : ℂ × ℂ => Real.exp (-radSq v) * ‖S v‖) := by
      refine hint_S.norm.congr (Filter.Eventually.of_forall fun v => ?_)
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have heq : diff = fun v =>
        Real.exp (-radSq v) * ((77 / 107 : ℝ) * L) - Real.exp (-radSq v) * ‖S v‖ := by
      ext v; simp only [diff]; ring
    rw [heq, integral_sub h1 h2, integral_mul_const, integral_complex_prod_gaussian]
    ring
  linarith

end OMA.ComplexGrothendieckDim2H1

theorem OMA.solution : OMA.R_aist_complex_grothendieck_constant_R2_H2_R1.H1 :=
  OMA.ComplexGrothendieckDim2H1.solution_aux
