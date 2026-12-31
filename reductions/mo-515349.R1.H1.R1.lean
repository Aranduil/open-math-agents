import OMAReductions.R_mo_515349_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_515349_R1.H1` (Landau-Gonek formula on prime ratios) into:
- `H1`: a purely arithmetic Brun-Titchmarsh shifted reciprocal sum for von Mangoldt weights
  (proved directly from `Mathlib.NumberTheory.SelbergSieve` in `mo-515349.R1.H1.R1.H1.lean`), and
- `H2`: standard Titchmarsh analytic bounds on `riemannZeta` (unit-strip zero count `O(log T)`,
  local partial fraction of `zeta'/zeta` on `[-1, 2] x [T, T + 1]`, and the functional-equation
  digamma vertical asymptotic on `[-1, 0] x [2, infinity)`).

Why `H2` is strictly easier and cleaner than `OMA.R_mo_515349_R1.H1`:
`H2` involves only standard analytic properties of `riemannZeta` and `Complex.Gamma`
(provable via Euler-Maclaurin, `Complex.Gamma` contour rotation, `AnalyticOnNhd.sum_divisor_le`,
and `Complex.borelCaratheodory_zero`), with no dependence on the Riemann Hypothesis, primes,
prime-power approximation, sieves, Perron contour rectangles, or Dirichlet polynomial sums.
-/

namespace OMA.R_mo_515349_R1_H1_R1

open OMA.S_mo_515349 OMA.R_mo_515349_R1 Complex Real Finset MeasureTheory
open scoped BigOperators

/-- Shifted reciprocal sum of von Mangoldt weights around any real `y > 1`,
excluding a nearest prime power `m <= 2y`. -/
def H1 : Prop :=
  ∃ B : ℝ, 0 < B ∧
    ∀ y : ℝ, 1 < y →
      ∃ m : ℕ, IsPrimePow m ∧ (m : ℝ) ≤ 2 * y ∧
        (∀ n : ℕ, IsPrimePow n → |y - (m : ℝ)| ≤ |y - (n : ℝ)|) ∧
        ∑ n ∈ (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun n => n ≠ m),
          ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)| ≤
            B * (Real.log (3 * y) * Real.log (Real.log (3 * y)))

/-- Standard Titchmarsh analytic bounds for `riemannZeta`:
unit-strip zero count `O(log T)`, local partial fraction on `[-1, 2] x [T, T + 1]`,
and functional-equation digamma asymptotic on `[-1, 0] x [2, infinity)`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ T : ℝ, 4 ≤ T → ∃ hZ : ({ρ : ℂ | -1 ≤ ρ.re ∧ ρ.re ≤ 2 ∧ T - 1 ≤ ρ.im ∧ ρ.im ≤ T + 2 ∧ riemannZeta ρ = 0}).Finite,
      (∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ) ≤ C * Real.log T ∧
      ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → T ≤ s.im → s.im ≤ T + 1 → riemannZeta s ≠ 0 →
        ‖deriv riemannZeta s / riemannZeta s -
          ∑ ρ ∈ hZ.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) / (s - ρ)‖ ≤
            C * Real.log T) ∧
    (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 0 → 2 ≤ s.im →
      ‖deriv riemannZeta s / riemannZeta s + deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
        (Real.log (s.im / (2 * Real.pi)) : ℂ)‖ ≤ C / s.im)

section Helpers

/-- Pigeonhole on an open interval `(a, b)`: given a finite set `S` of real numbers,
there exists `t ∈ (a, b)` at distance at least `(b - a) / (2 * (S.card + 1))` from every `x ∈ S`. -/
private lemma exists_avoid_finset {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ t : ℝ, a < t ∧ t < b ∧ ∀ x ∈ S, (b - a) / (2 * ((S.card : ℝ) + 1)) ≤ |t - x| := by
  let N := S.card
  let h : ℝ := (b - a) / ((N : ℝ) + 1)
  have hpos : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  let bucket : ℕ → Finset ℝ := fun k =>
    S.filter (fun x => a + (k : ℝ) * h ≤ x ∧ x < a + ((k : ℝ) + 1) * h)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N + 1))) bucket := by
    intro i _ j _ hij
    dsimp only [Function.onFun, bucket]
    rw [Finset.disjoint_filter]
    intro x _ hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have h1 : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast hgt
      nlinarith
  have hsum_le : ∑ k ∈ Finset.range (N + 1), (bucket k).card ≤ N := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have hex : ∃ k ∈ Finset.range (N + 1), (bucket k).card = 0 := by
    by_contra hall
    push_neg at hall
    have hge : N + 1 ≤ ∑ k ∈ Finset.range (N + 1), (bucket k).card := by
      calc N + 1 = ∑ _k ∈ Finset.range (N + 1), 1 := by simp
        _ ≤ ∑ k ∈ Finset.range (N + 1), (bucket k).card :=
          Finset.sum_le_sum fun k hk => Nat.one_le_iff_ne_zero.mpr (hall k hk)
    omega
  obtain ⟨k, hk, hcard0⟩ := hex
  have hk_lt : k < N + 1 := Finset.mem_range.mp hk
  have hk_le : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast hk_lt
  let t : ℝ := a + ((k : ℝ) + 1 / 2) * h
  refine ⟨t, ?_, ?_, ?_⟩
  · have : 0 < ((k : ℝ) + 1 / 2) * h := by positivity
    dsimp only [t]; linarith
  · have : ((k : ℝ) + 1 / 2) * h < ((N : ℝ) + 1) * h := by nlinarith
    have hNh : ((N : ℝ) + 1) * h = b - a := by
      dsimp only [h]; field_simp
    dsimp only [t]; linarith
  · intro x hx
    have hnot : x ∉ bucket k := by
      rw [Finset.card_eq_zero.mp hcard0]; simp
    simp only [bucket, Finset.mem_filter, hx, true_and, not_and_or, not_le, not_lt] at hnot
    have hhalf : (b - a) / (2 * ((N : ℝ) + 1)) = h / 2 := by
      dsimp only [h]; rw [div_div, mul_comm]
    rw [hhalf]
    rcases hnot with hlt | hge
    · have : h / 2 ≤ t - x := by dsimp only [t]; linarith
      exact this.trans (le_abs_self _)
    · have : h / 2 ≤ x - t := by dsimp only [t]; linarith
      exact this.trans (by rw [abs_sub_comm]; exact le_abs_self _)

/-- Fixed bottom height `T₁ ∈ (2, 3)` avoiding zeta zeros on `[-1, 2] x {T₁}`,
with uniform bound `M₁` on `‖ζ'/ζ‖` along the bottom segment. -/
private lemma exists_bottom_height :
    ∃ T₁ : ℝ, 2 < T₁ ∧ T₁ < 3 ∧
      (∀ σ ∈ Set.Icc (-1 : ℝ) 2, riemannZeta ((σ : ℂ) + T₁ * I) ≠ 0) ∧
      ∃ M₁ : ℝ, 0 < M₁ ∧
        ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
          ‖deriv riemannZeta ((σ : ℂ) + T₁ * I) / riemannZeta ((σ : ℂ) + T₁ * I)‖ ≤ M₁ := by
  let K : Set ℂ := Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (2 : ℝ) 3
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hfin : (K ∩ riemannZetaZeros).Finite := hKc.inter_riemannZetaZeros_finite
  obtain ⟨T₁, h2, h3, havoid⟩ := exists_avoid_finset (by norm_num : (2 : ℝ) < 3)
    (hfin.toFinset.image Complex.im)
  have hne : ∀ σ ∈ Set.Icc (-1 : ℝ) 2, riemannZeta ((σ : ℂ) + T₁ * I) ≠ 0 := by
    intro σ hσ hz
    have hmem : ((σ : ℂ) + T₁ * I) ∈ K ∩ riemannZetaZeros := by
      refine ⟨⟨?_, ?_⟩, hz⟩
      · simpa using hσ
      · simpa using Set.Ioo_subset_Icc_self ⟨h2, h3⟩
    have him : T₁ ∈ hfin.toFinset.image Complex.im := by
      refine Finset.mem_image.mpr ⟨(σ : ℂ) + T₁ * I, hfin.mem_toFinset.mpr hmem, by simp⟩
    have hpos := havoid T₁ him
    have : (3 - 2 : ℝ) / (2 * (((hfin.toFinset.image Complex.im).card : ℝ) + 1)) > 0 := by positivity
    simp at hpos
    linarith
  have hcont : ContinuousOn
      (fun σ : ℝ => ‖deriv riemannZeta ((σ : ℂ) + T₁ * I) / riemannZeta ((σ : ℂ) + T₁ * I)‖)
      (Set.Icc (-1 : ℝ) 2) := by
    refine ContinuousOn.norm ?_
    refine ContinuousOn.div ?_ ?_ (fun σ hσ => hne σ hσ)
    · have hpath : Continuous (fun σ : ℝ => (σ : ℂ) + T₁ * I) := by fun_prop
      have hd_cont : ContinuousOn (deriv riemannZeta) {s : ℂ | s ≠ 1} := fun s hs =>
        (analyticOn_riemannZeta s hs).deriv.continuousAt.continuousWithinAt
      exact hd_cont.comp hpath.continuousOn fun σ _ h1 => by
        have := congrArg Complex.im h1; simp at this; linarith
    · have hpath : Continuous (fun σ : ℝ => (σ : ℂ) + T₁ * I) := by fun_prop
      have hz_cont : ContinuousOn riemannZeta {s : ℂ | s ≠ 1} := fun s hs =>
        (analyticOn_riemannZeta s hs).continuousAt.continuousWithinAt
      exact hz_cont.comp hpath.continuousOn fun σ _ h1 => by
        have := congrArg Complex.im h1; simp at this; linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨T₁, h2, h3, hne, max M 1, by positivity, fun σ hσ => ?_⟩
  have := hM σ hσ
  rw [Real.norm_of_nonneg (norm_nonneg _)] at this
  exact this.trans (le_max_left _ _)

/-- Auxiliary horizontal integral of `1 / (x + i t)` for nonzero real `t`. -/
private lemma integral_inv_add_I_mul (x₁ x₂ t : ℝ) (ht : t ≠ 0) :
    (∫ x in x₁..x₂, ((x : ℂ) + (t : ℂ) * I)⁻¹) =
      (((Real.log (x₂ ^ 2 + t ^ 2) - Real.log (x₁ ^ 2 + t ^ 2)) / 2 : ℝ) : ℂ) -
        ((Real.arctan (x₂ / t) - Real.arctan (x₁ / t) : ℝ) : ℂ) * I := by
  let F : ℝ → ℂ := fun x =>
    ((Real.log (x ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) - ((Real.arctan (x / t) : ℝ) : ℂ) * I
  have hderiv : ∀ x : ℝ, HasDerivAt F (((x : ℂ) + (t : ℂ) * I)⁻¹) x := by
    intro x
    have hpos : 0 < x ^ 2 + t ^ 2 := by positivity
    have hre : HasDerivAt (fun u : ℝ => Real.log (u ^ 2 + t ^ 2) / 2) (x / (x ^ 2 + t ^ 2)) x := by
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2 + t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (t ^ 2)
      have h2 := (h1.log hpos.ne').div_const 2
      have hv : x / (x ^ 2 + t ^ 2) = 2 * x / (x ^ 2 + t ^ 2) / 2 := by ring
      rw [hv]; exact h2
    have him : HasDerivAt (fun u : ℝ => Real.arctan (u / t)) (t / (x ^ 2 + t ^ 2)) x := by
      have h1 : HasDerivAt (fun u : ℝ => u / t) (1 / t) x := (hasDerivAt_id x).div_const t
      have h2 := (Real.hasDerivAt_arctan (x / t)).comp x h1
      have hv : t / (x ^ 2 + t ^ 2) = 1 / (1 + (x / t) ^ 2) * (1 / t) := by
        have hden : 1 + (x / t) ^ 2 = (x ^ 2 + t ^ 2) / t ^ 2 := by field_simp; ring
        rw [hden]; field_simp
      rw [hv]; exact h2
    have hF := (hre.ofReal_comp).sub ((him.ofReal_comp).mul_const I)
    have hval : ((x : ℂ) + (t : ℂ) * I)⁻¹ =
        ↑(x / (x ^ 2 + t ^ 2)) - ↑(t / (x ^ 2 + t ^ 2)) * I := by
      have hposC : ((x ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have hsq : ((x : ℂ) + (t : ℂ) * I) * ((x : ℂ) - (t : ℂ) * I) = ((x ^ 2 + t ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [I_sq]
      symm
      apply eq_inv_of_mul_eq_one_right
      calc ((x : ℂ) + (t : ℂ) * I) * (↑(x / (x ^ 2 + t ^ 2)) - ↑(t / (x ^ 2 + t ^ 2)) * I)
          = (((x : ℂ) + (t : ℂ) * I) * ((x : ℂ) - (t : ℂ) * I)) / ((x ^ 2 + t ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
        _ = ((x ^ 2 + t ^ 2 : ℝ) : ℂ) / ((x ^ 2 + t ^ 2 : ℝ) : ℂ) := by rw [hsq]
        _ = 1 := div_self hposC
    rw [hval]
    exact hF
  have hcont : Continuous (fun x : ℝ => ((x : ℂ) + (t : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun x h0 => ?_
    have := congrArg Complex.im h0; simp at this; exact ht this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hcont.intervalIntegrable _ _)]
  simp only [F]
  push_cast
  ring

/-- Auxiliary vertical integral of `I * (x + i t)⁻¹` for nonzero real `x`. -/
private lemma I_mul_integral_inv_add_I_mul (x t₁ t₂ : ℝ) (hx : x ≠ 0) :
    I * (∫ t in t₁..t₂, ((x : ℂ) + (t : ℂ) * I)⁻¹) =
      (((Real.log (x ^ 2 + t₂ ^ 2) - Real.log (x ^ 2 + t₁ ^ 2)) / 2 : ℝ) : ℂ) +
        ((Real.arctan (t₂ / x) - Real.arctan (t₁ / x) : ℝ) : ℂ) * I := by
  rw [← intervalIntegral.integral_const_mul]
  let F : ℝ → ℂ := fun t =>
    ((Real.log (x ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) + ((Real.arctan (t / x) : ℝ) : ℂ) * I
  have hderiv : ∀ t : ℝ, HasDerivAt F (I * ((x : ℂ) + (t : ℂ) * I)⁻¹) t := by
    intro t
    have hpos : 0 < x ^ 2 + t ^ 2 := by positivity
    have hre : HasDerivAt (fun u : ℝ => Real.log (x ^ 2 + u ^ 2) / 2) (t / (x ^ 2 + t ^ 2)) t := by
      have h1 : HasDerivAt (fun u : ℝ => x ^ 2 + u ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (x ^ 2)
      have h2 := (h1.log hpos.ne').div_const 2
      have hv : t / (x ^ 2 + t ^ 2) = 2 * t / (x ^ 2 + t ^ 2) / 2 := by ring
      rw [hv]; exact h2
    have him : HasDerivAt (fun u : ℝ => Real.arctan (u / x)) (x / (x ^ 2 + t ^ 2)) t := by
      have h1 : HasDerivAt (fun u : ℝ => u / x) (1 / x) t := (hasDerivAt_id t).div_const x
      have h2 := (Real.hasDerivAt_arctan (t / x)).comp t h1
      have hv : x / (x ^ 2 + t ^ 2) = 1 / (1 + (t / x) ^ 2) * (1 / x) := by
        have hden : 1 + (t / x) ^ 2 = (x ^ 2 + t ^ 2) / x ^ 2 := by field_simp
        rw [hden]; field_simp
      rw [hv]; exact h2
    have hF := (hre.ofReal_comp).add ((him.ofReal_comp).mul_const I)
    have hval : I * ((x : ℂ) + (t : ℂ) * I)⁻¹ =
        ↑(t / (x ^ 2 + t ^ 2)) + ↑(x / (x ^ 2 + t ^ 2)) * I := by
      have hne : (x : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0; simp at this; exact hx this
      have hposC : ((x ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have hsq : ((x : ℂ) + (t : ℂ) * I) * ((x : ℂ) - (t : ℂ) * I) = ((x ^ 2 + t ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [I_sq]
      symm
      apply (eq_mul_inv_iff_mul_eq₀ hne).mpr
      calc (↑(t / (x ^ 2 + t ^ 2)) + ↑(x / (x ^ 2 + t ^ 2)) * I) * ((x : ℂ) + (t : ℂ) * I)
          = I * (((x : ℂ) + (t : ℂ) * I) * ((x : ℂ) - (t : ℂ) * I)) / ((x ^ 2 + t ^ 2 : ℝ) : ℂ) := by
            push_cast; ring_nf; simp [I_sq]
        _ = I * ((x ^ 2 + t ^ 2 : ℝ) : ℂ) / ((x ^ 2 + t ^ 2 : ℝ) : ℂ) := by rw [hsq]
        _ = I := by rw [mul_div_cancel_right₀ _ hposC]
    rw [hval]
    exact hF
  have hcont : Continuous (fun t : ℝ => I * ((x : ℂ) + (t : ℂ) * I)⁻¹) := by
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t h0 => ?_)
    have := congrArg Complex.re h0; simp at this; exact hx this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable _ _)]
  simp only [F]
  push_cast
  ring

private lemma arctan_add_arctan_inv_of_neg {u : ℝ} (hu : u < 0) :
    Real.arctan u + Real.arctan u⁻¹ = -(Real.pi / 2) := by
  have hpos : 0 < -u := neg_pos.mpr hu
  have h := Real.arctan_inv_of_pos hpos
  rw [inv_neg, Real.arctan_neg, Real.arctan_neg] at h
  linarith

/-- Boundary integral of `(s - ρ)⁻¹` around a rectangle containing `ρ` strictly in its interior. -/
private lemma rect_integral_sub_inv {a b y₁ y₂ : ℝ} {ρ : ℂ}
    (ha : a < ρ.re) (hb : ρ.re < b) (hy₁ : y₁ < ρ.im) (hy₂ : ρ.im < y₂) :
    (∫ x in a..b, ((x : ℂ) + (y₁ : ℂ) * I - ρ)⁻¹) -
      (∫ x in a..b, ((x : ℂ) + (y₂ : ℂ) * I - ρ)⁻¹) +
      I * (∫ t in y₁..y₂, ((b : ℂ) + (t : ℂ) * I - ρ)⁻¹) -
      I * (∫ t in y₁..y₂, ((a : ℂ) + (t : ℂ) * I - ρ)⁻¹) =
      2 * (Real.pi : ℂ) * I := by
  let x₁ := a - ρ.re
  let x₂ := b - ρ.re
  let t₁ := y₁ - ρ.im
  let t₂ := y₂ - ρ.im
  have hx₁ : x₁ < 0 := sub_neg.mpr ha
  have hx₂ : 0 < x₂ := sub_pos.mpr hb
  have ht₁ : t₁ < 0 := sub_neg.mpr hy₁
  have ht₂ : 0 < t₂ := sub_pos.mpr hy₂
  have hshift_x : ∀ y : ℝ, (∫ x in a..b, ((x : ℂ) + (y : ℂ) * I - ρ)⁻¹) =
      ∫ u in x₁..x₂, ((u : ℂ) + ((y - ρ.im : ℝ) : ℂ) * I)⁻¹ := by
    intro y
    rw [← intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => ((u : ℂ) + ((y - ρ.im : ℝ) : ℂ) * I)⁻¹) ρ.re]
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1; apply Complex.ext <;> simp
  have hshift_t : ∀ x : ℝ, (∫ t in y₁..y₂, ((x : ℂ) + (t : ℂ) * I - ρ)⁻¹) =
      ∫ v in t₁..t₂, (((x - ρ.re : ℝ) : ℂ) + (v : ℂ) * I)⁻¹ := by
    intro x
    rw [← intervalIntegral.integral_comp_sub_right
      (fun v : ℝ => (((x - ρ.re : ℝ) : ℂ) + (v : ℂ) * I)⁻¹) ρ.im]
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 1; apply Complex.ext <;> simp
  rw [hshift_x y₁, hshift_x y₂, hshift_t b, hshift_t a]
  change (∫ u in x₁..x₂, ((u : ℂ) + (t₁ : ℂ) * I)⁻¹) -
      (∫ u in x₁..x₂, ((u : ℂ) + (t₂ : ℂ) * I)⁻¹) +
      I * (∫ v in t₁..t₂, ((x₂ : ℂ) + (v : ℂ) * I)⁻¹) -
      I * (∫ v in t₁..t₂, ((x₁ : ℂ) + (v : ℂ) * I)⁻¹) = 2 * (Real.pi : ℂ) * I
  rw [integral_inv_add_I_mul x₁ x₂ t₁ ht₁.ne, integral_inv_add_I_mul x₁ x₂ t₂ ht₂.ne',
    I_mul_integral_inv_add_I_mul x₂ t₁ t₂ hx₂.ne', I_mul_integral_inv_add_I_mul x₁ t₁ t₂ hx₁.ne]
  have hpp : Real.arctan (x₂ / t₂) + Real.arctan (t₂ / x₂) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos hx₂ ht₂)
    rw [inv_div] at h; linarith
  have hpn : Real.arctan (x₂ / t₁) + Real.arctan (t₁ / x₂) = -(Real.pi / 2) := by
    have h := arctan_add_arctan_inv_of_neg (div_neg_of_pos_of_neg hx₂ ht₁)
    rwa [inv_div] at h
  have hnp : Real.arctan (x₁ / t₂) + Real.arctan (t₂ / x₁) = -(Real.pi / 2) := by
    have h := arctan_add_arctan_inv_of_neg (div_neg_of_neg_of_pos hx₁ ht₂)
    rwa [inv_div] at h
  have hnn : Real.arctan (x₁ / t₁) + Real.arctan (t₁ / x₁) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos_of_neg_of_neg hx₁ ht₁)
    rw [inv_div] at h; linarith
  have him_sum :
      -(Real.arctan (x₂ / t₁) - Real.arctan (x₁ / t₁)) +
        (Real.arctan (x₂ / t₂) - Real.arctan (x₁ / t₂)) +
        (Real.arctan (t₂ / x₂) - Real.arctan (t₁ / x₂)) -
        (Real.arctan (t₂ / x₁) - Real.arctan (t₁ / x₁)) = 2 * Real.pi := by
    linarith
  have him_sumC :
      -((↑(Real.arctan (x₂ / t₁) - Real.arctan (x₁ / t₁)) : ℂ)) +
        ↑(Real.arctan (x₂ / t₂) - Real.arctan (x₁ / t₂)) +
        ↑(Real.arctan (t₂ / x₂) - Real.arctan (t₁ / x₂)) -
        ↑(Real.arctan (t₂ / x₁) - Real.arctan (t₁ / x₁)) = 2 * (Real.pi : ℂ) := by
    exact_mod_cast him_sum
  calc (↑((Real.log (x₂ ^ 2 + t₁ ^ 2) - Real.log (x₁ ^ 2 + t₁ ^ 2)) / 2) -
          ↑(Real.arctan (x₂ / t₁) - Real.arctan (x₁ / t₁)) * I) -
        (↑((Real.log (x₂ ^ 2 + t₂ ^ 2) - Real.log (x₁ ^ 2 + t₂ ^ 2)) / 2) -
          ↑(Real.arctan (x₂ / t₂) - Real.arctan (x₁ / t₂)) * I) +
        (↑((Real.log (x₂ ^ 2 + t₂ ^ 2) - Real.log (x₂ ^ 2 + t₁ ^ 2)) / 2) +
          ↑(Real.arctan (t₂ / x₂) - Real.arctan (t₁ / x₂)) * I) -
        (↑((Real.log (x₁ ^ 2 + t₂ ^ 2) - Real.log (x₁ ^ 2 + t₁ ^ 2)) / 2) +
          ↑(Real.arctan (t₂ / x₁) - Real.arctan (t₁ / x₁)) * I)
      = (-↑(Real.arctan (x₂ / t₁) - Real.arctan (x₁ / t₁)) +
          ↑(Real.arctan (x₂ / t₂) - Real.arctan (x₁ / t₂)) +
          ↑(Real.arctan (t₂ / x₂) - Real.arctan (t₁ / x₂)) -
          ↑(Real.arctan (t₂ / x₁) - Real.arctan (t₁ / x₁))) * I := by
        push_cast; ring
    _ = 2 * (Real.pi : ℂ) * I := by rw [him_sumC]

private lemma hasDerivAt_ofReal_cpow {y : ℝ} (hy : 0 < y) (s : ℂ) :
    HasDerivAt (fun z : ℂ => (y : ℂ) ^ z) ((Real.log y : ℂ) * (y : ℂ) ^ s) s := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have heq : (fun z : ℂ => (y : ℂ) ^ z) = (fun z : ℂ => Complex.exp ((Real.log y : ℂ) * z)) := by
    ext z
    rw [Complex.cpow_def_of_ne_zero hyC, Complex.ofReal_log hy.le]
  have hs : (y : ℂ) ^ s = Complex.exp ((Real.log y : ℂ) * s) := congrFun heq s
  rw [heq, hs]
  have h := ((hasDerivAt_id s).const_mul (Real.log y : ℂ)).cexp
  simpa [mul_comm] using h

/-- Logarithmic derivative of a finite product of powers `(z - ρ) ^ m ρ`. -/
private lemma deriv_prod_sub_pow_div {S : Finset ℂ} (m : ℂ → ℕ) {s : ℂ} (hs : ∀ ρ ∈ S, s ≠ ρ) :
    deriv (fun z => ∏ ρ ∈ S, (z - ρ) ^ m ρ) s / (∏ ρ ∈ S, (s - ρ) ^ m ρ) =
      ∑ ρ ∈ S, (m ρ : ℂ) / (s - ρ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert ρ S hρ ih =>
    have hsρ : s ≠ ρ := hs ρ (Finset.mem_insert_self ρ S)
    have hsS : ∀ r ∈ S, s ≠ r := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hne1 : (s - ρ) ^ m ρ ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hsρ)
    have hne2 : (∏ r ∈ S, (s - r) ^ m r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr => pow_ne_zero _ (sub_ne_zero.mpr (hsS r hr))
    have hd1 : HasDerivAt (fun z => (z - ρ) ^ m ρ) ((m ρ : ℂ) * (s - ρ) ^ (m ρ - 1)) s := by
      have h := ((hasDerivAt_id s).sub_const ρ).fun_pow (m ρ)
      rwa [mul_one] at h
    have hd2 : DifferentiableAt ℂ (fun z => ∏ r ∈ S, (z - r) ^ m r) s := by
      refine Finset.induction_on S (by simpa using differentiableAt_const (1 : ℂ)) ?_
      intro a T ha ihT
      have h1 : DifferentiableAt ℂ (fun z : ℂ => (z - a) ^ m a) s :=
        (((hasDerivAt_id s).sub_const a).pow (m a)).differentiableAt
      have heq : (fun z : ℂ => ∏ r ∈ insert a T, (z - r) ^ m r) =
          fun z : ℂ => (z - a) ^ m a * ∏ r ∈ T, (z - r) ^ m r := by
        ext z; exact Finset.prod_insert ha
      rw [heq]
      exact (h1.hasDerivAt.mul ihT.hasDerivAt).differentiableAt
    have hfn : (fun z => ∏ r ∈ insert ρ S, (z - r) ^ m r) =
        fun z => (z - ρ) ^ m ρ * ∏ r ∈ S, (z - r) ^ m r := by
      ext z; exact Finset.prod_insert hρ
    rw [hfn, Finset.prod_insert hρ, Finset.sum_insert hρ]
    rw [deriv_fun_mul hd1.differentiableAt hd2, hd1.deriv]
    have hterm : ((m ρ : ℂ) * (s - ρ) ^ (m ρ - 1)) / ((s - ρ) ^ m ρ) = (m ρ : ℂ) / (s - ρ) := by
      cases hk : m ρ with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ]
        have hne_s : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
        have hne_k : (s - ρ) ^ k ≠ 0 := pow_ne_zero k hne_s
        field_simp
    calc ((m ρ : ℂ) * (s - ρ) ^ (m ρ - 1) * (∏ r ∈ S, (s - r) ^ m r) +
          (s - ρ) ^ m ρ * deriv (fun z => ∏ r ∈ S, (z - r) ^ m r) s) /
          ((s - ρ) ^ m ρ * ∏ r ∈ S, (s - r) ^ m r)
        = ((m ρ : ℂ) * (s - ρ) ^ (m ρ - 1)) / ((s - ρ) ^ m ρ) +
          deriv (fun z => ∏ r ∈ S, (z - r) ^ m r) s / (∏ r ∈ S, (s - r) ^ m r) := by
          rw [add_div, mul_div_mul_right _ _ hne2, mul_div_mul_left _ _ hne1]
      _ = (m ρ : ℂ) / (s - ρ) + ∑ r ∈ S, (m r : ℂ) / (s - r) := by rw [hterm, ih hsS]

/-- Rectangle Cauchy residue theorem for `(deriv riemannZeta s / riemannZeta s) * y ^ s`
on `[a, b] x [y₁, y₂]` with `0 < y₁ < y₂` and no zeta zeros on the boundary. -/
private lemma rect_residue_zeta {a b y₁ y₂ y : ℝ}
    (hab : a < b) (hy₁ : 0 < y₁) (hy₁₂ : y₁ < y₂) (hy : 0 < y)
    (hbot : ∀ x ∈ Set.Icc a b, riemannZeta ((x : ℂ) + (y₁ : ℂ) * I) ≠ 0)
    (htop : ∀ x ∈ Set.Icc a b, riemannZeta ((x : ℂ) + (y₂ : ℂ) * I) ≠ 0)
    (hright : ∀ t ∈ Set.Icc y₁ y₂, riemannZeta ((b : ℂ) + (t : ℂ) * I) ≠ 0)
    (hleft : ∀ t ∈ Set.Icc y₁ y₂, riemannZeta ((a : ℂ) + (t : ℂ) * I) ≠ 0)
    (hR : ({ρ : ℂ | a < ρ.re ∧ ρ.re < b ∧ y₁ < ρ.im ∧ ρ.im < y₂ ∧ riemannZeta ρ = 0}).Finite) :
    (∫ x in a..b, (deriv riemannZeta ((x : ℂ) + (y₁ : ℂ) * I) /
        riemannZeta ((x : ℂ) + (y₁ : ℂ) * I)) * (y : ℂ) ^ ((x : ℂ) + (y₁ : ℂ) * I)) -
      (∫ x in a..b, (deriv riemannZeta ((x : ℂ) + (y₂ : ℂ) * I) /
        riemannZeta ((x : ℂ) + (y₂ : ℂ) * I)) * (y : ℂ) ^ ((x : ℂ) + (y₂ : ℂ) * I)) +
      I * (∫ t in y₁..y₂, (deriv riemannZeta ((b : ℂ) + (t : ℂ) * I) /
        riemannZeta ((b : ℂ) + (t : ℂ) * I)) * (y : ℂ) ^ ((b : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in y₁..y₂, (deriv riemannZeta ((a : ℂ) + (t : ℂ) * I) /
        riemannZeta ((a : ℂ) + (t : ℂ) * I)) * (y : ℂ) ^ ((a : ℂ) + (t : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I *
        ∑ ρ ∈ hR.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ := by
  classical
  let W : Set ℂ := Set.Ioo (a - 1) (b + 1) ×ℂ Set.Ioo (y₁ / 2) (y₂ + 1)
  have hW_open : IsOpen W := isOpen_Ioo.reProdIm isOpen_Ioo
  let Rbox : Set ℂ := Set.Icc a b ×ℂ Set.Icc y₁ y₂
  have hRW : Rbox ⊆ W := by
    intro s hs
    exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
  have hW_ne1 : ∀ s ∈ W, s ≠ 1 := by
    intro s hs h1
    have := congrArg Complex.im h1
    simp at this
    linarith [hs.2.1]
  have hanaW : AnalyticOnNhd ℂ riemannZeta W := fun s hs =>
    analyticOn_riemannZeta s (hW_ne1 s hs)
  have hmeroW : MeromorphicOn riemannZeta W := hanaW.meromorphicOn
  have hord_ne_top : ∀ u : W, meromorphicOrderAt riemannZeta u ≠ ⊤ := by
    intro u
    rw [(hanaW u.1 u.2).meromorphicOrderAt_eq]
    intro htop_ord
    have hzero : analyticOrderAt riemannZeta u.1 = ⊤ := by simpa using htop_ord
    have hev : ∀ᶠ z in nhds u.1, riemannZeta z = 0 := analyticOrderAt_eq_top.mp hzero
    have h2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
    have hconn : IsConnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
      isConnected_compl_singleton_of_one_lt_rank (by simp) 1
    have hident := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hconn.isPreconnected (hW_ne1 u.1 u.2) hev
    exact h2 (hident (by norm_num : (2 : ℂ) ≠ 1))
  have hsupp_fin : (MeromorphicOn.divisor riemannZeta W).support.Finite := by
    let Kcl : Set ℂ := Set.Icc (a - 1) (b + 1) ×ℂ Set.Icc (y₁ / 2) (y₂ + 1)
    have hfinK : (Kcl ∩ riemannZetaZeros).Finite :=
      (isCompact_Icc.reProdIm isCompact_Icc).inter_riemannZetaZeros_finite
    refine hfinK.subset fun u hu => ?_
    have huW : u ∈ W := (MeromorphicOn.divisor riemannZeta W).supportWithinDomain hu
    refine ⟨⟨⟨huW.1.1.le, huW.1.2.le⟩, ⟨huW.2.1.le, huW.2.2.le⟩⟩, ?_⟩
    by_contra hnz
    have hdiv0 : MeromorphicOn.divisor riemannZeta W u = 0 := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hanaW huW, (hanaW u huW).analyticOrderAt_eq_zero.mpr hnz]; simp
    exact hu hdiv0
  obtain ⟨g, hg_ana, hg_ne, hfac⟩ := hmeroW.extract_zeros_poles hord_ne_top hsupp_fin
  let S : Finset ℂ := hsupp_fin.toFinset
  let mult : ℂ → ℕ := fun ρ => (analyticOrderAt riemannZeta ρ).toNat
  have hdiv_eq_mult : ∀ ρ ∈ W, MeromorphicOn.divisor riemannZeta W ρ = (mult ρ : ℤ) := by
    intro ρ hρ
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hanaW hρ]
    have hne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
      intro htop_ord
      have := hord_ne_top ⟨ρ, hρ⟩
      rw [(hanaW ρ hρ).meromorphicOrderAt_eq, htop_ord] at this
      exact this rfl
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
    simp [mult, ← hk]
  -- Exact factorization on W by continuity from codiscreteWithin W
  let P : ℂ → ℂ := fun z => (∏ ρ ∈ S, (z - ρ) ^ mult ρ) * g z
  have hP_eq : ∀ z ∈ W, riemannZeta z = P z := by
    have hcod_eq : riemannZeta =ᶠ[Filter.codiscreteWithin W] P := by
      filter_upwards [hfac] with z hz
      rw [hz, Pi.smul_apply', smul_eq_mul]
      dsimp only [P]
      congr 1
      have hfinprod : (∏ᶠ u : ℂ, (fun x : ℂ => x - u) ^ MeromorphicOn.divisor riemannZeta W u) =
          ∏ ρ ∈ S, (fun x : ℂ => x - ρ) ^ MeromorphicOn.divisor riemannZeta W ρ := by
        apply finprod_eq_prod_of_mulSupport_subset
        intro u hu
        simp only [Function.mem_mulSupport] at hu
        have hdu : MeromorphicOn.divisor riemannZeta W u ≠ 0 := by
          intro h0; exact hu (by simp [h0])
        exact hsupp_fin.mem_toFinset.mpr hdu
      rw [hfinprod, Finset.prod_apply]
      refine Finset.prod_congr rfl fun ρ hρ => ?_
      have hρW : ρ ∈ W := (MeromorphicOn.divisor riemannZeta W).supportWithinDomain (hsupp_fin.mem_toFinset.mp hρ)
      rw [hdiv_eq_mult ρ hρW, zpow_natCast, Pi.pow_apply]
    intro z hz
    have hnhds : riemannZeta =ᶠ[nhdsWithin z {z}ᶜ] P := by
      have hmem : {w | riemannZeta w = P w} ∪ Wᶜ ∈ nhdsWithin z {z}ᶜ :=
        (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hcod_eq) z hz
      have hW_nw : W ∈ nhdsWithin z {z}ᶜ := nhdsWithin_le_nhds (hW_open.mem_nhds hz)
      filter_upwards [hmem, hW_nw] with w hw1 hw2
      exact hw1.resolve_right (not_not.mpr hw2)
    have hc1 : ContinuousAt riemannZeta z := (hanaW z hz).continuousAt
    have hc2 : ContinuousAt P z := by
      have hpoly : Continuous (fun w : ℂ => ∏ ρ ∈ S, (w - ρ) ^ mult ρ) := by fun_prop
      exact hpoly.continuousAt.mul (hg_ana z hz).continuousAt
    haveI : (nhdsWithin z ({z}ᶜ : Set ℂ)).NeBot := by
      rw [Filter.neBot_iff]
      intro hbot_eq
      have hemp : (∅ : Set ℂ) ∈ nhdsWithin z ({z}ᶜ : Set ℂ) := hbot_eq ▸ Filter.mem_bot
      rw [Metric.mem_nhdsWithin_iff] at hemp
      obtain ⟨ε, hε, hsub⟩ := hemp
      have hpt : z + ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball z ε ∩ ({z}ᶜ : Set ℂ) := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (half_pos hε)]
          linarith
        · intro heq
          have : ((ε / 2 : ℝ) : ℂ) = 0 := by
            have := congr_arg (fun w => w - z) (Set.mem_singleton_iff.mp heq)
            simpa using this
          have : ε / 2 = 0 := Complex.ofReal_eq_zero.mp this
          linarith
      exact hsub hpt
    exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' hnhds.symm)
  -- Logarithmic derivative identity at every non-zero point in W
  have hld_eq : ∀ s ∈ W, riemannZeta s ≠ 0 →
      deriv riemannZeta s / riemannZeta s =
        deriv g s / g s + ∑ ρ ∈ S, (mult ρ : ℂ) / (s - ρ) := by
    intro s hs hsnz
    have hEq_nhds : riemannZeta =ᶠ[nhds s] P :=
      Filter.eventually_of_mem (hW_open.mem_nhds hs) hP_eq
    rw [hEq_nhds.deriv_eq, hP_eq s hs]
    have hprod_ne : (∏ ρ ∈ S, (s - ρ) ^ mult ρ) ≠ 0 := by
      intro h0
      have : P s = 0 := by simp [P, h0]
      exact hsnz (hP_eq s hs ▸ this)
    have hs_ne : ∀ ρ ∈ S, s ≠ ρ := by
      intro ρ hρ heq
      subst heq
      have hρW : s ∈ W := hs
      have hdiv_ne : MeromorphicOn.divisor riemannZeta W s ≠ 0 := hsupp_fin.mem_toFinset.mp hρ
      have hmult_pos : 0 < mult s := by
        have := hdiv_eq_mult s hρW; omega
      have h0 : (∏ r ∈ S, (s - r) ^ mult r) = 0 :=
        Finset.prod_eq_zero hρ (by simp [zero_pow hmult_pos.ne'])
      exact hprod_ne h0
    have hd_prod : DifferentiableAt ℂ (fun z => ∏ ρ ∈ S, (z - ρ) ^ mult ρ) s := by
      refine Finset.induction_on S (by simpa using differentiableAt_const (1 : ℂ)) ?_
      intro a T ha ih
      have h1 : DifferentiableAt ℂ (fun z : ℂ => (z - a) ^ mult a) s :=
        (((hasDerivAt_id s).sub_const a).pow (mult a)).differentiableAt
      have heq : (fun z : ℂ => ∏ ρ ∈ insert a T, (z - ρ) ^ mult ρ) =
          fun z : ℂ => (z - a) ^ mult a * ∏ ρ ∈ T, (z - ρ) ^ mult ρ := by
        ext z; exact Finset.prod_insert ha
      rw [heq]
      exact (h1.hasDerivAt.mul ih.hasDerivAt).differentiableAt
    have hd_g : DifferentiableAt ℂ g s := (hg_ana s hs).differentiableAt
    have hg_ne_s : g s ≠ 0 := hg_ne ⟨s, hs⟩
    change deriv (fun z => (∏ ρ ∈ S, (z - ρ) ^ mult ρ) * g z) s /
        ((∏ ρ ∈ S, (s - ρ) ^ mult ρ) * g s) = _
    rw [deriv_fun_mul hd_prod hd_g]
    have hsplit : (deriv (fun z => ∏ ρ ∈ S, (z - ρ) ^ mult ρ) s * g s +
        (∏ ρ ∈ S, (s - ρ) ^ mult ρ) * deriv g s) / ((∏ ρ ∈ S, (s - ρ) ^ mult ρ) * g s) =
        deriv g s / g s +
        deriv (fun z => ∏ ρ ∈ S, (z - ρ) ^ mult ρ) s / (∏ ρ ∈ S, (s - ρ) ^ mult ρ) := by
      rw [add_div, mul_div_mul_right _ _ hg_ne_s, mul_div_mul_left _ _ hprod_ne, add_comm]
    rw [hsplit, deriv_prod_sub_pow_div mult hs_ne]
  -- Boundary operator B(f)
  let B : (ℂ → ℂ) → ℂ := fun f =>
    (∫ x in a..b, f ((x : ℂ) + (y₁ : ℂ) * I)) -
      (∫ x in a..b, f ((x : ℂ) + (y₂ : ℂ) * I)) +
      I * (∫ t in y₁..y₂, f ((b : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in y₁..y₂, f ((a : ℂ) + (t : ℂ) * I))
  have hB_zero : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f Rbox → B f = 0 := by
    intro f hf
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I)
    have hu1 : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
    have hu2 : Set.uIcc y₁ y₂ = Set.Icc y₁ y₂ := Set.uIcc_of_le hy₁₂.le
    have hbox : (Set.uIcc ((a : ℂ) + (y₁ : ℂ) * I).re ((b : ℂ) + (y₂ : ℂ) * I).re ×ℂ
        Set.uIcc ((a : ℂ) + (y₁ : ℂ) * I).im ((b : ℂ) + (y₂ : ℂ) * I).im) = Rbox := by
      simp [Rbox, hu1, hu2]
    simpa [B, smul_eq_mul, hbox] using hrect (hbox.symm ▸ hf)
  have hB_congr : ∀ f₁ f₂ : ℂ → ℂ,
      (∀ x ∈ Set.Icc a b, f₁ ((x : ℂ) + (y₁ : ℂ) * I) = f₂ ((x : ℂ) + (y₁ : ℂ) * I)) →
      (∀ x ∈ Set.Icc a b, f₁ ((x : ℂ) + (y₂ : ℂ) * I) = f₂ ((x : ℂ) + (y₂ : ℂ) * I)) →
      (∀ t ∈ Set.Icc y₁ y₂, f₁ ((b : ℂ) + (t : ℂ) * I) = f₂ ((b : ℂ) + (t : ℂ) * I)) →
      (∀ t ∈ Set.Icc y₁ y₂, f₁ ((a : ℂ) + (t : ℂ) * I) = f₂ ((a : ℂ) + (t : ℂ) * I)) →
      B f₁ = B f₂ := by
    intro f₁ f₂ h1 h2 h3 h4
    dsimp only [B]
    have hu1 : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
    have hu2 : Set.uIcc y₁ y₂ = Set.Icc y₁ y₂ := Set.uIcc_of_le hy₁₂.le
    congr 1
    · congr 1
      · congr 1
        · exact intervalIntegral.integral_congr (fun x hx => h1 x (hu1 ▸ hx))
        · exact intervalIntegral.integral_congr (fun x hx => h2 x (hu1 ▸ hx))
      · congr 1
        exact intervalIntegral.integral_congr (fun t ht => h3 t (hu2 ▸ ht))
    · congr 1
      exact intervalIntegral.integral_congr (fun t ht => h4 t (hu2 ▸ ht))
  have hB_add : ∀ f₁ f₂ : ℂ → ℂ,
      ContinuousOn (fun x : ℝ => f₁ ((x : ℂ) + (y₁ : ℂ) * I)) (Set.Icc a b) →
      ContinuousOn (fun x : ℝ => f₂ ((x : ℂ) + (y₁ : ℂ) * I)) (Set.Icc a b) →
      ContinuousOn (fun x : ℝ => f₁ ((x : ℂ) + (y₂ : ℂ) * I)) (Set.Icc a b) →
      ContinuousOn (fun x : ℝ => f₂ ((x : ℂ) + (y₂ : ℂ) * I)) (Set.Icc a b) →
      ContinuousOn (fun t : ℝ => f₁ ((b : ℂ) + (t : ℂ) * I)) (Set.Icc y₁ y₂) →
      ContinuousOn (fun t : ℝ => f₂ ((b : ℂ) + (t : ℂ) * I)) (Set.Icc y₁ y₂) →
      ContinuousOn (fun t : ℝ => f₁ ((a : ℂ) + (t : ℂ) * I)) (Set.Icc y₁ y₂) →
      ContinuousOn (fun t : ℝ => f₂ ((a : ℂ) + (t : ℂ) * I)) (Set.Icc y₁ y₂) →
      B (fun s => f₁ s + f₂ s) = B f₁ + B f₂ := by
    intro f₁ f₂ c1 c2 c3 c4 c5 c6 c7 c8
    dsimp only [B]
    rw [intervalIntegral.integral_add (c1.intervalIntegrable_of_Icc hab.le) (c2.intervalIntegrable_of_Icc hab.le),
      intervalIntegral.integral_add (c3.intervalIntegrable_of_Icc hab.le) (c4.intervalIntegrable_of_Icc hab.le),
      intervalIntegral.integral_add (c5.intervalIntegrable_of_Icc hy₁₂.le) (c6.intervalIntegrable_of_Icc hy₁₂.le),
      intervalIntegral.integral_add (c7.intervalIntegrable_of_Icc hy₁₂.le) (c8.intervalIntegrable_of_Icc hy₁₂.le)]
    ring
  have hB_smul : ∀ (c : ℂ) (f : ℂ → ℂ), B (fun s => c * f s) = c * B f := by
    intro c f
    dsimp only [B]
    simp only [intervalIntegral.integral_const_mul]
    ring
  have hB_sum : ∀ (T : Finset ℂ) (F : ℂ → ℂ → ℂ),
      (∀ ρ ∈ T, ContinuousOn (fun x : ℝ => F ρ ((x : ℂ) + (y₁ : ℂ) * I)) (Set.Icc a b)) →
      (∀ ρ ∈ T, ContinuousOn (fun x : ℝ => F ρ ((x : ℂ) + (y₂ : ℂ) * I)) (Set.Icc a b)) →
      (∀ ρ ∈ T, ContinuousOn (fun t : ℝ => F ρ ((b : ℂ) + (t : ℂ) * I)) (Set.Icc y₁ y₂)) →
      (∀ ρ ∈ T, ContinuousOn (fun t : ℝ => F ρ ((a : ℂ) + (t : ℂ) * I)) (Set.Icc y₁ y₂)) →
      B (fun s => ∑ ρ ∈ T, F ρ s) = ∑ ρ ∈ T, B (F ρ) := by
    intro T F c1 c2 c3 c4
    dsimp only [B]
    rw [intervalIntegral.integral_finset_sum (fun ρ hρ => (c1 ρ hρ).intervalIntegrable_of_Icc hab.le),
      intervalIntegral.integral_finset_sum (fun ρ hρ => (c2 ρ hρ).intervalIntegrable_of_Icc hab.le),
      intervalIntegral.integral_finset_sum (fun ρ hρ => (c3 ρ hρ).intervalIntegrable_of_Icc hy₁₂.le),
      intervalIntegral.integral_finset_sum (fun ρ hρ => (c4 ρ hρ).intervalIntegrable_of_Icc hy₁₂.le)]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  -- Evaluate B on each pole term
  have hB_pole : ∀ ρ ∈ S,
      B (fun s => (1 / (s - ρ)) * (y : ℂ) ^ s) =
        if ρ ∈ hR.toFinset then 2 * (Real.pi : ℂ) * I * (y : ℂ) ^ ρ else 0 := by
    intro ρ hρ
    have hρW : ρ ∈ W := (MeromorphicOn.divisor riemannZeta W).supportWithinDomain (hsupp_fin.mem_toFinset.mp hρ)
    have hρz : riemannZeta ρ = 0 := by
      by_contra hnz
      have hdiv0 : MeromorphicOn.divisor riemannZeta W ρ = 0 := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hanaW hρW, (hanaW ρ hρW).analyticOrderAt_eq_zero.mpr hnz]; simp
      exact hsupp_fin.mem_toFinset.mp hρ hdiv0
    by_cases hρR : ρ ∈ hR.toFinset
    · rw [if_pos hρR]
      obtain ⟨h1, h2, h3, h4, _⟩ := hR.mem_toFinset.mp hρR
      let ds : ℂ → ℂ := dslope (fun s : ℂ => (y : ℂ) ^ s) ρ
      have hds_diff : DifferentiableOn ℂ ds Rbox := by
        have hdiff_all : Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ s) := fun s =>
          (hasDerivAt_ofReal_cpow hy s).differentiableAt
        exact ((Complex.differentiableOn_dslope (IsOpen.mem_nhds isOpen_univ trivial)).mpr
          hdiff_all.differentiableOn).mono (Set.subset_univ _)
      have hsplit : ∀ s : ℂ, s ≠ ρ →
          (1 / (s - ρ)) * (y : ℂ) ^ s = (y : ℂ) ^ ρ * (s - ρ)⁻¹ + ds s := by
        intro s hs
        simp only [ds, dslope_of_ne _ hs, slope_def_field]
        field_simp [sub_ne_zero.mpr hs]
        ring
      have hne_bot : ∀ x ∈ Set.Icc a b, (x : ℂ) + (y₁ : ℂ) * I ≠ ρ := fun x hx h => hbot x hx (h ▸ hρz)
      have hne_top : ∀ x ∈ Set.Icc a b, (x : ℂ) + (y₂ : ℂ) * I ≠ ρ := fun x hx h => htop x hx (h ▸ hρz)
      have hne_right : ∀ t ∈ Set.Icc y₁ y₂, (b : ℂ) + (t : ℂ) * I ≠ ρ := fun t ht h => hright t ht (h ▸ hρz)
      have hne_left : ∀ t ∈ Set.Icc y₁ y₂, (a : ℂ) + (t : ℂ) * I ≠ ρ := fun t ht h => hleft t ht (h ▸ hρz)
      rw [hB_congr (fun s => (1 / (s - ρ)) * (y : ℂ) ^ s) (fun s => (y : ℂ) ^ ρ * (s - ρ)⁻¹ + ds s)
        (fun x hx => hsplit _ (hne_bot x hx)) (fun x hx => hsplit _ (hne_top x hx))
        (fun t ht => hsplit _ (hne_right t ht)) (fun t ht => hsplit _ (hne_left t ht))]
      rw [hB_add (fun s => (y : ℂ) ^ ρ * (s - ρ)⁻¹) ds]
      · rw [hB_zero ds hds_diff, add_zero, hB_smul ((y : ℂ) ^ ρ) (fun s => (s - ρ)⁻¹)]
        have hrect := rect_integral_sub_inv h1 h2 h3 h4
        change (y : ℂ) ^ ρ * ((∫ x in a..b, ((x : ℂ) + (y₁ : ℂ) * I - ρ)⁻¹) -
          (∫ x in a..b, ((x : ℂ) + (y₂ : ℂ) * I - ρ)⁻¹) +
          I * (∫ t in y₁..y₂, ((b : ℂ) + (t : ℂ) * I - ρ)⁻¹) -
          I * (∫ t in y₁..y₂, ((a : ℂ) + (t : ℂ) * I - ρ)⁻¹)) = _
        rw [hrect]; ring
      · exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) (fun u hu => sub_ne_zero.mpr (hne_bot u hu)))
      · exact hds_diff.continuousOn.comp (by fun_prop) (fun u hu => ⟨by simpa using hu, by simp [hy₁₂.le]⟩)
      · exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) (fun u hu => sub_ne_zero.mpr (hne_top u hu)))
      · exact hds_diff.continuousOn.comp (by fun_prop) (fun u hu => ⟨by simpa using hu, by simp [hy₁₂.le]⟩)
      · exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) (fun u hu => sub_ne_zero.mpr (hne_right u hu)))
      · exact hds_diff.continuousOn.comp (by fun_prop) (fun u hu => ⟨by simp [hab.le], by simpa using hu⟩)
      · exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) (fun u hu => sub_ne_zero.mpr (hne_left u hu)))
      · exact hds_diff.continuousOn.comp (by fun_prop) (fun u hu => ⟨by simp [hab.le], by simpa using hu⟩)
    · rw [if_neg hρR]
      have hnotR : ρ ∉ Rbox := by
        intro hmem
        rcases eq_or_lt_of_le hmem.1.1 with ha_eq | ha_lt
        · exact hleft ρ.im hmem.2 (by convert hρz; apply Complex.ext <;> simp [ha_eq])
        rcases eq_or_lt_of_le hmem.1.2 with hb_eq | hb_lt
        · exact hright ρ.im hmem.2 (by convert hρz; apply Complex.ext <;> simp [hb_eq])
        rcases eq_or_lt_of_le hmem.2.1 with hy₁_eq | hy₁_lt
        · exact hbot ρ.re hmem.1 (by convert hρz; apply Complex.ext <;> simp [hy₁_eq])
        rcases eq_or_lt_of_le hmem.2.2 with hy₂_eq | hy₂_lt
        · exact htop ρ.re hmem.1 (by convert hρz; apply Complex.ext <;> simp [hy₂_eq])
        exact hρR (hR.mem_toFinset.mpr ⟨ha_lt, hb_lt, hy₁_lt, hy₂_lt, hρz⟩)
      refine hB_zero (fun s => (1 / (s - ρ)) * (y : ℂ) ^ s) ?_
      intro s hs
      have hne : s - ρ ≠ 0 := sub_ne_zero.mpr (fun h => hnotR (h ▸ hs))
      have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 / (z - ρ)) s :=
        (differentiableAt_const 1).div ((differentiableAt_id).sub (differentiableAt_const ρ)) hne
      exact (h1.mul (hasDerivAt_ofReal_cpow hy s).differentiableAt).differentiableWithinAt
  -- Combine regular part g'/g * y^s and pole sum
  let reg : ℂ → ℂ := fun s => (deriv g s / g s) * (y : ℂ) ^ s
  let poles : ℂ → ℂ := fun s => ∑ ρ ∈ S, (mult ρ : ℂ) * ((1 / (s - ρ)) * (y : ℂ) ^ s)
  have hreg_diff : DifferentiableOn ℂ reg Rbox := by
    intro s hs
    have hsW : s ∈ W := hRW hs
    have hd1 : DifferentiableAt ℂ (deriv g) s := (hg_ana s hsW).deriv.differentiableAt
    have hd2 : DifferentiableAt ℂ g s := (hg_ana s hsW).differentiableAt
    have hdiv : DifferentiableAt ℂ (fun z => deriv g z / g z) s := hd1.div hd2 (hg_ne ⟨s, hsW⟩)
    exact (hdiv.mul (hasDerivAt_ofReal_cpow hy s).differentiableAt).differentiableWithinAt
  have hne_S_bdry : ∀ ρ ∈ S,
      (∀ x ∈ Set.Icc a b, (x : ℂ) + (y₁ : ℂ) * I ≠ ρ) ∧
      (∀ x ∈ Set.Icc a b, (x : ℂ) + (y₂ : ℂ) * I ≠ ρ) ∧
      (∀ t ∈ Set.Icc y₁ y₂, (b : ℂ) + (t : ℂ) * I ≠ ρ) ∧
      (∀ t ∈ Set.Icc y₁ y₂, (a : ℂ) + (t : ℂ) * I ≠ ρ) := by
    intro ρ hρ
    have hρW : ρ ∈ W := (MeromorphicOn.divisor riemannZeta W).supportWithinDomain (hsupp_fin.mem_toFinset.mp hρ)
    have hρz : riemannZeta ρ = 0 := by
      by_contra hnz
      have hdiv0 : MeromorphicOn.divisor riemannZeta W ρ = 0 := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hanaW hρW, (hanaW ρ hρW).analyticOrderAt_eq_zero.mpr hnz]; simp
      exact hsupp_fin.mem_toFinset.mp hρ hdiv0
    exact ⟨fun x hx h => hbot x hx (h ▸ hρz), fun x hx h => htop x hx (h ▸ hρz),
      fun t ht h => hright t ht (h ▸ hρz), fun t ht h => hleft t ht (h ▸ hρz)⟩
  have hcpow_cont : Continuous (fun s : ℂ => (y : ℂ) ^ s) :=
    Differentiable.continuous (fun s => (hasDerivAt_ofReal_cpow hy s).differentiableAt)
  have hcont_term : ∀ ρ ∈ S,
      ContinuousOn (fun x : ℝ => (mult ρ : ℂ) * ((1 / (((x : ℂ) + (y₁ : ℂ) * I) - ρ)) * (y : ℂ) ^ ((x : ℂ) + (y₁ : ℂ) * I))) (Set.Icc a b) ∧
      ContinuousOn (fun x : ℝ => (mult ρ : ℂ) * ((1 / (((x : ℂ) + (y₂ : ℂ) * I) - ρ)) * (y : ℂ) ^ ((x : ℂ) + (y₂ : ℂ) * I))) (Set.Icc a b) ∧
      ContinuousOn (fun t : ℝ => (mult ρ : ℂ) * ((1 / (((b : ℂ) + (t : ℂ) * I) - ρ)) * (y : ℂ) ^ ((b : ℂ) + (t : ℂ) * I))) (Set.Icc y₁ y₂) ∧
      ContinuousOn (fun t : ℝ => (mult ρ : ℂ) * ((1 / (((a : ℂ) + (t : ℂ) * I) - ρ)) * (y : ℂ) ^ ((a : ℂ) + (t : ℂ) * I))) (Set.Icc y₁ y₂) := by
    intro ρ hρ
    obtain ⟨hb1, ht1, hr1, hl1⟩ := hne_S_bdry ρ hρ
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact continuousOn_const.mul ((continuousOn_const.div (by fun_prop) (fun u hu => sub_ne_zero.mpr (hb1 u hu))).mul (hcpow_cont.comp (by fun_prop)).continuousOn)
    · exact continuousOn_const.mul ((continuousOn_const.div (by fun_prop) (fun u hu => sub_ne_zero.mpr (ht1 u hu))).mul (hcpow_cont.comp (by fun_prop)).continuousOn)
    · exact continuousOn_const.mul ((continuousOn_const.div (by fun_prop) (fun u hu => sub_ne_zero.mpr (hr1 u hu))).mul (hcpow_cont.comp (by fun_prop)).continuousOn)
    · exact continuousOn_const.mul ((continuousOn_const.div (by fun_prop) (fun u hu => sub_ne_zero.mpr (hl1 u hu))).mul (hcpow_cont.comp (by fun_prop)).continuousOn)
  have hB_eq : B (fun s => (deriv riemannZeta s / riemannZeta s) * (y : ℂ) ^ s) =
      B (fun s => reg s + poles s) := by
    have hpt_eq : ∀ s ∈ W, riemannZeta s ≠ 0 →
        (deriv riemannZeta s / riemannZeta s) * (y : ℂ) ^ s = reg s + poles s := by
      intro s hs hsnz
      rw [hld_eq s hs hsnz, add_mul, Finset.sum_mul]
      dsimp only [reg, poles]
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => by ring
    dsimp only [B]
    have hu1 : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
    have hu2 : Set.uIcc y₁ y₂ = Set.Icc y₁ y₂ := Set.uIcc_of_le hy₁₂.le
    congr 1
    · congr 1
      · congr 1
        · refine intervalIntegral.integral_congr fun x hx => ?_
          have hx' : x ∈ Set.Icc a b := hu1 ▸ hx
          exact hpt_eq _ (hRW ⟨by simpa using hx', by simp [hy₁₂.le]⟩) (hbot x hx')
        · refine intervalIntegral.integral_congr fun x hx => ?_
          have hx' : x ∈ Set.Icc a b := hu1 ▸ hx
          exact hpt_eq _ (hRW ⟨by simpa using hx', by simp [hy₁₂.le]⟩) (htop x hx')
      · congr 1
        refine intervalIntegral.integral_congr fun t ht => ?_
        have ht' : t ∈ Set.Icc y₁ y₂ := hu2 ▸ ht
        exact hpt_eq _ (hRW ⟨by simp [hab.le], by simpa using ht'⟩) (hright t ht')
    · congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Set.Icc y₁ y₂ := hu2 ▸ ht
      exact hpt_eq _ (hRW ⟨by simp [hab.le], by simpa using ht'⟩) (hleft t ht')
  change B (fun s => (deriv riemannZeta s / riemannZeta s) * (y : ℂ) ^ s) = _
  rw [hB_eq, hB_add reg poles]
  · rw [hB_zero reg hreg_diff, zero_add]
    rw [hB_sum S (fun ρ s => (mult ρ : ℂ) * ((1 / (s - ρ)) * (y : ℂ) ^ s))
      (fun ρ hρ => (hcont_term ρ hρ).1) (fun ρ hρ => (hcont_term ρ hρ).2.1)
      (fun ρ hρ => (hcont_term ρ hρ).2.2.1) (fun ρ hρ => (hcont_term ρ hρ).2.2.2)]
    simp_rw [hB_smul]
    have hsub : hR.toFinset ⊆ S := by
      intro ρ hρ
      obtain ⟨h1, h2, h3, h4, hρz⟩ := hR.mem_toFinset.mp hρ
      have hρW : ρ ∈ W := hRW ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩
      refine hsupp_fin.mem_toFinset.mpr ?_
      rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply hanaW hρW]
      have hne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
        intro htop_ord
        have := hord_ne_top ⟨ρ, hρW⟩
        rw [(hanaW ρ hρW).meromorphicOrderAt_eq, htop_ord] at this
        exact this rfl
      have hpos : analyticOrderAt riemannZeta ρ ≠ 0 :=
        (hanaW ρ hρW).analyticOrderAt_ne_zero.mpr hρz
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
      have hk0 : k ≠ 0 := fun h => hpos (by rw [← hk, h]; rfl)
      simp [← hk, hk0]
    calc ∑ ρ ∈ S, (mult ρ : ℂ) * B (fun s => (1 / (s - ρ)) * (y : ℂ) ^ s)
        = ∑ ρ ∈ S, if ρ ∈ hR.toFinset then (mult ρ : ℂ) * (2 * (Real.pi : ℂ) * I * (y : ℂ) ^ ρ) else 0 := by
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          rw [hB_pole ρ hρ]; split_ifs <;> ring
      _ = ∑ ρ ∈ hR.toFinset, (mult ρ : ℂ) * (2 * (Real.pi : ℂ) * I * (y : ℂ) ^ ρ) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      _ = 2 * (Real.pi : ℂ) * I * ∑ ρ ∈ hR.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          simp only [OMA.S_mo_515349.multiplicity, mult]; push_cast; ring
  · exact hreg_diff.continuousOn.comp (by fun_prop) (fun u hu => ⟨by simpa using hu, by simp [hy₁₂.le]⟩)
  · exact continuousOn_finset_sum S fun ρ hρ => (hcont_term ρ hρ).1
  · exact hreg_diff.continuousOn.comp (by fun_prop) (fun u hu => ⟨by simpa using hu, by simp [hy₁₂.le]⟩)
  · exact continuousOn_finset_sum S fun ρ hρ => (hcont_term ρ hρ).2.1
  · exact hreg_diff.continuousOn.comp (by fun_prop) (fun u hu => ⟨by simp [hab.le], by simpa using hu⟩)
  · exact continuousOn_finset_sum S fun ρ hρ => (hcont_term ρ hρ).2.2.1
  · exact hreg_diff.continuousOn.comp (by fun_prop) (fun u hu => ⟨by simp [hab.le], by simpa using hu⟩)
  · exact continuousOn_finset_sum S fun ρ hρ => (hcont_term ρ hρ).2.2.2

/-- Upper bound `∑' n, Λ(n) / n^c ≤ K / (c - 1)` uniformly for `c ∈ (1, 2]`. -/
private lemma vonMangoldt_lseries_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ c : ℝ, 1 < c → c ≤ 2 →
      Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) ∧
      (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) ≤ K / (c - 1) := by
  -- Use `riemannZeta₁` on compact `[1, 2]`
  have hne : ∀ c ∈ Set.Icc (1 : ℝ) 2, riemannZeta₁ (c : ℂ) ≠ 0 := by
    intro c hc
    rcases eq_or_lt_of_le hc.1 with rfl | hlt
    · simp [riemannZeta₁_one]
    · have hne1 : (c : ℂ) ≠ 1 := by exact_mod_cast hlt.ne'
      have hz := riemannZeta_eq_inv_sub_mul hne1
      have hznz : riemannZeta (c : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simpa using hc.1)
      intro h0
      rw [h0, mul_zero] at hz
      exact hznz hz
  have hcont : ContinuousOn
      (fun c : ℝ => ‖(-1 : ℂ) + ((c : ℂ) - 1) * (deriv riemannZeta₁ (c : ℂ) / riemannZeta₁ (c : ℂ))‖)
      (Set.Icc (1 : ℝ) 2) := by
    refine ContinuousOn.norm (continuousOn_const.add (ContinuousOn.mul (by fun_prop) ?_))
    refine ContinuousOn.div ?_ ?_ hne
    · exact (differentiable_riemannZeta₁.contDiff.continuous_deriv le_rfl).comp Complex.continuous_ofReal |>.continuousOn
    · exact (differentiable_riemannZeta₁.continuous.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 1, by positivity, fun c hc1 hc2 => ?_⟩
  have hre : 1 < ((c : ℂ)).re := by simpa using hc1
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  have hsummC : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre
  have hsummR : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) := by
    have hnorm := hsummC.norm
    refine hnorm.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
  refine ⟨hsummR, ?_⟩
  have heq_cast : ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c : ℝ) : ℂ) =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold LSeries
    congr 1; ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp [LSeries.term_of_ne_zero hn, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  have htsum_eq : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) =
      ‖deriv riemannZeta (c : ℂ) / riemannZeta (c : ℂ)‖ := by
    have hnn : 0 ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c :=
      tsum_nonneg fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, heq_cast, hL]
    rw [neg_div, norm_neg]
  rw [htsum_eq]
  have hne1 : (c : ℂ) ≠ 1 := by exact_mod_cast hc1.ne'
  have hsub_ne : (c : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hne1
  have hzeta_rel : ((c : ℂ) - 1) * (deriv riemannZeta (c : ℂ) / riemannZeta (c : ℂ)) =
      (-1 : ℂ) + ((c : ℂ) - 1) * (deriv riemannZeta₁ (c : ℂ) / riemannZeta₁ (c : ℂ)) := by
    have h1 := riemannZeta_eq_inv_sub_mul hne1
    have h2 := deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hne1
    have h3 : riemannZeta₁ (c : ℂ) ≠ 0 := hne c ⟨hc1.le, hc2⟩
    rw [h1, h2]
    field_simp
  have hboundM : ‖((c : ℂ) - 1) * (deriv riemannZeta (c : ℂ) / riemannZeta (c : ℂ))‖ ≤ max M 1 := by
    rw [hzeta_rel]
    have := hM c ⟨hc1.le, hc2⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  rw [norm_mul] at hboundM
  have hnorm_sub : ‖(c : ℂ) - 1‖ = c - 1 := by
    rw [show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hc1)]
  rw [hnorm_sub] at hboundM
  exact (le_div_iff₀ (sub_pos.mpr hc1)).mpr (by linarith)

/-- Integral of `r ^ (I * t)` for positive real `r ≠ 1` has norm at most `2 / |log r|`. -/
private lemma norm_integral_rpow_I_mul_le {r a b : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    ‖∫ t in a..b, (r : ℂ) ^ ((t : ℂ) * I)‖ ≤ 2 / |Real.log r| := by
  have hlog_ne : Real.log r ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr hr1
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcoeff_ne : ((Real.log r : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hlog_ne) I_ne_zero
  let F : ℝ → ℂ := fun t => Complex.exp (((Real.log r : ℂ) * I) * (t : ℂ)) / ((Real.log r : ℂ) * I)
  have hfun : ∀ t : ℝ, (r : ℂ) ^ ((t : ℂ) * I) = Complex.exp (((Real.log r : ℂ) * I) * (t : ℂ)) := by
    intro t
    rw [Complex.cpow_def_of_ne_zero hrC, Complex.ofReal_log hr.le]
    congr 1; ring
  have hderiv : ∀ t : ℝ, HasDerivAt F ((r : ℂ) ^ ((t : ℂ) * I)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => ((Real.log r : ℂ) * I) * (u : ℂ)) ((Real.log r : ℂ) * I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((Real.log r : ℂ) * I)
    have h2 := (h1.cexp).div_const ((Real.log r : ℂ) * I)
    rw [hfun t]
    exact h2.congr_deriv (mul_div_cancel_right₀ _ hcoeff_ne)
  have hcont : Continuous (fun t : ℝ => (r : ℂ) ^ ((t : ℂ) * I)) := by
    simp_rw [hfun]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable _ _)]
  simp only [F, ← sub_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
  gcongr
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (((Real.log r : ℂ) * I) * (t : ℂ))‖ = 1 := by
    intro t
    rw [Complex.norm_exp]
    have : (((Real.log r : ℂ) * I) * (t : ℂ)).re = 0 := by simp
    rw [this, Real.exp_zero]
  calc ‖Complex.exp (((Real.log r : ℂ) * I) * (b : ℂ)) -
        Complex.exp (((Real.log r : ℂ) * I) * (a : ℂ))‖
      ≤ ‖Complex.exp (((Real.log r : ℂ) * I) * (b : ℂ))‖ +
        ‖Complex.exp (((Real.log r : ℂ) * I) * (a : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by rw [hnorm_exp b, hnorm_exp a]; norm_num

/-- Elementary logarithm lower bound: for `u, v > 0`, `|u - v| / max u v ≤ |log (u / v)|`. -/
private lemma abs_sub_div_max_le_abs_log_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |u - v| / max u v ≤ |Real.log (u / v)| := by
  rcases le_total v u with hvu | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu), max_eq_left hvu,
      abs_of_nonneg (Real.log_nonneg ((one_le_div hv).mpr hvu))]
    have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at h
    rw [Real.log_div hu.ne' hv.ne']
    have h1 : (u - v) / u = 1 - v / u := by field_simp
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, max_eq_right huv]
    have hlog_neg : Real.log (u / v) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hv).mpr huv)
    rw [abs_of_nonpos hlog_neg]
    have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
    have h1 : (v - u) / v = 1 - u / v := by field_simp
    linarith

/-- Elementary bound `p * log (p / q) ≥ p - q` for `0 < q < p`. -/
private lemma sub_le_mul_log_div {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    p - q ≤ p * Real.log (p / q) := by
  have hp : 0 < p := hq.trans hqp
  have h := abs_sub_div_max_le_abs_log_div hp hq
  rw [abs_of_pos (sub_pos.mpr hqp), max_eq_left hqp.le,
    abs_of_pos (Real.log_pos ((one_lt_div hq).mpr hqp))] at h
  exact (div_le_iff₀ hp).mp h |>.trans_eq (mul_comm _ _)

/-- Right vertical edge bound on `Re(s) = c = 1 + 1 / log (3 * y)` using `H1`. -/
private lemma right_edge_bound {B K : ℝ} (hB : 0 < B) (hK : 0 < K)
    (hK_bound : ∀ c : ℝ, 1 < c → c ≤ 2 →
      Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) ∧
      (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) ≤ K / (c - 1))
    {y T₁ T₂ : ℝ} (hy : 1 < y) (hy_not_int : ∀ n : ℕ, y ≠ (n : ℝ)) (hT₁₂ : T₁ ≤ T₂)
    {m : ℕ} (hm_pp : IsPrimePow m) (hm_le : (m : ℝ) ≤ 2 * y)
    (hm_sum : ∑ n ∈ (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun n => n ≠ m),
      ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)| ≤
        B * (Real.log (3 * y) * Real.log (Real.log (3 * y)))) :
    let c : ℝ := 1 + 1 / Real.log (3 * y)
    ‖∫ t in T₁..T₂, (deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
        riemannZeta ((c : ℂ) + (t : ℂ) * I)) * (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (2 * Real.exp 1 * K / Real.log 2) * (y * Real.log (3 * y)) +
        16 * B * (y * Real.log (3 * y) * Real.log (Real.log (3 * y))) +
        16 * y * Real.log (m : ℝ) / |y - (m : ℝ)| := by
  intro c
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hlog3 : 1 < Real.log (3 * y) := by
    have h3 : Real.exp 1 < 3 * y := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h3
  have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one (zero_lt_one.trans hlog3)]
  have hc2 : c ≤ 2 := by
    dsimp only [c]
    have : 1 / Real.log (3 * y) ≤ 1 := by rw [div_le_one (zero_lt_one.trans hlog3)]; exact hlog3.le
    linarith
  have hsub_c : c - 1 = 1 / Real.log (3 * y) := by dsimp only [c]; ring
  have hyc : y ^ c ≤ Real.exp 1 * y := by
    have h1 : y ^ c = y * y ^ (1 / Real.log (3 * y)) := by
      dsimp only [c]
      rw [Real.rpow_add hy0, Real.rpow_one]
    rw [h1, mul_comm (Real.exp 1) y]
    gcongr
    rw [Real.rpow_def_of_pos hy0]
    refine Real.exp_le_exp.mpr ?_
    have hle : Real.log y ≤ Real.log (3 * y) := Real.log_le_log hy0 (by linarith)
    rw [mul_one_div, div_le_one (zero_lt_one.trans hlog3)]
    exact hle
  obtain ⟨hsumm, hsum_le⟩ := hK_bound c hc1 hc2
  -- Expand zeta'/zeta as -sum Λ(n) / n^(c + it) and swap integral and tsum
  let F : ℕ → C(ℝ, ℂ) := fun n =>
    ⟨fun t => if n = 0 then 0 else -((ArithmeticFunction.vonMangoldt n : ℂ) * ((y / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)),
      by
        by_cases hn : n = 0
        · simp [hn]; exact continuous_const
        · simp only [hn, ↓reduceIte]
          have hpos : (0 : ℝ) < y / n := div_pos hy0 (by positivity)
          have heq : (fun t : ℝ => ((y / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) =
              fun t : ℝ => Complex.exp ((Real.log (y / n) : ℂ) * ((c : ℂ) + (t : ℂ) * I)) := by
            ext t
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), Complex.ofReal_log hpos.le]
          refine (continuous_const.mul ?_).neg
          rw [heq]; fun_prop⟩
  have hF_norm : ∀ n : ℕ, ∀ t : ℝ, ‖F n t‖ ≤ y ^ c * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) := by
    intro n t
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, ContinuousMap.coe_mk, hn, ↓reduceIte, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hpos : (0 : ℝ) < y / n := div_pos hy0 (by positivity)
      have hnc : ‖((y / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ = (y / (n : ℝ)) ^ c := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        simp
      rw [hnc, Real.div_rpow hy0.le (Nat.cast_nonneg n)]
      exact le_of_eq (by ring)
  have hF_sum : Summable (fun n : ℕ => ‖(F n).restrict (⟨Set.uIcc T₁ T₂, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hsumm.mul_left (y ^ c))
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    exact hF_norm n t.1
  have hintegrand : ∀ t : ℝ,
      (deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) / riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) = ∑' n : ℕ, F n t := by
    intro t
    have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simpa using hc1
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    have hneg : deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) / riemannZeta ((c : ℂ) + (t : ℂ) * I) =
        -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + (t : ℂ) * I) := by
      rw [hL]; ring
    rw [hneg, neg_mul, LSeries, ← tsum_mul_right, ← tsum_neg]
    congr 1; ext n
    by_cases hn : n = 0
    · simp [F, hn, LSeries.term]
    · simp only [F, ContinuousMap.coe_mk, hn, ↓reduceIte, LSeries.term_of_ne_zero hn, neg_mul]
      congr 1
      have hn_pos : (0 : ℝ) < n := by positivity
      have hpos : (0 : ℝ) < y / n := div_pos hy0 hn_pos
      have hcpow : ((y / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
          (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) := by
        have hlogn : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'),
          Complex.cpow_def_of_ne_zero (by exact_mod_cast hy0.ne'),
          Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
          ← Complex.ofReal_log hpos.le, ← Complex.ofReal_log hy0.le, hlogn,
          Real.log_div hy0.ne' hn_pos.ne', ← Complex.exp_sub]
        congr 1; push_cast; ring
      rw [hcpow]; ring
  simp_rw [hintegrand]
  rw [← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hF_sum]
  -- Bound each term ‖∫ F n‖
  have hterm_bound : ∀ n : ℕ, ‖∫ t in T₁..T₂, F n t‖ ≤
      if n = 0 then 0 else ArithmeticFunction.vonMangoldt n * (y / (n : ℝ)) ^ c * (2 / |Real.log (y / (n : ℝ))|) := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, ContinuousMap.coe_mk, hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < n := by positivity
      have hpos : (0 : ℝ) < y / n := div_pos hy0 hn_pos
      have hne1 : y / (n : ℝ) ≠ 1 := by
        intro h1; exact hy_not_int n ((div_eq_one_iff_eq hn_pos.ne').mp h1)
      have hfac : ∀ t : ℝ,
          -((ArithmeticFunction.vonMangoldt n : ℂ) * ((y / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) =
          (-((ArithmeticFunction.vonMangoldt n : ℂ) * ((y / (n : ℝ) : ℝ) : ℂ) ^ (c : ℂ))) *
            ((y / (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) := by
        intro t
        rw [Complex.cpow_add _ _ (by exact_mod_cast hpos.ne')]
        ring
      simp_rw [hfac]
      rw [intervalIntegral.integral_const_mul, norm_mul, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (norm_integral_rpow_I_mul_le hpos hne1) (by positivity)
  -- Define a clean dominating sequence g(n) split at y/2 < n < 2y
  let g : ℕ → ℝ := fun n =>
    if n = 0 then 0
    else if y / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * y then
      16 * y * (ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)|)
    else
      (2 * y ^ c / Real.log 2) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c)
  have hterm_le_g : ∀ n : ℕ, ‖∫ t in T₁..T₂, F n t‖ ≤ g n := by
    intro n
    refine (hterm_bound n).trans ?_
    dsimp only [g]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < n := by positivity
      split_ifs with hmid
      · -- y/2 < n < 2y: (y/n)^c <= 2^2 = 4, and |log(y/n)| >= |y - n| / (2*y)
        have hyn_le : (y / (n : ℝ)) ^ c ≤ 4 := by
          have h1 : y / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by linarith [hmid.1])
          calc (y / (n : ℝ)) ^ c ≤ 2 ^ c := Real.rpow_le_rpow (by positivity) h1 (by linarith)
            _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
            _ = 4 := by norm_num
        have hlog_ge : |y - (n : ℝ)| / (2 * y) ≤ |Real.log (y / (n : ℝ))| := by
          have h1 := abs_sub_div_max_le_abs_log_div hy0 hn_pos
          have hmax : max y (n : ℝ) ≤ 2 * y := max_le (by linarith) hmid.2.le
          exact le_trans (div_le_div_of_nonneg_left (abs_nonneg _) (lt_of_lt_of_le hy0 (le_max_left _ _)) hmax) h1
        have hne_yn : |y - (n : ℝ)| > 0 := abs_pos.mpr (sub_ne_zero.mpr (hy_not_int n))
        have hdiv_le : 2 / |Real.log (y / (n : ℝ))| ≤ 4 * y / |y - (n : ℝ)| := by
          have hpos_l : 0 < |y - (n : ℝ)| / (2 * y) := by positivity
          rw [div_le_div_iff₀ (hpos_l.trans_le hlog_ge) hne_yn]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * y)).mp hlog_ge
          linarith
        calc ArithmeticFunction.vonMangoldt n * (y / (n : ℝ)) ^ c * (2 / |Real.log (y / (n : ℝ))|)
            ≤ ArithmeticFunction.vonMangoldt n * 4 * (4 * y / |y - (n : ℝ)|) := by gcongr
          _ = 16 * y * (ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)|) := by ring
      · -- n <= y/2 or n >= 2y: |log(y/n)| >= log 2
        have hlog2 : Real.log 2 ≤ |Real.log (y / (n : ℝ))| := by
          push_neg at hmid
          by_cases hle : (n : ℝ) ≤ y / 2
          · have h2 : 2 ≤ y / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
            exact (Real.log_le_log (by norm_num) h2).trans (le_abs_self _)
          · have hge : 2 * y ≤ (n : ℝ) := hmid (lt_of_not_ge hle)
            have h2 : 2 ≤ (n : ℝ) / y := (le_div_iff₀ hy0).mpr (by linarith)
            have hneg : Real.log (y / (n : ℝ)) = -Real.log ((n : ℝ) / y) := by
              rw [← Real.log_inv, inv_div]
            rw [hneg, abs_neg]
            exact (Real.log_le_log (by norm_num) h2).trans (le_abs_self _)
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [Real.div_rpow hy0.le hn_pos.le]
        have hinv : 2 / |Real.log (y / (n : ℝ))| ≤ 2 / Real.log 2 :=
          div_le_div_of_nonneg_left (by norm_num) hlog2_pos hlog2
        calc ArithmeticFunction.vonMangoldt n * (y ^ c / (n : ℝ) ^ c) * (2 / |Real.log (y / (n : ℝ))|)
            ≤ ArithmeticFunction.vonMangoldt n * (y ^ c / (n : ℝ) ^ c) * (2 / Real.log 2) := by gcongr
          _ = (2 * y ^ c / Real.log 2) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) := by ring
  -- Bound g by outer + mid (both summable), giving Summable g cleanly
  let outer : ℕ → ℝ := fun n => (2 * y ^ c / Real.log 2) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c)
  let mid : ℕ → ℝ := fun n =>
    if n ∈ Finset.Icc 1 ⌊2 * y⌋₊ then 16 * y * (ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)|) else 0
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := by
    intro n
    dsimp only [g]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _))
    · exact mul_nonneg (div_nonneg (by positivity) (Real.log_pos (by norm_num)).le)
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
  have hg_le_sum : ∀ n : ℕ, g n ≤ outer n + mid n := by
    intro n
    dsimp only [g, outer, mid]
    have houter_nn : 0 ≤ (2 * y ^ c / Real.log 2) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) :=
      mul_nonneg (div_nonneg (by positivity) (Real.log_pos (by norm_num)).le)
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
    have hmid_nn : 0 ≤ (if n ∈ Finset.Icc 1 ⌊2 * y⌋₊ then
        16 * y * (ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)|) else 0) := by
      split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _))
      · exact le_rfl
    by_cases h0 : n = 0
    · rw [if_pos h0]; linarith only [houter_nn, hmid_nn]
    · rw [if_neg h0]
      by_cases hmid : y / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * y
      · rw [if_pos hmid]
        have hmem : n ∈ Finset.Icc 1 ⌊2 * y⌋₊ :=
          Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0, (Nat.le_floor_iff (by positivity)).mpr hmid.2.le⟩
        rw [if_pos hmem]
        linarith only [houter_nn]
      · rw [if_neg hmid]
        linarith only [hmid_nn]
  have hmid_summ : Summable mid := summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊2 * y⌋₊) (fun n hn => by dsimp only [mid]; rw [if_neg hn])
  have houter_summ : Summable outer := hsumm.mul_left _
  have hg_summ : Summable g := (houter_summ.add hmid_summ).of_nonneg_of_le hg_nn hg_le_sum
  have hnorm_tsum : ‖∑' n : ℕ, ∫ t in T₁..T₂, F n t‖ ≤ ∑' n : ℕ, g n := by
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · exact hg_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le_g
    · exact Summable.tsum_le_tsum hterm_le_g (hg_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le_g) hg_summ
  refine hnorm_tsum.trans ?_
  calc ∑' n : ℕ, g n
      ≤ ∑' n : ℕ, (outer n + mid n) := Summable.tsum_le_tsum hg_le_sum hg_summ (houter_summ.add hmid_summ)
    _ = (∑' n : ℕ, outer n) + (∑' n : ℕ, mid n) := houter_summ.tsum_add hmid_summ
    _ ≤ (2 * Real.exp 1 * K / Real.log 2) * (y * Real.log (3 * y)) +
        (16 * B * (y * Real.log (3 * y) * Real.log (Real.log (3 * y))) +
          16 * y * Real.log (m : ℝ) / |y - (m : ℝ)|) := by
        apply add_le_add
        · dsimp only [outer]
          rw [tsum_mul_left]
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h1 : (2 * y ^ c / Real.log 2) * (∑' n, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) ≤
              (2 * (Real.exp 1 * y) / Real.log 2) * (K / (c - 1)) := by
            gcongr
          rw [hsub_c, div_div_eq_mul_div, div_one] at h1
          exact h1.trans_eq (by ring)
        · rw [tsum_eq_sum (s := Finset.Icc 1 ⌊2 * y⌋₊) (fun n hn => by dsimp only [mid]; rw [if_neg hn])]
          have hmid_eq : ∑ n ∈ Finset.Icc 1 ⌊2 * y⌋₊, mid n =
              16 * y * ∑ n ∈ Finset.Icc 1 ⌊2 * y⌋₊, ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => by dsimp only [mid]; rw [if_pos hn]
          rw [hmid_eq]
          have hm_mem : m ∈ Finset.Icc 1 ⌊2 * y⌋₊ :=
            Finset.mem_Icc.mpr ⟨hm_pp.pos, (Nat.le_floor_iff (by positivity)).mpr hm_le⟩
          have hsplit_m : ∑ n ∈ Finset.Icc 1 ⌊2 * y⌋₊, ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)| =
              (∑ n ∈ (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun n => n ≠ m),
                ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)|) +
              ArithmeticFunction.vonMangoldt m / |y - (m : ℝ)| := by
            have := Finset.add_sum_erase (Finset.Icc 1 ⌊2 * y⌋₊)
              (fun n => ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)|) hm_mem
            rw [← Finset.filter_ne'] at this
            linarith
          rw [hsplit_m, mul_add]
          apply add_le_add
          · calc 16 * y * ∑ n ∈ (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun n => n ≠ m),
                  ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)|
                ≤ 16 * y * (B * (Real.log (3 * y) * Real.log (Real.log (3 * y)))) :=
                  mul_le_mul_of_nonneg_left hm_sum (by positivity)
              _ = 16 * B * (y * Real.log (3 * y) * Real.log (Real.log (3 * y))) := by ring
          · have hvm : ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log
            calc 16 * y * (ArithmeticFunction.vonMangoldt m / |y - (m : ℝ)|)
                ≤ 16 * y * (Real.log (m : ℝ) / |y - (m : ℝ)|) := by gcongr
              _ = 16 * y * Real.log (m : ℝ) / |y - (m : ℝ)| := by ring
    _ = (2 * Real.exp 1 * K / Real.log 2) * (y * Real.log (3 * y)) +
        16 * B * (y * Real.log (3 * y) * Real.log (Real.log (3 * y))) +
        16 * y * Real.log (m : ℝ) / |y - (m : ℝ)| := by ring

/-- Left vertical edge bound on `Re(s) = 1 - c = -1 / log (3 * y)` using `H2`'s functional equation bound. -/
private lemma left_edge_bound {C₂ K : ℝ} (hC₂ : 0 < C₂) (hK : 0 < K)
    (hK_bound : ∀ c : ℝ, 1 < c → c ≤ 2 →
      Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) ∧
      (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) ≤ K / (c - 1))
    (hfunc : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 0 → 2 ≤ s.im →
      ‖deriv riemannZeta s / riemannZeta s + deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
        (Real.log (s.im / (2 * Real.pi)) : ℂ)‖ ≤ C₂ / s.im)
    {y T₁ T₂ : ℝ} (hy : 1 < y) (hT₁ : 2 < T₁) (hT₁_le : T₁ < 3) (hT₁₂ : T₁ < T₂) (hT₂ : 4 ≤ T₂) :
    let c : ℝ := 1 + 1 / Real.log (3 * y)
    ‖∫ t in T₁..T₂, (deriv riemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) /
        riemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) * (y : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (2 * K / Real.log 2) * Real.log (3 * y) +
        (3 * Real.log T₂ + 4) / Real.log y + C₂ * Real.log T₂ := by
  intro c
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy
  have hlog3 : 1 < Real.log (3 * y) := by
    have h3 : Real.exp 1 < 3 * y := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h3
  have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one (zero_lt_one.trans hlog3)]
  have hc2 : c ≤ 2 := by
    dsimp only [c]
    have : 1 / Real.log (3 * y) ≤ 1 := by rw [div_le_one (zero_lt_one.trans hlog3)]; exact hlog3.le
    linarith
  have hsub_c : c - 1 = 1 / Real.log (3 * y) := by dsimp only [c]; ring
  have h1c_le0 : 1 - c ≤ 0 := by linarith
  have h1c_ge : -1 ≤ 1 - c := by linarith
  have hy1c_le1 : y ^ (1 - c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy.le h1c_le0
  obtain ⟨hsumm, hsum_le⟩ := hK_bound c hc1 hc2
  -- Decompose ζ'/ζ(1 - c + it) = -ζ'/ζ(c - it) - log(t/(2π)) + R(t)
  let sL : ℝ → ℂ := fun t => ((1 - c : ℝ) : ℂ) + (t : ℂ) * I
  let f1 : ℝ → ℂ := fun t => -(deriv riemannZeta (1 - sL t) / riemannZeta (1 - sL t)) * (y : ℂ) ^ sL t
  let f2 : ℝ → ℂ := fun t => -((Real.log (t / (2 * Real.pi)) : ℂ)) * (y : ℂ) ^ sL t
  let f3 : ℝ → ℂ := fun t =>
    (deriv riemannZeta (sL t) / riemannZeta (sL t) +
      deriv riemannZeta (1 - sL t) / riemannZeta (1 - sL t) +
      (Real.log (t / (2 * Real.pi)) : ℂ)) * (y : ℂ) ^ sL t
  have hdecomp : ∀ t : ℝ,
      (deriv riemannZeta (sL t) / riemannZeta (sL t)) * (y : ℂ) ^ sL t = f1 t + f2 t + f3 t := by
    intro t; dsimp only [f1, f2, f3]; ring
  have hsL_cpow_cont : Continuous (fun t : ℝ => (y : ℂ) ^ sL t) := by
    have heq : (fun t : ℝ => (y : ℂ) ^ sL t) = fun t => Complex.exp ((Real.log y : ℂ) * sL t) := by
      ext t; rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy0.ne'), Complex.ofReal_log hy0.le]
    rw [heq]; fun_prop
  have hsL_ne0 : ∀ t ∈ Set.Icc T₁ T₂, riemannZeta (sL t) ≠ 0 := by
    intro t ht hz
    -- By functional equation, ζ(1-s) ≠ 0 and Γ(1-s) ≠ 0 and cos(π(1-s)/2) ≠ 0 for Re(1-s) > 1, Im(s) > 0
    have h1s_re : 1 < (1 - sL t).re := by simp [sL]; linarith
    have h1s_ne1 : 1 - sL t ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp [sL] at this; linarith [ht.1]
    have h1s_ne_neg : ∀ n : ℕ, 1 - sL t ≠ -(n : ℂ) := by
      intro n h; have := congrArg Complex.re h; simp [sL] at this; linarith
    have hfe := riemannZeta_one_sub h1s_ne_neg h1s_ne1
    rw [sub_sub_cancel] at hfe
    rw [hz] at hfe
    have hnz1 : riemannZeta (1 - sL t) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1s_re.le
    have hnz2 : Complex.Gamma (1 - sL t) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hnz3 : Complex.cos (Real.pi * (1 - sL t) / 2) ≠ 0 := by
      intro hcos
      rw [Complex.cos_eq_zero_iff] at hcos
      obtain ⟨k, hk⟩ := hcos
      have him := congrArg Complex.im hk
      simp [sL] at him
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have htpos : 0 < t := by linarith [ht.1]
      nlinarith
    have hnz4 : (2 * (Real.pi : ℂ)) ^ (-(1 - sL t)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (mul_pos (by norm_num) Real.pi_pos).ne')]
      exact Complex.exp_ne_zero _
    have hprod_ne : (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - sL t)) *
        Complex.Gamma (1 - sL t) * Complex.cos ((Real.pi : ℂ) * (1 - sL t) / 2) *
        riemannZeta (1 - sL t) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hnz4) hnz2) hnz3) hnz1
    exact hprod_ne hfe.symm
  have hf1_cont : ContinuousOn f1 (Set.Icc T₁ T₂) := by
    refine (ContinuousOn.neg (ContinuousOn.div ?_ ?_ ?_)).mul hsL_cpow_cont.continuousOn
    · refine ContinuousOn.comp (t := {s : ℂ | s ≠ 1}) (fun s hs => (analyticOn_riemannZeta s hs).deriv.continuousAt.continuousWithinAt)
        (by fun_prop) (fun t ht h1 => ?_)
      have := congrArg Complex.im h1; simp [sL] at this; linarith [ht.1]
    · refine ContinuousOn.comp (t := {s : ℂ | s ≠ 1}) (fun s hs => (analyticOn_riemannZeta s hs).continuousAt.continuousWithinAt)
        (by fun_prop) (fun t ht h1 => ?_)
      have := congrArg Complex.im h1; simp [sL] at this; linarith [ht.1]
    · intro t _
      exact riemannZeta_ne_zero_of_one_le_re (by simp [sL]; linarith)
  have hf2_cont : ContinuousOn f2 (Set.Icc T₁ T₂) := by
    refine (ContinuousOn.neg ?_).mul hsL_cpow_cont.continuousOn
    refine Continuous.comp_continuousOn Complex.continuous_ofReal ?_
    refine ContinuousOn.log (by fun_prop) (fun t ht => ?_)
    exact (div_pos (by linarith [ht.1]) (by positivity)).ne'
  have hf3_cont : ContinuousOn f3 (Set.Icc T₁ T₂) := by
    have hmain_cont : ContinuousOn (fun t : ℝ => deriv riemannZeta (sL t) / riemannZeta (sL t)) (Set.Icc T₁ T₂) := by
      refine ContinuousOn.div ?_ ?_ hsL_ne0
      · refine ContinuousOn.comp (t := {s : ℂ | s ≠ 1}) (fun s hs => (analyticOn_riemannZeta s hs).deriv.continuousAt.continuousWithinAt)
          (by fun_prop) (fun t ht h1 => ?_)
        have := congrArg Complex.im h1; simp [sL] at this; linarith [ht.1]
      · refine ContinuousOn.comp (t := {s : ℂ | s ≠ 1}) (fun s hs => (analyticOn_riemannZeta s hs).continuousAt.continuousWithinAt)
          (by fun_prop) (fun t ht h1 => ?_)
        have := congrArg Complex.im h1; simp [sL] at this; linarith [ht.1]
    have h1s_cont : ContinuousOn (fun t : ℝ => deriv riemannZeta (1 - sL t) / riemannZeta (1 - sL t)) (Set.Icc T₁ T₂) := by
      refine ContinuousOn.div ?_ ?_ (fun t _ => riemannZeta_ne_zero_of_one_le_re (by simp [sL]; linarith))
      · refine ContinuousOn.comp (t := {s : ℂ | s ≠ 1}) (fun s hs => (analyticOn_riemannZeta s hs).deriv.continuousAt.continuousWithinAt)
          (by fun_prop) (fun t ht h1 => ?_)
        have := congrArg Complex.im h1; simp [sL] at this; linarith [ht.1]
      · refine ContinuousOn.comp (t := {s : ℂ | s ≠ 1}) (fun s hs => (analyticOn_riemannZeta s hs).continuousAt.continuousWithinAt)
          (by fun_prop) (fun t ht h1 => ?_)
        have := congrArg Complex.im h1; simp [sL] at this; linarith [ht.1]
    have hlog_cont : ContinuousOn (fun t : ℝ => (Real.log (t / (2 * Real.pi)) : ℂ)) (Set.Icc T₁ T₂) :=
      Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.log (by fun_prop) (fun t ht => (div_pos (by linarith [ht.1]) (by positivity)).ne'))
    exact ((hmain_cont.add h1s_cont).add hlog_cont).mul hsL_cpow_cont.continuousOn
  have hint_eq : (∫ t in T₁..T₂, (deriv riemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) /
      riemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) * (y : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) =
      ∫ t in T₁..T₂, ((f1 t + f2 t) + f3 t) := intervalIntegral.integral_congr fun t _ => hdecomp t
  rw [hint_eq]
  have hf1_int : IntervalIntegrable f1 volume T₁ T₂ := hf1_cont.intervalIntegrable_of_Icc hT₁₂.le
  have hf2_int : IntervalIntegrable f2 volume T₁ T₂ := hf2_cont.intervalIntegrable_of_Icc hT₁₂.le
  have hf3_int : IntervalIntegrable f3 volume T₁ T₂ := hf3_cont.intervalIntegrable_of_Icc hT₁₂.le
  rw [intervalIntegral.integral_add (hf1_int.add hf2_int) hf3_int,
    intervalIntegral.integral_add hf1_int hf2_int]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · -- Term 1: f1(t) = (∑ Λ(n) n^(-(c - it))) * y^(1 - c + it) = ∑ Λ(n) y^(1-c) n^(-c) (ny)^(it)
    let G : ℕ → C(ℝ, ℂ) := fun n =>
      ⟨fun t => if n = 0 then 0 else
        ((ArithmeticFunction.vonMangoldt n * y ^ (1 - c) / (n : ℝ) ^ c : ℝ) : ℂ) *
          (((n : ℝ) * y : ℝ) : ℂ) ^ ((t : ℂ) * I),
        by
          by_cases hn : n = 0
          · simp [hn]; exact continuous_const
          · simp only [hn, ↓reduceIte]
            have hny : (0 : ℝ) < (n : ℝ) * y := mul_pos (by positivity) hy0
            have heq : (fun t : ℝ => (((n : ℝ) * y : ℝ) : ℂ) ^ ((t : ℂ) * I)) =
                fun t : ℝ => Complex.exp ((Real.log ((n : ℝ) * y) : ℂ) * ((t : ℂ) * I)) := by
              ext t
              rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hny.ne'), Complex.ofReal_log hny.le]
            refine continuous_const.mul ?_
            rw [heq]; fun_prop⟩
    have hG_norm : ∀ n : ℕ, ∀ t : ℝ, ‖G n t‖ ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c := by
      intro n t
      by_cases hn : n = 0
      · simp [G, hn]
      · simp only [G, ContinuousMap.coe_mk, hn, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hny : (0 : ℝ) < (n : ℝ) * y := mul_pos (by positivity) hy0
        have hpow1 : ‖(((n : ℝ) * y : ℝ) : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hny]; simp
        rw [hpow1, mul_one, abs_of_nonneg (div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) (by positivity))]
        have : ArithmeticFunction.vonMangoldt n * y ^ (1 - c) / (n : ℝ) ^ c ≤
            ArithmeticFunction.vonMangoldt n * 1 / (n : ℝ) ^ c := by
          gcongr
        simpa using this
    have hG_sum : Summable (fun n : ℕ => ‖(G n).restrict (⟨Set.uIcc T₁ T₂, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsumm
      rw [ContinuousMap.norm_le _ (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
      intro t; exact hG_norm n t.1
    have hf1_eq : ∀ t : ℝ, f1 t = ∑' n : ℕ, G n t := by
      intro t
      have h1s : 1 - sL t = (c : ℂ) - (t : ℂ) * I := by simp [sL]; ring
      have hre : 1 < (1 - sL t).re := by rw [h1s]; simpa using hc1
      have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
      have hneg : -(deriv riemannZeta (1 - sL t) / riemannZeta (1 - sL t)) =
          LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (1 - sL t) := by
        rw [hL]; ring
      dsimp only [f1]
      rw [hneg, LSeries, ← tsum_mul_right]
      congr 1; ext n
      by_cases hn : n = 0
      · simp [G, hn, LSeries.term]
      · simp only [G, ContinuousMap.coe_mk, hn, ↓reduceIte, LSeries.term_of_ne_zero hn]
        have hn_pos : (0 : ℝ) < n := by positivity
        have hny : (0 : ℝ) < (n : ℝ) * y := mul_pos hn_pos hy0
        rw [h1s]
        have hcp1 : (n : ℂ) ^ ((c : ℂ) - (t : ℂ) * I) =
            (((n : ℝ) ^ c : ℝ) : ℂ) * ((n : ℝ) : ℂ) ^ (-((t : ℂ) * I)) := by
          rw [← Complex.ofReal_natCast, sub_eq_add_neg,
            Complex.cpow_add _ _ (by exact_mod_cast hn_pos.ne'), Complex.ofReal_cpow hn_pos.le]
        have hcp2 : (y : ℂ) ^ sL t = ((y ^ (1 - c) : ℝ) : ℂ) * (y : ℂ) ^ ((t : ℂ) * I) := by
          dsimp only [sL]
          rw [Complex.cpow_add _ _ (by exact_mod_cast hy0.ne'), Complex.ofReal_cpow hy0.le]
        have hcp3 : (((n : ℝ) * y : ℝ) : ℂ) ^ ((t : ℂ) * I) =
            (y : ℂ) ^ ((t : ℂ) * I) / ((n : ℝ) : ℂ) ^ (-((t : ℂ) * I)) := by
          rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hny.ne'),
            Complex.cpow_def_of_ne_zero (by exact_mod_cast hy0.ne'),
            Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
            ← Complex.ofReal_log hny.le, ← Complex.ofReal_log hy0.le, ← Complex.ofReal_log hn_pos.le,
            Real.log_mul hn_pos.ne' hy0.ne', ← Complex.exp_sub]
          congr 1; push_cast; ring
        rw [hcp1, hcp2, hcp3]
        push_cast; ring
    simp_rw [hf1_eq]
    rw [← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hG_sum]
    have hterm_le : ∀ n : ℕ, ‖∫ t in T₁..T₂, G n t‖ ≤
        (2 / Real.log 2) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [G]
      · rcases eq_or_ne n 1 with rfl | hn1
        · simp [G]
        · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
          have hny_ge2 : 2 ≤ (n : ℝ) * y := by nlinarith
          have hny_pos : (0 : ℝ) < (n : ℝ) * y := by linarith
          have hny_ne1 : (n : ℝ) * y ≠ 1 := by linarith
          simp only [G, ContinuousMap.coe_mk, hn, ↓reduceIte]
          rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) (by positivity))]
          have hlog_ge : Real.log 2 ≤ |Real.log ((n : ℝ) * y)| :=
            (Real.log_le_log (by norm_num) hny_ge2).trans (le_abs_self _)
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hint := (norm_integral_rpow_I_mul_le (a := T₁) (b := T₂) hny_pos hny_ne1).trans
            (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hlog2_pos hlog_ge)
          have hcoeff : ArithmeticFunction.vonMangoldt n * y ^ (1 - c) / (n : ℝ) ^ c ≤
              ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c := by
            have : ArithmeticFunction.vonMangoldt n * y ^ (1 - c) / (n : ℝ) ^ c ≤
                ArithmeticFunction.vonMangoldt n * 1 / (n : ℝ) ^ c := by
              gcongr
            simpa using this
          calc (ArithmeticFunction.vonMangoldt n * y ^ (1 - c) / (n : ℝ) ^ c) *
                ‖∫ t in T₁..T₂, (((n : ℝ) * y : ℝ) : ℂ) ^ ((t : ℂ) * I)‖
              ≤ (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) * (2 / Real.log 2) :=
                mul_le_mul hcoeff hint (norm_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
            _ = (2 / Real.log 2) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) := by ring
    have hdom_summ : Summable (fun n : ℕ => (2 / Real.log 2) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c)) :=
      hsumm.mul_left _
    refine (norm_tsum_le_tsum_norm (hdom_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le)).trans ?_
    refine (Summable.tsum_le_tsum hterm_le (hdom_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le) hdom_summ).trans ?_
    rw [tsum_mul_left]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left hsum_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlog2_pos.le)
    rw [hsub_c, div_div_eq_mul_div, div_one] at h1
    exact h1.trans_eq (by ring)
  · -- Term 2: integration by parts on -∫ log(t/(2π)) * y^(1 - c + it) dt
    have hfac2 : ∀ t : ℝ, f2 t =
        (-((y ^ (1 - c) : ℝ) : ℂ)) * ((Real.log (t / (2 * Real.pi)) : ℂ) * (y : ℂ) ^ ((t : ℂ) * I)) := by
      intro t
      dsimp only [f2, sL]
      rw [Complex.cpow_add _ _ (by exact_mod_cast hy0.ne'), Complex.ofReal_cpow hy0.le]
      ring
    simp_rw [hfac2]
    rw [intervalIntegral.integral_const_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
    have hcoef : y ^ (1 - c) ≤ 1 := hy1c_le1
    let u : ℝ → ℂ := fun t => (Real.log (t / (2 * Real.pi)) : ℂ)
    let u' : ℝ → ℂ := fun t => ((t⁻¹ : ℝ) : ℂ)
    let v : ℝ → ℂ := fun t => (y : ℂ) ^ ((t : ℂ) * I) / ((Real.log y : ℂ) * I)
    let v' : ℝ → ℂ := fun t => (y : ℂ) ^ ((t : ℂ) * I)
    have hcoeff_ne : ((Real.log y : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hlogy_pos.ne') I_ne_zero
    have hu_deriv : ∀ t ∈ Set.uIcc T₁ T₂, HasDerivWithinAt u (u' t) (Set.uIcc T₁ T₂) t := by
      intro t ht
      rw [Set.uIcc_of_le hT₁₂.le] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have h1 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi))) t⁻¹ t := by
        have hd := ((hasDerivAt_id t).div_const (2 * Real.pi)).log (div_pos ht_pos (by positivity)).ne'
        exact hd.congr_deriv (by dsimp; field_simp)
      exact (h1.ofReal_comp).hasDerivWithinAt
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have hv_deriv : ∀ t ∈ Set.uIcc T₁ T₂, HasDerivWithinAt v (v' t) (Set.uIcc T₁ T₂) t := by
      intro t _
      have heq : v = fun x : ℝ => Complex.exp (((Real.log y : ℂ) * I) * (x : ℂ)) / ((Real.log y : ℂ) * I) := by
        ext x
        dsimp only [v]
        rw [Complex.cpow_def_of_ne_zero hyC, ← Complex.ofReal_log hy0.le]
        congr 2; ring
      rw [heq]
      have h1 : HasDerivAt (fun x : ℝ => ((Real.log y : ℂ) * I) * (x : ℂ)) ((Real.log y : ℂ) * I) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((Real.log y : ℂ) * I)
      have h2 := (h1.cexp).div_const ((Real.log y : ℂ) * I)
      refine h2.hasDerivWithinAt.congr_deriv ?_
      dsimp only [v']
      rw [mul_div_cancel_right₀ _ hcoeff_ne, Complex.cpow_def_of_ne_zero hyC, ← Complex.ofReal_log hy0.le]
      congr 1; ring
    have hu'_int : IntervalIntegrable u' volume T₁ T₂ := by
      refine ContinuousOn.intervalIntegrable_of_Icc hT₁₂.le ?_
      exact Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.inv₀ fun t ht => by dsimp; linarith [ht.1])
    have hv'_int : IntervalIntegrable v' volume T₁ T₂ := by
      have hcont : Continuous v' := by
        have heq : v' = fun x : ℝ => Complex.exp (((Real.log y : ℂ) * I) * (x : ℂ)) := by
          ext x
          dsimp only [v']
          rw [Complex.cpow_def_of_ne_zero hyC, ← Complex.ofReal_log hy0.le]
          congr 1; ring
        rw [heq]; fun_prop
      exact hcont.intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      hu_deriv hv_deriv hu'_int hv'_int
    have hv_norm : ∀ t : ℝ, ‖v t‖ = (Real.log y)⁻¹ := by
      intro t
      simp only [v, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one,
        abs_of_pos hlogy_pos, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_self,
        Real.rpow_zero, one_div]
    have hlog_bound : ∀ t : ℝ, 2 ≤ t → t ≤ T₂ → |Real.log (t / (2 * Real.pi))| ≤ Real.log T₂ + 2 := by
      intro t ht2 htT
      have hpi_le : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
      have hpi_ge : 6 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      rw [Real.log_div (by linarith) (by positivity), abs_le]
      have hlog_2pi_pos : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith)
      have hlog_2pi_le : Real.log (2 * Real.pi) ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he2 : (2.7 : ℝ) ^ 2 ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) he 2
        linarith [show (7 : ℝ) ≤ (2.7 : ℝ) ^ 2 by norm_num]
      have hlog_t_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
      have hlog_t_le : Real.log t ≤ Real.log T₂ := Real.log_le_log (by linarith) htT
      constructor <;> linarith
    have hint_ibp_bound : ‖∫ t in T₁..T₂, u' t * v t‖ ≤ Real.log T₂ / Real.log y := by
      have hbound : ∀ t ∈ Set.Ioc T₁ T₂, ‖u' t * v t‖ ≤ (Real.log y)⁻¹ * t⁻¹ := by
        intro t ht
        rw [norm_mul, hv_norm t, mul_comm]
        simp only [u', Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (inv_pos.mpr (by linarith [ht.1]))]
      have hdom : IntervalIntegrable (fun t : ℝ => (Real.log y)⁻¹ * t⁻¹) volume T₁ T₂ :=
        (continuousOn_const.mul (continuousOn_id.inv₀ fun t ht => by dsimp; linarith [ht.1])).intervalIntegrable_of_Icc hT₁₂.le
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le hT₁₂.le
        (Filter.Eventually.of_forall fun t ht => hbound t ht) hdom
      refine hnorm_le.trans ?_
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) (by linarith)]
      have hlog_le : Real.log (T₂ / T₁) ≤ Real.log T₂ :=
        Real.log_le_log (by positivity) (div_le_self (by linarith) (by linarith))
      exact (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hlogy_pos.le)).trans_eq (by ring)
    have hmain_ibp : ‖∫ t in T₁..T₂, u t * v' t‖ ≤ (3 * Real.log T₂ + 4) / Real.log y := by
      rw [hibp]
      calc ‖u T₂ * v T₂ - u T₁ * v T₁ - ∫ t in T₁..T₂, u' t * v t‖
          ≤ ‖u T₂ * v T₂ - u T₁ * v T₁‖ + ‖∫ t in T₁..T₂, u' t * v t‖ := norm_sub_le _ _
        _ ≤ ‖u T₂ * v T₂‖ + ‖u T₁ * v T₁‖ + Real.log T₂ / Real.log y := by
            gcongr; exact norm_sub_le _ _
        _ ≤ (Real.log T₂ + 2) * (Real.log y)⁻¹ + (Real.log T₂ + 2) * (Real.log y)⁻¹ +
              Real.log T₂ / Real.log y := by
            gcongr
            · rw [norm_mul, hv_norm T₂]
              gcongr
              simpa [u] using hlog_bound T₂ (by linarith) le_rfl
            · rw [norm_mul, hv_norm T₁]
              gcongr
              simpa [u] using hlog_bound T₁ hT₁.le hT₁₂.le
        _ = (3 * Real.log T₂ + 4) / Real.log y := by ring
    calc y ^ (1 - c) * ‖∫ t in T₁..T₂, u t * v' t‖
        ≤ 1 * ((3 * Real.log T₂ + 4) / Real.log y) :=
          mul_le_mul hcoef hmain_ibp (norm_nonneg _) zero_le_one
      _ = (3 * Real.log T₂ + 4) / Real.log y := one_mul _
  · -- Term 3: remainder ‖f3 t‖ ≤ C₂ / t
    have hf3_le : ∀ t ∈ Set.Ioc T₁ T₂, ‖f3 t‖ ≤ C₂ * t⁻¹ := by
      intro t ht
      dsimp only [f3]
      rw [norm_mul]
      have hsL_re : -1 ≤ (sL t).re ∧ (sL t).re ≤ 0 := by simp [sL]; exact ⟨by linarith, by linarith⟩
      have hsL_im : 2 ≤ (sL t).im := by simp [sL]; linarith [ht.1]
      have h1 := hfunc (sL t) hsL_re.1 hsL_re.2 hsL_im
      have hsL_im_eq : (sL t).im = t := by simp [sL]
      rw [hsL_im_eq] at h1
      have h2 : ‖(y : ℂ) ^ sL t‖ ≤ 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simpa [sL] using hy1c_le1
      calc ‖deriv riemannZeta (sL t) / riemannZeta (sL t) +
            deriv riemannZeta (1 - sL t) / riemannZeta (1 - sL t) +
            (Real.log (t / (2 * Real.pi)) : ℂ)‖ * ‖(y : ℂ) ^ sL t‖
          ≤ (C₂ / t) * 1 := mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg hC₂.le (by linarith [ht.1]))
        _ = C₂ * t⁻¹ := by ring
    have hdom : IntervalIntegrable (fun t : ℝ => C₂ * t⁻¹) volume T₁ T₂ :=
      (continuousOn_const.mul (continuousOn_id.inv₀ fun t ht => by dsimp; linarith [ht.1])).intervalIntegrable_of_Icc hT₁₂.le
    refine (intervalIntegral.norm_integral_le_of_norm_le hT₁₂.le
      (Filter.Eventually.of_forall fun t ht => hf3_le t ht) hdom).trans ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (div_le_self (by linarith) (by linarith))) hC₂.le

/-- Integral of `1 / |σ + i T' - ρ|` over `σ ∈ [1 - c, c]` when `|T' - ρ.im| ≥ δ > 0`. -/
private lemma integral_inv_norm_sub_le {a b δ : ℝ} {ρ : ℂ} {T' : ℝ}
    (ha : -1 ≤ a) (hb : b ≤ 2) (hab : a ≤ b)
    (hρ_re1 : -1 ≤ ρ.re) (hρ_re2 : ρ.re ≤ 2)
    (hδ : 0 < δ) (hgap : δ ≤ |T' - ρ.im|) :
    ∫ x in a..b, ‖((x : ℂ) + (T' : ℂ) * I - ρ)⁻¹‖ ≤ 4 * Real.log (1 + 3 / δ) := by
  have hpoint : ∀ x ∈ Set.Icc a b,
      ‖((x : ℂ) + (T' : ℂ) * I - ρ)⁻¹‖ ≤ 2 / (|x - ρ.re| + δ) := by
    intro x _
    rw [norm_inv]
    have hre : |x - ρ.re| ≤ ‖(x : ℂ) + (T' : ℂ) * I - ρ‖ := by
      have := Complex.abs_re_le_norm ((x : ℂ) + (T' : ℂ) * I - ρ)
      simpa using this
    have him : δ ≤ ‖(x : ℂ) + (T' : ℂ) * I - ρ‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + (T' : ℂ) * I - ρ)
      simp at this
      exact hgap.trans this
    have hnorm_pos : 0 < ‖(x : ℂ) + (T' : ℂ) * I - ρ‖ := hδ.trans_le him
    have hden_pos : 0 < |x - ρ.re| + δ := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ hnorm_pos hden_pos]
    linarith
  have hcont1 : ContinuousOn (fun x : ℝ => ‖((x : ℂ) + (T' : ℂ) * I - ρ)⁻¹‖) (Set.Icc a b) := by
    refine ContinuousOn.norm (ContinuousOn.inv₀ (by fun_prop) fun x _ h0 => ?_)
    have := congrArg Complex.im h0; simp at this
    have h1 : |T' - ρ.im| = 0 := by rw [this, abs_zero]
    linarith
  have hcont2 : ContinuousOn (fun x : ℝ => 2 / (|x - ρ.re| + δ)) (Set.Icc a b) := by
    refine continuousOn_const.div ?_ (fun x _ => by positivity)
    exact ((continuous_id.sub continuous_const).abs.add continuous_const).continuousOn
  have hle1 : ∫ x in a..b, ‖((x : ℂ) + (T' : ℂ) * I - ρ)⁻¹‖ ≤ ∫ x in a..b, 2 / (|x - ρ.re| + δ) :=
    intervalIntegral.integral_mono_on hab (hcont1.intervalIntegrable_of_Icc hab)
      (hcont2.intervalIntegrable_of_Icc hab) hpoint
  refine hle1.trans ?_
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => 2 / (|u| + δ)) ρ.re]
  have hu_lo : -3 ≤ a - ρ.re := by linarith
  have hu_hi : b - ρ.re ≤ 3 := by linarith
  have hcont3 : Continuous (fun u : ℝ => 2 / (|u| + δ)) :=
    continuous_const.div (continuous_abs.add continuous_const) (fun u => by positivity)
  have hle_ext : ∫ u in (a - ρ.re)..(b - ρ.re), 2 / (|u| + δ) ≤ ∫ u in (-3 : ℝ)..3, 2 / (|u| + δ) := by
    have h1 : ∫ u in (-3 : ℝ)..3, 2 / (|u| + δ) =
        (∫ u in (-3 : ℝ)..(a - ρ.re), 2 / (|u| + δ)) +
        (∫ u in (a - ρ.re)..(b - ρ.re), 2 / (|u| + δ)) +
        (∫ u in (b - ρ.re)..3, 2 / (|u| + δ)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hcont3.intervalIntegrable _ _)
          (hcont3.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hcont3.intervalIntegrable _ _)
          (hcont3.intervalIntegrable _ _)]
    have hnn1 : 0 ≤ ∫ u in (-3 : ℝ)..(a - ρ.re), 2 / (|u| + δ) :=
      intervalIntegral.integral_nonneg hu_lo (fun u _ => by positivity)
    have hnn2 : 0 ≤ ∫ u in (b - ρ.re)..3, 2 / (|u| + δ) :=
      intervalIntegral.integral_nonneg hu_hi (fun u _ => by positivity)
    linarith
  refine hle_ext.trans ?_
  -- Split [-3, 3] at 0: ∫_{-3}^0 + ∫_0^3 = 2 * ∫_0^3 2 / (u + δ) du = 4 log((3 + δ) / δ)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
    (hcont3.intervalIntegrable _ _) (hcont3.intervalIntegrable _ _)]
  have hpos_int : ∫ u in (0 : ℝ)..3, 2 / (|u| + δ) = 2 * Real.log (1 + 3 / δ) := by
    have hcongr : ∫ u in (0 : ℝ)..3, 2 / (|u| + δ) = ∫ u in (0 : ℝ)..3, 2 * (u + δ)⁻¹ := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      rw [abs_of_nonneg hu.1, div_eq_mul_inv]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 3, HasDerivAt (fun x => Real.log (x + δ)) (u + δ)⁻¹ u := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num)] at hu
      simpa using ((hasDerivAt_id u).add_const δ).log (by linarith [hu.1] : u + δ ≠ 0)
    have hcont_inv : ContinuousOn (fun u : ℝ => (u + δ)⁻¹) (Set.Icc 0 3) :=
      (continuousOn_id.add continuousOn_const).inv₀ (fun u hu => by dsimp; linarith [hu.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_inv.intervalIntegrable_of_Icc (by norm_num))]
    rw [zero_add, ← Real.log_div (by positivity) hδ.ne']
    congr 2; field_simp; ring
  have hneg_int : ∫ u in (-3 : ℝ)..0, 2 / (|u| + δ) = 2 * Real.log (1 + 3 / δ) := by
    have hsub := intervalIntegral.integral_comp_neg (f := fun u : ℝ => 2 / (|u| + δ)) (a := (-3 : ℝ)) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg] at hsub
    rw [hsub, hpos_int]
  rw [hneg_int, hpos_int]
  linarith

/-- Top horizontal edge bound on `Im(s) = T' ∈ (T, T + 1)` using `H2`. -/
private lemma top_edge_bound {C₁ : ℝ} (hC₁ : 0 < C₁)
    {T T' y : ℝ} (hT : 4 ≤ T) (hT'1 : T < T') (hT'2 : T' < T + 1) (hy : 1 < y)
    {hZ : ({ρ : ℂ | -1 ≤ ρ.re ∧ ρ.re ≤ 2 ∧ T - 1 ≤ ρ.im ∧ ρ.im ≤ T + 2 ∧ riemannZeta ρ = 0}).Finite}
    (hZ_count : (∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ) ≤ C₁ * Real.log T)
    (hZ_pf : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → T ≤ s.im → s.im ≤ T + 1 → riemannZeta s ≠ 0 →
      ‖deriv riemannZeta s / riemannZeta s -
        ∑ ρ ∈ hZ.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) / (s - ρ)‖ ≤ C₁ * Real.log T)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ ρ ∈ hZ.toFinset, δ ≤ |T' - ρ.im|) :
    let c : ℝ := 1 + 1 / Real.log (3 * y)
    ‖∫ x in (1 - c)..c, (deriv riemannZeta ((x : ℂ) + (T' : ℂ) * I) /
        riemannZeta ((x : ℂ) + (T' : ℂ) * I)) * (y : ℂ) ^ ((x : ℂ) + (T' : ℂ) * I)‖ ≤
      4 * Real.exp 1 * C₁ * y * Real.log T * Real.log (1 + 3 / δ) +
        Real.exp 1 * C₁ * y * Real.log T / Real.log y := by
  intro c
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy
  have hlog3 : 1 < Real.log (3 * y) := by
    have h3 : Real.exp 1 < 3 * y := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h3
  have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one (zero_lt_one.trans hlog3)]
  have hc2 : c ≤ 2 := by
    dsimp only [c]
    have : 1 / Real.log (3 * y) ≤ 1 := by rw [div_le_one (zero_lt_one.trans hlog3)]; exact hlog3.le
    linarith
  have h1c_ge : -1 ≤ 1 - c := by linarith
  have h1c_le_c : 1 - c ≤ c := by linarith
  have hyc : y ^ c ≤ Real.exp 1 * y := by
    have h1 : y ^ c = y * y ^ (1 / Real.log (3 * y)) := by
      dsimp only [c]; rw [Real.rpow_add hy0, Real.rpow_one]
    rw [h1, mul_comm (Real.exp 1) y]
    gcongr
    rw [Real.rpow_def_of_pos hy0]
    refine Real.exp_le_exp.mpr ?_
    rw [mul_one_div, div_le_one (zero_lt_one.trans hlog3)]
    exact Real.log_le_log hy0 (by linarith)
  have hne_top : ∀ x ∈ Set.Icc (1 - c) c, riemannZeta ((x : ℂ) + (T' : ℂ) * I) ≠ 0 := by
    intro x hx hz
    have hmem : ((x : ℂ) + (T' : ℂ) * I) ∈ hZ.toFinset := by
      refine hZ.mem_toFinset.mpr ?_
      simp only [Set.mem_setOf_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, Complex.add_im,
        Complex.mul_im, mul_one, zero_add]
      exact ⟨by linarith [hx.1], by linarith [hx.2], by linarith, by linarith, hz⟩
    have := hgap _ hmem
    simp at this
    linarith
  have hpt : ∀ x ∈ Set.Icc (1 - c) c,
      ‖(deriv riemannZeta ((x : ℂ) + (T' : ℂ) * I) / riemannZeta ((x : ℂ) + (T' : ℂ) * I)) *
          (y : ℂ) ^ ((x : ℂ) + (T' : ℂ) * I)‖ ≤
        (∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ * (Real.exp 1 * y) *
          ‖((x : ℂ) + (T' : ℂ) * I - ρ)⁻¹‖) + (C₁ * Real.log T) * y ^ x := by
    intro x hx
    let s : ℂ := (x : ℂ) + (T' : ℂ) * I
    have hs_re1 : -1 ≤ s.re := by simp [s]; linarith [hx.1]
    have hs_re2 : s.re ≤ 2 := by simp [s]; linarith [hx.2]
    have hs_im1 : T ≤ s.im := by simp [s]; linarith
    have hs_im2 : s.im ≤ T + 1 := by simp [s]; linarith
    have hpf := hZ_pf s hs_re1 hs_re2 hs_im1 hs_im2 (hne_top x hx)
    have htri : ‖deriv riemannZeta s / riemannZeta s‖ ≤
        (∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ * ‖(s - ρ)⁻¹‖) + C₁ * Real.log T := by
      have h1 : deriv riemannZeta s / riemannZeta s =
          (∑ ρ ∈ hZ.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) / (s - ρ)) +
          (deriv riemannZeta s / riemannZeta s -
            ∑ ρ ∈ hZ.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) / (s - ρ)) := by ring
      rw [h1]
      refine (norm_add_le _ _).trans (add_le_add ?_ hpf)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
      rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg _)]
    have hys : ‖(y : ℂ) ^ s‖ = y ^ x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]; simp [s]
    have hyx_le : y ^ x ≤ Real.exp 1 * y :=
      (Real.rpow_le_rpow_of_exponent_le hy.le hx.2).trans hyc
    rw [norm_mul, hys]
    calc ‖deriv riemannZeta s / riemannZeta s‖ * y ^ x
        ≤ ((∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ * ‖(s - ρ)⁻¹‖) + C₁ * Real.log T) * y ^ x :=
          mul_le_mul_of_nonneg_right htri (by positivity)
      _ = (∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ * y ^ x * ‖(s - ρ)⁻¹‖) +
            C₁ * Real.log T * y ^ x := by
          rw [add_mul, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ * (Real.exp 1 * y) * ‖(s - ρ)⁻¹‖) +
            C₁ * Real.log T * y ^ x := by
          gcongr with ρ _
          exact Nat.cast_nonneg _
  have hdom_cont : ContinuousOn
      (fun x : ℝ => (∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ * (Real.exp 1 * y) *
        ‖((x : ℂ) + (T' : ℂ) * I - ρ)⁻¹‖) + (C₁ * Real.log T) * y ^ x) (Set.Icc (1 - c) c) := by
    refine (continuousOn_finset_sum _ fun ρ hρ => ?_).add
      (continuousOn_const.mul (Continuous.continuousOn (continuous_const.rpow continuous_id fun _ => Or.inl hy0.ne')))
    refine continuousOn_const.mul (ContinuousOn.norm (ContinuousOn.inv₀ (by fun_prop) fun x _ h0 => ?_))
    have him : T' - ρ.im = 0 := by
      have := congrArg Complex.im h0; simpa using this
    have h1 := hgap ρ hρ
    rw [him, abs_zero] at h1
    linarith
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le h1c_le_c
    (Filter.Eventually.of_forall fun x hx => hpt x ⟨hx.1.le, hx.2⟩)
    (hdom_cont.intervalIntegrable_of_Icc (μ := volume) h1c_le_c)
  refine hnorm_le.trans ?_
  have hcont_sum : ContinuousOn
      (fun x : ℝ => ∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ * (Real.exp 1 * y) *
        ‖((x : ℂ) + (T' : ℂ) * I - ρ)⁻¹‖) (Set.Icc (1 - c) c) := by
    refine continuousOn_finset_sum _ fun ρ hρ =>
      continuousOn_const.mul (ContinuousOn.norm (ContinuousOn.inv₀ (by fun_prop) fun x _ h0 => ?_))
    have him : T' - ρ.im = 0 := by have := congrArg Complex.im h0; simpa using this
    have h1 := hgap ρ hρ; rw [him, abs_zero] at h1; linarith
  have hcont_exp : ContinuousOn (fun x : ℝ => (C₁ * Real.log T) * y ^ x) (Set.Icc (1 - c) c) :=
    continuousOn_const.mul (Continuous.continuousOn (continuous_const.rpow continuous_id fun _ => Or.inl hy0.ne'))
  rw [intervalIntegral.integral_add (hcont_sum.intervalIntegrable_of_Icc h1c_le_c)
    (hcont_exp.intervalIntegrable_of_Icc h1c_le_c)]
  apply add_le_add
  · rw [intervalIntegral.integral_finset_sum]
    · calc ∑ ρ ∈ hZ.toFinset, ∫ x in (1 - c)..c,
            OMA.S_mo_515349.multiplicity ρ * (Real.exp 1 * y) * ‖((x : ℂ) + (T' : ℂ) * I - ρ)⁻¹‖
          = ∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ * (Real.exp 1 * y) *
              ∫ x in (1 - c)..c, ‖((x : ℂ) + (T' : ℂ) * I - ρ)⁻¹‖ := by
            refine Finset.sum_congr rfl fun ρ _ => intervalIntegral.integral_const_mul _ _
        _ ≤ ∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ * (Real.exp 1 * y) *
              (4 * Real.log (1 + 3 / δ)) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            have hmem := hZ.mem_toFinset.mp hρ
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (by positivity))
            exact integral_inv_norm_sub_le h1c_ge hc2 h1c_le_c hmem.1 hmem.2.1 hδ (hgap ρ hρ)
        _ = (∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ) *
              ((Real.exp 1 * y) * (4 * Real.log (1 + 3 / δ))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (C₁ * Real.log T) * ((Real.exp 1 * y) * (4 * Real.log (1 + 3 / δ))) := by
            have hlog_nn : 0 ≤ Real.log (1 + 3 / δ) := Real.log_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 3) hδ])
            exact mul_le_mul_of_nonneg_right hZ_count (by positivity)
        _ = 4 * Real.exp 1 * C₁ * y * Real.log T * Real.log (1 + 3 / δ) := by ring
    · intro ρ hρ
      refine (continuousOn_const.mul (ContinuousOn.norm (ContinuousOn.inv₀ (by fun_prop) fun x _ h0 => ?_))).intervalIntegrable_of_Icc h1c_le_c
      have him : T' - ρ.im = 0 := by have := congrArg Complex.im h0; simpa using this
      have h1 := hgap ρ hρ; rw [him, abs_zero] at h1; linarith
  · rw [intervalIntegral.integral_const_mul]
    have hint_rpow : ∫ x in (1 - c)..c, y ^ x = (y ^ c - y ^ (1 - c)) / Real.log y := by
      have hderiv : ∀ x ∈ Set.uIcc (1 - c) c, HasDerivAt (fun u : ℝ => y ^ u / Real.log y) (y ^ x) x := by
        intro x _
        have h1 : HasDerivAt (fun u : ℝ => Real.exp (Real.log y * u)) (Real.exp (Real.log y * x) * Real.log y) x := by
          simpa [mul_comm] using ((hasDerivAt_id x).const_mul (Real.log y)).exp
        have heq : (fun u : ℝ => y ^ u / Real.log y) = fun u => Real.exp (Real.log y * u) / Real.log y := by
          ext u; rw [Real.rpow_def_of_pos hy0]
        rw [heq, Real.rpow_def_of_pos hy0]
        exact (h1.div_const (Real.log y)).congr_deriv (mul_div_cancel_right₀ _ hlogy_pos.ne')
      have hcont_r : Continuous (fun u : ℝ => y ^ u) :=
        continuous_const.rpow continuous_id fun _ => Or.inl hy0.ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_r.intervalIntegrable _ _),
        sub_div]
    rw [hint_rpow]
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hnum : y ^ c - y ^ (1 - c) ≤ Real.exp 1 * y := by
      linarith [Real.rpow_pos_of_pos hy0 (1 - c)]
    calc (C₁ * Real.log T) * ((y ^ c - y ^ (1 - c)) / Real.log y)
        ≤ (C₁ * Real.log T) * ((Real.exp 1 * y) / Real.log y) := by gcongr
      _ = Real.exp 1 * C₁ * y * Real.log T / Real.log y := by ring

/-- Pure real algebra combining the four edge bounds divided by `p`. -/
private lemma assemble_four_edges {B C₂ K M₁ T T' y p q δ m_val : ℝ}
    (hB : 0 < B) (hC₂ : 0 < C₂) (hK : 0 < K) (hM₁ : 0 < M₁)
    (hp_pos : 0 < p) (hq_pos : 0 < q) (hy_gt1 : 1 < y) (hT : 16 ≤ T)
    (hlogT_ge1 : 1 ≤ Real.log T) (hloglogT_ge2 : 2 ≤ Real.log (Real.log T))
    (hlog3y : 1 < Real.log (3 * y))
    (hlog3y_le : Real.log (3 * y) ≤ 2 * Real.log T)
    (hloglog3y_le : Real.log (Real.log (3 * y)) ≤ 2 * Real.log (Real.log T))
    (hlogT'_le : Real.log T' ≤ 2 * Real.log T)
    (hlog_delta_le : Real.log (1 + 3 / δ) ≤ (2 + Real.log (1 + 6 * (C₂ + 1))) * Real.log (Real.log T))
    (hy_div_p : y / p = 1 / q) (h1_div_p : 1 / p ≤ 1 / q)
    (h1_div_plogy : 1 / (p * Real.log y) ≤ 1 / |p - q|)
    (hy_div_plogy : y / (p * Real.log y) ≤ 2 / |p - q| + 1 / (Real.log 2 * q))
    (hm_term_eq : y * Real.log m_val / |y - m_val| / p = Real.log m_val / |p - m_val * q|)
    {Rnorm : ℝ}
    (hbound4 : 2 * Real.pi * Rnorm ≤
      3 * Real.exp 1 * M₁ * y +
      (4 * Real.exp 1 * C₂ * y * Real.log T * Real.log (1 + 3 / δ) +
        Real.exp 1 * C₂ * y * Real.log T / Real.log y) +
      ((2 * Real.exp 1 * K / Real.log 2) * (y * Real.log (3 * y)) +
        16 * B * (y * Real.log (3 * y) * Real.log (Real.log (3 * y))) +
        16 * y * Real.log m_val / |y - m_val|) +
      ((2 * K / Real.log 2) * Real.log (3 * y) +
        (3 * Real.log T' + 4) / Real.log y + C₂ * Real.log T')) :
    Rnorm / p ≤
      ((3 * Real.exp 1 * M₁ +
        (4 * Real.exp 1 * C₂ * (2 + Real.log (1 + 6 * (C₂ + 1))) + 2 * Real.exp 1 * C₂ / Real.log 2) +
        (4 * Real.exp 1 * K / Real.log 2 + 64 * B) +
        (4 * K / Real.log 2 + 2 * C₂)) / (2 * Real.pi)) * (Real.log T * Real.log (Real.log T) / q) +
      ((2 * Real.exp 1 * C₂ + 10) / (2 * Real.pi)) * (Real.log T / |p - q|) +
      (16 / (2 * Real.pi)) * (Real.log m_val / |p - m_val * q|) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hlogT_pos : 0 < Real.log T := by linarith
  have hloglogT_ge1 : 1 ≤ Real.log (Real.log T) := by linarith
  have hLTLLT : 1 ≤ Real.log T * Real.log (Real.log T) := by nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy_gt1
  have hdiv := div_le_div_of_nonneg_right hbound4 (mul_pos h2pi_pos hp_pos).le
  have hlhs_eq : 2 * Real.pi * Rnorm / (2 * Real.pi * p) = Rnorm / p := by field_simp
  rw [hlhs_eq] at hdiv
  refine hdiv.trans ?_
  have hb_p : (3 * Real.exp 1 * M₁ * y) / p ≤
      (3 * Real.exp 1 * M₁) * (Real.log T * Real.log (Real.log T) / q) := by
    rw [mul_div_assoc, hy_div_p]
    have : 1 / q ≤ Real.log T * Real.log (Real.log T) / q := by gcongr
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have ht_p : (4 * Real.exp 1 * C₂ * y * Real.log T * Real.log (1 + 3 / δ) +
        Real.exp 1 * C₂ * y * Real.log T / Real.log y) / p ≤
      (4 * Real.exp 1 * C₂ * (2 + Real.log (1 + 6 * (C₂ + 1))) + 2 * Real.exp 1 * C₂ / Real.log 2) *
        (Real.log T * Real.log (Real.log T) / q) +
      (2 * Real.exp 1 * C₂) * (Real.log T / |p - q|) := by
    rw [add_div]
    have ht1 : 4 * Real.exp 1 * C₂ * y * Real.log T * Real.log (1 + 3 / δ) / p ≤
        4 * Real.exp 1 * C₂ * (2 + Real.log (1 + 6 * (C₂ + 1))) *
          (Real.log T * Real.log (Real.log T) / q) := by
      have : 4 * Real.exp 1 * C₂ * y * Real.log T * Real.log (1 + 3 / δ) / p =
          4 * Real.exp 1 * C₂ * (y / p) * Real.log T * Real.log (1 + 3 / δ) := by ring
      rw [this, hy_div_p]
      have h1 := mul_le_mul_of_nonneg_left hlog_delta_le (by positivity : 0 ≤ 4 * Real.exp 1 * C₂ * (1 / q) * Real.log T)
      exact h1.trans_eq (by ring)
    have ht2 : Real.exp 1 * C₂ * y * Real.log T / Real.log y / p ≤
        (2 * Real.exp 1 * C₂ / Real.log 2) * (Real.log T * Real.log (Real.log T) / q) +
        (2 * Real.exp 1 * C₂) * (Real.log T / |p - q|) := by
      have heq : Real.exp 1 * C₂ * y * Real.log T / Real.log y / p =
          Real.exp 1 * C₂ * Real.log T * (y / (p * Real.log y)) := by ring
      rw [heq]
      have h1 := mul_le_mul_of_nonneg_left hy_div_plogy (by positivity : 0 ≤ Real.exp 1 * C₂ * Real.log T)
      rw [mul_add] at h1
      refine h1.trans ?_
      have h2 : Real.exp 1 * C₂ * Real.log T * (1 / (Real.log 2 * q)) ≤
          (2 * Real.exp 1 * C₂ / Real.log 2) * (Real.log T * Real.log (Real.log T) / q) := by
        have : Real.exp 1 * C₂ * Real.log T * (1 / (Real.log 2 * q)) =
            (Real.exp 1 * C₂ / Real.log 2) * (Real.log T * 1 / q) := by ring
        rw [this]
        have hll : Real.log T * 1 / q ≤ Real.log T * Real.log (Real.log T) / q := by gcongr
        have hcoeff : Real.exp 1 * C₂ / Real.log 2 ≤ 2 * Real.exp 1 * C₂ / Real.log 2 := by
          have hnn : (0 : ℝ) ≤ Real.exp 1 * C₂ / Real.log 2 := by positivity
          rw [show 2 * Real.exp 1 * C₂ / Real.log 2 = 2 * (Real.exp 1 * C₂ / Real.log 2) by ring]
          linarith only [hnn]
        exact mul_le_mul hcoeff hll (by positivity) (by positivity)
      have h3 : Real.exp 1 * C₂ * Real.log T * (2 / |p - q|) =
          (2 * Real.exp 1 * C₂) * (Real.log T / |p - q|) := by ring
      linarith only [h2, h3]
    exact (add_le_add ht1 ht2).trans_eq (by ring)
  have hr_p : ((2 * Real.exp 1 * K / Real.log 2) * (y * Real.log (3 * y)) +
        16 * B * (y * Real.log (3 * y) * Real.log (Real.log (3 * y))) +
        16 * y * Real.log m_val / |y - m_val|) / p ≤
      (4 * Real.exp 1 * K / Real.log 2 + 64 * B) * (Real.log T * Real.log (Real.log T) / q) +
      16 * (Real.log m_val / |p - m_val * q|) := by
    rw [add_div, add_div]
    have hr1 : (2 * Real.exp 1 * K / Real.log 2) * (y * Real.log (3 * y)) / p ≤
        (4 * Real.exp 1 * K / Real.log 2) * (Real.log T * Real.log (Real.log T) / q) := by
      have heq : (2 * Real.exp 1 * K / Real.log 2) * (y * Real.log (3 * y)) / p =
          (2 * Real.exp 1 * K / Real.log 2) * (Real.log (3 * y) * (y / p)) := by ring
      rw [heq, hy_div_p]
      have h1 : Real.log (3 * y) ≤ 2 * Real.log T * Real.log (Real.log T) := by
        nlinarith only [hlog3y_le, hloglogT_ge1, hlogT_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / q)
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Real.exp 1 * K / Real.log 2)
      exact h3.trans_eq (by ring)
    have hr2 : 16 * B * (y * Real.log (3 * y) * Real.log (Real.log (3 * y))) / p ≤
        (64 * B) * (Real.log T * Real.log (Real.log T) / q) := by
      have heq : 16 * B * (y * Real.log (3 * y) * Real.log (Real.log (3 * y))) / p =
          16 * B * ((Real.log (3 * y) * Real.log (Real.log (3 * y))) * (y / p)) := by ring
      rw [heq, hy_div_p]
      have hll3_nn : 0 ≤ Real.log (Real.log (3 * y)) := Real.log_nonneg hlog3y.le
      have h1 : Real.log (3 * y) * Real.log (Real.log (3 * y)) ≤
          (2 * Real.log T) * (2 * Real.log (Real.log T)) :=
        mul_le_mul hlog3y_le hloglog3y_le hll3_nn (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / q)
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 16 * B)
      exact h3.trans_eq (by ring)
    have hr3 : 16 * y * Real.log m_val / |y - m_val| / p =
        16 * (Real.log m_val / |p - m_val * q|) := by
      have : 16 * y * Real.log m_val / |y - m_val| / p =
          16 * (y * Real.log m_val / |y - m_val| / p) := by ring
      rw [this, hm_term_eq]
    exact (add_le_add (add_le_add hr1 hr2) hr3.le).trans_eq (by ring)
  have hl_p : ((2 * K / Real.log 2) * Real.log (3 * y) +
        (3 * Real.log T' + 4) / Real.log y + C₂ * Real.log T') / p ≤
      (4 * K / Real.log 2 + 2 * C₂) * (Real.log T * Real.log (Real.log T) / q) +
      10 * (Real.log T / |p - q|) := by
    rw [add_div, add_div]
    have hl1 : (2 * K / Real.log 2) * Real.log (3 * y) / p ≤
        (4 * K / Real.log 2) * (Real.log T * Real.log (Real.log T) / q) := by
      have h1 : Real.log (3 * y) / p ≤ 2 * Real.log T * Real.log (Real.log T) / q := by
        have hnum : Real.log (3 * y) ≤ 2 * Real.log T * Real.log (Real.log T) := by
          nlinarith only [hlog3y_le, hloglogT_ge1, hlogT_pos]
        calc Real.log (3 * y) / p
            ≤ (2 * Real.log T * Real.log (Real.log T)) / p := by gcongr
          _ = (2 * Real.log T * Real.log (Real.log T)) * (1 / p) := by ring
          _ ≤ (2 * Real.log T * Real.log (Real.log T)) * (1 / q) :=
              mul_le_mul_of_nonneg_left h1_div_p (by positivity)
          _ = 2 * Real.log T * Real.log (Real.log T) / q := by ring
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * K / Real.log 2)
      rw [mul_div_assoc]
      exact h2.trans_eq (by ring)
    have hl2 : (3 * Real.log T' + 4) / Real.log y / p ≤ 10 * (Real.log T / |p - q|) := by
      have hnum : 3 * Real.log T' + 4 ≤ 10 * Real.log T := by linarith only [hlogT'_le, hlogT_ge1]
      have heq : (3 * Real.log T' + 4) / Real.log y / p =
          (3 * Real.log T' + 4) * (1 / (p * Real.log y)) := by ring
      rw [heq]
      calc (3 * Real.log T' + 4) * (1 / (p * Real.log y))
          ≤ (10 * Real.log T) * (1 / |p - q|) :=
            mul_le_mul hnum h1_div_plogy (by positivity) (by positivity)
        _ = 10 * (Real.log T / |p - q|) := by ring
    have hl3 : C₂ * Real.log T' / p ≤ (2 * C₂) * (Real.log T * Real.log (Real.log T) / q) := by
      have hnum : Real.log T' ≤ 2 * Real.log T * Real.log (Real.log T) := by
        nlinarith only [hlogT'_le, hloglogT_ge1, hlogT_pos]
      calc C₂ * Real.log T' / p
          = C₂ * (Real.log T' * (1 / p)) := by ring
        _ ≤ C₂ * ((2 * Real.log T * Real.log (Real.log T)) * (1 / q)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hnum h1_div_p (by positivity) (by positivity)) hC₂.le
        _ = (2 * C₂) * (Real.log T * Real.log (Real.log T) / q) := by ring
    exact (add_le_add (add_le_add hl1 hl2) hl3).trans_eq (by ring)
  have hsum4 : (3 * Real.exp 1 * M₁ * y +
      (4 * Real.exp 1 * C₂ * y * Real.log T * Real.log (1 + 3 / δ) +
        Real.exp 1 * C₂ * y * Real.log T / Real.log y) +
      ((2 * Real.exp 1 * K / Real.log 2) * (y * Real.log (3 * y)) +
        16 * B * (y * Real.log (3 * y) * Real.log (Real.log (3 * y))) +
        16 * y * Real.log m_val / |y - m_val|) +
      ((2 * K / Real.log 2) * Real.log (3 * y) +
        (3 * Real.log T' + 4) / Real.log y + C₂ * Real.log T')) / (2 * Real.pi * p) =
      ((3 * Real.exp 1 * M₁ * y) / p +
        (4 * Real.exp 1 * C₂ * y * Real.log T * Real.log (1 + 3 / δ) +
          Real.exp 1 * C₂ * y * Real.log T / Real.log y) / p +
        ((2 * Real.exp 1 * K / Real.log 2) * (y * Real.log (3 * y)) +
          16 * B * (y * Real.log (3 * y) * Real.log (Real.log (3 * y))) +
          16 * y * Real.log m_val / |y - m_val|) / p +
        ((2 * K / Real.log 2) * Real.log (3 * y) +
          (3 * Real.log T' + 4) / Real.log y + C₂ * Real.log T') / p) / (2 * Real.pi) := by ring
  rw [hsum4]
  have hcomb := div_le_div_of_nonneg_right (add_le_add (add_le_add (add_le_add hb_p ht_p) hr_p) hl_p) h2pi_pos.le
  exact hcomb.trans_eq (by ring)

end Helpers

set_option maxHeartbeats 1200000 in
/-- Main reduction: `H1` (Brun-Titchmarsh shifted prime-power sum) and `H2` (standard
Titchmarsh analytic bounds for `riemannZeta`) imply `OMA.R_mo_515349_R1.H1`. -/
theorem main : H1 → H2 → OMA.R_mo_515349_R1.H1 := by
  classical
  rintro ⟨B, hB, hH1⟩ ⟨C₂, hC₂, hZ_all, hfunc⟩ hRH
  obtain ⟨T₁, hT₁_gt, hT₁_lt, hbot_ne, M₁, hM₁, hbot_bound⟩ := exists_bottom_height
  obtain ⟨K, hK, hK_bound⟩ := vonMangoldt_lseries_bound
  -- Fix finite count of critical zeros with 0 < Im(ρ) ≤ T₁
  have hfin_low : (criticalZeros T₁).Finite := by
    have hKc : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) T₁) :=
      isCompact_Icc.reProdIm isCompact_Icc
    exact hKc.inter_riemannZetaZeros_finite.subset fun ρ hρ =>
      ⟨⟨⟨by linarith [hρ.1], by linarith [hρ.1]⟩, ⟨hρ.2.1.le, hρ.2.2.1⟩⟩, hρ.2.2.2⟩
  let Klow_mass : ℝ := ∑ ρ ∈ hfin_low.toFinset, OMA.S_mo_515349.multiplicity ρ
  have hKlow_nn : 0 ≤ Klow_mass := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  -- Choose T₀ large enough so log T > 1, log (log T) >= 1, and T >= 16
  let T₀ : ℝ := max 16 (Real.exp (Real.exp 2))
  have hT₀_exp : Real.exp 1 < T₀ := by
    have h1 : Real.exp 1 < Real.exp (Real.exp 2) :=
      Real.exp_lt_exp.mpr (by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)])
    exact h1.trans_le (le_max_right _ _)
  -- Choose a uniform constant C absorbing all edge bounds
  let c1 : ℝ := Klow_mass + C₂ +
    (3 * Real.exp 1 * M₁ +
      (4 * Real.exp 1 * C₂ * (2 + Real.log (1 + 6 * (C₂ + 1))) + 2 * Real.exp 1 * C₂ / Real.log 2) +
      (4 * Real.exp 1 * K / Real.log 2 + 64 * B) +
      (4 * K / Real.log 2 + 2 * C₂)) / (2 * Real.pi)
  let c2 : ℝ := (2 * Real.exp 1 * C₂ + 10) / (2 * Real.pi)
  let c3 : ℝ := 16 / (2 * Real.pi)
  have hc1_nn : 0 ≤ c1 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogC : 0 ≤ Real.log (1 + 6 * (C₂ + 1)) := Real.log_nonneg (by linarith only [hC₂])
    dsimp only [c1]; positivity
  have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
  have hc3_nn : 0 ≤ c3 := by dsimp only [c3]; positivity
  let C_total : ℝ := c1 + c2 + c3 + 1
  have hC_pos : 0 < C_total := by dsimp only [C_total]; linarith only [hc1_nn, hc2_nn, hc3_nn]
  refine ⟨C_total, hC_pos, T₀, hT₀_exp, ?_⟩
  intro T hT hcrit p q hp hq hqp hpT
  have hT16 : 16 ≤ T := (le_max_left _ _).trans hT
  have hT4 : 4 ≤ T := by linarith
  have hT_exp2 : Real.exp (Real.exp 2) ≤ T := (le_max_right _ _).trans hT
  have hlogT_ge : Real.exp 2 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos _) hT_exp2
    rwa [Real.log_exp] at this
  have hlogT_pos : 0 < Real.log T := (Real.exp_pos 2).trans_le hlogT_ge
  have hloglogT_ge2 : 2 ≤ Real.log (Real.log T) := by
    have := Real.log_le_log (Real.exp_pos 2) hlogT_ge
    rwa [Real.log_exp] at this
  have hloglogT_pos : 0 < Real.log (Real.log T) := by linarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hqp_r : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
  let y : ℝ := (p : ℝ) / (q : ℝ)
  have hy_gt1 : 1 < y := (one_lt_div hq_pos).mpr hqp_r
  have hy_pos : 0 < y := zero_lt_one.trans hy_gt1
  have hy_le_T : y ≤ T := by
    have : (p : ℝ) / (q : ℝ) ≤ (p : ℝ) := div_le_self hp_pos.le (by linarith)
    exact this.trans hpT
  have hy_not_int : ∀ n : ℕ, y ≠ (n : ℝ) := by
    intro n hyn
    have hmul : (p : ℝ) = (n : ℝ) * (q : ℝ) := by
      dsimp only [y] at hyn; exact (div_eq_iff hq_pos.ne').mp hyn
    have hmulN : p = n * q := by exact_mod_cast hmul
    have hdvd : q ∣ p := ⟨n, by linarith⟩
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd
    omega
  -- Obtain nearest prime power m from H1
  obtain ⟨m, hm_pp, hm_le_2y, _, hm_sum⟩ := hH1 y hy_gt1
  have hm_le_2Tq : (m : ℝ) ≤ 2 * T / q := by
    have : 2 * y ≤ 2 * T / q := by dsimp only [y]; rw [mul_div_assoc]; gcongr
    exact hm_le_2y.trans this
  refine ⟨m, hm_pp, hm_le_2Tq, ?_⟩
  -- Obtain stripZeros T finiteness, count, and partial fraction from H2
  obtain ⟨hZ, hZ_count, hZ_pf⟩ := hZ_all T hT4
  -- Every ρ ∈ hZ.toFinset has multiplicity ≥ 1, so card ≤ C₂ * log T
  have hZ_card : (hZ.toFinset.card : ℝ) ≤ C₂ * Real.log T := by
    have h1 : ∀ ρ ∈ hZ.toFinset, (1 : ℝ) ≤ OMA.S_mo_515349.multiplicity ρ := by
      intro ρ hρ
      have hmem := hZ.mem_toFinset.mp hρ
      have hne1 : ρ ≠ 1 := by
        intro h1; have := congrArg Complex.im h1; simp at this; linarith [hmem.2.2.1]
      have hana : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hne1
      have hord_ne0 : analyticOrderAt riemannZeta ρ ≠ 0 := hana.analyticOrderAt_ne_zero.mpr hmem.2.2.2.2
      have hord_ne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
        intro htop
        have hev : ∀ᶠ z in nhds ρ, riemannZeta z = 0 := analyticOrderAt_eq_top.mp htop
        have hconn : IsConnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
          isConnected_compl_singleton_of_one_lt_rank (by simp) 1
        have hident := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          hconn.isPreconnected hne1 hev
        exact riemannZeta_ne_zero_of_one_le_re (by norm_num) (hident (by norm_num : (2 : ℂ) ≠ 1))
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hord_ne_top
      have hk1 : 1 ≤ k := by
        by_contra h0; push_neg at h0; interval_cases k
        exact hord_ne0 (by rw [← hk]; rfl)
      simp only [OMA.S_mo_515349.multiplicity, ← hk, ENat.toNat_coe]
      exact_mod_cast hk1
    calc (hZ.toFinset.card : ℝ)
        = ∑ _ρ ∈ hZ.toFinset, (1 : ℝ) := by simp
      _ ≤ ∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ := Finset.sum_le_sum h1
      _ ≤ C₂ * Real.log T := hZ_count
  -- Pick T' ∈ (T, T + 1) avoiding all imaginary parts of zeros in hZ.toFinset
  let S_im : Finset ℝ := hZ.toFinset.image Complex.im
  obtain ⟨T', hT'_gt, hT'_lt, hT'_avoid⟩ := exists_avoid_finset (by linarith : T < T + 1) S_im
  let δ : ℝ := 1 / (2 * ((C₂ + 1) * Real.log T))
  have hδ_pos : 0 < δ := by positivity
  have hgap : ∀ ρ ∈ hZ.toFinset, δ ≤ |T' - ρ.im| := by
    intro ρ hρ
    have hmem : ρ.im ∈ S_im := Finset.mem_image_of_mem _ hρ
    have h1 := hT'_avoid ρ.im hmem
    have hcard_le : (S_im.card : ℝ) + 1 ≤ (C₂ + 1) * Real.log T := by
      have hsc : (S_im.card : ℝ) ≤ (hZ.toFinset.card : ℝ) := by
        dsimp only [S_im]
        exact_mod_cast (Finset.card_image_le (s := hZ.toFinset) (f := Complex.im))
      have hlogT1 : 1 ≤ Real.log T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
      nlinarith
    have h2 : δ ≤ (T + 1 - T) / (2 * ((S_im.card : ℝ) + 1)) := by
      rw [show T + 1 - T = 1 by ring]
      dsimp only [δ]
      gcongr
    exact h2.trans h1
  -- Set up contour rectangle [1 - c, c] x [T₁, T']
  let c : ℝ := 1 + 1 / Real.log (3 * y)
  have hlog3y : 1 < Real.log (3 * y) := by
    have h3 : Real.exp 1 < 3 * y := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h3
  have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one (zero_lt_one.trans hlog3y)]
  have hc2 : c ≤ 2 := by
    dsimp only [c]
    have : 1 / Real.log (3 * y) ≤ 1 := by rw [div_le_one (zero_lt_one.trans hlog3y)]; exact hlog3y.le
    linarith
  have h1c_ge : -1 ≤ 1 - c := by linarith
  have h1c_lt0 : 1 - c < 0 := by linarith
  have h1c_lt_c : 1 - c < c := by linarith
  have hT₁_lt_T' : T₁ < T' := by linarith
  -- Nonvanishing on all 4 edges of [1 - c, c] x [T₁, T']
  have hbot_rect : ∀ x ∈ Set.Icc (1 - c) c, riemannZeta ((x : ℂ) + (T₁ : ℂ) * I) ≠ 0 :=
    fun x hx => hbot_ne x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have htop_rect : ∀ x ∈ Set.Icc (1 - c) c, riemannZeta ((x : ℂ) + (T' : ℂ) * I) ≠ 0 := by
    intro x hx hz
    have hmem : ((x : ℂ) + (T' : ℂ) * I) ∈ hZ.toFinset := by
      refine hZ.mem_toFinset.mpr ?_
      simp only [Set.mem_setOf_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, Complex.add_im,
        Complex.mul_im, mul_one, zero_add]
      exact ⟨by linarith [hx.1], by linarith [hx.2], by linarith, by linarith, hz⟩
    have := hgap _ hmem; simp at this; linarith
  have hright_rect : ∀ t ∈ Set.Icc T₁ T', riemannZeta ((c : ℂ) + (t : ℂ) * I) ≠ 0 :=
    fun t _ => riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  have hleft_rect : ∀ t ∈ Set.Icc T₁ T', riemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro t ht hz
    let s : ℂ := ((1 - c : ℝ) : ℂ) + (t : ℂ) * I
    have h1s_re : 1 < (1 - s).re := by simp [s]; linarith
    have h1s_ne1 : 1 - s ≠ 1 := by intro h; have := congrArg Complex.im h; simp [s] at this; linarith [ht.1]
    have h1s_ne_neg : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := by
      intro n h; have := congrArg Complex.re h; simp [s] at this; linarith
    have hfe := riemannZeta_one_sub h1s_ne_neg h1s_ne1
    rw [sub_sub_cancel, hz] at hfe
    have hnz1 : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1s_re.le
    have hnz2 : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hnz3 : Complex.cos (Real.pi * (1 - s) / 2) ≠ 0 := by
      intro hcos
      rw [Complex.cos_eq_zero_iff] at hcos
      obtain ⟨k, hk⟩ := hcos
      have him := congrArg Complex.im hk
      simp [s] at him
      have hpi := Real.pi_pos
      have htpos : 0 < t := by linarith [ht.1]
      nlinarith only [him, hpi, htpos]
    have hnz4 : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (mul_pos (by norm_num) Real.pi_pos).ne')]
      exact Complex.exp_ne_zero _
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hnz4) hnz2) hnz3) hnz1) hfe.symm
  -- Interior zeros of the rectangle [1 - c, c] x [T₁, T']
  let Rzeros : Set ℂ := {ρ | 1 - c < ρ.re ∧ ρ.re < c ∧ T₁ < ρ.im ∧ ρ.im < T' ∧ riemannZeta ρ = 0}
  have hR_fin : Rzeros.Finite := by
    let Kbox : Set ℂ := Set.Icc (1 - c) c ×ℂ Set.Icc T₁ T'
    exact ((isCompact_Icc.reProdIm isCompact_Icc).inter_riemannZetaZeros_finite).subset fun ρ hρ =>
      ⟨⟨⟨hρ.1.le, hρ.2.1.le⟩, ⟨hρ.2.2.1.le, hρ.2.2.2.1.le⟩⟩, hρ.2.2.2.2⟩
  -- Apply rectangle residue formula
  have hres := rect_residue_zeta h1c_lt_c (by linarith) hT₁_lt_T' hy_pos
    hbot_rect htop_rect hright_rect hleft_rect hR_fin
  -- Relate sum over criticalZeros T to sum over Rzeros using RH
  have hcpow_ratio : ∀ ρ : ℂ, ((p : ℂ) ^ ρ / (q : ℂ) ^ ρ) = (y : ℂ) ^ ρ := by
    intro ρ
    have hlogp : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
    have hlogq : Complex.log (q : ℂ) = (Real.log (q : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hq_pos.le]
    have hlogy : Complex.log (y : ℂ) = (Real.log y : ℂ) := (Complex.ofReal_log hy_pos.le).symm
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hq_pos.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hy_pos.ne'),
      hlogp, hlogq, hlogy,
      show Real.log y = Real.log p - Real.log q from Real.log_div hp_pos.ne' hq_pos.ne',
      ← Complex.exp_sub]
    congr 1; push_cast; ring
  -- Split criticalZeros T into {im ≤ T₁} and {T₁ < im ≤ T}, and compare with Rzeros = {T₁ < im < T'}
  have hR_sub_RH : ∀ ρ ∈ hR_fin.toFinset, ρ.re = 1 / 2 := by
    intro ρ hρ
    have hmem := hR_fin.mem_toFinset.mp hρ
    have hne_triv : ¬ ∃ n : ℕ, ρ = -2 * (↑n + 1) := by
      rintro ⟨n, rfl⟩
      have := hmem.2.2.1; simp at this; linarith
    have hne1 : ρ ≠ 1 := by intro h1; have := hmem.2.2.1; rw [h1] at this; simp at this; linarith
    exact hRH ρ hmem.2.2.2.2 hne_triv hne1
  have hdiff_sum :
      ‖∑ ρ ∈ hcrit.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ‖ ≤
        Klow_mass * y ^ ((1 : ℝ) / 2) +
        ‖∑ ρ ∈ hR_fin.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ‖ +
        (C₂ * Real.log T) * y ^ ((1 : ℝ) / 2) := by
    let S_low := hcrit.toFinset.filter (fun ρ => ρ.im ≤ T₁)
    let S_mid := hcrit.toFinset.filter (fun ρ => T₁ < ρ.im)
    let S_top := hR_fin.toFinset.filter (fun ρ => T < ρ.im)
    have hmid_eq : S_mid = hR_fin.toFinset.filter (fun ρ => ρ.im ≤ T) := by
      ext ρ
      simp only [S_mid, Finset.mem_filter]
      rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      simp only [criticalZeros, Rzeros, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨hre, _, hleT, hz⟩, hgt⟩
        exact ⟨⟨by linarith only [h1c_lt0, hre], by linarith only [hc1, hre], hgt, by linarith only [hleT, hT'_gt], hz⟩, hleT⟩
      · rintro ⟨⟨h1, h2, h3, h4, hz⟩, hleT⟩
        have hre : ρ.re = 1 / 2 := hR_sub_RH ρ (hR_fin.mem_toFinset.mpr ⟨h1, h2, h3, h4, hz⟩)
        exact ⟨⟨hre, by linarith only [hT₁_gt, h3], hleT, hz⟩, h3⟩
    have hsplit_crit :
        (∑ ρ ∈ hcrit.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ) =
          (∑ ρ ∈ S_low, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ) +
          (∑ ρ ∈ S_mid, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ) := by
      rw [← Finset.sum_filter_add_sum_filter_not hcrit.toFinset (fun ρ => ρ.im ≤ T₁)]
      congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext ρ; simp [S_mid]
    have hsplit_R :
        (∑ ρ ∈ hR_fin.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ) =
          (∑ ρ ∈ S_mid, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ) +
          (∑ ρ ∈ S_top, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ) := by
      rw [← Finset.sum_filter_add_sum_filter_not hR_fin.toFinset (fun ρ => ρ.im ≤ T), ← hmid_eq]
      congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext ρ; simp [S_top]
    have hident :
        (∑ ρ ∈ hcrit.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ) =
          (∑ ρ ∈ S_low, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ) +
          (∑ ρ ∈ hR_fin.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ) -
          (∑ ρ ∈ S_top, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ) := by
      rw [hsplit_crit, hsplit_R]; ring
    rw [hident]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) ?_)
    · -- S_low ⊆ hfin_low.toFinset
      have hsub_low : S_low ⊆ hfin_low.toFinset := by
        intro ρ hρ
        simp only [S_low, Finset.mem_filter] at hρ
        rw [Set.Finite.mem_toFinset] at hρ ⊢
        exact ⟨hρ.1.1, hρ.1.2.1, hρ.2, hρ.1.2.2.2⟩
      calc ‖∑ ρ ∈ S_low, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ‖
          ≤ ∑ ρ ∈ S_low, ‖(OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ‖ := norm_sum_le _ _
        _ = ∑ ρ ∈ S_low, OMA.S_mo_515349.multiplicity ρ * y ^ ((1 : ℝ) / 2) := by
            refine Finset.sum_congr rfl fun ρ hρ => ?_
            have hre : ρ.re = 1 / 2 := (hcrit.mem_toFinset.mp (Finset.mem_filter.mp hρ).1).1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
              Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hre]
        _ ≤ ∑ ρ ∈ hfin_low.toFinset, OMA.S_mo_515349.multiplicity ρ * y ^ ((1 : ℝ) / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_low (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (by positivity))
        _ = Klow_mass * y ^ ((1 : ℝ) / 2) := by rw [← Finset.sum_mul]
    · -- S_top ⊆ hZ.toFinset
      have hsub_top : S_top ⊆ hZ.toFinset := by
        intro ρ hρ
        simp only [S_top, Finset.mem_filter] at hρ
        rw [Set.Finite.mem_toFinset] at hρ ⊢
        exact ⟨by linarith only [h1c_ge, hρ.1.1], by linarith only [hc2, hρ.1.2.1],
          by linarith only [hρ.2], by linarith only [hT'_lt, hρ.1.2.2.2.1], hρ.1.2.2.2.2⟩
      calc ‖∑ ρ ∈ S_top, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ‖
          ≤ ∑ ρ ∈ S_top, ‖(OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ‖ := norm_sum_le _ _
        _ = ∑ ρ ∈ S_top, OMA.S_mo_515349.multiplicity ρ * y ^ ((1 : ℝ) / 2) := by
            refine Finset.sum_congr rfl fun ρ hρ => ?_
            have hre : ρ.re = 1 / 2 := hR_sub_RH ρ (Finset.mem_filter.mp hρ).1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
              Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hre]
        _ ≤ ∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ * y ^ ((1 : ℝ) / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_top (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (by positivity))
        _ = (∑ ρ ∈ hZ.toFinset, OMA.S_mo_515349.multiplicity ρ) * y ^ ((1 : ℝ) / 2) := by rw [← Finset.sum_mul]
        _ ≤ (C₂ * Real.log T) * y ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hZ_count (by positivity)
  -- Bound the rectangle integral sum via the 4 edges
  have hnorm_R :
      2 * Real.pi * ‖∑ ρ ∈ hR_fin.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ‖ ≤
        ‖∫ x in (1 - c)..c, (deriv riemannZeta ((x : ℂ) + (T₁ : ℂ) * I) /
          riemannZeta ((x : ℂ) + (T₁ : ℂ) * I)) * (y : ℂ) ^ ((x : ℂ) + (T₁ : ℂ) * I)‖ +
        ‖∫ x in (1 - c)..c, (deriv riemannZeta ((x : ℂ) + (T' : ℂ) * I) /
          riemannZeta ((x : ℂ) + (T' : ℂ) * I)) * (y : ℂ) ^ ((x : ℂ) + (T' : ℂ) * I)‖ +
        ‖∫ t in T₁..T', (deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
          riemannZeta ((c : ℂ) + (t : ℂ) * I)) * (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ +
        ‖∫ t in T₁..T', (deriv riemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) /
          riemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) * (y : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
    have h1 := congrArg norm hres
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      norm_I, mul_one] at h1
    rw [← h1]
    calc ‖(∫ x in (1 - c)..c, _) - (∫ x in (1 - c)..c, _) +
            I * (∫ t in T₁..T', _) - I * (∫ t in T₁..T', _)‖
        ≤ ‖(∫ x in (1 - c)..c, _) - (∫ x in (1 - c)..c, _) + I * (∫ t in T₁..T', _)‖ +
          ‖I * (∫ t in T₁..T', _)‖ := norm_sub_le _ _
      _ ≤ ‖(∫ x in (1 - c)..c, _) - (∫ x in (1 - c)..c, _)‖ +
          ‖I * (∫ t in T₁..T', _)‖ + ‖I * (∫ t in T₁..T', _)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖∫ x in (1 - c)..c, _‖ + ‖∫ x in (1 - c)..c, _‖ +
          ‖I * (∫ t in T₁..T', _)‖ + ‖I * (∫ t in T₁..T', _)‖ := by
          gcongr; exact norm_sub_le _ _
      _ = _ := by simp [norm_mul]
  -- Bottom edge bound: ≤ 3 * exp 1 * M₁ * y
  have hyc : y ^ c ≤ Real.exp 1 * y := by
    have h1 : y ^ c = y * y ^ (1 / Real.log (3 * y)) := by
      dsimp only [c]; rw [Real.rpow_add hy_pos, Real.rpow_one]
    rw [h1, mul_comm (Real.exp 1) y]
    gcongr
    rw [Real.rpow_def_of_pos hy_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [mul_one_div, div_le_one (zero_lt_one.trans hlog3y)]
    exact Real.log_le_log hy_pos (by linarith)
  have hbot_int :
      ‖∫ x in (1 - c)..c, (deriv riemannZeta ((x : ℂ) + (T₁ : ℂ) * I) /
          riemannZeta ((x : ℂ) + (T₁ : ℂ) * I)) * (y : ℂ) ^ ((x : ℂ) + (T₁ : ℂ) * I)‖ ≤
        3 * Real.exp 1 * M₁ * y := by
    have hpt : ∀ x ∈ Set.Ioc (1 - c) c,
        ‖(deriv riemannZeta ((x : ℂ) + (T₁ : ℂ) * I) /
          riemannZeta ((x : ℂ) + (T₁ : ℂ) * I)) * (y : ℂ) ^ ((x : ℂ) + (T₁ : ℂ) * I)‖ ≤
          M₁ * (Real.exp 1 * y) := by
      intro x hx
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
      exact mul_le_mul (hbot_bound x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        ((Real.rpow_le_rpow_of_exponent_le hy_gt1.le hx.2).trans hyc) (by positivity) hM₁.le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - c) (b := c)
      (C := M₁ * (Real.exp 1 * y)) (fun x hx => by
        rw [Set.uIoc_of_le h1c_lt_c.le] at hx; exact hpt x hx)
    rw [abs_of_nonneg (sub_nonneg.mpr h1c_lt_c.le)] at hle
    have hlen : c - (1 - c) ≤ 3 := by linarith
    calc _ ≤ M₁ * (Real.exp 1 * y) * (c - (1 - c)) := hle
      _ ≤ M₁ * (Real.exp 1 * y) * 3 := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 3 * Real.exp 1 * M₁ * y := by ring
  -- Top, right, left edge bounds
  have htop_int := top_edge_bound hC₂ hT4 hT'_gt hT'_lt hy_gt1 hZ_count hZ_pf hδ_pos hgap
  have hright_int := right_edge_bound hB hK hK_bound hy_gt1 hy_not_int hT₁_lt_T'.le hm_pp hm_le_2y hm_sum
  have hleft_int := left_edge_bound hC₂ hK hK_bound hfunc hy_gt1 hT₁_gt hT₁_lt hT₁_lt_T' (by linarith)
  -- Elementary log comparisons to collapse all terms into the 3 target terms
  have hlog3y_le : Real.log (3 * y) ≤ 2 * Real.log T := by
    have h3y_le : 3 * y ≤ T ^ (2 : ℕ) := by nlinarith
    have := Real.log_le_log (by positivity) h3y_le
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hloglog3y_le : Real.log (Real.log (3 * y)) ≤ 2 * Real.log (Real.log T) := by
    have h1 : Real.log (Real.log (3 * y)) ≤ Real.log (2 * Real.log T) :=
      Real.log_le_log (zero_lt_one.trans hlog3y) hlog3y_le
    rw [Real.log_mul (by norm_num) hlogT_pos.ne'] at h1
    have hlog2_le : Real.log 2 ≤ Real.log (Real.log T) := by
      have : Real.log 2 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith
    linarith
  have hlogT'_le : Real.log T' ≤ 2 * Real.log T := by
    have hle : T' ≤ T ^ (2 : ℕ) := by nlinarith
    have := Real.log_le_log (by linarith) hle
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlog_delta_le : Real.log (1 + 3 / δ) ≤ (2 + Real.log (1 + 6 * (C₂ + 1))) * Real.log (Real.log T) := by
    have hval : 1 + 3 / δ = 1 + 6 * (C₂ + 1) * Real.log T := by
      dsimp only [δ]; field_simp; ring
    rw [hval]
    have hlogT_ge1 : 1 ≤ Real.log T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hle : 1 + 6 * (C₂ + 1) * Real.log T ≤ (1 + 6 * (C₂ + 1)) * Real.log T := by nlinarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) hlogT_pos.ne'] at h1
    have hlogC_nn : 0 ≤ Real.log (1 + 6 * (C₂ + 1)) := Real.log_nonneg (by linarith)
    nlinarith
  -- Key denominator comparisons when dividing by p = q * y
  have hy_div_p : y / (p : ℝ) = 1 / (q : ℝ) := by
    dsimp only [y]; field_simp
  have h1_div_p : 1 / (p : ℝ) ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hq_pos hqp_r.le
  have hsqrt_div_p : y ^ ((1 : ℝ) / 2) / (p : ℝ) ≤ 1 / (q : ℝ) := by
    have hle : y ^ ((1 : ℝ) / 2) ≤ y := by
      calc y ^ ((1 : ℝ) / 2) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy_gt1.le (by norm_num)
        _ = y := Real.rpow_one y
    calc y ^ ((1 : ℝ) / 2) / (p : ℝ) ≤ y / (p : ℝ) := by gcongr
      _ = 1 / (q : ℝ) := hy_div_p
  have hp_logy_ge : |(p : ℝ) - (q : ℝ)| ≤ (p : ℝ) * Real.log y := by
    rw [abs_of_pos (sub_pos.mpr hqp_r)]
    exact sub_le_mul_log_div hq_pos hqp_r
  have h1_div_plogy : 1 / ((p : ℝ) * Real.log y) ≤ 1 / |(p : ℝ) - (q : ℝ)| :=
    one_div_le_one_div_of_le (abs_pos.mpr (sub_ne_zero.mpr hqp_r.ne')) hp_logy_ge
  have hy_div_plogy : y / ((p : ℝ) * Real.log y) ≤
      2 / |(p : ℝ) - (q : ℝ)| + 1 / (Real.log 2 * (q : ℝ)) := by
    have hlogy_pos : 0 < Real.log y := Real.log_pos hy_gt1
    by_cases h2q : (p : ℝ) ≤ 2 * (q : ℝ)
    · have hlogy_ge : |(p : ℝ) - (q : ℝ)| / (2 * (q : ℝ)) ≤ Real.log y := by
        have h2 : |(p : ℝ) - (q : ℝ)| ≤ 2 * (q : ℝ) * Real.log y :=
          hp_logy_ge.trans (mul_le_mul_of_nonneg_right h2q hlogy_pos.le)
        exact (div_le_iff₀ (by positivity)).mpr (h2.trans_eq (mul_comm _ _))
      have hle : y / ((p : ℝ) * Real.log y) ≤ 2 / |(p : ℝ) - (q : ℝ)| := by
        have hpos_d : 0 < |(p : ℝ) - (q : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hqp_r.ne')
        rw [show y / ((p : ℝ) * Real.log y) = 1 / ((q : ℝ) * Real.log y) by dsimp only [y]; field_simp]
        rw [div_le_div_iff₀ (by positivity) hpos_d]
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mp hlogy_ge
        linarith only [hmul]
      exact le_add_of_le_of_nonneg hle (by positivity)
    · have h2q_lt : 2 * (q : ℝ) < (p : ℝ) := lt_of_not_ge h2q
      have hy2 : 2 ≤ y := (le_div_iff₀ hq_pos).mpr h2q_lt.le
      have hlogy_ge : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy2
      have hle : y / ((p : ℝ) * Real.log y) ≤ 1 / (Real.log 2 * (q : ℝ)) := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [show y / ((p : ℝ) * Real.log y) = 1 / ((q : ℝ) * Real.log y) by dsimp only [y]; field_simp]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hlogy_ge hq_pos.le
        linarith only [hmul]
      exact le_add_of_nonneg_of_le (by positivity) hle
  have hm_term_eq : y * Real.log (m : ℝ) / |y - (m : ℝ)| / (p : ℝ) =
      Real.log (m : ℝ) / |(p : ℝ) - ((m * q : ℕ) : ℝ)| := by
    have hq_abs : |y - (m : ℝ)| * (q : ℝ) = |(p : ℝ) - ((m * q : ℕ) : ℝ)| := by
      rw [← abs_of_pos hq_pos, ← abs_mul]
      congr 1; dsimp only [y]; push_cast; field_simp
    have hne : |y - (m : ℝ)| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (hy_not_int m))
    have hne2 : |(p : ℝ) - ((m * q : ℕ) : ℝ)| ≠ 0 := by rw [← hq_abs]; exact mul_ne_zero hne hq_pos.ne'
    dsimp only [y] at hq_abs ⊢
    rw [div_div, ← hq_abs]
    field_simp
  -- Assemble final inequality
  have hsum_eq :
      (∑ ρ ∈ hcrit.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * ((p : ℂ) ^ ρ / (q : ℂ) ^ ρ)) =
      (∑ ρ ∈ hcrit.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ) :=
    Finset.sum_congr rfl fun ρ _ => by rw [hcpow_ratio ρ]
  rw [hsum_eq]
  -- Bound ‖∑ Rzeros‖ / p
  have hlogT_ge1 : 1 ≤ Real.log T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hbound4 := hnorm_R.trans (add_le_add (add_le_add (add_le_add hbot_int htop_int) hright_int) hleft_int)
  have hm_term_eq' : y * Real.log (m : ℝ) / |y - (m : ℝ)| / (p : ℝ) =
      Real.log (m : ℝ) / |(p : ℝ) - (m : ℝ) * (q : ℝ)| := by
    simpa [Nat.cast_mul] using hm_term_eq
  have hR_div_p' := assemble_four_edges hB hC₂ hK hM₁ hp_pos hq_pos hy_gt1 hT16
    hlogT_ge1 hloglogT_ge2 hlog3y hlog3y_le hloglog3y_le hlogT'_le hlog_delta_le
    hy_div_p h1_div_p h1_div_plogy hy_div_plogy hm_term_eq' hbound4
  have hR_div_p :
      ‖∑ ρ ∈ hR_fin.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ‖ / (p : ℝ) ≤
        ((3 * Real.exp 1 * M₁ +
          (4 * Real.exp 1 * C₂ * (2 + Real.log (1 + 6 * (C₂ + 1))) + 2 * Real.exp 1 * C₂ / Real.log 2) +
          (4 * Real.exp 1 * K / Real.log 2 + 64 * B) +
          (4 * K / Real.log 2 + 2 * C₂)) / (2 * Real.pi)) * (Real.log T * Real.log (Real.log T) / (q : ℝ)) +
        ((2 * Real.exp 1 * C₂ + 10) / (2 * Real.pi)) * (Real.log T / |(p : ℝ) - (q : ℝ)|) +
        (16 / (2 * Real.pi)) * (Real.log (m : ℝ) / |(p : ℝ) - ((m * q : ℕ) : ℝ)|) := by
    simpa [Nat.cast_mul] using hR_div_p'
  -- Final combination with Klow_mass and (T, T'] zeros
  have hloglogT_ge1 : 1 ≤ Real.log (Real.log T) := by linarith only [hloglogT_ge2]
  have hlow_term : Klow_mass * y ^ ((1 : ℝ) / 2) / (p : ℝ) ≤
      Klow_mass * (Real.log T * Real.log (Real.log T) / (q : ℝ)) := by
    rw [mul_div_assoc]
    have h1 : y ^ ((1 : ℝ) / 2) / (p : ℝ) ≤ Real.log T * Real.log (Real.log T) / (q : ℝ) := by
      refine hsqrt_div_p.trans ?_
      have : (1 : ℝ) ≤ Real.log T * Real.log (Real.log T) := by nlinarith only [hlogT_ge1, hloglogT_ge1]
      gcongr
    exact mul_le_mul_of_nonneg_left h1 hKlow_nn
  have htop_zeros_term : (C₂ * Real.log T) * y ^ ((1 : ℝ) / 2) / (p : ℝ) ≤
      C₂ * (Real.log T * Real.log (Real.log T) / (q : ℝ)) := by
    calc (C₂ * Real.log T) * y ^ ((1 : ℝ) / 2) / (p : ℝ)
        = C₂ * Real.log T * (y ^ ((1 : ℝ) / 2) / (p : ℝ)) := by ring
      _ ≤ C₂ * Real.log T * (1 / (q : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_div_p (by positivity)
      _ = C₂ * (Real.log T * 1 / (q : ℝ)) := by ring
      _ ≤ C₂ * (Real.log T * Real.log (Real.log T) / (q : ℝ)) := by gcongr
  have htotal_div := div_le_div_of_nonneg_right hdiff_sum hp_pos.le
  rw [add_div, add_div] at htotal_div
  have hstep := htotal_div.trans (add_le_add (add_le_add hlow_term hR_div_p) htop_zeros_term)
  have hT1_nn : 0 ≤ Real.log T * Real.log (Real.log T) / (q : ℝ) := by positivity
  have hT2_nn : 0 ≤ Real.log T / |(p : ℝ) - (q : ℝ)| := by positivity
  have hT3_nn : 0 ≤ Real.log (m : ℝ) / |(p : ℝ) - ((m * q : ℕ) : ℝ)| :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hm_pp.one_lt.le)) (abs_nonneg _)
  have hcoeff1 : c1 ≤ C_total := by dsimp only [C_total]; linarith only [hc2_nn, hc3_nn]
  have hcoeff2 : c2 ≤ C_total := by dsimp only [C_total]; linarith only [hc1_nn, hc3_nn]
  have hcoeff3 : c3 ≤ C_total := by dsimp only [C_total]; linarith only [hc1_nn, hc2_nn]
  calc ‖∑ ρ ∈ hcrit.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * (y : ℂ) ^ ρ‖ / (p : ℝ)
      ≤ c1 * (Real.log T * Real.log (Real.log T) / (q : ℝ)) +
        c2 * (Real.log T / |(p : ℝ) - (q : ℝ)|) +
        c3 * (Real.log (m : ℝ) / |(p : ℝ) - ((m * q : ℕ) : ℝ)|) := by
        dsimp only [c1, c2, c3]
        linarith only [hstep]
    _ ≤ C_total * (Real.log T * Real.log (Real.log T) / (q : ℝ)) +
        C_total * (Real.log T / |(p : ℝ) - (q : ℝ)|) +
        C_total * (Real.log (m : ℝ) / |(p : ℝ) - ((m * q : ℕ) : ℝ)|) := by
        gcongr
    _ = C_total * (Real.log T * Real.log (Real.log T) / (q : ℝ) +
          Real.log T / |(p : ℝ) - (q : ℝ)| +
          Real.log (m : ℝ) / |(p : ℝ) - ((m * q : ℕ) : ℝ)|) := by ring

end OMA.R_mo_515349_R1_H1_R1

