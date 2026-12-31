import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1
import Mathlib

/-
Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1.R1.H2: the L-series of an elliptic curve over Q is absolutely summable at s = 3.
Credit: @GoodBadBitcoin for this step file; the mathematical content is not mine.

The body below is the merged proof of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1
(absolute summability of the L-series of an elliptic curve over Q on Re s > 3/2) by @yhay81 and
@alex036, file proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1.lean in this repository,
unchanged except for the import line and the final theorem, which specialises it to s = 3.
-/


/-!
# Absolute convergence for rational elliptic curves on `Re s > 3/2`

Credit: @yhay81 (Stepanov estimate and rational-prime Euler-product majorant),
@alex036 (adaptation to this target). Distributed under the Apache License 2.0.
Adapted from HasseWeil.exists_hasAnalyticContinuation_rat.R1.H1 (PR 31794).
Source: https://github.com/lefttosolve2/open-math-agents/blob/6964e14170378518bcaf9897d5b380033ae1a749/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H1.lean

This specialization uses the estimate at the real part of the complex
argument. The real and complex Dirichlet series have the same absolute
convergence there.

The proof of real absolute convergence for each rational Weierstrass curve has four parts.
1. **Local Euler factor coefficient bounds (`PowerSeries.invOfUnit`):**
   - Trivial bound: if `|a| ≤ p`, the inverse of `1 - a T + p T^2` has `|u_k| ≤ (k + 1) * p^k`.
   - Weak Hasse bound: if `|a| ≤ M * √p` (`M ≥ 1`), then `|u_k| ≤ ((M + 1) * √p)^k`.
2. **Trivial affine point-count bound:** For any `W : WeierstrassCurve κ` over any finite field `κ`
   of cardinality `p`, each `x : κ` admits at most 2 solutions `y` to `W.Equation x y`, so
   `1 ≤ Nat.card W.toAffine.Point ≤ 2 * p + 1` and `|p + 1 - Nat.card W.toAffine.Point| ≤ p`.
3. **Stepanov's polynomial method (weak Hasse bound for `p ≥ 900`):**
   - For any finite field `κ` of prime cardinality `p ≥ 900` and any cubic `f : κ[X]` of degree `3`,
     constructing a nonzero `Q(X) = A(X) + B(X) * f(X)^((p - 1)/2)` with `K = ⌊√p⌋`, `L = ⌊p/4⌋`,
     `M = 2K - 26 < p` vanishing to order `M` on `S_ε = {x | (f.eval x)^((p-1)/2) = ε}` (using
     ordinary `Polynomial.derivative` since `M < p`) yields `2 * M * |S_ε| ≤ M * p + 28 * p`.
   - Completing the square in `y` turns `W.Equation x y` into `u^2 = f(x)` with `f.natDegree = 3`
     and at most `3` singular points, giving `|p + 1 - Nat.card W.toAffine.Point| ≤ 35 * √p`.
4. **Euler product over `HeightOneSpectrum (𝓞 ℚ)`:**
   - Via `Rat.HeightOneSpectrum.primesEquiv`, `padicIntEquiv`, and `PadicInt.residueField`,
     each local Euler factor has prime base `p`, `E.LFunction` is multiplicative, and
     `E.LFunction (p^k)` equals the `k`-th coefficient of the `p`-adic local power series.
   - Majorizing finite partial sums of `∑ |E.LFunction n| / n^σ` by the Euler product shows
     `LSeriesSummable ((↑) ∘ E.LFunction) σ` for every real `σ > 3 / 2`.

The earlier proof of this target by @carterleffen (PR 4069) establishes the
stronger assertion for arbitrary number fields.
-/

namespace HasseWeilR1H1

open Polynomial Finset BigOperators
open scoped Classical

/- ### Part 1: Coefficient bounds for `PowerSeries.invOfUnit` -/

private lemma coeff_invOfUnit_one (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ 1 := by
  have hmul : (1 : PowerSeries ℤ) * PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [one_mul] at hmul
  rw [hmul]
  cases k with
  | zero => simp
  | succ m => simp

private lemma coeff_invOfUnit_one_sub_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) = 1 := by
  set g := PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 - PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    omega

private lemma coeff_invOfUnit_one_add_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1) = (-1 : ℤ) ^ k := by
  set g := PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 + PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    rw [ih] at hc
    rw [pow_succ]
    linarith

private lemma coeff_invOfUnit_quad_rec (a q : ℤ) :
    let φ : PowerSeries ℤ := ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)
    let g := PowerSeries.invOfUnit φ 1
    PowerSeries.coeff 0 g = 1 ∧
    PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro φ g
  have hφ : φ = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    dsimp only [φ]
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C]
    simp
  have hconst : PowerSeries.constantCoeff φ = 1 := by
    rw [hφ]; simp
  have hmul : φ * g = 1 := PowerSeries.mul_invOfUnit φ 1 hconst
  have hg0 : PowerSeries.coeff 0 g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit φ 1
  have hX2 : ∀ n : ℕ, PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * g) = PowerSeries.coeff n g := by
    intro n
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hX2_1 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * g) = 0 := by
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  have hg1 : PowerSeries.coeff 1 g = a := by
    have hc := congrArg (PowerSeries.coeff 1) hmul
    rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2_1,
      PowerSeries.coeff_one] at hc
    simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, add_zero, hg0, mul_one] at hc
    omega
  refine ⟨hg0, hg1, fun k => ?_⟩
  have hc := congrArg (PowerSeries.coeff (k + 2)) hmul
  rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2 k,
    PowerSeries.coeff_one] at hc
  simp only [show k + 2 ≠ 0 by omega, ↓reduceIte] at hc
  linarith

private lemma quad_seq_eq_sum_roots {u : ℕ → ℤ} {a q : ℤ} {α β : ℂ}
    (hu0 : u 0 = 1) (hu1 : u 1 = a) (hrec : ∀ k, u (k + 2) = a * u (k + 1) - q * u k)
    (hsum : α + β = (a : ℂ)) (hprod : α * β = (q : ℂ)) :
    ∀ k : ℕ, (u k : ℂ) = ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hu0]
    | 1 =>
      rw [hu1, Finset.sum_range_succ, Finset.sum_range_one]
      simp [← hsum, add_comm]
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hcast : (u (m + 2) : ℂ) = (a : ℂ) * (u (m + 1) : ℂ) - (q : ℂ) * (u m : ℂ) := by
        exact_mod_cast hrec m
      rw [hcast, hm1, hm0, ← hsum, ← hprod]
      have h1 : α * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
          ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]; ring
      have h2 : β * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
          β ^ (m + 2) + α * β * ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        simp only [pow_zero, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        · rw [pow_succ]; ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : m + 1 - (j + 1) = m - j := by omega
          rw [hsub, pow_succ]; ring
      have h3 : ∑ j ∈ Finset.range (m + 3), α ^ j * β ^ (m + 2 - j) =
          β ^ (m + 2) + ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : m + 2 - (j + 1) = m + 1 - j := by omega
        rw [hsub]
      rw [add_mul, h1, h2, h3]
      ring

private lemma quad_seq_bound_trivial {u : ℕ → ℤ} {a : ℤ} {p : ℕ}
    (hp : 1 ≤ p) (ha : |a| ≤ (p : ℤ))
    (hu0 : u 0 = 1) (hu1 : u 1 = a) (hrec : ∀ k, u (k + 2) = a * u (k + 1) - (p : ℤ) * u k)
    (k : ℕ) :
    |(u k : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have haR : |(a : ℝ)| ≤ (p : ℝ) := by exact_mod_cast ha
  have hex : ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = ((p : ℤ) : ℂ) ∧
      ‖α‖ ≤ (p : ℝ) ∧ ‖β‖ ≤ (p : ℝ) := by
    by_cases hdisc : (a : ℝ) ^ 2 ≤ 4 * (p : ℝ)
    · let d : ℝ := Real.sqrt (4 * (p : ℝ) - (a : ℝ) ^ 2)
      have hd_sq : d ^ 2 = 4 * (p : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt (by linarith)
      let α : ℂ := ((a : ℝ) / 2 : ℝ) + Complex.I * ((d / 2 : ℝ) : ℂ)
      let β : ℂ := ((a : ℝ) / 2 : ℝ) - Complex.I * ((d / 2 : ℝ) : ℂ)
      have hα_re : α.re = (a : ℝ) / 2 := by simp [α]
      have hα_im : α.im = d / 2 := by simp [α]
      have hβ_re : β.re = (a : ℝ) / 2 := by simp [β]
      have hβ_im : β.im = -(d / 2) := by simp [β]
      have hnorm_sq : ‖α‖ ^ 2 = (p : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply, hα_re, hα_im]
        nlinarith [hd_sq]
      have hnorm_sqβ : ‖β‖ ^ 2 = (p : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply, hβ_re, hβ_im]
        nlinarith [hd_sq]
      have hα_le : ‖α‖ ≤ (p : ℝ) := by
        nlinarith [norm_nonneg α, hnorm_sq, hpR]
      have hβ_le : ‖β‖ ≤ (p : ℝ) := by
        nlinarith [norm_nonneg β, hnorm_sqβ, hpR]
      refine ⟨α, β, ?_, ?_, hα_le, hβ_le⟩
      · apply Complex.ext <;> simp [hα_re, hβ_re, hα_im, hβ_im]
      · apply Complex.ext
        · simp only [Complex.mul_re, hα_re, hβ_re, hα_im, hβ_im, Int.cast_natCast,
            Complex.natCast_re]
          nlinarith [hd_sq]
        · simp only [Complex.mul_im, hα_re, hβ_re, hα_im, hβ_im, Complex.intCast_im]
          ring
    · push Not at hdisc
      let d : ℝ := Real.sqrt ((a : ℝ) ^ 2 - 4 * (p : ℝ))
      have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
      have hd_sq : d ^ 2 = (a : ℝ) ^ 2 - 4 * (p : ℝ) := Real.sq_sqrt (by linarith)
      have hd_le : d ≤ |(a : ℝ)| := by
        have hsq : d ^ 2 ≤ |(a : ℝ)| ^ 2 := by
          rw [sq_abs, hd_sq]; linarith
        nlinarith [abs_nonneg (a : ℝ)]
      let αR : ℝ := ((a : ℝ) + d) / 2
      let βR : ℝ := ((a : ℝ) - d) / 2
      have hαR : |αR| ≤ (p : ℝ) := by
        have h1 : |αR| ≤ (|(a : ℝ)| + |d|) / 2 := by
          dsimp [αR]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
        rw [abs_of_nonneg hd_nn] at h1
        linarith
      have hβR : |βR| ≤ (p : ℝ) := by
        have h1 : |βR| ≤ (|(a : ℝ)| + |d|) / 2 := by
          dsimp [βR]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
        rw [abs_of_nonneg hd_nn] at h1
        linarith
      refine ⟨(αR : ℂ), (βR : ℂ), ?_, ?_, ?_, ?_⟩
      · apply Complex.ext
        · simp [αR, βR]; ring
        · simp
      · apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Int.cast_natCast,
            Complex.natCast_re, mul_zero, sub_zero]
          dsimp [αR, βR]; nlinarith [hd_sq]
        · simp
      · simpa [Complex.norm_real] using hαR
      · simpa [Complex.norm_real] using hβR
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := hex
  have hformula := quad_seq_eq_sum_roots hu0 hu1 hrec hsum hprod k
  have hnorm_eq : |(u k : ℝ)| = ‖(u k : ℂ)‖ := by
    rw [Complex.norm_intCast]
  rw [hnorm_eq, hformula]
  calc
    ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖
        ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (k + 1), (p : ℝ) ^ k := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow]
          calc
            ‖α‖ ^ j * ‖β‖ ^ (k - j)
                ≤ (p : ℝ) ^ j * (p : ℝ) ^ (k - j) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα j)
                    (pow_le_pow_left₀ (norm_nonneg _) hβ (k - j))
                    (pow_nonneg (norm_nonneg _) _) (pow_nonneg (by linarith) _)
            _ = (p : ℝ) ^ (j + (k - j)) := (pow_add _ _ _).symm
            _ = (p : ℝ) ^ k := by rw [Nat.add_sub_cancel' hjk]
    _ = ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by simp


private lemma card_equation_fiber_le_two {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) (x : κ) :
    (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card ≤ 2 := by
  let S : Finset κ := Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have heq₀ : y₀ ^ 2 + W.a₁ * x * y₀ + W.a₃ * y₀ =
        x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (W.toAffine.equation_iff x y₀).mp (Finset.mem_filter.mp hy₀).2
    have hsub : S ⊆ {y₀, -y₀ - W.a₁ * x - W.a₃} := by
      intro y hy
      have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
          x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
        (W.toAffine.equation_iff x y).mp (Finset.mem_filter.mp hy).2
      have hprod : (y - y₀) * (y + y₀ + W.a₁ * x + W.a₃) = 0 := by
        linear_combination heq - heq₀
      rcases mul_eq_zero.mp hprod with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by linear_combination h2)))
    calc S.card ≤ ({y₀, -y₀ - W.a₁ * x - W.a₃} : Finset κ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · change S.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma card_point_eq_one_add {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) :
    Nat.card W.toAffine.Point =
      1 + (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)).card := by
  classical
  have heq : Nat.card W.toAffine.Point =
      Nat.card (Option {xy : κ × κ // W.toAffine.Nonsingular xy.1 xy.2}) :=
    Nat.card_congr W.toAffine.nonsingularPointEquiv
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  omega

private lemma trivial_trace_bound {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) :
    |(Fintype.card κ : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)| ≤ (Fintype.card κ : ℤ) := by
  classical
  rw [card_point_eq_one_add W]
  have hsub : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)) ⊆
      (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)) := by
    intro xy hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2.1⟩
  have hle_eq : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)).card ≤
      2 * Fintype.card κ := by
    have hcard_eq : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)).card =
        ∑ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) ?_ ?_ ?_
      · intro xy hxy
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2⟩⟩
      · intro a _ b _ h
        cases a; cases b; simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro s hs
        refine ⟨(s.1, s.2), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩
    rw [hcard_eq]
    calc ∑ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card
        ≤ ∑ _x : κ, 2 := Finset.sum_le_sum fun x _ => card_equation_fiber_le_two W x
      _ = 2 * Fintype.card κ := by simp [mul_comm]
  have hns_le : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)).card ≤
      2 * Fintype.card κ := (Finset.card_le_card hsub).trans hle_eq
  rw [abs_le]
  omega


open NumberField IsDedekindDomain in
private lemma residueField_card_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

open NumberField IsDedekindDomain in
private lemma localPowerSeries_coeff_bounds (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
    let g : PowerSeries ℤ :=
      (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
    ∀ k : ℕ, |((PowerSeries.coeff k g : ℤ) : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by
  classical
  intro p g
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have hp1 : 1 ≤ p := hp.one_le
  have hpR1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let κ := IsLocalRing.ResidueField R
  have hcard_nat : Nat.card κ = p := residueField_card_eq_prime v
  have hfin : Finite κ := Nat.finite_of_card_ne_zero (hcard_nat.symm ▸ hp.ne_zero)
  let : Fintype κ := Fintype.ofFinite κ
  have hcard_fin : Fintype.card κ = p := by rw [← Nat.card_eq_fintype_card, hcard_nat]
  have htriv_one : ∀ k : ℕ, (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by
    intro k
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h2 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ hpR1
    nlinarith
  have hg_eq : g = PowerSeries.invOfUnit
      (((E.baseChange K).localPolynomial R : ℤ[X]) : PowerSeries ℤ) 1 := rfl
  rw [hg_eq]
  unfold WeierstrassCurve.localPolynomial
  split_ifs with hgood hsplit hmult
  · let W' := (E.baseChange K).minimal R
    let a : ℤ := (p : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
    have hq_eq : (Nat.card (IsLocalRing.ResidueField R) : ℤ) = (p : ℤ) := by
      exact_mod_cast hcard_nat
    have hpoly_eq : (1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
        (Nat.card (W'.reduction R).toAffine.Point : ℤ)) * X +
        C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 : ℤ[X]) =
        1 - C a * X + C (p : ℤ) * X ^ 2 := by
      dsimp only [a]
      rw [hq_eq]
    have ha_triv : |a| ≤ (p : ℤ) := by
      have ht := trivial_trace_bound (W'.reduction R)
      rw [hcard_fin] at ht
      exact ht
    have hrec := coeff_invOfUnit_quad_rec a (p : ℤ)
    let u : ℕ → ℤ := fun k =>
      PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 - C a * X + C (p : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ)) 1)
    rw [hpoly_eq]
    intro k
    exact quad_seq_bound_trivial (u := u) hp1 ha_triv hrec.1 hrec.2.1 hrec.2.2 k
  · intro k
    have hc : ((PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 - X : ℤ[X]) : PowerSeries ℤ)) 1) : ℤ) : ℝ) = 1 := by
      have hcast : ((1 - X : ℤ[X]) : PowerSeries ℤ) = 1 - PowerSeries.X := by simp
      rw [hcast, coeff_invOfUnit_one_sub_X]; simp
    rw [hc, abs_one]
    exact htriv_one k
  · intro k
    have hc : |((PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 + X : ℤ[X]) : PowerSeries ℤ)) 1) : ℤ) : ℝ)| = 1 := by
      have hcast : ((1 + X : ℤ[X]) : PowerSeries ℤ) = 1 + PowerSeries.X := by simp
      rw [hcast, coeff_invOfUnit_one_add_X]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hc]
    exact htriv_one k
  · intro k
    have hcast : ((1 : ℤ[X]) : PowerSeries ℤ) = 1 := by simp
    rw [hcast]
    exact (coeff_invOfUnit_one k).trans (htriv_one k)

open NumberField IsDedekindDomain in
private lemma LFunction_rat_props (E : WeierstrassCurve ℚ) :
    E.LFunction.IsMultiplicative ∧
    (∀ p : ℕ, p.Prime → ∀ k : ℕ,
      |(E.LFunction (p ^ k) : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k) := by
  classical
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  let g : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v =>
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let loc : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    ArithmeticFunction.ofPowerSeries (q v) (g v)
  have hloc_eq : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) = loc v := by
    intro v
    unfold WeierstrassCurve.localEulerFactor
    rw [residueField_card_eq_prime v]
  have hL_eq : E.LFunction = ArithmeticFunction.eulerProduct loc := by
    unfold WeierstrassCurve.LFunction
    congr 1; funext v; exact hloc_eq v
  have hg_const : ∀ v, (g v).constantCoeff = 1 := fun v => by
    dsimp [g, WeierstrassCurve.localPowerSeries]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  have hloc_mult : ∀ v, (loc v).IsMultiplicative := fun v =>
    ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow (q v)
      (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow (g v) (hg_const v)
  have hL_mult : E.LFunction.IsMultiplicative := by
    rw [hL_eq]
    exact ArithmeticFunction.isMultiplicative_eulerProduct loc hloc_mult
  have hq_inj : Function.Injective q :=
    Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  have hNorth : Northcott q := by
    refine ⟨fun B => ?_⟩
    exact Set.Finite.preimage hq_inj.injOn (Set.finite_Iic B)
  have hval : ∀ p' : Nat.Primes, ∀ k : ℕ,
      E.LFunction ((p' : ℕ) ^ k) =
        PowerSeries.coeff k (g ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p')) := by
    intro p' k
    set p : ℕ := p'.1
    have hp : p.Prime := p'.2
    let v₀ : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p'
    have hqv₀ : q v₀ = p := by
      dsimp [q, v₀]
      rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p']
    have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q g hg_const (p ^ k)
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp htend
    let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ s₀
    have hs_eq : (∏ v ∈ s, loc v) (p ^ k) = E.LFunction (p ^ k) := by
      rw [hL_eq]
      exact hs₀ s (Finset.subset_insert v₀ s₀)
    rw [← hs_eq]
    have hsplit : ∏ v ∈ s, loc v = loc v₀ * ∏ v ∈ s.erase v₀, loc v := by
      rw [← Finset.mul_prod_erase s loc (Finset.mem_insert_self v₀ s₀)]
    have hother : ∀ (t : Finset (HeightOneSpectrum (𝓞 ℚ))), v₀ ∉ t →
        ∀ m : ℕ, m ∣ p ^ k → (∏ v ∈ t, loc v) m = if m = 1 then 1 else 0 := by
      intro t ht
      induction t using Finset.induction_on with
      | empty =>
        intro m _
        simp [ArithmeticFunction.one_apply]
      | insert v t' hvt' ih =>
        intro m hm
        have hv_ne : v ≠ v₀ := fun h => ht (h ▸ Finset.mem_insert_self v t')
        have hqv_ne : q v ≠ p := fun h => hv_ne (hq_inj (h.trans hqv₀.symm))
        have hqv_prime : (q v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
        have hv₀_not' : v₀ ∉ t' := fun h => ht (Finset.mem_insert_of_mem h)
        rw [Finset.prod_insert hvt', ArithmeticFunction.mul_apply]
        have hterm : ∀ d ∈ m.divisorsAntidiagonal,
            loc v d.1 * (∏ w ∈ t', loc w) d.2 =
              if d = (1, 1) ∧ m = 1 then 1 else 0 := by
          intro d hd
          obtain ⟨hd_mul, hm0⟩ := Nat.mem_divisorsAntidiagonal.mp hd
          have hd2_dvd : d.2 ∣ p ^ k := (Dvd.intro_left d.1 hd_mul).trans hm
          rw [ih hv₀_not' d.2 hd2_dvd]
          by_cases hd2 : d.2 = 1
          · rw [if_pos hd2, mul_one]
            have hd1_eq : d.1 = m := by rw [hd2, mul_one] at hd_mul; exact hd_mul
            by_cases hm1 : m = 1
            · subst hm1
              have hd1 : d.1 = 1 := hd1_eq
              have hd_pair : d = (1, 1) := Prod.ext hd1 hd2
              rw [if_pos ⟨hd_pair, rfl⟩, hd1, ArithmeticFunction.ofPowerSeries_apply_one, hg_const]
            · rw [if_neg (fun h => hm1 h.2)]
              rw [ArithmeticFunction.ofPowerSeries_apply hqv_prime.one_lt, Function.extend_apply']
              · rfl
              · rintro ⟨j, hj⟩
                have hj0 : j ≠ 0 := by
                  intro hj0; subst hj0; rw [pow_zero] at hj; exact hm1 (hd1_eq.symm.trans hj.symm)
                have hqv_dvd_m : q v ∣ m := by
                  rw [← hd1_eq, ← hj]
                  exact dvd_pow_self (q v) hj0
                have hqv_dvd_pk : q v ∣ p ^ k := hqv_dvd_m.trans hm
                have hqv_dvd_p : q v ∣ p := hqv_prime.dvd_of_dvd_pow hqv_dvd_pk
                exact hqv_ne ((Nat.prime_dvd_prime_iff_eq hqv_prime hp).mp hqv_dvd_p)
          · rw [if_neg hd2, mul_zero, if_neg]
            rintro ⟨rfl, _⟩; exact hd2 rfl
        rw [Finset.sum_congr rfl hterm]
        by_cases hm1 : m = 1
        · subst hm1
          rw [if_pos rfl, Finset.sum_eq_single (1, 1)]
          · simp
          · intro d _ hd1; simp [hd1]
          · intro h; exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one 1, one_ne_zero⟩)).elim
        · rw [if_neg hm1]
          exact Finset.sum_eq_zero fun d _ => by simp [hm1]
    rw [hsplit, ArithmeticFunction.mul_apply]
    rw [Finset.sum_eq_single (p ^ k, 1)]
    · rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) 1 (one_dvd _), if_pos rfl, mul_one]
      dsimp [loc]
      rw [hqv₀, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]
    · intro d hd hd_ne
      obtain ⟨hd_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hd
      have hd2_dvd : d.2 ∣ p ^ k := Dvd.intro_left d.1 hd_mul
      rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) d.2 hd2_dvd]
      by_cases hd2 : d.2 = 1
      · exfalso
        rw [hd2, mul_one] at hd_mul
        exact hd_ne (Prod.ext hd_mul hd2)
      · rw [if_neg hd2, mul_zero]
    · intro h
      exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, pow_ne_zero k hp.ne_zero⟩)).elim
  refine ⟨hL_mult, ?_⟩
  · intro p hp k
    let p' : Nat.Primes := ⟨p, hp⟩
    have hqv : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p') : ℕ) = p := by
      rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p']
    rw [show p = (p' : ℕ) from rfl, hval p' k]
    have hb := localPowerSeries_coeff_bounds E
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p') k
    rw [hqv] at hb
    exact hb

private lemma geom_sum_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), r ^ k ≤ 1 + 2 * r := by
  have h1 : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k = 1 - r ^ (N + 1) := by
    have := geom_sum_mul r (N + 1)
    linarith
  have hpow_nn : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
  have h1r : 1 / 2 ≤ 1 - r := by linarith
  have hbound : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k ≤ 1 := by linarith
  have hmul : (1 - r) * (1 + 2 * r) = 1 + r - 2 * r ^ 2 := by ring
  have hquad : 1 ≤ 1 + r - 2 * r ^ 2 := by nlinarith
  have hle : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k ≤ (1 - r) * (1 + 2 * r) := by linarith
  exact le_of_mul_le_mul_left hle (by linarith)

private lemma weighted_geom_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k ≤ 1 / (1 - q) ^ 2 := by
  have h1q : 0 < 1 - q := by linarith
  have htele : (1 - q) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k =
      (∑ k ∈ Finset.range (N + 1), q ^ k) - ((N + 1 : ℕ) : ℝ) * q ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih,
        Finset.sum_range_succ (fun k => q ^ k) (m + 1)]
      push_cast
      rw [pow_succ, pow_succ]
      ring
  have hgeom : (1 - q) * ∑ k ∈ Finset.range (N + 1), q ^ k = 1 - q ^ (N + 1) := by
    have := geom_sum_mul q (N + 1)
    linarith
  have hgeom_le : ∑ k ∈ Finset.range (N + 1), q ^ k ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ h1q, mul_comm, hgeom]
    linarith [pow_nonneg hq0 (N + 1)]
  have htail_nn : 0 ≤ ((N + 1 : ℕ) : ℝ) * q ^ (N + 1) := by positivity
  have hstep : (1 - q) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k ≤ 1 / (1 - q) := by
    linarith
  rw [le_div_iff₀ (pow_pos h1q 2)]
  have h1 : (1 - q) ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k ≤ 1 := by
    have : (1 - q) * (1 / (1 - q)) = 1 := mul_one_div_cancel h1q.ne'
    calc (1 - q) ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k
        = (1 - q) * ((1 - q) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k) := by ring
      _ ≤ (1 - q) * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hstep h1q.le
      _ = 1 := this
  linarith

private lemma isMultiplicative_prod_primePow {f : ArithmeticFunction ℤ}
    (hf : f.IsMultiplicative) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (e : ℕ → ℕ) :
    f (∏ p ∈ P, p ^ e p) = ∏ p ∈ P, f (p ^ e p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [hf.1]
  | insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : q.Prime := hs q hq
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact ((Nat.coprime_primes hp hqp).mpr hne).pow (e p) (e q)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, hf.2 hcop, ih hs]

private lemma LSeriesSummable_of_gt_two_halves (E : WeierstrassCurve ℚ)
    {σ : ℝ} (hσ : (2 : ℝ) < σ) :
    LSeriesSummable ((↑) ∘ E.LFunction) (σ : ℂ) := by
  classical
  obtain ⟨hmult, htriv⟩ := LFunction_rat_props E
  set δ : ℝ := σ - 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hexp_neg : 1 - σ = -(1 + δ) := by dsimp [δ]; ring
  have htend : Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ (-(1 + δ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 + δ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (show 0 < 1 + δ by linarith)).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul 2
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let P₁ : ℕ := max 2 P₀
  have hP₁_small : ∀ p : ℕ, P₁ ≤ p → 2 * (p : ℝ) ^ (-(1 + δ)) ≤ 1 / 2 := fun p hp =>
    (hP₀ p ((le_max_right 2 P₀).trans hp)).le
  -- Summability of n^{-(1+δ)}
  have hpsumm : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + δ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  let SmallP : Finset ℕ := (Finset.range P₁).filter Nat.Prime
  let Csmall : ℝ := ∏ p ∈ SmallP, (1 / (1 - (p : ℝ) ^ (1 - σ)) ^ 2)
  let B : ℝ := Csmall * Real.exp (4 * ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹)
  have hCsmall_pos : 0 ≤ Csmall := by
    refine Finset.prod_nonneg fun p _ => by positivity
  -- Show summability via uniform bound B on finite sums of norms
  have hnorm_summ : Summable (fun n : ℕ => ‖LSeries.term ((↑) ∘ E.LFunction) (σ : ℂ) n‖) := by
    refine summable_of_sum_le (c := B) (fun n => norm_nonneg _) fun s => ?_
    let s' : Finset ℕ := s.filter (fun n => n ≠ 0)
    have hs_eq : ∑ n ∈ s, ‖LSeries.term ((↑) ∘ E.LFunction) (σ : ℂ) n‖ =
        ∑ n ∈ s', |(E.LFunction n : ℝ)| / (n : ℝ) ^ σ := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun n => n ≠ 0)]
      have hzero : ∑ n ∈ s.filter (fun n => ¬ n ≠ 0),
          ‖LSeries.term ((↑) ∘ E.LFunction) (σ : ℂ) n‖ = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn0 : n = 0 := not_not.mp (Finset.mem_filter.mp hn).2
        subst hn0; simp [LSeries.term_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
      rw [LSeries.term_of_ne_zero hn0, Function.comp_apply, norm_div, Complex.norm_intCast,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
    rw [hs_eq]
    let N : ℕ := s'.sup id + 1
    let Pset : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
    -- Factor each n ∈ s' over Pset with exponents in range (N + 1)
    let termP (p k : ℕ) : ℝ := |(E.LFunction (p ^ k) : ℝ)| / (p : ℝ) ^ ((k : ℝ) * σ)
    have htermP_nn : ∀ p k, 0 ≤ termP p k := fun p k =>
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    have hfactor : ∀ n ∈ s',
        n = ∏ p ∈ Pset, p ^ (n.factorization p) ∧
        (∀ p ∈ Pset, n.factorization p ∈ Finset.range (N + 1)) ∧
        |(E.LFunction n : ℝ)| / (n : ℝ) ^ σ = ∏ p ∈ Pset, termP p (n.factorization p) := by
      intro n hn
      have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
      have hn_le : n ≤ N := (Finset.le_sup (f := id) hn).trans (Nat.le_succ _)
      have hsupp : n.primeFactors ⊆ Pset := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
        have hple : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpdvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
      have hprod_eq : ∏ p ∈ Pset, p ^ (n.factorization p) = n := by
        have h1 : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n :=
          Nat.prod_factorization_pow_eq_self hn0
        conv_rhs => rw [← h1]
        refine (Finset.prod_subset hsupp fun p _ hp_not => ?_).symm
        have h0 : n.factorization p = 0 := by
          rw [← Nat.support_factorization] at hp_not
          exact Finsupp.notMem_support_iff.mp hp_not
        rw [h0, pow_zero]
      have hexp_lt : ∀ p ∈ Pset, n.factorization p ∈ Finset.range (N + 1) := by
        intro p hp
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
        have hle1 : n.factorization p < p ^ n.factorization p :=
          Nat.lt_pow_self hpp.one_lt
        have hle2 : p ^ n.factorization p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
        exact Finset.mem_range.mpr (by omega)
      refine ⟨hprod_eq.symm, hexp_lt, ?_⟩
      have hf_eq : E.LFunction n = ∏ p ∈ Pset, E.LFunction (p ^ (n.factorization p)) := by
        conv_lhs => rw [← hprod_eq]
        exact isMultiplicative_prod_primePow hmult Pset (fun p hp => (Finset.mem_filter.mp hp).2)
          n.factorization
      have hnum : |(E.LFunction n : ℝ)| = ∏ p ∈ Pset, |(E.LFunction (p ^ (n.factorization p)) : ℝ)| := by
        rw [hf_eq, Int.cast_prod, Finset.abs_prod]
      have hden : (n : ℝ) ^ σ = ∏ p ∈ Pset, (p : ℝ) ^ ((n.factorization p : ℝ) * σ) := by
        conv_lhs => rw [← hprod_eq]
        rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p)]
      rw [hnum, hden, Finset.prod_div_distrib]
    -- Compare sum over s' to expanded Euler product over Pset via Fin (N + 1)
    have hsum_le_prod : ∑ n ∈ s', |(E.LFunction n : ℝ)| / (n : ℝ) ^ σ ≤
        ∏ p ∈ Pset, ∑ k ∈ Finset.range (N + 1), termP p k := by
      have hprod_expand : ∏ p ∈ Pset, ∑ k ∈ Finset.range (N + 1), termP p k =
          ∑ φ : Pset → Fin (N + 1), ∏ p : Pset, termP p.1 (φ p).1 := by
        calc ∏ p ∈ Pset, ∑ k ∈ Finset.range (N + 1), termP p k
            = ∏ p : Pset, ∑ k : Fin (N + 1), termP p.1 k.1 := by
                rw [← Finset.prod_attach Pset]
                refine Finset.prod_congr rfl fun p _ => ?_
                rw [Fin.sum_univ_eq_sum_range (fun k => termP p.1 k) (N + 1)]
          _ = ∑ φ : Pset → Fin (N + 1), ∏ p : Pset, termP p.1 (φ p).1 := by
                exact Fintype.prod_sum (fun (p : Pset) (k : Fin (N + 1)) => termP p.1 k.1)
      rw [hprod_expand]
      let enc : s' → (Pset → Fin (N + 1)) := fun n p =>
        ⟨n.1.factorization p.1, Finset.mem_range.mp ((hfactor n.1 n.2).2.1 p.1 p.2)⟩
      have henc_inj : Function.Injective enc := by
        intro a b hab
        apply Subtype.ext
        rw [(hfactor a.1 a.2).1, (hfactor b.1 b.2).1]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hval := congrArg (fun f => (f ⟨p, hp⟩).1) hab
        dsimp [enc] at hval
        rw [hval]
      let emb : s' ↪ (Pset → Fin (N + 1)) := ⟨enc, henc_inj⟩
      have hsum_s' : ∑ n ∈ s', |(E.LFunction n : ℝ)| / (n : ℝ) ^ σ =
          ∑ φ ∈ (Finset.univ : Finset s').map emb, ∏ p : Pset, termP p.1 (φ p).1 := by
        rw [Finset.sum_map, ← Finset.sum_attach s']
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [(hfactor n.1 n.2).2.2, ← Finset.prod_attach Pset]
        rfl
      rw [hsum_s']
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun φ _ _ =>
        Finset.prod_nonneg fun p _ => htermP_nn p.1 (φ p).1
    -- Split Pset into small primes (< P₁) and large primes (≥ P₁)
    let Psmall : Finset ℕ := Pset.filter (fun p => p < P₁)
    let Plarge : Finset ℕ := Pset.filter (fun p => ¬ p < P₁)
    have hPset_split : ∏ p ∈ Pset, ∑ k ∈ Finset.range (N + 1), termP p k =
        (∏ p ∈ Psmall, ∑ k ∈ Finset.range (N + 1), termP p k) *
        (∏ p ∈ Plarge, ∑ k ∈ Finset.range (N + 1), termP p k) := by
      rw [Finset.prod_filter_mul_prod_filter_not Pset (fun p => p < P₁)]
    have hsmall_le : ∏ p ∈ Psmall, ∑ k ∈ Finset.range (N + 1), termP p k ≤ Csmall := by
      have hsub_small : Psmall ⊆ SmallP := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hlt⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (Finset.mem_filter.mp hpP).2⟩
      have hfactor_le : ∀ p ∈ Psmall,
          ∑ k ∈ Finset.range (N + 1), termP p k ≤ 1 / (1 - (p : ℝ) ^ (1 - σ)) ^ 2 := by
        intro p hp
        have hpp : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hq0 : 0 ≤ (p : ℝ) ^ (1 - σ) := Real.rpow_nonneg hp_pos.le _
        have hq1 : (p : ℝ) ^ (1 - σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
        have hsum_le : ∑ k ∈ Finset.range (N + 1), termP p k ≤
            ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * ((p : ℝ) ^ (1 - σ)) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp [termP]
          have h1 := htriv p hpp k
          have hden_pos : 0 < (p : ℝ) ^ ((k : ℝ) * σ) := Real.rpow_pos_of_pos hp_pos _
          have hpow_eq : (p : ℝ) ^ k / (p : ℝ) ^ ((k : ℝ) * σ) = ((p : ℝ) ^ (1 - σ)) ^ k := by
            rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_sub hp_pos,
              ← Real.rpow_natCast ((p : ℝ) ^ (1 - σ)) k, ← Real.rpow_mul hp_pos.le]
            congr 1; ring
          calc |(E.LFunction (p ^ k) : ℝ)| / (p : ℝ) ^ ((k : ℝ) * σ)
              ≤ (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k) / (p : ℝ) ^ ((k : ℝ) * σ) :=
                div_le_div_of_nonneg_right h1 hden_pos.le
            _ = ((k + 1 : ℕ) : ℝ) * ((p : ℝ) ^ k / (p : ℝ) ^ ((k : ℝ) * σ)) := by ring
            _ = ((k + 1 : ℕ) : ℝ) * ((p : ℝ) ^ (1 - σ)) ^ k := by rw [hpow_eq]
        exact hsum_le.trans (weighted_geom_sum_le hq0 hq1 N)
      have hge1 : ∀ p ∈ SmallP, (1 : ℝ) ≤ 1 / (1 - (p : ℝ) ^ (1 - σ)) ^ 2 := by
        intro p hp
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
        have hq0 : 0 ≤ (p : ℝ) ^ (1 - σ) := Real.rpow_nonneg (by linarith) _
        have hq1 : (p : ℝ) ^ (1 - σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
        have h1q_pos : 0 < 1 - (p : ℝ) ^ (1 - σ) := by linarith
        have hsq_le : (1 - (p : ℝ) ^ (1 - σ)) ^ 2 ≤ 1 := by nlinarith
        exact (one_le_div (pow_pos h1q_pos 2)).mpr hsq_le
      calc ∏ p ∈ Psmall, ∑ k ∈ Finset.range (N + 1), termP p k
          ≤ ∏ p ∈ Psmall, (1 / (1 - (p : ℝ) ^ (1 - σ)) ^ 2) :=
            Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ => htermP_nn p k) hfactor_le
        _ ≤ ∏ p ∈ SmallP, (1 / (1 - (p : ℝ) ^ (1 - σ)) ^ 2) := by
            rw [← Finset.prod_sdiff hsub_small]
            refine le_mul_of_one_le_left
              (Finset.prod_nonneg fun p hp => le_trans zero_le_one (hge1 p (hsub_small hp))) ?_
            exact Finset.one_le_prod fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1
    have hlarge_le : ∏ p ∈ Plarge, ∑ k ∈ Finset.range (N + 1), termP p k ≤
        Real.exp (4 * ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹) := by
      have hfactor_le : ∀ p ∈ Plarge,
          ∑ k ∈ Finset.range (N + 1), termP p k ≤ Real.exp (4 * ((p : ℝ) ^ (1 + δ))⁻¹) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hge⟩
        have hpp : p.Prime := (Finset.mem_filter.mp hpP).2
        have hpP₁ : P₁ ≤ p := not_lt.mp hge
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
        let r : ℝ := ((p : ℝ) ^ (1 + δ))⁻¹
        have hr0 : 0 ≤ r := by dsimp [r]; positivity
        have hr_half : r ≤ 1 / 2 := by
          dsimp [r]
          rw [← Real.rpow_neg hp_pos.le]
          linarith [hP₁_small p hpP₁]
        have hsum_le : ∑ k ∈ Finset.range (N + 1), termP p k ≤
            ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * r ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp [termP]
          have h1 := htriv p hpp k
          have hden_pos : 0 < (p : ℝ) ^ ((k : ℝ) * σ) := Real.rpow_pos_of_pos hp_pos _
          have hpow_eq : (p : ℝ) ^ k / (p : ℝ) ^ ((k : ℝ) * σ) = ((p : ℝ) ^ (1 - σ)) ^ k := by
            rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_sub hp_pos,
              ← Real.rpow_natCast ((p : ℝ) ^ (1 - σ)) k, ← Real.rpow_mul hp_pos.le]
            congr 1; ring
          have hr_eq : ((p : ℝ) ^ (1 - σ)) = r := by
            dsimp [r]
            rw [hexp_neg, Real.rpow_neg hp_pos.le]
          calc |(E.LFunction (p ^ k) : ℝ)| / (p : ℝ) ^ ((k : ℝ) * σ)
              ≤ (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k) / (p : ℝ) ^ ((k : ℝ) * σ) :=
                div_le_div_of_nonneg_right h1 hden_pos.le
            _ = ((k + 1 : ℕ) : ℝ) * ((p : ℝ) ^ k / (p : ℝ) ^ ((k : ℝ) * σ)) := by ring
            _ = ((k + 1 : ℕ) : ℝ) * r ^ k := by rw [hpow_eq, hr_eq]
        have hr_lt : r < 1 := by linarith
        have h1r_pos : 0 < 1 - r := by linarith
        have hgeom := weighted_geom_sum_le hr0 hr_lt N
        have hle1 : 1 / (1 - r) ≤ 1 + 2 * r := by
          rw [div_le_iff₀ h1r_pos]
          nlinarith
        have hprod : 1 ≤ ((1 + 2 * r) * (1 - r)) ^ 2 := by
          have h1 : 1 ≤ (1 + 2 * r) * (1 - r) := by
            rw [div_le_iff₀ h1r_pos] at hle1
            linarith
          nlinarith [sq_nonneg ((1 + 2 * r) * (1 - r) - 1)]
        have hle3 : 1 / (1 - r) ^ 2 ≤ (1 + 2 * r) ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          calc 1 ≤ ((1 + 2 * r) * (1 - r)) ^ 2 := hprod
            _ = (1 + 2 * r) ^ 2 * (1 - r) ^ 2 := by ring
        have hle2 : 1 + 2 * r ≤ Real.exp (2 * r) := by
          linarith [Real.add_one_le_exp (2 * r)]
        calc ∑ k ∈ Finset.range (N + 1), termP p k
            ≤ ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * r ^ k := hsum_le
          _ ≤ 1 / (1 - r) ^ 2 := hgeom
          _ ≤ (1 + 2 * r) ^ 2 := hle3
          _ ≤ (Real.exp (2 * r)) ^ 2 := pow_le_pow_left₀ (by linarith) hle2 2
          _ = Real.exp (4 * r) := by
              rw [← Real.exp_nat_mul]
              congr 1
              ring
      calc ∏ p ∈ Plarge, ∑ k ∈ Finset.range (N + 1), termP p k
          ≤ ∏ p ∈ Plarge, Real.exp (4 * ((p : ℝ) ^ (1 + δ))⁻¹) :=
            Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ => htermP_nn p k) hfactor_le
        _ = Real.exp (∑ p ∈ Plarge, 4 * ((p : ℝ) ^ (1 + δ))⁻¹) := (Real.exp_sum _ _).symm
        _ = Real.exp (4 * ∑ p ∈ Plarge, ((p : ℝ) ^ (1 + δ))⁻¹) := by rw [Finset.mul_sum]
        _ ≤ Real.exp (4 * ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹) := by
            refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            exact hpsumm.sum_le_tsum Plarge fun n _ => by positivity
    calc ∑ n ∈ s', |(E.LFunction n : ℝ)| / (n : ℝ) ^ σ
        ≤ ∏ p ∈ Pset, ∑ k ∈ Finset.range (N + 1), termP p k := hsum_le_prod
      _ = (∏ p ∈ Psmall, ∑ k ∈ Finset.range (N + 1), termP p k) *
          (∏ p ∈ Plarge, ∑ k ∈ Finset.range (N + 1), termP p k) := hPset_split
      _ ≤ Csmall * Real.exp (4 * ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹) :=
          mul_le_mul hsmall_le hlarge_le
            (Finset.prod_nonneg fun p _ => Finset.sum_nonneg fun k _ => htermP_nn p k) hCsmall_pos
  exact hnorm_summ.of_norm

end HasseWeilR1H1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1.H2 := by
  intro E _
  exact (HasseWeilR1H1.LSeriesSummable_of_gt_two_halves E (σ := 3) (by norm_num)).of_re_le_re
    (by simp)
