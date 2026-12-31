import OMAReductions.R_oeis_a062964_R1_H2_R1_H2_R1

-- Credit: @Liu-tb
/-!
The BBP integral controls the truncation error at the requested later index.
To obtain an effective separation estimate, combine signed linear forms for
pi squared with an explicit bound for the least common multiple. Reused
parts are attributed below. All constants here are effective.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c8631bb2ee67dd88fda8d492e703a863c008633/proofs/Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.lean#L600-L1550 (via LTS Wiki)
-- Credit: @bigdegenenergy

/-!
Apache-2.0. From the Apache-2.0 Left to Solve repository.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Adapted from https://github.com/lefttosolve2/open-math-agents/blob/9c8631bb2ee67dd88fda8d492e703a863c008633/proofs/Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.lean#L600-L1550
Blob 19f75f3407de2f23b51fae7505d89fad1071d8b4.
Credit: @bigdegenenergy
F. Beukers, A note on the irrationality of ζ(2) and ζ(3) (1979),
https://doi.org/10.1112/blms/11.3.268
Changes: standalone extract of §§2-3, omitting the asymptotic coefficient
estimate. Expose A, B, integrality, sign and the integral inequalities.
-/

namespace PiIrrationality42
open Real Finset BigOperators Filter MeasureTheory intervalIntegral
open scoped Nat Topology

/- Section 2: Beukers's Legendre Polynomials and Integration by Parts -/

private def beukersPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ range (n + 1), ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ)) * x ^ r

private def beukersDeriv (n k : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ range (n + 1),
    ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).descFactorial k : ℝ)) * x ^ (n + r - k)

private lemma beukersDeriv_zero (n : ℕ) (x : ℝ) :
    beukersDeriv n 0 x = x ^ n * (1 - x) ^ n := by
  unfold beukersDeriv
  have hbin : (1 - x) ^ n = ∑ r ∈ range (n + 1), (-1 : ℝ) ^ r * (n.choose r : ℝ) * x ^ r := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine sum_congr rfl fun r _ => ?_
    rw [neg_eq_neg_one_mul, mul_pow, one_pow, mul_one]
    ring
  rw [hbin, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [Nat.descFactorial_zero, Nat.cast_one, mul_one, Nat.sub_zero, pow_add]
  ring

private lemma beukersDeriv_self (n : ℕ) (x : ℝ) :
    beukersDeriv n n x = (n ! : ℝ) * beukersPoly n x := by
  unfold beukersDeriv beukersPoly
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have hdesc : (n + r).descFactorial n = n ! * (n + r).choose r := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm_add]
  have hsub : n + r - n = r := Nat.add_sub_cancel_left n r
  rw [hdesc, hsub]
  push_cast
  ring

private lemma hasDerivAt_beukersDeriv (n k : ℕ) (_hk : k < n) (x : ℝ) :
    HasDerivAt (beukersDeriv n k) (beukersDeriv n (k + 1) x) x := by
  unfold beukersDeriv
  have hterm : ∀ r ∈ range (n + 1),
      HasDerivAt
        (fun t : ℝ => ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).descFactorial k : ℝ)) *
          t ^ (n + r - k))
        (((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).descFactorial (k + 1) : ℝ)) *
          x ^ (n + r - (k + 1))) x := by
    intro r _
    have hpow := (hasDerivAt_pow (n + r - k) x).const_mul
      ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).descFactorial k : ℝ))
    refine hpow.congr_deriv ?_
    have hsub : n + r - k - 1 = n + r - (k + 1) := by omega
    have hdesc : (n + r).descFactorial (k + 1) = (n + r - k) * (n + r).descFactorial k :=
      Nat.descFactorial_succ (n + r) k
    rw [hsub, hdesc]
    push_cast
    ring
  exact HasDerivAt.fun_sum hterm

private lemma beukersDeriv_eval_zero (n k : ℕ) (hk : k < n) :
    beukersDeriv n k 0 = 0 := by
  unfold beukersDeriv
  refine sum_eq_zero fun r _ => ?_
  have hne : n + r - k ≠ 0 := by omega
  rw [zero_pow hne, mul_zero]

private lemma beukersDeriv_symm (n k : ℕ) (hk : k ≤ n) (x : ℝ) :
    beukersDeriv n k (1 - x) = (-1 : ℝ) ^ k * beukersDeriv n k x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul, beukersDeriv_zero, sub_sub_cancel]
    ring
  | succ k ih =>
    have hkn : k < n := by omega
    have hfun : (fun t : ℝ => beukersDeriv n k (1 - t)) =
        (fun t : ℝ => (-1 : ℝ) ^ k * beukersDeriv n k t) :=
      funext fun t => ih (by omega) t
    have h1 : HasDerivAt (fun t : ℝ => beukersDeriv n k (1 - t))
        (beukersDeriv n (k + 1) (1 - x) * (-1)) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      exact (hasDerivAt_beukersDeriv n k hkn (1 - x)).comp x hsub
    have h2 : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ k * beukersDeriv n k t)
        ((-1 : ℝ) ^ k * beukersDeriv n (k + 1) x) x :=
      (hasDerivAt_beukersDeriv n k hkn x).const_mul _
    rw [hfun] at h1
    have heq := h1.unique h2
    rw [pow_succ]
    linarith

private lemma beukersDeriv_eval_one (n k : ℕ) (hk : k < n) :
    beukersDeriv n k 1 = 0 := by
  have h := beukersDeriv_symm n k hk.le 0
  simp only [sub_zero, beukersDeriv_eval_zero n k hk, mul_zero] at h
  exact h

private lemma continuous_beukersDeriv (n k : ℕ) : Continuous (beukersDeriv n k) := by
  unfold beukersDeriv
  fun_prop

private lemma beukers_ibp (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (-1 : ℝ) ^ n * ∫ x in (0 : ℝ)..1, beukersPoly n x / (1 - x * y) =
      ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1) := by
  have hden : ∀ x ∈ Set.uIcc (0 : ℝ) 1, 1 - x * y ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hxy : x * y ≤ y := by nlinarith [hx.1, hx.2]
    linarith
  have hstep : ∀ k ≤ n,
      ∫ x in (0 : ℝ)..1, beukersDeriv n n x / (1 - x * y) =
        (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1,
          beukersDeriv n (n - k) x * ((k ! : ℝ) * y ^ k / (1 - x * y) ^ (k + 1)) := by
    intro k hk
    induction k with
    | zero =>
      simp [div_eq_mul_inv]
    | succ k ih =>
      have hk_le : k ≤ n := by omega
      rw [ih hk_le]
      set m := n - (k + 1)
      have hmn : m < n := by omega
      have hnk : n - k = m + 1 := by omega
      let u : ℝ → ℝ := beukersDeriv n m
      let u' : ℝ → ℝ := beukersDeriv n (m + 1)
      let v : ℝ → ℝ := fun x => (k ! : ℝ) * y ^ k / (1 - x * y) ^ (k + 1)
      let v' : ℝ → ℝ := fun x => ((k + 1)! : ℝ) * y ^ (k + 1) / (1 - x * y) ^ (k + 2)
      have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x :=
        fun x _ => hasDerivAt_beukersDeriv n m hmn x
      have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := by
        intro x hx
        have hne : 1 - x * y ≠ 0 := hden x hx
        have hlin : HasDerivAt (fun t : ℝ => 1 - t * y) (-y) x := by
          have := (hasDerivAt_id' x).mul_const y
          exact ((hasDerivAt_const x (1 : ℝ)).fun_sub this).congr_deriv (by ring)
        have hpow : HasDerivAt (fun t : ℝ => (1 - t * y) ^ (k + 1))
            ((k + 1 : ℕ) * (1 - x * y) ^ k * (-y)) x := by
          exact (hlin.fun_pow (k + 1)).congr_deriv (by simp)
        have hinv : HasDerivAt (fun t : ℝ => ((1 - t * y) ^ (k + 1))⁻¹)
            (-((k + 1 : ℕ) * (1 - x * y) ^ k * (-y)) / ((1 - x * y) ^ (k + 1)) ^ 2) x :=
          hpow.fun_inv (pow_ne_zero _ hne)
        have hmul : HasDerivAt (fun t : ℝ => (k ! : ℝ) * y ^ k * ((1 - t * y) ^ (k + 1))⁻¹)
            ((k ! : ℝ) * y ^ k * (-((k + 1 : ℕ) * (1 - x * y) ^ k * (-y)) /
              ((1 - x * y) ^ (k + 1)) ^ 2)) x :=
          hinv.const_mul ((k ! : ℝ) * y ^ k)
        have hv_eq : v = fun t : ℝ => (k ! : ℝ) * y ^ k * ((1 - t * y) ^ (k + 1))⁻¹ := by
          ext t; simp [v, div_eq_mul_inv]
        rw [hv_eq]
        refine hmul.congr_deriv ?_
        dsimp only [v']
        rw [Nat.factorial_succ]
        push_cast
        have hpow1 : ((1 - x * y) ^ (k + 1)) ^ 2 = (1 - x * y) ^ k * (1 - x * y) ^ (k + 2) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [hpow1]
        field_simp [hne, pow_ne_zero k hne, pow_ne_zero (k + 2) hne]
        ring
      have hu'int : IntervalIntegrable u' volume 0 1 :=
        (continuous_beukersDeriv n (m + 1)).intervalIntegrable 0 1
      have hv'int : IntervalIntegrable v' volume 0 1 := by
        refine ContinuousOn.intervalIntegrable fun x hx => ?_
        have hne : 1 - x * y ≠ 0 := hden x hx
        have hcont : ContinuousAt v' x := by
          dsimp [v']
          exact ContinuousAt.div continuousAt_const
            (((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).pow _))
            (pow_ne_zero _ hne)
        exact hcont.continuousWithinAt
      have hibp := integral_mul_deriv_eq_deriv_mul hu hv hu'int hv'int
      have hu0 : u 0 = 0 := beukersDeriv_eval_zero n m hmn
      have hu1 : u 1 = 0 := beukersDeriv_eval_one n m hmn
      rw [hu0, hu1, zero_mul, zero_mul, sub_self] at hibp
      have hswap : ∫ x in (0 : ℝ)..1, u' x * v x = -(∫ x in (0 : ℝ)..1, u x * v' x) := by
        linarith
      rw [hnk]
      change (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1, u' x * v x =
        (-1 : ℝ) ^ (k + 1) * ∫ x in (0 : ℝ)..1, u x * v' x
      rw [hswap, pow_succ]
      ring
  have hfinal := hstep n le_rfl
  simp only [Nat.sub_self, beukersDeriv_zero, beukersDeriv_self] at hfinal
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hlhs : ∫ x in (0 : ℝ)..1, (n ! : ℝ) * beukersPoly n x / (1 - x * y) =
      (n ! : ℝ) * ∫ x in (0 : ℝ)..1, beukersPoly n x / (1 - x * y) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x; ring
  have hrhs : ∫ x in (0 : ℝ)..1,
      x ^ n * (1 - x) ^ n * ((n ! : ℝ) * y ^ n / (1 - x * y) ^ (n + 1)) =
      (n ! : ℝ) * ∫ x in (0 : ℝ)..1,
        x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x; ring
  rw [hlhs, hrhs] at hfinal
  have hcancel : ∫ x in (0 : ℝ)..1, beukersPoly n x / (1 - x * y) =
      (-1 : ℝ) ^ n * ∫ x in (0 : ℝ)..1,
        x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1) := by
    apply mul_left_cancel₀ hfac
    linarith
  have hneg2 : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  rw [hcancel, ← mul_assoc, ← pow_add, ← two_mul, hneg2, one_mul]

private lemma beukers_kernel_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) :
    x * (1 - x) * y * (1 - y) / (1 - x * y) ≤ 451 / 5000 := by
  have hden : 0 < 1 - x * y := by nlinarith
  rw [div_le_iff₀ hden]
  set t := Real.sqrt (x * y)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx0 hy0)
  have ht1 : t ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hamgm : 2 * t ≤ x + y := by
    have hsq : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hx0, Real.sq_sqrt hy0] at hsq
    have hmul : Real.sqrt x * Real.sqrt y = t := (Real.sqrt_mul hx0 y).symm
    linarith
  have hstep1 : x * (1 - x) * y * (1 - y) ≤ t ^ 2 * (1 - t) ^ 2 := by
    have h1 : x * (1 - x) * y * (1 - y) = t ^ 2 * (1 - (x + y) + t ^ 2) := by
      nlinarith [ht_sq]
    rw [h1]
    nlinarith [sq_nonneg t]
  have hstep2 : t ^ 2 * (1 - t) ^ 2 ≤ (451 / 5000 : ℝ) * (1 - t ^ 2) := by
    have hpoly : (451 / 5000 : ℝ) * (1 + t) - t ^ 2 * (1 - t) =
        (t - 309 / 500) ^ 2 * (t + 59 / 250) + (7 / 250000 : ℝ) * (1 - t) +
          (18968 / 500000000 : ℝ) := by ring
    have hge : 0 ≤ (451 / 5000 : ℝ) * (1 + t) - t ^ 2 * (1 - t) := by
      rw [hpoly]
      have h1 : 0 ≤ (t - 309 / 500) ^ 2 * (t + 59 / 250) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      have h2 : 0 ≤ (7 / 250000 : ℝ) * (1 - t) := by linarith
      linarith
    nlinarith
  linarith [ht_sq]

private lemma intervalIntegrable_monomial_div (r : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    IntervalIntegrable (fun x : ℝ => x ^ r / (1 - x * y)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable fun x hx => ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  have hne : 1 - x * y ≠ 0 := by nlinarith [hx.1, hx.2]
  have hc : ContinuousAt (fun t : ℝ => t ^ r / (1 - t * y)) x :=
    ContinuousAt.div (continuousAt_id.pow r)
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) hne
  exact hc.continuousWithinAt

private lemma continuousOn_integral_monomial (r : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ContinuousOn (fun y : ℝ => ∫ x in (0 : ℝ)..1, x ^ r / (1 - x * y)) (Set.Icc 0 t) := by
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have h1t2 : 0 < (1 - t) ^ 2 := sq_pos_of_pos h1t
  set δ := (1 - t) ^ 2 * ε / 2
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun y' hy' hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_monomial_div r hy'.1 (hy'.2.trans_lt ht1))
    (intervalIntegrable_monomial_div r hy.1 (hy.2.trans_lt ht1))]
  have hbd : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
      ‖x ^ r / (1 - x * y') - x ^ r / (1 - x * y)‖ ≤ |y' - y| / (1 - t) ^ 2 := by
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have h1 : 1 - t ≤ 1 - x * y' := by nlinarith [hx.1, hx.2, hy'.1, hy'.2]
    have h2 : 1 - t ≤ 1 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have hp1 : 0 < 1 - x * y' := by linarith
    have hp2 : 0 < 1 - x * y := by linarith
    have hdiff : x ^ r / (1 - x * y') - x ^ r / (1 - x * y) =
        x ^ (r + 1) * (y' - y) / ((1 - x * y') * (1 - x * y)) := by
      field_simp [hp1.ne', hp2.ne']; rw [pow_succ]; ring
    rw [hdiff, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_nonneg (pow_nonneg hx.1.le _),
        abs_of_pos (mul_pos hp1 hp2)]
    have hxpow : x ^ (r + 1) ≤ 1 := pow_le_one₀ hx.1.le hx.2
    have hprod : (1 - t) ^ 2 ≤ (1 - x * y') * (1 - x * y) := by
      rw [sq]; exact mul_le_mul h1 h2 h1t.le hp1.le
    calc x ^ (r + 1) * |y' - y| / ((1 - x * y') * (1 - x * y))
        ≤ 1 * |y' - y| / (1 - t) ^ 2 := by gcongr
      _ = |y' - y| / (1 - t) ^ 2 := by ring
  calc |∫ x in (0 : ℝ)..1, (x ^ r / (1 - x * y') - x ^ r / (1 - x * y))|
      ≤ (|y' - y| / (1 - t) ^ 2) * |1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = |y' - y| / (1 - t) ^ 2 := by norm_num
    _ < δ / (1 - t) ^ 2 := by gcongr
    _ = ε / 2 := by dsimp only [δ]; field_simp [h1t2.ne']
    _ < ε := by linarith

private lemma continuousOn_beukers_inner (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ContinuousOn
      (fun y : ℝ =>
        (∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1)) * (1 - y) ^ n)
      (Set.Icc 0 t) := by
  have hcongr : Set.EqOn
      (fun y : ℝ =>
        (∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1)) * (1 - y) ^ n)
      (fun y : ℝ =>
        ((-1 : ℝ) ^ n *
          ∑ r ∈ range (n + 1),
            ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ)) *
            (∫ x in (0 : ℝ)..1, x ^ r / (1 - x * y))) * (1 - y) ^ n)
      (Set.Icc 0 t) := by
    intro y hy
    dsimp only
    rw [← beukers_ibp n hy.1 (hy.2.trans_lt ht1)]
    congr 2
    unfold beukersPoly
    simp_rw [sum_div]
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun r _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext x; ring
    · intro r _
      have hint := intervalIntegrable_monomial_div r hy.1 (hy.2.trans_lt ht1)
      have heq : (fun x : ℝ => ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ)) *
          x ^ r / (1 - x * y)) =
          (fun x : ℝ => ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ)) *
            (x ^ r / (1 - x * y))) := by ext x; ring
      rw [heq]
      exact hint.const_mul _
  refine ContinuousOn.congr ?_ hcongr
  refine (continuousOn_const.mul ?_).mul (by fun_prop)
  refine continuousOn_finsetSum _ fun r _ =>
    continuousOn_const.mul (continuousOn_integral_monomial r ht0 ht1)

private lemma integral_monomial_geom (r : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    HasSum (fun m : ℕ => y ^ m / ((m + r + 1 : ℕ) : ℝ))
      (∫ x in (0 : ℝ)..1, x ^ r / (1 - x * y)) := by
  have hF : ∀ m : ℕ, ∫ x in (0 : ℝ)..1, x ^ (m + r) * y ^ m = y ^ m / ((m + r + 1 : ℕ) : ℝ) := by
    intro m
    rw [intervalIntegral.integral_mul_const, integral_pow]
    simp [div_eq_mul_inv, mul_comm]
  simp_rw [← hF]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun m _ => y ^ m)
    (fun m => (by fun_prop : Continuous fun x : ℝ => x ^ (m + r) * y ^ m).aestronglyMeasurable)
    ?_ ?_ ?_ ?_
  · intro m
    filter_upwards with x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg hy0 _))]
    calc x ^ (m + r) * y ^ m ≤ 1 * y ^ m := by
          gcongr
          exact pow_le_one₀ hx.1.le hx.2
      _ = y ^ m := one_mul _
  · filter_upwards with x _
    exact summable_geometric_of_lt_one hy0 hy1
  · exact intervalIntegrable_const
  · filter_upwards with x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hxy0 : 0 ≤ x * y := mul_nonneg hx.1.le hy0
    have hxy1 : x * y < 1 := by nlinarith [hx.1, hx.2]
    have hgeom := hasSum_geometric_of_lt_one hxy0 hxy1
    have hmul := hgeom.mul_left (x ^ r)
    have hfun : (fun m : ℕ => x ^ (m + r) * y ^ m) = (fun m : ℕ => x ^ r * (x * y) ^ m) := by
      ext m; rw [mul_pow, pow_add]; ring
    rw [hfun, div_eq_mul_inv]
    exact hmul

private lemma double_integral_monomial_geom (r s : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun m : ℕ => t ^ (m + s + 1) / (((m + r + 1 : ℕ) : ℝ) * ((m + s + 1 : ℕ) : ℝ)))
      (∫ y in (0 : ℝ)..t, (∫ x in (0 : ℝ)..1, x ^ r / (1 - x * y)) * y ^ s) := by
  have hF : ∀ m : ℕ,
      ∫ y in (0 : ℝ)..t, (y ^ m / ((m + r + 1 : ℕ) : ℝ)) * y ^ s =
        t ^ (m + s + 1) / (((m + r + 1 : ℕ) : ℝ) * ((m + s + 1 : ℕ) : ℝ)) := by
    intro m
    have hrew : (fun y : ℝ => (y ^ m / ((m + r + 1 : ℕ) : ℝ)) * y ^ s) =
        fun y : ℝ => ((m + r + 1 : ℕ) : ℝ)⁻¹ * y ^ (m + s) := by
      ext y; rw [pow_add]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    push_cast
    ring
  simp_rw [← hF]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun m _ => t ^ m)
    (fun m => (by fun_prop : Continuous fun y : ℝ => (y ^ m / ((m + r + 1 : ℕ) : ℝ)) * y ^ s).aestronglyMeasurable)
    ?_ ?_ ?_ ?_
  · intro m
    filter_upwards with y hy
    rw [Set.uIoc_of_le ht0] at hy
    have hy0 : 0 ≤ y := hy.1.le
    have hden1 : (1 : ℝ) ≤ (m + r + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (m + r)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (y ^ m / ((m + r + 1 : ℕ) : ℝ)) * y ^ s
        ≤ (y ^ m / 1) * 1 := by
          gcongr
          exact pow_le_one₀ hy0 (hy.2.trans ht1.le)
      _ = y ^ m := by ring
      _ ≤ t ^ m := pow_le_pow_left₀ hy0 hy.2 m
  · filter_upwards with y _
    exact summable_geometric_of_lt_one ht0 ht1
  · exact intervalIntegrable_const
  · filter_upwards with y hy
    rw [Set.uIoc_of_le ht0] at hy
    have h1 := integral_monomial_geom r hy.1.le (hy.2.trans_lt ht1)
    exact h1.mul_right (y ^ s)

private lemma hasSum_one_div_sq_shift :
    HasSum (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6) := by
  have h := hasSum_zeta_two
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0),
    div_zero, sub_zero] at h
  exact h

private lemma hasSum_shifted_diag (r : ℕ) :
    HasSum (fun m : ℕ => (1 : ℝ) / (((m + r + 1 : ℕ) : ℝ) * ((m + r + 1 : ℕ) : ℝ)))
      (π ^ 2 / 6 - ∑ k ∈ Icc 1 r, (1 : ℝ) / (k : ℝ) ^ 2) := by
  have h := hasSum_one_div_sq_shift
  rw [← hasSum_nat_add_iff' r] at h
  have hsum : ∑ i ∈ range r, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 =
      ∑ k ∈ Icc 1 r, (1 : ℝ) / (k : ℝ) ^ 2 := by
    refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_range, mem_Icc] at hi ⊢; omega
    · intro a _ b _ hab; omega
    · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; exact ⟨k - 1, by omega, by omega⟩
    · intro i _; rfl
  rw [hsum] at h
  have hfun : (fun m : ℕ => (1 : ℝ) / (((m + r + 1 : ℕ) : ℝ) * ((m + r + 1 : ℕ) : ℝ))) =
      (fun m : ℕ => (1 : ℝ) / (((m + r + 1 : ℕ) : ℝ) ^ 2)) := by
    ext m; rw [sq]
  rw [hfun]
  exact h

private lemma hasSum_shifted_offdiag {a b : ℕ} (hab : a < b) :
    HasSum (fun m : ℕ => (1 : ℝ) / (((m + a + 1 : ℕ) : ℝ) * ((m + b + 1 : ℕ) : ℝ)))
      ((1 : ℝ) / ((b - a : ℕ) : ℝ) * ∑ k ∈ Icc (a + 1) b, (1 : ℝ) / (k : ℝ)) := by
  set d := b - a
  have hd : 0 < d := by omega
  have hb : b = a + d := by omega
  have hfiniteSum : ∀ N : ℕ,
      ∑ m ∈ range N, (1 : ℝ) / (((m + a + 1 : ℕ) : ℝ) * ((m + b + 1 : ℕ) : ℝ)) =
      (1 : ℝ) / (d : ℝ) *
        ((∑ k ∈ Icc (a + 1) b, (1 : ℝ) / (k : ℝ)) -
          (∑ k ∈ Icc (N + a + 1) (N + b), (1 : ℝ) / (k : ℝ))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      have hterm : (1 : ℝ) / (((N + a + 1 : ℕ) : ℝ) * ((N + b + 1 : ℕ) : ℝ)) =
          (1 : ℝ) / (d : ℝ) * ((1 : ℝ) / ((N + a + 1 : ℕ) : ℝ) -
            (1 : ℝ) / ((N + b + 1 : ℕ) : ℝ)) := by
        have h1 : ((N + a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((N + b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h3 : (d : ℝ) ≠ 0 := by positivity
        have hdiff : ((N + b + 1 : ℕ) : ℝ) - ((N + a + 1 : ℕ) : ℝ) = (d : ℝ) := by
          rw [hb]; push_cast; ring
        field_simp [h1, h2, h3]
        linarith
      have hshift :
          ∑ k ∈ Icc (N + 1 + a + 1) (N + 1 + b), (1 : ℝ) / (k : ℝ) =
          (∑ k ∈ Icc (N + a + 1) (N + b), (1 : ℝ) / (k : ℝ)) -
            (1 : ℝ) / ((N + a + 1 : ℕ) : ℝ) + (1 : ℝ) / ((N + b + 1 : ℕ) : ℝ) := by
        have hleft : Icc (N + a + 1) (N + b + 1) =
            insert (N + a + 1) (Icc (N + 1 + a + 1) (N + 1 + b)) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        have hright : Icc (N + a + 1) (N + b + 1) =
            insert (N + b + 1) (Icc (N + a + 1) (N + b)) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        have h1 := congrArg (fun S : Finset ℕ => ∑ k ∈ S, (1 : ℝ) / (k : ℝ)) hleft
        have h2 := congrArg (fun S : Finset ℕ => ∑ k ∈ S, (1 : ℝ) / (k : ℝ)) hright
        rw [sum_insert (by simp only [mem_Icc]; omega)] at h1
        rw [sum_insert (by simp only [mem_Icc]; omega)] at h2
        linarith
      rw [hterm, hshift]
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity)]
  simp_rw [hfiniteSum]
  have htail : Tendsto (fun N : ℕ => ∑ k ∈ Icc (N + a + 1) (N + b), (1 : ℝ) / (k : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero (g := fun N : ℕ => (d : ℝ) / ((N + 1 : ℕ) : ℝ))
      (fun N => sum_nonneg fun k _ => by positivity) ?_ ?_
    · intro N
      calc ∑ k ∈ Icc (N + a + 1) (N + b), (1 : ℝ) / (k : ℝ)
          ≤ ∑ _k ∈ Icc (N + a + 1) (N + b), (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
            refine sum_le_sum fun k hk => ?_
            have hk1 : (N + 1 : ℕ) ≤ k := by simp only [mem_Icc] at hk; omega
            gcongr
        _ = (d : ℝ) / ((N + 1 : ℕ) : ℝ) := by
            rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hcard : N + b + 1 - (N + a + 1) = d := by omega
            rw [hcard, mul_one_div]
    · simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (d : ℝ))).mul
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop)
  have hlim := ((tendsto_const_nhds (x := ∑ k ∈ Icc (a + 1) b, (1 : ℝ) / (k : ℝ))).sub htail).const_mul
    ((1 : ℝ) / (d : ℝ))
  simpa [sub_zero] using hlim

private noncomputable def beukersTerm (r s : ℕ) : ℝ :=
  if r = s then π ^ 2 / 6 - ∑ k ∈ Icc 1 r, (1 : ℝ) / (k : ℝ) ^ 2
  else (1 : ℝ) / ((max r s - min r s : ℕ) : ℝ) *
    ∑ k ∈ Icc (min r s + 1) (max r s), (1 : ℝ) / (k : ℝ)

private lemma hasSum_beukersTerm (r s : ℕ) :
    HasSum (fun m : ℕ => (1 : ℝ) / (((m + r + 1 : ℕ) : ℝ) * ((m + s + 1 : ℕ) : ℝ)))
      (beukersTerm r s) := by
  unfold beukersTerm
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · rw [if_neg hlt.ne, max_eq_right hlt.le, min_eq_left hlt.le]
    exact hasSum_shifted_offdiag hlt
  · rw [if_pos rfl]
    exact hasSum_shifted_diag r
  · rw [if_neg hgt.ne', max_eq_left hgt.le, min_eq_right hgt.le]
    simpa [mul_comm] using hasSum_shifted_offdiag hgt

private lemma tendsto_double_integral_monomial (r s : ℕ) :
    Tendsto
      (fun t : ℝ => ∫ y in (0 : ℝ)..t, (∫ x in (0 : ℝ)..1, x ^ r / (1 - x * y)) * y ^ s)
      (𝓝[<] 1) (𝓝 (beukersTerm r s)) := by
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 1,
      ∫ y in (0 : ℝ)..t, (∫ x in (0 : ℝ)..1, x ^ r / (1 - x * y)) * y ^ s =
        ∑' m : ℕ, t ^ (m + s + 1) / (((m + r + 1 : ℕ) : ℝ) * ((m + s + 1 : ℕ) : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact (double_integral_monomial_geom r s ht.1.le ht.2).tsum_eq.symm
  rw [tendsto_congr' hev, ← (hasSum_beukersTerm r s).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (bound := fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2)
    hasSum_one_div_sq_shift.summable ?_ ?_
  · intro m
    have hpow : Tendsto (fun t : ℝ => t ^ (m + s + 1)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      have hid : Tendsto (fun t : ℝ => t) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.pow (m + s + 1)
    simpa using hpow.div_const (((m + r + 1 : ℕ) : ℝ) * ((m + s + 1 : ℕ) : ℝ))
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht m
    have ht0 : 0 ≤ t := ht.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnum : t ^ (m + s + 1) ≤ 1 := pow_le_one₀ ht0 ht.2.le
    have hden1 : ((m + 1 : ℕ) : ℝ) ≤ (m + r + 1 : ℕ) := by exact_mod_cast (by omega : m + 1 ≤ m + r + 1)
    have hden2 : ((m + 1 : ℕ) : ℝ) ≤ (m + s + 1 : ℕ) := by exact_mod_cast (by omega : m + 1 ≤ m + s + 1)
    rw [sq]
    gcongr

/- Section 3: Beukers Linear Form, Integrality, and Bounds -/

def beukersA (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n * ∑ r ∈ range (n + 1), (n.choose r : ℤ) ^ 2 * ((n + r).choose r : ℤ)

def beukersB (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n *
    ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
      ((-1 : ℚ) ^ r * (n.choose r : ℚ) * ((n + r).choose r : ℚ)) *
      ((-1 : ℚ) ^ s * (n.choose s : ℚ)) *
      (if r = s then -(∑ k ∈ Icc 1 r, (1 : ℚ) / (k : ℚ) ^ 2)
       else (1 : ℚ) / ((max r s - min r s : ℕ) : ℚ) *
         ∑ k ∈ Icc (min r s + 1) (max r s), (1 : ℚ) / (k : ℚ))

lemma beukersB_denom_int (n : ℕ) :
    ∃ p : ℤ, (p : ℝ) = (Nat.lcmUpto n : ℝ) ^ 2 * (beukersB n : ℝ) := by
  have hdvd_k (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ Nat.lcmUpto n :=
    Finset.dvd_lcm (mem_Icc.2 ⟨hk1, hkn⟩)
  have hterm_int : ∀ r ∈ range (n + 1), ∀ s ∈ range (n + 1),
      ∃ z : ℤ, (z : ℚ) = (Nat.lcmUpto n : ℚ) ^ 2 *
        (if r = s then -(∑ k ∈ Icc 1 r, (1 : ℚ) / (k : ℚ) ^ 2)
         else (1 : ℚ) / ((max r s - min r s : ℕ) : ℚ) *
           ∑ k ∈ Icc (min r s + 1) (max r s), (1 : ℚ) / (k : ℚ)) := by
    intro r hr s hs
    have hrn : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have hsn : s ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hs)
    split_ifs with hrs
    · refine ⟨-(∑ k ∈ Icc 1 r, ((Nat.lcmUpto n / k : ℕ) : ℤ) ^ 2), ?_⟩
      rw [mul_neg, mul_sum, Int.cast_neg, Int.cast_sum]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      simp only [mem_Icc] at hk
      have hkd : k ∣ Nat.lcmUpto n := hdvd_k k hk.1 (hk.2.trans hrn)
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hdiv : ((Nat.lcmUpto n / k : ℕ) : ℚ) = (Nat.lcmUpto n : ℚ) / (k : ℚ) :=
        Nat.cast_div hkd hk0
      rw [Int.cast_pow, Int.cast_natCast, hdiv, div_pow, mul_one_div]
    · set hi := max r s
      set lo := min r s
      have hdiff1 : 1 ≤ hi - lo := by omega
      have hdiffn : hi - lo ≤ n := by omega
      have hdd : hi - lo ∣ Nat.lcmUpto n := hdvd_k (hi - lo) hdiff1 hdiffn
      refine ⟨((Nat.lcmUpto n / (hi - lo) : ℕ) : ℤ) *
          ∑ k ∈ Icc (lo + 1) hi, ((Nat.lcmUpto n / k : ℕ) : ℤ), ?_⟩
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_sum]
      have hd0 : ((hi - lo : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hdiv1 : ((Nat.lcmUpto n / (hi - lo) : ℕ) : ℚ) =
          (Nat.lcmUpto n : ℚ) / ((hi - lo : ℕ) : ℚ) := Nat.cast_div hdd hd0
      rw [hdiv1, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      simp only [mem_Icc] at hk
      have hkd : k ∣ Nat.lcmUpto n := hdvd_k k (by omega) (by omega)
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hdiv2 : ((Nat.lcmUpto n / k : ℕ) : ℚ) = (Nat.lcmUpto n : ℚ) / (k : ℚ) :=
        Nat.cast_div hkd hk0
      rw [Int.cast_natCast, hdiv2]
      ring
  choose f hf using hterm_int
  refine ⟨(-1 : ℤ) ^ n * ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
      ((-1 : ℤ) ^ r * (n.choose r : ℤ) * ((n + r).choose r : ℤ)) *
      ((-1 : ℤ) ^ s * (n.choose s : ℤ)) *
      (if h : r ∈ range (n + 1) ∧ s ∈ range (n + 1) then f r h.1 s h.2 else 0), ?_⟩
  suffices hq : ((((-1 : ℤ) ^ n * ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
      ((-1 : ℤ) ^ r * (n.choose r : ℤ) * ((n + r).choose r : ℤ)) *
      ((-1 : ℤ) ^ s * (n.choose s : ℤ)) *
      (if h : r ∈ range (n + 1) ∧ s ∈ range (n + 1) then f r h.1 s h.2 else 0) : ℤ) : ℚ)) =
      (Nat.lcmUpto n : ℚ) ^ 2 * beukersB n by
    have := congrArg (fun q : ℚ => (q : ℝ)) hq
    simpa using this
  unfold beukersB
  rw [mul_left_comm]
  push_cast
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [dif_pos ⟨hr, hs⟩, hf r hr s hs]
  ring

private lemma beukers_linear_form_eq (n : ℕ) :
    (beukersA n : ℝ) * (π ^ 2 / 6) + (beukersB n : ℝ) =
      (-1 : ℝ) ^ n *
        ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
          ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ)) *
          ((-1 : ℝ) ^ s * (n.choose s : ℝ)) * beukersTerm r s := by
  unfold beukersA beukersB beukersTerm
  push_cast
  have hsplit : ∀ r s : ℕ,
      (if r = s then π ^ 2 / 6 - ∑ k ∈ Icc 1 r, (1 : ℝ) / (k : ℝ) ^ 2
       else (1 : ℝ) / ((max r s - min r s : ℕ) : ℝ) *
         ∑ k ∈ Icc (min r s + 1) (max r s), (1 : ℝ) / (k : ℝ)) =
      (if r = s then π ^ 2 / 6 else 0) +
      (if r = s then -(∑ k ∈ Icc 1 r, (1 : ℝ) / (k : ℝ) ^ 2)
       else (1 : ℝ) / ((max r s - min r s : ℕ) : ℝ) *
         ∑ k ∈ Icc (min r s + 1) (max r s), (1 : ℝ) / (k : ℝ)) := by
    intro r s; split_ifs <;> ring
  simp_rw [hsplit, mul_add, sum_add_distrib, mul_add]
  congr 1
  · rw [mul_assoc]
    congr 1
    rw [sum_mul]
    refine sum_congr rfl fun r hr => ?_
    simp only [mul_ite, mul_zero, sum_ite_eq, hr, ite_true]
    have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc ((n.choose r : ℝ) ^ 2 * ((n + r).choose r : ℝ)) * (π ^ 2 / 6)
        = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) *
            ((n.choose r : ℝ) ^ 2 * ((n + r).choose r : ℝ)) * (π ^ 2 / 6) := by
          rw [hsign, one_mul]
      _ = ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ)) *
            ((-1 : ℝ) ^ r * (n.choose r : ℝ)) * (π ^ 2 / 6) := by ring
  · congr 1
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    split_ifs <;> push_cast <;> rfl

lemma beukers_integral_bounds (n : ℕ) :
    0 < (beukersA n : ℝ) * (π ^ 2 / 6) + (beukersB n : ℝ) ∧
    (beukersA n : ℝ) * (π ^ 2 / 6) + (beukersB n : ℝ) ≤ (451 / 5000 : ℝ) ^ n * (π ^ 2 / 6) := by
  let I : ℝ → ℝ := fun t =>
    ∫ y in (0 : ℝ)..t,
      (∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1)) * (1 - y) ^ n
  have hI_eq : ∀ t : ℝ, 0 ≤ t → t < 1 →
      I t = (-1 : ℝ) ^ n *
        ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
          ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ)) *
          ((-1 : ℝ) ^ s * (n.choose s : ℝ)) *
          (∫ y in (0 : ℝ)..t, (∫ x in (0 : ℝ)..1, x ^ r / (1 - x * y)) * y ^ s) := by
    intro t ht0 ht1
    dsimp only [I]
    have hinner : ∀ y ∈ Set.uIcc (0 : ℝ) t,
        (∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1)) * (1 - y) ^ n =
        (-1 : ℝ) ^ n *
          ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
            ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ)) *
            ((-1 : ℝ) ^ s * (n.choose s : ℝ)) *
            ((∫ x in (0 : ℝ)..1, x ^ r / (1 - x * y)) * y ^ s) := by
      intro y hy
      rw [Set.uIcc_of_le ht0] at hy
      have hy0 : 0 ≤ y := hy.1
      have hy1 : y < 1 := hy.2.trans_lt ht1
      rw [← beukers_ibp n hy0 hy1]
      have hpoly : ∫ x in (0 : ℝ)..1, beukersPoly n x / (1 - x * y) =
          ∑ r ∈ range (n + 1),
            ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ)) *
            (∫ x in (0 : ℝ)..1, x ^ r / (1 - x * y)) := by
        unfold beukersPoly
        simp_rw [sum_div]
        rw [intervalIntegral.integral_finsetSum]
        · refine sum_congr rfl fun r _ => ?_
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext x; ring
        · intro r _
          have heq : (fun x : ℝ => ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ)) *
              x ^ r / (1 - x * y)) =
              (fun x : ℝ => ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ)) *
                (x ^ r / (1 - x * y))) := by ext x; ring
          rw [heq]
          exact (intervalIntegrable_monomial_div r hy0 hy1).const_mul _
      have hbin : (1 - y) ^ n =
          ∑ s ∈ range (n + 1), (-1 : ℝ) ^ s * (n.choose s : ℝ) * y ^ s := by
        rw [sub_eq_add_neg, add_comm, add_pow]
        refine sum_congr rfl fun s _ => ?_
        rw [neg_eq_neg_one_mul, mul_pow, one_pow, mul_one]; ring
      rw [hpoly, hbin, mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      ring
    rw [intervalIntegral.integral_congr hinner]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hcont_term : ∀ r s : ℕ,
        ContinuousOn (fun y : ℝ =>
          ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ)) *
          ((-1 : ℝ) ^ s * (n.choose s : ℝ)) *
          ((∫ x in (0 : ℝ)..1, x ^ r / (1 - x * y)) * y ^ s)) (Set.Icc 0 t) := fun r s =>
      continuousOn_const.mul ((continuousOn_integral_monomial r ht0 ht1).mul (by fun_prop))
    have hint_term : ∀ r s : ℕ,
        IntervalIntegrable (fun y : ℝ =>
          ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ)) *
          ((-1 : ℝ) ^ s * (n.choose s : ℝ)) *
          ((∫ x in (0 : ℝ)..1, x ^ r / (1 - x * y)) * y ^ s)) volume 0 t := fun r s =>
      (hcont_term r s).intervalIntegrable_of_Icc ht0
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun r _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun s _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro s _; exact hint_term r s
    · intro r _
      exact (continuousOn_finsetSum _ fun s _ => hcont_term r s).intervalIntegrable_of_Icc ht0
  have hI_tendsto : Tendsto I (𝓝[<] 1) (𝓝 ((beukersA n : ℝ) * (π ^ 2 / 6) + (beukersB n : ℝ))) := by
    rw [beukers_linear_form_eq]
    have hev : ∀ᶠ t : ℝ in 𝓝[<] 1,
        I t = (-1 : ℝ) ^ n *
          ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
            ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ)) *
            ((-1 : ℝ) ^ s * (n.choose s : ℝ)) *
            (∫ y in (0 : ℝ)..t, (∫ x in (0 : ℝ)..1, x ^ r / (1 - x * y)) * y ^ s) := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact hI_eq t ht.1.le ht.2
    rw [tendsto_congr' hev]
    refine Tendsto.const_mul _ ?_
    refine tendsto_finsetSum _ fun r _ => ?_
    refine tendsto_finsetSum _ fun s _ => ?_
    exact (tendsto_double_integral_monomial r s).const_mul _
  have hI_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, I t ≤ (451 / 5000 : ℝ) ^ n * (π ^ 2 / 6) := by
    intro t ht
    dsimp only [I]
    have hinner_le : ∀ y ∈ Set.Icc (0 : ℝ) t,
        (∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1)) * (1 - y) ^ n ≤
        (451 / 5000 : ℝ) ^ n * ∫ x in (0 : ℝ)..1, 1 / (1 - x * y) := by
      intro y hy
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
      · refine ContinuousOn.intervalIntegrable fun x hx => ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        have hne : 1 - x * y ≠ 0 := by nlinarith [hx.1, hx.2, hy.1, hy.2, ht.2]
        have hc : ContinuousAt
            (fun u : ℝ => u ^ n * (1 - u) ^ n * y ^ n / (1 - u * y) ^ (n + 1) * (1 - y) ^ n) x :=
          ContinuousAt.mul
            (ContinuousAt.div
              (((continuousAt_id.pow n).mul ((continuousAt_const.sub continuousAt_id).pow n)).mul
                continuousAt_const)
              ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).pow (n + 1))
              (pow_ne_zero _ hne))
            continuousAt_const
        exact hc.continuousWithinAt
      · have hint0 := intervalIntegrable_monomial_div 0 hy.1 (hy.2.trans_lt ht.2)
        simpa only [pow_zero] using hint0.const_mul ((451 / 5000 : ℝ) ^ n)
      · intro x hx
        have hden : 0 < 1 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2, ht.2]
        have hk := beukers_kernel_le hx.1 hx.2 hy.1 (hy.2.trans_lt ht.2)
        have hx0 : 0 ≤ x := hx.1
        have hy0 : 0 ≤ y := hy.1
        have h1x : 0 ≤ 1 - x := by linarith [hx.2]
        have h1y : 0 ≤ 1 - y := by linarith [hy.2, ht.2]
        have hk0 : 0 ≤ x * (1 - x) * y * (1 - y) / (1 - x * y) := by positivity
        have hpow := pow_le_pow_left₀ hk0 hk n
        have hrew : x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1) * (1 - y) ^ n =
            (x * (1 - x) * y * (1 - y) / (1 - x * y)) ^ n * (1 / (1 - x * y)) := by
          rw [div_pow, mul_pow, mul_pow, mul_pow, pow_succ]
          field_simp [hden.ne']
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hpow (by positivity)
    have hint_lhs : IntervalIntegrable (fun y : ℝ =>
        (∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1)) * (1 - y) ^ n)
        volume 0 t :=
      (continuousOn_beukers_inner n ht.1.le ht.2).intervalIntegrable_of_Icc ht.1.le
    have hint_rhs : IntervalIntegrable (fun y : ℝ =>
        (451 / 5000 : ℝ) ^ n * ∫ x in (0 : ℝ)..1, 1 / (1 - x * y)) volume 0 t := by
      have hc := continuousOn_integral_monomial 0 ht.1.le ht.2
      simp only [pow_zero] at hc
      exact (continuousOn_const.mul hc).intervalIntegrable_of_Icc ht.1.le
    have hstep := intervalIntegral.integral_mono_on ht.1.le hint_lhs hint_rhs hinner_le
    rw [intervalIntegral.integral_const_mul] at hstep
    have hbase : ∫ y in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1, (1 : ℝ) / (1 - x * y) ≤ π ^ 2 / 6 := by
      have h00 := double_integral_monomial_geom 0 0 ht.1.le ht.2
      simp only [pow_zero, mul_one, add_zero] at h00
      rw [← h00.tsum_eq, ← hasSum_one_div_sq_shift.tsum_eq]
      refine Summable.tsum_le_tsum (fun m => ?_) h00.summable hasSum_one_div_sq_shift.summable
      rw [sq]
      gcongr
      exact pow_le_one₀ ht.1.le ht.2.le
    calc I t ≤ (451 / 5000 : ℝ) ^ n * ∫ y in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1, 1 / (1 - x * y) := hstep
      _ ≤ (451 / 5000 : ℝ) ^ n * (π ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
  have hI_pos : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1, c ≤ I t := by
    refine ⟨I (1 / 2), ?_, ?_⟩
    · dsimp only [I]
      refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1 / 2)
        (continuousOn_beukers_inner n (by norm_num) (by norm_num)) ?_ ?_
      · intro y hy
        have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1) := by
          refine intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_
          have hx0 : 0 ≤ x := hx.1
          have hy0 : 0 ≤ y := hy.1.le
          have hden : 0 < 1 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2]
          have h1x : 0 ≤ 1 - x := by linarith [hx.2]
          positivity
        exact mul_nonneg hnn (pow_nonneg (by linarith [hy.2]) n)
      · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
        refine mul_pos ?_ (pow_pos (by norm_num) n)
        refine intervalIntegral.integral_pos zero_lt_one ?_ ?_
          ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by positivity⟩
        · intro x hx
          have hne : 1 - x * (1 / 4 : ℝ) ≠ 0 := by nlinarith [hx.1, hx.2]
          have hc : ContinuousAt
              (fun u : ℝ => u ^ n * (1 - u) ^ n * (1 / 4 : ℝ) ^ n / (1 - u * (1 / 4)) ^ (n + 1)) x :=
            ContinuousAt.div
              (((continuousAt_id.pow n).mul ((continuousAt_const.sub continuousAt_id).pow n)).mul
                continuousAt_const)
              ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).pow (n + 1))
              (pow_ne_zero _ hne)
          exact hc.continuousWithinAt
        · intro x hx
          have hx0 : 0 ≤ x := hx.1.le
          have hden : 0 < 1 - x * (1 / 4 : ℝ) := by nlinarith [hx.1, hx.2]
          have h1x : 0 ≤ 1 - x := by linarith [hx.2]
          positivity
    · intro t ht
      have hsplit : I t = I (1 / 2) +
          ∫ y in (1 / 2 : ℝ)..t,
            (∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1)) * (1 - y) ^ n := by
        dsimp only [I]
        have hint : IntervalIntegrable (fun y : ℝ =>
            (∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1)) * (1 - y) ^ n)
            volume 0 t :=
          (continuousOn_beukers_inner n (by linarith [ht.1]) ht.2).intervalIntegrable_of_Icc
            (by linarith [ht.1])
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hint.mono_set (Set.uIcc_subset_uIcc_left
            (by rw [Set.uIcc_of_le (by linarith [ht.1])]; exact ⟨by norm_num, ht.1.le⟩)))
          (hint.mono_set (Set.uIcc_subset_uIcc_right
            (by rw [Set.uIcc_of_le (by linarith [ht.1])]; exact ⟨by norm_num, ht.1.le⟩)))).symm
      rw [hsplit]
      have hnn : 0 ≤ ∫ y in (1 / 2 : ℝ)..t,
          (∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1)) * (1 - y) ^ n := by
        refine intervalIntegral.integral_nonneg ht.1.le fun y hy => ?_
        have hnnx : 0 ≤ ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1) := by
          refine intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_
          have hx0 : 0 ≤ x := hx.1
          have hy0 : 0 ≤ y := by linarith [hy.1]
          have hden : 0 < 1 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2, ht.2]
          have h1x : 0 ≤ 1 - x := by linarith [hx.2]
          positivity
        exact mul_nonneg hnnx (pow_nonneg (by linarith [hy.2, ht.2]) n)
      linarith
  obtain ⟨c, hcpos, hc⟩ := hI_pos
  constructor
  · have hge : c ≤ (beukersA n : ℝ) * (π ^ 2 / 6) + (beukersB n : ℝ) :=
      ge_of_tendsto hI_tendsto (by
        filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
        exact hc t ht)
    linarith
  · exact le_of_tendsto hI_tendsto (by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact hI_le t ht)

lemma beukersA_sign (n : ℕ) :
    (Even n → 0 < beukersA n) ∧ (Odd n → beukersA n < 0) := by
  have hsum_pos : (0 : ℤ) < ∑ r ∈ range (n + 1), (n.choose r : ℤ) ^ 2 * ((n + r).choose r : ℤ) := by
    have h0 : (1 : ℤ) ≤ ∑ r ∈ range (n + 1), (n.choose r : ℤ) ^ 2 * ((n + r).choose r : ℤ) := by
      calc (1 : ℤ) = (n.choose 0 : ℤ) ^ 2 * ((n + 0).choose 0 : ℤ) := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun r => (n.choose r : ℤ) ^ 2 * ((n + r).choose r : ℤ))
            (fun r _ => by positivity) (mem_range.2 (Nat.succ_pos n))
    omega
  unfold beukersA
  constructor
  · intro he; rw [he.neg_one_pow, one_mul]; exact hsum_pos
  · intro ho; rw [ho.neg_one_pow, neg_one_mul]; omega

end PiIrrationality42

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c8631bb2ee67dd88fda8d492e703a863c008633/proofs/oeis-a047872.lean#L418-L639 (via LTS Wiki)
-- Credit: @Jon-Ingvar-Skanoy and @wezn (A047872, PRs 12233 and 65753)

/-!
Apache-2.0. From the Apache-2.0 Left to Solve repository.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Adapted from https://github.com/lefttosolve2/open-math-agents/blob/9c8631bb2ee67dd88fda8d492e703a863c008633/proofs/oeis-a047872.lean#L418-L639
Blob a3b844623d1b6b36fa04650d8fc53b085fb6cffc.
Proof history includes @Jon-Ingvar-Skanoy (PR 12233) and @wezn (PR 65753).
D. Hanson, On the product of the primes (1972), https://doi.org/10.4153/CMB-1972-007-7
Change: standalone extraction, importing only Mathlib.
-/

section

namespace A047872

private def lcmCheck : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, start, d, b =>
    let d' := Nat.lcm (start+1) d
    let b' := b*3
    decide (d' ≤ b') && lcmCheck k (start+1) d' b'

private theorem lcmUpto_succ (s : ℕ) :
    Nat.lcmUpto (s + 1) = Nat.lcm (s + 1) (Nat.lcmUpto s) := by
  have h : Finset.Icc 1 (s+1) = insert (s+1) (Finset.Icc 1 s) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [Nat.lcmUpto, h, Finset.lcm_insert]
  rfl

private theorem check_sound (k s : ℕ)
    (h : lcmCheck k s (Nat.lcmUpto s) (3 ^ s) = true) :
    ∀ j, s < j → j ≤ s+k → Nat.lcmUpto j ≤ 3 ^ j := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [lcmCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← lcmUpto_succ, ← pow_succ] at h
    intro j hj hj'
    rcases (show s+1 ≤ j by omega).eq_or_lt with e | hlt
    · simpa [← e] using h.1
    · exact ih (s+1) h.2 j hlt (by omega)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem checked4096 : lcmCheck 4096 0 1 1 = true := by decide

/-- A single kernel-evaluated table verifies the small range in Hanson's estimate. -/
theorem hansonFinite {n : ℕ} (hn : n ≤ 4096) : Nat.lcmUpto n ≤ 3^n := by
  by_cases h : n = 0
  · subst n; simp [Nat.lcmUpto]
  · exact check_sound 4096 0 (by simpa [Nat.lcmUpto] using checked4096) n (by omega) hn

end A047872

end

section

namespace A047872

open Finset Nat

private theorem div_swap (n a b : ℕ) : n / a / b = n / b / a := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm a b, ← Nat.div_div_eq_div_mul]

/-- The five denominators have reciprocal sum one. Below 1806, the
last term vanishes and the other four reciprocals sum to less than one. -/
private theorem floor_count (t : ℕ) (ht : 0 < t) :
    t / 2 + t / 3 + t / 7 + t / 43 + t / 1806 + (if t < 1806 then 1 else 0) ≤ t := by
  split <;> omega

/-- The fixed Egyptian-fraction partition yields a factorial divisibility.
The remaining lcm has argument smaller by a factor of 1806. -/
theorem hansonFactorialDvd (n : ℕ) :
    lcmUpto n * (n/2).factorial * (n/3).factorial * (n/7).factorial *
      (n/43).factorial * (n/1806).factorial ∣ n.factorial * lcmUpto (n/1806) := by
  apply (factorization_le_iff_dvd (by positivity [lcmUpto_pos n])
    (by positivity [lcmUpto_pos (n / 1806)])).mp
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity [lcmUpto_pos n, lcmUpto_pos (n/1806)]) only [Nat.factorization_mul,
      Finsupp.coe_add, Pi.add_apply, factorization_lcmUpto _ hp]
    let b := p.log n + 1
    have hb (d : ℕ) : p.log (n/d) < b :=
      Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_self n d))
    rw [factorization_factorial hp (hb 2), factorization_factorial hp (hb 3),
      factorization_factorial hp (hb 7), factorization_factorial hp (hb 43),
      factorization_factorial hp (hb 1806), factorization_factorial hp (Nat.lt_succ_self (p.log n))]
    have hpoint (i : ℕ) (hi : i ∈ Ico 1 b) :
        n / 2 / p^i + n / 3 / p^i + n / 7 / p^i + n / 43 / p^i +
          n / 1806 / p^i + (if p.log (n/1806) + 1 ≤ i then 1 else 0) ≤ n / p^i := by
      have hi' := mem_Ico.mp hi
      have hn : n ≠ 0 := by
        rintro rfl
        simp [b] at hi
      have hpow : p^i ≤ n := (le_log_iff_pow_le hp.one_lt hn).mp (by simpa [b] using hi'.2)
      have hdiv : 0 < n / p^i := Nat.div_pos hpow (pow_pos hp.pos _)
      rw [div_swap n 2, div_swap n 3, div_swap n 7, div_swap n 43, div_swap n 1806]
      have hcut : p.log (n/1806) + 1 ≤ i ↔ n / p^i < 1806 := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), Nat.mul_comm 1806,
          ← Nat.div_lt_iff_lt_mul (by decide : 0 < 1806)]
        constructor
        · exact fun h => Nat.lt_pow_of_log_lt hp.one_lt h
        · intro h
          by_cases hzero : n / 1806 = 0
          · simp [hzero]; omega
          · exact lt_of_not_ge (fun hl => h.not_ge ((Nat.le_log_iff_pow_le hp.one_lt hzero).mp hl))
      simp only [hcut]
      exact floor_count _ hdiv
    have hsum := sum_le_sum hpoint
    simp only [sum_add_distrib, sum_boole] at hsum
    rw [Ico_filter_le, Nat.card_Ico] at hsum
    have hsmall := Nat.log_mono_right (b := p) (Nat.div_le_self n 1806)
    dsimp [b] at hsum ⊢
    rw [max_eq_right (by omega)] at hsum
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private def hansonDen : Fin 5 → ℕ := ![2,3,7,43,1806]

private theorem hansonMultinomial (a : Fin 5 → ℕ) :
    Nat.multinomial univ a ≤ ∏ i, (hansonDen i)^(a i) := by
  let w : Fin 5 → ℚ := fun i => (hansonDen i : ℚ)⁻¹
  have hw : ∑ i, w i = 1 := by norm_num [w, hansonDen, Fin.sum_univ_succ]
  have hmem : a ∈ piAntidiag univ (∑ i, a i) := by simp
  have h := single_le_sum (f := fun k : Fin 5 → ℕ =>
    (Nat.multinomial univ k : ℚ) * ∏ i, w i^k i)
    (fun k _ => by
      have hw' (i : Fin 5) : 0 ≤ w i := by dsimp [w]; positivity
      positivity) hmem
  rw [← sum_pow_eq_sum_piAntidiag, hw, one_pow] at h
  have hpos : 0 < ∏ i, (hansonDen i : ℚ)^a i := by
    apply prod_pos
    intro i _
    exact pow_pos (by fin_cases i <;> norm_num [hansonDen]) _
  simp only [w, inv_pow, prod_inv_distrib] at h
  have hh := (div_le_iff₀ hpos).mp (show (Nat.multinomial univ a : ℚ) / _ ≤ 1 by
    rwa [div_eq_mul_inv])
  exact_mod_cast (by simpa using hh : (Nat.multinomial univ a : ℚ) ≤ ∏ i, (hansonDen i : ℚ)^a i)

private theorem hansonRec (n : ℕ) (hn : 0 < n) :
    lcmUpto n ≤ n^4 * (∏ i, hansonDen i ^ (n / hansonDen i)) * lcmUpto (n/1806) := by
  let a := fun i => n / hansonDen i
  let s := ∑ i, a i
  let F := ∏ i, (a i).factorial
  have hs : s ≤ n ∧ n ≤ s + 4 := by
    simp only [s,a,hansonDen, Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Finset.sum_empty, Finset.univ_eq_empty, Nat.add_zero]
    omega
  have hstart : lcmUpto n * F ≤ n.factorial * lcmUpto (n/1806) := by
    have hh := Nat.le_of_dvd (by positivity [lcmUpto_pos (n/1806)]) (hansonFactorialDvd n)
    simpa [F,a,hansonDen, Fin.prod_univ_succ, Nat.mul_assoc] using hh
  have hfrac : n.factorial ≤ s.factorial * n^4 := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le n s)
    rw [show n - (n - s) = s by omega] at h
    rw [← h]
    exact Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans
      (pow_le_pow_right₀ hn (show n - s ≤ 4 by omega)))
  have hmulti : F * Nat.multinomial univ a = s.factorial := Nat.multinomial_spec _ _
  have hF : 0 < F := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  refine Nat.le_of_mul_le_mul_right ?_ hF
  calc
    _ ≤ n.factorial * lcmUpto (n/1806) := hstart
    _ ≤ (s.factorial * n^4) * lcmUpto (n/1806) := Nat.mul_le_mul_right _ hfrac
    _ = (n^4 * Nat.multinomial univ a * lcmUpto (n/1806)) * F := by rw [← hmulti]; ac_rfl
    _ ≤ _ := by gcongr; exact hansonMultinomial a

private theorem hansonWeightPow (n : ℕ) :
    (∏ i, hansonDen i^(n / hansonDen i))^1806 ≤
    (∏ i, hansonDen i^(1806 / hansonDen i))^n := by
  simp only [← Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro i _
  simp only [← pow_mul]
  apply pow_le_pow_right₀
  · fin_cases i <;> decide
  · fin_cases i <;> simp [hansonDen] <;> omega

private theorem hansonWeightFit :
    2^40 * (∏ i, hansonDen i^(1806 / hansonDen i)) ≤ 3^1805 := by
  decide +kernel

private theorem hansonPolyFit (n : ℕ) (hn : 4096 ≤ n) : (n^4)^1806 ≤ (2^40)^n := by
  have blocks (k : ℕ) (hk : 16 ≤ k) : 256 * (k+1) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      omega
  have h : n ≤ 2^(n/256) := (show n ≤ 256 * (n/256+1) by omega).trans
    (blocks _ (by omega))
  calc
    _ = n ^ (4*1806) := (pow_mul ..).symm
    _ ≤ (2^(n/256))^(4*1806) := Nat.pow_le_pow_left h _
    _ ≤ (2^40)^n := by
      simp only [← pow_mul]
      apply pow_le_pow_right₀ (by decide)
      omega

private theorem hansonPowerStep (n W H : ℕ) (hn : 4096 ≤ n) (hweight : W^1806 ≤ H^n)
    (hfit : 2^40 * H ≤ 3^1805) (hrec : lcmUpto n ≤ n^4 * W * 3^(n/1806)) :
    lcmUpto n ≤ 3^n := by
  have hs : (3^(n/1806) : ℕ)^1806 ≤ 3^n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by decide) (Nat.div_mul_le_self _ _)
  have hr := pow_le_pow_left₀ (Nat.zero_le _) hrec 1806
  simp only [mul_pow] at hr
  have hcost := Nat.mul_le_mul (Nat.mul_le_mul (hansonPolyFit n hn) hweight) hs
  have hbudget := Nat.mul_le_mul_right (3^n) (Nat.pow_le_pow_left hfit n)
  rw [mul_pow] at hbudget
  have hlast : ((3 : ℕ)^1805)^n * 3^n = (3^n)^1806 := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hlast] at hbudget
  have hfinal : (lcmUpto n)^1806 ≤ (3^n)^1806 := Nat.le_trans hr (Nat.le_trans hcost hbudget)
  exact le_of_pow_le_pow_left₀ (by decide : (1806 : ℕ) ≠ 0) (Nat.zero_le _) hfinal

/-- Hanson's bound for the lcm of the first `n` positive integers. -/
theorem hansonBound (n : ℕ) : Nat.lcmUpto n ≤ 3^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 4096
    · exact hansonFinite hn
    · apply hansonPowerStep n _ _ (by omega) (hansonWeightPow n) hansonWeightFit
      exact (hansonRec n (by omega)).trans (Nat.mul_le_mul_left _
        (ih _ (Nat.div_lt_self (by omega) (by decide))))

end A047872

end

/-!
Explicit bounds with no eventual constants. The weights 8/5 and 25/39
come from @bigdegenenergy's coefficient estimate. Retaining one factor
binom(n,r) in the sum removes both the factor n+1 and the need to
introduce a larger base with an unspecified constant.
-/
namespace A062964.Effective
open PiIrrationality42 Finset Real

lemma binomial_sum (n : ℕ) (t : ℝ) :
    ∑ r ∈ range (n+1), (n.choose r:ℝ) * t^r = (t+1)^n := by
  rw [add_pow]
  exact sum_congr rfl (fun r _ => by rw [one_pow,mul_one,mul_comm])

lemma binomial_bound (n r : ℕ) (hr : r ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    (n.choose r:ℝ) * t^r ≤ (t+1)^n := by
  rw [← binomial_sum]
  exact single_le_sum (f:=fun j => (n.choose j:ℝ)*t^j)
    (fun _ _ => by positivity) (mem_range.mpr (by omega))

lemma paired (n r : ℕ) (hr : r ≤ n) :
    (n.choose r:ℝ) * (n+r).choose r ≤ (64/15:ℝ)^n * (8/5:ℝ)^r := by
  have h₁ := binomial_bound n r hr (8/5) (by norm_num)
  have h₂ := binomial_bound (n+r) r (by omega) (25/39) (by norm_num)
  have h := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [mul_mul_mul_comm,← mul_pow,pow_add,← mul_assoc,← mul_pow] at h
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (40/39:ℝ)^r by positivity)
  rw [mul_assoc ((64/15:ℝ)^n),← mul_pow]
  norm_num at h ⊢
  exact h

theorem explicit_A (n : ℕ) : |(beukersA n:ℝ)| ≤ (832/75:ℝ)^n := by
  unfold beukersA
  push_cast
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (sum_nonneg fun r _ => by positivity)]
  calc
    _ ≤ ∑ r ∈ range (n+1), (64/15:ℝ)^n * ((n.choose r:ℝ) * (8/5)^r) := by
      refine sum_le_sum (fun r hr => ?_)
      have hh := mul_le_mul_of_nonneg_left (paired n r (by have := mem_range.mp hr; omega))
        (Nat.cast_nonneg (α:=ℝ) (n.choose r))
      linarith only [hh]
    _ = _ := by rw [← mul_sum,binomial_sum,← mul_pow]; norm_num

lemma height (n : ℕ) :
    (Nat.lcmUpto n:ℝ)^2 * |(beukersA n:ℝ)| ≤ (100:ℝ)^n := by
  have h : (Nat.lcmUpto n:ℝ) ≤ 3^n := by exact_mod_cast A047872.hansonBound n
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) h 2) (explicit_A n)
    (abs_nonneg _) (by positivity)) ?_
  rw [← pow_mul,mul_comm n,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end A062964.Effective

/-! An integer linear form in π² with a choice of sign on the leading
coefficient. The choice costs only one extra index. -/
namespace A062964.Effective
open Real PiIrrationality42

lemma signed (n : ℕ) (x : ℝ) :
    ∃ m, n ≤ m ∧ m ≤ n+1 ∧ (beukersA m:ℝ)*x ≤ 0 := by
  by_cases h : x ≤ 0
  · obtain ⟨m,hl,hu,he⟩ : ∃ m, n ≤ m ∧ m ≤ n+1 ∧ Even m := by
      rcases Nat.even_or_odd n with hn | hn
      · exact ⟨n,le_rfl,Nat.le_succ n,hn⟩
      · exact ⟨n+1,Nat.le_succ n,le_rfl,hn.add_one⟩
    exact ⟨m,hl,hu,mul_nonpos_of_nonneg_of_nonpos
      (by exact_mod_cast ((beukersA_sign m).1 he).le) h⟩
  · obtain ⟨m,hl,hu,he⟩ : ∃ m, n ≤ m ∧ m ≤ n+1 ∧ Odd m := by
      rcases Nat.even_or_odd n with hn | hn
      · exact ⟨n+1,Nat.le_succ n,le_rfl,hn.add_one⟩
      · exact ⟨n,le_rfl,Nat.le_succ n,hn⟩
    exact ⟨m,hl,hu,mul_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast ((beukersA_sign m).2 he).le) (le_of_not_ge h)⟩

theorem form (n : ℕ) (x : ℝ) :
    ∃ a b : ℤ, (a:ℝ)*x ≤ 0 ∧ |(a:ℝ)| ≤ 100^(n+1) ∧
      0 < a*π^2+b ∧ a*π^2+b ≤ 16*(4059/5000:ℝ)^n := by
  obtain ⟨m,hl,hu,he⟩ := signed n x
  obtain ⟨p,hp⟩ := beukersB_denom_int m
  obtain ⟨ha,hb⟩ := beukers_integral_bounds m
  have hlcm : (0:ℝ) < Nat.lcmUpto m := by exact_mod_cast Nat.lcmUpto_pos m
  have hsize : (Nat.lcmUpto m:ℝ) ≤ 3^m := by exact_mod_cast A047872.hansonBound m
  refine ⟨(Nat.lcmUpto m:ℤ)^2*beukersA m,6*p,?_⟩
  push_cast
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) he
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (height m).trans (pow_le_pow_right₀ (by norm_num) hu)
  have eq : (Nat.lcmUpto m:ℝ)^2 * beukersA m * π^2 + 6*p =
      6 * (Nat.lcmUpto m:ℝ)^2 * (beukersA m * (π^2/6) + beukersB m) := by rw [hp]; ring
  rw [eq]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 6 * ((3:ℝ)^m)^2 * ((451/5000:ℝ)^m * (π^2/6)) := by gcongr
    _ = π^2 * (4059/5000:ℝ)^m := by
      rw [← pow_mul,mul_comm m,pow_mul]
      rw [show (4059/5000:ℝ)=3^2*(451/5000) by norm_num,mul_pow]
      ring
    _ ≤ 16 * (4059/5000:ℝ)^n :=
      mul_le_mul (by nlinarith [pi_lt_four,pi_pos])
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl) (by positivity) (by norm_num)

end A062964.Effective

/-! Effective isolation of all sufficiently late hexadecimal prefixes.
The argument uses only integer linear forms and elementary bounds. -/
namespace A062964.Effective
open Real

lemma integer_gap (a b p : ℤ) (y : ℝ) (hs : (a:ℝ)*(y^2-p^2) ≤ 0)
    (hp : 0 < (a:ℝ)*y^2+b) (hu : (a:ℝ)*y^2+b < 1/2) :
    1 < 2 * |(a:ℝ)| * |y+p| * |y-p| := by
  have h1 : 0 < (a:ℝ)*p^2+b := by linarith only [hp,hs]
  have h2 : (1:ℤ) ≤ a*p^2+b := by
    have : (0:ℤ) < a*p^2+b := by exact_mod_cast h1
    omega
  have h3 : (1:ℝ) ≤ (a:ℝ)*p^2+b := by exact_mod_cast h2
  rw [mul_assoc 2, mul_assoc 2,← abs_mul,← abs_mul]
  exact lt_of_lt_of_le (by linarith only [h3,hu])
    (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num : (0:ℝ) ≤ 2))

lemma loss (k : ℕ) (hk : 42 ≤ k) :
    ((16:ℝ)^k)^2 * (16*(4059/5000:ℝ)^(27*k)) < 1/2 := by
  have h1 : (16:ℝ)^2 * (4059/5000:ℝ)^27 ≤ 23/25 := by norm_num
  have h2 : (16:ℝ)*(23/25:ℝ)^42 < 1/2 := by norm_num
  calc
    _ = 16 * ((16:ℝ)^2 * (4059/5000:ℝ)^27)^k := by
      rw [mul_pow,← pow_mul,mul_comm k 2,pow_mul,pow_mul (4059/5000:ℝ) 27]; ring
    _ ≤ 16 * (23/25:ℝ)^42 := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) h1 _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)) (by norm_num)
    _ < _ := h2

lemma size (k : ℕ) (hk : 42 ≤ k) :
    2*(100:ℝ)^(27*k+1)*(9*16^k) ≤ 16^(46*k) := by
  have h : (100:ℝ)^27 * 16 ≤ (16:ℝ)^46 := by norm_num
  have hb : 1800*((100:ℝ)^27 * 16)^42 ≤ ((16:ℝ)^46)^42 := by
    exact_mod_cast (by decide +kernel :
      (1800:ℕ)*(100^27 * 16)^42 ≤ (16^46)^42)
  have ha : (1800:ℝ) * (100^27*16)^k ≤ ((16:ℝ)^46)^k := by
    induction k,hk using Nat.le_induction with
    | base => exact hb
    | succ k _ ih =>
      rw [pow_succ,pow_succ ((16:ℝ)^46),← mul_assoc]
      exact mul_le_mul ih h (by positivity) (by positivity)
  rw [mul_pow] at ha
  rw [pow_succ,pow_mul,pow_mul 16 46]
  linarith only [ha]

theorem late (k : ℕ) (hk : 42 ≤ k) (p : ℤ) :
    1 < (16:ℝ)^(46*k)*|π*16^k-p| := by
  by_contra! h
  have hq : (1:ℝ) ≤ 16^k := one_le_pow₀ (by norm_num)
  have hy : |π*16^k-p| ≤ 1 := le_trans
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16))) h
  have hb : |π*16^k+p| ≤ 9*16^k := by
    obtain ⟨hl,hu⟩ := abs_le.mp hy
    have h1 := mul_lt_mul_of_pos_right pi_lt_four (show (0:ℝ)<16^k by positivity)
    have h2 : 0 < π*16^k := by positivity
    rw [abs_le]
    constructor <;> linarith only [hl,hu,hq,h1,h2]
  obtain ⟨a,b,hs,hm,hp,hu⟩ := form (27*k) ((π*16^k)^2-p^2)
  have he : (a:ℝ)*(π*16^k)^2 + ((b*(16^k)^2:ℤ):ℝ) =
      ((16:ℝ)^k)^2 * (a*π^2+b) := by push_cast; ring
  have hpos : 0 < (a:ℝ)*(π*16^k)^2 + ((b*(16^k)^2:ℤ):ℝ) := by rw [he]; positivity
  have hsmall : (a:ℝ)*(π*16^k)^2 + ((b*(16^k)^2:ℤ):ℝ) < 1/2 := by
    rw [he]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (by positivity)) (loss k hk)
  apply (not_lt_of_ge h)
  refine (integer_gap a _ p _ hs hpos hsmall).trans_le ?_
  exact mul_le_mul_of_nonneg_right ((mul_le_mul
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)) hb
      (abs_nonneg _) (by positivity)).trans (size k hk)) (abs_nonneg _)

end A062964.Effective

/-! Analytic input for the Bailey–Crandall question. The source declaration is used only for its definitions. -/
namespace A062964
open OMA.S_oeis_a062964

-- Credit: @pankajarm, integral formula from the accepted R2.H1 proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a062964.R2.H1.lean#L11-L12 (via LTS Wiki)
private noncomputable def bbpPoly (u : ℝ) : ℝ :=
  4 - 2 * u ^ 3 - u ^ 4 - u ^ 5

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a062964.R2.H1.lean#L14-L15 (via LTS Wiki)
private noncomputable def bbpIntegrand (u : ℝ) : ℝ :=
  16 * bbpPoly u / (16 - u ^ 8)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a062964.R2.H1.lean#L17-L18 (via LTS Wiki)
private noncomputable def bbpAntideriv (u : ℝ) : ℝ :=
  2 * Real.log (2 - u ^ 2) - 2 * Real.log (u ^ 2 - 2 * u + 2) + 4 * Real.arctan (u - 1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a062964.R2.H1.lean#L20-L23 (via LTS Wiki)
private noncomputable def bbpTerm (k : ℕ) : ℝ :=
  (120 * ((k : ℝ) + 1) ^ 2 - 89 * ((k : ℝ) + 1) + 16) /
    (512 * ((k : ℝ) + 1) ^ 4 - 1024 * ((k : ℝ) + 1) ^ 3 +
      712 * ((k : ℝ) + 1) ^ 2 - 206 * ((k : ℝ) + 1) + 21)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a062964.R2.H1.lean#L25-L32 (via LTS Wiki)
private lemma bbpPoly_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ bbpPoly u := by
  have hfact : bbpPoly u = (1 - u) * (4 + 4 * u + 4 * u ^ 2 + 2 * u ^ 3 + u ^ 4) := by
    unfold bbpPoly
    ring
  rw [hfact]
  have h1 : 0 ≤ 1 - u := by linarith
  have h2 : 0 ≤ 4 + 4 * u + 4 * u ^ 2 + 2 * u ^ 3 + u ^ 4 := by positivity
  exact mul_nonneg h1 h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a062964.R2.H1.lean#L39-L41 (via LTS Wiki)
private lemma denom_ge_fifteen {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 15 ≤ 16 - u ^ 8 := by
  have h : u ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a062964.R2.H1.lean#L43-L63 (via LTS Wiki)
private lemma bbpTerm_eq_partial (k : ℕ) :
    bbpTerm k = 4 / (8 * (k : ℝ) + 1) - 2 / (8 * (k : ℝ) + 4) -
      1 / (8 * (k : ℝ) + 5) - 1 / (8 * (k : ℝ) + 6) := by
  unfold bbpTerm
  have h1 : (8 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (8 * (k : ℝ) + 4) ≠ 0 := by positivity
  have h5 : (8 * (k : ℝ) + 5) ≠ 0 := by positivity
  have h6 : (8 * (k : ℝ) + 6) ≠ 0 := by positivity
  have hd : 512 * ((k : ℝ) + 1) ^ 4 - 1024 * ((k : ℝ) + 1) ^ 3 +
      712 * ((k : ℝ) + 1) ^ 2 - 206 * ((k : ℝ) + 1) + 21 =
      (8 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (8 * (k : ℝ) + 5) * (4 * (k : ℝ) + 3) := by
    ring
  have hd0 : 512 * ((k : ℝ) + 1) ^ 4 - 1024 * ((k : ℝ) + 1) ^ 3 +
      712 * ((k : ℝ) + 1) ^ 2 - 206 * ((k : ℝ) + 1) + 21 ≠ 0 := by
    rw [hd]
    positivity
  rw [div_sub_div _ _ h1 h4,
    div_sub_div _ _ (mul_ne_zero h1 h4) h5,
    div_sub_div _ _ (mul_ne_zero (mul_ne_zero h1 h4) h5) h6,
    div_eq_div_iff hd0 (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h4) h5) h6)]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a062964.R2.H1.lean#L65-L69 (via LTS Wiki)
private lemma integral_pow_zero_one (m : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ m = 1 / ((m : ℝ) + 1) := by
  rw [integral_pow]
  have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
  rw [one_pow, zero_pow hm, sub_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a062964.R2.H1.lean#L71-L104 (via LTS Wiki)
private lemma bbpTerm_div_pow_eq_integral (k : ℕ) :
    bbpTerm k / (16 : ℝ) ^ k =
      ∫ u in (0 : ℝ)..1, bbpPoly u * (u ^ 8 / 16) ^ k := by
  have hfun : (fun u : ℝ => bbpPoly u * (u ^ 8 / 16) ^ k) =
      fun u : ℝ =>
        (4 / (16 : ℝ) ^ k) * u ^ (8 * k) -
        (2 / (16 : ℝ) ^ k) * u ^ (8 * k + 3) -
        (1 / (16 : ℝ) ^ k) * u ^ (8 * k + 4) -
        (1 / (16 : ℝ) ^ k) * u ^ (8 * k + 5) := by
    ext u
    unfold bbpPoly
    rw [div_pow, ← pow_mul]
    ring
  rw [hfun]
  have hi0 : IntervalIntegrable (fun u : ℝ => (4 / (16 : ℝ) ^ k) * u ^ (8 * k))
      MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun u : ℝ => (2 / (16 : ℝ) ^ k) * u ^ (8 * k + 3))
      MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi4 : IntervalIntegrable (fun u : ℝ => (1 / (16 : ℝ) ^ k) * u ^ (8 * k + 4))
      MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi5 : IntervalIntegrable (fun u : ℝ => (1 / (16 : ℝ) ^ k) * u ^ (8 * k + 5))
      MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub ((hi0.sub hi3).sub hi4) hi5,
      intervalIntegral.integral_sub (hi0.sub hi3) hi4,
      intervalIntegral.integral_sub hi0 hi3,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_pow_zero_one, integral_pow_zero_one,
      integral_pow_zero_one, integral_pow_zero_one,
      bbpTerm_eq_partial]
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a062964.R2.H1.lean#L106-L118 (via LTS Wiki)
private lemma x_cast_eq_sum_succ (m : ℕ) :
    (x (m + 1) : ℝ) = (16 : ℝ) ^ m * ∑ k ∈ Finset.range (m + 1), bbpTerm k / (16 : ℝ) ^ k := by
  induction m with
  | zero =>
    simp [x, bbpTerm]
  | succ m ih =>
    have hstep : (x (m + 1 + 1) : ℝ) = 16 * (x (m + 1) : ℝ) + bbpTerm (m + 1) := by
      simp only [x, bbpTerm]
      push_cast
      ring
    have h16 : (16 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    rw [Finset.sum_range_succ _ (m + 1), mul_add, mul_div_cancel₀ _ h16, pow_succ', mul_assoc,
      hstep, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a062964.R2.H1.lean#L120-L160 (via LTS Wiki)
private lemma hasDerivAt_bbpAntideriv {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    HasDerivAt bbpAntideriv (bbpIntegrand u) u := by
  have h1pos : 2 - u ^ 2 ≠ 0 := by nlinarith
  have h2pos : u ^ 2 - 2 * u + 2 ≠ 0 := by nlinarith
  have hd1 : HasDerivAt (fun t : ℝ => 2 - t ^ 2) (-2 * u) u :=
    ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_pow 2 u)).congr_deriv (by norm_num)
  have hdlog1 : HasDerivAt (fun t : ℝ => 2 * Real.log (2 - t ^ 2))
      (2 * (-2 * u / (2 - u ^ 2))) u :=
    (hd1.log h1pos).const_mul 2
  have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 - 2 * t + 2) (2 * u - 2) u :=
    (((hasDerivAt_pow 2 u).sub ((hasDerivAt_id u).const_mul 2)).add_const (2 : ℝ)).congr_deriv
      (by norm_num)
  have hdlog2 : HasDerivAt (fun t : ℝ => 2 * Real.log (t ^ 2 - 2 * t + 2))
      (2 * ((2 * u - 2) / (u ^ 2 - 2 * u + 2))) u :=
    (hd2.log h2pos).const_mul 2
  have hd3 : HasDerivAt (fun t : ℝ => 4 * Real.arctan (t - 1))
      (4 * (1 / (1 + (u - 1) ^ 2))) u := by
    have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 u := by
      simpa using (hasDerivAt_id u).sub_const (1 : ℝ)
    have hat : HasDerivAt (fun t : ℝ => Real.arctan (t - 1)) (1 / (1 + (u - 1) ^ 2)) u := by
      have h := (Real.hasDerivAt_arctan (u - 1)).comp u hsub
      simpa [Function.comp_def, mul_one, one_div] using h
    exact hat.const_mul 4
  have hcomb : HasDerivAt bbpAntideriv
      (2 * (-2 * u / (2 - u ^ 2)) - 2 * ((2 * u - 2) / (u ^ 2 - 2 * u + 2)) +
        4 * (1 / (1 + (u - 1) ^ 2))) u :=
    (hdlog1.sub hdlog2).add hd3
  have heq : 2 * (-2 * u / (2 - u ^ 2)) - 2 * ((2 * u - 2) / (u ^ 2 - 2 * u + 2)) +
      4 * (1 / (1 + (u - 1) ^ 2)) = bbpIntegrand u := by
    unfold bbpIntegrand bbpPoly
    have hd16 : 16 - u ^ 8 ≠ 0 := by
      have := denom_ge_fifteen hu0 hu1
      linarith
    have hsq : 1 + (u - 1) ^ 2 = u ^ 2 - 2 * u + 2 := by ring
    rw [hsq, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
      div_sub_div _ _ h1pos h2pos,
      div_add_div _ _ (mul_ne_zero h1pos h2pos) h2pos,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h1pos h2pos) h2pos) hd16]
    ring
  rw [← heq]
  exact hcomb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a062964.R2.H1.lean#L162-L182 (via LTS Wiki)
private lemma integral_bbpIntegrand_eq_pi :
    ∫ u in (0 : ℝ)..1, bbpIntegrand u = Real.pi := by
  have hcont : ContinuousOn bbpIntegrand (Set.Icc 0 1) := by
    unfold bbpIntegrand bbpPoly
    refine ContinuousOn.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro u hu
      have := denom_ge_fifteen hu.1 hu.2
      linarith
  have hint : IntervalIntegrable bbpIntegrand MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      exact hasDerivAt_bbpAntideriv hu.1 hu.2)
    hint
  rw [hftc]
  unfold bbpAntideriv
  norm_num [Real.arctan_zero, Real.arctan_neg, Real.arctan_one]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a062964.R2.H1.lean#L184-L237 (via LTS Wiki)
private lemma tail_integral_eq (n : ℕ) (hn : 1 ≤ n) :
    Real.pi * (16 : ℝ) ^ (n - 1) - (x n : ℝ) =
      ∫ u in (0 : ℝ)..1, u ^ (8 * n) * bbpPoly u / (16 - u ^ 8) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  rw [Nat.add_sub_cancel, x_cast_eq_sum_succ m, ← integral_bbpIntegrand_eq_pi,
    mul_comm _ ((16 : ℝ) ^ m)]
  have hsum_int :
      ∑ k ∈ Finset.range (m + 1), bbpTerm k / (16 : ℝ) ^ k =
        ∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.range (m + 1), bbpPoly u * (u ^ 8 / 16) ^ k := by
    have h1 : ∀ k ∈ Finset.range (m + 1),
        IntervalIntegrable (fun u : ℝ => bbpPoly u * (u ^ 8 / 16) ^ k) MeasureTheory.volume 0 1 := by
      intro k _
      unfold bbpPoly
      exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum h1]
    exact Finset.sum_congr rfl fun k _ => bbpTerm_div_pow_eq_integral k
  rw [hsum_int, ← mul_sub]
  have hint1 : IntervalIntegrable bbpIntegrand MeasureTheory.volume 0 1 := by
    refine (ContinuousOn.div ?_ ?_ ?_).intervalIntegrable_of_Icc (by norm_num)
    · unfold bbpPoly; fun_prop
    · fun_prop
    · intro u hu; have := denom_ge_fifteen hu.1 hu.2; linarith
  have hint2 : IntervalIntegrable
      (fun u : ℝ => ∑ k ∈ Finset.range (m + 1), bbpPoly u * (u ^ 8 / 16) ^ k)
      MeasureTheory.volume 0 1 := by
    have hc : Continuous (fun u : ℝ => ∑ k ∈ Finset.range (m + 1), bbpPoly u * (u ^ 8 / 16) ^ k) := by
      unfold bbpPoly
      fun_prop
    exact hc.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
  have hden : 16 - u ^ 8 ≠ 0 := by have := denom_ge_fifteen hu.1 hu.2; linarith
  have hrne : u ^ 8 / 16 ≠ 1 := by
    have hle : u ^ 8 ≤ 1 := pow_le_one₀ hu.1 hu.2
    linarith
  rw [← Finset.mul_sum, geom_sum_eq hrne]
  have hterm : (16 : ℝ) ^ m * (u ^ 8 / 16) ^ (m + 1) = u ^ (8 * (m + 1)) / 16 := by
    have h16m : (16 : ℝ) ^ m ≠ 0 := by positivity
    rw [div_pow, ← pow_mul, pow_succ', ← div_div, mul_comm ((16 : ℝ) ^ m),
      div_mul_cancel₀ _ h16m]
  have hgeom : (16 : ℝ) ^ m * (((u ^ 8 / 16) ^ (m + 1) - 1) / (u ^ 8 / 16 - 1)) =
      (16 * (16 : ℝ) ^ m - u ^ (8 * (m + 1))) / (16 - u ^ 8) := by
    have hsub : u ^ 8 / 16 - 1 ≠ 0 := sub_ne_zero.mpr hrne
    rw [← mul_div_assoc, mul_sub, mul_one, hterm, div_eq_div_iff hsub hden]
    ring
  unfold bbpIntegrand
  rw [mul_sub, ← mul_assoc, mul_comm ((16 : ℝ) ^ m) (bbpPoly u), mul_assoc (bbpPoly u),
    hgeom, ← mul_div_assoc, ← mul_div_assoc, ← sub_div]
  congr 1
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a062964.R2.H1.lean#L239-L256 (via LTS Wiki)
private lemma tail_pos (n : ℕ) :
    0 < ∫ u in (0 : ℝ)..1, u ^ (8 * n) * bbpPoly u / (16 - u ^ 8) := by
  have hcont : ContinuousOn (fun u : ℝ => u ^ (8 * n) * bbpPoly u / (16 - u ^ 8)) (Set.Icc 0 1) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · unfold bbpPoly; fun_prop
    · fun_prop
    · intro u hu; have := denom_ge_fifteen hu.1 hu.2; linarith
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hcont
  · intro u hu
    have hnum : 0 ≤ u ^ (8 * n) * bbpPoly u :=
      mul_nonneg (pow_nonneg hu.1.le _) (bbpPoly_nonneg hu.1.le hu.2)
    have hden : 0 < 16 - u ^ 8 := by have := denom_ge_fifteen hu.1.le hu.2; linarith
    exact div_nonneg hnum hden.le
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (8 * n) := by positivity
    have hpoly : (0 : ℝ) < bbpPoly (1 / 2) := by unfold bbpPoly; norm_num
    have hden : (0 : ℝ) < 16 - (1 / 2 : ℝ) ^ 8 := by norm_num
    exact div_pos (mul_pos hp hpoly) hden

noncomputable def tail (n : ℕ) : ℝ := Real.pi * 16^n - 16 * (x n : ℝ)

private lemma moment (m : ℕ) :
    (∫ u in (0 : ℝ)..1, u ^ m * (1-u)) = 1 / (((m:ℝ)+1)*(m+2)) := by
  have h : (fun u : ℝ => u ^ m * (1-u)) = fun u => u ^ m - u ^ (m+1) := by
    funext u
    rw [pow_succ]
    ring
  have hp (k : ℕ) : IntervalIntegrable (fun u : ℝ => u^k) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun u : ℝ => u^k)).intervalIntegrable 0 1
  rw [h, intervalIntegral.integral_sub (hp m) (hp (m+1)),
    integral_pow_zero_one, integral_pow_zero_one]
  push_cast
  field_simp
  ring

/-- A linear majorant of the integral kernel suffices at every positive index. -/
theorem tail_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 < tail n ∧ tail n < 1 / (4 * (n:ℝ)^2) := by
  have eq : tail n = 16 * (∫ u in (0 : ℝ)..1,
      u ^ (8*n) * bbpPoly u / (16-u^8)) := by
    rw [← tail_integral_eq n hn, tail]
    have e : (16:ℝ)^n = 16 * 16^(n-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [e]
    ring
  rw [eq]
  refine ⟨mul_pos (by norm_num) (tail_pos n), ?_⟩
  have h1 : IntervalIntegrable
      (fun u : ℝ => u ^ (8*n) * bbpPoly u / (16-u^8)) MeasureTheory.volume 0 1 := by
    refine (ContinuousOn.div ?_ ?_ ?_).intervalIntegrable_of_Icc (by norm_num)
    · unfold bbpPoly; fun_prop
    · fun_prop
    · intro u hu; linarith [denom_ge_fifteen hu.1 hu.2]
  have h2 : IntervalIntegrable (fun u : ℝ => u ^ (8*n) * (1-u)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hle : (∫ u in (0 : ℝ)..1, u ^ (8*n) * bbpPoly u / (16-u^8)) ≤
      ∫ u in (0 : ℝ)..1, u ^ (8*n) * (1-u) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) h1 h2
    intro u hu
    have hd := denom_ge_fifteen hu.1 hu.2
    rw [div_le_iff₀ (by linarith : 0 < 16-u^8), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu.1 _)
    have hp (k : ℕ) := pow_le_one₀ hu.1 hu.2 (n := k)
    have he : bbpPoly u = (1-u) * (4+4*u+4*u^2+2*u^3+u^4) := by
      unfold bbpPoly
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith [hu.2, hp 2, hp 3, hp 4]) (sub_nonneg.mpr hu.2)
  rw [moment] at hle
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 16))
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  push_cast
  field_simp
  nlinarith

end A062964

open OMA.S_oeis_a062964 Real

theorem OMA.solution : OMA.R_oeis_a062964_R1_H2_R1_H2_R1.H1 := by
  intro n hn p
  have hs := A062964.Effective.late n hn p
  have he : π * 16^(47*n+1) - (p:ℝ)*16^(46*n+1) =
      16 * (16^(46*n) * (π * 16^n - p)) := by
    rw [show 47*n+1=46*n+1+n by omega, pow_add, pow_succ (16:ℝ) (46*n)]
    ring
  have hb : (16:ℝ) < |π * 16^(47*n+1) - (p:ℝ)*16^(46*n+1)| := by
    rw [he, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<16),
      abs_mul, abs_of_pos (by positivity : (0:ℝ)<16^(46*n))]
    linarith only [hs]
  obtain ⟨hl,hu⟩ := A062964.tail_bounds (47*n+1) (by omega)
  have hw : (1:ℝ) / (4 * ((47*n+1:ℕ):ℝ)^2) ≤ 1 := by
    have h : (1:ℝ) ≤ ((47*n+1:ℕ):ℝ) := by exact_mod_cast (show 1≤47*n+1 by omega)
    rw [div_le_one (by positivity)]
    nlinarith
  have hv := hu.trans_le hw
  unfold A062964.tail at hl hv
  have hd : (2:ℝ) < |16 * (x (47*n+1):ℝ) - (p:ℝ)*16^(46*n+1)| := by
    by_contra! hu'
    rw [abs_le] at hu'
    rcases lt_abs.mp hb with h|h <;> linarith only [h,hl,hv,hu'.1,hu'.2]
  exact_mod_cast hd
