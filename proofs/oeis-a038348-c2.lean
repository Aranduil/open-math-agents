import OMAStatements.S_oeis_a038348_c2
import Mathlib

/-!
Proof of `oeis-a038348-c2`. Euler's limit formula (Mathlib's `tendsto_log_gamma`) gives
log Γ(1+x) + γ x = Σ_m (x/(m+1) - log(1 + x/(m+1))) for |x| < 1. Expanding the logarithms and exchanging
the two sums gives the power series of log Γ(1+x), hence its derivatives at 0, and Leibniz's rule for
Γ' = (log Γ)' Γ gives a recurrence that `expanded` satisfies too.

For the count, give γ, π², ζ(2j+3) the sizes 1, 2, 2j+3. By induction the monomials of `expanded n` are
exactly those of size n, since every coefficient has the sign (-1)^n and nothing cancels; Euler's formula
gives the sign of the Bernoulli numbers. Monomials of size n are partitions of n into parts that are 2 or
odd, and Mathlib has the generating function of these.
-/

namespace OMA.P_oeis_a038348_c2

open OMA.S_oeis_a038348_c2

open Finset Filter Topology in
private lemma partial_sum (x : ℝ) (hx : |x| < 1) (n : ℕ) :
    ∑ m ∈ range (n + 1), (x / (m + 1) - Real.log (1 + x / (m + 1))) =
      Real.BohrMollerup.logGammaSeq (1 + x) n + x * Real.eulerMascheroniSeq' (n + 1) +
        (1 + x) * (Real.log (n + 1) - Real.log n) := by
  have hlow := (abs_lt.1 hx).1
  have h1 : ∀ m ∈ range (n + 1), Real.log (1 + x + m) =
      Real.log ((m : ℝ) + 1) + Real.log (1 + x / (m + 1)) := by
    intro m _
    have hm : (0 : ℝ) < m + 1 := by positivity
    have : 0 < 1 + x / ((m : ℝ) + 1) := by
      have : 0 < ((m : ℝ) + 1 + x) / (m + 1) := div_pos (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) hm
      have e : 1 + x / ((m : ℝ) + 1) = ((m : ℝ) + 1 + x) / (m + 1) := by field_simp
      rwa [e]
    rw [← Real.log_mul hm.ne' this.ne']
    congr 1
    field_simp
    ring
  have h2 : ∀ k : ℕ, ∑ m ∈ range k, Real.log ((m : ℝ) + 1) = Real.log (k.factorial) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      push_cast
      ring
  have h3 : ∑ m ∈ range (n + 1), x / ((m : ℝ) + 1) = x * (harmonic (n + 1) : ℝ) := by
    rw [harmonic, Rat.cast_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    push_cast
    rfl
  have h4 : Real.log ((n + 1).factorial : ℝ) = Real.log (n + 1) + Real.log n.factorial := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    ring
  rw [Real.BohrMollerup.logGammaSeq, sum_congr rfl h1, sum_add_distrib, h2, sum_sub_distrib, h3, h4,
    Real.eulerMascheroniSeq', if_neg (by omega)]
  push_cast
  ring

open Finset Filter Topology in
private lemma tendsto_partial (x : ℝ) (hx : |x| < 1) :
    Tendsto (fun n : ℕ => ∑ m ∈ range n, (x / (m + 1) - Real.log (1 + x / (m + 1)))) atTop
      (𝓝 (Real.log (Real.Gamma (1 + x)) + x * Real.eulerMascheroniConstant)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp_rw [partial_sum x hx]
  have h1 := Real.BohrMollerup.tendsto_log_gamma (x := 1 + x) (by linarith [(abs_lt.1 hx).1])
  have h2 := (Real.tendsto_eulerMascheroniSeq'.comp (tendsto_add_atTop_nat 1)).const_mul x
  have h3 := Real.tendsto_log_nat_add_one_sub_log.const_mul (1 + x)
  simpa using (h1.add h2).add h3

/-- the coefficients of `log Γ(1+x) + γ x` -/
private noncomputable def lc (k : ℕ) : ℝ :=
  (-1) ^ k / (k + 2) * ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (k + 2)

private lemma summable_inv (k : ℕ) : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ (k + 2) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (show 1 < k + 2 by omega))
  simpa using h

private lemma inner_sum (x : ℝ) (hx : |x| < 1) (m : ℕ) :
    HasSum (fun k : ℕ => (-1) ^ k / ((k : ℝ) + 2) * (1 / ((m : ℝ) + 1) ^ (k + 2)) * x ^ (k + 2))
      (x / (m + 1) - Real.log (1 + x / (m + 1))) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hy : |(-(x / ((m : ℝ) + 1)))| < 1 := by
    rw [abs_neg, abs_div, abs_of_pos hm, div_lt_one hm]
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have h := (hasSum_nat_add_iff' 1).2 (Real.hasSum_pow_div_log_of_abs_lt_one hy)
  have e1 : (fun k : ℕ => (-1) ^ k / ((k : ℝ) + 2) * (1 / ((m : ℝ) + 1) ^ (k + 2)) * x ^ (k + 2)) =
      fun k : ℕ => (-(x / ((m : ℝ) + 1))) ^ (k + 1 + 1) / (((k + 1 : ℕ) : ℝ) + 1) := by
    funext k
    have : (-(x / ((m : ℝ) + 1))) ^ (k + 1 + 1) =
        (-1) ^ k * (x ^ (k + 2) * (1 / ((m : ℝ) + 1) ^ (k + 2))) := by
      rw [neg_pow, div_pow]
      ring
    rw [this]
    have e : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [e]
    ring
  have e2 : x / ((m : ℝ) + 1) - Real.log (1 + x / (m + 1)) = -Real.log (1 - -(x / ((m : ℝ) + 1))) -
      ∑ i ∈ Finset.range 1, (-(x / ((m : ℝ) + 1))) ^ (i + 1) / ((i : ℝ) + 1) := by
    simp
    ring
  rw [e1, e2]
  exact h

private lemma series (x : ℝ) (hx : |x| < 1) :
    HasSum (fun k : ℕ => lc k * x ^ (k + 2))
      (Real.log (Real.Gamma (1 + x)) + x * Real.eulerMascheroniConstant) := by
  let F : ℕ × ℕ → ℝ := fun p =>
    (-1) ^ p.2 / ((p.2 : ℝ) + 2) * (1 / ((p.1 : ℝ) + 1) ^ (p.2 + 2)) * x ^ (p.2 + 2)
  have hF : Summable F := by
    have hg : Summable fun p : ℕ × ℕ => 1 / ((p.1 : ℝ) + 1) ^ 2 * |x| ^ p.2 :=
      (summable_inv 0).mul_of_nonneg (summable_geometric_of_lt_one (abs_nonneg x) hx)
        (fun m => by positivity) (fun k => by positivity)
    refine Summable.of_norm_bounded hg fun p => ?_
    simp only [F, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_eq_abs]
    have e1 : |((p.2 : ℝ) + 2)| = (p.2 : ℝ) + 2 := abs_of_pos (by positivity)
    have e2 : |((p.1 : ℝ) + 1)| = (p.1 : ℝ) + 1 := abs_of_pos (by positivity)
    rw [e1, e2]
    have h1 : 1 / ((p.2 : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg p.2 : (0:ℝ) ≤ p.2)]
    have h2 : 1 / ((p.1 : ℝ) + 1) ^ (p.2 + 2) ≤ 1 / ((p.1 : ℝ) + 1) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg p.1 : (0:ℝ) ≤ p.1)]) (by omega)
    have h3 : |x| ^ (p.2 + 2) ≤ |x| ^ p.2 := pow_le_pow_of_le_one (abs_nonneg x) hx.le (by omega)
    calc _ ≤ 1 * (1 / ((p.1 : ℝ) + 1) ^ 2) * |x| ^ p.2 := by gcongr
      _ = _ := by ring
  have h1 : HasSum (fun m : ℕ => x / ((m : ℝ) + 1) - Real.log (1 + x / (m + 1))) (∑' p, F p) :=
    hF.hasSum.prod_fiberwise fun m => inner_sum x hx m
  have h2 := tendsto_nhds_unique h1.tendsto_sum_nat (tendsto_partial x hx)
  rw [← h2]
  have h3 : HasSum (F ∘ Prod.swap) (∑' p, F p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hF.hasSum
  refine h3.prod_fiberwise fun k => ?_
  have := ((summable_inv k).hasSum.mul_left ((-1) ^ k / ((k : ℝ) + 2))).mul_right (x ^ (k + 2))
  exact this

/-- `log Γ(x+1)` near `0` -/
private noncomputable def LG (x : ℝ) : ℝ := Real.log (Real.Gamma (x + 1))

/-- all coefficients of `log Γ(x+1)` -/
private noncomputable def lco : ℕ → ℝ
  | 0 => 0
  | 1 => -Real.eulerMascheroniConstant
  | k + 2 => lc k

open Topology in
private lemma LG_series : HasFPowerSeriesAt LG (FormalMultilinearSeries.ofScalars ℝ lco) 0 := by
  rw [hasFPowerSeriesAt_iff]
  have hb : ∀ᶠ z : ℝ in 𝓝 0, |z| < 1 := by
    have := Metric.ball_mem_nhds (0 : ℝ) one_pos
    filter_upwards [this] with z hz
    simpa using hz
  filter_upwards [hb] with z hz
  have h := series z hz
  have h' : HasSum (fun k : ℕ => z ^ (k + 2) * lco (k + 2)) (LG (0 + z) -
      ∑ i ∈ Finset.range 2, z ^ i * lco i) := by
    convert h using 1
    · funext k
      rw [mul_comm]
      rfl
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, lco, LG]
      rw [zero_add, add_comm z 1]
      ring
  have := (hasSum_nat_add_iff' 2).1 h'
  simpa [FormalMultilinearSeries.coeff_ofScalars] using this

private lemma LG_iter (n : ℕ) : iteratedDeriv n LG 0 = n.factorial * lco n := by
  have h1 := LG_series.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries LG_series
  have h2 := congrArg (fun p => FormalMultilinearSeries.coeff p n) h1
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h2
  rw [← h2]
  field_simp

open Topology in
private lemma gamma_rec (n : ℕ) :
    iteratedDeriv (n + 1) (fun x : ℝ => Real.Gamma (x + 1)) 0 = ∑ k ∈ Finset.range (n + 1),
      n.choose k * ((k + 1).factorial * lco (k + 1)) *
        iteratedDeriv (n - k) (fun x : ℝ => Real.Gamma (x + 1)) 0 := by
  have hb : ∀ᶠ z : ℝ in 𝓝 0, 0 < z + 1 := by
    have : Set.Ioi (-1 : ℝ) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds (by norm_num)
    filter_upwards [this] with z hz
    linarith [Set.mem_Ioi.1 hz]
  have hE : (fun x : ℝ => Real.Gamma (x + 1)) =ᶠ[𝓝 0] fun x => Real.exp (LG x) := by
    filter_upwards [hb] with z hz
    exact (Real.exp_log (Real.Gamma_pos_of_pos hz)).symm
  have hL : AnalyticAt ℝ LG 0 := LG_series.analyticAt
  have hG : AnalyticAt ℝ (fun x : ℝ => Real.Gamma (x + 1)) 0 := hL.rexp.congr hE.symm
  have hd : deriv (fun x : ℝ => Real.Gamma (x + 1)) =ᶠ[𝓝 0]
      deriv LG * fun x : ℝ => Real.Gamma (x + 1) := by
    filter_upwards [hE.eventuallyEq_nhds, hL.eventually_analyticAt] with z hz hz2
    rw [hz.deriv_eq, deriv_exp hz2.differentiableAt, Pi.mul_apply, hz.eq_of_nhds, mul_comm]
  rw [iteratedDeriv_succ', hd.iteratedDeriv_eq, iteratedDeriv_mul hL.deriv.contDiffAt hG.contDiffAt]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← iteratedDeriv_succ', LG_iter]

private lemma zeta_even (j : ℕ) (hj : j ≠ 0) :
    ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * j) =
      (((-1) ^ (j + 1) * 2 ^ (2 * j - 1) * bernoulli (2 * j) / (2 * j).factorial : ℚ) : ℝ) *
        (Real.pi ^ 2) ^ j := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_zeta_nat hj)
  have h' := h.tsum_eq
  simp only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h'
  rw [h', zero_pow (by omega), ← pow_mul]
  push_cast
  ring

private lemma bern_pos (j : ℕ) (hj : j ≠ 0) :
    0 < ((-1) ^ (j + 1) * 2 ^ (2 * j - 1) * bernoulli (2 * j) / (2 * j).factorial : ℚ) := by
  have h := zeta_even j hj
  have h1 : 0 < ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * j) := by
    have hs : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ (2 * j) := by
      have := summable_inv (2 * j - 2)
      rwa [show 2 * j - 2 + 2 = 2 * j by omega] at this
    exact hs.tsum_pos (fun m => by positivity) 0 (by positivity)
  rw [h] at h1
  have h2 := pos_of_mul_pos_left h1 (by positivity)
  exact_mod_cast h2

private lemma aeval_zeta (k : ℕ) :
    MvPolynomial.aeval value (zetaSymbol (k + 2)) = ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (k + 2) := by
  unfold zetaSymbol
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have e : k + 2 = 2 * j := by omega
    rw [e, zeta_even j (by omega), show 2 * j / 2 = j by omega]
    simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, value]
    rfl
  · rw [MvPolynomial.aeval_X, value]
    have e : 2 * ((k + 2 - 3) / 2) + 3 = k + 2 := by
      rw [Nat.not_even_iff_odd] at h
      obtain ⟨j, hj⟩ := h
      omega
    rw [e]

private lemma aeval_logDerivative (k : ℕ) :
    MvPolynomial.aeval value (logDerivative k) = (k + 1).factorial * lco (k + 1) := by
  cases k with
  | zero => simp [logDerivative, lco, value]
  | succ k =>
    rw [logDerivative, map_mul, aeval_zeta, MvPolynomial.aeval_C, lco, lc, Nat.factorial_succ (k + 1)]
    have : ((k : ℝ) + 2) ≠ 0 := by positivity
    simp only [eq_ratCast]
    push_cast
    field_simp
    ring

private lemma derivative_eq (n : ℕ) : iteratedDeriv n (fun x : ℝ => Real.Gamma (x + 1)) 0 =
    MvPolynomial.aeval value (expanded n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [expanded]
    | succ n =>
      rw [gamma_rec, expanded, map_sum, Finset.sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, ← ih (n - k) (by omega), aeval_logDerivative, MvPolynomial.aeval_C]
      simp

/-- the size of a symbol -/
private def wt : Constant → ℕ
  | .gamma => 1
  | .piSq => 2
  | .oddZeta j => 2 * j + 3

/-- the monomial in the `k`-th derivative of the logarithmic derivative -/
private noncomputable def mu : ℕ → (Constant →₀ ℕ)
  | 0 => Finsupp.single .gamma 1
  | k + 1 => if Even (k + 2) then Finsupp.single .piSq ((k + 2) / 2)
      else Finsupp.single (.oddZeta ((k + 2 - 3) / 2)) 1

private lemma wt_mu (k : ℕ) : Finsupp.weight wt (mu k) = k + 1 := by
  cases k with
  | zero => simp [mu, Finsupp.weight_single, wt]
  | succ k =>
    rw [mu]
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      rw [Finsupp.weight_single, wt, smul_eq_mul]
      omega
    · rw [Nat.not_even_iff_odd] at h
      obtain ⟨j, hj⟩ := h
      rw [Finsupp.weight_single, wt, smul_eq_mul]
      omega

private lemma logDerivative_mono (k : ℕ) :
    ∃ q : ℚ, 0 < q ∧ logDerivative k = MvPolynomial.monomial (mu k) ((-1) ^ (k + 1) * q) := by
  cases k with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    simp [logDerivative, mu, MvPolynomial.X]
  | succ k =>
    rw [logDerivative, zetaSymbol, mu]
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      have e : k + 2 = 2 * j := by omega
      have hp := bern_pos j (by omega)
      refine ⟨((k + 1).factorial : ℚ) * _, mul_pos (by positivity) hp, ?_⟩
      rw [e, show 2 * j / 2 = j by omega, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.C_mul_monomial]
      have e1 : (-1 : ℚ) ^ k = 1 := Even.neg_one_pow ⟨j - 1, by omega⟩
      have e2 : (-1 : ℚ) ^ (2 * j) = 1 := Even.neg_one_pow (even_two_mul j)
      rw [e1, e2, one_mul, one_mul, mul_one]
    · refine ⟨((k + 1).factorial : ℚ), by positivity, ?_⟩
      rw [MvPolynomial.X, MvPolynomial.C_mul_monomial]
      congr 1
      ring

private lemma exists_mu_le (m : Constant →₀ ℕ) (n : ℕ) (h : Finsupp.weight wt m = n + 1) :
    ∃ k : Fin (n + 1), mu k ≤ m := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨c, hc⟩ := Finsupp.ne_iff.1 hm
  have hc1 : 1 ≤ m c := Nat.one_le_iff_ne_zero.2 hc
  have key : ∀ k, mu k = Finsupp.single c 1 → ∃ k : Fin (n + 1), mu k ≤ m := by
    intro k hk
    have hle : mu k ≤ m := by
      rw [hk, Finsupp.single_le_iff]
      exact hc1
    have h1 : Finsupp.weight wt (mu k) ≤ Finsupp.weight wt m := by
      obtain ⟨d, rfl⟩ := exists_add_of_le hle
      rw [map_add]
      omega
    rw [wt_mu, h] at h1
    exact ⟨⟨k, by omega⟩, hle⟩
  cases c with
  | gamma => exact key 0 rfl
  | piSq => exact key 1 (by simp [mu])
  | oddZeta j =>
    refine key (2 * j + 2) ?_
    have : ¬ Even (2 * j + 1 + 2) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨j + 1, by ring⟩
    rw [mu, if_neg this]
    congr 2
    omega

private lemma coeff_expanded (n : ℕ) (m : Constant →₀ ℕ) :
    (Finsupp.weight wt m = n → 0 < (-1) ^ n * MvPolynomial.coeff m (expanded n)) ∧
      (Finsupp.weight wt m ≠ n → MvPolynomial.coeff m (expanded n) = 0) := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    cases n with
    | zero =>
      rw [expanded]
      have h0 : Finsupp.weight wt m = 0 ↔ m = 0 := by
        constructor
        · intro h
          by_contra hm
          obtain ⟨c, hc⟩ := Finsupp.ne_iff.1 hm
          have hle : Finsupp.single c 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hc)
          obtain ⟨d, hd⟩ := exists_add_of_le hle
          rw [hd, map_add, Finsupp.weight_single] at h
          have : 0 < wt c := by cases c <;> simp [wt]
          simp at h
          omega
        · rintro rfl
          simp
      constructor
      · intro h
        rw [h0.1 h]
        simp
      · intro h
        rw [MvPolynomial.coeff_one, if_neg]
        rintro rfl
        exact h (h0.2 rfl)
    | succ n =>
      choose q hq hq2 using logDerivative_mono
      have hterm : ∀ k : Fin (n + 1), MvPolynomial.coeff m
          (MvPolynomial.C (n.choose k : ℚ) * logDerivative k * expanded (n - k)) =
          if mu k ≤ m then (n.choose k : ℚ) * ((-1) ^ ((k : ℕ) + 1) * q k) *
            MvPolynomial.coeff (m - mu k) (expanded (n - k)) else 0 := by
        intro k
        rw [hq2, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial_mul']
      have hw : ∀ k : ℕ, mu k ≤ m → Finsupp.weight wt m = k + 1 + Finsupp.weight wt (m - mu k) := by
        intro k hk
        rw [← wt_mu k, ← map_add, add_tsub_cancel_of_le hk]
      rw [expanded, MvPolynomial.coeff_sum]
      simp_rw [hterm]
      constructor
      · intro h
        have hpos : ∀ k : Fin (n + 1), mu k ≤ m → 0 < (-1 : ℚ) ^ (n + 1) *
            ((n.choose k : ℚ) * ((-1) ^ ((k : ℕ) + 1) * q k) *
              MvPolynomial.coeff (m - mu k) (expanded (n - k))) := by
          intro k hk
          have h1 := (ih (n - k) (by omega) (m - mu k)).1 (by have := hw k hk; omega)
          have h2 : (0 : ℚ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
          have h3 : (-1 : ℚ) ^ (n + 1) = (-1) ^ ((k : ℕ) + 1) * (-1) ^ (n - k) := by
            rw [← pow_add]
            congr 1
            omega
          have h4 : (-1 : ℚ) ^ ((k : ℕ) + 1) * (-1) ^ ((k : ℕ) + 1) = 1 := by
            rw [← mul_pow]
            simp
          have h5 := mul_pos (mul_pos h2 (hq k)) h1
          rw [h3]
          calc _ < _ := h5
            _ = ((-1 : ℚ) ^ ((k : ℕ) + 1) * (-1) ^ ((k : ℕ) + 1)) * ((n.choose k : ℚ) * q k *
              ((-1) ^ (n - k) * MvPolynomial.coeff (m - mu k) (expanded (n - k)))) := by
                rw [h4, one_mul]
            _ = _ := by ring
        rw [Finset.mul_sum]
        obtain ⟨k, hk⟩ := exists_mu_le m n h
        refine Finset.sum_pos' (fun i _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
        · split_ifs with hi
          · exact (hpos i hi).le
          · simp
        · rw [if_pos hk]
          exact hpos k hk
      · intro h
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs with hk
        · rw [(ih (n - k) (by omega) (m - mu k)).2 (by have := hw k hk; omega), mul_zero]
        · rfl

private lemma mem_support (n : ℕ) (m : Constant →₀ ℕ) :
    m ∈ (expanded n).support ↔ Finsupp.weight wt m = n := by
  rw [MvPolynomial.mem_support_iff]
  constructor
  · intro h
    by_contra h2
    exact h ((coeff_expanded n m).2 h2)
  · intro h h2
    have := (coeff_expanded n m).1 h
    simp [h2] at this

/-- the sizes that occur -/
private def Allowed (j : ℕ) : Prop := j = 2 ∨ Odd j

private instance : DecidablePred Allowed := fun j => inferInstanceAs (Decidable (j = 2 ∨ Odd j))

/-- the symbol of a given size -/
private def ofSize (j : ℕ) : Constant :=
  if j = 1 then .gamma else if j = 2 then .piSq else .oddZeta ((j - 3) / 2)

private lemma ofSize_wt (c : Constant) : ofSize (wt c) = c := by
  cases c with
  | gamma => rfl
  | piSq => rfl
  | oddZeta j => simp [ofSize, wt]

private lemma wt_ofSize (j : ℕ) (h : Allowed j) : wt (ofSize j) = j := by
  unfold ofSize
  split_ifs with h1 h2
  · exact h1.symm
  · exact h2.symm
  · rcases h with h | ⟨i, hi⟩
    · exact absurd h h2
    · rw [wt]
      omega

private lemma wt_allowed (c : Constant) : Allowed (wt c) ∧ 0 < wt c := by
  cases c with
  | gamma => exact ⟨Or.inr ⟨0, rfl⟩, Nat.one_pos⟩
  | piSq => exact ⟨Or.inl rfl, Nat.two_pos⟩
  | oddZeta j => exact ⟨Or.inr ⟨j + 1, by rw [wt]; ring⟩, by rw [wt]; omega⟩

private lemma weight_eq (m : Constant →₀ ℕ) :
    Finsupp.weight wt m = ((Finsupp.toMultiset m).map wt).sum := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, Multiset.map_add, Multiset.sum_add, hf, hg]
  | single c e => 
    rw [Finsupp.weight_single, Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.map_singleton,
      Multiset.sum_nsmul, Multiset.sum_singleton]

private lemma support_card (n : ℕ) :
    (expanded n).support.card = (Nat.Partition.restricted n Allowed).card := by
  refine Finset.card_bij (fun m hm => ⟨(Finsupp.toMultiset m).map wt, ?_, ?_⟩) ?_ ?_ ?_
  · intro i hi
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.1 hi
    exact (wt_allowed c).2
  · rw [← weight_eq]
    exact (mem_support n m).1 hm
  · intro m hm
    rw [Nat.Partition.restricted, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.1 hi
    exact (wt_allowed c).1
  · intro m1 _ m2 _ h
    have h1 : (Finsupp.toMultiset m1).map wt = (Finsupp.toMultiset m2).map wt :=
      congrArg Nat.Partition.parts h
    have h2 := congrArg (Multiset.map ofSize) h1
    simp only [Multiset.map_map, Function.comp_apply, ofSize_wt, Multiset.map_id'] at h2
    have h3 := congrArg Multiset.toFinsupp h2
    rwa [Finsupp.toMultiset_toFinsupp, Finsupp.toMultiset_toFinsupp] at h3
  · intro p hp
    rw [Nat.Partition.restricted, Finset.mem_filter] at hp
    have h : (Finsupp.toMultiset (Multiset.toFinsupp (p.parts.map ofSize))).map wt = p.parts := by
      rw [Multiset.toFinsupp_toMultiset, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id p.parts]
      exact Multiset.map_congr rfl fun j hj => wt_ofSize j (hp.2 j hj)
    refine ⟨Multiset.toFinsupp (p.parts.map ofSize), ?_, ?_⟩
    · rw [mem_support, weight_eq, h, p.parts_sum]
    · exact Nat.Partition.ext h

open scoped PowerSeries.WithPiTopology in
private lemma geom (i : ℕ) (hi : i ≠ 0) :
    ∑' j : ℕ, (PowerSeries.X : PowerSeries ℚ) ^ (i * j) = (1 - PowerSeries.X ^ i)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [hi])]
  simp_rw [pow_mul]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp [hi])

open scoped PowerSeries.WithPiTopology in
private lemma a_eq (n : ℕ) : a n = (Nat.Partition.restricted n Allowed).card := by
  let F : ℕ → PowerSeries ℚ := fun i => (1 - PowerSeries.X ^ (i + 1))⁻¹
  have h1 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℚ Odd
  have e1 : (fun i : ℕ => if Odd (i + 1) then
      ∑' j : ℕ, (PowerSeries.X : PowerSeries ℚ) ^ ((i + 1) * j) else 1) =
      fun i => if Odd (i + 1) then F i else 1 := by
    funext i
    rw [geom (i + 1) (by omega)]
  rw [e1] at h1
  have h2 : HasProd (fun i : ℕ => if i = 1 then F 1 else 1) (F 1) := hasProd_ite_eq 1 (F 1)
  have h3 := h2.mul h1
  have h4 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℚ Allowed
  have e2 : (fun i : ℕ => if Allowed (i + 1) then
      ∑' j : ℕ, (PowerSeries.X : PowerSeries ℚ) ^ ((i + 1) * j) else 1) =
      fun i => (if i = 1 then F 1 else 1) * if Odd (i + 1) then F i else 1 := by
    funext i
    rw [geom (i + 1) (by omega)]
    by_cases hi : i = 1
    · subst hi
      rw [if_pos (show Allowed (1 + 1) from Or.inl rfl), if_pos rfl, if_neg (by decide), mul_one]
    · rw [if_neg hi, one_mul]
      by_cases ho : Odd (i + 1)
      · rw [if_pos ho, if_pos (show Allowed (i + 1) from Or.inr ho)]
      · rw [if_neg ho, if_neg]
        rintro (h | h)
        · omega
        · exact ho h
  rw [e2] at h4
  have h5 := h4.unique h3
  have h6 : ∏' m : ℕ, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * m + 1))⁻¹ =
      ∏' i : ℕ, if Odd (i + 1) then F i else 1 := by
    have hinj : Function.Injective fun m : ℕ => 2 * m := fun a b h => by
      have : 2 * a = 2 * b := h
      omega
    have hsup : Function.mulSupport (fun i : ℕ => if Odd (i + 1) then F i else 1) ⊆
        Set.range fun m : ℕ => 2 * m := by
      intro i hi
      rw [Function.mem_mulSupport] at hi
      by_cases ho : Odd (i + 1)
      · obtain ⟨m, hm⟩ := ho
        exact ⟨m, by change 2 * m = i; omega⟩
      · exact absurd (if_neg ho) hi
    rw [← hinj.tprod_eq hsup]
    refine tprod_congr fun m => ?_
    rw [if_pos (show Odd (2 * m + 1) from ⟨m, rfl⟩)]
  rw [a, h6, h1.tprod_eq, ← h5, PowerSeries.coeff_mk]

private lemma expanded_four : expanded 4 =
    8 * MvPolynomial.X .gamma * MvPolynomial.X (.oddZeta 0) + MvPolynomial.X .gamma ^ 4 +
      MvPolynomial.X .gamma ^ 2 * MvPolynomial.X .piSq +
      MvPolynomial.C (3 / 20) * MvPolynomial.X .piSq ^ 2 := by
  have b2 : bernoulli 2 = 1 / 6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_two]
  have b4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have z2 : zetaSymbol 2 = MvPolynomial.C (1 / 6) * MvPolynomial.X .piSq := by
    rw [zetaSymbol, if_pos (by decide), b2]
    norm_num [Nat.factorial]
  have z3 : zetaSymbol 3 = MvPolynomial.X (.oddZeta 0) := by
    rw [zetaSymbol, if_neg (by decide)]
  have z4 : zetaSymbol 4 = MvPolynomial.C (1 / 90) * MvPolynomial.X .piSq ^ 2 := by
    rw [zetaSymbol, if_pos (by decide), b4]
    norm_num [Nat.factorial]
  have l0 : logDerivative 0 = -MvPolynomial.X .gamma := rfl
  have l1 : logDerivative 1 = MvPolynomial.C (1 / 6) * MvPolynomial.X .piSq := by
    rw [logDerivative, z2]
    simp
  have l2 : logDerivative 2 = MvPolynomial.C (-2) * MvPolynomial.X (.oddZeta 0) := by
    rw [logDerivative, z3]
    norm_num [Nat.factorial]
  have l3 : logDerivative 3 = MvPolynomial.C (1 / 15) * MvPolynomial.X .piSq ^ 2 := by
    rw [logDerivative, z4, ← mul_assoc, ← map_mul]
    norm_num [Nat.factorial]
  have two' : (MvPolynomial.C 2 : MvPolynomial Constant ℚ) = 2 := map_ofNat MvPolynomial.C 2
  have three' : (MvPolynomial.C 3 : MvPolynomial Constant ℚ) = 3 := map_ofNat MvPolynomial.C 3
  have q0 : expanded 0 = 1 := by rw [expanded]
  have q1 : expanded 1 = logDerivative 0 := by
    rw [expanded, Fin.sum_univ_one]
    simp [q0]
  have q2 : expanded 2 = logDerivative 0 ^ 2 + logDerivative 1 := by
    rw [expanded, Fin.sum_univ_two]
    simp [q0, q1]
    ring
  have q3 : expanded 3 = logDerivative 0 ^ 3 + 3 * (logDerivative 0 * logDerivative 1) +
      logDerivative 2 := by
    rw [expanded, Fin.sum_univ_three]
    simp [q0, q1, q2, two']
    ring
  have q4 : expanded 4 = logDerivative 0 ^ 4 + 6 * (logDerivative 0 ^ 2 * logDerivative 1) +
      4 * (logDerivative 0 * logDerivative 2) + 3 * logDerivative 1 ^ 2 + logDerivative 3 := by
    rw [expanded, Fin.sum_univ_four]
    have c1 : Nat.choose 3 1 = 3 := rfl
    simp [q0, q1, q2, q3, c1, three']
    ring
  have cc : ∀ (r : ℕ) [r.AtLeastTwo], (OfNat.ofNat r : MvPolynomial Constant ℚ) =
      MvPolynomial.C (OfNat.ofNat r : ℚ) := fun r _ => (map_ofNat MvPolynomial.C r).symm
  rw [q4, l0, l1, l2, l3]
  have k1 : (6 : MvPolynomial Constant ℚ) * MvPolynomial.C (1 / 6) = 1 := by
    rw [cc 6, ← map_mul]
    norm_num
  have k2 : (MvPolynomial.C (-2) : MvPolynomial Constant ℚ) = -2 := by
    rw [map_neg, map_ofNat]
  have k3 : (3 : MvPolynomial Constant ℚ) * MvPolynomial.C (1 / 6) ^ 2 + MvPolynomial.C (1 / 15) =
      MvPolynomial.C (3 / 20) := by
    rw [cc 3, ← map_pow, ← map_mul, ← map_add]
    norm_num
  rw [k2, ← k3]
  linear_combination (MvPolynomial.X Constant.gamma ^ 2 * MvPolynomial.X Constant.piSq) * k1

end OMA.P_oeis_a038348_c2

open OMA.S_oeis_a038348_c2 OMA.P_oeis_a038348_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a038348_c2.main := by
  have hc : ∀ n : ℕ, ((expanded n).support.card : ℚ) = a n := fun n => by rw [support_card, a_eq]
  refine ⟨derivative_eq, hc, expanded_four, fun h => ?_⟩
  have h1 := h 1
  rw [← hc (1 + 1)] at h1
  have h1' : (expanded 1).support.card = (expanded 2).support.card := by exact_mod_cast h1
  have h2 : (expanded 1).support ⊆ {Finsupp.single Constant.gamma 1} := by
    intro m hm
    have e : expanded 1 = -MvPolynomial.X Constant.gamma := by
      rw [expanded, Fin.sum_univ_one]
      simp [expanded, logDerivative]
    rw [e, MvPolynomial.support_neg, MvPolynomial.support_X] at hm
    exact hm
  have h3 : ({Finsupp.single Constant.gamma 2, Finsupp.single Constant.piSq 1} :
      Finset (Constant →₀ ℕ)) ⊆ (expanded 2).support := by
    intro m hm
    rw [mem_support]
    rcases Finset.mem_insert.1 hm with rfl | hm
    · rw [Finsupp.weight_single]
      rfl
    · rw [Finset.mem_singleton.1 hm, Finsupp.weight_single]
      rfl
  have h4 := Finset.card_le_card h2
  have h5 := Finset.card_le_card h3
  rw [Finset.card_singleton] at h4
  rw [Finset.card_pair] at h5
  · omega
  · intro h6
    have := DFunLike.congr_fun h6 Constant.gamma
    simp at this
