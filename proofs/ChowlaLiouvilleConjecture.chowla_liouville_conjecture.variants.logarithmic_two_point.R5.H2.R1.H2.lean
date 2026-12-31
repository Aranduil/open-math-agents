import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5_H2_R1
import Mathlib

/-
# Proof of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point.R5.H2.R1.H2`

Proves compact-range uniform non-pretentiousness of the Liouville function:
for any `q ≥ 1`, `χ : DirichletCharacter ℂ q`, `T₀ ≥ 1`, and `M : ℝ`, eventually for all `X : ℕ`
and all `|t| ≤ T₀`,
  `M < ∑_{p ≤ X} (1 + Re(χ(p) p^{it})) / p`.

Proof:
1. By `DirichletCharacter.LFunction_ne_zero_of_one_le_re` and continuity on the compact rectangle
   `[1, 2] × [-T₀, T₀]` (using `DirichletCharacter.differentiable_LFunction` for `χ ≠ 1` and
   `DirichletCharacter.LFunctionTrivChar₁` for `χ = 1`), there is `c > 0` such that
   `c ≤ ‖L(χ, σ - i t)‖` for all `σ ∈ (1, 2]` and `|t| ≤ T₀`.
2. Applying the Euler product formula (`DirichletCharacter.LSeries_eulerProduct_exp_log` and
   `riemannZeta_eulerProduct_exp_log`) at `σ = 1 + 1 / log X` together with the elementary bound
   `-log ‖1 - w‖ ≤ Re w + 18 ‖w‖²` (`‖w‖ ≤ 1/2`), the lower bound `‖ζ(σ)‖ ≥ log X`, and the
   dyadic Chebyshev tail `∑_{p > X} p^{-σ} ≤ 8` yields
   `∑_{p ≤ X} (1 + Re(χ(p) p^{it})) / p ≥ log(log X) + log c - 88 → ∞`.
-/

namespace R5H2R1H2Proof

open Filter Topology Finset Complex

private lemma neg_log_norm_one_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    -Real.log ‖1 - w‖ ≤ w.re + 18 * ‖w‖ ^ 2 := by
  have hge : (1 / 2 : ℝ) ≤ ‖1 - w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at h
    linarith
  have hsq : ‖1 - w‖ ^ 2 = 1 - (2 * w.re - ‖w‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  set u : ℝ := 2 * w.re - ‖w‖ ^ 2
  have h1u_ge : (1 / 4 : ℝ) ≤ 1 - u := by
    rw [← hsq]; nlinarith
  have h1u_pos : 0 < 1 - u := by linarith
  have hinv_log : -Real.log (1 - u) ≤ (1 - u)⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
  have halg : (1 - u)⁻¹ - 1 = u + u ^ 2 / (1 - u) := by
    field_simp [h1u_pos.ne']; ring
  have hdiv : u ^ 2 / (1 - u) ≤ 4 * u ^ 2 := by
    rw [div_le_iff₀ h1u_pos]
    nlinarith [sq_nonneg u]
  have habs_u : |u| ≤ 3 * ‖w‖ := by
    have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have hwnn : 0 ≤ ‖w‖ := norm_nonneg w
    have hsqw : ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith
    have h1 : |2 * w.re - ‖w‖ ^ 2| ≤ |2 * w.re| + |‖w‖ ^ 2| := abs_sub _ _
    have h2re : |2 * w.re| = 2 * |w.re| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq_abs : |‖w‖ ^ 2| = ‖w‖ ^ 2 := abs_of_nonneg (sq_nonneg _)
    linarith
  have hu2 : u ^ 2 ≤ 9 * ‖w‖ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) habs_u 2
    rw [sq_abs, mul_pow] at h
    linarith
  have h2log : -Real.log (1 - u) = -(2 * Real.log ‖1 - w‖) := by
    rw [← hsq, Real.log_pow]; push_cast; ring
  have hwnn2 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  linarith

private lemma summable_prime_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ)) := by
  have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hσ
  exact hnat.comp_injective Subtype.val_injective

private lemma log_norm_riemannZeta_eq {s : ℂ} (hs : 1 < s.re) :
    Real.log ‖riemannZeta s‖ = ∑' p : Nat.Primes, -Real.log ‖1 - ((p : ℕ) : ℂ) ^ (-s)‖ := by
  have hsum_c : Summable (fun p : Nat.Primes => ((p : ℕ) : ℂ) ^ (-s)) := by
    refine Summable.of_norm ?_
    exact (summable_prime_rpow_neg hs).congr fun p => by
      rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
  have hsum_log : Summable (fun p : Nat.Primes => -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))) :=
    hsum_c.clog_one_sub.neg
  rw [← riemannZeta_eulerProduct_exp_log hs, Complex.norm_exp, Real.log_exp,
    Complex.re_tsum hsum_log]
  refine tsum_congr fun p => ?_
  rw [Complex.neg_re, Complex.log_re]

private lemma log_norm_LFunction_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Real.log ‖DirichletCharacter.LFunction χ s‖ =
      ∑' p : Nat.Primes, -Real.log ‖1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s)‖ := by
  have hsum_c : Summable (fun p : Nat.Primes => χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s)) := by
    refine Summable.of_norm ?_
    refine (summable_prime_rpow_neg hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  have hsum_log : Summable (fun p : Nat.Primes =>
      -Complex.log (1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s))) :=
    hsum_c.clog_one_sub.neg
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log χ hs,
    Complex.norm_exp, Real.log_exp, Complex.re_tsum hsum_log]
  refine tsum_congr fun p => ?_
  rw [Complex.neg_re, Complex.log_re]

private lemma zeta_real_lower {σ : ℝ} (hσ : 1 < σ) :
    1 / (σ - 1) ≤ ‖riemannZeta (σ : ℂ)‖ := by
  have hs : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have hsum_nat : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hσ)
    exact h.congr fun n => by
      rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
  have hre : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsumC : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (σ : ℂ)) := by
      refine Summable.of_norm (hsum_nat.congr fun n => ?_)
      rw [norm_div, norm_one]
      have hcast : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℂ)) := by push_cast; ring
      rw [hcast, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Complex.ofReal_re,
        Real.rpow_neg (Nat.cast_nonneg _), one_div]
    rw [Complex.re_tsum hsumC]
    refine tsum_congr fun n => ?_
    have hcast : ((n : ℂ) + 1) = ((((n + 1 : ℕ) : ℝ)) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.ofReal_one,
      ← Complex.ofReal_div, Complex.ofReal_re, one_div, Real.rpow_neg (Nat.cast_nonneg _)]
  have hstep : ∀ n : ℕ,
      (((n + 1 : ℕ) : ℝ) ^ (1 - σ) - ((n + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤
        ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
    intro n
    set a : ℝ := ((n + 1 : ℕ) : ℝ)
    set b : ℝ := ((n + 2 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have hab : a < b := by dsimp [a, b]; exact_mod_cast Nat.lt_succ_self (n + 1)
    have hderiv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt (fun t : ℝ => t ^ (1 - σ)) ((1 - σ) * x ^ (-σ)) x := fun x hx => by
      have h := Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl (lt_trans ha hx.1).ne')
      simpa [show (1 - σ) - 1 = -σ by ring] using h
    have hcont : ContinuousOn (fun t : ℝ => t ^ (1 - σ)) (Set.Icc a b) := fun x hx =>
      (Real.continuousAt_rpow_const x (1 - σ) (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - σ))
      (fun x => (1 - σ) * x ^ (-σ)) hab hcont hderiv
    have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
    rw [hba, div_one] at hslope
    have hca : c ^ (-σ) ≤ a ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos ha hc.1.le (by linarith)
    have hσ1 : 0 < σ - 1 := by linarith
    rw [div_le_iff₀ hσ1]
    have heq : a ^ (1 - σ) - b ^ (1 - σ) = (σ - 1) * c ^ (-σ) := by linarith
    rw [heq]
    linarith [mul_le_mul_of_nonneg_left hca hσ1.le]
  have hpart : ∀ N : ℕ, (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
    intro N
    have htele : ∑ n ∈ Finset.range N,
        (((n + 1 : ℕ) : ℝ) ^ (1 - σ) - ((n + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) =
        (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
      rw [← Finset.sum_div]
      have ht : ∑ n ∈ Finset.range N,
          (((n + 1 : ℕ) : ℝ) ^ (1 - σ) - ((n + 2 : ℕ) : ℝ) ^ (1 - σ)) =
          ((1 : ℕ) : ℝ) ^ (1 - σ) - ((N + 1 : ℕ) : ℝ) ^ (1 - σ) := by
        induction N with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; ring
      rw [ht]; simp
    calc (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)
        = ∑ n ∈ Finset.range N,
            (((n + 1 : ℕ) : ℝ) ^ (1 - σ) - ((n + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := htele.symm
      _ ≤ ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ (-σ) := Finset.sum_le_sum fun n _ => hstep n
      _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) :=
          hsum_nat.sum_le_tsum (Finset.range N) (fun n _ => by positivity)
  have htend : Tendsto (fun N : ℕ => (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1))
      atTop (𝓝 ((1 - 0) / (σ - 1))) := by
    refine Tendsto.div_const (tendsto_const_nhds.sub ?_) _
    have h0 : Tendsto (fun x : ℝ => x ^ (1 - σ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - σ)) |>.congr (fun x => by simp)
    exact h0.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlim : (1 - 0) / (σ - 1) ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) :=
    le_of_tendsto htend (Eventually.of_forall hpart)
  have hle_norm : (riemannZeta (σ : ℂ)).re ≤ ‖riemannZeta (σ : ℂ)‖ := Complex.re_le_norm _
  linarith

private lemma sum_inv_prime_sq_le :
    ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤ 2 := by
  have hsum : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
    summable_prime_rpow_neg (by norm_num : (1 : ℝ) < 2)
  refine hsum.tsum_le_of_sum_le fun s => ?_
  set M : ℕ := s.sup (fun p : Nat.Primes => (p : ℕ)) + 1
  have hsub : s.image (fun p : Nat.Primes => (p : ℕ)) ⊆ Finset.Icc 2 M := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    refine Finset.mem_Icc.mpr ⟨p.prop.two_le, ?_⟩
    have := Finset.le_sup (f := fun q : Nat.Primes => (q : ℕ)) hp
    omega
  have himg : ∑ p ∈ s, ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) =
      ∑ x ∈ s.image (fun p : Nat.Primes => (p : ℕ)), (x : ℝ) ^ (-(2 : ℝ)) := by
    rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ))
      (fun a _ b _ h => by cases a; cases b; exact Subtype.mk_eq_mk.mpr h)]
  rw [himg]
  calc ∑ x ∈ s.image (fun p : Nat.Primes => (p : ℕ)), (x : ℝ) ^ (-(2 : ℝ))
      ≤ ∑ x ∈ Finset.Icc 2 M, (x : ℝ) ^ (-(2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ x ∈ Finset.Icc 2 M, (1 / ((x - 1 : ℕ) : ℝ) - 1 / (x : ℝ)) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx2 : 2 ≤ x := (Finset.mem_Icc.mp hx).1
        have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
        have hxm1 : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < x - 1)
        have hcast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le,
          Real.rpow_natCast, ← one_div]
        rw [div_sub_div _ _ hxm1.ne' hxpos.ne', hcast]
        have hmul : 1 / ((x : ℝ) ^ 2) ≤ ((x : ℝ) - ((x : ℝ) - 1)) / (((x : ℝ) - 1) * (x : ℝ)) := by
          have h1 : (x : ℝ) - ((x : ℝ) - 1) = 1 := by ring
          rw [h1]
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        simpa using hmul
    _ ≤ 1 := by
        have htele : ∀ k : ℕ, ∑ x ∈ Finset.Icc 2 k, (1 / ((x - 1 : ℕ) : ℝ) - 1 / (x : ℝ)) ≤ 1 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rcases eq_or_ne k 0 with rfl | hk0
            · simp
            have hle : 2 ≤ k + 1 := by omega
            rw [Finset.sum_Icc_succ_top hle]
            rcases eq_or_ne k 1 with rfl | hk1
            · simp
            have ht : ∑ x ∈ Finset.Icc 2 k, (1 / ((x - 1 : ℕ) : ℝ) - 1 / (x : ℝ)) =
                1 - 1 / (k : ℝ) := by
              clear ih hle
              induction k with
              | zero => omega
              | succ m ihm =>
                rcases eq_or_ne m 1 with rfl | hm1
                · simp
                have hm2 : 2 ≤ m := by omega
                rw [Finset.sum_Icc_succ_top (by omega), ihm (by omega) hm1]
                simp only [Nat.add_sub_cancel]
                ring
            rw [ht]
            simp only [Nat.add_sub_cancel]
            have : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
            linarith
        exact htele M
    _ ≤ 2 := by norm_num

private lemma prime_tail_sum_le (X : ℕ) (hX : 3 ≤ X) :
    ∑' p : Nat.Primes,
      (if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log (X : ℝ))) else 0) ≤ 8 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have he : Real.exp 1 < (X : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  set δ : ℝ := 1 / Real.log (X : ℝ)
  set σ : ℝ := 1 + δ
  have hδ_pos : 0 < δ := by positivity
  have hσ_gt1 : 1 < σ := by linarith
  have hsum_all : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ)) :=
    summable_prime_rpow_neg hσ_gt1
  have hsum : Summable (fun p : Nat.Primes => if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-σ) else 0) :=
    hsum_all.of_nonneg_of_le (fun p => by split_ifs <;> positivity)
      (fun p => by split_ifs; exact le_rfl; positivity)
  refine hsum.tsum_le_of_sum_le fun s => ?_
  set M : ℕ := s.sup (fun p : Nat.Primes => (p : ℕ))
  set K : ℕ := Nat.log 2 (M + X) + 1
  have hblk_bound : ∀ k : ℕ,
      ∑ p ∈ s.filter (fun p : Nat.Primes => 2 ^ k * X < (p : ℕ) ∧ (p : ℕ) ≤ 2 ^ (k + 1) * X),
        ((p : ℕ) : ℝ) ^ (-σ) ≤
      (2 * Real.log 4 / Real.log (X : ℝ)) * ((2 : ℝ) ^ (-δ)) ^ k := by
    intro k
    set blk := s.filter (fun p : Nat.Primes => 2 ^ k * X < (p : ℕ) ∧ (p : ℕ) ≤ 2 ^ (k + 1) * X)
    have hlow_pos : (0 : ℝ) < ((2 ^ k * X : ℕ) : ℝ) := by positivity
    have hterm : ∀ p ∈ blk, ((p : ℕ) : ℝ) ^ (-σ) ≤
        ((2 ^ k * X : ℕ) : ℝ) ^ (-σ) * (Real.log ((p : ℕ) : ℝ) / Real.log (X : ℝ)) := by
      intro p hp
      have hmem := (Finset.mem_filter.mp hp).2
      have hle1 : ((p : ℕ) : ℝ) ^ (-σ) ≤ ((2 ^ k * X : ℕ) : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hlow_pos (by exact_mod_cast hmem.1.le) (by linarith)
      have hXp : X ≤ (p : ℕ) := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        nlinarith [hmem.1]
      have hlog_ge : 1 ≤ Real.log ((p : ℕ) : ℝ) / Real.log (X : ℝ) := by
        rw [one_le_div hlogX_pos]
        exact Real.log_le_log hXpos (by exact_mod_cast hXp)
      calc ((p : ℕ) : ℝ) ^ (-σ)
          ≤ ((2 ^ k * X : ℕ) : ℝ) ^ (-σ) := hle1
        _ = ((2 ^ k * X : ℕ) : ℝ) ^ (-σ) * 1 := (mul_one _).symm
        _ ≤ ((2 ^ k * X : ℕ) : ℝ) ^ (-σ) * (Real.log ((p : ℕ) : ℝ) / Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    have hsum_log : ∑ p ∈ blk, Real.log ((p : ℕ) : ℝ) ≤
        Chebyshev.theta ((2 ^ (k + 1) * X : ℕ) : ℝ) := by
      rw [Chebyshev.theta_eq_sum_Icc]
      have himg : ∑ p ∈ blk, Real.log ((p : ℕ) : ℝ) =
          ∑ x ∈ blk.image (fun p : Nat.Primes => (p : ℕ)), Real.log (x : ℝ) := by
        rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ))
          (fun a _ b _ h => by cases a; cases b; exact Subtype.mk_eq_mk.mpr h)]
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x hx _ => ?_)
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        have hmem := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_filter, Finset.mem_Icc, Nat.floor_natCast]
        exact ⟨⟨by omega, hmem.2⟩, p.prop⟩
      · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hx).2.one_le)
    have htheta : Chebyshev.theta ((2 ^ (k + 1) * X : ℕ) : ℝ) ≤
        Real.log 4 * ((2 ^ (k + 1) * X : ℕ) : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    have hX_pow : (X : ℝ) ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith)
    have hpow_simp : ((2 ^ k * X : ℕ) : ℝ) ^ (-σ) * ((2 ^ (k + 1) * X : ℕ) : ℝ) ≤
        2 * ((2 : ℝ) ^ (-δ)) ^ k := by
      have h1 : ((2 ^ k * X : ℕ) : ℝ) ^ (-σ) * ((2 ^ (k + 1) * X : ℕ) : ℝ) =
          2 * (((2 ^ k * X : ℕ) : ℝ) ^ (-σ) * ((2 ^ k * X : ℕ) : ℝ)) := by
        push_cast; rw [pow_succ]; ring
      rw [h1]
      have h2 : ((2 ^ k * X : ℕ) : ℝ) ^ (-σ) * ((2 ^ k * X : ℕ) : ℝ) =
          ((2 ^ k * X : ℕ) : ℝ) ^ (-δ) := by
        conv_lhs => rhs; rw [← Real.rpow_one ((2 ^ k * X : ℕ) : ℝ)]
        rw [← Real.rpow_add hlow_pos]; congr 1; ring
      rw [h2]
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm (k : ℝ) (-δ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      have hnn : 0 ≤ ((2 : ℝ) ^ (-δ)) ^ k := by positivity
      nlinarith
    calc ∑ p ∈ blk, ((p : ℕ) : ℝ) ^ (-σ)
        ≤ ∑ p ∈ blk, ((2 ^ k * X : ℕ) : ℝ) ^ (-σ) * (Real.log ((p : ℕ) : ℝ) / Real.log (X : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((2 ^ k * X : ℕ) : ℝ) ^ (-σ) / Real.log (X : ℝ) * ∑ p ∈ blk, Real.log ((p : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ((2 ^ k * X : ℕ) : ℝ) ^ (-σ) / Real.log (X : ℝ) *
            (Real.log 4 * ((2 ^ (k + 1) * X : ℕ) : ℝ)) := by
          gcongr; exact hsum_log.trans htheta
      _ = (Real.log 4 / Real.log (X : ℝ)) *
            (((2 ^ k * X : ℕ) : ℝ) ^ (-σ) * ((2 ^ (k + 1) * X : ℕ) : ℝ)) := by ring
      _ ≤ (Real.log 4 / Real.log (X : ℝ)) * (2 * ((2 : ℝ) ^ (-δ)) ^ k) := by
          apply mul_le_mul_of_nonneg_left hpow_simp
          have h4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          positivity
      _ = (2 * Real.log 4 / Real.log (X : ℝ)) * ((2 : ℝ) ^ (-δ)) ^ k := by ring
  have hcover : s.filter (fun p : Nat.Primes => X < (p : ℕ)) ⊆
      (Finset.range K).biUnion (fun k =>
        s.filter (fun p : Nat.Primes => 2 ^ k * X < (p : ℕ) ∧ (p : ℕ) ≤ 2 ^ (k + 1) * X)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hps, hXp⟩
    have hpM : (p : ℕ) ≤ M := Finset.le_sup (f := fun q : Nat.Primes => (q : ℕ)) hps
    set q : ℕ := ((p : ℕ) - 1) / X
    have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
    set k : ℕ := Nat.log 2 q
    have hk_lt : k < K := by
      have hqle : q ≤ M + X := by have := Nat.div_le_self ((p : ℕ) - 1) X; omega
      have : Nat.log 2 q ≤ Nat.log 2 (M + X) := Nat.log_mono_right hqle; omega
    have hlo : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hhi : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨hps, ?_, ?_⟩⟩
    · have : 2 ^ k * X ≤ q * X := Nat.mul_le_mul_right X hlo
      have hdiv : q * X ≤ (p : ℕ) - 1 := Nat.div_mul_le_self ((p : ℕ) - 1) X
      omega
    · have hdiv : (p : ℕ) - 1 < (q + 1) * X := by
        simpa [q, mul_comm] using Nat.lt_mul_div_succ ((p : ℕ) - 1) (by omega : 0 < X)
      have : (q + 1) * X ≤ 2 ^ (k + 1) * X := Nat.mul_le_mul_right X hhi
      omega
  have hr_lt1 : (2 : ℝ) ^ (-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1r_ge : Real.log 2 / (2 * Real.log (X : ℝ)) ≤ 1 - (2 : ℝ) ^ (-δ) := by
    have hy_pos : 0 < δ * Real.log 2 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    have hy_le1 : δ * Real.log 2 ≤ 1 := by
      have h23 : Real.log 2 < Real.log (X : ℝ) :=
        Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 2 < X))
      dsimp [δ]; rw [one_div_mul_eq_div, div_le_one hlogX_pos]; exact h23.le
    have hexp : (2 : ℝ) ^ (-δ) = (Real.exp (δ * Real.log 2))⁻¹ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]; congr 1; ring
    have he1 : 1 + δ * Real.log 2 ≤ Real.exp (δ * Real.log 2) := by
      linarith [Real.add_one_le_exp (δ * Real.log 2)]
    have hinv : (Real.exp (δ * Real.log 2))⁻¹ ≤ (1 + δ * Real.log 2)⁻¹ :=
      inv_anti₀ (by linarith) he1
    have hfrac : (1 + δ * Real.log 2)⁻¹ ≤ 1 - (δ * Real.log 2) / 2 := by
      have h1y_pos : 0 < 1 + δ * Real.log 2 := by linarith
      have hmul : 1 ≤ (1 + δ * Real.log 2) * (1 - (δ * Real.log 2) / 2) := by nlinarith
      calc (1 + δ * Real.log 2)⁻¹ = (1 + δ * Real.log 2)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (1 + δ * Real.log 2)⁻¹ * ((1 + δ * Real.log 2) * (1 - (δ * Real.log 2) / 2)) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1y_pos.le)
        _ = 1 - (δ * Real.log 2) / 2 := by field_simp [h1y_pos.ne']
    rw [hexp]
    have hd : (δ * Real.log 2) / 2 = Real.log 2 / (2 * Real.log (X : ℝ)) := by dsimp [δ]; field_simp
    linarith
  have hgeom : ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-δ)) ^ k ≤ 1 / (1 - (2 : ℝ) ^ (-δ)) := by
    rw [geom_sum_eq hr_lt1.ne]
    have hpos : 0 < 1 - (2 : ℝ) ^ (-δ) := by linarith
    have hnn : 0 ≤ ((2 : ℝ) ^ (-δ)) ^ K := by positivity
    rw [show (((2 : ℝ) ^ (-δ)) ^ K - 1) / ((2 : ℝ) ^ (-δ) - 1) =
        (1 - ((2 : ℝ) ^ (-δ)) ^ K) / (1 - (2 : ℝ) ^ (-δ)) by
      have hne : (2 : ℝ) ^ (-δ) - 1 ≠ 0 := by linarith
      field_simp [hne, hpos.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun k =>
      s.filter (fun p : Nat.Primes => 2 ^ k * X < (p : ℕ) ∧ (p : ℕ) ≤ 2 ^ (k + 1) * X)) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have ha := (Finset.mem_filter.mp hpa).2
    have hb := (Finset.mem_filter.mp hpb).2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
      nlinarith
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hgt
      nlinarith
  calc ∑ p ∈ s, (if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-σ) else 0)
      = ∑ p ∈ s.filter (fun p : Nat.Primes => X < (p : ℕ)), ((p : ℕ) : ℝ) ^ (-σ) := by
        rw [Finset.sum_filter]
    _ ≤ ∑ p ∈ (Finset.range K).biUnion (fun k =>
          s.filter (fun p : Nat.Primes => 2 ^ k * X < (p : ℕ) ∧ (p : ℕ) ≤ 2 ^ (k + 1) * X)),
          ((p : ℕ) : ℝ) ^ (-σ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Finset.range K,
          ∑ p ∈ s.filter (fun p : Nat.Primes => 2 ^ k * X < (p : ℕ) ∧ (p : ℕ) ≤ 2 ^ (k + 1) * X),
            ((p : ℕ) : ℝ) ^ (-σ) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.range K, (2 * Real.log 4 / Real.log (X : ℝ)) * ((2 : ℝ) ^ (-δ)) ^ k :=
        Finset.sum_le_sum fun k _ => hblk_bound k
    _ = (2 * Real.log 4 / Real.log (X : ℝ)) * ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-δ)) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * Real.log 4 / Real.log (X : ℝ)) * (1 / (1 - (2 : ℝ) ^ (-δ))) := by
        apply mul_le_mul_of_nonneg_left hgeom; rw [hlog4]; positivity
    _ ≤ (2 * Real.log 4 / Real.log (X : ℝ)) * (1 / (Real.log 2 / (2 * Real.log (X : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by rw [hlog4]; positivity)
        exact one_div_le_one_div_of_le (by positivity) h1r_ge
    _ = 8 := by rw [hlog4]; field_simp [hlog2_pos.ne', hlogX_pos.ne']; ring

private lemma LFunction_compact_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T₀ : ℝ} (hT₀ : 1 ≤ T₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 < σ → σ ≤ 2 → |t| ≤ T₀ →
      c ≤ ‖DirichletCharacter.LFunction χ ((σ : ℂ) - Complex.I * (t : ℂ))‖ := by
  set K : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-T₀) T₀
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(1, 0), ⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) - Complex.I * (p.2 : ℂ)
  have hφ_cont : Continuous φ := by
    dsimp [φ]; fun_prop
  by_cases hχ1 : χ = 1
  · subst hχ1
    have hcont : Continuous (fun p : ℝ × ℝ => ‖DirichletCharacter.LFunctionTrivChar₁ q (φ p)‖) :=
      ((DirichletCharacter.differentiable_LFunctionTrivChar₁ q).continuous.comp hφ_cont).norm
    obtain ⟨p₀, hp₀K, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
    have hne0 : DirichletCharacter.LFunctionTrivChar₁ q (φ p₀) ≠ 0 := by
      by_cases h1 : φ p₀ = 1
      · rw [h1]; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
      · simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h1]
        have hre : 1 ≤ (φ p₀).re := by simpa [φ] using hp₀K.1.1
        exact mul_ne_zero (sub_ne_zero.mpr h1)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ q)
            (Or.inr h1) hre)
    set c₀ : ℝ := ‖DirichletCharacter.LFunctionTrivChar₁ q (φ p₀)‖
    have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr hne0
    refine ⟨c₀ / (1 + T₀), by positivity, fun σ t hσ1 hσ2 ht => ?_⟩
    have hpK : (σ, t) ∈ K := ⟨⟨hσ1.le, hσ2⟩, abs_le.mp ht⟩
    have hmin : c₀ ≤ ‖DirichletCharacter.LFunctionTrivChar₁ q (φ (σ, t))‖ := hp₀_min hpK
    have hne1 : φ (σ, t) ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      simp [φ] at hre
      linarith
    have hupd : DirichletCharacter.LFunctionTrivChar₁ q (φ (σ, t)) =
        (φ (σ, t) - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) (φ (σ, t)) := by
      simp [DirichletCharacter.LFunctionTrivChar₁, DirichletCharacter.LFunctionTrivChar,
        Function.update_of_ne hne1]
    rw [hupd, norm_mul] at hmin
    have hdist : ‖φ (σ, t) - 1‖ ≤ 1 + T₀ := by
      have hsplit : φ (σ, t) - 1 = ((σ - 1 : ℝ) : ℂ) + (-(Complex.I * (t : ℂ))) := by
        dsimp [φ]; push_cast; ring
      rw [hsplit]
      calc ‖((σ - 1 : ℝ) : ℂ) + -(Complex.I * (t : ℂ))‖
          ≤ ‖((σ - 1 : ℝ) : ℂ)‖ + ‖-(Complex.I * (t : ℂ))‖ := norm_add_le _ _
        _ = |σ - 1| + |t| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_neg, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 + T₀ := by rw [abs_of_pos (by linarith)]; linarith
    have hdist_pos : 0 < ‖φ (σ, t) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
    rw [div_le_iff₀ (by linarith : 0 < 1 + T₀)]
    calc c₀ ≤ ‖φ (σ, t) - 1‖ * ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) (φ (σ, t))‖ := hmin
      _ ≤ (1 + T₀) * ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) (φ (σ, t))‖ :=
          mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
      _ = ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) (φ (σ, t))‖ * (1 + T₀) := mul_comm _ _
  · have hcont : Continuous (fun p : ℝ × ℝ => ‖DirichletCharacter.LFunction χ (φ p)‖) :=
      ((DirichletCharacter.differentiable_LFunction hχ1).continuous.comp hφ_cont).norm
    obtain ⟨p₀, hp₀K, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
    have hre : 1 ≤ (φ p₀).re := by simpa [φ] using hp₀K.1.1
    have hne0 : DirichletCharacter.LFunction χ (φ p₀) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hre
    refine ⟨‖DirichletCharacter.LFunction χ (φ p₀)‖, norm_pos_iff.mpr hne0,
      fun σ t hσ1 hσ2 ht => ?_⟩
    have hmin : ‖DirichletCharacter.LFunction χ (φ p₀)‖ ≤ ‖DirichletCharacter.LFunction χ (φ (σ, t))‖ :=
      hp₀_min (show (σ, t) ∈ K from ⟨⟨hσ1.le, hσ2⟩, abs_le.mp ht⟩)
    exact hmin

private lemma prime_term_re_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (p : Nat.Primes) (σ t : ℝ) :
    (χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-((σ : ℂ) - Complex.I * (t : ℂ)))).re =
      ((p : ℕ) : ℝ) ^ (-σ) * (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ))).re := by
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  have hp_ne : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hcpow : ((p : ℕ) : ℂ) ^ (-((σ : ℂ) - Complex.I * (t : ℂ))) =
      ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ)) := by
    rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le,
      Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hcpow, show χ (p : ZMod q) * (((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ))) =
      ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ))) by ring]
  exact Complex.re_ofReal_mul _ _

private lemma summable_primes_le (X : ℕ) (g : ℕ → ℝ) :
    Summable (fun p : Nat.Primes => if (p : ℕ) ≤ X then g (p : ℕ) else 0) := by
  let f : {x // x ∈ (Finset.Icc 1 X).filter Nat.Prime} → Nat.Primes :=
    fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
  refine summable_of_ne_finset_zero (s := ((Finset.Icc 1 X).filter Nat.Prime).attach.image f) fun p hp => ?_
  have hnot : ¬ (p : ℕ) ≤ X := by
    intro hleX
    apply hp
    rw [Finset.mem_image]
    have hmem : (p : ℕ) ∈ (Finset.Icc 1 X).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.prop.one_le, hleX⟩, p.prop⟩
    exact ⟨⟨(p : ℕ), hmem⟩, Finset.mem_attach _ _, by cases p; rfl⟩
  simp [hnot]

private lemma tsum_primes_le_eq (X : ℕ) (g : ℕ → ℝ) :
    ∑' p : Nat.Primes, (if (p : ℕ) ≤ X then g (p : ℕ) else 0) =
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, g p := by
  let f : {x // x ∈ (Finset.Icc 1 X).filter Nat.Prime} → Nat.Primes :=
    fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
  have hf_inj : Function.Injective f := fun a b hab =>
    Subtype.ext (congrArg (fun x : Nat.Primes => (x : ℕ)) hab)
  rw [tsum_eq_sum (s := ((Finset.Icc 1 X).filter Nat.Prime).attach.image f)]
  · rw [Finset.sum_image (g := f) (fun a _ b _ h => hf_inj h)]
    have hcongr : ∑ p ∈ ((Finset.Icc 1 X).filter Nat.Prime).attach,
        (if (f p : ℕ) ≤ X then g (f p : ℕ) else 0) =
        ∑ p ∈ ((Finset.Icc 1 X).filter Nat.Prime).attach, g p.1 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have hle : p.1 ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp p.2).1).2
      simp only [f, hle, ↓reduceIte]
    rw [hcongr, Finset.sum_attach ((Finset.Icc 1 X).filter Nat.Prime) g]
  · intro p hp
    have hnot : ¬ (p : ℕ) ≤ X := by
      intro hleX
      apply hp
      rw [Finset.mem_image]
      have hmem : (p : ℕ) ∈ (Finset.Icc 1 X).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.prop.one_le, hleX⟩, p.prop⟩
      exact ⟨⟨(p : ℕ), hmem⟩, Finset.mem_attach _ _, by cases p; rfl⟩
    simp [hnot]

set_option maxHeartbeats 800000 in
theorem proof :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5_H2_R1.H2 := by
  intro q χ T₀ M hq1 hT₀
  have : NeZero q := ⟨by omega⟩
  obtain ⟨c, hc_pos, hL_lower⟩ := LFunction_compact_lower χ hT₀
  have hll_top : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 3,
    hll_top.eventually_gt_atTop (M - Real.log c + 90)] with X hX3 hllX
  intro t ht
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have he : Real.exp 1 < (X : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  set σ : ℝ := 1 + 1 / Real.log (X : ℝ)
  have hσ_gt1 : 1 < σ := by
    have : 0 < 1 / Real.log (X : ℝ) := by positivity
    dsimp [σ]; linarith
  have hσ_le2 : σ ≤ 2 := by
    have : 1 / Real.log (X : ℝ) ≤ 1 := by rw [div_le_one hlogX_pos]; exact hlogX_gt1.le
    dsimp [σ]; linarith
  have hs1 : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ_gt1
  have hs2 : (1 : ℝ) < ((σ : ℂ) - Complex.I * (t : ℂ)).re := by simpa using hσ_gt1
  have hsum_neglog_z : Summable (fun p : Nat.Primes => -Real.log ‖1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖) := by
    have hc : Summable (fun p : Nat.Primes => ((p : ℕ) : ℂ) ^ (-(σ : ℂ))) :=
      Summable.of_norm ((summable_prime_rpow_neg hs1).congr fun p => by
        rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re])
    exact (Complex.reCLM.summable hc.clog_one_sub.neg).congr fun p => by simp [Complex.log_re]
  have hsum_neglog_L : Summable (fun p : Nat.Primes =>
      -Real.log ‖1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-((σ : ℂ) - Complex.I * (t : ℂ)))‖) := by
    have hc : Summable (fun p : Nat.Primes =>
        χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-((σ : ℂ) - Complex.I * (t : ℂ)))) := by
      refine Summable.of_norm ?_
      refine (summable_prime_rpow_neg hs2).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
      exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
    exact (Complex.reCLM.summable hc.clog_one_sub.neg).congr fun p => by simp [Complex.log_re]
  have hsum_add : Real.log ‖riemannZeta (σ : ℂ)‖ +
      Real.log ‖DirichletCharacter.LFunction χ ((σ : ℂ) - Complex.I * (t : ℂ))‖ =
      ∑' p : Nat.Primes, (-Real.log ‖1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖ +
        -Real.log ‖1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-((σ : ℂ) - Complex.I * (t : ℂ)))‖) := by
    rw [log_norm_riemannZeta_eq hs1, log_norm_LFunction_eq χ hs2,
      ← Summable.tsum_add hsum_neglog_z hsum_neglog_L]
  have hpw : ∀ p : Nat.Primes,
      (-Real.log ‖1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖ +
        -Real.log ‖1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-((σ : ℂ) - Complex.I * (t : ℂ)))‖) ≤
      (if (p : ℕ) ≤ X then
        (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ))).re) / ((p : ℕ) : ℝ)
        else 0) +
      2 * (if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-σ) else 0) +
      36 * ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
    intro p
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have hp_le_half : ((p : ℕ) : ℝ) ^ (-σ) ≤ 1 / 2 := by
      calc ((p : ℕ) : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
        _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    have hw1_norm : ‖((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖ = ((p : ℕ) : ℝ) ^ (-σ) := by
      rw [Complex.norm_natCast_cpow_of_pos p.prop.pos]; simp
    have hw2_norm : ‖χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-((σ : ℂ) - Complex.I * (t : ℂ)))‖ ≤
        ((p : ℕ) : ℝ) ^ (-σ) := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos]
      simpa using mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
    have h1 := neg_log_norm_one_sub_le (w := ((p : ℕ) : ℂ) ^ (-(σ : ℂ))) (by rw [hw1_norm]; exact hp_le_half)
    have h2 := neg_log_norm_one_sub_le
      (w := χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-((σ : ℂ) - Complex.I * (t : ℂ))))
      (hw2_norm.trans hp_le_half)
    have hw1_re : (((p : ℕ) : ℂ) ^ (-(σ : ℂ))).re = ((p : ℕ) : ℝ) ^ (-σ) := by
      rw [show (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow hp_pos.le, Complex.ofReal_re]
    rw [hw1_norm, hw1_re] at h1
    rw [prime_term_re_eq] at h2
    have hsq1 : (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (-σ)) 2, ← Real.rpow_mul hp_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have hsq2 : ‖χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-((σ : ℂ) - Complex.I * (t : ℂ)))‖ ^ 2 ≤
        ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
      (pow_le_pow_left₀ (norm_nonneg _) hw2_norm 2).trans hsq1
    have hre_bnd : |(χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ))).re| ≤ 1 := by
      have h := Complex.abs_re_le_norm
        (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ)))
      have hn : ‖χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ))‖ ≤ 1 := by
        rw [norm_mul, show Complex.I * (t : ℂ) * (Real.log ((p : ℕ) : ℝ) : ℂ) =
            ((t * Real.log ((p : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact χ.norm_le_one _
      exact h.trans hn
    rw [abs_le] at hre_bnd
    have hmain_p : ((p : ℕ) : ℝ) ^ (-σ) *
        (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ))).re) ≤
        (if (p : ℕ) ≤ X then
          (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ))).re) / ((p : ℕ) : ℝ)
          else 0) +
        2 * (if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-σ) else 0) := by
      by_cases hleX : (p : ℕ) ≤ X
      · rw [if_pos hleX, if_neg (by omega), mul_zero, add_zero]
        have hσ1 : ((p : ℕ) : ℝ) ^ (-σ) ≤ 1 / ((p : ℕ) : ℝ) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        calc ((p : ℕ) : ℝ) ^ (-σ) * (1 + _)
            ≤ (1 / ((p : ℕ) : ℝ)) * (1 + _) := mul_le_mul_of_nonneg_right hσ1 (by linarith)
          _ = (1 + _) / ((p : ℕ) : ℝ) := by ring
      · rw [if_neg hleX, if_pos (by omega), zero_add]
        nlinarith [Real.rpow_nonneg hp_pos.le (-σ)]
    have hexp_p : ((p : ℕ) : ℝ) ^ (-σ) +
        ((p : ℕ) : ℝ) ^ (-σ) * (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ))).re =
        ((p : ℕ) : ℝ) ^ (-σ) *
          (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ))).re) := by ring
    have h2nn : 0 ≤ ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by positivity
    linarith
  have hsum_fin : Summable (fun p : Nat.Primes =>
      if (p : ℕ) ≤ X then
        (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ))).re) / ((p : ℕ) : ℝ)
      else 0) :=
    summable_primes_le X (fun p =>
      (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ))
  have hsum_tail : Summable (fun p : Nat.Primes =>
      2 * (if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-σ) else 0)) :=
    ((summable_prime_rpow_neg hσ_gt1).of_nonneg_of_le
      (fun p => by split_ifs <;> positivity)
      (fun p => by split_ifs; exact le_rfl; positivity)).mul_left 2
  have hsum_sq : Summable (fun p : Nat.Primes => 36 * ((p : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
    (summable_prime_rpow_neg (by norm_num : (1 : ℝ) < 2)).mul_left 36
  have htsum_fin_eq : ∑' p : Nat.Primes,
      (if (p : ℕ) ≤ X then
        (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ))).re) / ((p : ℕ) : ℝ)
      else 0) =
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) :=
    tsum_primes_le_eq X (fun p =>
      (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ))
  have htsum_le : Real.log ‖riemannZeta (σ : ℂ)‖ +
      Real.log ‖DirichletCharacter.LFunction χ ((σ : ℂ) - Complex.I * (t : ℂ))‖ ≤
      (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) + 88 := by
    rw [hsum_add]
    calc _ ≤ ∑' p : Nat.Primes,
          ((if (p : ℕ) ≤ X then
              (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ))).re) / ((p : ℕ) : ℝ)
            else 0) +
            2 * (if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-σ) else 0) +
            36 * ((p : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
          Summable.tsum_le_tsum hpw (hsum_neglog_z.add hsum_neglog_L)
            ((hsum_fin.add hsum_tail).add hsum_sq)
      _ = (∑' p : Nat.Primes, if (p : ℕ) ≤ X then
              (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log ((p : ℕ) : ℝ))).re) / ((p : ℕ) : ℝ)
            else 0) +
          (∑' p : Nat.Primes, 2 * (if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-σ) else 0)) +
          (∑' p : Nat.Primes, 36 * ((p : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
          rw [Summable.tsum_add (hsum_fin.add hsum_tail) hsum_sq,
            Summable.tsum_add hsum_fin hsum_tail]
      _ ≤ (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
            (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) +
            2 * 8 + 36 * 2 := by
          rw [htsum_fin_eq, tsum_mul_left, tsum_mul_left]
          have htail := prime_tail_sum_le X hX3
          have hsq := sum_inv_prime_sq_le
          linarith
      _ = _ := by ring
  have hz_ge : Real.log (Real.log (X : ℝ)) ≤ Real.log ‖riemannZeta (σ : ℂ)‖ := by
    have h := zeta_real_lower hσ_gt1
    have hsub : σ - 1 = 1 / Real.log (X : ℝ) := by dsimp [σ]; ring
    rw [hsub, one_div_one_div] at h
    exact Real.log_le_log hlogX_pos h
  have hL_ge : Real.log c ≤ Real.log ‖DirichletCharacter.LFunction χ ((σ : ℂ) - Complex.I * (t : ℂ))‖ :=
    Real.log_le_log hc_pos (hL_lower σ t hσ_gt1 hσ_le2 ht)
  linarith

end R5H2R1H2Proof

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5_H2_R1.H2 :=
  R5H2R1H2Proof.proof
