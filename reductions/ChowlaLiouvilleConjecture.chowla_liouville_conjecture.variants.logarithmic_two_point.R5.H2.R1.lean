import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5
import Mathlib

/-
# Reduction of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point.R5.H2`

Reduces uniform non-pretentiousness of the Liouville function against all Dirichlet characters
`χ mod q` (`1 ≤ q ≤ A`) and Archimedean twists `|t| ≤ A X` to two textbook ingredients:
1. (`H1`) Small-constant upper bound `‖ζ(σ + i t)‖ ≤ ε log |t|` for `1 ≤ σ ≤ 2` and `|t| ≥ t₀(ε)`.
2. (`H2`) Compact-range uniform non-pretentiousness for each fixed `(q, χ)` and `|t| ≤ T₀`.

For `t₀ < |t| ≤ A X`, raising `-χ(p) p^{it}` to the even power `m = 2 * |(ZMod q)ˣ|` removes
the character `χ` (via `1 - Re(z^m) ≤ m² (1 - Re z)` for `‖z‖ = 1`), and comparing the Euler
products of `ζ(σ + i m t)` and `ζ(σ)` at `σ = 1 + 1 / log X` yields `‖ζ(σ + i m t)‖ ≥ c(A) log X`,
contradicting `H1`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5_H2_R1

open Filter Topology Finset Complex

private lemma liouville_prime_cast {p : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.liouville p : ℂ) = -1 := by
  have h : ArithmeticFunction.liouville p = -1 := by
    rw [ArithmeticFunction.liouville_apply hp.ne_zero]
    have hcf : ArithmeticFunction.cardFactors p = 1 := by
      simpa using ArithmeticFunction.cardFactors_apply_prime_pow hp (k := 1)
    simp [hcf]
  exact_mod_cast h

private lemma liouville_pret_summand_eq {q p : ℕ} (hp : p.Prime) (χ : DirichletCharacter ℂ q)
    (t : ℝ) :
    1 - ((ArithmeticFunction.liouville p : ℂ) * star (χ (p : ZMod q)) *
        Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re =
      1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))).re := by
  rw [liouville_prime_cast hp]
  have hstar : star (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))) =
      star (χ (p : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (p : ℝ)) := by
    rw [star_mul', Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hre : (star (χ (p : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re =
      (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))).re := by
    rw [← hstar, Complex.star_def, Complex.conj_re]
  have hneg : ((-1 : ℂ) * star (χ (p : ZMod q)) *
      Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re =
      -(star (χ (p : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re := by
    rw [mul_assoc, neg_one_mul, Complex.neg_re]
  rw [hneg, hre]
  ring

private lemma abs_sin_nat_mul_le (m : ℕ) (x : ℝ) :
    |Real.sin ((m : ℝ) * x)| ≤ (m : ℝ) * |Real.sin x| := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc |Real.sin ((m : ℝ) * x) * Real.cos x + Real.cos ((m : ℝ) * x) * Real.sin x|
        ≤ |Real.sin ((m : ℝ) * x) * Real.cos x| + |Real.cos ((m : ℝ) * x) * Real.sin x| :=
          abs_add_le _ _
      _ = |Real.sin ((m : ℝ) * x)| * |Real.cos x| + |Real.cos ((m : ℝ) * x)| * |Real.sin x| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((m : ℝ) * x)| * 1 + 1 * |Real.sin x| := by
          gcongr
          · exact Real.abs_cos_le_one x
          · exact Real.abs_cos_le_one ((m : ℝ) * x)
      _ ≤ (m : ℝ) * |Real.sin x| + |Real.sin x| := by linarith
      _ = ((m : ℝ) + 1) * |Real.sin x| := by ring

private lemma one_sub_re_pow_le (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) :
    1 - (z ^ m).re ≤ (m : ℝ) ^ 2 * (1 - z.re) := by
  set θ : ℝ := z.arg
  have hz_eq : z = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hzm_eq : z ^ m = Complex.exp (((m * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hz_eq, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hre1 : z.re = Real.cos θ := by
    rw [hz_eq, Complex.exp_ofReal_mul_I_re]
  have hrem : (z ^ m).re = Real.cos ((m : ℝ) * θ) := by
    rw [hzm_eq, Complex.exp_ofReal_mul_I_re]
  have hcos : ∀ y : ℝ, 1 - Real.cos y = 2 * (Real.sin (y / 2)) ^ 2 := fun y => by
    have h := Real.cos_two_mul' (y / 2)
    have hy : 2 * (y / 2) = y := by ring
    rw [hy] at h
    have hsc := Real.sin_sq_add_cos_sq (y / 2)
    linarith
  rw [hre1, hrem, hcos θ, hcos ((m : ℝ) * θ)]
  have hsin := abs_sin_nat_mul_le m (θ / 2)
  have harg : (m : ℝ) * θ / 2 = (m : ℝ) * (θ / 2) := by ring
  rw [harg]
  have hsq : |Real.sin ((m : ℝ) * (θ / 2))| ^ 2 ≤ ((m : ℝ) * |Real.sin (θ / 2)|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hsin 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  linarith

private lemma neg_log_norm_one_sub_ge {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    w.re - ‖w‖ ^ 2 / 2 ≤ -Real.log ‖1 - w‖ := by
  have hpos : 0 < ‖1 - w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at h
    linarith
  have hsq : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  have hlog := Real.log_le_sub_one_of_pos (sq_pos_of_pos hpos)
  rw [Real.log_pow, hsq] at hlog
  push_cast at hlog
  linarith

private lemma neg_log_norm_one_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    -Real.log ‖1 - w‖ ≤ w.re + 18 * ‖w‖ ^ 2 := by
  have hge : (1 / 2 : ℝ) ≤ ‖1 - w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at h
    linarith
  have hpos : 0 < ‖1 - w‖ := by linarith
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

private lemma norm_prime_cpow_neg (p : Nat.Primes) (σ u : ℝ) :
    ‖((p : ℕ) : ℂ) ^ (-((σ : ℂ) + Complex.I * (u : ℂ)))‖ = ((p : ℕ) : ℝ) ^ (-σ) := by
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  rw [Complex.norm_natCast_cpow_of_pos p.prop.pos]
  simp

private lemma re_prime_cpow_neg (p : Nat.Primes) (σ u : ℝ) :
    (((p : ℕ) : ℂ) ^ (-((σ : ℂ) + Complex.I * (u : ℂ)))).re =
      ((p : ℕ) : ℝ) ^ (-σ) * Real.cos (u * Real.log ((p : ℕ) : ℝ)) := by
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  have hp_ne : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
  have harg : (Real.log ((p : ℕ) : ℝ) : ℂ) * -((σ : ℂ) + Complex.I * (u : ℂ)) =
      ((-σ * Real.log ((p : ℕ) : ℝ) : ℝ) : ℂ) + ((-u * Real.log ((p : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  rw [show -u * Real.log ((p : ℕ) : ℝ) = -(u * Real.log ((p : ℕ) : ℝ)) by ring, Real.cos_neg,
    Real.rpow_def_of_pos hp_pos, mul_comm (Real.log _)]

private lemma summable_prime_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ)) := by
  have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hσ
  exact hnat.comp_injective Subtype.val_injective

private lemma log_norm_riemannZeta_eq {s : ℂ} (hs : 1 < s.re) :
    Real.log ‖riemannZeta s‖ = ∑' p : Nat.Primes, -Real.log ‖1 - ((p : ℕ) : ℂ) ^ (-s)‖ := by
  have hsum_c : Summable (fun p : Nat.Primes => ((p : ℕ) : ℂ) ^ (-s)) := by
    refine Summable.of_norm ?_
    have h := summable_prime_rpow_neg hs
    refine h.congr fun p => ?_
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
  have hsum_log : Summable (fun p : Nat.Primes => -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))) :=
    hsum_c.clog_one_sub.neg
  rw [← riemannZeta_eulerProduct_exp_log hs, Complex.norm_exp, Real.log_exp,
    Complex.re_tsum hsum_log]
  refine tsum_congr fun p => ?_
  rw [Complex.neg_re, Complex.log_re]

private lemma zeta_real_lower {σ : ℝ} (hσ : 1 < σ) :
    1 / (σ - 1) ≤ ‖riemannZeta (σ : ℂ)‖ := by
  have hs : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have hsum_nat : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
    have h := Real.summable_nat_rpow_inv.mpr hσ
    have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
      have := (summable_nat_add_iff 1).mpr h
      refine this.congr fun n => ?_
      rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
    exact h1
  have hre : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsumC : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (σ : ℂ)) := by
      refine Summable.of_norm ?_
      refine hsum_nat.congr fun n => ?_
      rw [norm_div, norm_one]
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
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
      have hx0 : x ≠ 0 := (lt_trans ha hx.1).ne'
      have h := Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hx0)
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
    have hX_pow : (X : ℝ) ^ (-δ) ≤ 1 := by
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith)
    have hpow_simp : ((2 ^ k * X : ℕ) : ℝ) ^ (-σ) * ((2 ^ (k + 1) * X : ℕ) : ℝ) ≤
        2 * ((2 : ℝ) ^ (-δ)) ^ k := by
      have h1 : ((2 ^ k * X : ℕ) : ℝ) ^ (-σ) * ((2 ^ (k + 1) * X : ℕ) : ℝ) =
          2 * (((2 ^ k * X : ℕ) : ℝ) ^ (-σ) * ((2 ^ k * X : ℕ) : ℝ)) := by
        push_cast; rw [pow_succ]; ring
      rw [h1]
      have h2 : ((2 ^ k * X : ℕ) : ℝ) ^ (-σ) * ((2 ^ k * X : ℕ) : ℝ) =
          ((2 ^ k * X : ℕ) : ℝ) ^ (-δ) := by
        conv_lhs => rhs; rw [← Real.rpow_one ((2 ^ k * X : ℕ) : ℝ)]
        rw [← Real.rpow_add hlow_pos]
        congr 1; ring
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
      have hqle : q ≤ M + X := by
        have := Nat.div_le_self ((p : ℕ) - 1) X
        omega
      have : Nat.log 2 q ≤ Nat.log 2 (M + X) := Nat.log_mono_right hqle
      omega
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
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
      congr 1; ring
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
    have hd : (δ * Real.log 2) / 2 = Real.log 2 / (2 * Real.log (X : ℝ)) := by
      dsimp [δ]; field_simp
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
        apply mul_le_mul_of_nonneg_left hgeom
        rw [hlog4]; positivity
    _ ≤ (2 * Real.log 4 / Real.log (X : ℝ)) * (1 / (Real.log 2 / (2 * Real.log (X : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by rw [hlog4]; positivity)
        exact one_div_le_one_div_of_le (by positivity) h1r_ge
    _ = 8 := by rw [hlog4]; field_simp [hlog2_pos.ne', hlogX_pos.ne']; ring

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

/-- Small-constant upper bound on `riemannZeta` in the strip `1 ≤ σ ≤ 2`, `|t| ≥ t₀`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 3 ≤ t₀ ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 → t₀ ≤ |t| →
    ‖riemannZeta (σ + Complex.I * t)‖ ≤ ε * Real.log |t|

/-- Compact-range uniform non-pretentiousness of the Liouville function for fixed `(q, χ)` and
`|t| ≤ T₀`. -/
def H2 : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T₀ M : ℝ), 1 ≤ q → 1 ≤ T₀ →
    ∀ᶠ X : ℕ in Filter.atTop, ∀ t : ℝ, |t| ≤ T₀ →
      M < ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5.H2 := by
  intro hZeta hCompact A hA1
  set ε : ℝ := Real.exp (-(2 * A + 4 * A ^ 3 + 60)) / 4
  have hε_pos : 0 < ε := by positivity
  obtain ⟨t₀, ht₀3, hZbound⟩ := hZeta ε hε_pos
  have ht₀1 : 1 ≤ t₀ := by linarith
  -- Uniform threshold over all finitely many (q, χ) with 1 ≤ q ≤ ⌊A⌋₊ for |t| ≤ t₀
  have hfin_small : ∃ X_sm : ℕ, ∀ q ∈ Finset.Icc 1 ⌊A⌋₊, ∀ χ : DirichletCharacter ℂ q,
      ∀ X : ℕ, X_sm ≤ X → ∀ t : ℝ, |t| ≤ t₀ →
        A < ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) := by
    have hq_ex : ∀ q ∈ Finset.Icc 1 ⌊A⌋₊, ∃ Nq : ℕ, ∀ χ : DirichletCharacter ℂ q,
        ∀ X : ℕ, Nq ≤ X → ∀ t : ℝ, |t| ≤ t₀ →
          A < ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
            (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      choose Nχ hNχ using fun χ : DirichletCharacter ℂ q =>
        Filter.eventually_atTop.mp (hCompact q χ t₀ A hq1 ht₀1)
      refine ⟨Finset.univ.sup Nχ, fun χ X hX t ht => ?_⟩
      exact hNχ χ X (le_trans (Finset.le_sup (Finset.mem_univ χ)) hX) t ht
    choose Nq hNq using hq_ex
    refine ⟨(Finset.Icc 1 ⌊A⌋₊).attach.sup (fun q => Nq q.1 q.2), fun q hq χ X hX t ht => ?_⟩
    exact hNq q hq χ X
      (le_trans (Finset.le_sup (f := fun r : {r // r ∈ Finset.Icc 1 ⌊A⌋₊} => Nq r.1 r.2)
        (Finset.mem_attach _ ⟨q, hq⟩)) hX) t ht
  obtain ⟨X_sm, hX_sm⟩ := hfin_small
  set X₁ : ℕ := max (max X_sm 3) ⌈2 * A ^ 2⌉₊
  refine Filter.eventually_atTop.mpr ⟨X₁, fun X hX q χ t hq1 hqA htA => ?_⟩
  have hX_ge_sm : X_sm ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX3 : 3 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_2A2 : 2 * A ^ 2 ≤ (X : ℝ) :=
    (Nat.le_ceil (2 * A ^ 2)).trans (by exact_mod_cast (le_max_right _ _).trans hX)
  have hrewrite :
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        (1 - ((ArithmeticFunction.liouville p : ℂ) * star (χ (p : ZMod q)) *
          Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) =
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [liouville_pret_summand_eq (Finset.mem_filter.mp hp).2]
  rw [hrewrite]
  -- Case 1: |t| ≤ t₀
  rcases le_or_gt |t| t₀ with ht_sm | ht_lg
  · have hq_mem : q ∈ Finset.Icc 1 ⌊A⌋₊ :=
      Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hqA⟩
    exact hX_sm q hq_mem χ X hX_ge_sm t ht_sm
  -- Case 2: t₀ < |t| ≤ A * X
  · by_contra hle
    push Not at hle
    have : NeZero q := ⟨by omega⟩
    set k : ℕ := Fintype.card (ZMod q)ˣ
    set m : ℕ := 2 * k
    have hk_pos : 1 ≤ k := Fintype.card_pos
    have hk_le_q : k ≤ q := by
      calc k = Fintype.card (ZMod q)ˣ := rfl
        _ ≤ Fintype.card (ZMod q) := Fintype.card_le_of_injective Units.val Units.val_injective
        _ = q := ZMod.card q
    have hm_ge2 : 2 ≤ m := by omega
    have hm_le : (m : ℝ) ≤ 2 * A := by
      have : (m : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * q)
      linarith
    set u : ℝ := (m : ℝ) * t
    have hu_ge : t₀ ≤ |u| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
      nlinarith
    have hu_le : |u| ≤ 2 * A ^ 2 * (X : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      calc (m : ℝ) * |t| ≤ (2 * A) * (A * (X : ℝ)) :=
            mul_le_mul hm_le htA (abs_nonneg t) (by positivity)
        _ = 2 * A ^ 2 * (X : ℝ) := by ring
    -- Step A: Compare ∑_{p ≤ X} (1 - cos(u log p)) / p with m² * S + 2 A
    have hcos_sum :
        ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (1 - Real.cos (u * Real.log (p : ℝ))) / (p : ℝ) ≤ 2 * A + 4 * A ^ 3 := by
      have hsplit :
          ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
            (1 - Real.cos (u * Real.log (p : ℝ))) / (p : ℝ) ≤
          ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
            ((if p ∣ q then (2 : ℝ) / (p : ℝ) else 0) +
              (m : ℝ) ^ 2 * ((1 + (χ (p : ZMod q) *
                Complex.exp (Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ))) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hprime : p.Prime := (Finset.mem_filter.mp hp).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
        have hterm_nn : 0 ≤ (1 + (χ (p : ZMod q) *
            Complex.exp (Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) := by
          have h1 : ‖χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))‖ ≤ 1 := by
            rw [norm_mul, show Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
                ((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact χ.norm_le_one _
          have hre := Complex.abs_re_le_norm
            (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ)))
          rw [abs_le] at hre
          exact div_nonneg (by linarith) hp_pos.le
        by_cases hdvd : p ∣ q
        · rw [if_pos hdvd]
          have h1 : (1 - Real.cos (u * Real.log (p : ℝ))) / (p : ℝ) ≤ 2 / (p : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (u * Real.log (p : ℝ))])
              hp_pos.le
          have h2 : 0 ≤ (m : ℝ) ^ 2 * ((1 + (χ (p : ZMod q) *
              Complex.exp (Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) := by positivity
          linarith
        · rw [if_neg hdvd, zero_add]
          have hunit : IsUnit (p : ZMod q) := (ZMod.isUnit_prime_iff_not_dvd hprime).mpr hdvd
          have hχ_pow : (χ (p : ZMod q)) ^ k = 1 := by
            rw [← map_pow]
            have hu_pow : hunit.unit ^ k = 1 := pow_card_eq_one
            have hp_pow : (p : ZMod q) ^ k = 1 := by
              have hval := congrArg Units.val hu_pow
              simpa [hunit.unit_spec] using hval
            rw [hp_pow, map_one]
          have hχ_norm : ‖χ (p : ZMod q)‖ = 1 := by
            have hpow : ‖χ (p : ZMod q)‖ ^ k = 1 := by
              rw [← norm_pow, hχ_pow, norm_one]
            have h1 : ‖χ (p : ZMod q)‖ ^ k = 1 ^ k := by simpa using hpow
            exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by omega)).mp h1
          set z : ℂ := -(χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ)))
          have hz_norm : ‖z‖ = 1 := by
            simp only [z, norm_neg, norm_mul, hχ_norm, one_mul]
            rw [show Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
                ((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          have hzm : z ^ m = Complex.exp (((u * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
            simp only [z, m]
            rw [neg_pow, show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_mul,
              mul_pow, show (χ (p : ZMod q)) ^ (2 * k) = 1 by
                rw [mul_comm 2 k, pow_mul, hχ_pow, one_pow], one_mul, ← Complex.exp_nat_mul]
            congr 1; simp only [u, m]; push_cast; ring
          have hpow_le := one_sub_re_pow_le z hz_norm m
          rw [hzm, Complex.exp_ofReal_mul_I_re] at hpow_le
          have hzre : 1 - z.re =
              1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))).re := by
            simp only [z, Complex.neg_re]; ring
          rw [hzre] at hpow_le
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hpow_le hp_pos.le
      have hdvd_sum : ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (if p ∣ q then (2 : ℝ) / (p : ℝ) else 0) ≤ 2 * A := by
        rw [← Finset.sum_filter]
        have hsub : ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q) ⊆ Finset.Icc 1 q := by
          intro p hp
          have h1 := Finset.mem_filter.mp hp
          have h2 := Finset.mem_filter.mp h1.1
          exact Finset.mem_Icc.mpr ⟨h2.2.one_le, Nat.le_of_dvd (by omega) h1.2⟩
        calc ∑ p ∈ ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q), (2 : ℝ) / (p : ℝ)
            ≤ ∑ p ∈ ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q), (1 : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
              rw [div_le_one (by linarith)]; exact hp2
          _ ≤ ∑ _p ∈ Finset.Icc 1 q, (1 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le_one)
          _ = (q : ℝ) := by simp
          _ ≤ 2 * A := by linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsplit
      have hm2_le : (m : ℝ) ^ 2 ≤ 4 * A ^ 2 := by nlinarith
      have hS_nn : 0 ≤ ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) := by
        refine Finset.sum_nonneg fun p hp => ?_
        have hprime : p.Prime := (Finset.mem_filter.mp hp).2
        have h1 : ‖χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))‖ ≤ 1 := by
          rw [norm_mul, show Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
              ((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact χ.norm_le_one _
        have hre := Complex.abs_re_le_norm
          (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ)))
        rw [abs_le] at hre
        exact div_nonneg (by linarith) (by exact_mod_cast hprime.pos.le)
      have hmul : (m : ℝ) ^ 2 * ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (1 + (χ (p : ZMod q) * Complex.exp (Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) ≤
          4 * A ^ 3 := by
        calc (m : ℝ) ^ 2 * _ ≤ (4 * A ^ 2) * A := mul_le_mul hm2_le hle hS_nn (by positivity)
          _ = 4 * A ^ 3 := by ring
      linarith
    -- Step B: Compare log ‖ζ(σ)‖ - log ‖ζ(σ + i u)‖ at σ = 1 + 1 / log X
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
    have hs1 : (1 : ℝ) < ((σ : ℂ)).re := by simpa using hσ_gt1
    have hs2 : (1 : ℝ) < ((σ : ℂ) + Complex.I * (u : ℂ)).re := by simpa using hσ_gt1
    have hlog_z1 := log_norm_riemannZeta_eq hs1
    have hlog_z2 := log_norm_riemannZeta_eq hs2
    have hsum_neglog : ∀ s : ℂ, 1 < s.re →
        Summable (fun p : Nat.Primes => -Real.log ‖1 - ((p : ℕ) : ℂ) ^ (-s)‖) := fun s hs => by
      have hc : Summable (fun p : Nat.Primes => ((p : ℕ) : ℂ) ^ (-s)) := by
        refine Summable.of_norm ?_
        exact (summable_prime_rpow_neg hs).congr fun p => by
          rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
      have hl : Summable (fun p : Nat.Primes => (-Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))).re) :=
        Complex.reCLM.summable hc.clog_one_sub.neg
      exact hl.congr fun p => by simp [Complex.log_re]
    have hdiff_eq : Real.log ‖riemannZeta (σ : ℂ)‖ - Real.log ‖riemannZeta ((σ : ℂ) + Complex.I * u)‖ =
        ∑' p : Nat.Primes, (-Real.log ‖1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖ -
          (-Real.log ‖1 - ((p : ℕ) : ℂ) ^ (-((σ : ℂ) + Complex.I * u))‖)) := by
      rw [hlog_z1, hlog_z2, ← Summable.tsum_sub (hsum_neglog _ hs1) (hsum_neglog _ hs2)]
    have hpw : ∀ p : Nat.Primes,
        (-Real.log ‖1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖ -
          (-Real.log ‖1 - ((p : ℕ) : ℂ) ^ (-((σ : ℂ) + Complex.I * u))‖)) ≤
        (if (p : ℕ) ≤ X then (1 - Real.cos (u * Real.log ((p : ℕ) : ℝ))) / ((p : ℕ) : ℝ) else 0) +
        2 * (if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-σ) else 0) +
        19 * ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
      intro p
      have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
      have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
      have hw1_norm : ‖((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖ = ((p : ℕ) : ℝ) ^ (-σ) := by
        simpa using norm_prime_cpow_neg p σ 0
      have hw2_norm : ‖((p : ℕ) : ℂ) ^ (-((σ : ℂ) + Complex.I * u))‖ = ((p : ℕ) : ℝ) ^ (-σ) :=
        norm_prime_cpow_neg p σ u
      have hp_le_half : ((p : ℕ) : ℝ) ^ (-σ) ≤ 1 / 2 := by
        calc ((p : ℕ) : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
      have h1 := neg_log_norm_one_sub_le (w := ((p : ℕ) : ℂ) ^ (-(σ : ℂ))) (by rw [hw1_norm]; exact hp_le_half)
      have h2 := neg_log_norm_one_sub_ge (w := ((p : ℕ) : ℂ) ^ (-((σ : ℂ) + Complex.I * u)))
        (by rw [hw2_norm]; exact hp_le_half)
      rw [hw1_norm] at h1
      rw [hw2_norm, re_prime_cpow_neg] at h2
      have hw1_re : (((p : ℕ) : ℂ) ^ (-(σ : ℂ))).re = ((p : ℕ) : ℝ) ^ (-σ) := by
        simpa using re_prime_cpow_neg p σ 0
      rw [hw1_re] at h1
      have hsq_le : (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (-σ)) 2, ← Real.rpow_mul hp_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      have hcos_nn : 0 ≤ 1 - Real.cos (u * Real.log ((p : ℕ) : ℝ)) := by
        linarith [Real.cos_le_one (u * Real.log ((p : ℕ) : ℝ))]
      have hcos_le2 : 1 - Real.cos (u * Real.log ((p : ℕ) : ℝ)) ≤ 2 := by
        linarith [Real.neg_one_le_cos (u * Real.log ((p : ℕ) : ℝ))]
      have hmain_p : ((p : ℕ) : ℝ) ^ (-σ) * (1 - Real.cos (u * Real.log ((p : ℕ) : ℝ))) ≤
          (if (p : ℕ) ≤ X then (1 - Real.cos (u * Real.log ((p : ℕ) : ℝ))) / ((p : ℕ) : ℝ) else 0) +
          2 * (if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-σ) else 0) := by
        by_cases hleX : (p : ℕ) ≤ X
        · rw [if_pos hleX, if_neg (by omega), mul_zero, add_zero]
          have hσ1 : ((p : ℕ) : ℝ) ^ (-σ) ≤ 1 / ((p : ℕ) : ℝ) := by
            rw [one_div, ← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          calc ((p : ℕ) : ℝ) ^ (-σ) * (1 - Real.cos (u * Real.log ((p : ℕ) : ℝ)))
              ≤ (1 / ((p : ℕ) : ℝ)) * (1 - Real.cos (u * Real.log ((p : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right hσ1 hcos_nn
            _ = (1 - Real.cos (u * Real.log ((p : ℕ) : ℝ))) / ((p : ℕ) : ℝ) := by ring
        · rw [if_neg hleX, if_pos (by omega), zero_add]
          nlinarith [Real.rpow_nonneg hp_pos.le (-σ)]
      have hexp_p : ((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-σ) * Real.cos (u * Real.log ((p : ℕ) : ℝ)) =
          ((p : ℕ) : ℝ) ^ (-σ) * (1 - Real.cos (u * Real.log ((p : ℕ) : ℝ))) := by ring
      have h2nn : 0 ≤ ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by positivity
      linarith
    have hsum_fin : Summable (fun p : Nat.Primes =>
        if (p : ℕ) ≤ X then (1 - Real.cos (u * Real.log ((p : ℕ) : ℝ))) / ((p : ℕ) : ℝ) else 0) :=
      summable_primes_le X (fun p => (1 - Real.cos (u * Real.log (p : ℝ))) / (p : ℝ))
    have hsum_tail : Summable (fun p : Nat.Primes =>
        2 * (if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-σ) else 0)) :=
      ((summable_prime_rpow_neg hσ_gt1).of_nonneg_of_le
        (fun p => by split_ifs <;> positivity)
        (fun p => by split_ifs; exact le_rfl; positivity)).mul_left 2
    have hsum_sq : Summable (fun p : Nat.Primes => 19 * ((p : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
      (summable_prime_rpow_neg (by norm_num : (1 : ℝ) < 2)).mul_left 19
    have htsum_fin_eq : ∑' p : Nat.Primes,
        (if (p : ℕ) ≤ X then (1 - Real.cos (u * Real.log ((p : ℕ) : ℝ))) / ((p : ℕ) : ℝ) else 0) =
        ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (1 - Real.cos (u * Real.log (p : ℝ))) / (p : ℝ) :=
      tsum_primes_le_eq X (fun p => (1 - Real.cos (u * Real.log (p : ℝ))) / (p : ℝ))
    have hdiff_le : Real.log ‖riemannZeta (σ : ℂ)‖ -
        Real.log ‖riemannZeta ((σ : ℂ) + Complex.I * u)‖ ≤ 2 * A + 4 * A ^ 3 + 60 := by
      rw [hdiff_eq]
      calc ∑' p : Nat.Primes, (-Real.log ‖1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖ -
            (-Real.log ‖1 - ((p : ℕ) : ℂ) ^ (-((σ : ℂ) + Complex.I * u))‖))
          ≤ ∑' p : Nat.Primes,
              ((if (p : ℕ) ≤ X then (1 - Real.cos (u * Real.log ((p : ℕ) : ℝ))) / ((p : ℕ) : ℝ) else 0) +
                2 * (if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-σ) else 0) +
                19 * ((p : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
            Summable.tsum_le_tsum hpw ((hsum_neglog _ hs1).sub (hsum_neglog _ hs2))
              ((hsum_fin.add hsum_tail).add hsum_sq)
        _ = (∑' p : Nat.Primes, if (p : ℕ) ≤ X then
              (1 - Real.cos (u * Real.log ((p : ℕ) : ℝ))) / ((p : ℕ) : ℝ) else 0) +
            (∑' p : Nat.Primes, 2 * (if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-σ) else 0)) +
            (∑' p : Nat.Primes, 19 * ((p : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
            rw [Summable.tsum_add (hsum_fin.add hsum_tail) hsum_sq,
              Summable.tsum_add hsum_fin hsum_tail]
        _ ≤ (2 * A + 4 * A ^ 3) + 2 * 8 + 19 * 2 := by
            rw [htsum_fin_eq, tsum_mul_left, tsum_mul_left]
            have htail := prime_tail_sum_le X hX3
            have hsq := sum_inv_prime_sq_le
            linarith
        _ ≤ 2 * A + 4 * A ^ 3 + 60 := by linarith
    have hz1_ge : Real.log (X : ℝ) ≤ ‖riemannZeta (σ : ℂ)‖ := by
      have h := zeta_real_lower hσ_gt1
      have hsub : σ - 1 = 1 / Real.log (X : ℝ) := by dsimp [σ]; ring
      rw [hsub, one_div_one_div] at h
      exact h
    have hz2_pos : 0 < ‖riemannZeta ((σ : ℂ) + Complex.I * u)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs2)
    have hlog_z1_ge : Real.log (Real.log (X : ℝ)) ≤ Real.log ‖riemannZeta (σ : ℂ)‖ :=
      Real.log_le_log hlogX_pos hz1_ge
    have hz2_lower : 4 * ε * Real.log (X : ℝ) ≤ ‖riemannZeta ((σ : ℂ) + Complex.I * u)‖ := by
      have h1 : Real.log (4 * ε * Real.log (X : ℝ)) ≤
          Real.log ‖riemannZeta ((σ : ℂ) + Complex.I * u)‖ := by
        rw [Real.log_mul (by positivity) hlogX_pos.ne']
        have h4e : 4 * ε = Real.exp (-(2 * A + 4 * A ^ 3 + 60)) := by dsimp [ε]; ring
        rw [h4e, Real.log_exp]
        linarith
      exact (Real.log_le_log_iff (by positivity) hz2_pos).mp h1
    have hz2_upper : ‖riemannZeta ((σ : ℂ) + Complex.I * u)‖ ≤ 2 * ε * Real.log (X : ℝ) := by
      have hZ := hZbound σ u hσ_gt1.le hσ_le2 hu_ge
      have hlog_u : Real.log |u| ≤ 2 * Real.log (X : ℝ) := by
        have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
        have hu_pos : 0 < |u| := by linarith
        have hle_X2 : |u| ≤ (X : ℝ) ^ 2 := by
          calc |u| ≤ 2 * A ^ 2 * (X : ℝ) := hu_le
            _ ≤ (X : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hX_2A2 hXpos.le
            _ = (X : ℝ) ^ 2 := (sq (X : ℝ)).symm
        have h := Real.log_le_log hu_pos hle_X2
        rw [Real.log_pow] at h
        simpa using h
      calc ‖riemannZeta ((σ : ℂ) + Complex.I * u)‖
          ≤ ε * Real.log |u| := hZ
        _ ≤ ε * (2 * Real.log (X : ℝ)) := mul_le_mul_of_nonneg_left hlog_u hε_pos.le
        _ = 2 * ε * Real.log (X : ℝ) := by ring
    have hpos_prod : 0 < ε * Real.log (X : ℝ) := mul_pos hε_pos hlogX_pos
    linarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5_H2_R1
