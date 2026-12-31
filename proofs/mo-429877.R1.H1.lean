import OMAReductions.R_mo_429877_R1
import Mathlib

/-!
We prove that `Real.log 2` is irrational using Mathlib's analytic approximation theorem
`LindemannWeierstrass.exp_polynomial_approx`.

If `Real.log 2` were rational, positivity of `Real.log 2` would give positive natural numbers
`a, b` with `Real.log 2 = a / b`, hence `Real.exp a = 2 ^ b`. Applying
`LindemannWeierstrass.exp_polynomial_approx` to `f = X - C (a : ℤ)` yields a constant `c`
such that for every prime `p > max a 2` there exist an integer `n` not divisible by `p` and
`gp : ℤ[X]` with
`|n * 2 ^ b - p * gp(a)| ≤ c ^ p / (p - 1)!`.
The integer `m = n * 2 ^ b - p * gp(a)` is nonzero because `p` is an odd prime not dividing `n`,
so `1 ≤ |m| ≤ |c| * (|c| ^ (p - 1) / (p - 1)!)`, contradicting `|c| ^ k / k! → 0` for large `p`.
-/

open scoped Nat
open Polynomial Filter

private lemma irrational_log_two : Irrational (Real.log 2) := by
  rintro ⟨q, hq⟩
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_pos : (0 : ℚ) < q := by
    exact_mod_cast (hq.symm ▸ hlog_pos)
  have hnum_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
  set a : ℕ := q.num.toNat
  set b : ℕ := q.den
  have ha_cast : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := q.pos
  have hab : (a : ℝ) = (b : ℝ) * Real.log 2 := by
    have hq_real : Real.log 2 = (a : ℝ) / (b : ℝ) := by
      rw [← hq, Rat.cast_def, ← ha_cast]
      simp [b]
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    exact ((eq_div_iff hb_ne).mp hq_real).symm.trans (mul_comm _ _)
  have hexp_eq : Real.exp (a : ℝ) = (2 : ℝ) ^ b := by
    rw [hab, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  let f : ℤ[X] := X - C (a : ℤ)
  have hf0 : f.eval 0 ≠ 0 := by
    simp [f, ha_pos.ne']
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  have hf_natAbs : (f.eval 0).natAbs = a := by
    simp [f]
  have ha_root : (a : ℂ) ∈ f.aroots ℂ := by
    rw [mem_aroots]
    refine ⟨?_, ?_⟩
    · intro h0
      have := congrArg (fun p : ℤ[X] => p.eval 0) h0
      exact hf0 (by simpa using this)
    · simp [f]
  have htend : Tendsto (fun k : ℕ => |c| ^ k / (k ! : ℝ)) atTop (nhds 0) :=
    (Real.summable_pow_div_factorial |c|).tendsto_atTop_zero
  have hev : ∀ᶠ k : ℕ in atTop, |c| ^ k / (k ! : ℝ) < 1 / (|c| + 1) :=
    htend.eventually (gt_mem_nhds (by positivity))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (N + 1) (max a 2 + 1))
  have hp_gt_a : p > (f.eval 0).natAbs := by
    rw [hf_natAbs]
    omega
  have hp_gt_two : 2 < p := by omega
  have hp_sub_ge : N ≤ p - 1 := by omega
  obtain ⟨n, hpn, gp, -, hbound⟩ := hc p hp_gt_a hp_prime
  have hbnd := hbound ha_root
  let m : ℤ := n * (2 : ℤ) ^ b - (p : ℤ) * gp.eval (a : ℤ)
  have hm_eq : n • Complex.exp (a : ℂ) - p • aeval (a : ℂ) gp = (m : ℂ) := by
    have hexp_c : Complex.exp (a : ℂ) = ((2 : ℤ) ^ b : ℂ) := by
      have h1 : Complex.exp (a : ℂ) = ((Real.exp (a : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_exp]
      rw [h1, hexp_eq]
      norm_cast
    have haeval_gp : aeval (a : ℂ) gp = algebraMap ℤ ℂ (gp.eval (a : ℤ)) := by
      have h1 : (a : ℂ) = algebraMap ℤ ℂ (a : ℤ) := by simp
      rw [h1, aeval_algebraMap_apply_eq_algebraMap_eval]
    simp only [m, zsmul_eq_mul, nsmul_eq_mul, hexp_c, haeval_gp, eq_intCast]
    push_cast
    ring
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hdvd_mul : (p : ℤ) ∣ n * (2 : ℤ) ^ b := by
      refine ⟨gp.eval (a : ℤ), ?_⟩
      linarith [hm0]
    have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    rcases hp_int_prime.dvd_or_dvd hdvd_mul with hdn | hd2
    · exact hpn hdn
    · have hd_two : (p : ℤ) ∣ 2 := hp_int_prime.dvd_of_dvd_pow hd2
      have hle : p ≤ 2 := by
        exact_mod_cast Int.le_of_dvd (by norm_num) hd_two
      omega
  have hm_ge_one : (1 : ℝ) ≤ ‖(m : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hm_ne
  have hupper : c ^ p / ((p - 1)! : ℝ) < 1 := by
    have hpow_le : c ^ p ≤ |c| ^ p := by
      calc c ^ p ≤ |c ^ p| := le_abs_self _
        _ = |c| ^ p := abs_pow c p
    have hdiv_le : c ^ p / ((p - 1)! : ℝ) ≤ |c| ^ p / ((p - 1)! : ℝ) :=
      div_le_div_of_nonneg_right hpow_le (by positivity)
    have hfac_eq : |c| ^ p / ((p - 1)! : ℝ) = |c| * (|c| ^ (p - 1) / ((p - 1)! : ℝ)) := by
      have hpow : |c| ^ p = |c| * |c| ^ (p - 1) := by
        have hp1 : p = (p - 1) + 1 := by omega
        conv_lhs => rw [hp1, pow_succ']
      rw [hpow]
      ring
    have hsmall : |c| ^ (p - 1) / ((p - 1)! : ℝ) < 1 / (|c| + 1) := hN (p - 1) hp_sub_ge
    calc c ^ p / ((p - 1)! : ℝ)
        ≤ |c| ^ p / ((p - 1)! : ℝ) := hdiv_le
      _ = |c| * (|c| ^ (p - 1) / ((p - 1)! : ℝ)) := hfac_eq
      _ ≤ |c| * (1 / (|c| + 1)) := by gcongr
      _ < (|c| + 1) * (1 / (|c| + 1)) := by
          have : 0 < 1 / (|c| + 1) := by positivity
          nlinarith
      _ = 1 := by field_simp
  rw [hm_eq] at hbnd
  linarith

theorem OMA.solution : OMA.R_mo_429877_R1.H1 :=
  irrational_log_two
