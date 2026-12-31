import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of `TwinPrimes.twin_primes.R3.H2.R1.H4.R2.H4.R1.H3`.

Establishes the uniform sieve bound `∃ K > 0, ∀ 1/4 < s < t < 1/2, ∀ᶠ x, ...` by:
1. Proving Mertens' first theorem and the prime reciprocal interval bound
   `∑_{s L < log p ≤ L/2 + 1} 1/p ≤ 4 * (1/2 - s + 13/L)`.
2. Proving a self-contained 2D Selberg upper-bound sieve on odd squarefree moduli `d ≤ z`
   for the quadratic shifts `q * (p * q ± 2)` (`z < p` odd prime), with explicit diagonalization,
   `|λ_d| ≤ 1`, CRT root counting (`2^ω(D)`), and harmonic-square lower bound on `G(z)`.
3. Showing that a prime factor `q` with `log q > (1 - s) L + 2` kills `D m` for `Ω(m) ≥ 3`,
   reducing the inclusion-exclusion defect exactly to prime-semiprime and semiprime-semiprime pairs
   whose smaller semiprime factor lies in `(x^s, √(2x + 2)]` and whose shifted partner is `z`-rough.
4. Summing the 2D Selberg bound over `p ∈ (x^s, √(2x + 2)]` with `z = ⌊exp(L/12)⌋₊` to obtain
   the uniform constant `K = 500000`.
-/

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical

/- Section 1: Elementary Log Bounds and Mertens' First Theorem -/

private lemma log_two_lt : Real.log 2 < (694 : ℝ) / 1000 := by
  have h1 : (2 : ℝ) < Real.exp ((694 : ℝ) / 1000) := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (694 : ℝ) / 1000) 6
    have hnum : (2 : ℝ) < ∑ i ∈ range 6, ((694 : ℝ) / 1000) ^ i / (Nat.factorial i : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have h2 := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h1
  rwa [Real.log_exp] at h2

private lemma log_factorial_lower {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ Real.log ((N.factorial : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfpos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hterm : (N : ℝ) ^ N / (N.factorial : ℝ) ≤ Real.exp (N : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg N) (N + 1)
    have hmem : N ∈ range (N + 1) := mem_range.mpr (Nat.lt_succ_self N)
    have hle : (N : ℝ) ^ N / (N.factorial : ℝ) ≤
        ∑ i ∈ range (N + 1), (N : ℝ) ^ i / (Nat.factorial i : ℝ) :=
      single_le_sum (f := fun i => (N : ℝ) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) hmem
    exact hle.trans hs
  have hlog := Real.log_le_log (by positivity) hterm
  rw [Real.log_div (by positivity) hfpos.ne', Real.log_pow, Real.log_exp] at hlog
  linarith

private lemma log_factorial_upper {N : ℕ} :
    Real.log ((N.factorial : ℕ) : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
  have hfac : N.factorial ≤ N ^ N := by
    have hprod : N.factorial = ∏ i ∈ Icc 1 N, i := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega), ih, mul_comm]
    rw [hprod]
    calc
      ∏ i ∈ Icc 1 N, i ≤ ∏ _i ∈ Icc 1 N, N := Finset.prod_le_prod' fun i hi => (mem_Icc.mp hi).2
      _ = N ^ N := by simp
  have hfpos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hle : ((N.factorial : ℕ) : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast hfac
  have hlog := Real.log_le_log hfpos hle
  rwa [Real.log_pow] at hlog

private noncomputable def thetaN (N : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)

private lemma choose_odd_le_pow (m : ℕ) :
    (2 * m + 1).choose (m + 1) ≤ 2 ^ (2 * m) := by
  have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
    have := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
    simpa [show 2 * m + 1 - m = m + 1 by omega] using this.symm
  have hsum := Nat.sum_range_choose (2 * m + 1)
  have hm1 : m ∈ range (2 * m + 2) := mem_range.mpr (by omega)
  have hm2 : m + 1 ∈ range (2 * m + 2) := mem_range.mpr (by omega)
  have hpair : (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) ≤
      ∑ i ∈ range (2 * m + 2), (2 * m + 1).choose i := by
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ range (2 * m + 2) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.sum_le_sum_of_subset hsub (f := fun i => (2 * m + 1).choose i)
    rwa [Finset.sum_pair (by omega : m ≠ m + 1)] at this
  rw [hsum, hsym] at hpair
  have hpow : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by ring
  omega

private lemma thetaN_step (m : ℕ) (hm : 1 ≤ m) :
    thetaN (2 * m + 1) - thetaN (m + 1) ≤ (2 * (m : ℝ)) * Real.log 2 := by
  set S := (Ioc (m + 1) (2 * m + 1)).filter Nat.Prime
  have hsub : (Icc 1 (m + 1)).filter Nat.Prime ⊆ (Icc 1 (2 * m + 1)).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have hsdiff : ((Icc 1 (2 * m + 1)).filter Nat.Prime) \ ((Icc 1 (m + 1)).filter Nat.Prime) = S := by
    ext p
    simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, h2⟩, hp⟩, hnot⟩
      refine ⟨⟨?_, h2⟩, hp⟩
      by_contra hle
      exact hnot ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨⟨by omega, h2⟩, hp⟩, fun h => by omega⟩
  have hdiff : thetaN (2 * m + 1) - thetaN (m + 1) = ∑ p ∈ S, Real.log (p : ℝ) := by
    unfold thetaN
    rw [← Finset.sum_sdiff hsub, hsdiff]
    ring
  rw [hdiff]
  have hdvd : (∏ p ∈ S, p) ∣ (2 * m + 1).choose (m + 1) := by
    refine Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2.prime) ?_
    intro p hp
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
    have hdiv := hpr.dvd_choose_add (a := m + 1) (b := m) (by omega) (by omega) (by omega)
    simpa [show m + 1 + m = 2 * m + 1 by omega] using hdiv
  have hpos_ch : 0 < (2 * m + 1).choose (m + 1) := Nat.choose_pos (by omega)
  have hprod_le : (∏ p ∈ S, p) ≤ 2 ^ (2 * m) :=
    (Nat.le_of_dvd hpos_ch hdvd).trans (choose_odd_le_pow m)
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => by
      dsimp only [S] at hp
      exact (Finset.mem_filter.mp hp).2.pos
  have hlog_prod : ∑ p ∈ S, Real.log (p : ℝ) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  rw [hlog_prod]
  have hleR : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by exact_mod_cast hprod_le
  have hlog := Real.log_le_log hprod_pos hleR
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  exact hlog

private lemma thetaN_le (N : ℕ) : thetaN N ≤ 2 * (N : ℝ) * Real.log 2 := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n ≤ 1
    · have hemp : (Icc 1 n).filter Nat.Prime = ∅ := by
        ext p
        simp only [mem_filter, mem_Icc, notMem_empty, iff_false]
        rintro ⟨⟨_, h2⟩, hp⟩
        have := hp.two_le
        omega
      unfold thetaN
      rw [hemp, sum_empty]
      positivity
    · by_cases h2 : n = 2
      · subst h2
        have hs : (Icc 1 2).filter Nat.Prime = {2} := by
          ext p
          simp only [mem_filter, mem_Icc, mem_singleton]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩; have := hp.two_le; omega
          · rintro rfl; exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
        unfold thetaN
        rw [hs, sum_singleton]
        norm_num
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm2 : 2 ≤ m := by omega
          have hcomp : ¬ n.Prime := by
            intro hp
            have h2d : 2 ∣ n := ⟨m, by omega⟩
            rcases hp.eq_one_or_self_of_dvd 2 h2d with h | h <;> omega
          have heq : (Icc 1 n).filter Nat.Prime = (Icc 1 (n - 1)).filter Nat.Prime := by
            ext p
            simp only [mem_filter, mem_Icc]
            constructor
            · rintro ⟨⟨ha, hb⟩, hp⟩
              refine ⟨⟨ha, ?_⟩, hp⟩
              by_contra hlt
              have heq' : p = n := by omega
              exact hcomp (heq' ▸ hp)
            · rintro ⟨⟨ha, hb⟩, hp⟩
              exact ⟨⟨ha, by omega⟩, hp⟩
          have hth : thetaN n = thetaN (n - 1) := by unfold thetaN; rw [heq]
          rw [hth]
          have hih := ih (n - 1) (by omega)
          have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          nlinarith
        · have hm1 : 1 ≤ m := by omega
          have hih := ih (m + 1) (by omega)
          have hst := thetaN_step m hm1
          rw [hm]
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          linarith [show 2 * ((2 * m + 1 : ℕ) : ℝ) * Real.log 2 =
            2 * ((m + 1 : ℕ) : ℝ) * Real.log 2 + 2 * (m : ℝ) * Real.log 2 by push_cast; ring]

private lemma sum_log_div_mul_pred_le (N : ℕ) :
    (∑ k ∈ Icc 2 N, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤ 8 := by
  have hterm : ∀ k ∈ Icc 2 N,
      Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkmpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hkm_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
    have hskm : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hkmpos
    have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      have hsq : (k : ℝ) = Real.sqrt (k : ℝ) ^ 2 := (Real.sq_sqrt hkpos.le).symm
      conv_lhs => rw [hsq, Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos hsk]
    have hdiff_eq :
        1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ) =
          1 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
      have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
      have hsqdiff :
          (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
        calc
          (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
              (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))
              = Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 := by ring
          _ = (k : ℝ) - ((k - 1 : ℕ) : ℝ) := by
                rw [Real.sq_sqrt hkpos.le, Real.sq_sqrt hkmpos.le]
          _ = 1 := by linarith [hkm_cast]
      field_simp [hsk.ne', hskm.ne', hsum_pos.ne']
      linarith
    have hsk_le : Real.sqrt (k : ℝ) ≤ 3 * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt ((k - 1 : ℕ) : ℝ))]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt hkmpos.le, hkm_cast]
      have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      nlinarith
    have hnum_le :
        Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
          2 / (Real.sqrt (k : ℝ) * ((k : ℝ) - 1)) := by
      have h1 : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
          (2 * Real.sqrt (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1)) :=
        div_le_div_of_nonneg_right hlog_le (by nlinarith)
      have h2 : (2 * Real.sqrt (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1)) =
          2 / (Real.sqrt (k : ℝ) * ((k : ℝ) - 1)) := by
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkpos.le
        field_simp [hsk.ne', show (k : ℝ) - 1 ≠ 0 by linarith [hkm_cast, hkmpos]]
        nlinarith
      linarith
    refine hnum_le.trans ?_
    rw [hdiff_eq]
    have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
    have hdenom1 : 0 < Real.sqrt (k : ℝ) * ((k : ℝ) - 1) := by
      rw [← hkm_cast]; positivity
    have hdenom2 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by positivity
    rw [mul_one_div, div_le_div_iff₀ hdenom1 hdenom2]
    have hsqkm : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Real.mul_self_sqrt hkmpos.le, hkm_cast]
    have hprod_le : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ 3 * ((k : ℝ) - 1) := by
      nlinarith [hsk_le, hsqkm, hskm]
    nlinarith [hprod_le, hsqkm, hsk]
  have htel :
      (∑ k ∈ Icc 2 N, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ))) ≤ 1 := by
    clear hterm
    induction N with
    | zero => simp
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn; simp
      · by_cases hn2 : n = 1
        · subst hn2
          have hI : Icc 2 2 = {2} := by decide
          rw [hI, sum_singleton]
          simp only [show 2 - 1 = 1 by decide, Nat.cast_one, Real.sqrt_one, div_one]
          linarith [show (0 : ℝ) ≤ 1 / Real.sqrt (2 : ℝ) by positivity]
        · have hge2 : 2 ≤ n := by omega
          have hstep :
              (∑ k ∈ Icc 2 (n + 1), (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ))) =
                1 - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
            clear ih hn hn2
            induction n, hge2 using Nat.le_induction with
            | base =>
              have hI : Icc 2 3 = {2, 3} := by decide
              rw [hI, sum_pair (by decide : (2 : ℕ) ≠ 3)]
              simp only [show 2 - 1 = 1 by decide, show 3 - 1 = 2 by decide, Nat.cast_one,
                Real.sqrt_one, div_one]
              ring
            | succ m hm ihm =>
              rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1 + 1), ihm]
              simp only [Nat.add_sub_cancel]
              ring
          rw [hstep]
          linarith [show (0 : ℝ) ≤ 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) by positivity]
  calc
    (∑ k ∈ Icc 2 N, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)))
        ≤ ∑ k ∈ Icc 2 N, 8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = 8 * ∑ k ∈ Icc 2 N, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
          rw [Finset.mul_sum]
    _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left htel (by norm_num)
    _ = 8 := mul_one 8

private noncomputable def mertens (N : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private lemma log_factorial_eq_sum_primes (N : ℕ) :
    Real.log ((N.factorial : ℕ) : ℝ) =
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hne : N.factorial ≠ 0 := Nat.factorial_ne_zero N
  have hprod := Nat.prod_factorization_pow_eq_self hne
  have hsupp : N.factorial.factorization.support ⊆ (Icc 1 N).filter Nat.Prime := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.1.one_lt.le, ?_⟩, hp.1⟩
    exact (hp.1.dvd_factorial.mp hp.2.1)
  have heq : (N.factorial : ℕ) = ∏ p ∈ (Icc 1 N).filter Nat.Prime, p ^ (N.factorial.factorization p) := by
    conv_lhs => rw [← hprod, Finsupp.prod]
    exact Finset.prod_subset hsupp (f := fun p => p ^ N.factorial.factorization p) fun p _ hnot => by
      have : N.factorial.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
      rw [this, pow_zero]
  conv_lhs => rw [heq]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hp_pos : 0 < p := (mem_filter.mp hp).2.pos
    exact_mod_cast (pow_pos hp_pos _).ne'

private lemma mertens_first {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) - 9 ≤ mertens N ∧ mertens N ≤ Real.log (N : ℝ) + 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfac_eq := log_factorial_eq_sum_primes N
  constructor
  · have hupper :
        Real.log ((N.factorial : ℕ) : ℝ) ≤ (N : ℝ) * mertens N + 8 * (N : ℝ) := by
      rw [hfac_eq]
      have hterm : ∀ p ∈ (Icc 1 N).filter Nat.Prime,
          ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
            (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
              (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        intro p hp
        have hpr : p.Prime := (mem_filter.mp hp).2
        have hp2 : 2 ≤ p := hpr.two_le
        have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hpmpos : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          linarith
        have hle_nat : N.factorial.factorization p ≤ N / (p - 1) :=
          Nat.factorization_factorial_le_div_pred hpr N
        have hle_div : ((N.factorial.factorization p : ℕ) : ℝ) ≤ (N : ℝ) / ((p : ℝ) - 1) := by
          have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
            exact_mod_cast hle_nat
          have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) :=
            Nat.cast_div_le
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h2
          exact h1.trans h2
        have hsplit : (N : ℝ) / ((p : ℝ) - 1) =
            (N : ℝ) / (p : ℝ) + (N : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [hppos.ne', hpmpos.ne']
          ring
        have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
        calc
          ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
              ≤ ((N : ℝ) / ((p : ℝ) - 1)) * Real.log (p : ℝ) :=
                mul_le_mul_of_nonneg_right hle_div hlogp
          _ = (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
                (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
                rw [hsplit]; ring
      have hsub : (Icc 1 N).filter Nat.Prime ⊆ Icc 2 N := by
        intro p hp
        obtain ⟨hI, hpr⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨hpr.two_le, (mem_Icc.mp hI).2⟩
      have hsum_err :
          (∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 8 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans (sum_log_div_mul_pred_le N)
        intro k hk _
        have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
        have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
        exact div_nonneg hlogk (by nlinarith)
      calc
        ∑ p ∈ (Icc 1 N).filter Nat.Prime,
            ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
            ≤ ∑ p ∈ (Icc 1 N).filter Nat.Prime,
                ((N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
                  (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) :=
              Finset.sum_le_sum hterm
        _ = (N : ℝ) * mertens N +
              (N : ℝ) * ∑ p ∈ (Icc 1 N).filter Nat.Prime,
                Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              rfl
        _ ≤ (N : ℝ) * mertens N + (N : ℝ) * 8 := by
              linarith [mul_le_mul_of_nonneg_left hsum_err hNpos.le]
        _ = (N : ℝ) * mertens N + 8 * (N : ℝ) := by ring
    have hlow := log_factorial_lower hN
    nlinarith
  · have hlower :
        (N : ℝ) * mertens N - thetaN N ≤ Real.log ((N.factorial : ℕ) : ℝ) := by
      rw [hfac_eq]
      have hterm : ∀ p ∈ (Icc 1 N).filter Nat.Prime,
          (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) ≤
            ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
        intro p hp
        have hpr : p.Prime := (mem_filter.mp hp).2
        have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
        have hge_nat : N / p ≤ N.factorial.factorization p := by
          rw [Nat.factorization_factorial hpr (Nat.lt_add_one (Nat.log p N))]
          by_cases hpN : p ≤ N
          · have h1mem : 1 ∈ Ico 1 (Nat.log p N + 1) := by
              rw [mem_Ico]
              exact ⟨le_rfl, Nat.lt_succ_of_le (Nat.log_pos hpr.one_lt hpN)⟩
            have hle := Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
            simpa using hle
          · have : N / p = 0 := Nat.div_eq_of_lt (by omega)
            omega
        have hdiv_ge : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
          have hmod : N < (N / p + 1) * p := by
            have := Nat.mod_lt N hpr.pos
            have := Nat.div_add_mod N p
            nlinarith
          have hmodR : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hmod
          rw [sub_le_iff_le_add, div_le_iff₀ hppos]
          linarith
        have hge_R : (N : ℝ) / (p : ℝ) - 1 ≤ ((N.factorial.factorization p : ℕ) : ℝ) :=
          hdiv_ge.trans (by exact_mod_cast hge_nat)
        calc
          (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
              = ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
          _ ≤ ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) :=
                mul_le_mul_of_nonneg_right hge_R hlogp
      calc
        (N : ℝ) * mertens N - thetaN N
            = ∑ p ∈ (Icc 1 N).filter Nat.Prime,
                ((N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)) := by
              unfold mertens thetaN
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ ≤ ∑ p ∈ (Icc 1 N).filter Nat.Prime,
              ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) :=
              Finset.sum_le_sum hterm
    have hth : thetaN N ≤ 2 * (N : ℝ) := by
      have h1 := thetaN_le N
      have h2 := log_two_lt
      nlinarith
    have hup := log_factorial_upper (N := N)
    nlinarith

private noncomputable def primeBand (x : ℕ) (a b : ℝ) : Finset ℕ :=
  let L := Real.log (x : ℝ)
  (Icc 1 x).filter fun p => p.Prime ∧ a * L < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ b * L

private lemma prime_measure_le {x : ℕ} (hx : 3 ≤ x) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∑ p ∈ primeBand x a b, Real.log (p : ℝ) / (Real.log (x : ℝ) * (p : ℝ))) ≤
      (b - a) + 12 / Real.log (x : ℝ) := by
  set L := Real.log (x : ℝ)
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
  have hLpos : 0 < L := Real.log_pos hx1
  set A : ℕ := ⌊Real.exp (a * L)⌋₊
  set B : ℕ := ⌊Real.exp (b * L)⌋₊
  have hA1 : 1 ≤ A := Nat.le_floor (by simpa using Real.one_le_exp (mul_nonneg ha hLpos.le))
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hLpos.le))
  have hB1 : 1 ≤ B := hA1.trans hAB
  have hBx : B ≤ x := by
    have h1 : Real.exp (b * L) ≤ (x : ℝ) := by
      calc
        Real.exp (b * L) ≤ Real.exp (1 * L) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb hLpos.le)
        _ = (x : ℝ) := by rw [one_mul]; exact Real.exp_log hxpos
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hset : primeBand x a b =
      ((Icc 1 B).filter Nat.Prime) \ ((Icc 1 A).filter Nat.Prime) := by
    ext p
    simp only [primeBand, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp1, _⟩, hpr, hlo, hhi⟩
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp_le_exp : (p : ℝ) ≤ Real.exp (b * L) := by
        rw [← Real.exp_log hppos]
        exact Real.exp_le_exp.mpr hhi
      have hexp_lt_p : Real.exp (a * L) < (p : ℝ) := by
        rw [← Real.exp_log hppos]
        exact Real.exp_lt_exp.mpr hlo
      have hpB : p ≤ B := Nat.le_floor hp_le_exp
      have hAp : A < p := (Nat.floor_lt (Real.exp_pos _).le).mpr hexp_lt_p
      exact ⟨⟨⟨hp1, hpB⟩, hpr⟩, fun h => by omega⟩
    · rintro ⟨⟨⟨hp1, hpB⟩, hpr⟩, hnot⟩
      have hAp : A < p := by
        by_contra hle
        exact hnot ⟨⟨hp1, by omega⟩, hpr⟩
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp_le_exp : (p : ℝ) ≤ Real.exp (b * L) :=
        (Nat.cast_le.mpr hpB).trans (Nat.floor_le (Real.exp_pos _).le)
      have hexp_lt_p : Real.exp (a * L) < (p : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hAp)
      have hlo : a * L < Real.log (p : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos _) hexp_lt_p
        rwa [Real.log_exp] at this
      have hhi : Real.log (p : ℝ) ≤ b * L := by
        have := Real.log_le_log hppos hp_le_exp
        rwa [Real.log_exp] at this
      exact ⟨⟨hp1, hpB.trans hBx⟩, hpr, hlo, hhi⟩
  have hsub : (Icc 1 A).filter Nat.Prime ⊆ (Icc 1 B).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hAB⟩, hp.2⟩
  have hsum_eq :
      (∑ p ∈ primeBand x a b, Real.log (p : ℝ) / (L * (p : ℝ))) =
        (mertens B - mertens A) / L := by
    rw [hset]
    have h1 : (∑ p ∈ ((Icc 1 B).filter Nat.Prime) \ ((Icc 1 A).filter Nat.Prime),
        Real.log (p : ℝ) / (L * (p : ℝ))) =
        (∑ p ∈ ((Icc 1 B).filter Nat.Prime) \ ((Icc 1 A).filter Nat.Prime),
          Real.log (p : ℝ) / (p : ℝ)) / L := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [h1]
    congr 1
    unfold mertens
    rw [← Finset.sum_sdiff hsub]
    ring
  rw [hsum_eq]
  have hmB := (mertens_first hB1).2
  have hmA := (mertens_first hA1).1
  have hlogB : Real.log (B : ℝ) ≤ b * L := by
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
    have := Real.log_le_log hBpos (Nat.floor_le (Real.exp_pos _).le)
    rwa [Real.log_exp] at this
  have hlogA : a * L - 1 ≤ Real.log (A : ℝ) := by
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
    have h2A : Real.exp (a * L) ≤ 2 * (A : ℝ) := by
      have h1 : Real.exp (a * L) < (A : ℝ) + 1 := Nat.lt_floor_add_one _
      have hA1R : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
      linarith
    have hlog := Real.log_le_log (Real.exp_pos _) h2A
    rw [Real.log_exp, Real.log_mul (by norm_num) hApos.ne'] at hlog
    linarith [log_two_lt]
  have hnum : mertens B - mertens A ≤ (b - a) * L + 12 := by linarith
  calc
    (mertens B - mertens A) / L ≤ ((b - a) * L + 12) / L :=
      div_le_div_of_nonneg_right hnum hLpos.le
    _ = (b - a) + 12 / L := by field_simp [hLpos.ne']

private lemma sum_inv_primeBand_le {x : ℕ} (hx : 3 ≤ x) {s : ℝ}
    (hs1 : 1 / 4 < s) (hs2 : s < 1 / 2) (hL4 : 4 ≤ Real.log (x : ℝ)) :
    let L := Real.log (x : ℝ)
    (∑ p ∈ primeBand x s (1 / 2 + 1 / L), (1 : ℝ) / (p : ℝ)) ≤ 4 * ((1 / 2 - s) + 13 / L) := by
  intro L
  have hLpos : 0 < L := by linarith
  have hb1 : 1 / 2 + 1 / L ≤ 1 := by
    have : 1 / L ≤ 1 / 4 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
    linarith
  have hterm : ∀ p ∈ primeBand x s (1 / 2 + 1 / L),
      (1 : ℝ) / (p : ℝ) ≤ 4 * (Real.log (p : ℝ) / (L * (p : ℝ))) := by
    intro p hp
    obtain ⟨_, hpr, hlo, _⟩ := mem_filter.mp hp
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hlog_ge : L / 4 ≤ Real.log (p : ℝ) := by nlinarith
    have h1 : (1 : ℝ) ≤ 4 * Real.log (p : ℝ) / L := by
      rw [le_div_iff₀ hLpos]; linarith
    calc
      (1 : ℝ) / (p : ℝ) ≤ (4 * Real.log (p : ℝ) / L) / (p : ℝ) :=
        div_le_div_of_nonneg_right h1 hppos.le
      _ = 4 * (Real.log (p : ℝ) / (L * (p : ℝ))) := by ring
  have hmeas := prime_measure_le hx (by linarith : (0 : ℝ) ≤ s) (by
    have : 0 ≤ 1 / L := by positivity
    linarith) hb1
  calc
    (∑ p ∈ primeBand x s (1 / 2 + 1 / L), (1 : ℝ) / (p : ℝ))
        ≤ ∑ p ∈ primeBand x s (1 / 2 + 1 / L), 4 * (Real.log (p : ℝ) / (L * (p : ℝ))) :=
          Finset.sum_le_sum hterm
    _ = 4 * ∑ p ∈ primeBand x s (1 / 2 + 1 / L), Real.log (p : ℝ) / (L * (p : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ 4 * ((1 / 2 + 1 / L - s) + 12 / L) :=
          mul_le_mul_of_nonneg_left hmeas (by norm_num)
    _ = 4 * ((1 / 2 - s) + 13 / L) := by ring

/- Section 2: Self-Contained 2D Selberg Upper-Bound Sieve -/

private def oddSqf (z : ℕ) : Finset ℕ :=
  (Icc 1 z).filter fun d => Odd d ∧ Squarefree d

private noncomputable def gFn (d : ℕ) : ℝ :=
  (2 : ℝ) ^ d.primeFactors.card / (d : ℝ)

private noncomputable def hFn (d : ℕ) : ℝ :=
  ∏ r ∈ d.primeFactors, (2 : ℝ) / ((r : ℝ) - 2)

private noncomputable def psiFn (d : ℕ) : ℝ :=
  ∏ r ∈ d.primeFactors, ((r : ℝ) - 2) / 2

private lemma odd_prime_ge_three {d r : ℕ} (hodd : Odd d) (hr : r ∈ d.primeFactors) : 3 ≤ r := by
  have hpr := Nat.prime_of_mem_primeFactors hr
  have hdvd := Nat.dvd_of_mem_primeFactors hr
  have hne2 : r ≠ 2 := by
    rintro rfl
    rcases hodd with ⟨k, hk⟩
    rcases hdvd with ⟨m, hm⟩
    omega
  have := hpr.two_le
  omega

private lemma hFn_pos {d : ℕ} (hodd : Odd d) : 0 < hFn d := by
  unfold hFn
  refine Finset.prod_pos fun r hr => ?_
  have h3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast odd_prime_ge_three hodd hr
  exact div_pos (by norm_num) (by linarith)

private lemma psiFn_pos {d : ℕ} (hodd : Odd d) : 0 < psiFn d := by
  unfold psiFn
  refine Finset.prod_pos fun r hr => ?_
  have h3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast odd_prime_ge_three hodd hr
  exact div_pos (by linarith) (by norm_num)

private lemma gFn_pos {d : ℕ} (hd : 0 < d) : 0 < gFn d := by
  unfold gFn
  have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  positivity

private lemma hFn_mul_psiFn {d : ℕ} (hodd : Odd d) : hFn d * psiFn d = 1 := by
  unfold hFn psiFn
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun r hr => ?_
  have h3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast odd_prime_ge_three hodd hr
  field_simp [show (r : ℝ) - 2 ≠ 0 by linarith]

private lemma hFn_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    hFn (a * b) = hFn a * hFn b := by
  unfold hFn
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro r hra hrb
  have h1 := Nat.dvd_of_mem_primeFactors hra
  have h2 := Nat.dvd_of_mem_primeFactors hrb
  have hpr := Nat.prime_of_mem_primeFactors hra
  exact hpr.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2))

private lemma gFn_lcm {d₁ d₂ : ℕ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    gFn (Nat.lcm d₁ d₂) = gFn d₁ * gFn d₂ / gFn (Nat.gcd d₁ d₂) := by
  unfold gFn
  have hgcd_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_ne_zero hd₁)
  have hlcm_ne : Nat.lcm d₁ d₂ ≠ 0 := Nat.lcm_ne_zero hd₁ hd₂
  have hmul : ((Nat.gcd d₁ d₂ : ℕ) : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
      (d₁ : ℝ) * (d₂ : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
  have hunion : (Nat.lcm d₁ d₂).primeFactors = d₁.primeFactors ∪ d₂.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, mem_union]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have hmul_dvd : p ∣ d₁ * d₂ := hdvd.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      rcases hp.dvd_mul.mp hmul_dvd with h1 | h2
      · left; exact ⟨hp, h1, hd₁⟩
      · right; exact ⟨hp, h2, hd₂⟩
    · rintro (⟨hp, h1, _⟩ | ⟨hp, h2, _⟩)
      · exact ⟨hp, h1.trans (Nat.dvd_lcm_left d₁ d₂), hlcm_ne⟩
      · exact ⟨hp, h2.trans (Nat.dvd_lcm_right d₁ d₂), hlcm_ne⟩
  have hinter : (Nat.gcd d₁ d₂).primeFactors = d₁.primeFactors ∩ d₂.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, mem_inter]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp, hdvd.trans (Nat.gcd_dvd_left d₁ d₂), hd₁⟩,
        ⟨hp, hdvd.trans (Nat.gcd_dvd_right d₁ d₂), hd₂⟩⟩
    · rintro ⟨⟨hp, h1, _⟩, ⟨_, h2, _⟩⟩
      exact ⟨hp, Nat.dvd_gcd h1 h2, hgcd_pos.ne'⟩
  have hcard : (Nat.lcm d₁ d₂).primeFactors.card + (Nat.gcd d₁ d₂).primeFactors.card =
      d₁.primeFactors.card + d₂.primeFactors.card := by
    rw [hunion, hinter]
    exact Finset.card_union_add_card_inter _ _
  have hpow : (2 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card *
      (2 : ℝ) ^ (Nat.gcd d₁ d₂).primeFactors.card =
      (2 : ℝ) ^ d₁.primeFactors.card * (2 : ℝ) ^ d₂.primeFactors.card := by
    rw [← pow_add, ← pow_add, hcard]
  have hd1R : (d₁ : ℝ) ≠ 0 := by exact_mod_cast hd₁
  have hd2R : (d₂ : ℝ) ≠ 0 := by exact_mod_cast hd₂
  have hgR : ((Nat.gcd d₁ d₂ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hgcd_pos.ne'
  have hlR : ((Nat.lcm d₁ d₂ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hlcm_ne
  field_simp [hd1R, hd2R, hgR, hlR]
  linear_combination (d₁ : ℝ) * (d₂ : ℝ) * hpow -
    (2 : ℝ) ^ d₁.primeFactors.card * (2 : ℝ) ^ d₂.primeFactors.card * hmul

private lemma sqf_divisors_eq_powerset_prod {d : ℕ} (hsq : Squarefree d) :
    d.divisors = d.primeFactors.powerset.image (fun s => ∏ r ∈ s, r) := by
  have hd0 : d ≠ 0 := hsq.ne_zero
  ext e
  simp only [Nat.mem_divisors, mem_image, mem_powerset]
  constructor
  · rintro ⟨hed, _⟩
    have hesq : Squarefree e := hsq.squarefree_of_dvd hed
    refine ⟨e.primeFactors, Nat.primeFactors_mono hed hd0, ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hesq
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, hd0⟩
    have hprod_d : ∏ r ∈ d.primeFactors, r = d := Nat.prod_primeFactors_of_squarefree hsq
    rw [← hprod_d]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hs

private lemma primeFactors_prod_of_primes {s : Finset ℕ} (hs : ∀ r ∈ s, r.Prime) :
    (∏ r ∈ s, r).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : a.Prime := hs a (mem_insert_self a t)
    have ht : ∀ r ∈ t, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have ht_ne : (∏ r ∈ t, r) ≠ 0 := (Finset.prod_pos fun r hr => (ht r hr).pos).ne'
    rw [Finset.prod_insert hat, Nat.primeFactors_mul ha.ne_zero ht_ne, ha.primeFactors, ih ht]
    ext x
    simp [Finset.mem_insert]

private lemma sum_divisors_prod_eq_prod_one_add {d : ℕ} (hsq : Squarefree d) (f : ℕ → ℝ) :
    (∑ e ∈ d.divisors, ∏ r ∈ e.primeFactors, f r) = ∏ r ∈ d.primeFactors, (1 + f r) := by
  rw [sqf_divisors_eq_powerset_prod hsq, Finset.sum_image]
  · rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hpr : ∀ r ∈ s, r.Prime := fun r hr =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hr)
    rw [primeFactors_prod_of_primes hpr]
  · intro s₁ hs₁ s₂ hs₂ heq
    have hp1 : ∀ r ∈ s₁, r.Prime := fun r hr =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hs₁ hr)
    have hp2 : ∀ r ∈ s₂, r.Prime := fun r hr =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hs₂ hr)
    have h := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_of_primes hp1, primeFactors_prod_of_primes hp2] at h

private lemma one_div_gFn_eq_sum_psi {d : ℕ} (hsq : Squarefree d) :
    (gFn d)⁻¹ = ∑ e ∈ d.divisors, psiFn e := by
  unfold psiFn
  rw [sum_divisors_prod_eq_prod_one_add hsq (fun r => ((r : ℝ) - 2) / 2)]
  have hprod_d : (d : ℝ) = ∏ r ∈ d.primeFactors, (r : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_of_squarefree hsq).symm
  unfold gFn
  rw [inv_div, hprod_d, ← Finset.prod_const, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  ring

private lemma hFn_div_gFn_eq_sum_hFn {d : ℕ} (hodd : Odd d) (hsq : Squarefree d) :
    hFn d / gFn d = ∑ a ∈ d.divisors, hFn a := by
  unfold hFn
  rw [sum_divisors_prod_eq_prod_one_add hsq (fun r => (2 : ℝ) / ((r : ℝ) - 2))]
  have hprod_d : (d : ℝ) = ∏ r ∈ d.primeFactors, (r : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_of_squarefree hsq).symm
  unfold gFn
  rw [div_div_eq_mul_div, mul_comm, hprod_d, ← Finset.prod_const,
    ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun r hr => ?_
  have h3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast odd_prime_ge_three hodd hr
  field_simp [show (r : ℝ) - 2 ≠ 0 by linarith]
  ring

private noncomputable def Gval (z : ℕ) : ℝ :=
  ∑ e ∈ oddSqf z, hFn e

private lemma one_le_Gval {z : ℕ} (hz : 1 ≤ z) : 1 ≤ Gval z := by
  have h1 : 1 ∈ oddSqf z := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hz⟩, odd_one, squarefree_one⟩
  have hle := Finset.single_le_sum (f := hFn)
    (fun d hd => (hFn_pos (mem_filter.mp hd).2.1).le) h1
  have h1eq : hFn 1 = 1 := by simp [hFn]
  unfold Gval
  linarith

private noncomputable def selLam (z d : ℕ) : ℝ :=
  (μ d : ℝ) / (gFn d * Gval z) * ∑ m ∈ (oddSqf z).filter (d ∣ ·), hFn m

private lemma selLam_one {z : ℕ} (hz : 1 ≤ z) : selLam z 1 = 1 := by
  unfold selLam
  have hGpos : 0 < Gval z := by linarith [one_le_Gval hz]
  have hfilt : (oddSqf z).filter (1 ∣ ·) = oddSqf z := by
    ext m; simp
  rw [hfilt, moebius_apply_one]
  simp only [Int.cast_one, gFn, Nat.primeFactors_one, card_empty, pow_zero, Nat.cast_one, div_one,
    one_mul]
  change (1 / Gval z) * Gval z = 1
  field_simp [hGpos.ne']

private lemma abs_selLam_le_one {z d : ℕ} (hz : 1 ≤ z) (hd : d ∈ oddSqf z) :
    |selLam z d| ≤ 1 := by
  obtain ⟨hdI, hodd, hsq⟩ := mem_filter.mp hd
  have hdpos : 0 < d := (mem_Icc.mp hdI).1
  have hGpos : 0 < Gval z := by linarith [one_le_Gval hz]
  have hgpos : 0 < gFn d := gFn_pos hdpos
  have hμ : |(μ d : ℝ)| ≤ 1 := by
    rw [moebius_apply_of_squarefree hsq]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  have hsum_nn : 0 ≤ ∑ m ∈ (oddSqf z).filter (d ∣ ·), hFn m :=
    Finset.sum_nonneg fun m hm => (hFn_pos (mem_filter.mp (mem_filter.mp hm).1).2.1).le
  -- Rewrite m = d * k
  let Kset := (oddSqf (z / d)).filter fun k => k.Coprime d
  have hbij : (∑ m ∈ (oddSqf z).filter (d ∣ ·), hFn m) = hFn d * ∑ k ∈ Kset, hFn k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmO, hdvd⟩ := mem_filter.mp hm
      obtain ⟨hmI, hmodd, hmsq⟩ := mem_filter.mp hmO
      have hkm : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      have hk1 : 1 ≤ m / d := by
        have hm1 := (mem_Icc.mp hmI).1
        have hne0 : m / d ≠ 0 := by intro h0; rw [h0, mul_zero] at hkm; omega
        exact Nat.pos_of_ne_zero hne0
      have hkz : m / d ≤ z / d := Nat.div_le_div_right (mem_Icc.mp hmI).2
      have hkodd : Odd (m / d) := (Nat.odd_mul.mp (hkm.symm ▸ hmodd)).2
      have hksq : Squarefree (m / d) := hmsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdvd)
      have hkcop : (m / d).Coprime d := by
        rw [← hkm] at hmsq
        exact (Nat.squarefree_mul_iff.mp hmsq).1.symm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hk1, hkz⟩, hkodd, hksq⟩, hkcop⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := Nat.mul_div_cancel' (mem_filter.mp hm₁).2
      have h2 := Nat.mul_div_cancel' (mem_filter.mp hm₂).2
      rw [← h1, ← h2, heq]
    · intro k hk
      obtain ⟨hkO, hkcop⟩ := mem_filter.mp hk
      obtain ⟨hkI, hkodd, hksq⟩ := mem_filter.mp hkO
      have hk1 : 1 ≤ k := (mem_Icc.mp hkI).1
      have hkz : k ≤ z / d := (mem_Icc.mp hkI).2
      have hdk_le : d * k ≤ z := (Nat.mul_le_mul_left d hkz).trans (Nat.mul_div_le z d)
      have hdksq : Squarefree (d * k) := Nat.squarefree_mul_iff.mpr ⟨hkcop.symm, hsq, hksq⟩
      refine ⟨d * k, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, hdk_le⟩,
        hodd.mul hkodd, hdksq⟩, dvd_mul_right d k⟩, Nat.mul_div_cancel_left k hdpos⟩
    · intro m hm
      obtain ⟨hmO, hdvd⟩ := mem_filter.mp hm
      obtain ⟨hmI, _, hmsq⟩ := mem_filter.mp hmO
      have hkm : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      have hk0 : m / d ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hkm; have := (mem_Icc.mp hmI).1; omega
      have hcop : d.Coprime (m / d) := (Nat.squarefree_mul_iff.mp (hkm.symm ▸ hmsq)).1
      conv_lhs => rw [← hkm]
      exact hFn_mul_coprime hdpos.ne' hk0 hcop
  have hprod_le : (hFn d / gFn d) * ∑ k ∈ Kset, hFn k ≤ Gval z := by
    rw [hFn_div_gFn_eq_sum_hFn hodd hsq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hinj : Set.InjOn (fun ak : ℕ × ℕ => ak.1 * ak.2)
        ((d.divisors ×ˢ Kset : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, k₁⟩ h₁ ⟨a₂, k₂⟩ h₂ heq
      obtain ⟨ha₁, hk₁⟩ := mem_product.mp (Finset.mem_coe.mp h₁)
      obtain ⟨ha₂, hk₂⟩ := mem_product.mp (Finset.mem_coe.mp h₂)
      have ha₁d : a₁ ∣ d := (Nat.mem_divisors.mp ha₁).1
      have ha₂d : a₂ ∣ d := (Nat.mem_divisors.mp ha₂).1
      have hcop1 : k₁.Coprime a₂ := (mem_filter.mp hk₁).2.coprime_dvd_right ha₂d
      have hcop2 : k₂.Coprime a₁ := (mem_filter.mp hk₂).2.coprime_dvd_right ha₁d
      dsimp only at heq
      have ha1_dvd_a2 : a₁ ∣ a₂ := by
        have : a₁ ∣ a₂ * k₂ := heq ▸ dvd_mul_right a₁ k₁
        exact hcop2.symm.dvd_of_dvd_mul_right this
      have ha2_dvd_a1 : a₂ ∣ a₁ := by
        have : a₂ ∣ a₁ * k₁ := heq.symm ▸ dvd_mul_right a₂ k₂
        exact hcop1.symm.dvd_of_dvd_mul_right this
      have haeq : a₁ = a₂ := Nat.dvd_antisymm ha1_dvd_a2 ha2_dvd_a1
      subst haeq
      have ha_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos ha₁d hdpos
      have hkeq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left ha_pos heq
      exact Prod.ext rfl hkeq
    have hsub : (d.divisors ×ˢ Kset).image (fun ak : ℕ × ℕ => ak.1 * ak.2) ⊆ oddSqf z := by
      intro n hn
      rcases mem_image.mp hn with ⟨⟨a, k⟩, hak, rfl⟩
      obtain ⟨ha, hk⟩ := mem_product.mp hak
      have had : a ∣ d := (Nat.mem_divisors.mp ha).1
      obtain ⟨hkO, hkcop⟩ := mem_filter.mp hk
      obtain ⟨hkI, hkodd, hksq⟩ := mem_filter.mp hkO
      have hapos : 0 < a := Nat.pos_of_dvd_of_pos had hdpos
      have hale : a ≤ d := Nat.le_of_dvd hdpos had
      have hk1 : 1 ≤ k := (mem_Icc.mp hkI).1
      have hkz : k ≤ z / d := (mem_Icc.mp hkI).2
      have hak_le : a * k ≤ z :=
        (Nat.mul_le_mul_right k hale).trans ((Nat.mul_le_mul_left d hkz).trans (Nat.mul_div_le z d))
      have haodd : Odd a := hodd.of_dvd_nat had
      have hasq : Squarefree a := hsq.squarefree_of_dvd had
      have hacop : a.Coprime k := (hkcop.coprime_dvd_right had).symm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, hak_le⟩, haodd.mul hkodd,
        Nat.squarefree_mul_iff.mpr ⟨hacop, hasq, hksq⟩⟩
    have hcongr : (∑ ak ∈ d.divisors ×ˢ Kset, hFn ak.1 * hFn ak.2) =
        ∑ n ∈ (d.divisors ×ˢ Kset).image (fun ak : ℕ × ℕ => ak.1 * ak.2), hFn n := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun ak hak => ?_
      obtain ⟨ha, hk⟩ := mem_product.mp hak
      have had : ak.1 ∣ d := (Nat.mem_divisors.mp ha).1
      obtain ⟨hkO, hkcop⟩ := mem_filter.mp hk
      have ha0 : ak.1 ≠ 0 := (Nat.pos_of_dvd_of_pos had hdpos).ne'
      have hk0 : ak.2 ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hkO).1).1; omega
      exact (hFn_mul_coprime ha0 hk0 (hkcop.coprime_dvd_right had).symm).symm
    rw [hcongr]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
      (hFn_pos (mem_filter.mp hn).2.1).le
  unfold selLam
  rw [abs_mul, abs_div, abs_of_pos (mul_pos hgpos hGpos), abs_of_nonneg hsum_nn, hbij]
  have h1 : |(μ d : ℝ)| / (gFn d * Gval z) * (hFn d * ∑ k ∈ Kset, hFn k) ≤
      1 / (gFn d * Gval z) * (hFn d * ∑ k ∈ Kset, hFn k) := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμ (by positivity)) ?_
    exact mul_nonneg (hFn_pos hodd).le (Finset.sum_nonneg fun k hk =>
      (hFn_pos (mem_filter.mp (mem_filter.mp hk).1).2.1).le)
  have h2 : 1 / (gFn d * Gval z) * (hFn d * ∑ k ∈ Kset, hFn k) =
      ((hFn d / gFn d) * ∑ k ∈ Kset, hFn k) / Gval z := by ring
  rw [h2] at h1
  exact h1.trans ((div_le_one hGpos).mpr hprod_le)

private lemma moebius_interval_sum {z e m : ℕ} (he : e ∈ oddSqf z) (hm : m ∈ oddSqf z) (hem : e ∣ m) :
    (∑ d ∈ (oddSqf z).filter (fun d => e ∣ d ∧ d ∣ m), (μ d : ℝ)) =
      if m = e then (μ e : ℝ) else 0 := by
  obtain ⟨hmI, hmodd, hmsq⟩ := mem_filter.mp hm
  have hm0 : m ≠ 0 := by have := (mem_Icc.mp hmI).1; omega
  have he0 : e ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp he).1).1; omega
  have hmem_iff : (oddSqf z).filter (fun d => e ∣ d ∧ d ∣ m) =
      (m / e).divisors.image (fun k => e * k) := by
    ext d
    simp only [mem_filter, oddSqf, mem_Icc, mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hed, hdm⟩
      refine ⟨d / e, ⟨?_, ?_⟩, Nat.mul_div_cancel' hed⟩
      · rcases hed with ⟨s, rfl⟩
        rcases hdm with ⟨t, rfl⟩
        refine ⟨t, ?_⟩
        rw [mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero he0),
          Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero he0)]
      · intro h0
        have := Nat.mul_div_cancel' hem
        rw [h0, mul_zero] at this
        exact hm0 this.symm
    · rintro ⟨k, ⟨hkd, hk0⟩, rfl⟩
      have hdm : e * k ∣ m := by
        have h1 := Nat.mul_dvd_mul_left e hkd
        rwa [Nat.mul_div_cancel' hem] at h1
      have hpos : 0 < e * k := Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm0)
      have hle : e * k ≤ z := (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm).trans (mem_Icc.mp hmI).2
      exact ⟨⟨⟨hpos, hle⟩, hmodd.of_dvd_nat hdm, hmsq.squarefree_of_dvd hdm⟩,
        dvd_mul_right e k, hdm⟩
  rw [hmem_iff, Finset.sum_image (fun k₁ _ k₂ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero he0) h)]
  have hcongr : (∑ k ∈ (m / e).divisors, (μ (e * k) : ℝ)) =
      (μ e : ℝ) * ∑ k ∈ (m / e).divisors, (μ k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ∣ m / e := (Nat.mem_divisors.mp hk).1
    have hkm : e * k ∣ m := by
      have h1 := Nat.mul_dvd_mul_left e hkd
      rwa [Nat.mul_div_cancel' hem] at h1
    have hcop : e.Coprime k := (Nat.squarefree_mul_iff.mp (hmsq.squarefree_of_dvd hkm)).1
    rw [isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul]
  rw [hcongr]
  have hsum_mu : (∑ k ∈ (m / e).divisors, (μ k : ℝ)) = if m / e = 1 then 1 else 0 := by
    have h1 := ArithmeticFunction.moebius_mul_coe_zeta
    have h2 := congrArg (fun f : ArithmeticFunction ℤ => f (m / e)) h1
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h2
    have h3 : (∑ k ∈ (m / e).divisors, μ k) = if m / e = 1 then 1 else 0 := by
      rw [← h2]
      rw [Nat.sum_divisorsAntidiagonal (f := fun x y => μ x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : m / e / k ≠ 0 := by
        have hpos : 0 < m / e := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hem)
          (Nat.pos_of_ne_zero he0)
        exact (Nat.div_pos (Nat.le_of_dvd hpos (Nat.mem_divisors.mp hk).1)
          (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hk).1 hpos)).ne'
      simp [ArithmeticFunction.natCoe_apply, hne]
    exact_mod_cast h3
  rw [hsum_mu]
  have hiff : m / e = 1 ↔ m = e := by
    constructor
    · intro h1; have := Nat.mul_div_cancel' hem; rw [h1, mul_one] at this; exact this.symm
    · rintro rfl; exact Nat.div_self (Nat.pos_of_ne_zero he0)
  by_cases hme : m = e
  · rw [if_pos (hiff.mpr hme), if_pos hme, mul_one]
  · rw [if_neg (fun h => hme (hiff.mp h)), if_neg hme, mul_zero]

private lemma selberg_inner_identity {z e : ℕ} (hz : 1 ≤ z) (he : e ∈ oddSqf z) :
    (∑ d ∈ (oddSqf z).filter (e ∣ ·), selLam z d * gFn d) = (μ e : ℝ) * hFn e / Gval z := by
  have hGpos : 0 < Gval z := by linarith [one_le_Gval hz]
  have h1 : (∑ d ∈ (oddSqf z).filter (e ∣ ·), selLam z d * gFn d) =
      (∑ d ∈ (oddSqf z).filter (e ∣ ·),
        (μ d : ℝ) * ∑ m ∈ (oddSqf z).filter (d ∣ ·), hFn m) / Gval z := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdpos : 0 < d := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    have hgne : gFn d ≠ 0 := (gFn_pos hdpos).ne'
    unfold selLam
    field_simp [hgne, hGpos.ne']
  rw [h1]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  have hpush :
      (∑ d ∈ oddSqf z, if e ∣ d then ∑ m ∈ oddSqf z, if d ∣ m then (μ d : ℝ) * hFn m else 0 else 0) =
      ∑ d ∈ oddSqf z, ∑ m ∈ oddSqf z,
        if e ∣ d then (if d ∣ m then (μ d : ℝ) * hFn m else 0) else 0 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hed : e ∣ d <;> simp [hed]
  rw [hpush, Finset.sum_comm]
  have hswap : (∑ m ∈ oddSqf z, ∑ d ∈ oddSqf z,
      if e ∣ d then (if d ∣ m then (μ d : ℝ) * hFn m else 0) else 0) =
      ∑ m ∈ oddSqf z,
        (if e ∣ m then (∑ d ∈ (oddSqf z).filter (fun d => e ∣ d ∧ d ∣ m), (μ d : ℝ)) * hFn m else 0) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hem : e ∣ m
    · rw [if_pos hem, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hed : e ∣ d <;> by_cases hdm : d ∣ m <;> simp [hed, hdm]
    · rw [if_neg hem]
      refine Finset.sum_eq_zero fun d _ => ?_
      by_cases hed : e ∣ d
      · have hndm : ¬ d ∣ m := fun hdm => hem (hed.trans hdm)
        simp [hed, hndm]
      · simp [hed]
  rw [hswap]
  have hcollapse : (∑ m ∈ oddSqf z,
      if e ∣ m then (∑ d ∈ (oddSqf z).filter (fun d => e ∣ d ∧ d ∣ m), (μ d : ℝ)) * hFn m else 0) =
      ∑ m ∈ oddSqf z, if m = e then (μ e : ℝ) * hFn e else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    by_cases hem : e ∣ m
    · rw [if_pos hem, moebius_interval_sum he hm hem]
      split_ifs with hme
      · subst hme; rfl
      · ring
    · have hne : m ≠ e := fun h => hem (h ▸ dvd_rfl)
      rw [if_neg hem, if_neg hne]
  rw [hcollapse, Finset.sum_ite_eq' (oddSqf z) e, if_pos he]

private lemma selberg_quad_eq {z : ℕ} (hz : 1 ≤ z) :
    (∑ d₁ ∈ oddSqf z, ∑ d₂ ∈ oddSqf z,
      selLam z d₁ * selLam z d₂ * gFn (Nat.lcm d₁ d₂)) = (Gval z)⁻¹ := by
  have hGpos : 0 < Gval z := by linarith [one_le_Gval hz]
  have hstep1 :
      (∑ d₁ ∈ oddSqf z, ∑ d₂ ∈ oddSqf z,
        selLam z d₁ * selLam z d₂ * gFn (Nat.lcm d₁ d₂)) =
      ∑ d₁ ∈ oddSqf z, ∑ d₂ ∈ oddSqf z,
        ∑ e ∈ oddSqf z,
          if e ∣ d₁ ∧ e ∣ d₂ then psiFn e * (selLam z d₁ * gFn d₁) * (selLam z d₂ * gFn d₂) else 0 := by
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    obtain ⟨hI₁, hodd₁, hsq₁⟩ := mem_filter.mp hd₁
    obtain ⟨hI₂, _, _⟩ := mem_filter.mp hd₂
    have hd1_pos : 0 < d₁ := (mem_Icc.mp hI₁).1
    have hd2_pos : 0 < d₂ := (mem_Icc.mp hI₂).1
    rw [gFn_lcm hd1_pos.ne' hd2_pos.ne']
    have hgcd_sq : Squarefree (Nat.gcd d₁ d₂) := hsq₁.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
    have hdiv_eq : (Nat.gcd d₁ d₂).divisors = (oddSqf z).filter (fun e => e ∣ d₁ ∧ e ∣ d₂) := by
      ext e
      simp only [Nat.mem_divisors, mem_filter, oddSqf, mem_Icc]
      constructor
      · rintro ⟨he, _⟩
        have he1 : e ∣ d₁ := he.trans (Nat.gcd_dvd_left d₁ d₂)
        have he2 : e ∣ d₂ := he.trans (Nat.gcd_dvd_right d₁ d₂)
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos he1 hd1_pos,
          (Nat.le_of_dvd hd1_pos he1).trans (mem_Icc.mp hI₁).2⟩,
          hodd₁.of_dvd_nat he1, hsq₁.squarefree_of_dvd he1⟩, he1, he2⟩
      · rintro ⟨_, he1, he2⟩
        exact ⟨Nat.dvd_gcd he1 he2, (Nat.gcd_pos_of_pos_left d₂ hd1_pos).ne'⟩
    rw [div_eq_mul_inv, one_div_gFn_eq_sum_psi hgcd_sq, hdiv_eq, Finset.sum_filter,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [hstep1]
  -- Pull e to the outside
  have hswap :
      (∑ d₁ ∈ oddSqf z, ∑ d₂ ∈ oddSqf z, ∑ e ∈ oddSqf z,
        if e ∣ d₁ ∧ e ∣ d₂ then psiFn e * (selLam z d₁ * gFn d₁) * (selLam z d₂ * gFn d₂) else 0) =
      ∑ e ∈ oddSqf z,
        psiFn e * (∑ d ∈ (oddSqf z).filter (e ∣ ·), selLam z d * gFn d) ^ 2 := by
    have h1 : ∀ d₁,
        (∑ d₂ ∈ oddSqf z, ∑ e ∈ oddSqf z,
          if e ∣ d₁ ∧ e ∣ d₂ then psiFn e * (selLam z d₁ * gFn d₁) * (selLam z d₂ * gFn d₂) else 0) =
        ∑ e ∈ oddSqf z, ∑ d₂ ∈ oddSqf z,
          if e ∣ d₁ ∧ e ∣ d₂ then psiFn e * (selLam z d₁ * gFn d₁) * (selLam z d₂ * gFn d₂) else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    by_cases he1 : e ∣ d₁
    · simp only [he1, true_and, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases he2 : e ∣ d₂
      · simp [he2]; ring
      · simp [he2]
    · simp only [he1, false_and, ↓reduceIte, sum_const_zero]
  rw [hswap]
  have hterm : ∀ e ∈ oddSqf z,
      psiFn e * (∑ d ∈ (oddSqf z).filter (e ∣ ·), selLam z d * gFn d) ^ 2 =
        hFn e / (Gval z) ^ 2 := by
    intro e he
    obtain ⟨_, hodd, hsq⟩ := mem_filter.mp he
    rw [selberg_inner_identity hz he]
    have hμsq : (μ e : ℝ) ^ 2 = 1 := by
      rw [moebius_apply_of_squarefree hsq]
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hmul := hFn_mul_psiFn hodd
    have hrearr : psiFn e * ((μ e : ℝ) * hFn e / Gval z) ^ 2 =
        (μ e : ℝ) ^ 2 * (hFn e * psiFn e) * hFn e / (Gval z) ^ 2 := by ring
    rw [hrearr, hμsq, hmul, one_mul, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hpull : (∑ e ∈ oddSqf z, hFn e / (Gval z) ^ 2) = Gval z / (Gval z) ^ 2 := by
    unfold Gval
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [div_eq_mul_inv]
  rw [hpull]
  field_simp [hGpos.ne']

/- CRT Root Counting for `u * (p * u + c) ≡ 0 (mod D)` -/

private def quadRoots (D p : ℕ) (c : ℤ) : Finset ℕ :=
  (range D).filter fun u => (D : ℤ) ∣ (u : ℤ) * ((p : ℤ) * (u : ℤ) + c)

private lemma prime_dvd_mul_int {r : ℕ} {a b : ℤ} (hr : r.Prime)
    (h : (r : ℤ) ∣ a * b) : (r : ℤ) ∣ a ∨ (r : ℤ) ∣ b := by
  have h1 : r ∣ (a * b).natAbs := Int.natCast_dvd.mp h
  rw [Int.natAbs_mul] at h1
  exact (hr.dvd_mul.mp h1).imp Int.natCast_dvd.mpr Int.natCast_dvd.mpr

private lemma card_quadRoots_prime {r p : ℕ} {c : ℤ}
    (hr : r.Prime) (hodd : 3 ≤ r) (hcop : r.Coprime p) (hc : c = 2 ∨ c = -2) :
    (quadRoots r p c).card = 2 := by
  have hndvd_p : ¬ (r : ℤ) ∣ (p : ℤ) := by
    intro hd
    exact hr.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Int.ofNat_dvd.mp hd)))
  have hndvd_c : ¬ (r : ℤ) ∣ c := by
    intro hd
    rcases hc with rfl | rfl
    · have := Int.le_of_dvd (by norm_num) hd; omega
    · have : (r : ℤ) ∣ (2 : ℤ) := by simpa using dvd_neg.mp hd
      have := Int.le_of_dvd (by norm_num) this; omega
  -- Bezout inverse of p mod r: 1 = r * a + p * b
  have hbez : (1 : ℤ) = (r : ℤ) * Nat.gcdA r p + (p : ℤ) * Nat.gcdB r p := by
    have := Nat.gcd_eq_gcd_ab r p
    rw [hcop.gcd_eq_one, Nat.cast_one] at this
    exact this
  let wZ : ℤ := (-c * Nat.gcdB r p) % (r : ℤ)
  have hwZ_nn : 0 ≤ wZ := Int.emod_nonneg _ (by omega : (r : ℤ) ≠ 0)
  have hwZ_lt : wZ < (r : ℤ) := Int.emod_lt_of_pos _ (by omega : (0 : ℤ) < (r : ℤ))
  let w : ℕ := wZ.toNat
  have hw_cast : (w : ℤ) = wZ := Int.toNat_of_nonneg hwZ_nn
  have hw_lt : w < r := by omega
  have hw_lin : (r : ℤ) ∣ (p : ℤ) * (w : ℤ) + c := by
    have hmod : (r : ℤ) ∣ wZ - (-c * Nat.gcdB r p) := by
      have := Int.emod_add_mul_ediv (-c * Nat.gcdB r p) (r : ℤ)
      refine ⟨-(((-c * Nat.gcdB r p) / (r : ℤ))), ?_⟩
      linarith
    have h1 : (p : ℤ) * (w : ℤ) + c =
        (p : ℤ) * (wZ - (-c * Nat.gcdB r p)) + (r : ℤ) * (c * Nat.gcdA r p) := by
      rw [hw_cast]
      linear_combination c * hbez
    rw [h1]
    exact dvd_add (dvd_mul_of_dvd_right hmod _) (dvd_mul_right _ _)
  have hw_ne0 : w ≠ 0 := by
    intro hw0
    rw [hw0, Nat.cast_zero, mul_zero, zero_add] at hw_lin
    exact hndvd_c hw_lin
  have hset : quadRoots r p c = {0, w} := by
    ext u
    simp only [quadRoots, mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hur, hdvd⟩
      rcases prime_dvd_mul_int hr hdvd with hu0 | hlin
      · left; exact Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp hu0) hur
      · right
        have hdiff : (r : ℤ) ∣ (p : ℤ) * ((u : ℤ) - (w : ℤ)) := by
          have : (p : ℤ) * ((u : ℤ) - (w : ℤ)) = ((p : ℤ) * (u : ℤ) + c) - ((p : ℤ) * (w : ℤ) + c) := by
            ring
          rw [this]
          exact dvd_sub hlin hw_lin
        have huw : (r : ℤ) ∣ (u : ℤ) - (w : ℤ) := (prime_dvd_mul_int hr hdiff).resolve_left hndvd_p
        rcases huw with ⟨k, hk⟩
        have hk0 : k = 0 := by
          by_contra hkne
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have : (r : ℤ) * k ≤ -(r : ℤ) := by nlinarith
            omega
          · have : (r : ℤ) ≤ (r : ℤ) * k := by nlinarith
            omega
        rw [hk0, mul_zero] at hk
        omega
    · rintro (rfl | rfl)
      · exact ⟨hr.pos, by simp⟩
      · exact ⟨hw_lt, dvd_mul_of_dvd_right hw_lin _⟩
  rw [hset, Finset.card_pair hw_ne0.symm]

private lemma card_quadRoots_mul {A B p : ℕ} {c : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hcop : A.Coprime B) :
    (quadRoots (A * B) p c).card = (quadRoots A p c).card * (quadRoots B p c).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun u _ => (u % A, u % B)) ?_ ?_ ?_
  · intro u hu
    obtain ⟨_, hdvd⟩ := mem_filter.mp hu
    have hA_dvd : (A : ℤ) ∣ (u : ℤ) * ((p : ℤ) * (u : ℤ) + c) :=
      (by exact_mod_cast dvd_mul_right A B : (A : ℤ) ∣ ((A * B : ℕ) : ℤ)).trans hdvd
    have hB_dvd : (B : ℤ) ∣ (u : ℤ) * ((p : ℤ) * (u : ℤ) + c) :=
      (by exact_mod_cast dvd_mul_left B A : (B : ℤ) ∣ ((A * B : ℕ) : ℤ)).trans hdvd
    have hmodA : (A : ℤ) ∣ ((u % A : ℕ) : ℤ) * ((p : ℤ) * ((u % A : ℕ) : ℤ) + c) := by
      have heq : (u : ℤ) = (A : ℤ) * ((u / A : ℕ) : ℤ) + ((u % A : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod u A).symm
      rw [heq] at hA_dvd
      have hdiff : ((A : ℤ) * ((u / A : ℕ) : ℤ) + ((u % A : ℕ) : ℤ)) *
            ((p : ℤ) * ((A : ℤ) * ((u / A : ℕ) : ℤ) + ((u % A : ℕ) : ℤ)) + c) -
          ((u % A : ℕ) : ℤ) * ((p : ℤ) * ((u % A : ℕ) : ℤ) + c) =
          (A : ℤ) * (((u / A : ℕ) : ℤ) * ((p : ℤ) * ((A : ℤ) * ((u / A : ℕ) : ℤ) +
            2 * ((u % A : ℕ) : ℤ)) + c)) := by ring
      have hdiv_diff : (A : ℤ) ∣
          ((A : ℤ) * ((u / A : ℕ) : ℤ) + ((u % A : ℕ) : ℤ)) *
            ((p : ℤ) * ((A : ℤ) * ((u / A : ℕ) : ℤ) + ((u % A : ℕ) : ℤ)) + c) -
          ((u % A : ℕ) : ℤ) * ((p : ℤ) * ((u % A : ℕ) : ℤ) + c) := ⟨_, hdiff⟩
      simpa using dvd_sub hA_dvd hdiv_diff
    have hmodB : (B : ℤ) ∣ ((u % B : ℕ) : ℤ) * ((p : ℤ) * ((u % B : ℕ) : ℤ) + c) := by
      have heq : (u : ℤ) = (B : ℤ) * ((u / B : ℕ) : ℤ) + ((u % B : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod u B).symm
      rw [heq] at hB_dvd
      have hdiff : ((B : ℤ) * ((u / B : ℕ) : ℤ) + ((u % B : ℕ) : ℤ)) *
            ((p : ℤ) * ((B : ℤ) * ((u / B : ℕ) : ℤ) + ((u % B : ℕ) : ℤ)) + c) -
          ((u % B : ℕ) : ℤ) * ((p : ℤ) * ((u % B : ℕ) : ℤ) + c) =
          (B : ℤ) * (((u / B : ℕ) : ℤ) * ((p : ℤ) * ((B : ℤ) * ((u / B : ℕ) : ℤ) +
            2 * ((u % B : ℕ) : ℤ)) + c)) := by ring
      have hdiv_diff : (B : ℤ) ∣
          ((B : ℤ) * ((u / B : ℕ) : ℤ) + ((u % B : ℕ) : ℤ)) *
            ((p : ℤ) * ((B : ℤ) * ((u / B : ℕ) : ℤ) + ((u % B : ℕ) : ℤ)) + c) -
          ((u % B : ℕ) : ℤ) * ((p : ℤ) * ((u % B : ℕ) : ℤ) + c) := ⟨_, hdiff⟩
      simpa using dvd_sub hB_dvd hdiv_diff
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt u hA), hmodA⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt u hB), hmodB⟩⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    have hmod : u₁ ≡ u₂ [MOD A * B] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    have hlt1 : u₁ < A * B := mem_range.mp (mem_filter.mp hu₁).1
    have hlt2 : u₂ < A * B := mem_range.mp (mem_filter.mp hu₂).1
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact hmod
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨haR, haD⟩ := mem_filter.mp ha
    obtain ⟨hbR, hbD⟩ := mem_filter.mp hb
    let cr := Nat.chineseRemainder hcop a b
    let u := cr.val % (A * B)
    have huA : u % A = a := by
      have h1 : u ≡ cr.val [MOD A] :=
        Nat.ModEq.of_mul_right B (Nat.mod_modEq cr.val (A * B))
      have h2 : u ≡ a [MOD A] := h1.trans cr.property.1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp haR)] at h2
    have huB : u % B = b := by
      have h1 : u ≡ cr.val [MOD B] :=
        Nat.ModEq.of_mul_left A (Nat.mod_modEq cr.val (A * B))
      have h2 : u ≡ b [MOD B] := h1.trans cr.property.2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hbR)] at h2
    have hdivA : (A : ℤ) ∣ (u : ℤ) * ((p : ℤ) * (u : ℤ) + c) := by
      have heq : (u : ℤ) = (A : ℤ) * ((u / A : ℕ) : ℤ) + (a : ℤ) := by
        have := (Nat.div_add_mod u A).symm
        rw [huA] at this
        exact_mod_cast this
      rw [heq]
      have hdiff : ((A : ℤ) * ((u / A : ℕ) : ℤ) + (a : ℤ)) *
            ((p : ℤ) * ((A : ℤ) * ((u / A : ℕ) : ℤ) + (a : ℤ)) + c) =
          (a : ℤ) * ((p : ℤ) * (a : ℤ) + c) +
          (A : ℤ) * (((u / A : ℕ) : ℤ) * ((p : ℤ) * ((A : ℤ) * ((u / A : ℕ) : ℤ) +
            2 * (a : ℤ)) + c)) := by ring
      rw [hdiff]
      exact dvd_add haD (dvd_mul_right _ _)
    have hdivB : (B : ℤ) ∣ (u : ℤ) * ((p : ℤ) * (u : ℤ) + c) := by
      have heq : (u : ℤ) = (B : ℤ) * ((u / B : ℕ) : ℤ) + (b : ℤ) := by
        have := (Nat.div_add_mod u B).symm
        rw [huB] at this
        exact_mod_cast this
      rw [heq]
      have hdiff : ((B : ℤ) * ((u / B : ℕ) : ℤ) + (b : ℤ)) *
            ((p : ℤ) * ((B : ℤ) * ((u / B : ℕ) : ℤ) + (b : ℤ)) + c) =
          (b : ℤ) * ((p : ℤ) * (b : ℤ) + c) +
          (B : ℤ) * (((u / B : ℕ) : ℤ) * ((p : ℤ) * ((B : ℤ) * ((u / B : ℕ) : ℤ) +
            2 * (b : ℤ)) + c)) := by ring
      rw [hdiff]
      exact dvd_add hbD (dvd_mul_right _ _)
    have hdivAB : ((A * B : ℕ) : ℤ) ∣ (u : ℤ) * ((p : ℤ) * (u : ℤ) + c) := by
      rw [Nat.cast_mul]
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop)).mul_dvd hdivA hdivB
    exact ⟨u, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (mul_pos hA hB)), hdivAB⟩,
      Prod.ext huA huB⟩

private lemma card_quadRoots_oddSqf {D p : ℕ} {c : ℤ}
    (hodd : Odd D) (hsq : Squarefree D) (hcop : D.Coprime p) (hc : c = 2 ∨ c = -2) :
    (quadRoots D p c).card = 2 ^ D.primeFactors.card := by
  induction D using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have : quadRoots 1 p c = {0} := by
        ext u; simp [quadRoots]
      rw [this]; simp
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
      have hn2 : 2 ≤ n := by omega
      let r := n.minFac
      have hr : r.Prime := Nat.minFac_prime (by omega)
      have hrdvd : r ∣ n := Nat.minFac_dvd n
      let m := n / r
      have hrm : r * m = n := Nat.mul_div_cancel' hrdvd
      have hm_lt : m < n := Nat.div_lt_self hn_pos hr.one_lt
      have hm_pos : 0 < m := by
        have hne0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hrm; omega
        exact Nat.pos_of_ne_zero hne0
      have hcop_rm : r.Coprime m := (Nat.squarefree_mul_iff.mp (hrm.symm ▸ hsq)).1
      have hmodd : Odd m := (Nat.odd_mul.mp (hrm.symm ▸ hodd)).2
      have hmsq : Squarefree m := hsq.squarefree_of_dvd (hrm ▸ dvd_mul_left m r)
      have hcop_rp : r.Coprime p := hcop.coprime_dvd_left hrdvd
      have hcop_mp : m.Coprime p := hcop.coprime_dvd_left (hrm ▸ dvd_mul_left m r)
      have hr3 : 3 ≤ r := odd_prime_ge_three hodd (Nat.mem_primeFactors.mpr ⟨hr, hrdvd, hn_pos.ne'⟩)
      rw [← hrm, card_quadRoots_mul hr.pos hm_pos hcop_rm,
        card_quadRoots_prime hr hr3 hcop_rp hc,
        ih m hm_lt hmodd hmsq hcop_mp,
        Nat.primeFactors_mul hr.ne_zero hm_pos.ne', hr.primeFactors]
      have hr_not : r ∉ m.primeFactors := by
        intro hmem
        exact hr.ne_one (Nat.dvd_one.mp (hcop_rm.gcd_eq_one ▸
          Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem)))
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hr_not),
        Finset.card_singleton, pow_add, pow_one]

private lemma count_Ioc_mod_bound {D a b u : ℕ} (hD : 0 < D) (hab : a ≤ b) (hu : u < D) :
    |(((Ioc a b).filter fun q => q % D = u).card : ℝ) - ((b - a : ℕ) : ℝ) / (D : ℝ)| ≤ 1 := by
  have hcard_block : ∀ start : ℕ, ((Ioc start (start + D)).filter fun q => q % D = u).card = 1 := by
    intro start
    let k := (start + D - u) / D
    have hq_mem : k * D + u ∈ (Ioc start (start + D)).filter fun q => q % D = u := by
      have hdiv' : k * D + (start + D - u) % D = start + D - u := by
        rw [mul_comm]; exact Nat.div_add_mod (start + D - u) D
      have hmod := Nat.mod_lt (start + D - u) hD
      have h1 : start < k * D + u := by omega
      have h2 : k * D + u ≤ start + D := by omega
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1, h2⟩, ?_⟩
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu]
    have huniq : ∀ q ∈ (Ioc start (start + D)).filter fun q => q % D = u, q = k * D + u := by
      intro q hq
      obtain ⟨hqI, hqmod⟩ := mem_filter.mp hq
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hqI
      obtain ⟨h3, h4⟩ := mem_Ioc.mp (mem_filter.mp hq_mem).1
      have hqdiv := Nat.div_add_mod q D
      rw [hqmod] at hqdiv
      have hcomm : D * (q / D) = (q / D) * D := mul_comm D (q / D)
      have hq_div_eq : q / D = k := by nlinarith
      rw [← hqdiv, hq_div_eq, mul_comm]
    have hsing : ((Ioc start (start + D)).filter fun q => q % D = u) = {k * D + u} := by
      ext q
      simp only [mem_singleton]
      exact ⟨huniq q, fun h => h ▸ hq_mem⟩
    rw [hsing, Finset.card_singleton]
  have hcard_rem : ∀ start len : ℕ, len < D →
      ((Ioc start (start + len)).filter fun q => q % D = u).card ≤ 1 := by
    intro start len hlen
    have hsub : (Ioc start (start + len)).filter (fun q => q % D = u) ⊆
        (Ioc start (start + D)).filter (fun q => q % D = u) := by
      intro q hq
      obtain ⟨hqI, hqmod⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hqI).1, by
        have := (mem_Ioc.mp hqI).2; omega⟩, hqmod⟩
    exact (Finset.card_le_card hsub).trans (hcard_block start).le
  have hcount_mul : ∀ m : ℕ,
      ((Ioc a (a + m * D)).filter fun q => q % D = u).card = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have hstep : (m + 1) * D = m * D + D := by ring
      have hpart : Ioc a (a + (m + 1) * D) =
          Ioc a (a + m * D) ∪ Ioc (a + m * D) (a + m * D + D) := by
        rw [hstep]; ext q; simp only [mem_Ioc, mem_union]; omega
      have hdisj : Disjoint (Ioc a (a + m * D)) (Ioc (a + m * D) (a + m * D + D)) := by
        rw [Finset.disjoint_left]; intro q h1 h2; simp only [mem_Ioc] at h1 h2; omega
      rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (filter_subset _ _) (filter_subset _ _)), ihm, hcard_block]
  let m := (b - a) / D
  let rem := (b - a) % D
  have hdiv_ba : m * D + rem = b - a := by
    rw [mul_comm]; exact Nat.div_add_mod (b - a) D
  have hb_eq : b = a + m * D + rem := by omega
  have hpart : Ioc a b = Ioc a (a + m * D) ∪ Ioc (a + m * D) (a + m * D + rem) := by
    ext q; simp only [mem_Ioc, mem_union]; omega
  have hdisj : Disjoint (Ioc a (a + m * D)) (Ioc (a + m * D) (a + m * D + rem)) := by
    rw [Finset.disjoint_left]; intro q h1 h2; simp only [mem_Ioc] at h1 h2; omega
  have hcard_eq : ((Ioc a b).filter fun q => q % D = u).card =
      m + ((Ioc (a + m * D) (a + m * D + rem)).filter fun q => q % D = u).card := by
    rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (filter_subset _ _) (filter_subset _ _)), hcount_mul]
  have hrem_le : ((Ioc (a + m * D) (a + m * D + rem)).filter fun q => q % D = u).card ≤ 1 :=
    hcard_rem (a + m * D) rem (Nat.mod_lt (b - a) hD)
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hm_le : (m : ℝ) ≤ ((b - a : ℕ) : ℝ) / (D : ℝ) := by
    rw [le_div_iff₀ hDpos]
    exact_mod_cast (show m * D ≤ b - a by omega)
  have hm_ge : ((b - a : ℕ) : ℝ) / (D : ℝ) ≤ (m : ℝ) + 1 := by
    rw [div_le_iff₀ hDpos]
    have hlt : rem < D := Nat.mod_lt (b - a) hD
    have : b - a ≤ (m + 1) * D := by nlinarith [hdiv_ba]
    exact_mod_cast this
  have hcard_lo : (m : ℝ) ≤ (((Ioc a b).filter fun q => q % D = u).card : ℝ) := by
    rw [hcard_eq]
    have hnn : (0 : ℝ) ≤ (((Ioc (a + m * D) (a + m * D + rem)).filter fun q => q % D = u).card : ℝ) :=
      Nat.cast_nonneg _
    push_cast; linarith
  have hcard_hi : (((Ioc a b).filter fun q => q % D = u).card : ℝ) ≤ (m : ℝ) + 1 := by
    rw [hcard_eq]
    have hremR : (((Ioc (a + m * D) (a + m * D + rem)).filter fun q => q % D = u).card : ℝ) ≤ 1 := by
      exact_mod_cast hrem_le
    push_cast; linarith
  rw [abs_le]
  constructor <;> linarith

private lemma two_pow_primeFactors_le {D : ℕ} (hD : 0 < D) :
    2 ^ D.primeFactors.card ≤ D := by
  have h1 : 2 ^ D.primeFactors.card ≤ ∏ r ∈ D.primeFactors, r := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun r hr => (Nat.prime_of_mem_primeFactors hr).two_le
  exact h1.trans (Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D))

private lemma count_Ioc_dvd_quad {D p a b : ℕ} {c : ℤ}
    (hodd : Odd D) (hsq : Squarefree D) (hcop : D.Coprime p) (hc : c = 2 ∨ c = -2) (hab : a ≤ b) :
    |(((Ioc a b).filter fun q : ℕ => (D : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)).card : ℝ) -
        ((b - a : ℕ) : ℝ) * gFn D| ≤ (D : ℝ) := by
  have hD : 0 < D := Nat.pos_of_ne_zero hsq.ne_zero
  have hpart : (Ioc a b).filter (fun q : ℕ => (D : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)) =
      (quadRoots D p c).biUnion fun u => (Ioc a b).filter fun q => q % D = u := by
    ext q
    simp only [mem_filter, mem_biUnion, quadRoots, mem_range]
    constructor
    · rintro ⟨hqI, hdvd⟩
      refine ⟨q % D, ⟨Nat.mod_lt q hD, ?_⟩, hqI, rfl⟩
      have heq : (q : ℤ) = (D : ℤ) * ((q / D : ℕ) : ℤ) + ((q % D : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod q D).symm
      rw [heq] at hdvd
      have hdiff : ((D : ℤ) * ((q / D : ℕ) : ℤ) + ((q % D : ℕ) : ℤ)) *
            ((p : ℤ) * ((D : ℤ) * ((q / D : ℕ) : ℤ) + ((q % D : ℕ) : ℤ)) + c) -
          ((q % D : ℕ) : ℤ) * ((p : ℤ) * ((q % D : ℕ) : ℤ) + c) =
          (D : ℤ) * (((q / D : ℕ) : ℤ) * ((p : ℤ) * ((D : ℤ) * ((q / D : ℕ) : ℤ) +
            2 * ((q % D : ℕ) : ℤ)) + c)) := by ring
      simpa using dvd_sub hdvd ⟨_, hdiff⟩
    · rintro ⟨u, ⟨_, huD⟩, hqI, hqmod⟩
      refine ⟨hqI, ?_⟩
      have heq : (q : ℤ) = (D : ℤ) * ((q / D : ℕ) : ℤ) + (u : ℤ) := by
        have := (Nat.div_add_mod q D).symm
        rw [hqmod] at this
        exact_mod_cast this
      rw [heq]
      have hdiff : ((D : ℤ) * ((q / D : ℕ) : ℤ) + (u : ℤ)) *
            ((p : ℤ) * ((D : ℤ) * ((q / D : ℕ) : ℤ) + (u : ℤ)) + c) =
          (u : ℤ) * ((p : ℤ) * (u : ℤ) + c) +
          (D : ℤ) * (((q / D : ℕ) : ℤ) * ((p : ℤ) * ((D : ℤ) * ((q / D : ℕ) : ℤ) +
            2 * (u : ℤ)) + c)) := by ring
      rw [hdiff]
      exact dvd_add huD (dvd_mul_right _ _)
  have hdisj : Set.PairwiseDisjoint (quadRoots D p c : Set ℕ)
      (fun u => (Ioc a b).filter fun q => q % D = u) := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hcard : (((Ioc a b).filter fun q : ℕ => (D : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)).card : ℝ) =
      ∑ u ∈ quadRoots D p c, (((Ioc a b).filter fun q => q % D = u).card : ℝ) := by
    rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hmain : ((b - a : ℕ) : ℝ) * gFn D =
      ∑ _u ∈ quadRoots D p c, ((b - a : ℕ) : ℝ) / (D : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, card_quadRoots_oddSqf hodd hsq hcop hc]
    unfold gFn
    push_cast
    ring
  rw [hcard, hmain, ← Finset.sum_sub_distrib]
  calc
    |∑ u ∈ quadRoots D p c, ((((Ioc a b).filter fun q => q % D = u).card : ℝ) -
        ((b - a : ℕ) : ℝ) / (D : ℝ))|
        ≤ ∑ u ∈ quadRoots D p c, |(((Ioc a b).filter fun q => q % D = u).card : ℝ) -
            ((b - a : ℕ) : ℝ) / (D : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ quadRoots D p c, (1 : ℝ) :=
          Finset.sum_le_sum fun u hu => count_Ioc_mod_bound hD hab (mem_range.mp (mem_filter.mp hu).1)
    _ = ((quadRoots D p c).card : ℝ) := by simp
    _ = (2 ^ D.primeFactors.card : ℕ) := by rw [card_quadRoots_oddSqf hodd hsq hcop hc]
    _ ≤ (D : ℝ) := by exact_mod_cast two_pow_primeFactors_le hD

private lemma selberg_upper_2d {z p a b : ℕ} {c : ℤ}
    (hz : 1 ≤ z) (hp : p.Prime) (hzp : z < p) (hc : c = 2 ∨ c = -2) (hab : a ≤ b) :
    (((Ioc a b).filter fun q : ℕ =>
        ∀ r ∈ Icc 1 z, r.Prime → Odd r → ¬ (r : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)).card : ℝ) ≤
      ((b - a : ℕ) : ℝ) / Gval z + (z : ℝ) ^ 4 := by
  let S := (Ioc a b).filter fun q : ℕ =>
    ∀ r ∈ Icc 1 z, r.Prime → Odd r → ¬ (r : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)
  have hpt : ∀ q ∈ S,
      (1 : ℝ) ≤ (∑ d ∈ (oddSqf z).filter (fun d : ℕ => (d : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)),
        selLam z d) ^ 2 := by
    intro q hq
    have hfilt : (oddSqf z).filter (fun d : ℕ => (d : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)) = {1} := by
      ext d
      simp only [mem_filter, oddSqf, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨⟨⟨hd1, hdz⟩, hodd, _⟩, hdvd⟩
        by_contra hne1
        have hmin := Nat.minFac_prime hne1
        have hm_dvd : d.minFac ∣ d := Nat.minFac_dvd d
        have hm_le : d.minFac ≤ z := (Nat.le_of_dvd (by omega) hm_dvd).trans hdz
        have hm_odd : Odd d.minFac := hodd.of_dvd_nat hm_dvd
        have hm_dvdZ : (d.minFac : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c) :=
          (by exact_mod_cast hm_dvd : (d.minFac : ℤ) ∣ (d : ℤ)).trans hdvd
        exact (mem_filter.mp hq).2 d.minFac (mem_Icc.mpr ⟨hmin.pos, hm_le⟩) hmin hm_odd hm_dvdZ
      · rintro rfl
        exact ⟨⟨⟨le_rfl, hz⟩, odd_one, squarefree_one⟩, one_dvd _⟩
    rw [hfilt, Finset.sum_singleton, selLam_one hz, one_pow]
  have h1 : (S.card : ℝ) ≤
      ∑ q ∈ Ioc a b,
        (∑ d ∈ (oddSqf z).filter (fun d : ℕ => (d : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)),
          selLam z d) ^ 2 := by
    calc
      (S.card : ℝ) = ∑ _q ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ q ∈ S,
            (∑ d ∈ (oddSqf z).filter (fun d : ℕ => (d : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)),
              selLam z d) ^ 2 := Finset.sum_le_sum hpt
      _ ≤ ∑ q ∈ Ioc a b,
            (∑ d ∈ (oddSqf z).filter (fun d : ℕ => (d : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)),
              selLam z d) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hexpand :
      (∑ q ∈ Ioc a b,
        (∑ d ∈ (oddSqf z).filter (fun d : ℕ => (d : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)),
          selLam z d) ^ 2) =
      ∑ d₁ ∈ oddSqf z, ∑ d₂ ∈ oddSqf z,
        selLam z d₁ * selLam z d₂ *
          (((Ioc a b).filter fun q : ℕ =>
            ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)).card : ℝ) := by
    have hsq_eq : ∀ q : ℕ,
        (∑ d ∈ (oddSqf z).filter (fun d : ℕ => (d : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)),
          selLam z d) ^ 2 =
        ∑ d₁ ∈ oddSqf z, ∑ d₂ ∈ oddSqf z,
          if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)
          then selLam z d₁ * selLam z d₂ else 0 := by
      intro q
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases h1 : (d₁ : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)
      · rw [if_pos h1]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        have hlcm_iff :
            ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c) ↔
            (d₁ : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c) ∧
            (d₂ : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c) := by
          rw [← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs]
          simp only [Int.natAbs_natCast]
          exact Nat.lcm_dvd_iff
        by_cases h2 : (d₂ : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c) <;>
          simp [hlcm_iff, h1, h2]
      · rw [if_neg h1]
        symm
        refine Finset.sum_eq_zero fun d₂ _ => ?_
        have hndvd : ¬ ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c) := by
          intro h
          exact h1 ((by exact_mod_cast Nat.dvd_lcm_left d₁ d₂ : (d₁ : ℤ) ∣ ((Nat.lcm d₁ d₂ : ℕ) : ℤ)).trans h)
        rw [if_neg hndvd]
    simp_rw [hsq_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain_err :
      (∑ d₁ ∈ oddSqf z, ∑ d₂ ∈ oddSqf z,
        selLam z d₁ * selLam z d₂ *
          (((Ioc a b).filter fun q : ℕ =>
            ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)).card : ℝ)) ≤
      ((b - a : ℕ) : ℝ) / Gval z + (z : ℝ) ^ 4 := by
    have hsplit :
        (∑ d₁ ∈ oddSqf z, ∑ d₂ ∈ oddSqf z,
          selLam z d₁ * selLam z d₂ *
            (((Ioc a b).filter fun q : ℕ =>
              ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)).card : ℝ)) =
        ((b - a : ℕ) : ℝ) * (∑ d₁ ∈ oddSqf z, ∑ d₂ ∈ oddSqf z,
            selLam z d₁ * selLam z d₂ * gFn (Nat.lcm d₁ d₂)) +
          ∑ d₁ ∈ oddSqf z, ∑ d₂ ∈ oddSqf z,
            selLam z d₁ * selLam z d₂ *
              ((((Ioc a b).filter fun q : ℕ =>
                ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)).card : ℝ) -
                ((b - a : ℕ) : ℝ) * gFn (Nat.lcm d₁ d₂)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
      ring
    rw [hsplit, selberg_quad_eq hz, ← div_eq_mul_inv]
    have herr :
        (∑ d₁ ∈ oddSqf z, ∑ d₂ ∈ oddSqf z,
          selLam z d₁ * selLam z d₂ *
            ((((Ioc a b).filter fun q : ℕ =>
              ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)).card : ℝ) -
              ((b - a : ℕ) : ℝ) * gFn (Nat.lcm d₁ d₂))) ≤ (z : ℝ) ^ 4 := by
      have hterm : ∀ d₁ ∈ oddSqf z, ∀ d₂ ∈ oddSqf z,
          selLam z d₁ * selLam z d₂ *
            ((((Ioc a b).filter fun q : ℕ =>
              ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)).card : ℝ) -
              ((b - a : ℕ) : ℝ) * gFn (Nat.lcm d₁ d₂)) ≤ (z : ℝ) ^ 2 := by
        intro d₁ hd₁ d₂ hd₂
        obtain ⟨hI₁, hodd₁, hsq₁⟩ := mem_filter.mp hd₁
        obtain ⟨hI₂, hodd₂, hsq₂⟩ := mem_filter.mp hd₂
        have hlcm_odd : Odd (Nat.lcm d₁ d₂) := by
          have hdvd : Nat.lcm d₁ d₂ ∣ d₁ * d₂ :=
            Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁)
          exact (hodd₁.mul hodd₂).of_dvd_nat hdvd
        have hlcm_sq : Squarefree (Nat.lcm d₁ d₂) := by
          rw [Nat.squarefree_iff_prime_squarefree]
          intro r hr hrr
          have hr_dvd : r * r ∣ d₁ ∨ r * r ∣ d₂ := by
            have h2 : r ^ 2 ∣ Nat.lcm d₁ d₂ := by rwa [sq]
            have hf := Nat.factorization_lcm hsq₁.ne_zero hsq₂.ne_zero
            have hge2 : 2 ≤ (Nat.lcm d₁ d₂).factorization r :=
              (hr.pow_dvd_iff_le_factorization
                (Nat.lcm_ne_zero hsq₁.ne_zero hsq₂.ne_zero)).mp h2
            rw [hf, Finsupp.sup_apply] at hge2
            rcases le_max_iff.mp hge2 with ha | hb
            · left; rw [← sq]; exact (hr.pow_dvd_iff_le_factorization hsq₁.ne_zero).mpr ha
            · right; rw [← sq]; exact (hr.pow_dvd_iff_le_factorization hsq₂.ne_zero).mpr hb
          rcases hr_dvd with h1 | h2
          · exact hr.ne_one (Nat.isUnit_iff.mp (hsq₁ r h1))
          · exact hr.ne_one (Nat.isUnit_iff.mp (hsq₂ r h2))
        have hlcm_cop : (Nat.lcm d₁ d₂).Coprime p := by
          refine Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr fun hpd => ?_)
          have hmul : p ∣ d₁ * d₂ := hpd.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          rcases hp.dvd_mul.mp hmul with h1 | h2
          · have := Nat.le_of_dvd (mem_Icc.mp hI₁).1 h1; have := (mem_Icc.mp hI₁).2; omega
          · have := Nat.le_of_dvd (mem_Icc.mp hI₂).1 h2; have := (mem_Icc.mp hI₂).2; omega
        have hlcm_le : ((Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
          have hdvd : Nat.lcm d₁ d₂ ∣ d₁ * d₂ :=
            Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁)
          have hle : Nat.lcm d₁ d₂ ≤ d₁ * d₂ :=
            Nat.le_of_dvd (mul_pos (mem_Icc.mp hI₁).1 (mem_Icc.mp hI₂).1) hdvd
          have hle2 : d₁ * d₂ ≤ z * z := Nat.mul_le_mul (mem_Icc.mp hI₁).2 (mem_Icc.mp hI₂).2
          have : Nat.lcm d₁ d₂ ≤ z ^ 2 := by rw [sq]; exact hle.trans hle2
          exact_mod_cast this
        have hlam1 := abs_selLam_le_one hz hd₁
        have hlam2 := abs_selLam_le_one hz hd₂
        set err : ℝ :=
          (((Ioc a b).filter fun q : ℕ =>
            ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)).card : ℝ) -
          ((b - a : ℕ) : ℝ) * gFn (Nat.lcm d₁ d₂)
        have hcnt : |err| ≤ ((Nat.lcm d₁ d₂ : ℕ) : ℝ) :=
          count_Ioc_dvd_quad hlcm_odd hlcm_sq hlcm_cop hc hab
        calc
          selLam z d₁ * selLam z d₂ * err
              ≤ |selLam z d₁ * selLam z d₂ * err| := le_abs_self _
          _ = |selLam z d₁| * |selLam z d₂| * |err| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * 1 * ((Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
                have hprod : |selLam z d₁| * |selLam z d₂| ≤ 1 * 1 :=
                  mul_le_mul hlam1 hlam2 (abs_nonneg _) (by norm_num)
                exact mul_le_mul hprod hcnt (abs_nonneg _) (by norm_num)
          _ ≤ (z : ℝ) ^ 2 := by linarith
      have hcard_os : ((oddSqf z).card : ℝ) ≤ (z : ℝ) := by
        have hsub : oddSqf z ⊆ Icc 1 z := filter_subset _ _
        have hle := (Finset.card_le_card hsub).trans (by simp : (Icc 1 z).card ≤ z)
        exact_mod_cast hle
      calc
        (∑ d₁ ∈ oddSqf z, ∑ d₂ ∈ oddSqf z, _)
            ≤ ∑ _d₁ ∈ oddSqf z, ∑ _d₂ ∈ oddSqf z, (z : ℝ) ^ 2 :=
              Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
        _ = ((oddSqf z).card : ℝ) * ((oddSqf z).card : ℝ) * (z : ℝ) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (z : ℝ) * (z : ℝ) * (z : ℝ) ^ 2 := by
              have hsq : ((oddSqf z).card : ℝ) * ((oddSqf z).card : ℝ) ≤ (z : ℝ) * (z : ℝ) :=
                mul_le_mul hcard_os hcard_os (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = (z : ℝ) ^ 4 := by ring
    linarith
  exact h1.trans (hexpand ▸ hmain_err)

/- Lower Bound on `Gval z` via Divisor Sums and Odd Harmonic Sum -/

private lemma geom_sum_two_div_le {r : ℕ} (hr : 3 ≤ r) (M : ℕ) :
    (∑ k ∈ Icc 1 M, ((2 : ℝ) / (r : ℝ)) ^ k) ≤ (2 : ℝ) / ((r : ℝ) - 2) := by
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  have hrm : (r : ℝ) - 2 > 0 := by linarith
  let q : ℝ := 2 / (r : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : 1 - q = ((r : ℝ) - 2) / (r : ℝ) := by dsimp [q]; field_simp [hr0]
  have hid : (1 - q) * ∑ k ∈ Icc 1 M, q ^ k = q - q ^ (M + 1) := by
    induction M with
    | zero => simp [q]
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]
      ring
  have hle : (1 - q) * ∑ k ∈ Icc 1 M, q ^ k ≤ q := by
    rw [hid]
    linarith [pow_nonneg hq0 (M + 1)]
  have h1q : 0 < 1 - q := by rw [hq1]; positivity
  have hdiv : (∑ k ∈ Icc 1 M, q ^ k) ≤ q / (1 - q) := (le_div_iff₀' h1q).mpr hle
  have hsimp : q / (1 - q) = (2 : ℝ) / ((r : ℝ) - 2) := by
    rw [hq1]; dsimp [q]; field_simp [hr0, hrm.ne']
  exact hdiv.trans_eq hsimp

private lemma sum_tau_primeFactors_eq_le (M : ℕ) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ 3 ≤ r) :
    (∑ n ∈ (Icc 1 M).filter (fun n => n.primeFactors = S),
      (n.divisors.card : ℝ) / (n : ℝ)) ≤ ∏ r ∈ S, (2 : ℝ) / ((r : ℝ) - 2) := by
  induction S using Finset.induction_on generalizing M with
  | empty =>
    have hsub : (Icc 1 M).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      obtain ⟨hI, hpf⟩ := mem_filter.mp hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hI).1
      rw [mem_singleton]
      by_contra hne
      have hmin := Nat.minFac_prime hne
      have hmem : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hmin, Nat.minFac_dvd n, by omega⟩
      rw [hpf] at hmem
      exact notMem_empty _ hmem
    calc
      (∑ n ∈ (Icc 1 M).filter (fun n => n.primeFactors = ∅), (n.divisors.card : ℝ) / (n : ℝ))
          ≤ ∑ n ∈ ({1} : Finset ℕ), (n.divisors.card : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
      _ = ∏ r ∈ (∅ : Finset ℕ), (2 : ℝ) / ((r : ℝ) - 2) := by simp
  | insert r S hrS ih =>
    have hr : r.Prime := (hS r (mem_insert_self r S)).1
    have hr3 : 3 ≤ r := (hS r (mem_insert_self r S)).2
    have hS' : ∀ q ∈ S, q.Prime ∧ 3 ≤ q := fun q hq => hS q (mem_insert_of_mem hq)
    let A := (Icc 1 M).filter fun n => n.primeFactors = insert r S
    let B := (Icc 1 M) ×ˢ ((Icc 1 M).filter fun m => m.primeFactors = S)
    have hmap : ∀ n ∈ A, ∃ km ∈ B,
        r ^ km.1 * km.2 = n ∧
        (n.divisors.card : ℝ) / (n : ℝ) ≤
          ((2 : ℝ) / (r : ℝ)) ^ km.1 * ((km.2.divisors.card : ℝ) / (km.2 : ℝ)) := by
      intro n hn
      obtain ⟨hnI, hnpf⟩ := mem_filter.mp hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hnI).1
      have hnM : n ≤ M := (mem_Icc.mp hnI).2
      let k := n.factorization r
      have hr_mem : r ∈ n.primeFactors := hnpf ▸ mem_insert_self r S
      have hk1 : 1 ≤ k := by
        have := (Nat.mem_primeFactors.mp hr_mem).2.1
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hr_mem))
      have hkM : k ≤ M := by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ r ^ k := Nat.pow_le_pow_left hr.two_le k
        have h3 : r ^ k ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n r)
        omega
      let m := n / r ^ k
      have hrm : r ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n r)
      have hm1 : 1 ≤ m := by
        have hne0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hrm; omega
        exact Nat.pos_of_ne_zero hne0
      have hmM : m ≤ M := (Nat.div_le_self n (r ^ k)).trans hnM
      have hcop : (r ^ k).Coprime m := by
        refine Nat.Coprime.pow_left k (hr.coprime_iff_not_dvd.mpr fun hrm_dvd => ?_)
        have hpow : r ^ (k + 1) ∣ n := by
          rw [pow_succ, ← hrm]
          exact Nat.mul_dvd_mul_left (r ^ k) hrm_dvd
        have := (hr.pow_dvd_iff_le_factorization (by omega)).mp hpow
        omega
      have hmpf : m.primeFactors = S := by
        have h1 : (r ^ k * m).primeFactors = (r ^ k).primeFactors ∪ m.primeFactors :=
          Nat.primeFactors_mul (pow_ne_zero k hr.ne_zero) (by omega)
        rw [hrm, hnpf, Nat.primeFactors_pow r (by omega), hr.primeFactors] at h1
        have hr_not_m : r ∉ m.primeFactors := by
          intro hmem
          have hdvd := Nat.dvd_of_mem_primeFactors hmem
          exact hr.ne_one (Nat.dvd_one.mp ((Nat.Coprime.coprime_dvd_left (dvd_pow_self r (by omega)) hcop).gcd_eq_one ▸
            Nat.dvd_gcd dvd_rfl hdvd))
        ext q
        constructor
        · intro hq
          have : q ∈ insert r S := by
            have := h1 ▸ mem_union_right {r} hq
            exact this
          rcases mem_insert.mp this with rfl | hqS
          · exact (hr_not_m hq).elim
          · exact hqS
        · intro hqS
          have hq_in : q ∈ ({r} : Finset ℕ) ∪ m.primeFactors := by
            rw [← h1]; exact mem_insert_of_mem hqS
          rcases mem_union.mp hq_in with hqr | hqm
          · exact (hrS ((mem_singleton.mp hqr) ▸ hqS)).elim
          · exact hqm
      have hdiv_card : n.divisors.card = (k + 1) * m.divisors.card := by
        rw [← hrm, hcop.card_divisors_mul, Nat.divisors_prime_pow hr]
        simp
      have hk_pow : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (by
          clear * -
          induction k with
          | zero => simp
          | succ j ih =>
            have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
            omega : k + 1 ≤ 2 ^ k)
      refine ⟨(k, m), mem_product.mpr ⟨mem_Icc.mpr ⟨hk1, hkM⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hmM⟩, hmpf⟩⟩, hrm, ?_⟩
      rw [hdiv_card, ← hrm]
      push_cast
      have hrk_pos : (0 : ℝ) < (r : ℝ) ^ k := by positivity
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      rw [div_pow]
      calc
        (((k : ℝ) + 1) * (m.divisors.card : ℝ)) / ((r : ℝ) ^ k * (m : ℝ))
            = (((k : ℝ) + 1) / (r : ℝ) ^ k) * ((m.divisors.card : ℝ) / (m : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ k / (r : ℝ) ^ k) * ((m.divisors.card : ℝ) / (m : ℝ)) := by
              refine mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hk_pow hrk_pos.le) (by positivity)
    choose g hg using fun n : A => hmap n.val n.property
    have hinj : Function.Injective g := by
      intro n₁ n₂ heq
      have h1 := (hg n₁).2.1
      have h2 := (hg n₂).2.1
      rw [heq] at h1
      exact Subtype.ext (h1.symm.trans h2)
    have hsum1 :
        (∑ n ∈ A, (n.divisors.card : ℝ) / (n : ℝ)) ≤
          ∑ km ∈ B, ((2 : ℝ) / (r : ℝ)) ^ km.1 * ((km.2.divisors.card : ℝ) / (km.2 : ℝ)) := by
      rw [← Finset.sum_attach A]
      calc
        (∑ n ∈ A.attach, ((n.val.divisors.card : ℝ) / (n.val : ℝ)))
            ≤ ∑ n ∈ A.attach,
                ((2 : ℝ) / (r : ℝ)) ^ (g n).1 * (((g n).2.divisors.card : ℝ) / ((g n).2 : ℝ)) :=
              Finset.sum_le_sum fun n _ => (hg n).2.2
        _ = ∑ km ∈ A.attach.image g,
              ((2 : ℝ) / (r : ℝ)) ^ km.1 * ((km.2.divisors.card : ℝ) / (km.2 : ℝ)) := by
              rw [Finset.sum_image hinj.injOn]
        _ ≤ ∑ km ∈ B,
              ((2 : ℝ) / (r : ℝ)) ^ km.1 * ((km.2.divisors.card : ℝ) / (km.2 : ℝ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
              intro km hkm
              rcases mem_image.mp hkm with ⟨n, _, rfl⟩
              exact (hg n).1
    have hprod_sum :
        (∑ km ∈ B, ((2 : ℝ) / (r : ℝ)) ^ km.1 * ((km.2.divisors.card : ℝ) / (km.2 : ℝ))) =
          (∑ k ∈ Icc 1 M, ((2 : ℝ) / (r : ℝ)) ^ k) *
            ∑ m ∈ (Icc 1 M).filter (fun m => m.primeFactors = S), (m.divisors.card : ℝ) / (m : ℝ) := by
      dsimp only [B]
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
    rw [Finset.prod_insert hrS]
    refine hsum1.trans ?_
    rw [hprod_sum]
    have hnn_r : (0 : ℝ) ≤ (2 : ℝ) / ((r : ℝ) - 2) := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      exact div_nonneg (by norm_num) (by linarith)
    exact mul_le_mul (geom_sum_two_div_le hr3 M) (ih M hS')
      (Finset.sum_nonneg fun _ _ => by positivity) hnn_r

private lemma odd_harmonic_lower {M : ℕ} (_hM : 2 ≤ M) :
    (1 / 2 : ℝ) * Real.log ((M / 2 : ℕ) + 1 : ℝ) ≤
      ∑ u ∈ (Icc 1 M).filter Odd, (1 : ℝ) / (u : ℝ) := by
  have hlog_step : ∀ k : ℕ, 1 ≤ k →
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + (1 : ℝ) / (k : ℝ) := by
      push_cast; field_simp [hkpos.ne']
    rw [← Real.log_div (by positivity) hkpos.ne', hdiv]
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (k : ℝ))]
  have htel : ∀ m : ℕ,
      Real.log ((m + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Icc 1 m, (1 : ℝ) / (k : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hst := hlog_step (m + 1) (by omega)
      linarith
  have hsub : (Icc 1 (M / 2)).image (fun k : ℕ => 2 * k - 1) ⊆ (Icc 1 M).filter Odd := by
    intro u hu
    rcases mem_image.mp hu with ⟨k, hk, rfl⟩
    obtain ⟨hk1, hkm⟩ := mem_Icc.mp hk
    have h2m : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k - 1, by omega⟩⟩
  have hinj : Set.InjOn (fun k : ℕ => 2 * k - 1) (Icc 1 (M / 2) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have h1 := (mem_Icc.mp hk₁).1
    have h2 := (mem_Icc.mp hk₂).1
    omega
  have hcomp :
      (1 / 2 : ℝ) * (∑ k ∈ Icc 1 (M / 2), (1 : ℝ) / (k : ℝ)) ≤
        ∑ u ∈ (Icc 1 (M / 2)).image (fun k : ℕ => 2 * k - 1), (1 : ℝ) / (u : ℝ) := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hle : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 2 * k - 1 ≤ 2 * k)
    have hpos1 : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k - 1)
    calc
      (1 / 2 : ℝ) * (1 / (k : ℝ)) = 1 / (2 * (k : ℝ)) := by ring
      _ ≤ 1 / ((2 * k - 1 : ℕ) : ℝ) := one_div_le_one_div_of_le hpos1 hle
  have hmono :
      (∑ u ∈ (Icc 1 (M / 2)).image (fun k : ℕ => 2 * k - 1), (1 : ℝ) / (u : ℝ)) ≤
        ∑ u ∈ (Icc 1 M).filter Odd, (1 : ℝ) / (u : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have htl := htel (M / 2)
  push_cast at htl
  linarith [mul_le_mul_of_nonneg_left htl (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma Gval_ge_sq_odd_harmonic (z : ℕ) :
    (∑ u ∈ (Icc 1 (Nat.sqrt z)).filter Odd, (1 : ℝ) / (u : ℝ)) ^ 2 ≤ Gval z := by
  -- Step 1: (∑_{u ≤ √z, odd} 1/u)^2 ≤ ∑_{n ≤ z, odd} τ(n) / n
  have h1 :
      (∑ u ∈ (Icc 1 (Nat.sqrt z)).filter Odd, (1 : ℝ) / (u : ℝ)) ^ 2 ≤
        ∑ n ∈ (Icc 1 z).filter Odd, (n.divisors.card : ℝ) / (n : ℝ) := by
    let U := (Icc 1 (Nat.sqrt z)).filter Odd
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hmaps : ∀ uv ∈ U ×ˢ U, uv.1 * uv.2 ∈ (Icc 1 z).filter Odd := by
      rintro ⟨u, v⟩ huv
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      obtain ⟨huI, huO⟩ := mem_filter.mp hu
      obtain ⟨hvI, hvO⟩ := mem_filter.mp hv
      have huv_le : u * v ≤ z :=
        (Nat.mul_le_mul (mem_Icc.mp huI).2 (mem_Icc.mp hvI).2).trans (Nat.sqrt_le z)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp huI).1 (mem_Icc.mp hvI).1, huv_le⟩,
        huO.mul hvO⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hcongr :
        (∑ uv ∈ (U ×ˢ U).filter (fun uv => uv.1 * uv.2 = n), (1 : ℝ) / (uv.1 : ℝ) * (1 / (uv.2 : ℝ))) =
        (((U ×ˢ U).filter (fun uv => uv.1 * uv.2 = n)).card : ℝ) / (n : ℝ) := by
      have hterm : ∀ uv ∈ (U ×ˢ U).filter (fun uv => uv.1 * uv.2 = n),
          (1 : ℝ) / (uv.1 : ℝ) * (1 / (uv.2 : ℝ)) = (1 : ℝ) / (n : ℝ) := by
        intro uv huv
        have heq : ((uv.1 : ℝ) * (uv.2 : ℝ)) = (n : ℝ) := by
          exact_mod_cast (mem_filter.mp huv).2
        rw [← heq]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hcongr]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hcard_le : ((U ×ˢ U).filter (fun uv => uv.1 * uv.2 = n)).card ≤ n.divisors.card := by
      refine Finset.card_le_card_of_injOn (fun uv => uv.1) ?_ ?_
      · intro uv huv
        obtain ⟨_, heq⟩ := mem_filter.mp huv
        exact Nat.mem_divisors.mpr ⟨⟨uv.2, heq.symm⟩, by omega⟩
      · intro uv₁ huv₁ uv₂ huv₂ hfst
        have heq1 := (mem_filter.mp huv₁).2
        have heq2 := (mem_filter.mp huv₂).2
        have hu1_pos : 0 < uv₁.1 := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp huv₁).1).1).1).1
        have hsnd : uv₁.2 = uv₂.2 := by
          dsimp only at hfst
          rw [hfst] at heq1
          exact Nat.eq_of_mul_eq_mul_left (hfst ▸ hu1_pos) (heq1.trans heq2.symm)
        exact Prod.ext hfst hsnd
    exact_mod_cast hcard_le
  -- Step 2: Fiber ∑_{n ≤ z, odd} τ(n) / n by rad(n) = ∏ r ∈ n.primeFactors, r ∈ oddSqf z
  have h2 : (∑ n ∈ (Icc 1 z).filter Odd, (n.divisors.card : ℝ) / (n : ℝ)) ≤ Gval z := by
    let rad := fun n : ℕ => ∏ r ∈ n.primeFactors, r
    have hmaps : ∀ n ∈ (Icc 1 z).filter Odd, rad n ∈ oddSqf z := by
      intro n hn
      obtain ⟨hI, hodd⟩ := mem_filter.mp hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hI).1
      have hdvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
      have hpos : 0 < rad n := Nat.pos_of_dvd_of_pos hdvd hn1
      have hle : rad n ≤ z := (Nat.le_of_dvd hn1 hdvd).trans (mem_Icc.mp hI).2
      have hsq : Squarefree (rad n) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro r hr hrr
        have hpf_rad : (rad n).primeFactors = n.primeFactors :=
          primeFactors_prod_of_primes fun q hq => Nat.prime_of_mem_primeFactors hq
        have hfac : (rad n).factorization r ≤ 1 := by
          have h1 : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → (∏ q ∈ S, q).factorization r ≤ 1 := by
            intro S hS
            induction S using Finset.induction_on with
            | empty => simp
            | insert a t hat ihS =>
              have ha : a.Prime := hS a (mem_insert_self a t)
              have ht : ∀ q ∈ t, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
              have ht_ne : (∏ q ∈ t, q) ≠ 0 := (Finset.prod_pos fun q hq => (ht q hq).pos).ne'
              rw [Finset.prod_insert hat, Nat.factorization_mul ha.ne_zero ht_ne, Finsupp.add_apply]
              by_cases hra : r = a
              · subst hra
                have hrt : (∏ q ∈ t, q).factorization r = 0 := by
                  rw [Nat.factorization_eq_zero_of_not_dvd]
                  intro hdvd'
                  have hmem : r ∈ (∏ q ∈ t, q).primeFactors :=
                    Nat.mem_primeFactors.mpr ⟨hr, hdvd', ht_ne⟩
                  rw [primeFactors_prod_of_primes ht] at hmem
                  exact hat hmem
                rw [hrt, add_zero, ha.factorization_self]
              · have ha0 : a.factorization r = 0 := by
                  rw [Nat.factorization_eq_zero_of_not_dvd]
                  intro hd
                  exact hra (((Nat.dvd_prime ha).mp hd).resolve_left hr.ne_one)
                rw [ha0, zero_add]
                exact ihS ht
          exact h1 n.primeFactors fun q hq => Nat.prime_of_mem_primeFactors hq
        have hge2 : 2 ≤ (rad n).factorization r :=
          (hr.pow_dvd_iff_le_factorization hpos.ne').mp (by simpa [sq] using hrr)
        omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hle⟩, hodd.of_dvd_nat hdvd, hsq⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    unfold Gval
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨_, hodd, hsq⟩ := mem_filter.mp hd
    have hsub : ((Icc 1 z).filter Odd).filter (fun n => rad n = d) ⊆
        (Icc 1 z).filter (fun n => n.primeFactors = d.primeFactors) := by
      intro n hn
      obtain ⟨hnO, hrad⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨(mem_filter.mp hnO).1, ?_⟩
      rw [← hrad]
      exact (primeFactors_prod_of_primes fun q hq => Nat.prime_of_mem_primeFactors hq).symm
    have hle1 :
        (∑ n ∈ ((Icc 1 z).filter Odd).filter (fun n => rad n = d), (n.divisors.card : ℝ) / (n : ℝ)) ≤
        ∑ n ∈ (Icc 1 z).filter (fun n => n.primeFactors = d.primeFactors), (n.divisors.card : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hS : ∀ r ∈ d.primeFactors, r.Prime ∧ 3 ≤ r := fun r hr =>
      ⟨Nat.prime_of_mem_primeFactors hr, odd_prime_ge_three hodd hr⟩
    exact hle1.trans (sum_tau_primeFactors_eq_le z d.primeFactors hS)
  exact h1.trans h2

/- Section 3: Exact Structural Analysis of `C m r`, `D m`, `S m` -/

private noncomputable def Cfn (L : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  ∑ d ∈ m.divisors, (μ d : ℝ) * max (r * L - Real.log (d : ℝ)) 0

private noncomputable def Dfn (L s t : ℝ) (m : ℕ) : ℝ :=
  Cfn L m t - Cfn L m s

private lemma Dfn_eq_zero_of_large_prime {x m q : ℕ} {s t : ℝ}
    (hx : 3 ≤ x) (hs : 1 / 4 < s) (hst : s < t) (ht : t < 1 / 2)
    (hm_lo : x < m) (hm_hi : m ≤ 2 * x + 2)
    (hlen : 3 ≤ m.primeFactorsList.length)
    (hq_mem : q ∈ m.primeFactors)
    (hq_big : (1 - s) * Real.log (x : ℝ) + 2 < Real.log (q : ℝ)) :
    Dfn (Real.log (x : ℝ)) s t m = 0 := by
  set L := Real.log (x : ℝ)
  have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
  have hLpos : 0 < L := Real.log_pos hx1
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
  have hlog_m : Real.log (m : ℝ) < L + 2 := by
    have hle : (m : ℝ) ≤ 3 * (x : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * x)
    have h1 : Real.log (m : ℝ) ≤ Real.log (3 * (x : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have hlog3 : Real.log 3 < 2 := by
      have h3e : (3 : ℝ) < Real.exp 2 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        norm_num at this
        linarith
      have := Real.log_lt_log (by norm_num) h3e
      rwa [Real.log_exp] at this
    linarith
  let r := m / q
  have hqr : q * r = m := Nat.mul_div_cancel' hq_dvd
  have hr_pos : 0 < r := by
    have hne0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hqr; omega
    exact Nat.pos_of_ne_zero hne0
  have hlog_r : Real.log (r : ℝ) < s * L := by
    have h1 : Real.log (m : ℝ) = Real.log (q : ℝ) + Real.log (r : ℝ) := by
      rw [← hqr, Nat.cast_mul, Real.log_mul (by exact_mod_cast hq.ne_zero) (by exact_mod_cast hr_pos.ne')]
    linarith
  have hr_ne1 : r ≠ 1 := by
    intro hr1
    rw [hr1, mul_one] at hqr
    rw [← hqr, Nat.primeFactorsList_prime hq] at hlen
    simp at hlen
  have hcop : q.Coprime r := by
    refine hq.coprime_iff_not_dvd.mpr fun hqr_dvd => ?_
    have hle : q ≤ r := Nat.le_of_dvd hr_pos hqr_dvd
    have hlog_le : Real.log (q : ℝ) ≤ Real.log (r : ℝ) :=
      Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hle)
    nlinarith
  have hC_eq : ∀ u : ℝ, s ≤ u → u < 1 / 2 →
      Cfn L m u = ∑ d ∈ r.divisors, (μ d : ℝ) * (u * L - Real.log (d : ℝ)) := by
    intro u hsu hu2
    unfold Cfn
    rw [← Finset.sum_filter_add_sum_filter_not (s := m.divisors) (fun d => d ∣ r)]
    have hzero : (∑ d ∈ m.divisors.filter (fun d => ¬ d ∣ r),
        (μ d : ℝ) * max (u * L - Real.log (d : ℝ)) 0) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      obtain ⟨hdm, hndr⟩ := mem_filter.mp hd
      have hd_dvd : d ∣ q * r := hqr ▸ (Nat.mem_divisors.mp hdm).1
      have hqd : q ∣ d := by
        by_contra hnqd
        have hcop_qd : q.Coprime d := hq.coprime_iff_not_dvd.mpr hnqd
        exact hndr (hcop_qd.symm.dvd_of_dvd_mul_left hd_dvd)
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hqle : q ≤ d := Nat.le_of_dvd hdpos hqd
      have hlogd : Real.log (q : ℝ) ≤ Real.log (d : ℝ) :=
        Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hqle)
      have hneg : u * L - Real.log (d : ℝ) ≤ 0 := by nlinarith
      rw [max_eq_right hneg, mul_zero]
    rw [hzero, add_zero]
    have hfilt : m.divisors.filter (· ∣ r) = r.divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨_, hdr⟩ => ⟨hdr, hr_pos.ne'⟩,
        fun ⟨hdr, _⟩ => ⟨⟨hdr.trans (hqr ▸ dvd_mul_left r q), by omega⟩, hdr⟩⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_le : d ≤ r := Nat.le_of_dvd hr_pos (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hr_pos
    have hlogd : Real.log (d : ℝ) ≤ Real.log (r : ℝ) :=
      Real.log_le_log (by exact_mod_cast hdpos) (by exact_mod_cast hd_le)
    rw [max_eq_left (by nlinarith : 0 ≤ u * L - Real.log (d : ℝ))]
  unfold Dfn
  rw [hC_eq t hst.le ht, hC_eq s le_rfl (hst.trans ht), ← Finset.sum_sub_distrib]
  have hfactor :
      (∑ d ∈ r.divisors, ((μ d : ℝ) * (t * L - Real.log (d : ℝ)) -
        (μ d : ℝ) * (s * L - Real.log (d : ℝ)))) =
      ((t - s) * L) * ∑ d ∈ r.divisors, (μ d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hfactor]
  have hsum0 : (∑ d ∈ r.divisors, (μ d : ℝ)) = 0 := by
    have h1 := congrArg (fun f : ArithmeticFunction ℤ => f r) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, if_neg hr_ne1] at h1
    have h2 : (∑ d ∈ r.divisors, μ d) = 0 := by
      rw [← h1, Nat.sum_divisorsAntidiagonal (f := fun x y => μ x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hne : r / d ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd hr_pos (Nat.mem_divisors.mp hd).1)
          (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hr_pos)).ne'
      simp [ArithmeticFunction.natCoe_apply, hne]
    exact_mod_cast h2
  rw [hsum0, mul_zero]

private lemma Dfn_prime {x m : ℕ} {s t : ℝ}
    (hx : 3 ≤ x) (hs : 0 < s) (hst : s < t) (ht : t < 1 / 2)
    (hm_lo : x < m) (hm_pr : m.Prime) :
    Dfn (Real.log (x : ℝ)) s t m = (t - s) * Real.log (x : ℝ) := by
  set L := Real.log (x : ℝ)
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hlogm : L < Real.log (m : ℝ) :=
    Real.log_lt_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hm_lo)
  have hC : ∀ u : ℝ, 0 < u → u < 1 / 2 → Cfn L m u = u * L := by
    intro u hu0 hu2
    unfold Cfn
    rw [hm_pr.divisors, Finset.sum_pair hm_pr.ne_one.symm, moebius_apply_one,
      moebius_apply_prime hm_pr]
    simp only [Int.cast_one, Nat.cast_one, Real.log_one, sub_zero, one_mul, Int.cast_neg,
      neg_mul, one_mul]
    rw [max_eq_left (by positivity : 0 ≤ u * L), max_eq_right (by nlinarith : u * L - Real.log (m : ℝ) ≤ 0)]
    ring
  unfold Dfn
  rw [hC t (hs.trans hst) ht, hC s hs (hst.trans ht)]
  ring

private lemma divisors_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).divisors = {1, p, q, p * q} := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, _⟩
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨k, rfl⟩
      have hkq : k ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
      rcases (Nat.dvd_prime hq).mp hkq with hk1 | hkq_eq
      · right; left; rw [hk1]; ring
      · right; right; right; rw [hkq_eq]
    · have hcop_pd : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpd
      have hdq : d ∣ q := hcop_pd.symm.dvd_of_dvd_mul_left hd
      rcases (Nat.dvd_prime hq).mp hdq with hd1 | hdq_eq
      · left; exact hd1
      · right; right; left; exact hdq_eq
  · rintro (hd | hd | hd | hd) <;> rw [hd]
    · exact ⟨one_dvd _, (mul_pos hp.pos hq.pos).ne'⟩
    · exact ⟨dvd_mul_right p q, (mul_pos hp.pos hq.pos).ne'⟩
    · exact ⟨dvd_mul_left q p, (mul_pos hp.pos hq.pos).ne'⟩
    · exact ⟨dvd_rfl, (mul_pos hp.pos hq.pos).ne'⟩

private lemma Dfn_semiprime_info {x m : ℕ} {s t : ℝ}
    (hx : 3 ≤ x) (hs : 1 / 4 < s) (hst : s < t) (ht : t < 1 / 2)
    (hm_lo : x < m) (hm_hi : m ≤ 2 * x + 2) (hlen : m.primeFactorsList.length = 2) :
    0 ≤ Dfn (Real.log (x : ℝ)) s t m ∧
    Dfn (Real.log (x : ℝ)) s t m ≤ (t - s) * Real.log (x : ℝ) ∧
    (Dfn (Real.log (x : ℝ)) s t m ≠ 0 →
      (∀ r ∈ m.primeFactors, s * Real.log (x : ℝ) < Real.log (r : ℝ)) ∧
      ((∃ p, p.Prime ∧ m = p * p) ∨
        ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ m = p * q ∧
          s * Real.log (x : ℝ) < Real.log (p : ℝ) ∧
          Real.log (p : ℝ) ≤ Real.log (x : ℝ) / 2 + 1)) := by
  set L := Real.log (x : ℝ)
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  obtain ⟨p, q, hlist⟩ := List.length_eq_two.mp hlen
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
  have hsorted := (Nat.primeFactorsList_sorted m).pairwise
  rw [hlist] at hsorted
  have hpq_le : p ≤ q := by simp at hsorted; exact hsorted
  have hm_eq : p * q = m := by
    have := Nat.prod_primeFactorsList (by omega : m ≠ 0)
    rw [hlist] at this
    simpa [List.prod_cons, List.prod_nil] using this
  have hlogm_lo : L < Real.log (p : ℝ) + Real.log (q : ℝ) := by
    have h1 : Real.log (x : ℝ) < Real.log (m : ℝ) :=
      Real.log_lt_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hm_lo)
    rw [← hm_eq, Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero)
      (by exact_mod_cast hq.ne_zero)] at h1
    exact h1
  have hlogm_hi : Real.log (p : ℝ) + Real.log (q : ℝ) ≤ L + 2 := by
    have hle : (m : ℝ) ≤ 3 * (x : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * x)
    have h1 : Real.log (m : ℝ) ≤ Real.log (3 * (x : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have hlog3 : Real.log 3 < 2 := by
      have h3e : (3 : ℝ) < Real.exp 2 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        norm_num at this
        linarith
      have := Real.log_lt_log (by norm_num) h3e
      rwa [Real.log_exp] at this
    rw [← hm_eq, Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero)
      (by exact_mod_cast hq.ne_zero)] at h1
    linarith
  have hlogp_le_q : Real.log (p : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpq_le)
  have hlogq_gt : L / 2 < Real.log (q : ℝ) := by linarith
  rcases eq_or_lt_of_le hpq_le with rfl | hpq_lt
  · -- Case p = q, m = p^2
    have hdiv : m.divisors = {1, p, p * p} := by
      rw [← hm_eq, ← sq, Nat.divisors_prime_pow hp]
      ext d
      simp only [Finset.mem_map, mem_range, Function.Embedding.coeFn_mk, mem_insert, mem_singleton]
      constructor
      · rintro ⟨k, hk, rfl⟩
        interval_cases k <;> simp [sq]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by omega, by simp⟩
        · exact ⟨1, by omega, by simp⟩
        · exact ⟨2, by omega, by simp [sq]⟩
    have hC : ∀ u : ℝ, 0 < u → u < 1 / 2 → Cfn L m u = u * L := by
      intro u hu0 hu2
      unfold Cfn
      have h1not : (1 : ℕ) ∉ ({p, p * p} : Finset ℕ) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hp.ne_one.symm, fun h => hp.ne_one (Nat.eq_one_of_mul_eq_one_right h.symm)⟩
      have hpnot : p ∉ ({p * p} : Finset ℕ) := by
        simp only [mem_singleton]
        intro h
        exact hp.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using h.symm))
      rw [hdiv, Finset.sum_insert h1not, Finset.sum_insert hpnot, Finset.sum_singleton,
        moebius_apply_one, moebius_apply_prime hp,
        show μ (p * p) = 0 from moebius_eq_zero_of_not_squarefree (fun hsq =>
          hp.ne_one (Nat.isUnit_iff.mp (hsq p ⟨1, by ring⟩)))]
      simp only [Int.cast_one, Nat.cast_one, Real.log_one, sub_zero, one_mul, Int.cast_neg,
        neg_mul, Int.cast_zero, zero_mul, add_zero]
      rw [max_eq_left (by positivity : 0 ≤ u * L),
        max_eq_right (by nlinarith : u * L - Real.log (p : ℝ) ≤ 0)]
      ring
    have hD : Dfn L s t m = (t - s) * L := by
      unfold Dfn
      rw [hC t (by linarith) ht, hC s (by linarith) (hst.trans ht)]
      ring
    rw [hD]
    refine ⟨by nlinarith, le_rfl, fun _ => ⟨?_, Or.inl ⟨p, hp, hm_eq.symm⟩⟩⟩
    intro r hr
    have hrm : r = p := by
      rw [← hm_eq, ← sq, Nat.primeFactors_pow p (by decide), hp.primeFactors] at hr
      exact mem_singleton.mp hr
    rw [hrm]
    nlinarith
  · -- Case p < q, m = p * q
    have h1not : (1 : ℕ) ∉ ({p, q, p * q} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hp.ne_one.symm, hq.ne_one.symm, fun h =>
        hp.ne_one (Nat.eq_one_of_mul_eq_one_right h.symm)⟩
    have hpnot : p ∉ ({q, p * q} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hpq_lt.ne, fun h => hq.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using h.symm))⟩
    have hqnot : q ∉ ({p * q} : Finset ℕ) := by
      simp only [mem_singleton]
      intro h; exact hp.ne_one (Nat.eq_of_mul_eq_mul_right hq.pos (by simpa using h.symm))
    have hC : ∀ u : ℝ, 0 < u → u < 1 / 2 → Cfn L m u = min (u * L) (Real.log (p : ℝ)) := by
      intro u hu0 hu2
      unfold Cfn
      rw [← hm_eq, divisors_prime_mul_prime hp hq,
        Finset.sum_insert h1not, Finset.sum_insert hpnot, Finset.sum_insert hqnot,
        Finset.sum_singleton, moebius_apply_one, moebius_apply_prime hp, moebius_apply_prime hq]
      have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq_lt.ne
      have hμpq : μ (p * q) = 1 := by
        rw [isMultiplicative_moebius.map_mul_of_coprime hcop,
          moebius_apply_prime hp, moebius_apply_prime hq]; norm_num
      rw [hμpq, Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero)]
      simp only [Int.cast_one, Nat.cast_one, Real.log_one, sub_zero, one_mul, Int.cast_neg, neg_mul]
      rw [max_eq_left (by positivity : 0 ≤ u * L),
        max_eq_right (by nlinarith : u * L - Real.log (q : ℝ) ≤ 0),
        max_eq_right (by nlinarith : u * L - (Real.log (p : ℝ) + Real.log (q : ℝ)) ≤ 0)]
      rcases le_total (u * L) (Real.log (p : ℝ)) with hle | hge
      · rw [max_eq_right (by linarith), min_eq_left hle]; ring
      · rw [max_eq_left (by linarith), min_eq_right hge]; ring
    have hD : Dfn L s t m = min (t * L) (Real.log (p : ℝ)) - min (s * L) (Real.log (p : ℝ)) := by
      unfold Dfn
      rw [hC t (by linarith) ht, hC s (by linarith) (hst.trans ht)]
    rw [hD]
    have hlo : 0 ≤ min (t * L) (Real.log (p : ℝ)) - min (s * L) (Real.log (p : ℝ)) := by
      have : min (s * L) (Real.log (p : ℝ)) ≤ min (t * L) (Real.log (p : ℝ)) :=
        min_le_min_right _ (by nlinarith)
      linarith
    have hhi : min (t * L) (Real.log (p : ℝ)) - min (s * L) (Real.log (p : ℝ)) ≤ (t - s) * L := by
      rcases le_total (Real.log (p : ℝ)) (s * L) with h1 | h1
      · rw [min_eq_right (h1.trans (by nlinarith)), min_eq_right h1]; nlinarith
      · rw [min_eq_left h1]
        have := min_le_left (t * L) (Real.log (p : ℝ))
        linarith
    refine ⟨hlo, hhi, fun hne => ?_⟩
    have hlp_gt : s * L < Real.log (p : ℝ) := by
      by_contra hle; push Not at hle
      apply hne
      rw [min_eq_right (hle.trans (by nlinarith)), min_eq_right hle, sub_self]
    refine ⟨?_, Or.inr ⟨p, q, hp, hq, hpq_lt, hm_eq.symm, hlp_gt, by linarith⟩⟩
    intro r hr
    have hpf : m.primeFactors = {p, q} := by
      rw [← hm_eq, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
      ext a; simp
    rw [hpf] at hr
    rcases mem_insert.mp hr with rfl | hrq
    · exact hlp_gt
    · rw [mem_singleton.mp hrq]; linarith

/- Pointwise Inclusion-Exclusion Decomposition -/

private lemma pointwise_decomp {x : ℕ} {s t : ℝ}
    (hx : 3 ≤ x) (hs : 1 / 4 < s) (hst : s < t) (ht : t < 1 / 2) :
    let L := Real.log (x : ℝ)
    let O := (Ioc x (2 * x)).filter Odd
    let D := Dfn L s t
    let S := fun m : ℕ => if m.primeFactorsList.length = 2 then D m else 0
    let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n + 2).Prime
    let A := fun m : ℕ => 3 ≤ m.primeFactorsList.length ∧
      ∀ q ∈ m.primeFactors, Real.log (q : ℝ) ≤ (1 - s) * L + 2
    let G := O.filter fun n => A n ∧ A (n + 2)
    let U₁ := O.filter fun n =>
      n.primeFactorsList.length = 2 ∧ D n ≠ 0 ∧
      ((n + 2).Prime ∨ ((n + 2).primeFactorsList.length = 2 ∧ D (n + 2) ≠ 0))
    let U₂ := O.filter fun n =>
      n.Prime ∧ (n + 2).primeFactorsList.length = 2 ∧ D (n + 2) ≠ 0
    (∑ n ∈ G, D n * D (n + 2)) - (∑ n ∈ E, D n * D (n + 2)) +
      (∑ n ∈ O, S (n + 2) * D n) + (∑ n ∈ O, S n * D (n + 2)) =
    (∑ n ∈ U₁, D n * D (n + 2)) + ∑ n ∈ U₂, D n * D (n + 2) := by
  intro L O D S E A G U₁ U₂
  have hG_sum : (∑ n ∈ G, D n * D (n + 2)) =
      ∑ n ∈ O, if A n ∧ A (n + 2) then D n * D (n + 2) else 0 := Finset.sum_filter _ _
  have hE_sum : (∑ n ∈ E, D n * D (n + 2)) =
      ∑ n ∈ O, if ¬ n.Prime ∧ ¬ (n + 2).Prime then D n * D (n + 2) else 0 := Finset.sum_filter _ _
  have hU1_sum : (∑ n ∈ U₁, D n * D (n + 2)) =
      ∑ n ∈ O, if n.primeFactorsList.length = 2 ∧ D n ≠ 0 ∧
        ((n + 2).Prime ∨ ((n + 2).primeFactorsList.length = 2 ∧ D (n + 2) ≠ 0))
        then D n * D (n + 2) else 0 := Finset.sum_filter _ _
  have hU2_sum : (∑ n ∈ U₂, D n * D (n + 2)) =
      ∑ n ∈ O, if n.Prime ∧ (n + 2).primeFactorsList.length = 2 ∧ D (n + 2) ≠ 0
        then D n * D (n + 2) else 0 := Finset.sum_filter _ _
  rw [hG_sum, hE_sum, hU1_sum, hU2_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn_lo, hn_hi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  have hprime_iff : ∀ m : ℕ, 2 ≤ m → (m.Prime ↔ m.primeFactorsList.length = 1) := by
    intro m hm2
    constructor
    · intro hp; rw [Nat.primeFactorsList_prime hp]; rfl
    · intro hlen
      obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hlen
      have hmem : p ∈ m.primeFactorsList := by rw [hp]; simp
      have hpr := Nat.prime_of_mem_primeFactorsList hmem
      have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
      rw [hp, List.prod_singleton] at hprod
      exact hprod ▸ hpr
  have hlen_pos : ∀ m : ℕ, 2 ≤ m → 1 ≤ m.primeFactorsList.length := by
    intro m hm2
    by_contra h0; push Not at h0
    have hem : m.primeFactorsList = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
    rw [hem, List.prod_nil] at hprod
    omega
  have hn1 : 1 ≤ n.primeFactorsList.length := hlen_pos n (by omega)
  have hn2 : 1 ≤ (n + 2).primeFactorsList.length := hlen_pos (n + 2) (by omega)
  have hp1 : n.Prime ↔ n.primeFactorsList.length = 1 := hprime_iff n (by omega)
  have hp2 : (n + 2).Prime ↔ (n + 2).primeFactorsList.length = 1 := hprime_iff (n + 2) (by omega)
  have hkill1 : 3 ≤ n.primeFactorsList.length → ¬ A n → D n = 0 := by
    intro h3 hna
    dsimp only [A] at hna
    push Not at hna
    obtain ⟨q, hq, hqbig⟩ := hna h3
    exact Dfn_eq_zero_of_large_prime hx hs hst ht hn_lo (by omega) h3 hq hqbig
  have hkill2 : 3 ≤ (n + 2).primeFactorsList.length → ¬ A (n + 2) → D (n + 2) = 0 := by
    intro h3 hna
    dsimp only [A] at hna
    push Not at hna
    obtain ⟨q, hq, hqbig⟩ := hna h3
    exact Dfn_eq_zero_of_large_prime hx hs hst ht (by omega) (by omega) h3 hq hqbig
  dsimp only [S]
  by_cases hu1 : n.primeFactorsList.length = 1
  · have hnp : n.Prime := hp1.mpr hu1
    have hna : ¬ A n := fun h => by have := h.1; omega
    by_cases hv2 : (n + 2).primeFactorsList.length = 2
    · by_cases hdv : D (n + 2) = 0 <;> simp [hu1, hv2, hnp, hna, hdv, mul_comm]
    · simp [hu1, hv2, hnp, hna]
  · have hnp : ¬ n.Prime := fun h => hu1 (hp1.mp h)
    by_cases hu2 : n.primeFactorsList.length = 2
    · have hna : ¬ A n := fun h => by have := h.1; omega
      by_cases hv1 : (n + 2).primeFactorsList.length = 1
      · have hnp2 : (n + 2).Prime := hp2.mpr hv1
        by_cases hdu : D n = 0 <;> simp [hu2, hv1, hnp, hnp2, hna, hdu]
      · have hnp2 : ¬ (n + 2).Prime := fun h => hv1 (hp2.mp h)
        by_cases hv2 : (n + 2).primeFactorsList.length = 2
        · by_cases hdu : D n = 0 <;> by_cases hdv : D (n + 2) = 0
          · simp [hu2, hv2, hnp, hnp2, hna, hdu, hdv]
          · simp [hu2, hv2, hnp, hnp2, hna, hdu, hdv]
          · simp [hu2, hv2, hnp, hnp2, hna, hdu, hdv]
          · simp [hu2, hv2, hnp, hnp2, hna, hdu, hdv]; ring
        · simp [hu2, hv2, hnp, hnp2, hna]
    · have hu3 : 3 ≤ n.primeFactorsList.length := by omega
      by_cases hv1 : (n + 2).primeFactorsList.length = 1
      · have hnp2 : (n + 2).Prime := hp2.mpr hv1
        have hna2 : ¬ A (n + 2) := fun h => by have := h.1; omega
        simp [hu2, hv1, hnp, hnp2, hna2]
      · have hnp2 : ¬ (n + 2).Prime := fun h => hv1 (hp2.mp h)
        by_cases hv2 : (n + 2).primeFactorsList.length = 2
        · have hna2 : ¬ A (n + 2) := fun h => by have := h.1; omega
          simp [hu2, hv2, hnp, hnp2, hna2, mul_comm]
        · have hv3 : 3 ≤ (n + 2).primeFactorsList.length := by omega
          by_cases ha1 : A n
          · by_cases ha2 : A (n + 2)
            · simp [hu2, hv2, hnp, hnp2, ha1, ha2]
            · have hd2 := hkill2 hv3 ha2
              simp [hu2, hv2, hnp, hnp2, ha1, ha2, hd2]
          · have hd1 := hkill1 hu3 ha1
            simp [hu2, hv2, hnp, hnp2, ha1, hd1]

/- Section 4: Unified Sieve Bound for Shifted Semiprimes (`c = 2` and `c = -2`) -/

private lemma card_prime_squares_le (x : ℕ) :
    ((Ioc x (2 * x + 2)).filter fun m => ∃ p : ℕ, p.Prime ∧ m = p * p).card ≤
      Nat.sqrt (2 * x + 2) + 1 := by
  have hsub : ((Ioc x (2 * x + 2)).filter fun m => ∃ p : ℕ, p.Prime ∧ m = p * p) ⊆
      (range (Nat.sqrt (2 * x + 2) + 1)).image (fun p => p * p) := by
    intro m hm
    obtain ⟨hmI, p, _, rfl⟩ := mem_filter.mp hm
    refine mem_image.mpr ⟨p, mem_range.mpr ?_, rfl⟩
    have hle : p ≤ Nat.sqrt (2 * x + 2) := Nat.le_sqrt.mpr (mem_Ioc.mp hmI).2
    omega
  calc
    ((Ioc x (2 * x + 2)).filter fun m => ∃ p : ℕ, p.Prime ∧ m = p * p).card
        ≤ ((range (Nat.sqrt (2 * x + 2) + 1)).image (fun p => p * p)).card := Finset.card_le_card hsub
    _ ≤ (range (Nat.sqrt (2 * x + 2) + 1)).card := Finset.card_image_le
    _ = Nat.sqrt (2 * x + 2) + 1 := Finset.card_range _

private lemma card_shifted_semiprimes_le {x z : ℕ} {s : ℝ} {c : ℤ}
    (hx : 3 ≤ x) (hs : 1 / 4 < s) (hs2 : s < 1 / 2)
    (hL4 : 4 ≤ Real.log (x : ℝ)) (hz1 : 1 ≤ z)
    (hz_lt : Real.log (z : ℝ) < s * Real.log (x : ℝ)) (hc : c = 2 ∨ c = -2) :
    let L := Real.log (x : ℝ)
    let Mset := (Ioc x (2 * x + 2)).filter fun m =>
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ m = p * q ∧
        s * L < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ L / 2 + 1) ∧
      (∀ r ∈ Icc 1 z, r.Prime → Odd r → ¬ (r : ℤ) ∣ ((m : ℤ) + c))
    (Mset.card : ℝ) ≤
      (12 * (x : ℝ) / Gval z) * ((1 / 2 - s) + 13 / L) +
        ((Nat.sqrt (2 * x + 2) + 1 : ℕ) : ℝ) * (z : ℝ) ^ 4 := by
  intro L Mset
  have hLpos : 0 < L := by linarith
  have hGpos : 0 < Gval z := by linarith [one_le_Gval hz1]
  let Pband := (primeBand x s (1 / 2 + 1 / L)).filter (· ≤ Nat.sqrt (2 * x + 2))
  let Qset (p : ℕ) := (Ioc (x / p) ((2 * x + 2) / p)).filter fun q : ℕ =>
    ∀ r ∈ Icc 1 z, r.Prime → Odd r → ¬ (r : ℤ) ∣ (q : ℤ) * ((p : ℤ) * (q : ℤ) + c)
  have hsub : Mset ⊆ Pband.biUnion fun p => (Qset p).image fun q => p * q := by
    intro m hm
    obtain ⟨hmI, ⟨p, q, hp, hq, hpq, rfl, hlp_lo, hlp_hi⟩, hrough⟩ := mem_filter.mp hm
    obtain ⟨hm_lo, hm_hi⟩ := mem_Ioc.mp hmI
    have hp_sq : p * p ≤ 2 * x + 2 := (Nat.mul_le_mul_left p hpq.le).trans hm_hi
    have hp_mem : p ∈ Pband := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, ?_⟩, hp, hlp_lo, ?_⟩,
        Nat.le_sqrt.mpr hp_sq⟩
      · have : p < x := by nlinarith [hp.two_le]
        omega
      · have : (1 / 2 + 1 / L) * L = L / 2 + 1 := by field_simp [hLpos.ne']
        linarith
    have hq_mem : q ∈ Qset p := by
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm]; exact hm_lo)
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact hm_hi)
      · intro r hr hpr hrodd hdvd
        rcases prime_dvd_mul_int hpr hdvd with hrq | hrm
        · have hrqN : r ∣ q := Int.ofNat_dvd.mp hrq
          have hrq_eq : r = q := ((Nat.dvd_prime hq).mp hrqN).resolve_left hpr.ne_one
          have hrz : r ≤ z := (mem_Icc.mp hr).2
          have hlogq : Real.log (q : ℝ) ≤ Real.log (z : ℝ) := by
            rw [← hrq_eq]
            exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hrz)
          have hlogpq : Real.log (p : ℝ) < Real.log (q : ℝ) :=
            Real.log_lt_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpq)
          linarith
        · exact hrough r hr hpr hrodd (by push_cast; exact hrm)
    exact mem_biUnion.mpr ⟨p, hp_mem, mem_image.mpr ⟨q, hq_mem, rfl⟩⟩
  have hcard1 : (Mset.card : ℝ) ≤ ∑ p ∈ Pband, ((Qset p).card : ℝ) := by
    calc
      (Mset.card : ℝ)
          ≤ ((Pband.biUnion fun p => (Qset p).image fun q => p * q).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
      _ ≤ (∑ p ∈ Pband, ((Qset p).image fun q => p * q).card : ℕ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ = ∑ p ∈ Pband, (((Qset p).image fun q => p * q).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ p ∈ Pband, ((Qset p).card : ℝ) :=
            Finset.sum_le_sum fun p _ => by exact_mod_cast Finset.card_image_le
  have hterm : ∀ p ∈ Pband, ((Qset p).card : ℝ) ≤
      (3 * (x : ℝ) / Gval z) * (1 / (p : ℝ)) + (z : ℝ) ^ 4 := by
    intro p hp
    obtain ⟨hpB, _⟩ := mem_filter.mp hp
    obtain ⟨_, hpr, hlp_lo, _⟩ := mem_filter.mp hpB
    have hzp : z < p := by
      by_contra hle; push Not at hle
      have hlogp : Real.log (p : ℝ) ≤ Real.log (z : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hle)
      linarith
    have hab : x / p ≤ (2 * x + 2) / p := Nat.div_le_div_right (by omega)
    have hsel := selberg_upper_2d hz1 hpr hzp hc hab
    have hlen_le : (((2 * x + 2) / p - x / p : ℕ) : ℝ) ≤ 3 * (x : ℝ) / (p : ℝ) := by
      have h1 : (2 * x + 2) / p - x / p ≤ (2 * x + 2) / p := Nat.sub_le _ _
      have h2 : (((2 * x + 2) / p : ℕ) : ℝ) ≤ ((2 * x + 2 : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
      have h3 : ((2 * x + 2 : ℕ) : ℝ) ≤ 3 * (x : ℝ) := by exact_mod_cast (by omega : 2 * x + 2 ≤ 3 * x)
      have h4 : (((2 * x + 2) / p - x / p : ℕ) : ℝ) ≤ (((2 * x + 2) / p : ℕ) : ℝ) := by
        exact_mod_cast h1
      exact h4.trans (h2.trans (div_le_div_of_nonneg_right h3 (Nat.cast_nonneg p)))
    have hdiv_le : (((2 * x + 2) / p - x / p : ℕ) : ℝ) / Gval z ≤
        (3 * (x : ℝ) / Gval z) * (1 / (p : ℝ)) := by
      calc
        (((2 * x + 2) / p - x / p : ℕ) : ℝ) / Gval z
            ≤ (3 * (x : ℝ) / (p : ℝ)) / Gval z := div_le_div_of_nonneg_right hlen_le hGpos.le
        _ = (3 * (x : ℝ) / Gval z) * (1 / (p : ℝ)) := by ring
    linarith
  have hPband_card : (Pband.card : ℝ) ≤ ((Nat.sqrt (2 * x + 2) + 1 : ℕ) : ℝ) := by
    have hsubP : Pband ⊆ range (Nat.sqrt (2 * x + 2) + 1) := by
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    exact_mod_cast (Finset.card_le_card hsubP).trans (by rw [Finset.card_range])
  have hinv_le : (∑ p ∈ Pband, (1 : ℝ) / (p : ℝ)) ≤ 4 * ((1 / 2 - s) + 13 / L) := by
    have h1 : (∑ p ∈ Pband, (1 : ℝ) / (p : ℝ)) ≤
        ∑ p ∈ primeBand x s (1 / 2 + 1 / L), (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    exact h1.trans (sum_inv_primeBand_le hx hs hs2 hL4)
  calc
    (Mset.card : ℝ)
        ≤ ∑ p ∈ Pband, ((3 * (x : ℝ) / Gval z) * (1 / (p : ℝ)) + (z : ℝ) ^ 4) :=
          hcard1.trans (Finset.sum_le_sum hterm)
    _ = (3 * (x : ℝ) / Gval z) * (∑ p ∈ Pband, (1 : ℝ) / (p : ℝ)) +
          (Pband.card : ℝ) * (z : ℝ) ^ 4 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (x : ℝ) / Gval z) * (4 * ((1 / 2 - s) + 13 / L)) +
          ((Nat.sqrt (2 * x + 2) + 1 : ℕ) : ℝ) * (z : ℝ) ^ 4 := by
          gcongr
    _ = (12 * (x : ℝ) / Gval z) * ((1 / 2 - s) + 13 / L) +
          ((Nat.sqrt (2 * x + 2) + 1 : ℕ) : ℝ) * (z : ℝ) ^ 4 := by ring

/- Section 5: Asymptotic Estimates and Final Assembly -/

private lemma Gval_lower_exp {L : ℝ} (hL : 200 ≤ L) :
    let z := ⌊Real.exp (L / 12)⌋₊
    1 ≤ z ∧ L ^ 2 / 9216 ≤ Gval z := by
  intro z
  have hexp12 : 16 ≤ Real.exp (L / 12) := by
    have h1 := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ L / 12) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    have h2 : (16 : ℝ) ≤ 1 + L / 12 + (L / 12) ^ 2 / 2 + (L / 12) ^ 3 / 6 := by nlinarith
    linarith
  have hz16 : 16 ≤ z := Nat.le_floor hexp12
  have hz1 : 1 ≤ z := by omega
  have hz_lo : Real.exp (L / 12) / 2 ≤ (z : ℝ) := by
    have hlt : Real.exp (L / 12) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    have hzR : (16 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz16
    linarith
  have hexp24 : 16 ≤ Real.exp (L / 24) := by
    have h1 := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ L / 24) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    have h2 : (16 : ℝ) ≤ 1 + L / 24 + (L / 24) ^ 2 / 2 + (L / 24) ^ 3 / 6 := by nlinarith
    linarith
  have hsqz_lo : Real.exp (L / 24) / 2 ≤ ((Nat.sqrt z : ℕ) : ℝ) + 1 := by
    have h1 : (z : ℝ) < (((Nat.sqrt z : ℕ) : ℝ) + 1) ^ 2 := by
      rw [sq]
      exact_mod_cast Nat.lt_succ_sqrt z
    have h2 : (Real.exp (L / 24) / 2) ^ 2 ≤ (z : ℝ) := by
      have he : Real.exp (L / 24) ^ 2 = Real.exp (L / 12) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith [he, hz_lo]
    nlinarith [Real.exp_pos (L / 24)]
  have hsqz_lo2 : Real.exp (L / 24) / 4 ≤ (Nat.sqrt z : ℝ) := by linarith
  have hsqz2 : 2 ≤ Nat.sqrt z := by
    have h4 : (4 : ℝ) ≤ (Nat.sqrt z : ℝ) := by linarith
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (Nat.sqrt z : ℝ))
  have hhalf_lo : Real.exp (L / 24) / 8 ≤ ((Nat.sqrt z / 2 : ℕ) : ℝ) + 1 := by
    have hmod : (Nat.sqrt z : ℝ) < 2 * (((Nat.sqrt z / 2 : ℕ) : ℝ) + 1) := by
      have : Nat.sqrt z < 2 * (Nat.sqrt z / 2 + 1) := by omega
      exact_mod_cast this
    linarith
  have hlog_lo : L / 48 ≤ Real.log (((Nat.sqrt z / 2 : ℕ) : ℝ) + 1) := by
    have h1 := Real.log_le_log (by positivity) hhalf_lo
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
    have hlog8 : Real.log (8 : ℝ) < 3 := by
      have : Real.log (8 : ℝ) = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
      linarith [log_two_lt]
    linarith
  have hharm := odd_harmonic_lower hsqz2
  have hG := Gval_ge_sq_odd_harmonic z
  have hlower : L / 96 ≤ ∑ u ∈ (Icc 1 (Nat.sqrt z)).filter Odd, (1 : ℝ) / (u : ℝ) := by linarith
  have hsq_le : (L / 96) ^ 2 ≤ Gval z :=
    (pow_le_pow_left₀ (by linarith) hlower 2).trans hG
  refine ⟨hz1, ?_⟩
  linarith [show (L / 96) ^ 2 = L ^ 2 / 9216 by ring]

private lemma error_tail_le {x : ℕ} {s : ℝ}
    (hx : 3 ≤ x) (hs : s < 1 / 2)
    (hL1 : 10368 ≤ Real.log (x : ℝ)) (hL2 : 72 / (1 / 2 - s) ≤ Real.log (x : ℝ)) :
    let L := Real.log (x : ℝ)
    let z := ⌊Real.exp (L / 12)⌋₊
    (((Nat.sqrt (2 * x + 2) + 1 : ℕ) : ℝ) * ((z : ℝ) ^ 4 + 1)) * L ^ 2 ≤ (1 / 2 - s) * (x : ℝ) := by
  intro L z
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hLpos : 0 < L := by linarith
  have hexpL : Real.exp L = (x : ℝ) := Real.exp_log hxpos
  have hz_le : (z : ℝ) ≤ Real.exp (L / 12) := Nat.floor_le (Real.exp_pos _).le
  have hz4_le : (z : ℝ) ^ 4 + 1 ≤ 2 * Real.exp (L / 3) := by
    have h1 : (z : ℝ) ^ 4 ≤ Real.exp (L / 12) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le 4
    have h2 : Real.exp (L / 12) ^ 4 = Real.exp (L / 3) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : (1 : ℝ) ≤ Real.exp (L / 3) := Real.one_le_exp (by linarith)
    linarith
  have hsqx_le : ((Nat.sqrt (2 * x + 2) + 1 : ℕ) : ℝ) ≤ 3 * Real.exp (L / 2) := by
    have h1 : (Nat.sqrt (2 * x + 2) : ℝ) ^ 2 ≤ 3 * (x : ℝ) := by
      have : Nat.sqrt (2 * x + 2) * Nat.sqrt (2 * x + 2) ≤ 2 * x + 2 := Nat.sqrt_le _
      have : Nat.sqrt (2 * x + 2) ^ 2 ≤ 3 * x := by rw [sq]; omega
      exact_mod_cast this
    have h2 : (2 * Real.exp (L / 2)) ^ 2 = 4 * (x : ℝ) := by
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (L / 2) = L by push_cast; ring, hexpL]
      norm_num
    have h3 : (Nat.sqrt (2 * x + 2) : ℝ) ≤ 2 * Real.exp (L / 2) := by
      nlinarith [Real.exp_pos (L / 2)]
    have h4 : (1 : ℝ) ≤ Real.exp (L / 2) := Real.one_le_exp (by linarith)
    push_cast
    linarith
  have hL2_le : L ^ 2 ≤ Real.exp (L / 12) := by
    have h1 := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ L / 12) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    have h2 : L ^ 2 ≤ (L / 12) ^ 3 / 6 := by nlinarith
    have h3 : 0 ≤ 1 + L / 12 + (L / 12) ^ 2 / 2 := by positivity
    linarith
  have hprod :
      (((Nat.sqrt (2 * x + 2) + 1 : ℕ) : ℝ) * ((z : ℝ) ^ 4 + 1)) * L ^ 2 ≤
        6 * Real.exp (11 * L / 12) := by
    have ha : (((Nat.sqrt (2 * x + 2) + 1 : ℕ) : ℝ) * ((z : ℝ) ^ 4 + 1)) ≤
        (3 * Real.exp (L / 2)) * (2 * Real.exp (L / 3)) :=
      mul_le_mul hsqx_le hz4_le (by positivity) (by positivity)
    have hb := mul_le_mul ha hL2_le (by positivity) (by positivity)
    have hexp_eq : (3 * Real.exp (L / 2)) * (2 * Real.exp (L / 3)) * Real.exp (L / 12) =
        6 * Real.exp (11 * L / 12) := by
      have : Real.exp (L / 2) * Real.exp (L / 3) * Real.exp (L / 12) = Real.exp (11 * L / 12) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linarith
    linarith
  have htail : 6 * Real.exp (11 * L / 12) ≤ (1 / 2 - s) * (x : ℝ) := by
    have hexp_split : Real.exp (11 * L / 12) * Real.exp (L / 12) = (x : ℝ) := by
      rw [← Real.exp_add, show 11 * L / 12 + L / 12 = L by ring, hexpL]
    have hlin : L / 12 ≤ Real.exp (L / 12) := by linarith [Real.add_one_le_exp (L / 12)]
    have h72 : 72 ≤ (1 / 2 - s) * L := by
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 / 2 - s)).mp hL2
      linarith
    have h6 : 6 ≤ (1 / 2 - s) * Real.exp (L / 12) := by nlinarith
    nlinarith [Real.exp_pos (11 * L / 12), hexp_split]
  exact hprod.trans htail

private lemma bound_U_set {x z : ℕ} {s t : ℝ} {c : ℤ}
    (hx : 3 ≤ x) (hs : 1 / 4 < s) (hst : s < t) (ht : t < 1 / 2)
    (hL1 : 10368 ≤ Real.log (x : ℝ)) (hL2 : 72 / (1 / 2 - s) ≤ Real.log (x : ℝ))
    (hc : c = 2 ∨ c = -2) (hz_def : z = ⌊Real.exp (Real.log (x : ℝ) / 12)⌋₊)
    (U : Finset ℕ) (f : ℕ → ℕ)
    (hinj : Set.InjOn f (U : Set ℕ))
    (hmap : ∀ n ∈ U,
      f n ∈ Ioc x (2 * x + 2) ∧
      (f n).primeFactorsList.length = 2 ∧
      Dfn (Real.log (x : ℝ)) s t (f n) ≠ 0 ∧
      Dfn (Real.log (x : ℝ)) s t n * Dfn (Real.log (x : ℝ)) s t (n + 2) ≤
        ((t - s) * Real.log (x : ℝ)) ^ 2 ∧
      (∀ r ∈ Icc 1 z, r.Prime → Odd r → ¬ (r : ℤ) ∣ (((f n : ℕ) : ℤ) + c))) :
    (∑ n ∈ U, Dfn (Real.log (x : ℝ)) s t n * Dfn (Real.log (x : ℝ)) s t (n + 2)) ≤
      221185 * (1 / 2 - s) * (t - s) ^ 2 * (x : ℝ) := by
  set L := Real.log (x : ℝ)
  have hLpos : 0 < L := by linarith
  have hL4 : 4 ≤ L := by linarith
  have hG := Gval_lower_exp (L := L) (by linarith)
  rw [← hz_def] at hG
  obtain ⟨hz1, hG_lo⟩ := hG
  have hz_lt : Real.log (z : ℝ) < s * L := by
    have h1 : Real.log (z : ℝ) ≤ L / 12 := by
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz1
      have hfloor : (z : ℝ) ≤ Real.exp (L / 12) := by
        rw [hz_def]; exact Nat.floor_le (Real.exp_pos _).le
      have := Real.log_le_log hz_pos hfloor
      rwa [Real.log_exp] at this
    nlinarith
  let Sq := (Ioc x (2 * x + 2)).filter fun m => ∃ p : ℕ, p.Prime ∧ m = p * p
  let Mset := (Ioc x (2 * x + 2)).filter fun m =>
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ m = p * q ∧
      s * L < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ L / 2 + 1) ∧
    (∀ r ∈ Icc 1 z, r.Prime → Odd r → ¬ (r : ℤ) ∣ ((m : ℤ) + c))
  have hcard_U : (U.card : ℝ) ≤ (Sq.card : ℝ) + (Mset.card : ℝ) := by
    have hsub : U.image f ⊆ Sq ∪ Mset := by
      intro m hm
      rcases mem_image.mp hm with ⟨n, hn, rfl⟩
      obtain ⟨hI, hlen, hne, _, hrough⟩ := hmap n hn
      obtain ⟨hm_lo, hm_hi⟩ := mem_Ioc.mp hI
      have hinfo := (Dfn_semiprime_info hx hs hst ht hm_lo hm_hi hlen).2.2 hne
      rcases hinfo.2 with hsq | hsp
      · exact mem_union_left Mset (mem_filter.mpr ⟨hI, hsq⟩)
      · exact mem_union_right Sq (mem_filter.mpr ⟨hI, hsp, hrough⟩)
    have h1 : U.card = (U.image f).card := (Finset.card_image_of_injOn hinj).symm
    have h2 : (U.image f).card ≤ Sq.card + Mset.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le Sq Mset)
    exact_mod_cast (h1 ▸ h2)
  have hSq := card_prime_squares_le x
  have hM := card_shifted_semiprimes_le hx hs (hst.trans ht) hL4 hz1 hz_lt hc
  have hGpos : 0 < Gval z := by linarith [one_le_Gval hz1]
  have h13 : 13 / L ≤ 1 / 2 - s := by
    have h72 : 72 / L ≤ 1 / 2 - s := by
      rw [div_le_iff₀ hLpos]
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 / 2 - s)).mp hL2
      linarith
    have : 13 / L ≤ 72 / L := div_le_div_of_nonneg_right (by norm_num) hLpos.le
    linarith
  have hmain_bound : (12 * (x : ℝ) / Gval z) * ((1 / 2 - s) + 13 / L) * L ^ 2 ≤
      221184 * (1 / 2 - s) * (x : ℝ) := by
    have hinvG : 1 / Gval z ≤ 9216 / L ^ 2 := by
      rw [div_le_div_iff₀ hGpos (by positivity)]
      linarith
    have h1 : 12 * (x : ℝ) / Gval z ≤ 12 * (x : ℝ) * (9216 / L ^ 2) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinvG (by positivity)
    have h2 : (1 / 2 - s) + 13 / L ≤ 2 * (1 / 2 - s) := by linarith
    have hnn_lhs : 0 ≤ (1 / 2 - s) + 13 / L := by
      have : 0 ≤ 13 / L := by positivity
      linarith [hst.trans ht]
    have h3 : (12 * (x : ℝ) / Gval z) * ((1 / 2 - s) + 13 / L) ≤
        (12 * (x : ℝ) * (9216 / L ^ 2)) * (2 * (1 / 2 - s)) :=
      mul_le_mul h1 h2 hnn_lhs (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg L)
    have heq : (12 * (x : ℝ) * (9216 / L ^ 2)) * (2 * (1 / 2 - s)) * L ^ 2 =
        221184 * (1 / 2 - s) * (x : ℝ) := by field_simp [hLpos.ne']; ring
    linarith
  have herr_bound :
      (((Nat.sqrt (2 * x + 2) + 1 : ℕ) : ℝ) * ((z : ℝ) ^ 4 + 1)) * L ^ 2 ≤
        (1 / 2 - s) * (x : ℝ) := by
    rw [hz_def]
    exact error_tail_le hx (hst.trans ht) hL1 hL2
  have hcard_L2 : (U.card : ℝ) * L ^ 2 ≤ 221185 * (1 / 2 - s) * (x : ℝ) := by
    have hSqR : (Sq.card : ℝ) ≤ ((Nat.sqrt (2 * x + 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hSq
    have hcomb : (U.card : ℝ) ≤
        (12 * (x : ℝ) / Gval z) * ((1 / 2 - s) + 13 / L) +
          ((Nat.sqrt (2 * x + 2) + 1 : ℕ) : ℝ) * ((z : ℝ) ^ 4 + 1) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcomb (sq_nonneg L)
    rw [add_mul] at hmul
    linarith
  calc
    (∑ n ∈ U, Dfn L s t n * Dfn L s t (n + 2))
        ≤ ∑ _n ∈ U, ((t - s) * L) ^ 2 := Finset.sum_le_sum fun n hn => (hmap n hn).2.2.2.1
    _ = (t - s) ^ 2 * ((U.card : ℝ) * L ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (t - s) ^ 2 * (221185 * (1 / 2 - s) * (x : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard_L2 (sq_nonneg _)
    _ = 221185 * (1 / 2 - s) * (t - s) ^ 2 * (x : ℝ) := by ring

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R1.H3 := by
  refine ⟨500000, by norm_num, fun s t hs hst ht => ?_⟩
  have hL_tend : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3,
    hL_tend.eventually_ge_atTop (max 10368 (72 / (1 / 2 - s)))] with x hx3 hLbig
  intro L O C D S E A G
  have hL1 : 10368 ≤ L := le_trans (le_max_left _ _) hLbig
  have hL2 : 72 / (1 / 2 - s) ≤ L := le_trans (le_max_right _ _) hLbig
  have hLpos : 0 < L := by linarith
  have hD_eq : D = Dfn L s t := rfl
  let z := ⌊Real.exp (L / 12)⌋₊
  have hz_lt : Real.log (z : ℝ) < s * L := by
    have hz1 := (Gval_lower_exp (L := L) (by linarith)).1
    have h1 : Real.log (z : ℝ) ≤ L / 12 := by
      have := Real.log_le_log (by exact_mod_cast hz1) (Nat.floor_le (Real.exp_pos _).le)
      rwa [Real.log_exp] at this
    nlinarith
  let U₁ := O.filter fun n =>
    n.primeFactorsList.length = 2 ∧ D n ≠ 0 ∧
    ((n + 2).Prime ∨ ((n + 2).primeFactorsList.length = 2 ∧ D (n + 2) ≠ 0))
  let U₂ := O.filter fun n =>
    n.Prime ∧ (n + 2).primeFactorsList.length = 2 ∧ D (n + 2) ≠ 0
  have hdecomp := pointwise_decomp hx3 hs hst ht
  dsimp only at hdecomp
  have hU1 : (∑ n ∈ U₁, Dfn L s t n * Dfn L s t (n + 2)) ≤
      221185 * (1 / 2 - s) * (t - s) ^ 2 * (x : ℝ) := by
    refine bound_U_set hx3 hs hst ht hL1 hL2 (Or.inl rfl) rfl U₁ id
      (fun _ _ _ _ h => h) ?_
    intro n hn
    obtain ⟨hnO, hlen1, hne1, hpart2⟩ := mem_filter.mp hn
    obtain ⟨hn_lo, hn_hi⟩ := mem_Ioc.mp (mem_filter.mp hnO).1
    have hinfo1 := Dfn_semiprime_info hx3 hs hst ht hn_lo (by omega) hlen1
    have hbd2 : 0 ≤ Dfn L s t (n + 2) ∧ Dfn L s t (n + 2) ≤ (t - s) * L ∧
        ∀ r ∈ (n + 2).primeFactors, s * L < Real.log (r : ℝ) := by
      rcases hpart2 with hpr2 | ⟨hlen2, hne2⟩
      · rw [Dfn_prime hx3 (by linarith) hst ht (by omega) hpr2]
        refine ⟨by nlinarith, le_rfl, fun r hr => ?_⟩
        rw [hpr2.primeFactors, mem_singleton] at hr
        subst hr
        have hlog : L < Real.log ((n + 2 : ℕ) : ℝ) :=
          Real.log_lt_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast (by omega : x < n + 2))
        nlinarith
      · have hinfo2 := Dfn_semiprime_info hx3 hs hst ht (by omega) (by omega) hlen2
        exact ⟨hinfo2.1, hinfo2.2.1, (hinfo2.2.2 hne2).1⟩
    refine ⟨mem_Ioc.mpr ⟨hn_lo, by dsimp only [id]; omega⟩, hlen1, hne1, ?_, ?_⟩
    · have hprod := mul_le_mul hinfo1.2.1 hbd2.2.1 hbd2.1 (by nlinarith)
      linarith [show ((t - s) * L) * ((t - s) * L) = ((t - s) * L) ^ 2 by ring]
    · intro r hr hpr _ hdvd
      have hdvdN : r ∣ n + 2 := by
        have : ((r : ℕ) : ℤ) ∣ (((n + 2 : ℕ) : ℤ)) := by push_cast; exact hdvd
        exact Int.ofNat_dvd.mp this
      have hmem : r ∈ (n + 2).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr, hdvdN, by omega⟩
      have hgt := hbd2.2.2 r hmem
      have hrz : r ≤ z := (mem_Icc.mp hr).2
      have hle : Real.log (r : ℝ) ≤ Real.log (z : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hrz)
      linarith
  have hU2 : (∑ n ∈ U₂, Dfn L s t n * Dfn L s t (n + 2)) ≤
      221185 * (1 / 2 - s) * (t - s) ^ 2 * (x : ℝ) := by
    refine bound_U_set hx3 hs hst ht hL1 hL2 (Or.inr rfl) rfl U₂ (fun n => n + 2)
      (fun a _ b _ h => by dsimp only at h; omega) ?_
    intro n hn
    obtain ⟨hnO, hpr1, hlen2, hne2⟩ := mem_filter.mp hn
    obtain ⟨hn_lo, hn_hi⟩ := mem_Ioc.mp (mem_filter.mp hnO).1
    have hD1 := Dfn_prime hx3 (by linarith) hst ht hn_lo hpr1
    have hinfo2 := Dfn_semiprime_info hx3 hs hst ht (by omega) (by omega) hlen2
    refine ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hlen2, hne2, ?_, ?_⟩
    · rw [hD1]
      have hprod := mul_le_mul_of_nonneg_left hinfo2.2.1 (by nlinarith : 0 ≤ (t - s) * L)
      linarith [show ((t - s) * L) * ((t - s) * L) = ((t - s) * L) ^ 2 by ring]
    · intro r hr hpr _ hdvd
      have hdvdN : r ∣ n := by
        have : ((r : ℕ) : ℤ) ∣ (n : ℤ) := by
          have heq : (((n + 2 : ℕ) : ℤ) + (-2)) = (n : ℤ) := by push_cast; ring
          rwa [heq] at hdvd
        exact Int.ofNat_dvd.mp this
      have hreq : r = n := ((Nat.dvd_prime hpr1).mp hdvdN).resolve_left hpr.ne_one
      have hrz : r ≤ z := (mem_Icc.mp hr).2
      have hle : Real.log (n : ℝ) ≤ Real.log (z : ℝ) := by
        rw [← hreq]
        exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hrz)
      have hgt : L < Real.log (n : ℝ) :=
        Real.log_lt_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hn_lo)
      nlinarith
  have hx_nn : 0 ≤ (1 / 2 - s) * (t - s) ^ 2 * (x : ℝ) := by
    have h1 : 0 < 1 / 2 - s := by linarith
    positivity
  change (∑ n ∈ G, D n * D (n + 2)) - (∑ n ∈ E, D n * D (n + 2)) +
      (∑ n ∈ O, S (n + 2) * D n) + (∑ n ∈ O, S n * D (n + 2)) =
    (∑ n ∈ U₁, Dfn L s t n * Dfn L s t (n + 2)) +
      ∑ n ∈ U₂, Dfn L s t n * Dfn L s t (n + 2) at hdecomp
  linarith [hdecomp, hU1, hU2, hx_nn]

