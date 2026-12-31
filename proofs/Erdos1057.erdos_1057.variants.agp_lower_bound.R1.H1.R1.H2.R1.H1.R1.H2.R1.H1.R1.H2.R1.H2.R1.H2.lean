import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2

open Finset Real Filter ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

-- ============================================================================
-- Section 1: Elementary arithmetic, harmonic, and tail-sum bounds
-- ============================================================================

private lemma moebius_sq_eq_one_of_sqf {k : ℕ} (hk : Squarefree k) : (μ k) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hk, ← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma abs_moebius_eq_one_of_sqf {k : ℕ} (hk : Squarefree k) : |μ k| = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hk, abs_pow, abs_neg, abs_one, one_pow]

private lemma harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · simp
    · have hm : 1 ≤ m' + 1 := by omega
      have hIcc : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m' + 2 ∉ Finset.Icc 1 (m' + 1) := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hstep : (1 : ℝ) / ((m' + 2 : ℕ) : ℝ) ≤
          Real.log ((m' + 2 : ℕ) : ℝ) - Real.log ((m' + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
        have hdiff : ((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ) - 1 =
            -((1 : ℝ) / ((m' + 2 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hm]

private lemma harmonic_Ioc_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Ioc a b, (1 : ℝ) / (m : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b with
  | zero => omega
  | succ m ih =>
    by_cases hma : m < a
    · have heq : m + 1 = a := by omega
      rw [heq, Finset.Ioc_self, Finset.sum_empty]
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      rw [div_self ha_pos.ne', Real.log_one]
    · have ham : a ≤ m := by omega
      have hIoc : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Ioc a m := by simp
      rw [hIoc, Finset.sum_insert hnotmem]
      have hposa : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      have hposm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hposm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
          Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hposm hposm1)
        rw [Real.log_div hposm.ne' hposm1.ne'] at hlog
        have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      have hlogeq : Real.log ((m : ℝ) / (a : ℝ)) + (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) =
          Real.log (((m + 1 : ℕ) : ℝ) / (a : ℝ)) := by
        rw [Real.log_div hposm.ne' hposa.ne', Real.log_div hposm1.ne' hposa.ne']
        ring
      linarith [ih ham, hstep, hlogeq]

private lemma totient_sq_ge_of_odd_sqf : ∀ d : ℕ, Squarefree d → ¬ 2 ∣ d → d ≤ (Nat.totient d) ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hsq hodd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
    by_cases hd1 : d = 1
    · subst hd1; simp
    · set p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd1
      have hpd : p ∣ d := Nat.minFac_dvd d
      have hp_ne2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpd
        exact hodd hpd
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      set k := d / p
      have hpk : p * k = d := Nat.mul_div_cancel' hpd
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (by rwa [hpk] : 0 < p * k)
      have hk_lt : k < d := by
        have : 1 * k < p * k := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
        linarith
      have hk_sq : Squarefree k := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
      have hk_odd : ¬ 2 ∣ k := fun h => hodd (h.trans (Nat.div_dvd_of_dvd hpd))
      have hcop : Nat.Coprime p k := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hg : Nat.gcd p k * Nat.gcd p k ∣ d := by
          have h1 := mul_dvd_mul (Nat.gcd_dvd_left p k) (Nat.gcd_dvd_right p k)
          rwa [hpk] at h1
        exact Nat.isUnit_iff.mp (hsq _ hg)
      have hk_ih : k ≤ (Nat.totient k) ^ 2 := ih k hk_lt hk_sq hk_odd
      have hp_le : p ≤ (Nat.totient p) ^ 2 := by
        rw [Nat.totient_prime hp]
        have : p = (p - 1) + 1 := by omega
        nlinarith
      have hphi_mul : Nat.totient d = Nat.totient p * Nat.totient k := by
        rw [← hpk, Nat.totient_mul hcop]
      rw [hphi_mul, mul_pow, ← hpk]
      exact Nat.mul_le_mul hp_le hk_ih

private lemma two_mul_totient_sq_ge_of_sqf {d : ℕ} (hsq : Squarefree d) :
    d ≤ 2 * (Nat.totient d) ^ 2 := by
  by_cases h2 : 2 ∣ d
  · set k := d / 2
    have h2k : 2 * k = d := Nat.mul_div_cancel' h2
    have hk_sq : Squarefree k := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd h2)
    have hk_odd : ¬ 2 ∣ k := by
      intro h2k'
      have h4 : 2 * 2 ∣ d := by
        rw [← h2k]
        exact mul_dvd_mul_left 2 h2k'
      exact (show ¬ IsUnit (2 : ℕ) by decide) (hsq 2 h4)
    have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr hk_odd
    have hphi : Nat.totient d = Nat.totient k := by
      rw [← h2k, Nat.totient_mul hcop, Nat.totient_two, one_mul]
    rw [hphi, ← h2k]
    exact Nat.mul_le_mul_left 2 (totient_sq_ge_of_odd_sqf k hk_sq hk_odd)
  · have h := totient_sq_ge_of_odd_sqf d hsq h2
    omega

private lemma sum_inv_sqrt_diff_le_one (B : ℕ) :
    ∑ d ∈ Finset.Icc 2 B, ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ)) ≤ 1 := by
  induction B with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < 1
    · have : Finset.Icc 2 (m + 1) = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [this, Finset.sum_empty]
      norm_num
    · have htel : ∀ k : ℕ, ∑ d ∈ Finset.Icc 2 (k + 1),
          ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ)) =
          1 - (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ j ihj =>
          have hIcc : Finset.Icc 2 (j + 2) = insert (j + 2) (Finset.Icc 2 (j + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : j + 2 ∉ Finset.Icc 2 (j + 1) := by simp
          rw [hIcc, Finset.sum_insert hnot, ihj]
          have hsub : j + 2 - 1 = j + 1 := by omega
          rw [hsub]
          ring
      rw [htel m]
      have hnn : (0 : ℝ) ≤ (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma sum_inv_mul_totient_sqf_le (B : ℕ) :
    ∑ d ∈ (Finset.Icc 1 B).filter Squarefree, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤ 5 := by
  by_cases hB0 : B = 0
  · subst hB0; simp
  have h1B : 1 ≤ B := by omega
  have hpart : (Finset.Icc 1 B).filter Squarefree =
      insert 1 ((Finset.Icc 2 B).filter Squarefree) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hsq⟩
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · exact Or.inr ⟨⟨by omega, h2⟩, hsq⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hsq⟩)
      · exact ⟨⟨le_rfl, h1B⟩, squarefree_one⟩
      · exact ⟨⟨by omega, h2⟩, hsq⟩
  have hnot1 : 1 ∉ (Finset.Icc 2 B).filter Squarefree := by simp
  rw [hpart, Finset.sum_insert hnot1]
  simp only [Nat.cast_one, Nat.totient_one, mul_one, div_one]
  have hstep : ∀ d ∈ (Finset.Icc 2 B).filter Squarefree,
      (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
        3 * ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ)) := by
    intro d hd
    obtain ⟨hdIcc, hdsq⟩ := Finset.mem_filter.mp hd
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hdIcc).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hdm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
    have hs_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hsm1_pos : 0 < Real.sqrt ((d - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hdm1_pos
    have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (show 0 < d by omega)
    have h2phi : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) ^ 2 := by
      exact_mod_cast two_mul_totient_sq_ge_of_sqf hdsq
    have hsqrt_le : Real.sqrt (d : ℝ) ≤ (3 / 2 : ℝ) * (Nat.totient d : ℝ) := by
      have hsq1 : (d : ℝ) ≤ ((3 / 2 : ℝ) * (Nat.totient d : ℝ)) ^ 2 := by nlinarith
      calc Real.sqrt (d : ℝ)
          ≤ Real.sqrt (((3 / 2 : ℝ) * (Nat.totient d : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq1
        _ = (3 / 2 : ℝ) * (Nat.totient d : ℝ) := Real.sqrt_sq (by positivity)
    have hdiff_eq : (1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ) =
        1 / (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
          (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ))) := by
      have hsub_sq : Real.sqrt (d : ℝ) ^ 2 - Real.sqrt ((d - 1 : ℕ) : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt hd_pos.le, Real.sq_sqrt hdm1_pos.le, Nat.cast_sub (by omega), Nat.cast_one]
        ring
      have hne1 : Real.sqrt ((d - 1 : ℕ) : ℝ) ≠ 0 := hsm1_pos.ne'
      have hne2 : Real.sqrt (d : ℝ) ≠ 0 := hs_pos.ne'
      have hne3 : Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      nlinarith
    have hden_le : Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
        (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) ≤
        3 * ((d : ℝ) * (Nat.totient d : ℝ)) := by
      have hle_s : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show d - 1 ≤ d by omega))
      have hsq_d : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      calc Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
            (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ))
          ≤ Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) + Real.sqrt (d : ℝ)) := by
            gcongr
        _ = 2 * (d : ℝ) * Real.sqrt (d : ℝ) := by rw [hsq_d]; ring
        _ ≤ 2 * (d : ℝ) * ((3 / 2 : ℝ) * (Nat.totient d : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = 3 * ((d : ℝ) * (Nat.totient d : ℝ)) := by ring
    rw [hdiff_eq]
    have hden_pos : 0 < Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
        (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) := by positivity
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hden_pos]
    linarith
  have hsub : (Finset.Icc 2 B).filter Squarefree ⊆ Finset.Icc 2 B := Finset.filter_subset _ _
  have hnn : ∀ d ∈ Finset.Icc 2 B,
      0 ≤ (1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ) := by
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
    have hle : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show d - 1 ≤ d by omega))
    have hdiv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hdm1_pos) hle
    linarith
  calc 1 + ∑ d ∈ (Finset.Icc 2 B).filter Squarefree, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))
      ≤ 1 + ∑ d ∈ (Finset.Icc 2 B).filter Squarefree,
          3 * ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ)) := by
        linarith [Finset.sum_le_sum hstep]
    _ = 1 + 3 * ∑ d ∈ (Finset.Icc 2 B).filter Squarefree,
          ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 1 + 3 * ∑ d ∈ Finset.Icc 2 B,
          ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ)) := by
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun d hd _ => hnn d hd
        linarith
    _ ≤ 1 + 3 * 1 := by linarith [sum_inv_sqrt_diff_le_one B]
    _ ≤ 5 := by norm_num

private lemma sum_inv_totient_sqf_Ioc_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ r ∈ (Finset.Ioc A B).filter Squarefree, (1 : ℝ) / (Nat.totient r : ℝ) ≤
      5 * (1 + Real.log ((B : ℝ) / (A : ℝ))) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hBA_ge1 : (1 : ℝ) ≤ (B : ℝ) / (A : ℝ) := (one_le_div hA_pos).mpr (by exact_mod_cast hAB)
  have hlogBA_nn : 0 ≤ Real.log ((B : ℝ) / (A : ℝ)) := Real.log_nonneg hBA_ge1
  let Rset := (Finset.Ioc A B).filter Squarefree
  let Dset := (Finset.Icc 1 B).filter Squarefree
  have hexp : ∀ r ∈ Rset,
      (1 : ℝ) / (Nat.totient r : ℝ) =
        ∑ d ∈ Dset, if d ∣ r then (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) *
          ((1 : ℝ) / ((r / d : ℕ) : ℝ)) else 0 := by
    intro r hr
    obtain ⟨hrIoc, hrsq⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrA, hrB⟩ := Finset.mem_Ioc.mp hrIoc
    have hr_pos : 0 < r := by omega
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have hdiv_eq : r.divisors = Dset.filter (fun d => d ∣ r) := by
      ext d
      simp only [Dset, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨hdr, _⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdr hr_pos
        exact ⟨⟨⟨hd_pos, (Nat.le_of_dvd hr_pos hdr).trans hrB⟩, hrsq.squarefree_of_dvd hdr⟩, hdr⟩
      · rintro ⟨_, hdr⟩
        exact ⟨hdr, hr_pos.ne'⟩
    have hsum_d := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.sum_inv_totient_divisors_of_squarefree hrsq
    rw [← Finset.sum_filter, ← hdiv_eq]
    have hterm : ∀ d ∈ r.divisors,
        (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) * ((1 : ℝ) / ((r / d : ℕ) : ℝ)) =
        ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
      intro d hd
      have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
      have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdr
      have hmul_r : (d : ℝ) * ((r / d : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hmul
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hdr hr_pos).ne'
      have hq_ne : ((r / d : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hr_pos hdr) (Nat.pos_of_dvd_of_pos hdr hr_pos)).ne'
      have hphi_ne : (Nat.totient d : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hdr hr_pos)).ne'
      rw [← hmul_r]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_d]
    field_simp
  have hswap : ∑ r ∈ Rset, (1 : ℝ) / (Nat.totient r : ℝ) =
      ∑ d ∈ Dset, ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
        ∑ r ∈ Rset.filter (fun r => d ∣ r), (1 : ℝ) / ((r / d : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
  rw [hswap]
  have hinner_le : ∀ d ∈ Dset,
      ∑ r ∈ Rset.filter (fun r => d ∣ r), (1 : ℝ) / ((r / d : ℕ) : ℝ) ≤
        1 + Real.log ((B : ℝ) / (A : ℝ)) := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_le_B : d ≤ B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have himg_sub : (Rset.filter (fun r => d ∣ r)).image (fun r => r / d) ⊆ Finset.Ioc (A / d) (B / d) := by
      intro m hm
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hrR, hdr⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrA, hrB⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hrR).1
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hrB⟩
      have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdr
      have hle : d * (A / d) ≤ A := Nat.mul_div_le A d
      by_contra! hle'
      have := Nat.mul_le_mul_left d hle'
      omega
    have hinj : Set.InjOn (fun r => r / d) (↑(Rset.filter (fun r => d ∣ r)) : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2
      rw [heq] at h1
      exact h1.symm.trans h2
    have hsum_eq : ∑ r ∈ Rset.filter (fun r => d ∣ r), (1 : ℝ) / ((r / d : ℕ) : ℝ) =
        ∑ m ∈ (Rset.filter (fun r => d ∣ r)).image (fun r => r / d), (1 : ℝ) / (m : ℝ) :=
      (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) hinj).symm
    rw [hsum_eq]
    refine (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity).trans ?_
    by_cases hdA : d ≤ A
    · have ha1 : 1 ≤ A / d := Nat.div_pos hdA hd_pos
      have hab : A / d ≤ B / d := Nat.div_le_div_right hAB
      refine (harmonic_Ioc_le ha1 hab).trans ?_
      have had_pos : (0 : ℝ) < ((A / d : ℕ) : ℝ) := by exact_mod_cast ha1
      have hbd_pos : (0 : ℝ) < ((B / d : ℕ) : ℝ) := by exact_mod_cast (show 0 < B / d by omega)
      have hratio : ((B / d : ℕ) : ℝ) / ((A / d : ℕ) : ℝ) ≤ 2 * ((B : ℝ) / (A : ℝ)) := by
        have h1 : (B / d : ℕ) * d ≤ B := Nat.div_mul_le_self B d
        have h2 : A < (A / d + 1) * d := by
          have := Nat.div_add_mod A d
          have := Nat.mod_lt A hd_pos
          nlinarith
        have h3 : A ≤ 2 * (A / d) * d := by nlinarith
        have h1r : ((B / d : ℕ) : ℝ) * (d : ℝ) ≤ (B : ℝ) := by exact_mod_cast h1
        have h3r : (A : ℝ) ≤ 2 * ((A / d : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast h3
        have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        rw [div_le_iff₀ had_pos]
        have hmul_le : ((B / d : ℕ) : ℝ) * (d : ℝ) * (A : ℝ) ≤
            (B : ℝ) * (2 * ((A / d : ℕ) : ℝ) * (d : ℝ)) :=
          mul_le_mul h1r h3r hA_pos.le (by positivity)
        have hstep : ((B / d : ℕ) : ℝ) * (A : ℝ) ≤ 2 * (B : ℝ) * ((A / d : ℕ) : ℝ) := by
          nlinarith
        have := (le_div_iff₀ hA_pos).mpr hstep
        linarith [show 2 * ((B : ℝ) / (A : ℝ)) * ((A / d : ℕ) : ℝ) =
          2 * (B : ℝ) * ((A / d : ℕ) : ℝ) / (A : ℝ) by ring]
      have hlog_le : Real.log (((B / d : ℕ) : ℝ) / ((A / d : ℕ) : ℝ)) ≤
          Real.log (2 * ((B : ℝ) / (A : ℝ))) :=
        Real.log_le_log (div_pos hbd_pos had_pos) hratio
      rw [Real.log_mul (by norm_num) (div_pos hB_pos hA_pos).ne'] at hlog_le
      linarith [Real.log_two_lt_d9]
    · have ha0 : A / d = 0 := Nat.div_eq_of_lt (by omega)
      rw [ha0]
      by_cases hb0 : B / d = 0
      · rw [hb0, Finset.Ioc_self, Finset.sum_empty]
        linarith
      · have hb1 : 1 ≤ B / d := Nat.pos_of_ne_zero hb0
        have hIoc_eq : Finset.Ioc 0 (B / d) = Finset.Icc 1 (B / d) := by
          ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
        rw [hIoc_eq]
        refine (harmonic_le_one_add_log hb1).trans ?_
        have hbd_le : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / (A : ℝ) := by
          have h1 : (B / d) * A ≤ B := by
            calc (B / d) * A ≤ (B / d) * d := Nat.mul_le_mul_left _ (by omega)
              _ ≤ B := Nat.div_mul_le_self B d
          rw [le_div_iff₀ hA_pos]
          exact_mod_cast h1
        have hlog_le := Real.log_le_log (by exact_mod_cast hb1) hbd_le
        linarith
  calc ∑ d ∈ Dset, ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
          ∑ r ∈ Rset.filter (fun r => d ∣ r), (1 : ℝ) / ((r / d : ℕ) : ℝ)
      ≤ ∑ d ∈ Dset, ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
          (1 + Real.log ((B : ℝ) / (A : ℝ))) :=
        Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hinner_le d hd) (by positivity)
    _ = (∑ d ∈ Dset, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
          (1 + Real.log ((B : ℝ) / (A : ℝ))) := (Finset.sum_mul _ _ _).symm
    _ ≤ 5 * (1 + Real.log ((B : ℝ) / (A : ℝ))) :=
        mul_le_mul_of_nonneg_right (sum_inv_mul_totient_sqf_le B) (by linarith)

private lemma sum_inv_totient_divisors_sqf {M : ℕ} (hM : 1 ≤ M) :
    ∑ t ∈ M.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient t : ℝ) =
      (M : ℝ) / (Nat.totient M : ℝ) := by
  set rad : ℕ := ∏ p ∈ M.primeFactors, p
  have hrad_pos : 0 < rad := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hrad_sq : Squarefree rad := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hdvd => ?_
    have hnd : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) → ¬ (p * p ∣ ∏ q ∈ s, q) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ h
        simp only [Finset.prod_empty] at h
        have := Nat.le_of_dvd (by omega) h
        have := hp.two_le
        nlinarith
      | insert a s ha ih =>
        intro hs h
        rw [Finset.prod_insert ha] at h
        have ha_p : a.Prime := hs a (Finset.mem_insert_self a s)
        have hs_p : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
        by_cases hpa : p = a
        · subst hpa
          have h1 : p ∣ ∏ q ∈ s, q := (mul_dvd_mul_iff_left hp.pos.ne').mp h
          obtain ⟨q, hqs, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q => q)).mp h1
          have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hs_p q hqs)).mp hpq
          exact ha (heq ▸ hqs)
        · have hcop : Nat.Coprime (p * p) a := by
            have hc : Nat.Coprime p a := (Nat.coprime_primes hp ha_p).mpr hpa
            exact hc.mul_left hc
          exact ih hs_p (hcop.dvd_of_dvd_mul_left h)
    exact hnd M.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq) hdvd
  have hrad_pf : rad.primeFactors = M.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q => q)).mp hdvd
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hpq
      subst heq
      exact Nat.mem_primeFactors.mp hq
    · rintro ⟨hp, hdvd, hM0⟩
      refine ⟨hp, Finset.dvd_prod_of_mem (fun q => q) (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hM0⟩),
        hrad_pos.ne'⟩
  have hrad_dvd_M : rad ∣ M := by
    refine Finset.prod_primes_dvd M (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
    intro p hp
    exact Nat.dvd_of_mem_primeFactors hp
  have hdiv_eq : M.divisors.filter Squarefree = rad.divisors := by
    ext t
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨htM, _⟩, htsq⟩
      refine ⟨?_, hrad_pos.ne'⟩
      have ht_eq : ∏ p ∈ t.primeFactors, p = t := Nat.prod_primeFactors_of_squarefree htsq
      rw [← ht_eq]
      refine Finset.prod_dvd_prod_of_subset t.primeFactors M.primeFactors (fun p => p) ?_
      exact Nat.primeFactors_mono htM (by omega)
    · rintro ⟨htrad, _⟩
      exact ⟨⟨htrad.trans hrad_dvd_M, by omega⟩, hrad_sq.squarefree_of_dvd htrad⟩
  rw [hdiv_eq,
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.sum_inv_totient_divisors_of_squarefree hrad_sq,
    ← OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.prod_primeFactors_div_eq_div_totient hrad_pos,
    hrad_pf,
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.prod_primeFactors_div_eq_div_totient (by omega)]

private lemma nat_div_totient_le {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) / (Nat.totient M : ℝ) ≤ 6 * (1 + Real.log (M : ℝ)) := by
  rw [← sum_inv_totient_divisors_sqf hM]
  have hsub : M.divisors.filter Squarefree ⊆ insert 1 ((Finset.Ioc 1 M).filter Squarefree) := by
    intro t ht
    obtain ⟨htd, htsq⟩ := Finset.mem_filter.mp ht
    have htM : t ∣ M := Nat.dvd_of_mem_divisors htd
    have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htM (by omega)
    have ht_le : t ≤ M := Nat.le_of_dvd (by omega) htM
    by_cases ht1 : t = 1
    · subst ht1; exact Finset.mem_insert_self 1 _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, ht_le⟩, htsq⟩)
  have hnot1 : 1 ∉ (Finset.Ioc 1 M).filter Squarefree := by simp
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun t : ℕ => (1 : ℝ) / (Nat.totient t : ℝ)) hsub fun _ _ _ => by positivity
  rw [Finset.sum_insert hnot1, Nat.totient_one, Nat.cast_one, div_one] at hle
  have htail := sum_inv_totient_sqf_Ioc_le (A := 1) (B := M) le_rfl hM
  simp only [Nat.cast_one, div_one] at htail
  have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  linarith

private lemma sum_inv_lcm_le_harmonic_cube {z : ℕ} {S' : Finset ℕ}
    (hS' : S' ⊆ Finset.Icc 1 z) :
    ∑ d₁ ∈ S', ∑ d₂ ∈ S', (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) ≤
      (∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / (k : ℝ)) ^ 3 := by
  let I := Finset.Icc 1 z
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
  have hS_pos : ∀ m ∈ S', 0 < m := fun m hm => (Finset.mem_Icc.mp (hS' hm)).1
  have hS_le : ∀ m ∈ S', m ≤ z := fun m hm => (Finset.mem_Icc.mp (hS' hm)).2
  have hlcm_eq : ∀ d₁ ∈ S', ∀ d₂ ∈ S',
      Nat.lcm d₁ d₂ = Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂) := by
    intro d₁ hd₁ d₂ hd₂
    have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ (hS_pos d₁ hd₁)
    have h1 : Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) = d₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
    have h2 : Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂) = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
    have hmul : Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ =
        Nat.gcd d₁ d₂ * (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂)) := by
      calc Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
        _ = (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂)) * (Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂)) := by
            rw [h1, h2]
        _ = Nat.gcd d₁ d₂ * (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hLHS : ∑ d₁ ∈ S', ∑ d₂ ∈ S', (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ p ∈ S' ×ˢ S', (1 : ℝ) / ((f p).1 * (f p).2.1 * (f p).2.2 : ℝ) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    rw [hlcm_eq d₁ hd₁ d₂ hd₂]
    dsimp only [f]; push_cast; rfl
  rw [hLHS]
  have himg_sub : (S' ×ˢ S').image f ⊆ I ×ˢ (I ×ˢ I) := by
    intro t ht
    obtain ⟨⟨d₁, d₂⟩, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hp
    have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ (hS_pos d₁ hd₁)
    have hg_le : Nat.gcd d₁ d₂ ≤ z :=
      (Nat.le_of_dvd (hS_pos d₁ hd₁) (Nat.gcd_dvd_left d₁ d₂)).trans (hS_le d₁ hd₁)
    have he1_pos : 0 < d₁ / Nat.gcd d₁ d₂ :=
      Nat.div_pos (Nat.le_of_dvd (hS_pos d₁ hd₁) (Nat.gcd_dvd_left d₁ d₂)) hg_pos
    have he2_pos : 0 < d₂ / Nat.gcd d₁ d₂ :=
      Nat.div_pos (Nat.le_of_dvd (hS_pos d₂ hd₂) (Nat.gcd_dvd_right d₁ d₂)) hg_pos
    have he1_le : d₁ / Nat.gcd d₁ d₂ ≤ z := (Nat.div_le_self _ _).trans (hS_le d₁ hd₁)
    have he2_le : d₂ / Nat.gcd d₁ d₂ ≤ z := (Nat.div_le_self _ _).trans (hS_le d₂ hd₂)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨he1_pos, he1_le⟩,
        Finset.mem_Icc.mpr ⟨he2_pos, he2_le⟩⟩⟩
  have hinj : Set.InjOn f (↑(S' ×ˢ S') : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    dsimp only [f] at heq
    have hg : Nat.gcd a₁ b₁ = Nat.gcd a₂ b₂ := congrArg Prod.fst heq
    have h1 : a₁ / Nat.gcd a₁ b₁ = a₂ / Nat.gcd a₂ b₂ := congrArg (fun t => t.2.1) heq
    have h2 : b₁ / Nat.gcd a₁ b₁ = b₂ / Nat.gcd a₂ b₂ := congrArg (fun t => t.2.2) heq
    have ha : a₁ = a₂ := by
      calc a₁ = Nat.gcd a₁ b₁ * (a₁ / Nat.gcd a₁ b₁) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ b₁)).symm
        _ = Nat.gcd a₂ b₂ * (a₂ / Nat.gcd a₂ b₂) := by rw [h1, hg]
        _ = a₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ b₂)
    have hb : b₁ = b₂ := by
      calc b₁ = Nat.gcd a₁ b₁ * (b₁ / Nat.gcd a₁ b₁) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ b₁)).symm
        _ = Nat.gcd a₂ b₂ * (b₂ / Nat.gcd a₂ b₂) := by rw [h2, hg]
        _ = b₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂ b₂)
    exact Prod.ext ha hb
  have hsum_img : ∑ p ∈ S' ×ˢ S', (1 : ℝ) / ((f p).1 * (f p).2.1 * (f p).2.2 : ℝ) =
      ∑ t ∈ (S' ×ˢ S').image f, (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) :=
    (Finset.sum_image (f := fun t : ℕ × ℕ × ℕ => (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))) hinj).symm
  rw [hsum_img]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg himg_sub
    (f := fun t : ℕ × ℕ × ℕ => (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)))
    (fun _ _ _ => by positivity)
  have hcube : ∑ t ∈ I ×ˢ (I ×ˢ I), (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) =
      (∑ k ∈ I, (1 : ℝ) / (k : ℝ)) ^ 3 := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    have hinner : ∀ g ∈ I, ∑ e₁ ∈ I, ∑ e₂ ∈ I, (1 : ℝ) / ((g : ℝ) * (e₁ : ℝ) * (e₂ : ℝ)) =
        ((1 : ℝ) / (g : ℝ)) * ((∑ k ∈ I, (1 : ℝ) / (k : ℝ)) * (∑ k ∈ I, (1 : ℝ) / (k : ℝ))) := by
      intro g _
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ => by ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    ring
  exact hle.trans_eq hcube

-- ============================================================================
-- Section 2: Universal Selberg weights and coprime quadratic form approximation
-- ============================================================================

private lemma selberg_lam_abs_le_one {z : ℕ} (hz : 1 ≤ z) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    ∀ m ∈ S, |lam m| ≤ 1 := by
  intro S G lam m hm
  have hS_pos : ∀ k ∈ S, 0 < k := fun k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hS_le : ∀ k ∈ S, k ≤ z := fun k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
  have hS_sq : ∀ k ∈ S, Squarefree k := fun k hk => (Finset.mem_filter.mp hk).2
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩
  have hG_pos : 0 < G := by
    have h1 : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ G :=
      Finset.single_le_sum (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ))
        (fun _ _ => by positivity) h1S
    simp only [Nat.totient_one, Nat.cast_one, div_one] at h1
    linarith
  have hm_pos : 0 < m := hS_pos m hm
  have hm_sq : Squarefree m := hS_sq m hm
  let Sm := S.filter (fun k => k ≤ z / m ∧ Nat.Coprime k m)
  have hlam_alt : lam m = ((μ m : ℤ) : ℝ) * (m : ℝ) / ((Nat.totient m : ℝ) * G) *
      ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) := by
    have hbij : ∑ r ∈ S.filter (fun r => m ∣ r),
        ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) =
        ∑ k ∈ Sm, ((μ m : ℤ) : ℝ) / (G * (Nat.totient m : ℝ)) * ((1 : ℝ) / (Nat.totient k : ℝ)) := by
      refine Finset.sum_nbij (fun r => r / m) ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hrS, hmr⟩ := Finset.mem_filter.mp hr
        have hr_sq := hS_sq r hrS
        have hr_le := hS_le r hrS
        have hk_pos : 0 < r / m := Nat.div_pos (Nat.le_of_dvd (hS_pos r hrS) hmr) hm_pos
        have hk_le_z : r / m ≤ z := (Nat.div_le_self r m).trans hr_le
        have hk_le_zm : r / m ≤ z / m := Nat.div_le_div_right hr_le
        have hk_sq : Squarefree (r / m) := hr_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hmr)
        have hk_cop_m : Nat.Coprime (r / m) m := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hg : Nat.gcd (r / m) m * Nat.gcd (r / m) m ∣ r := by
            have h1 := mul_dvd_mul (Nat.gcd_dvd_left (r / m) m) (Nat.gcd_dvd_right (r / m) m)
            rwa [Nat.div_mul_cancel hmr] at h1
          exact Nat.isUnit_iff.mp (hr_sq _ hg)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le_z⟩, hk_sq⟩,
          hk_le_zm, hk_cop_m⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        dsimp only at heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2
        rw [heq] at h1
        exact h1.symm.trans h2
      · intro k hk
        obtain ⟨hkS, hkle, hkcopm⟩ := Finset.mem_filter.mp hk
        have hmk_pos : 0 < m * k := Nat.mul_pos hm_pos (hS_pos k hkS)
        have hmk_le : m * k ≤ z := by
          have := (Nat.le_div_iff_mul_le hm_pos).mp hkle
          linarith
        have hmk_sq : Squarefree (m * k) :=
          (Nat.squarefree_mul hkcopm.symm).mpr ⟨hm_sq, hS_sq k hkS⟩
        refine ⟨m * k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hmk_pos, hmk_le⟩, hmk_sq⟩, dvd_mul_right m k⟩,
          Nat.mul_div_cancel_left k hm_pos⟩
      · intro r hr
        obtain ⟨hrS, hmr⟩ := Finset.mem_filter.mp hr
        set k := r / m
        have hmk : m * k = r := Nat.mul_div_cancel' hmr
        have hr_sq := hS_sq r hrS
        have hk_sq : Squarefree k := hr_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hmr)
        have hcop_mk : Nat.Coprime m k := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hg : Nat.gcd m k * Nat.gcd m k ∣ r := by
            have h1 := mul_dvd_mul (Nat.gcd_dvd_left m k) (Nat.gcd_dvd_right m k)
            rwa [hmk] at h1
          exact Nat.isUnit_iff.mp (hr_sq _ hg)
        have hmu_mul : μ r = μ m * μ k := by
          rw [← hmk]
          exact isMultiplicative_moebius.map_mul_of_coprime hcop_mk
        have hmu_k_sq : ((μ k : ℤ) : ℝ) * ((μ k : ℤ) : ℝ) = 1 := by
          have : (μ k) ^ 2 = 1 := moebius_sq_eq_one_of_sqf hk_sq
          have h1 : ((μ k : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast this
          linarith [sq ((μ k : ℤ) : ℝ)]
        have hphi_mul : (Nat.totient r : ℝ) = (Nat.totient m : ℝ) * (Nat.totient k : ℝ) := by
          rw [← hmk, Nat.totient_mul hcop_mk, Nat.cast_mul]
        rw [hmu_mul, Int.cast_mul, hphi_mul]
        calc ((μ k : ℤ) : ℝ) * (((μ m : ℤ) : ℝ) * ((μ k : ℤ) : ℝ) /
              (G * ((Nat.totient m : ℝ) * (Nat.totient k : ℝ))))
            = (((μ k : ℤ) : ℝ) * ((μ k : ℤ) : ℝ)) * ((μ m : ℤ) : ℝ) /
              (G * (Nat.totient m : ℝ) * (Nat.totient k : ℝ)) := by ring
          _ = ((μ m : ℤ) : ℝ) / (G * (Nat.totient m : ℝ)) * ((1 : ℝ) / (Nat.totient k : ℝ)) := by
              rw [hmu_k_sq]; ring
    dsimp only [lam]
    rw [hbij, ← Finset.mul_sum]
    ring
  rw [hlam_alt]
  have hsum_div := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.sum_inv_totient_divisors_of_squarefree hm_sq
  have hprod_le : (m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) ≤ G := by
    rw [← hsum_div, Finset.sum_mul]
    have hpair : ∑ a ∈ m.divisors, ((1 : ℝ) / (Nat.totient a : ℝ)) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) =
        ∑ p ∈ m.divisors ×ˢ Sm, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have ham : a ∣ m := Nat.dvd_of_mem_divisors ha
      have hkcop : Nat.Coprime k m := (Finset.mem_filter.mp hk).2.2
      have hacop : Nat.Coprime a k := (hkcop.coprime_dvd_right ham).symm
      rw [Nat.totient_mul hacop, Nat.cast_mul]
      ring
    rw [hpair]
    have himg_sub : (m.divisors ×ˢ Sm).image (fun p => p.1 * p.2) ⊆ S := by
      intro r hr
      obtain ⟨⟨a, k⟩, hp, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨ha, hk⟩ := Finset.mem_product.mp hp
      have ham : a ∣ m := Nat.dvd_of_mem_divisors ha
      obtain ⟨hkS, hkle, hkcop⟩ := Finset.mem_filter.mp hk
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ham hm_pos
      have ha_le : a ≤ m := Nat.le_of_dvd hm_pos ham
      have hk_pos : 0 < k := hS_pos k hkS
      have hak_le : a * k ≤ z := by
        have hmk_le : m * k ≤ z := by
          have := (Nat.le_div_iff_mul_le hm_pos).mp hkle
          linarith
        exact (Nat.mul_le_mul_right k ha_le).trans hmk_le
      have hacop : Nat.Coprime a k := (hkcop.coprime_dvd_right ham).symm
      have hak_sq : Squarefree (a * k) :=
        (Nat.squarefree_mul hacop).mpr ⟨hm_sq.squarefree_of_dvd ham, hS_sq k hkS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha_pos hk_pos, hak_le⟩, hak_sq⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (↑(m.divisors ×ˢ Sm) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, k₁⟩ h1 ⟨a₂, k₂⟩ h2 heq
      dsimp only at heq
      obtain ⟨ha₁, hk₁⟩ := Finset.mem_product.mp h1
      obtain ⟨ha₂, hk₂⟩ := Finset.mem_product.mp h2
      have hcop1 : Nat.Coprime k₁ m := (Finset.mem_filter.mp hk₁).2.2
      have hcop2 : Nat.Coprime k₂ m := (Finset.mem_filter.mp hk₂).2.2
      have hgcd1 : Nat.gcd (a₁ * k₁) m = a₁ := by
        rw [mul_comm, hcop1.gcd_mul_left_cancel, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors ha₁)]
      have hgcd2 : Nat.gcd (a₂ * k₂) m = a₂ := by
        rw [mul_comm, hcop2.gcd_mul_left_cancel, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors ha₂)]
      have ha_eq : a₁ = a₂ := by rw [← hgcd1, heq, hgcd2]
      have ha_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ha₁) hm_pos
      have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left ha_pos (by rwa [ha_eq] at heq ⊢)
      exact Prod.ext ha_eq hk_eq
    have hsum_img : ∑ p ∈ m.divisors ×ˢ Sm, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ) =
        ∑ r ∈ (m.divisors ×ˢ Sm).image (fun p => p.1 * p.2), (1 : ℝ) / (Nat.totient r : ℝ) :=
      (Finset.sum_image (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ)) hinj).symm
    rw [hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
  have hrew : ((μ m : ℤ) : ℝ) * (m : ℝ) / ((Nat.totient m : ℝ) * G) *
      ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) =
      ((μ m : ℤ) : ℝ) * (((m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ)) / G) := by
    ring
  rw [hrew, abs_mul]
  have hmu_abs : |((μ m : ℤ) : ℝ)| = 1 := by
    have : |μ m| = 1 := abs_moebius_eq_one_of_sqf hm_sq
    exact_mod_cast this
  rw [hmu_abs, one_mul]
  have hnn : 0 ≤ ((m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ)) / G := by
    refine div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) hG_pos.le
  rw [abs_of_nonneg hnn, div_le_one hG_pos]
  exact hprod_le

private lemma selberg_mobius_inv {z : ℕ} :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    ∀ r ∈ S, ∑ m ∈ S.filter (fun m => r ∣ m), lam m / (m : ℝ) =
      ((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)) := by
  intro S G lam r hr
  have hS_pos : ∀ k ∈ S, 0 < k := fun k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hS_le : ∀ k ∈ S, k ≤ z := fun k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
  have hS_sq : ∀ k ∈ S, Squarefree k := fun k hk => (Finset.mem_filter.mp hk).2
  let u : ℕ → ℝ := fun t => ((μ t : ℤ) : ℝ) / (G * (Nat.totient t : ℝ))
  have hinner : ∀ m ∈ S.filter (fun m => r ∣ m),
      lam m / (m : ℝ) = ∑ t ∈ S.filter (fun t => m ∣ t), ((μ (t / m) : ℤ) : ℝ) * u t := by
    intro m hm
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (hS_pos m (Finset.mem_filter.mp hm).1).ne'
    dsimp only [lam, u]
    field_simp
  rw [Finset.sum_congr rfl hinner]
  have hswap : ∑ m ∈ S.filter (fun m => r ∣ m), ∑ t ∈ S.filter (fun t => m ∣ t), ((μ (t / m) : ℤ) : ℝ) * u t =
      ∑ t ∈ S.filter (fun t => r ∣ t),
        (∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ)) * u t := by
    have hL : ∑ m ∈ S.filter (fun m => r ∣ m), ∑ t ∈ S.filter (fun t => m ∣ t), ((μ (t / m) : ℤ) : ℝ) * u t =
        ∑ m ∈ S, ∑ t ∈ S, if r ∣ m ∧ m ∣ t then ((μ (t / m) : ℤ) : ℝ) * u t else 0 := by
      simp_rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hrm : r ∣ m <;> simp [hrm]
    have hR : ∑ t ∈ S.filter (fun t => r ∣ t),
        (∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ)) * u t =
        ∑ t ∈ S, ∑ m ∈ S, if r ∣ m ∧ m ∣ t then ((μ (t / m) : ℤ) : ℝ) * u t else 0 := by
      simp_rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hrt : r ∣ t
      · simp only [hrt, ↓reduceIte]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      · simp only [hrt, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [if_neg (fun h => hrt (h.1.trans h.2))]
    rw [hL, hR, Finset.sum_comm]
  rw [hswap]
  have hkronecker : ∀ t ∈ S.filter (fun t => r ∣ t),
      (∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ)) = if t = r then 1 else 0 := by
    intro t ht
    obtain ⟨htS, hrt⟩ := Finset.mem_filter.mp ht
    have ht_pos : 0 < t := hS_pos t htS
    have hr_pos : 0 < r := hS_pos r hr
    have hq_pos : 0 < t / r := Nat.div_pos (Nat.le_of_dvd ht_pos hrt) hr_pos
    have hbij : ∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ) =
        ∑ d ∈ (t / r).divisors, ((μ d : ℤ) : ℝ) := by
      refine Finset.sum_nbij (fun m => t / m) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm
        obtain ⟨_, hrm, hmt⟩ := Finset.mem_filter.mp hm
        refine Nat.mem_divisors.mpr ⟨?_, hq_pos.ne'⟩
        obtain ⟨a, ha⟩ := hrm
        obtain ⟨b, hb⟩ := hmt
        have hab : r * (a * b) = t := by rw [hb, ha]; ring
        have ht_m : t / m = b := by
          have hm_pos : 0 < m := hS_pos m (Finset.mem_filter.mp hm).1
          rw [hb, Nat.mul_div_cancel_left b hm_pos]
        have ht_r : t / r = a * b := by
          rw [← hab, Nat.mul_div_cancel_left (a * b) hr_pos]
        rw [ht_m, ht_r]
        exact dvd_mul_left b a
      · intro m₁ hm₁ m₂ hm₂ heq
        dsimp only at heq
        have h1 := Nat.div_div_self (Finset.mem_filter.mp hm₁).2.2 ht_pos.ne'
        have h2 := Nat.div_div_self (Finset.mem_filter.mp hm₂).2.2 ht_pos.ne'
        rw [← h1, ← h2, heq]
      · intro d hd
        have hd_dvd : d ∣ t / r := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq_pos
        have hd_t : d ∣ t := hd_dvd.trans (Nat.div_dvd_of_dvd hrt)
        have htd_pos : 0 < t / d := Nat.div_pos (Nat.le_of_dvd ht_pos hd_t) hd_pos
        have htd_le : t / d ≤ z := (Nat.div_le_self t d).trans (hS_le t htS)
        have htd_sq : Squarefree (t / d) := (hS_sq t htS).squarefree_of_dvd (Nat.div_dvd_of_dvd hd_t)
        have hr_td : r ∣ t / d := by
          obtain ⟨c, hc⟩ := hd_dvd
          have hrc : r * c * d = t := by
            calc r * c * d = r * (d * c) := by ring
              _ = r * (t / r) := by rw [← hc]
              _ = t := Nat.mul_div_cancel' hrt
          have htd_eq : t / d = r * c := by
            rw [← hrc, Nat.mul_div_cancel _ hd_pos]
          rw [htd_eq]
          exact dvd_mul_right r c
        refine ⟨t / d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨htd_pos, htd_le⟩, htd_sq⟩, hr_td, Nat.div_dvd_of_dvd hd_t⟩,
          Nat.div_div_self hd_t ht_pos.ne'⟩
    rw [hbij]
    have hmoeb : ∑ d ∈ (t / r).divisors, μ d = if t / r = 1 then 1 else 0 := by
      have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (t / r)
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
      exact h
    have hcast : ∑ d ∈ (t / r).divisors, ((μ d : ℤ) : ℝ) = if t / r = 1 then (1 : ℝ) else 0 := by
      rw [← Int.cast_sum, hmoeb]
      split_ifs <;> simp
    rw [hcast]
    have heq_iff : t / r = 1 ↔ t = r := by
      constructor
      · intro h1
        have := Nat.mul_div_cancel' hrt
        rw [h1, mul_one] at this
        exact this.symm
      · rintro rfl
        exact Nat.div_self hr_pos
    by_cases htr : t = r
    · rw [if_pos htr, if_pos (heq_iff.mpr htr)]
    · rw [if_neg htr, if_neg (fun h => htr (heq_iff.mp h))]
  have hsum_single : ∑ t ∈ S.filter (fun t => r ∣ t),
      (∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ)) * u t = u r := by
    have hcongr : ∀ t ∈ S.filter (fun t => r ∣ t),
        (∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ)) * u t =
        if t = r then u r else 0 := by
      intro t ht
      rw [hkronecker t ht]
      split_ifs with htr
      · subst htr; ring
      · ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_filter.mpr ⟨hr, dvd_rfl⟩)]
  exact hsum_single

private lemma selberg_quad_coprime_approx {z M : ℕ} (hz : 1 ≤ z) (hM : 1 ≤ M) (hMz : M ≤ z) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    |(∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0) -
      ((M : ℝ) / (Nat.totient M : ℝ)) / G| ≤
      ((M : ℝ) / (Nat.totient M : ℝ)) ^ 2 * (5 * (1 + Real.log (2 * (M : ℝ)))) / G ^ 2 := by
  intro S G lam
  let SM := S.filter (fun m => Nat.Coprime m M)
  have hS_pos : ∀ m ∈ S, 0 < m := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hS_le : ∀ m ∈ S, m ≤ z := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hS_sq : ∀ m ∈ S, Squarefree m := fun m hm => (Finset.mem_filter.mp hm).2
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩
  have hG_pos : 0 < G := by
    have h1 : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ G :=
      Finset.single_le_sum (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ))
        (fun _ _ => by positivity) h1S
    simp only [Nat.totient_one, Nat.cast_one, div_one] at h1
    linarith
  have hdiag : (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0) =
      ∑ r ∈ SM, (Nat.totient r : ℝ) * (∑ d ∈ SM.filter (fun d => r ∣ d), lam d / (d : ℝ)) ^ 2 := by
    have hcop_iff : ∀ d₁ d₂ : ℕ, Nat.Coprime (Nat.lcm d₁ d₂) M ↔ Nat.Coprime d₁ M ∧ Nat.Coprime d₂ M := by
      intro d₁ d₂
      constructor
      · intro h
        exact ⟨h.coprime_dvd_left (Nat.dvd_lcm_left d₁ d₂), h.coprime_dvd_left (Nat.dvd_lcm_right d₁ d₂)⟩
      · rintro ⟨h1, h2⟩
        have hdvd : Nat.lcm d₁ d₂ ∣ d₁ * d₂ := ⟨Nat.gcd d₁ d₂, by linarith [Nat.gcd_mul_lcm d₁ d₂]⟩
        exact (h1.mul_left h2).coprime_dvd_left hdvd
    have hfilt : ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        (if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0) =
        ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) := by
      simp_rw [hcop_iff]
      dsimp only [SM]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases h1 : Nat.Coprime d₁ M
      · rw [if_pos h1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : Nat.Coprime d₂ M
        · rw [if_pos h2, if_pos ⟨h1, h2⟩]
        · rw [if_neg h2, if_neg (fun h => h2 h.2)]
      · rw [if_neg h1]
        symm
        apply Finset.sum_eq_zero
        intro d₂ _
        rw [if_neg (fun h => h1 h.1)]
    rw [hfilt]
    have hexpand : ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, ∑ r ∈ SM,
          if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
      have hd₁S : d₁ ∈ S := (Finset.mem_filter.mp hd₁).1
      have hd₂S : d₂ ∈ S := (Finset.mem_filter.mp hd₂).1
      have h1 := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.lcm_inv_eq_sum_totient
        (hS_pos d₁ hd₁S) (hS_pos d₂ hd₂S)
      have hdiv_eq : (Nat.gcd d₁ d₂).divisors = SM.filter (fun r => r ∣ d₁ ∧ r ∣ d₂) := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨h12, _⟩
          have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos h12.1 (hS_pos d₁ hd₁S)
          have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos,
            (Nat.le_of_dvd (hS_pos d₁ hd₁S) h12.1).trans (hS_le d₁ hd₁S)⟩,
            (hS_sq d₁ hd₁S).squarefree_of_dvd h12.1⟩
          have hrcop : Nat.Coprime r M := (Finset.mem_filter.mp hd₁).2.coprime_dvd_left h12.1
          exact ⟨Finset.mem_filter.mpr ⟨hrS, hrcop⟩, h12⟩
        · rintro ⟨_, h12⟩
          exact ⟨h12, (Nat.gcd_pos_of_pos_left d₂ (hS_pos d₁ hd₁S)).ne'⟩
      rw [div_eq_mul_one_div, h1, Finset.mul_sum, hdiv_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hexpand]
    have h1 : ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, ∑ r ∈ SM,
        (if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0) =
        ∑ r ∈ SM, ∑ d₁ ∈ SM, ∑ d₂ ∈ SM,
        (if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0) := by
      calc ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, ∑ r ∈ SM, _
          = ∑ d₁ ∈ SM, ∑ r ∈ SM, ∑ d₂ ∈ SM, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ SM, ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, _ := Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    by_cases hr1 : r ∣ d₁
    · simp only [hr1, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      split_ifs <;> ring
    · simp only [hr1, false_and, ↓reduceIte, Finset.sum_const_zero]
  let T : ℕ → Finset ℕ := fun r => M.divisors.filter (fun t => Squarefree t ∧ r * t ≤ z)
  have hy_eval : ∀ r ∈ SM,
      ∑ d ∈ SM.filter (fun d => r ∣ d), lam d / (d : ℝ) =
      (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) * ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ) := by
    intro r hr
    obtain ⟨hrS, hrcop⟩ := Finset.mem_filter.mp hr
    have hr_pos : 0 < r := hS_pos r hrS
    have hr_sq : Squarefree r := hS_sq r hrS
    have hcop_ind : ∀ d ∈ S.filter (fun d => r ∣ d),
        (if Nat.Coprime d M then lam d / (d : ℝ) else 0) =
        ∑ t ∈ M.divisors, if t ∣ d then ((μ t : ℤ) : ℝ) * (lam d / (d : ℝ)) else 0 := by
      intro d hd
      have hd_pos : 0 < d := hS_pos d (Finset.mem_filter.mp hd).1
      have hg_pos : 0 < Nat.gcd d M := Nat.gcd_pos_of_pos_left M hd_pos
      have hdiv_eq : (Nat.gcd d M).divisors = M.divisors.filter (fun t => t ∣ d) := by
        ext t
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨htd, htM⟩, _⟩
          exact ⟨⟨htM, (by omega : M ≠ 0)⟩, htd⟩
        · rintro ⟨⟨htM, _⟩, htd⟩
          exact ⟨⟨htd, htM⟩, hg_pos.ne'⟩
      have hmoeb : ∑ t ∈ (Nat.gcd d M).divisors, μ t = if Nat.gcd d M = 1 then 1 else 0 := by
        have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (Nat.gcd d M)
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
        exact h
      have hsum_real : ∑ t ∈ M.divisors.filter (fun t => t ∣ d), ((μ t : ℤ) : ℝ) =
          if Nat.Coprime d M then 1 else 0 := by
        rw [← hdiv_eq, ← Int.cast_sum, hmoeb]
        by_cases hcop : Nat.Coprime d M
        · have hg1 : Nat.gcd d M = 1 := hcop
          rw [if_pos hg1, if_pos hcop, Int.cast_one]
        · have hg1 : Nat.gcd d M ≠ 1 := hcop
          rw [if_neg hg1, if_neg hcop, Int.cast_zero]
      calc (if Nat.Coprime d M then lam d / (d : ℝ) else 0)
          = (if Nat.Coprime d M then (1 : ℝ) else 0) * (lam d / (d : ℝ)) := by split_ifs <;> ring
        _ = (∑ t ∈ M.divisors.filter (fun t => t ∣ d), ((μ t : ℤ) : ℝ)) * (lam d / (d : ℝ)) := by rw [hsum_real]
        _ = ∑ t ∈ M.divisors.filter (fun t => t ∣ d), ((μ t : ℤ) : ℝ) * (lam d / (d : ℝ)) := Finset.sum_mul _ _ _
        _ = ∑ t ∈ M.divisors, if t ∣ d then ((μ t : ℤ) : ℝ) * (lam d / (d : ℝ)) else 0 := Finset.sum_filter _ _
    have hfilt_eq : SM.filter (fun d => r ∣ d) = (S.filter (fun d => r ∣ d)).filter (fun d => Nat.Coprime d M) := by
      ext d; simp only [SM, Finset.mem_filter]; tauto
    rw [hfilt_eq, Finset.sum_filter, Finset.sum_congr rfl hcop_ind, Finset.sum_comm]
    have hterm : ∀ t ∈ M.divisors,
        (∑ d ∈ S.filter (fun d => r ∣ d), if t ∣ d then ((μ t : ℤ) : ℝ) * (lam d / (d : ℝ)) else 0) =
        if Squarefree t ∧ r * t ≤ z then
          (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) * ((1 : ℝ) / (Nat.totient t : ℝ))
        else 0 := by
      intro t ht
      have htM : t ∣ M := Nat.dvd_of_mem_divisors ht
      have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htM hM
      have hrt_cop : Nat.Coprime r t := hrcop.coprime_dvd_right htM
      have hpull : ∑ d ∈ S.filter (fun d => r ∣ d), (if t ∣ d then ((μ t : ℤ) : ℝ) * (lam d / (d : ℝ)) else 0) =
          ((μ t : ℤ) : ℝ) * ∑ d ∈ S.filter (fun d => r * t ∣ d), lam d / (d : ℝ) := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hdS, hrd⟩, htd⟩
          exact ⟨hdS, hrt_cop.mul_dvd_of_dvd_of_dvd hrd htd⟩
        · rintro ⟨hdS, hrtd⟩
          exact ⟨⟨hdS, (dvd_mul_right r t).trans hrtd⟩, (dvd_mul_left t r).trans hrtd⟩
      rw [hpull]
      by_cases hcond : Squarefree t ∧ r * t ≤ z
      · rw [if_pos hcond]
        have hrtS : r * t ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr_pos ht_pos, hcond.2⟩,
           (Nat.squarefree_mul hrt_cop).mpr ⟨hr_sq, hcond.1⟩⟩
        rw [selberg_mobius_inv (z := z) (r * t) hrtS]
        have hmu_mul : μ (r * t) = μ r * μ t := isMultiplicative_moebius.map_mul_of_coprime hrt_cop
        have hmu_t_sq : ((μ t : ℤ) : ℝ) * ((μ t : ℤ) : ℝ) = 1 := by
          have : (μ t) ^ 2 = 1 := moebius_sq_eq_one_of_sqf hcond.1
          have h1 : ((μ t : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast this
          linarith [sq ((μ t : ℤ) : ℝ)]
        have hphi_mul : (Nat.totient (r * t) : ℝ) = (Nat.totient r : ℝ) * (Nat.totient t : ℝ) := by
          rw [Nat.totient_mul hrt_cop, Nat.cast_mul]
        rw [hmu_mul, Int.cast_mul, hphi_mul]
        calc ((μ t : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) * ((μ t : ℤ) : ℝ) /
              (G * ((Nat.totient r : ℝ) * (Nat.totient t : ℝ))))
            = (((μ t : ℤ) : ℝ) * ((μ t : ℤ) : ℝ)) * ((μ r : ℤ) : ℝ) /
              (G * (Nat.totient r : ℝ) * (Nat.totient t : ℝ)) := by ring
          _ = (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) * ((1 : ℝ) / (Nat.totient t : ℝ)) := by
              rw [hmu_t_sq]; ring
      · rw [if_neg hcond]
        by_cases hsqt : Squarefree t
        · have hgt : z < r * t := by
            have hnot : ¬ (r * t ≤ z) := fun h => hcond ⟨hsqt, h⟩
            omega
          have hemp : S.filter (fun d => r * t ∣ d) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro d hd hrtd
            have hd_pos := hS_pos d hd
            have hd_le := hS_le d hd
            have := Nat.le_of_dvd hd_pos hrtd
            omega
          rw [hemp, Finset.sum_empty, mul_zero]
        · have hmu0 : μ t = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqt
          rw [hmu0, Int.cast_zero, zero_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  have hbij_G : ∑ r ∈ SM, ∑ t ∈ T r, (1 : ℝ) / (Nat.totient (r * t) : ℝ) = G := by
    rw [Finset.sum_sigma' SM T (fun r t => (1 : ℝ) / (Nat.totient (r * t) : ℝ))]
    refine Finset.sum_nbij (fun p => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      obtain ⟨hr, ht⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hrS, hrcop⟩ := Finset.mem_filter.mp hr
      obtain ⟨htdiv, htsq, hrtle⟩ := Finset.mem_filter.mp ht
      have htM : p.2 ∣ M := Nat.dvd_of_mem_divisors htdiv
      have ht_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos htM hM
      have hrt_cop : Nat.Coprime p.1 p.2 := hrcop.coprime_dvd_right htM
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (hS_pos p.1 hrS) ht_pos, hrtle⟩,
        (Nat.squarefree_mul hrt_cop).mpr ⟨hS_sq p.1 hrS, htsq⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      obtain ⟨hr₁, ht₁⟩ := Finset.mem_sigma.mp hp₁
      obtain ⟨hr₂, ht₂⟩ := Finset.mem_sigma.mp hp₂
      have hcop1 : Nat.Coprime p₁.1 M := (Finset.mem_filter.mp hr₁).2
      have hcop2 : Nat.Coprime p₂.1 M := (Finset.mem_filter.mp hr₂).2
      have ht1M : p₁.2 ∣ M := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ht₁).1
      have ht2M : p₂.2 ∣ M := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ht₂).1
      have hg1 : Nat.gcd (p₁.1 * p₁.2) M = p₁.2 := by
        rw [hcop1.gcd_mul_left_cancel, Nat.gcd_eq_left ht1M]
      have hg2 : Nat.gcd (p₂.1 * p₂.2) M = p₂.2 := by
        rw [hcop2.gcd_mul_left_cancel, Nat.gcd_eq_left ht2M]
      have h2eq : p₁.2 = p₂.2 := by rw [← hg1, heq, hg2]
      have ht1_pos : 0 < p₁.2 := Nat.pos_of_dvd_of_pos ht1M hM
      have h1eq : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_right ht1_pos (by rwa [h2eq] at heq ⊢)
      cases p₁; cases p₂; dsimp only at h1eq h2eq; subst h1eq; subst h2eq; rfl
    · intro k hk
      have hk_pos : 0 < k := hS_pos k hk
      have hk_le : k ≤ z := hS_le k hk
      have hk_sq : Squarefree k := hS_sq k hk
      set t := Nat.gcd k M
      set r := k / t
      have htk : t ∣ k := Nat.gcd_dvd_left k M
      have htM : t ∣ M := Nat.gcd_dvd_right k M
      have ht_pos : 0 < t := Nat.gcd_pos_of_pos_left M hk_pos
      have hrt_eq : r * t = k := Nat.div_mul_cancel htk
      have hr_pos : 0 < r := Nat.pos_of_mul_pos_right (by rwa [hrt_eq] : 0 < r * t)
      have hr_le : r ≤ z := (Nat.div_le_self k t).trans hk_le
      have hr_sq : Squarefree r := hk_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd htk)
      have ht_sq : Squarefree t := hk_sq.squarefree_of_dvd htk
      have hrcop : Nat.Coprime r M := by
        rw [Nat.coprime_iff_gcd_eq_one]
        set g := Nat.gcd r M
        have hgr : g ∣ r := Nat.gcd_dvd_left r M
        have hgM : g ∣ M := Nat.gcd_dvd_right r M
        have hgk : g ∣ k := hgr.trans (Nat.div_dvd_of_dvd htk)
        have hgt : g ∣ t := Nat.dvd_gcd hgk hgM
        have hg2 : g * g ∣ k := by
          have := mul_dvd_mul hgr hgt
          rwa [hrt_eq] at this
        exact Nat.isUnit_iff.mp (hk_sq g hg2)
      refine ⟨⟨r, t⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, hr_sq⟩, hrcop⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨htM, by omega⟩, ht_sq, by rw [hrt_eq]; exact hk_le⟩⟩,
        hrt_eq⟩
  set C_M : ℝ := (M : ℝ) / (Nat.totient M : ℝ)
  have hQM_eq : (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0) =
      (1 / G ^ 2) * ∑ r ∈ SM, ((1 : ℝ) / (Nat.totient r : ℝ)) * (∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ)) ^ 2 := by
    rw [hdiag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hrS, _⟩ := Finset.mem_filter.mp hr
    have hr_pos : 0 < r := hS_pos r hrS
    have hr_sq : Squarefree r := hS_sq r hrS
    have hphi_r_ne : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr_pos).ne'
    have hGne : G ≠ 0 := hG_pos.ne'
    have hmu_r_sq : ((μ r : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_sqf hr_sq
    rw [hy_eval r hr, mul_pow, div_pow, hmu_r_sq]
    field_simp
  have hMT_eq : C_M / G =
      (1 / G ^ 2) * ∑ r ∈ SM, ((1 : ℝ) / (Nat.totient r : ℝ)) * (C_M * ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ)) := by
    have h1 : ∑ r ∈ SM, ((1 : ℝ) / (Nat.totient r : ℝ)) * (C_M * ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ)) =
        C_M * ∑ r ∈ SM, ∑ t ∈ T r, (1 : ℝ) / (Nat.totient (r * t) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrcop : Nat.Coprime r M := (Finset.mem_filter.mp hr).2
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htM : t ∣ M := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ht).1
      rw [Nat.totient_mul (hrcop.coprime_dvd_right htM), Nat.cast_mul]
      ring
    rw [h1, hbij_G]
    have hGne : G ≠ 0 := hG_pos.ne'
    field_simp
  have hdiff_eq : C_M / G - (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0) =
      (1 / G ^ 2) * ∑ r ∈ SM, ((1 : ℝ) / (Nat.totient r : ℝ)) *
        (∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ)) *
        (C_M - ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ)) := by
    rw [hMT_eq, hQM_eq, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  have hTr_le : ∀ r ∈ SM, ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ) ≤ C_M := by
    intro r _
    dsimp only [C_M]
    rw [← sum_inv_totient_divisors_sqf hM]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro t ht
    obtain ⟨htdiv, htsq, _⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htdiv, htsq⟩
  have hTr_eq : ∀ r ∈ SM, r ≤ z / M → ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ) = C_M := by
    intro r _ hrle
    dsimp only [C_M]
    rw [← sum_inv_totient_divisors_sqf hM]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [T, Finset.mem_filter]
    constructor
    · rintro ⟨htdiv, htsq, _⟩; exact ⟨htdiv, htsq⟩
    · rintro ⟨htdiv, htsq⟩
      refine ⟨htdiv, htsq, ?_⟩
      have ht_le : t ≤ M := Nat.le_of_dvd hM (Nat.dvd_of_mem_divisors htdiv)
      calc r * t ≤ (z / M) * M := Nat.mul_le_mul hrle ht_le
        _ ≤ z := Nat.div_mul_le_self z M
  have hdiff_nn : 0 ≤ C_M / G - (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0) := by
    rw [hdiff_eq]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr => ?_)
    have h1 : 0 ≤ ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have h2 : 0 ≤ C_M - ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ) := sub_nonneg.mpr (hTr_le r hr)
    exact mul_nonneg (mul_nonneg (by positivity) h1) h2
  have hdiff_le : C_M / G - (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0) ≤
      C_M ^ 2 * (5 * (1 + Real.log (2 * (M : ℝ)))) / G ^ 2 := by
    rw [hdiff_eq]
    have hterm_le : ∀ r ∈ SM,
        ((1 : ℝ) / (Nat.totient r : ℝ)) *
          (∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ)) *
          (C_M - ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ)) ≤
        if z / M < r then C_M ^ 2 * ((1 : ℝ) / (Nat.totient r : ℝ)) else 0 := by
      intro r hr
      by_cases hgt : z / M < r
      · rw [if_pos hgt]
        have h1 : 0 ≤ ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        have h2 := hTr_le r hr
        have h3 : C_M - ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ) ≤ C_M := by linarith
        have hprod : (∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ)) *
            (C_M - ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ)) ≤ C_M ^ 2 := by
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ (1 : ℝ) / (Nat.totient r : ℝ) by positivity)
        linarith
      · rw [if_neg hgt, hTr_eq r hr (by omega), sub_self, mul_zero]
    have hsum_le : ∑ r ∈ SM, ((1 : ℝ) / (Nat.totient r : ℝ)) *
          (∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ)) *
          (C_M - ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ)) ≤
        C_M ^ 2 * ∑ r ∈ (Finset.Ioc (z / M) z).filter Squarefree, (1 : ℝ) / (Nat.totient r : ℝ) := by
      calc ∑ r ∈ SM, _
          ≤ ∑ r ∈ SM, (if z / M < r then C_M ^ 2 * ((1 : ℝ) / (Nat.totient r : ℝ)) else 0) :=
            Finset.sum_le_sum hterm_le
        _ = C_M ^ 2 * ∑ r ∈ SM.filter (fun r => z / M < r), (1 : ℝ) / (Nat.totient r : ℝ) := by
            rw [← Finset.sum_filter, ← Finset.mul_sum]
        _ ≤ C_M ^ 2 * ∑ r ∈ (Finset.Ioc (z / M) z).filter Squarefree, (1 : ℝ) / (Nat.totient r : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C_M)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro r hr
            obtain ⟨hrSM, hgt⟩ := Finset.mem_filter.mp hr
            have hrS := (Finset.mem_filter.mp hrSM).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hS_le r hrS⟩, hS_sq r hrS⟩
    have hzm_pos : 1 ≤ z / M := Nat.div_pos hMz hM
    have hzm_le : z / M ≤ z := Nat.div_le_self z M
    have htail := sum_inv_totient_sqf_Ioc_le hzm_pos hzm_le
    have hratio : (z : ℝ) / ((z / M : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      have h1 : z < (z / M + 1) * M := by
        have := Nat.div_add_mod z M
        have := Nat.mod_lt z hM
        nlinarith
      have h2 : z ≤ 2 * (z / M) * M := by nlinarith
      rw [div_le_iff₀ (by exact_mod_cast hzm_pos)]
      have h2r : (z : ℝ) ≤ 2 * ((z / M : ℕ) : ℝ) * (M : ℝ) := by exact_mod_cast h2
      linarith
    have hlog_le : Real.log ((z : ℝ) / ((z / M : ℕ) : ℝ)) ≤ Real.log (2 * (M : ℝ)) :=
      Real.log_le_log (div_pos (by exact_mod_cast hz) (by exact_mod_cast hzm_pos)) hratio
    have htail2 : ∑ r ∈ (Finset.Ioc (z / M) z).filter Squarefree, (1 : ℝ) / (Nat.totient r : ℝ) ≤
        5 * (1 + Real.log (2 * (M : ℝ))) := by linarith
    calc (1 / G ^ 2) * ∑ r ∈ SM, _
        ≤ (1 / G ^ 2) * (C_M ^ 2 * ∑ r ∈ (Finset.Ioc (z / M) z).filter Squarefree, (1 : ℝ) / (Nat.totient r : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / G ^ 2) * (C_M ^ 2 * (5 * (1 + Real.log (2 * (M : ℝ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail2 (sq_nonneg C_M)) (by positivity)
      _ = C_M ^ 2 * (5 * (1 + Real.log (2 * (M : ℝ)))) / G ^ 2 := by ring
  rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
  exact hdiff_le

-- ============================================================================
-- Section 3: Secondary Selberg sieve weights for `1 / φ(lcm(e₁, e₂))`
-- ============================================================================

private def psi (r : ℕ) : ℕ := ∏ p ∈ r.primeFactors, (p - 2)

private lemma psi_one : psi 1 = 1 := by simp [psi]

private lemma psi_prime {p : ℕ} (hp : p.Prime) : psi p = p - 2 := by
  simp [psi, hp.primeFactors]

private lemma psi_pos_of_odd {r : ℕ} (hodd : ¬ 2 ∣ r) : 0 < psi r := by
  unfold psi
  refine Finset.prod_pos fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
  have hp_ne2 : p ≠ 2 := fun h => hodd (h ▸ hpd)
  have := hpp.two_le
  omega

private lemma psi_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    psi (a * b) = psi a * psi b := by
  unfold psi
  rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.prod_union hcop.disjoint_primeFactors]

private lemma totient_eq_prod_primeFactors_of_sqf :
    ∀ r : ℕ, Squarefree r → Nat.totient r = ∏ p ∈ r.primeFactors, (p - 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hsq
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hsq.ne_zero
    by_cases hr1 : r = 1
    · subst hr1; simp
    · set p := r.minFac
      have hp : p.Prime := Nat.minFac_prime hr1
      have hpr : p ∣ r := Nat.minFac_dvd r
      set k := r / p
      have hpk : p * k = r := Nat.mul_div_cancel' hpr
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (by rwa [hpk] : 0 < p * k)
      have hk_lt : k < r := by
        have := hp.two_le
        have : 1 * k < p * k := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
        linarith
      have hk_sq : Squarefree k := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpr)
      have hcop : Nat.Coprime p k := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hg : Nat.gcd p k * Nat.gcd p k ∣ r := by
          have h1 := mul_dvd_mul (Nat.gcd_dvd_left p k) (Nat.gcd_dvd_right p k)
          rwa [hpk] at h1
        exact Nat.isUnit_iff.mp (hsq _ hg)
      rw [← hpk, Nat.totient_mul hcop, Nat.totient_prime hp, ih k hk_lt hk_sq,
        Nat.primeFactors_mul hp.pos.ne' hk_pos.ne', Finset.prod_union hcop.disjoint_primeFactors,
        hp.primeFactors, Finset.prod_singleton]

private lemma psi_le_totient_of_sqf {r : ℕ} (hsq : Squarefree r) : psi r ≤ Nat.totient r := by
  rw [psi, totient_eq_prod_primeFactors_of_sqf r hsq]
  exact Finset.prod_le_prod' fun p _ => by omega

private lemma sum_psi_divisors_eq_totient :
    ∀ g : ℕ, Squarefree g → ¬ 2 ∣ g → ∑ r ∈ g.divisors, psi r = Nat.totient g := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    intro hsq hodd
    have hg_pos : 0 < g := Nat.pos_of_ne_zero hsq.ne_zero
    by_cases hg1 : g = 1
    · subst hg1; simp [psi_one]
    · set p := g.minFac
      have hp : p.Prime := Nat.minFac_prime hg1
      have hpg : p ∣ g := Nat.minFac_dvd g
      have hp_ne2 : p ≠ 2 := fun h => hodd (h ▸ hpg)
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      set k := g / p
      have hpk : p * k = g := Nat.mul_div_cancel' hpg
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (by rwa [hpk] : 0 < p * k)
      have hk_lt : k < g := by
        have : 1 * k < p * k := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
        linarith
      have hk_sq : Squarefree k := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpg)
      have hk_odd : ¬ 2 ∣ k := fun h => hodd (h.trans (Nat.div_dvd_of_dvd hpg))
      have hcop : Nat.Coprime p k := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hg' : Nat.gcd p k * Nat.gcd p k ∣ g := by
          have h1 := mul_dvd_mul (Nat.gcd_dvd_left p k) (Nat.gcd_dvd_right p k)
          rwa [hpk] at h1
        exact Nat.isUnit_iff.mp (hsq _ hg')
      have hdiv_union : g.divisors = k.divisors ∪ k.divisors.image (fun d => p * d) := by
        ext r
        simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
        constructor
        · rintro ⟨hrg, _⟩
          by_cases hpr : p ∣ r
          · obtain ⟨d, rfl⟩ := hpr
            have hdk : d ∣ k := by
              rw [← hpk] at hrg
              exact (mul_dvd_mul_iff_left hp.pos.ne').mp hrg
            exact Or.inr ⟨d, ⟨hdk, hk_pos.ne'⟩, rfl⟩
          · have hcop_pr : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hpr).symm
            rw [← hpk] at hrg
            exact Or.inl ⟨hcop_pr.dvd_of_dvd_mul_left hrg, hk_pos.ne'⟩
        · rintro (⟨hrk, _⟩ | ⟨d, ⟨hdk, _⟩, rfl⟩)
          · exact ⟨hrk.trans (Nat.div_dvd_of_dvd hpg), hg_pos.ne'⟩
          · exact ⟨by rw [← hpk]; exact mul_dvd_mul_left p hdk, hg_pos.ne'⟩
      have hdisj : Disjoint k.divisors (k.divisors.image (fun d => p * d)) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hr2
        have hpk' : p ∣ k := (dvd_mul_right p d).trans (Nat.dvd_of_mem_divisors hr1)
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpk')
      have hinj : Set.InjOn (fun d => p * d) (↑k.divisors : Set ℕ) :=
        fun d₁ _ d₂ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
      rw [hdiv_union, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hterm : ∀ d ∈ k.divisors, psi (p * d) = (p - 2) * psi d := by
        intro d hd
        have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk hk_pos
        rw [psi_mul_of_coprime hp.pos hd_pos (hcop.coprime_dvd_right hdk), psi_prime hp]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih k hk_lt hk_sq hk_odd,
        ← hpk, Nat.totient_mul hcop, Nat.totient_prime hp]
      have h1 : Nat.totient k + (p - 2) * Nat.totient k = (1 + (p - 2)) * Nat.totient k := by ring
      rw [h1]
      congr 1
      omega

private lemma totient_gcd_mul_totient_lcm_of_sqf {e₁ e₂ : ℕ}
    (h1 : Squarefree e₁) (h2 : Squarefree e₂) :
    Nat.totient (Nat.gcd e₁ e₂) * Nat.totient (Nat.lcm e₁ e₂) = Nat.totient e₁ * Nat.totient e₂ := by
  set g := Nat.gcd e₁ e₂
  set a := e₁ / g
  set b := e₂ / g
  have h1_pos : 0 < e₁ := Nat.pos_of_ne_zero h1.ne_zero
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left e₂ h1_pos
  have ha_eq : g * a = e₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left e₁ e₂)
  have hb_eq : g * b = e₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right e₁ e₂)
  have hcop_ga : Nat.Coprime g a := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hsq : Nat.gcd g a * Nat.gcd g a ∣ e₁ := by
      have := mul_dvd_mul (Nat.gcd_dvd_left g a) (Nat.gcd_dvd_right g a)
      rwa [ha_eq] at this
    exact Nat.isUnit_iff.mp (h1 _ hsq)
  have hcop_gb : Nat.Coprime g b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hsq : Nat.gcd g b * Nat.gcd g b ∣ e₂ := by
      have := mul_dvd_mul (Nat.gcd_dvd_left g b) (Nat.gcd_dvd_right g b)
      rwa [hb_eq] at this
    exact Nat.isUnit_iff.mp (h2 _ hsq)
  have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hlcm_eq : Nat.lcm e₁ e₂ = g * a * b := by
    have hmul : g * Nat.lcm e₁ e₂ = g * (g * a * b) := by
      calc g * Nat.lcm e₁ e₂ = e₁ * e₂ := Nat.gcd_mul_lcm e₁ e₂
        _ = (g * a) * (g * b) := by rw [ha_eq, hb_eq]
        _ = g * (g * a * b) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hcop_gab : Nat.Coprime (g * a) b := hcop_gb.mul_left hcop_ab
  rw [hlcm_eq, Nat.totient_mul hcop_gab, Nat.totient_mul hcop_ga,
    ← ha_eq, ← hb_eq, Nat.totient_mul hcop_ga, Nat.totient_mul hcop_gb]
  ring

private lemma totient_lcm_inv_eq_sum_psi {e₁ e₂ : ℕ}
    (h1 : Squarefree e₁) (h2 : Squarefree e₂) (ho1 : ¬ 2 ∣ e₁) :
    (1 : ℝ) / (Nat.totient (Nat.lcm e₁ e₂) : ℝ) =
      ∑ r ∈ (Nat.gcd e₁ e₂).divisors, (psi r : ℝ) / ((Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ)) := by
  have h1_pos : 0 < e₁ := Nat.pos_of_ne_zero h1.ne_zero
  have h2_pos : 0 < e₂ := Nat.pos_of_ne_zero h2.ne_zero
  have hg_sq : Squarefree (Nat.gcd e₁ e₂) := h1.squarefree_of_dvd (Nat.gcd_dvd_left e₁ e₂)
  have hg_odd : ¬ 2 ∣ Nat.gcd e₁ e₂ := fun h => ho1 (h.trans (Nat.gcd_dvd_left e₁ e₂))
  have hsum : ∑ r ∈ (Nat.gcd e₁ e₂).divisors, (psi r : ℝ) = (Nat.totient (Nat.gcd e₁ e₂) : ℝ) := by
    rw [← Nat.cast_sum, sum_psi_divisors_eq_totient _ hg_sq hg_odd]
  rw [← Finset.sum_div, hsum]
  have hmul : (Nat.totient (Nat.gcd e₁ e₂) : ℝ) * (Nat.totient (Nat.lcm e₁ e₂) : ℝ) =
      (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ) := by
    exact_mod_cast totient_gcd_mul_totient_lcm_of_sqf h1 h2
  have hlcm_ne : (Nat.totient (Nat.lcm e₁ e₂) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.lcm_pos h1_pos h2_pos)).ne'
  have h12_ne : (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact_mod_cast (Nat.totient_pos.mpr h1_pos).ne'
    · exact_mod_cast (Nat.totient_pos.mpr h2_pos).ne'
  rw [div_eq_div_iff hlcm_ne h12_ne, one_mul]
  linarith

private lemma sum_inv_psi_divisors_of_odd_sqf {m : ℕ} (hm : Squarefree m) (hodd : ¬ 2 ∣ m) :
    ∑ a ∈ m.divisors, (1 : ℝ) / (psi a : ℝ) = (Nat.totient m : ℝ) / (psi m : ℝ) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have hpsim_pos : (0 : ℝ) < (psi m : ℝ) := by exact_mod_cast psi_pos_of_odd hodd
  have hterm : ∀ a ∈ m.divisors, (psi m : ℝ) * ((1 : ℝ) / (psi a : ℝ)) = (psi (m / a) : ℝ) := by
    intro a ha
    have ham : a ∣ m := Nat.dvd_of_mem_divisors ha
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ham hm_pos
    have hq_pos : 0 < m / a := Nat.div_pos (Nat.le_of_dvd hm_pos ham) ha_pos
    have ha_odd : ¬ 2 ∣ a := fun h => hodd (h.trans ham)
    have hcop : Nat.Coprime a (m / a) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hg : Nat.gcd a (m / a) * Nat.gcd a (m / a) ∣ m := by
        have h1 := mul_dvd_mul (Nat.gcd_dvd_left a (m / a)) (Nat.gcd_dvd_right a (m / a))
        rwa [Nat.mul_div_cancel' ham] at h1
      exact Nat.isUnit_iff.mp (hm _ hg)
    have hmul : psi m = psi a * psi (m / a) := by
      have : a * (m / a) = m := Nat.mul_div_cancel' ham
      conv_lhs => rw [← this]
      exact psi_mul_of_coprime ha_pos hq_pos hcop
    have hpsia_ne : (psi a : ℝ) ≠ 0 := by exact_mod_cast (psi_pos_of_odd ha_odd).ne'
    have hmul_r : (psi m : ℝ) = (psi a : ℝ) * (psi (m / a) : ℝ) := by exact_mod_cast hmul
    rw [hmul_r]
    field_simp
  have hbij : ∑ a ∈ m.divisors, psi (m / a) = ∑ b ∈ m.divisors, psi b := by
    refine Finset.sum_nbij (fun a => m / a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ha), hm_pos.ne'⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors ha₁) hm_pos.ne'
      have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors ha₂) hm_pos.ne'
      rw [← h1, ← h2, heq]
    · intro b hb
      refine ⟨m / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hb), hm_pos.ne'⟩,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hm_pos.ne'⟩
  have hsum : (psi m : ℝ) * ∑ a ∈ m.divisors, (1 : ℝ) / (psi a : ℝ) = (Nat.totient m : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Nat.cast_sum, hbij,
      sum_psi_divisors_eq_totient m hm hodd]
  exact (eq_div_iff hpsim_pos.ne').mpr (by linarith)

private lemma theta_props {z₀ k : ℕ} (hz₀ : 1 ≤ z₀) (hk : 1 ≤ k) :
    let S₀ : Finset ℕ := (Finset.Icc 1 z₀).filter (fun e => Squarefree e ∧ Nat.Coprime e (2 * k))
    let G₀ : ℝ := ∑ r ∈ S₀, (1 : ℝ) / (psi r : ℝ)
    let theta : ℕ → ℝ := fun e => (Nat.totient e : ℝ) * ∑ r ∈ S₀.filter (fun r => e ∣ r),
      ((μ (r / e) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G₀ * (psi r : ℝ)))
    0 < G₀ ∧
    ((Nat.totient (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ)) * Real.log (z₀ : ℝ) ≤ G₀ ∧
    theta 1 = 1 ∧
    (∀ e ∈ S₀, |theta e| ≤ 1) ∧
    (∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, theta e₁ * theta e₂ / (Nat.totient (Nat.lcm e₁ e₂) : ℝ) = 1 / G₀) := by
  intro S₀ G₀ theta
  have hS_pos : ∀ e ∈ S₀, 0 < e := fun e he => (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
  have hS_le : ∀ e ∈ S₀, e ≤ z₀ := fun e he => (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).2
  have hS_sq : ∀ e ∈ S₀, Squarefree e := fun e he => (Finset.mem_filter.mp he).2.1
  have hS_cop : ∀ e ∈ S₀, Nat.Coprime e (2 * k) := fun e he => (Finset.mem_filter.mp he).2.2
  have hS_odd : ∀ e ∈ S₀, ¬ 2 ∣ e := fun e he h2 =>
    Nat.prime_two.not_dvd_one ((hS_cop e he).gcd_eq_one ▸ Nat.dvd_gcd h2 (dvd_mul_right 2 k))
  have h1S : 1 ∈ S₀ := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz₀⟩, squarefree_one, Nat.coprime_one_left _⟩
  have hG_pos : 0 < G₀ := by
    have h1 : (1 : ℝ) / (psi 1 : ℝ) ≤ G₀ :=
      Finset.single_le_sum (f := fun r => (1 : ℝ) / (psi r : ℝ)) (fun _ _ => by positivity) h1S
    rw [psi_one, Nat.cast_one, div_one] at h1
    linarith
  have hG_lo : ((Nat.totient (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ)) * Real.log (z₀ : ℝ) ≤ G₀ := by
    have h1 := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.selberg_G_lower_bound
      (d := 2 * k) (z := z₀) (by omega) hz₀
    refine h1.trans (Finset.sum_le_sum fun r hr => ?_)
    have hr_pos : (0 : ℝ) < (psi r : ℝ) := by exact_mod_cast psi_pos_of_odd (hS_odd r hr)
    exact one_div_le_one_div_of_le hr_pos (by exact_mod_cast psi_le_totient_of_sqf (hS_sq r hr))
  have hth1 : theta 1 = 1 := by
    dsimp only [theta]
    have hfilt : S₀.filter (fun r => 1 ∣ r) = S₀ := by ext r; simp
    rw [hfilt, Nat.totient_one, Nat.cast_one, one_mul]
    have hterm : ∀ r ∈ S₀,
        ((μ (r / 1) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G₀ * (psi r : ℝ))) =
        (1 / G₀) * ((1 : ℝ) / (psi r : ℝ)) := by
      intro r hr
      rw [Nat.div_one]
      have hmu_sq : ((μ r : ℤ) : ℝ) * ((μ r : ℤ) : ℝ) = 1 := by
        have : ((μ r : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_sqf (hS_sq r hr)
        linarith [sq ((μ r : ℤ) : ℝ)]
      calc ((μ r : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G₀ * (psi r : ℝ)))
          = (((μ r : ℤ) : ℝ) * ((μ r : ℤ) : ℝ)) / (G₀ * (psi r : ℝ)) := by ring
        _ = 1 / (G₀ * (psi r : ℝ)) := by rw [hmu_sq]
        _ = (1 / G₀) * ((1 : ℝ) / (psi r : ℝ)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    change (1 / G₀) * G₀ = 1
    exact one_div_mul_cancel hG_pos.ne'
  have hth_abs : ∀ e ∈ S₀, |theta e| ≤ 1 := by
    intro e he
    have he_pos : 0 < e := hS_pos e he
    have he_sq : Squarefree e := hS_sq e he
    have he_odd : ¬ 2 ∣ e := hS_odd e he
    have he_cop : Nat.Coprime e (2 * k) := hS_cop e he
    let Se := S₀.filter (fun t => t ≤ z₀ / e ∧ Nat.Coprime t e)
    have hth_alt : theta e = ((μ e : ℤ) : ℝ) * (Nat.totient e : ℝ) / ((psi e : ℝ) * G₀) *
        ∑ t ∈ Se, (1 : ℝ) / (psi t : ℝ) := by
      have hbij : ∑ r ∈ S₀.filter (fun r => e ∣ r),
          ((μ (r / e) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G₀ * (psi r : ℝ))) =
          ∑ t ∈ Se, ((μ e : ℤ) : ℝ) / (G₀ * (psi e : ℝ)) * ((1 : ℝ) / (psi t : ℝ)) := by
        refine Finset.sum_nbij (fun r => r / e) ?_ ?_ ?_ ?_
        · intro r hr
          obtain ⟨hrS, her⟩ := Finset.mem_filter.mp hr
          have hr_sq := hS_sq r hrS
          have hr_le := hS_le r hrS
          have ht_pos : 0 < r / e := Nat.div_pos (Nat.le_of_dvd (hS_pos r hrS) her) he_pos
          have ht_le_z : r / e ≤ z₀ := (Nat.div_le_self r e).trans hr_le
          have ht_le_ze : r / e ≤ z₀ / e := Nat.div_le_div_right hr_le
          have ht_sq : Squarefree (r / e) := hr_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd her)
          have ht_cop2k : Nat.Coprime (r / e) (2 * k) := (hS_cop r hrS).coprime_dvd_left (Nat.div_dvd_of_dvd her)
          have ht_cop_e : Nat.Coprime (r / e) e := by
            rw [Nat.coprime_iff_gcd_eq_one]
            have hg : Nat.gcd (r / e) e * Nat.gcd (r / e) e ∣ r := by
              have h1 := mul_dvd_mul (Nat.gcd_dvd_left (r / e) e) (Nat.gcd_dvd_right (r / e) e)
              rwa [Nat.div_mul_cancel her] at h1
            exact Nat.isUnit_iff.mp (hr_sq _ hg)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨ht_pos, ht_le_z⟩, ht_sq, ht_cop2k⟩, ht_le_ze, ht_cop_e⟩
        · intro r₁ hr₁ r₂ hr₂ heq
          dsimp only at heq
          have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2
          have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2
          rw [heq] at h1
          exact h1.symm.trans h2
        · intro t ht
          obtain ⟨htS, htle, htcop⟩ := Finset.mem_filter.mp ht
          have het_pos : 0 < e * t := Nat.mul_pos he_pos (hS_pos t htS)
          have het_le : e * t ≤ z₀ := by
            have := (Nat.le_div_iff_mul_le he_pos).mp htle
            linarith
          have het_sq : Squarefree (e * t) := (Nat.squarefree_mul htcop.symm).mpr ⟨he_sq, hS_sq t htS⟩
          have het_cop2k : Nat.Coprime (e * t) (2 * k) := he_cop.mul_left (hS_cop t htS)
          refine ⟨e * t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨het_pos, het_le⟩, het_sq, het_cop2k⟩, dvd_mul_right e t⟩,
            Nat.mul_div_cancel_left t he_pos⟩
        · intro r hr
          obtain ⟨hrS, her⟩ := Finset.mem_filter.mp hr
          set t := r / e
          have het : e * t = r := Nat.mul_div_cancel' her
          have hr_sq := hS_sq r hrS
          have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd (hS_pos r hrS) her) he_pos
          have ht_sq : Squarefree t := hr_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd her)
          have hcop_et : Nat.Coprime e t := by
            rw [Nat.coprime_iff_gcd_eq_one]
            have hg : Nat.gcd e t * Nat.gcd e t ∣ r := by
              have h1 := mul_dvd_mul (Nat.gcd_dvd_left e t) (Nat.gcd_dvd_right e t)
              rwa [het] at h1
            exact Nat.isUnit_iff.mp (hr_sq _ hg)
          have hmu_mul : μ r = μ e * μ t := by
            rw [← het]
            exact isMultiplicative_moebius.map_mul_of_coprime hcop_et
          have hmu_t_sq : ((μ t : ℤ) : ℝ) * ((μ t : ℤ) : ℝ) = 1 := by
            have : ((μ t : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_sqf ht_sq
            linarith [sq ((μ t : ℤ) : ℝ)]
          have hpsi_mul : (psi r : ℝ) = (psi e : ℝ) * (psi t : ℝ) := by
            rw [← het, psi_mul_of_coprime he_pos ht_pos hcop_et, Nat.cast_mul]
          rw [hmu_mul, Int.cast_mul, hpsi_mul]
          calc ((μ t : ℤ) : ℝ) * (((μ e : ℤ) : ℝ) * ((μ t : ℤ) : ℝ) /
                (G₀ * ((psi e : ℝ) * (psi t : ℝ))))
              = (((μ t : ℤ) : ℝ) * ((μ t : ℤ) : ℝ)) * ((μ e : ℤ) : ℝ) /
                (G₀ * (psi e : ℝ) * (psi t : ℝ)) := by ring
            _ = ((μ e : ℤ) : ℝ) / (G₀ * (psi e : ℝ)) * ((1 : ℝ) / (psi t : ℝ)) := by
                rw [hmu_t_sq]; ring
      dsimp only [theta]
      rw [hbij, ← Finset.mul_sum]
      ring
    rw [hth_alt]
    have hprod_le : (Nat.totient e : ℝ) / (psi e : ℝ) * ∑ t ∈ Se, (1 : ℝ) / (psi t : ℝ) ≤ G₀ := by
      rw [← sum_inv_psi_divisors_of_odd_sqf he_sq he_odd, Finset.sum_mul]
      have hpair : ∑ a ∈ e.divisors, ((1 : ℝ) / (psi a : ℝ)) * ∑ t ∈ Se, (1 : ℝ) / (psi t : ℝ) =
          ∑ p ∈ e.divisors ×ˢ Se, (1 : ℝ) / (psi (p.1 * p.2) : ℝ) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hae : a ∣ e := Nat.dvd_of_mem_divisors ha
        have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hae he_pos
        have ht_pos : 0 < t := hS_pos t (Finset.mem_filter.mp ht).1
        have htcop : Nat.Coprime t e := (Finset.mem_filter.mp ht).2.2
        rw [psi_mul_of_coprime ha_pos ht_pos (htcop.coprime_dvd_right hae).symm, Nat.cast_mul]
        ring
      rw [hpair]
      have himg_sub : (e.divisors ×ˢ Se).image (fun p => p.1 * p.2) ⊆ S₀ := by
        intro r hr
        obtain ⟨⟨a, t⟩, hp, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨ha, ht⟩ := Finset.mem_product.mp hp
        have hae : a ∣ e := Nat.dvd_of_mem_divisors ha
        obtain ⟨htS, htle, htcop⟩ := Finset.mem_filter.mp ht
        have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hae he_pos
        have ha_le : a ≤ e := Nat.le_of_dvd he_pos hae
        have hat_le : a * t ≤ z₀ := by
          have het_le : e * t ≤ z₀ := by
            have := (Nat.le_div_iff_mul_le he_pos).mp htle
            linarith
          exact (Nat.mul_le_mul_right t ha_le).trans het_le
        have hacop : Nat.Coprime a t := (htcop.coprime_dvd_right hae).symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha_pos (hS_pos t htS), hat_le⟩,
          (Nat.squarefree_mul hacop).mpr ⟨he_sq.squarefree_of_dvd hae, hS_sq t htS⟩,
          (he_cop.coprime_dvd_left hae).mul_left (hS_cop t htS)⟩
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (↑(e.divisors ×ˢ Se) : Set (ℕ × ℕ)) := by
        rintro ⟨a₁, t₁⟩ h1 ⟨a₂, t₂⟩ h2 heq
        dsimp only at heq
        obtain ⟨ha₁, ht₁⟩ := Finset.mem_product.mp h1
        obtain ⟨ha₂, ht₂⟩ := Finset.mem_product.mp h2
        have hcop1 : Nat.Coprime t₁ e := (Finset.mem_filter.mp ht₁).2.2
        have hcop2 : Nat.Coprime t₂ e := (Finset.mem_filter.mp ht₂).2.2
        have hg1 : Nat.gcd (a₁ * t₁) e = a₁ := by
          rw [mul_comm, hcop1.gcd_mul_left_cancel, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors ha₁)]
        have hg2 : Nat.gcd (a₂ * t₂) e = a₂ := by
          rw [mul_comm, hcop2.gcd_mul_left_cancel, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors ha₂)]
        have ha_eq : a₁ = a₂ := by rw [← hg1, heq, hg2]
        have ha_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ha₁) he_pos
        exact Prod.ext ha_eq (Nat.eq_of_mul_eq_mul_left ha_pos (by rwa [ha_eq] at heq ⊢))
      rw [← Finset.sum_image (f := fun r => (1 : ℝ) / (psi r : ℝ)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
    have hrew : ((μ e : ℤ) : ℝ) * (Nat.totient e : ℝ) / ((psi e : ℝ) * G₀) *
        ∑ t ∈ Se, (1 : ℝ) / (psi t : ℝ) =
        ((μ e : ℤ) : ℝ) * (((Nat.totient e : ℝ) / (psi e : ℝ) * ∑ t ∈ Se, (1 : ℝ) / (psi t : ℝ)) / G₀) := by
      ring
    rw [hrew, abs_mul]
    have hmu_abs : |((μ e : ℤ) : ℝ)| = 1 := by exact_mod_cast abs_moebius_eq_one_of_sqf he_sq
    rw [hmu_abs, one_mul]
    have hnn : 0 ≤ ((Nat.totient e : ℝ) / (psi e : ℝ) * ∑ t ∈ Se, (1 : ℝ) / (psi t : ℝ)) / G₀ :=
      div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) hG_pos.le
    rw [abs_of_nonneg hnn, div_le_one hG_pos]
    exact hprod_le
  have hmob : ∀ r ∈ S₀, ∑ e ∈ S₀.filter (fun e => r ∣ e), theta e / (Nat.totient e : ℝ) =
      ((μ r : ℤ) : ℝ) / (G₀ * (psi r : ℝ)) := by
    intro r hr
    let u : ℕ → ℝ := fun t => ((μ t : ℤ) : ℝ) / (G₀ * (psi t : ℝ))
    have hinner : ∀ e ∈ S₀.filter (fun e => r ∣ e),
        theta e / (Nat.totient e : ℝ) = ∑ t ∈ S₀.filter (fun t => e ∣ t), ((μ (t / e) : ℤ) : ℝ) * u t := by
      intro e he
      have hne : (Nat.totient e : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (hS_pos e (Finset.mem_filter.mp he).1)).ne'
      dsimp only [theta, u]
      field_simp
    rw [Finset.sum_congr rfl hinner]
    have hswap : ∑ e ∈ S₀.filter (fun e => r ∣ e), ∑ t ∈ S₀.filter (fun t => e ∣ t), ((μ (t / e) : ℤ) : ℝ) * u t =
        ∑ t ∈ S₀.filter (fun t => r ∣ t),
          (∑ e ∈ S₀.filter (fun e => r ∣ e ∧ e ∣ t), ((μ (t / e) : ℤ) : ℝ)) * u t := by
      have hL : ∑ e ∈ S₀.filter (fun e => r ∣ e), ∑ t ∈ S₀.filter (fun t => e ∣ t), ((μ (t / e) : ℤ) : ℝ) * u t =
          ∑ e ∈ S₀, ∑ t ∈ S₀, if r ∣ e ∧ e ∣ t then ((μ (t / e) : ℤ) : ℝ) * u t else 0 := by
        simp_rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hre : r ∣ e <;> simp [hre]
      have hR : ∑ t ∈ S₀.filter (fun t => r ∣ t),
          (∑ e ∈ S₀.filter (fun e => r ∣ e ∧ e ∣ t), ((μ (t / e) : ℤ) : ℝ)) * u t =
          ∑ t ∈ S₀, ∑ e ∈ S₀, if r ∣ e ∧ e ∣ t then ((μ (t / e) : ℤ) : ℝ) * u t else 0 := by
        simp_rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hrt : r ∣ t
        · simp only [hrt, ↓reduceIte]
          refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
        · simp only [hrt, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun e _ => ?_
          rw [if_neg (fun h => hrt (h.1.trans h.2))]
      rw [hL, hR, Finset.sum_comm]
    rw [hswap]
    have hkron : ∀ t ∈ S₀.filter (fun t => r ∣ t),
        (∑ e ∈ S₀.filter (fun e => r ∣ e ∧ e ∣ t), ((μ (t / e) : ℤ) : ℝ)) = if t = r then 1 else 0 := by
      intro t ht
      obtain ⟨htS, hrt⟩ := Finset.mem_filter.mp ht
      have ht_pos : 0 < t := hS_pos t htS
      have hr_pos : 0 < r := hS_pos r hr
      have hq_pos : 0 < t / r := Nat.div_pos (Nat.le_of_dvd ht_pos hrt) hr_pos
      have hbij : ∑ e ∈ S₀.filter (fun e => r ∣ e ∧ e ∣ t), ((μ (t / e) : ℤ) : ℝ) =
          ∑ d ∈ (t / r).divisors, ((μ d : ℤ) : ℝ) := by
        refine Finset.sum_nbij (fun e => t / e) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro e he
          obtain ⟨_, hre, het⟩ := Finset.mem_filter.mp he
          refine Nat.mem_divisors.mpr ⟨?_, hq_pos.ne'⟩
          obtain ⟨a, ha⟩ := hre
          obtain ⟨b, hb⟩ := het
          have hab : r * (a * b) = t := by rw [hb, ha]; ring
          have ht_e : t / e = b := by
            rw [hb, Nat.mul_div_cancel_left b (hS_pos e (Finset.mem_filter.mp he).1)]
          have ht_r : t / r = a * b := by
            rw [← hab, Nat.mul_div_cancel_left (a * b) hr_pos]
          rw [ht_e, ht_r]
          exact dvd_mul_left b a
        · intro e₁ he₁ e₂ he₂ heq
          dsimp only at heq
          have h1 := Nat.div_div_self (Finset.mem_filter.mp he₁).2.2 ht_pos.ne'
          have h2 := Nat.div_div_self (Finset.mem_filter.mp he₂).2.2 ht_pos.ne'
          rw [← h1, ← h2, heq]
        · intro d hd
          have hd_dvd : d ∣ t / r := Nat.dvd_of_mem_divisors hd
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq_pos
          have hd_t : d ∣ t := hd_dvd.trans (Nat.div_dvd_of_dvd hrt)
          have htd_pos : 0 < t / d := Nat.div_pos (Nat.le_of_dvd ht_pos hd_t) hd_pos
          have htd_le : t / d ≤ z₀ := (Nat.div_le_self t d).trans (hS_le t htS)
          have htd_sq : Squarefree (t / d) := (hS_sq t htS).squarefree_of_dvd (Nat.div_dvd_of_dvd hd_t)
          have htd_cop : Nat.Coprime (t / d) (2 * k) := (hS_cop t htS).coprime_dvd_left (Nat.div_dvd_of_dvd hd_t)
          have hr_td : r ∣ t / d := by
            obtain ⟨c, hc⟩ := hd_dvd
            have hrc : r * c * d = t := by
              calc r * c * d = r * (d * c) := by ring
                _ = r * (t / r) := by rw [← hc]
                _ = t := Nat.mul_div_cancel' hrt
            have htd_eq : t / d = r * c := by rw [← hrc, Nat.mul_div_cancel _ hd_pos]
            rw [htd_eq]
            exact dvd_mul_right r c
          refine ⟨t / d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨htd_pos, htd_le⟩, htd_sq, htd_cop⟩, hr_td, Nat.div_dvd_of_dvd hd_t⟩,
            Nat.div_div_self hd_t ht_pos.ne'⟩
      rw [hbij]
      have hmoeb : ∑ d ∈ (t / r).divisors, μ d = if t / r = 1 then 1 else 0 := by
        have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (t / r)
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
        exact h
      have hcast : ∑ d ∈ (t / r).divisors, ((μ d : ℤ) : ℝ) = if t / r = 1 then (1 : ℝ) else 0 := by
        rw [← Int.cast_sum, hmoeb]; split_ifs <;> simp
      rw [hcast]
      have heq_iff : t / r = 1 ↔ t = r := by
        constructor
        · intro h1; have := Nat.mul_div_cancel' hrt; rw [h1, mul_one] at this; exact this.symm
        · rintro rfl; exact Nat.div_self hr_pos
      by_cases htr : t = r
      · rw [if_pos htr, if_pos (heq_iff.mpr htr)]
      · rw [if_neg htr, if_neg (fun h => htr (heq_iff.mp h))]
    have hcongr : ∀ t ∈ S₀.filter (fun t => r ∣ t),
        (∑ e ∈ S₀.filter (fun e => r ∣ e ∧ e ∣ t), ((μ (t / e) : ℤ) : ℝ)) * u t =
        if t = r then u r else 0 := by
      intro t ht
      rw [hkron t ht]
      split_ifs with htr
      · subst htr; ring
      · ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq', if_pos (Finset.mem_filter.mpr ⟨hr, dvd_rfl⟩)]
  have hquad : ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, theta e₁ * theta e₂ / (Nat.totient (Nat.lcm e₁ e₂) : ℝ) = 1 / G₀ := by
    have hexp : ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, theta e₁ * theta e₂ / (Nat.totient (Nat.lcm e₁ e₂) : ℝ) =
        ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, ∑ r ∈ S₀,
          if r ∣ e₁ ∧ r ∣ e₂ then
            (psi r : ℝ) * (theta e₁ / (Nat.totient e₁ : ℝ)) * (theta e₂ / (Nat.totient e₂ : ℝ))
          else 0 := by
      refine Finset.sum_congr rfl fun e₁ he₁ => Finset.sum_congr rfl fun e₂ he₂ => ?_
      have h1 := totient_lcm_inv_eq_sum_psi (hS_sq e₁ he₁) (hS_sq e₂ he₂) (hS_odd e₁ he₁)
      have hdiv_eq : (Nat.gcd e₁ e₂).divisors = S₀.filter (fun r => r ∣ e₁ ∧ r ∣ e₂) := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨h12, _⟩
          have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos h12.1 (hS_pos e₁ he₁)
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos,
            (Nat.le_of_dvd (hS_pos e₁ he₁) h12.1).trans (hS_le e₁ he₁)⟩,
            (hS_sq e₁ he₁).squarefree_of_dvd h12.1, (hS_cop e₁ he₁).coprime_dvd_left h12.1⟩, h12⟩
        · rintro ⟨_, h12⟩
          exact ⟨h12, (Nat.gcd_pos_of_pos_left e₂ (hS_pos e₁ he₁)).ne'⟩
      rw [div_eq_mul_one_div, h1, Finset.mul_sum, hdiv_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hexp]
    have hswap : ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, ∑ r ∈ S₀,
        (if r ∣ e₁ ∧ r ∣ e₂ then
          (psi r : ℝ) * (theta e₁ / (Nat.totient e₁ : ℝ)) * (theta e₂ / (Nat.totient e₂ : ℝ))
        else 0) =
        ∑ r ∈ S₀, (psi r : ℝ) * (∑ e ∈ S₀.filter (fun e => r ∣ e), theta e / (Nat.totient e : ℝ)) ^ 2 := by
      have h1 : ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, ∑ r ∈ S₀,
          (if r ∣ e₁ ∧ r ∣ e₂ then
            (psi r : ℝ) * (theta e₁ / (Nat.totient e₁ : ℝ)) * (theta e₂ / (Nat.totient e₂ : ℝ))
          else 0) =
          ∑ r ∈ S₀, ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀,
          (if r ∣ e₁ ∧ r ∣ e₂ then
            (psi r : ℝ) * (theta e₁ / (Nat.totient e₁ : ℝ)) * (theta e₂ / (Nat.totient e₂ : ℝ))
          else 0) := by
        calc ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, ∑ r ∈ S₀, _
            = ∑ e₁ ∈ S₀, ∑ r ∈ S₀, ∑ e₂ ∈ S₀, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r ∈ S₀, ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, _ := Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      by_cases hr1 : r ∣ e₁
      · simp only [hr1, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun e₂ _ => ?_
        split_ifs <;> ring
      · simp only [hr1, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hswap]
    have hterm : ∀ r ∈ S₀,
        (psi r : ℝ) * (∑ e ∈ S₀.filter (fun e => r ∣ e), theta e / (Nat.totient e : ℝ)) ^ 2 =
        (1 / G₀ ^ 2) * ((1 : ℝ) / (psi r : ℝ)) := by
      intro r hr
      rw [hmob r hr]
      have hpsir_ne : (psi r : ℝ) ≠ 0 := by exact_mod_cast (psi_pos_of_odd (hS_odd r hr)).ne'
      have hGne : G₀ ≠ 0 := hG_pos.ne'
      have hmu_sq : ((μ r : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_sqf (hS_sq r hr)
      rw [div_pow, hmu_sq]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    change (1 / G₀ ^ 2) * G₀ = 1 / G₀
    have hGne : G₀ ≠ 0 := hG_pos.ne'
    field_simp
  exact ⟨hG_pos, hG_lo, hth1, hth_abs, hquad⟩

-- ============================================================================
-- Section 4: Congruence counting on intervals `Ioc A B`
-- ============================================================================

private lemma card_Icc_modEq_err {t M r : ℕ} (hM : 1 ≤ M) (hr : r < M) :
    |(((Finset.Icc 1 t).filter (fun m => m ≡ r [MOD M])).card : ℝ) - (t : ℝ) / (M : ℝ)| ≤ 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  by_cases hr0 : r = 0
  · have hcard : ((Finset.Icc 1 t).filter (fun m => m ≡ r [MOD M])).card = t / M := by
      have himg : (Finset.Icc 1 t).filter (fun m => m ≡ r [MOD M]) =
          (Finset.Icc 1 (t / M)).image (fun q => M * q) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, hr0]
        constructor
        · rintro ⟨⟨h1, hmt⟩, hmod⟩
          obtain ⟨q, rfl⟩ := (Nat.modEq_zero_iff_dvd).mp hmod
          refine ⟨q, ⟨Nat.pos_of_mul_pos_left (show 0 < M * q by omega),
            (Nat.le_div_iff_mul_le hM).mpr (by rw [mul_comm]; exact hmt)⟩, rfl⟩
        · rintro ⟨q, ⟨hq1, hqt⟩, rfl⟩
          refine ⟨⟨Nat.mul_pos hM hq1, ?_⟩, (Nat.modEq_zero_iff_dvd).mpr (dvd_mul_right M q)⟩
          have := (Nat.le_div_iff_mul_le hM).mp hqt
          linarith
      rw [himg, Finset.card_image_of_injOn]
      · rw [Nat.card_Icc, Nat.add_sub_cancel]
      · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left hM hab
    rw [hcard]
    have h1 : ((t / M : ℕ) : ℝ) * (M : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.div_mul_le_self t M
    have h2 : (t : ℝ) < (((t / M : ℕ) : ℝ) + 1) * (M : ℝ) := by
      have : t < (t / M + 1) * M := by
        have := Nat.div_add_mod t M; have := Nat.mod_lt t hM; nlinarith
      exact_mod_cast this
    have hdiv1 : ((t / M : ℕ) : ℝ) ≤ (t : ℝ) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr h1
    have hdiv2 : (t : ℝ) / (M : ℝ) < ((t / M : ℕ) : ℝ) + 1 := (div_lt_iff₀ hM_pos).mpr h2
    rw [abs_le]
    constructor <;> linarith
  · have hr_pos : 1 ≤ r := by omega
    by_cases htr : t < r
    · have hemp : (Finset.Icc 1 t).filter (fun m => m ≡ r [MOD M]) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m hm hmod
        have h1 : m % M = m := Nat.mod_eq_of_lt (by have := (Finset.mem_Icc.mp hm).2; omega)
        have h2 : r % M = r := Nat.mod_eq_of_lt hr
        have h3 : m % M = r % M := hmod
        have := (Finset.mem_Icc.mp hm).2
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (by positivity), div_le_one hM_pos]
      exact_mod_cast (show t ≤ M by omega)
    · have hcard : ((Finset.Icc 1 t).filter (fun m => m ≡ r [MOD M])).card = (t - r) / M + 1 := by
        have himg : (Finset.Icc 1 t).filter (fun m => m ≡ r [MOD M]) =
            (Finset.range ((t - r) / M + 1)).image (fun q => M * q + r) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨⟨_, hmt⟩, hmod⟩
            have hrem : m % M = r := by
              have h1 : r % M = r := Nat.mod_eq_of_lt hr
              have h2 : m % M = r % M := hmod
              omega
            refine ⟨m / M, ?_, by have := Nat.div_add_mod m M; omega⟩
            have hle : m / M ≤ (t - r) / M := by
              refine (Nat.le_div_iff_mul_le hM).mpr ?_
              have := Nat.div_add_mod m M
              rw [mul_comm]
              omega
            omega
          · rintro ⟨q, hq, rfl⟩
            have hq_le : q ≤ (t - r) / M := by omega
            have hmq : M * q ≤ t - r := by
              have := (Nat.le_div_iff_mul_le hM).mp hq_le
              linarith
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            change (M * q + r) % M = r % M
            rw [Nat.mul_add_mod]
        rw [himg, Finset.card_image_of_injOn]
        · rw [Finset.card_range]
        · intro a _ b _ hab
          dsimp only at hab
          have : M * a = M * b := by omega
          exact Nat.eq_of_mul_eq_mul_left hM this
      rw [hcard]
      have h1 : ((t - r) / M) * M ≤ t - r := Nat.div_mul_le_self (t - r) M
      have h2 : t - r < ((t - r) / M + 1) * M := by
        have := Nat.div_add_mod (t - r) M; have := Nat.mod_lt (t - r) hM; nlinarith
      have hlo : (t : ℝ) < ((((t - r) / M + 1 : ℕ) : ℝ) + 1) * (M : ℝ) := by
        have hstep : ((t - r) / M + 1 + 1) * M = ((t - r) / M + 1) * M + M := by ring
        have : t < ((t - r) / M + 1 + 1) * M := by omega
        exact_mod_cast this
      have hhi : ((((t - r) / M + 1 : ℕ) : ℝ) - 1) * (M : ℝ) ≤ (t : ℝ) := by
        have : ((t - r) / M) * M ≤ t := by omega
        have hcast : (((t - r) / M : ℕ) : ℝ) * (M : ℝ) ≤ (t : ℝ) := by exact_mod_cast this
        push_cast
        linarith
      have hdiv1 : (t : ℝ) / (M : ℝ) < (((t - r) / M + 1 : ℕ) : ℝ) + 1 := (div_lt_iff₀ hM_pos).mpr hlo
      have hdiv2 : (((t - r) / M + 1 : ℕ) : ℝ) - 1 ≤ (t : ℝ) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr hhi
      rw [abs_le]
      constructor <;> linarith

private lemma filter_Ioc_cong_empty {A B k E D : ℕ} (hnc : ¬ Nat.Coprime D (2 * k * E)) :
    (Finset.Ioc A B).filter (fun m => E ∣ m ∧ D ∣ 2 * k * m + 1) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro m _ ⟨hEm, hDm⟩
  apply hnc
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd D (2 * k * E)
  have hgD : g ∣ D := Nat.gcd_dvd_left D (2 * k * E)
  have hgE : g ∣ 2 * k * E := Nat.gcd_dvd_right D (2 * k * E)
  have h1 : g ∣ 2 * k * m + 1 := hgD.trans hDm
  have h2 : g ∣ 2 * k * m := hgE.trans (mul_dvd_mul_left (2 * k) hEm)
  have h3 : g ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact Nat.eq_one_of_dvd_one h3

private lemma card_Ioc_cong_err {A B k E D : ℕ} (hAB : A ≤ B) (_hk : 1 ≤ k) (hE : 1 ≤ E) (hD : 1 ≤ D)
    (hcop : Nat.Coprime D (2 * k * E)) :
    |(((Finset.Ioc A B).filter (fun m => E ∣ m ∧ D ∣ 2 * k * m + 1)).card : ℝ) -
      ((B - A : ℕ) : ℝ) / ((E * D : ℕ) : ℝ)| ≤ 2 := by
  have hED_pos : 1 ≤ E * D := Nat.mul_pos hE hD
  have hED_pos_r : (0 : ℝ) < ((E * D : ℕ) : ℝ) := by exact_mod_cast hED_pos
  have hex_j0 : ∃ j₀ : ℕ, j₀ < D ∧ D ∣ 2 * k * E * j₀ + 1 := by
    by_cases hD1 : D = 1
    · subst hD1; exact ⟨0, by omega, one_dvd _⟩
    · have : NeZero D := ⟨by omega⟩
      let u : (ZMod D)ˣ := ZMod.unitOfCoprime (2 * k * E) hcop.symm
      set j₀ : ℕ := (-((u⁻¹ : (ZMod D)ˣ) : ZMod D)).val
      refine ⟨j₀, ZMod.val_lt _, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      have hj0 : (j₀ : ZMod D) = -((u⁻¹ : (ZMod D)ˣ) : ZMod D) := ZMod.natCast_zmod_val _
      rw [hj0]
      have hu : ((2 * k * E : ℕ) : ZMod D) = (u : ZMod D) := by
        simp [u, ZMod.coe_unitOfCoprime]
      have hcast : (2 : ZMod D) * (k : ZMod D) * (E : ZMod D) = ((2 * k * E : ℕ) : ZMod D) := by
        push_cast; ring
      rw [hcast, hu, mul_neg, Units.mul_inv, neg_add_cancel]
  obtain ⟨j₀, hj₀_lt, hj₀_dvd⟩ := hex_j0
  set r₀ : ℕ := E * j₀
  have hr₀_lt : r₀ < E * D := Nat.mul_lt_mul_of_pos_left hj₀_lt hE
  have hiff : ∀ m : ℕ, (E ∣ m ∧ D ∣ 2 * k * m + 1) ↔ m ≡ r₀ [MOD (E * D)] := by
    intro m
    constructor
    · rintro ⟨⟨j, rfl⟩, hDm⟩
      have hdiff : D ∣ 2 * k * E * j + 1 ∧ D ∣ 2 * k * E * j₀ + 1 := by
        refine ⟨?_, hj₀_dvd⟩
        simpa [mul_assoc] using hDm
      have hmod1 : 2 * k * E * j + 1 ≡ 2 * k * E * j₀ + 1 [MOD D] :=
        ((Nat.modEq_zero_iff_dvd).mpr hdiff.1).trans ((Nat.modEq_zero_iff_dvd).mpr hdiff.2).symm
      have hmod2 : 2 * k * E * j ≡ 2 * k * E * j₀ [MOD D] := Nat.ModEq.add_right_cancel' 1 hmod1
      have hmodj : j ≡ j₀ [MOD D] := hmod2.cancel_left_of_coprime hcop
      simpa [r₀] using hmodj.mul_left' E
    · intro hmod
      have hEm : E ∣ m := by
        have h1 : m ≡ E * j₀ [MOD E] := hmod.of_dvd (dvd_mul_right E D)
        have h2 : E * j₀ ≡ 0 [MOD E] := (Nat.modEq_zero_iff_dvd).mpr (dvd_mul_right E j₀)
        exact (Nat.modEq_zero_iff_dvd).mp (h1.trans h2)
      have hDm : D ∣ 2 * k * m + 1 := by
        have h1 : m ≡ r₀ [MOD D] := hmod.of_dvd (dvd_mul_left D E)
        have h2 : 2 * k * m + 1 ≡ 2 * k * r₀ + 1 [MOD D] := (h1.mul_left (2 * k)).add_right 1
        have h3 : 2 * k * r₀ + 1 ≡ 0 [MOD D] := by
          have : 2 * k * r₀ + 1 = 2 * k * E * j₀ + 1 := by dsimp only [r₀]; ring
          rw [this]
          exact (Nat.modEq_zero_iff_dvd).mpr hj₀_dvd
        exact (Nat.modEq_zero_iff_dvd).mp (h2.trans h3)
      exact ⟨hEm, hDm⟩
  have hfilt_eq : (Finset.Ioc A B).filter (fun m => E ∣ m ∧ D ∣ 2 * k * m + 1) =
      (Finset.Ioc A B).filter (fun m => m ≡ r₀ [MOD (E * D)]) := by
    ext m; simp only [Finset.mem_filter, hiff]
  rw [hfilt_eq]
  have hcard_add : ((Finset.Ioc A B).filter (fun m => m ≡ r₀ [MOD (E * D)])).card +
      ((Finset.Icc 1 A).filter (fun m => m ≡ r₀ [MOD (E * D)])).card =
      ((Finset.Icc 1 B).filter (fun m => m ≡ r₀ [MOD (E * D)])).card := by
    have hunion : (Finset.Ioc A B).filter (fun m => m ≡ r₀ [MOD (E * D)]) ∪
        (Finset.Icc 1 A).filter (fun m => m ≡ r₀ [MOD (E * D)]) =
        (Finset.Icc 1 B).filter (fun m => m ≡ r₀ [MOD (E * D)]) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
      constructor
      · rintro (⟨⟨h1, h2⟩, hm⟩ | ⟨⟨h1, h2⟩, hm⟩)
        · exact ⟨⟨by omega, h2⟩, hm⟩
        · exact ⟨⟨h1, by omega⟩, hm⟩
      · rintro ⟨⟨h1, h2⟩, hm⟩
        by_cases hmA : m ≤ A
        · exact Or.inr ⟨⟨h1, hmA⟩, hm⟩
        · exact Or.inl ⟨⟨by omega, h2⟩, hm⟩
    have hdisj : Disjoint ((Finset.Ioc A B).filter (fun m => m ≡ r₀ [MOD (E * D)]))
        ((Finset.Icc 1 A).filter (fun m => m ≡ r₀ [MOD (E * D)])) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm1).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).2
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcard_r : (((Finset.Ioc A B).filter (fun m => m ≡ r₀ [MOD (E * D)])).card : ℝ) =
      (((Finset.Icc 1 B).filter (fun m => m ≡ r₀ [MOD (E * D)])).card : ℝ) -
      (((Finset.Icc 1 A).filter (fun m => m ≡ r₀ [MOD (E * D)])).card : ℝ) := by
    have : (((Finset.Ioc A B).filter (fun m => m ≡ r₀ [MOD (E * D)])).card : ℝ) +
        (((Finset.Icc 1 A).filter (fun m => m ≡ r₀ [MOD (E * D)])).card : ℝ) =
        (((Finset.Icc 1 B).filter (fun m => m ≡ r₀ [MOD (E * D)])).card : ℝ) := by
      exact_mod_cast hcard_add
    linarith
  have hBA_cast : ((B - A : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) := Nat.cast_sub hAB
  rw [hcard_r, hBA_cast]
  have hdecomp :
      (((Finset.Icc 1 B).filter (fun m => m ≡ r₀ [MOD (E * D)])).card : ℝ) -
      (((Finset.Icc 1 A).filter (fun m => m ≡ r₀ [MOD (E * D)])).card : ℝ) -
      ((B : ℝ) - (A : ℝ)) / ((E * D : ℕ) : ℝ) =
      ((((Finset.Icc 1 B).filter (fun m => m ≡ r₀ [MOD (E * D)])).card : ℝ) - (B : ℝ) / ((E * D : ℕ) : ℝ)) -
      ((((Finset.Icc 1 A).filter (fun m => m ≡ r₀ [MOD (E * D)])).card : ℝ) - (A : ℝ) / ((E * D : ℕ) : ℝ)) := by
    ring
  rw [hdecomp]
  have hB := card_Icc_modEq_err (t := B) hED_pos hr₀_lt
  have hA := card_Icc_modEq_err (t := A) hED_pos hr₀_lt
  exact (abs_sub _ _).trans (by linarith)

-- ============================================================================
-- Section 5: Double-sieve expansion and bound for fixed shift `k`
-- ============================================================================

private lemma bound_double_sieve_of_k {A B k z₀ z : ℕ}
    (hAB : A ≤ B) (hk : 1 ≤ k) (hz₀ : 2 ≤ z₀) (hz : 2 ≤ z) (hMz : 2 * k * z₀ ^ 2 ≤ z) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    let S₀ : Finset ℕ := (Finset.Icc 1 z₀).filter (fun e => Squarefree e ∧ Nat.Coprime e (2 * k))
    let G₀ : ℝ := ∑ r ∈ S₀, (1 : ℝ) / (psi r : ℝ)
    let theta : ℕ → ℝ := fun e => (Nat.totient e : ℝ) * ∑ r ∈ S₀.filter (fun r => e ∣ r),
      ((μ (r / e) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G₀ * (psi r : ℝ)))
    ∑ m ∈ Finset.Ioc A B,
      (∑ e ∈ S₀.filter (fun e => e ∣ m), theta e) ^ 2 *
      (∑ d ∈ Sodd.filter (fun d => d ∣ 2 * k * m + 1), lam d) ^ 2 ≤
    ((B - A : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) ^ 2 /
      (Real.log (z : ℝ) * Real.log (z₀ : ℝ)) +
    ((B - A : ℕ) : ℝ) * (1 + Real.log (z₀ : ℝ)) ^ 3 *
      (6 * (1 + Real.log ((2 * k * z₀ ^ 2 : ℕ) : ℝ))) ^ 2 *
      (5 * (1 + Real.log (2 * ((2 * k * z₀ ^ 2 : ℕ) : ℝ)))) / (Real.log (z : ℝ)) ^ 2 +
    2 * (z₀ : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
  intro S Sodd G lam S₀ G₀ theta
  have hz1 : 1 ≤ z := by omega
  have hz₀1 : 1 ≤ z₀ := by omega
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z₀ by omega))
  obtain ⟨hG₀_pos, hG₀_lo, _, hth_abs, hth_quad⟩ := theta_props (z₀ := z₀) (k := k) hz₀1 hk
  change 0 < G₀ at hG₀_pos
  change ((Nat.totient (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ)) * Real.log (z₀ : ℝ) ≤ G₀ at hG₀_lo
  change ∀ e ∈ S₀, |theta e| ≤ 1 at hth_abs
  change ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, theta e₁ * theta e₂ / (Nat.totient (Nat.lcm e₁ e₂) : ℝ) = 1 / G₀ at hth_quad
  have hlam_abs : ∀ d ∈ S, |lam d| ≤ 1 := selberg_lam_abs_le_one hz1
  have hG_ge_log : Real.log (z : ℝ) ≤ G := by
    have h := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.selberg_G_lower_bound
      (d := 1) (z := z) le_rfl hz1
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul] at h
    have heq : (Finset.Icc 1 z).filter (fun m => Squarefree m ∧ Nat.Coprime m 1) = S := by
      ext m; simp [S]
    rwa [heq] at h
  have hG_pos : 0 < G := lt_of_lt_of_le hlogz_pos hG_ge_log
  -- Step 1: Expand both squares and swap the sum over m to the inside
  have hexp :
      ∑ m ∈ Finset.Ioc A B,
        (∑ e ∈ S₀.filter (fun e => e ∣ m), theta e) ^ 2 *
        (∑ d ∈ Sodd.filter (fun d => d ∣ 2 * k * m + 1), lam d) ^ 2 =
      ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, theta e₁ * theta e₂ *
        ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, lam d₁ * lam d₂ *
          (((Finset.Ioc A B).filter (fun m => Nat.lcm e₁ e₂ ∣ m ∧ Nat.lcm d₁ d₂ ∣ 2 * k * m + 1)).card : ℝ) := by
    have hpt : ∀ m ∈ Finset.Ioc A B,
        (∑ e ∈ S₀.filter (fun e => e ∣ m), theta e) ^ 2 *
        (∑ d ∈ Sodd.filter (fun d => d ∣ 2 * k * m + 1), lam d) ^ 2 =
        ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
          if Nat.lcm e₁ e₂ ∣ m ∧ Nat.lcm d₁ d₂ ∣ 2 * k * m + 1 then
            theta e₁ * theta e₂ * (lam d₁ * lam d₂)
          else 0 := by
      intro m _
      have h1 : (∑ e ∈ S₀.filter (fun e => e ∣ m), theta e) ^ 2 =
          ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, if Nat.lcm e₁ e₂ ∣ m then theta e₁ * theta e₂ else 0 := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        by_cases h1 : e₁ ∣ m
        · simp only [h1, ↓reduceIte]
          refine Finset.sum_congr rfl fun e₂ _ => ?_
          by_cases h2 : e₂ ∣ m
          · rw [if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
          · rw [if_neg h2, if_neg (fun h => h2 ((Nat.dvd_lcm_right e₁ e₂).trans h))]
        · simp only [h1, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun e₂ _ => ?_
          rw [if_neg (fun h => h1 ((Nat.dvd_lcm_left e₁ e₂).trans h))]
      have h2 : (∑ d ∈ Sodd.filter (fun d => d ∣ 2 * k * m + 1), lam d) ^ 2 =
          ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, if Nat.lcm d₁ d₂ ∣ 2 * k * m + 1 then lam d₁ * lam d₂ else 0 := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        by_cases h1 : d₁ ∣ 2 * k * m + 1
        · simp only [h1, ↓reduceIte]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          by_cases h2 : d₂ ∣ 2 * k * m + 1
          · rw [if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
          · rw [if_neg h2, if_neg (fun h => h2 ((Nat.dvd_lcm_right d₁ d₂).trans h))]
        · simp only [h1, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun d₂ _ => ?_
          rw [if_neg (fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h))]
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases he : Nat.lcm e₁ e₂ ∣ m <;> by_cases hd : Nat.lcm d₁ d₂ ∣ 2 * k * m + 1 <;> simp [he, hd]
    rw [Finset.sum_congr rfl hpt]
    calc ∑ m ∈ Finset.Ioc A B, ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, _
        = ∑ e₁ ∈ S₀, ∑ m ∈ Finset.Ioc A B, ∑ e₂ ∈ S₀, ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, _ := Finset.sum_comm
      _ = ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, ∑ m ∈ Finset.Ioc A B, ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, ∑ d₁ ∈ Sodd, ∑ m ∈ Finset.Ioc A B, ∑ d₂ ∈ Sodd, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, ∑ m ∈ Finset.Ioc A B, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, theta e₁ * theta e₂ *
            ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, lam d₁ * lam d₂ *
              (((Finset.Ioc A B).filter (fun m => Nat.lcm e₁ e₂ ∣ m ∧ Nat.lcm d₁ d₂ ∣ 2 * k * m + 1)).card : ℝ) := by
          refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring
  rw [hexp]
  -- Step 2: Split each congruence count into main term + AP error
  let Cnt (e₁ e₂ d₁ d₂ : ℕ) : ℝ :=
    (((Finset.Ioc A B).filter (fun m => Nat.lcm e₁ e₂ ∣ m ∧ Nat.lcm d₁ d₂ ∣ 2 * k * m + 1)).card : ℝ)
  let MT_c (e₁ e₂ d₁ d₂ : ℕ) : ℝ :=
    if Nat.Coprime (Nat.lcm d₁ d₂) (2 * k * Nat.lcm e₁ e₂) then
      ((B - A : ℕ) : ℝ) / ((Nat.lcm e₁ e₂ * Nat.lcm d₁ d₂ : ℕ) : ℝ)
    else 0
  let Err_c (e₁ e₂ d₁ d₂ : ℕ) : ℝ := Cnt e₁ e₂ d₁ d₂ - MT_c e₁ e₂ d₁ d₂
  have hsplit_ap :
      (∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, theta e₁ * theta e₂ *
        ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, lam d₁ * lam d₂ * Cnt e₁ e₂ d₁ d₂) =
      (∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, theta e₁ * theta e₂ *
        ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, lam d₁ * lam d₂ * MT_c e₁ e₂ d₁ d₂) +
      (∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, theta e₁ * theta e₂ *
        ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, lam d₁ * lam d₂ * Err_c e₁ e₂ d₁ d₂) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₂ _ => by dsimp only [Err_c]; ring
  rw [hsplit_ap]
  -- Bound the AP error sum by 2 * z₀^2 * z^2
  have herr_ap :
      ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, theta e₁ * theta e₂ *
        ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, lam d₁ * lam d₂ * Err_c e₁ e₂ d₁ d₂ ≤
      2 * (z₀ : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
    have hterm_le : ∀ e₁ ∈ S₀, ∀ e₂ ∈ S₀, ∀ d₁ ∈ Sodd, ∀ d₂ ∈ Sodd,
        theta e₁ * theta e₂ * (lam d₁ * lam d₂ * Err_c e₁ e₂ d₁ d₂) ≤ 2 := by
      intro e₁ he₁ e₂ he₂ d₁ hd₁ d₂ hd₂
      have he₁_pos : 0 < e₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₁).1).1
      have he₂_pos : 0 < e₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₂).1).1
      have hd₁S : d₁ ∈ S := (Finset.mem_filter.mp hd₁).1
      have hd₂S : d₂ ∈ S := (Finset.mem_filter.mp hd₂).1
      have hd₁_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁S).1).1
      have hd₂_pos : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂S).1).1
      have h1 : |theta e₁ * theta e₂| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (hth_abs e₁ he₁) (hth_abs e₂ he₂) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
      have h2 : |lam d₁ * lam d₂| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (hlam_abs d₁ hd₁S) (hlam_abs d₂ hd₂S) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
      have h3 : |Err_c e₁ e₂ d₁ d₂| ≤ 2 := by
        dsimp only [Err_c, Cnt, MT_c]
        by_cases hcop : Nat.Coprime (Nat.lcm d₁ d₂) (2 * k * Nat.lcm e₁ e₂)
        · rw [if_pos hcop]
          exact card_Ioc_cong_err hAB hk (Nat.lcm_pos he₁_pos he₂_pos) (Nat.lcm_pos hd₁_pos hd₂_pos) hcop
        · rw [if_neg hcop, filter_Ioc_cong_empty hcop, Finset.card_empty, Nat.cast_zero, sub_self, abs_zero]
          norm_num
      have habs : |theta e₁ * theta e₂ * (lam d₁ * lam d₂ * Err_c e₁ e₂ d₁ d₂)| ≤ 2 := by
        rw [abs_mul (theta e₁ * theta e₂), abs_mul (lam d₁ * lam d₂)]
        have h23 : |lam d₁ * lam d₂| * |Err_c e₁ e₂ d₁ d₂| ≤ 2 :=
          (mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)).trans_eq (one_mul 2)
        exact (mul_le_mul h1 h23 (by positivity) (by norm_num)).trans_eq (one_mul 2)
      exact (le_abs_self _).trans habs
    have hcard0 : (S₀.card : ℝ) ≤ (z₀ : ℝ) := by
      have hsub : S₀ ⊆ Finset.Icc 1 z₀ := Finset.filter_subset _ _
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact_mod_cast this
    have hcardz : (Sodd.card : ℝ) ≤ (z : ℝ) := by
      have hsub : Sodd ⊆ Finset.Icc 1 z := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact_mod_cast this
    calc ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, theta e₁ * theta e₂ *
            ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, lam d₁ * lam d₂ * Err_c e₁ e₂ d₁ d₂
        = ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
            theta e₁ * theta e₂ * (lam d₁ * lam d₂ * Err_c e₁ e₂ d₁ d₂) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
      _ ≤ ∑ _e₁ ∈ S₀, ∑ _e₂ ∈ S₀, ∑ _d₁ ∈ Sodd, ∑ _d₂ ∈ Sodd, (2 : ℝ) :=
          Finset.sum_le_sum fun e₁ he₁ => Finset.sum_le_sum fun e₂ he₂ =>
            Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ =>
              hterm_le e₁ he₁ e₂ he₂ d₁ hd₁ d₂ hd₂
      _ = 2 * (S₀.card : ℝ) ^ 2 * (Sodd.card : ℝ) ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (z₀ : ℝ) ^ 2 * (z : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard0 2) (by norm_num))
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardz 2) (by positivity) (by positivity)
  -- Step 3: Evaluate the main sum using Q_{2 * k * E} approximation
  let QM (M : ℕ) : ℝ := ∑ d₁ ∈ S, ∑ d₂ ∈ S,
    if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0
  have hMT_rew :
      ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, theta e₁ * theta e₂ *
        ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, lam d₁ * lam d₂ * MT_c e₁ e₂ d₁ d₂ =
      ((B - A : ℕ) : ℝ) * ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀,
        (theta e₁ * theta e₂ / (Nat.lcm e₁ e₂ : ℝ)) * QM (2 * k * Nat.lcm e₁ e₂) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    have hinner : ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, lam d₁ * lam d₂ * MT_c e₁ e₂ d₁ d₂ =
        (((B - A : ℕ) : ℝ) / (Nat.lcm e₁ e₂ : ℝ)) * QM (2 * k * Nat.lcm e₁ e₂) := by
      have hSodd_eq : ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
          (if Nat.Coprime (Nat.lcm d₁ d₂) (2 * k * Nat.lcm e₁ e₂) then
            lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0) =
          QM (2 * k * Nat.lcm e₁ e₂) := by
        dsimp only [QM, Sodd]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        by_cases h1 : ¬ 2 ∣ d₁
        · rw [if_pos h1, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          by_cases h2 : ¬ 2 ∣ d₂
          · rw [if_pos h2]
          · rw [if_neg h2]
            symm
            rw [if_neg]
            intro hcop
            have h2d₂ : 2 ∣ d₂ := not_not.mp h2
            have h2l : 2 ∣ Nat.lcm d₁ d₂ := h2d₂.trans (Nat.dvd_lcm_right d₁ d₂)
            have h2m : 2 ∣ 2 * k * Nat.lcm e₁ e₂ := by rw [mul_assoc]; exact dvd_mul_right 2 _
            exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2l h2m)
        · rw [if_neg h1]
          symm
          refine Finset.sum_eq_zero fun d₂ _ => ?_
          rw [if_neg]
          intro hcop
          have h2d₁ : 2 ∣ d₁ := not_not.mp h1
          have h2l : 2 ∣ Nat.lcm d₁ d₂ := h2d₁.trans (Nat.dvd_lcm_left d₁ d₂)
          have h2m : 2 ∣ 2 * k * Nat.lcm e₁ e₂ := by rw [mul_assoc]; exact dvd_mul_right 2 _
          exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2l h2m)
      rw [← hSodd_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      dsimp only [MT_c]
      split_ifs
      · push_cast; ring
      · ring
    rw [hinner]
    ring
  rw [hMT_rew]
  -- Split QM(2kE) = ((2kE)/φ(2kE))/G + (QM(2kE) - ((2kE)/φ(2kE))/G)
  have hQ_split :
      ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, (theta e₁ * theta e₂ / (Nat.lcm e₁ e₂ : ℝ)) * QM (2 * k * Nat.lcm e₁ e₂) =
      (((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) * (1 / G) * (1 / G₀) +
      ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, (theta e₁ * theta e₂ / (Nat.lcm e₁ e₂ : ℝ)) *
        (QM (2 * k * Nat.lcm e₁ e₂) -
          (((2 * k * Nat.lcm e₁ e₂ : ℕ) : ℝ) / (Nat.totient (2 * k * Nat.lcm e₁ e₂) : ℝ)) / G) := by
    have hlead :
        (((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) * (1 / G) * (1 / G₀) =
        ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, (theta e₁ * theta e₂ / (Nat.lcm e₁ e₂ : ℝ)) *
          ((((2 * k * Nat.lcm e₁ e₂ : ℕ) : ℝ) / (Nat.totient (2 * k * Nat.lcm e₁ e₂) : ℝ)) / G) := by
      rw [← hth_quad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ he₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ he₂ => ?_
      have he₁_pos : 0 < e₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₁).1).1
      have he₂_pos : 0 < e₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₂).1).1
      have hcop1 : Nat.Coprime e₁ (2 * k) := (Finset.mem_filter.mp he₁).2.2
      have hcop2 : Nat.Coprime e₂ (2 * k) := (Finset.mem_filter.mp he₂).2.2
      have hcopE : Nat.Coprime (2 * k) (Nat.lcm e₁ e₂) := by
        have hdvd : Nat.lcm e₁ e₂ ∣ e₁ * e₂ := ⟨Nat.gcd e₁ e₂, by linarith [Nat.gcd_mul_lcm e₁ e₂]⟩
        exact ((hcop1.mul_left hcop2).coprime_dvd_left hdvd).symm
      rw [Nat.totient_mul hcopE]
      have hE_ne : (Nat.lcm e₁ e₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos he₁_pos he₂_pos).ne'
      push_cast
      have hcancel :
          (((2 * k : ℕ) : ℝ) * (Nat.lcm e₁ e₂ : ℝ) /
            ((Nat.totient (2 * k) : ℝ) * (Nat.totient (Nat.lcm e₁ e₂) : ℝ))) / (Nat.lcm e₁ e₂ : ℝ) =
          ((2 * k : ℕ) : ℝ) / ((Nat.totient (2 * k) : ℝ) * (Nat.totient (Nat.lcm e₁ e₂) : ℝ)) := by
        rw [div_div, mul_comm ((Nat.totient (2 * k) : ℝ) * _), ← div_div, mul_div_cancel_right₀ _ hE_ne]
      have hrew :
          (theta e₁ * theta e₂ / (Nat.lcm e₁ e₂ : ℝ)) *
            ((((2 * k : ℕ) : ℝ) * (Nat.lcm e₁ e₂ : ℝ) /
              ((Nat.totient (2 * k) : ℝ) * (Nat.totient (Nat.lcm e₁ e₂) : ℝ))) / G) =
          (theta e₁ * theta e₂ / G) *
            ((((2 * k : ℕ) : ℝ) * (Nat.lcm e₁ e₂ : ℝ) /
              ((Nat.totient (2 * k) : ℝ) * (Nat.totient (Nat.lcm e₁ e₂) : ℝ))) / (Nat.lcm e₁ e₂ : ℝ)) := by
        ring
      have hcast2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; rfl
      rw [← hcast2k, hrew, hcancel]
      ring
    rw [hlead, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₂ _ => by ring
  rw [hQ_split, mul_add]
  have hlead_le :
      ((B - A : ℕ) : ℝ) * ((((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) * (1 / G) * (1 / G₀)) ≤
      ((B - A : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) ^ 2 /
        (Real.log (z : ℝ) * Real.log (z₀ : ℝ)) := by
    have hinvG : 1 / G ≤ 1 / Real.log (z : ℝ) := one_div_le_one_div_of_le hlogz_pos hG_ge_log
    have hphi2k_pos : (0 : ℝ) < (Nat.totient (2 * k) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hinvG₀ : 1 / G₀ ≤ (((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) / Real.log (z₀ : ℝ) := by
      have hlo_pos : 0 < ((Nat.totient (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ)) * Real.log (z₀ : ℝ) := by positivity
      have h1 := one_div_le_one_div_of_le hlo_pos hG₀_lo
      have h2 : 1 / (((Nat.totient (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ)) * Real.log (z₀ : ℝ)) =
          (((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) / Real.log (z₀ : ℝ) := by
        have hne1 : (Nat.totient (2 * k) : ℝ) ≠ 0 := hphi2k_pos.ne'
        have hne2 : ((2 * k : ℕ) : ℝ) ≠ 0 := by positivity
        have hne3 : Real.log (z₀ : ℝ) ≠ 0 := hlogz₀_pos.ne'
        field_simp
      rwa [h2] at h1
    have hprod : ((((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) * (1 / G) * (1 / G₀)) ≤
        (((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) ^ 2 / (Real.log (z : ℝ) * Real.log (z₀ : ℝ)) := by
      calc (((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) * (1 / G) * (1 / G₀)
          ≤ (((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) * (1 / Real.log (z : ℝ)) *
              ((((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) / Real.log (z₀ : ℝ)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hinvG (by positivity)) hinvG₀ (by positivity) (by positivity)
        _ = (((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) ^ 2 / (Real.log (z : ℝ) * Real.log (z₀ : ℝ)) := by
            ring
    calc ((B - A : ℕ) : ℝ) * ((((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) * (1 / G) * (1 / G₀))
        ≤ ((B - A : ℕ) : ℝ) * ((((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) ^ 2 /
            (Real.log (z : ℝ) * Real.log (z₀ : ℝ))) := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
      _ = ((B - A : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) ^ 2 /
            (Real.log (z : ℝ) * Real.log (z₀ : ℝ)) := by ring
  have hqerr_le :
      ((B - A : ℕ) : ℝ) * ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, (theta e₁ * theta e₂ / (Nat.lcm e₁ e₂ : ℝ)) *
        (QM (2 * k * Nat.lcm e₁ e₂) -
          (((2 * k * Nat.lcm e₁ e₂ : ℕ) : ℝ) / (Nat.totient (2 * k * Nat.lcm e₁ e₂) : ℝ)) / G) ≤
      ((B - A : ℕ) : ℝ) * (1 + Real.log (z₀ : ℝ)) ^ 3 *
        (6 * (1 + Real.log ((2 * k * z₀ ^ 2 : ℕ) : ℝ))) ^ 2 *
        (5 * (1 + Real.log (2 * ((2 * k * z₀ ^ 2 : ℕ) : ℝ)))) / (Real.log (z : ℝ)) ^ 2 := by
    set Bnd : ℝ := (6 * (1 + Real.log ((2 * k * z₀ ^ 2 : ℕ) : ℝ))) ^ 2 *
      (5 * (1 + Real.log (2 * ((2 * k * z₀ ^ 2 : ℕ) : ℝ)))) / (Real.log (z : ℝ)) ^ 2
    have hterm : ∀ e₁ ∈ S₀, ∀ e₂ ∈ S₀,
        (theta e₁ * theta e₂ / (Nat.lcm e₁ e₂ : ℝ)) *
          (QM (2 * k * Nat.lcm e₁ e₂) -
            (((2 * k * Nat.lcm e₁ e₂ : ℕ) : ℝ) / (Nat.totient (2 * k * Nat.lcm e₁ e₂) : ℝ)) / G) ≤
        ((1 : ℝ) / (Nat.lcm e₁ e₂ : ℝ)) * Bnd := by
      intro e₁ he₁ e₂ he₂
      have he₁_pos : 0 < e₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₁).1).1
      have he₂_pos : 0 < e₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₂).1).1
      have he₁_le : e₁ ≤ z₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₁).1).2
      have he₂_le : e₂ ≤ z₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₂).1).2
      set E := Nat.lcm e₁ e₂
      have hE_pos : 0 < E := Nat.lcm_pos he₁_pos he₂_pos
      have hE_le : E ≤ z₀ ^ 2 := by
        have hdvd : E ∣ e₁ * e₂ := ⟨Nat.gcd e₁ e₂, by linarith [Nat.gcd_mul_lcm e₁ e₂]⟩
        calc E ≤ e₁ * e₂ := Nat.le_of_dvd (Nat.mul_pos he₁_pos he₂_pos) hdvd
          _ ≤ z₀ * z₀ := Nat.mul_le_mul he₁_le he₂_le
          _ = z₀ ^ 2 := (sq z₀).symm
      set M := 2 * k * E
      have hM_pos : 1 ≤ M := Nat.mul_pos (by omega) hE_pos
      have hM_le_max : M ≤ 2 * k * z₀ ^ 2 := Nat.mul_le_mul_left (2 * k) hE_le
      have hM_le_z : M ≤ z := hM_le_max.trans hMz
      have happrox := selberg_quad_coprime_approx (z := z) (M := M) hz1 hM_pos hM_le_z
      change |QM M - ((M : ℝ) / (Nat.totient M : ℝ)) / G| ≤
        ((M : ℝ) / (Nat.totient M : ℝ)) ^ 2 * (5 * (1 + Real.log (2 * (M : ℝ)))) / G ^ 2 at happrox
      have hC_le : (M : ℝ) / (Nat.totient M : ℝ) ≤ 6 * (1 + Real.log ((2 * k * z₀ ^ 2 : ℕ) : ℝ)) := by
        refine (nat_div_totient_le hM_pos).trans ?_
        have hlog_le : Real.log (M : ℝ) ≤ Real.log ((2 * k * z₀ ^ 2 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hM_pos) (by exact_mod_cast hM_le_max)
        linarith
      have hlog2M : Real.log (2 * (M : ℝ)) ≤ Real.log (2 * ((2 * k * z₀ ^ 2 : ℕ) : ℝ)) :=
        Real.log_le_log (by positivity) (by exact mul_le_mul_of_nonneg_left (by exact_mod_cast hM_le_max) (by norm_num))
      have h2kz0 : 1 ≤ 2 * k * z₀ ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
      have hlog_nn1 : 0 ≤ Real.log ((2 * k * z₀ ^ 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast h2kz0)
      have hlog_nn2 : 0 ≤ Real.log (2 * ((2 * k * z₀ ^ 2 : ℕ) : ℝ)) :=
        Real.log_nonneg (by
          have : (1 : ℝ) ≤ ((2 * k * z₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2kz0
          linarith only [this])
      have happrox2 : |QM M - ((M : ℝ) / (Nat.totient M : ℝ)) / G| ≤ Bnd := by
        refine happrox.trans ?_
        dsimp only [Bnd]
        have hnum : ((M : ℝ) / (Nat.totient M : ℝ)) ^ 2 * (5 * (1 + Real.log (2 * (M : ℝ)))) ≤
            (6 * (1 + Real.log ((2 * k * z₀ ^ 2 : ℕ) : ℝ))) ^ 2 *
              (5 * (1 + Real.log (2 * ((2 * k * z₀ ^ 2 : ℕ) : ℝ)))) := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) hC_le 2) (by linarith only [hlog2M]) ?_ (by positivity)
          have h1 : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by
            have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
            linarith only [this])
          linarith only [h1]
        have hden : (Real.log (z : ℝ)) ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hlogz_pos.le hG_ge_log 2
        exact (div_le_div_of_nonneg_right hnum (sq_nonneg G)).trans
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlogz_pos) hden)
      have hth12 : |theta e₁ * theta e₂| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (hth_abs e₁ he₁) (hth_abs e₂ he₂) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
      have habs : |(theta e₁ * theta e₂ / (E : ℝ)) * (QM M - ((M : ℝ) / (Nat.totient M : ℝ)) / G)| ≤
          ((1 : ℝ) / (E : ℝ)) * Bnd := by
        rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < (E : ℝ) by exact_mod_cast hE_pos)]
        have hdiv : |theta e₁ * theta e₂| / (E : ℝ) ≤ 1 / (E : ℝ) :=
          div_le_div_of_nonneg_right hth12 (by exact_mod_cast hE_pos.le)
        exact mul_le_mul hdiv happrox2 (abs_nonneg _) (by positivity)
      exact (le_abs_self _).trans habs
    have hsum_lcm : ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, (1 : ℝ) / (Nat.lcm e₁ e₂ : ℝ) ≤ (1 + Real.log (z₀ : ℝ)) ^ 3 := by
      have h1 := sum_inv_lcm_le_harmonic_cube (z := z₀) (S' := S₀) (Finset.filter_subset _ _)
      have h2 := harmonic_le_one_add_log hz₀1
      exact h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h2 3)
    have hBnd_nn : 0 ≤ Bnd := by
      dsimp only [Bnd]
      have h2kz0 : 1 ≤ 2 * k * z₀ ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
      have h1 : 0 ≤ Real.log (2 * ((2 * k * z₀ ^ 2 : ℕ) : ℝ)) :=
        Real.log_nonneg (by
          have : (1 : ℝ) ≤ ((2 * k * z₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2kz0
          linarith only [this])
      positivity
    have hsum_le :
        ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, (theta e₁ * theta e₂ / (Nat.lcm e₁ e₂ : ℝ)) *
          (QM (2 * k * Nat.lcm e₁ e₂) -
            (((2 * k * Nat.lcm e₁ e₂ : ℕ) : ℝ) / (Nat.totient (2 * k * Nat.lcm e₁ e₂) : ℝ)) / G) ≤
        (1 + Real.log (z₀ : ℝ)) ^ 3 * Bnd := by
      calc ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, _
          ≤ ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, ((1 : ℝ) / (Nat.lcm e₁ e₂ : ℝ)) * Bnd :=
            Finset.sum_le_sum fun e₁ he₁ => Finset.sum_le_sum fun e₂ he₂ => hterm e₁ he₁ e₂ he₂
        _ = (∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, (1 : ℝ) / (Nat.lcm e₁ e₂ : ℝ)) * Bnd := by
            simp_rw [← Finset.sum_mul]
        _ ≤ (1 + Real.log (z₀ : ℝ)) ^ 3 * Bnd := mul_le_mul_of_nonneg_right hsum_lcm hBnd_nn
    calc ((B - A : ℕ) : ℝ) * ∑ e₁ ∈ S₀, ∑ e₂ ∈ S₀, _
        ≤ ((B - A : ℕ) : ℝ) * ((1 + Real.log (z₀ : ℝ)) ^ 3 * Bnd) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
      _ = ((B - A : ℕ) : ℝ) * (1 + Real.log (z₀ : ℝ)) ^ 3 *
            (6 * (1 + Real.log ((2 * k * z₀ ^ 2 : ℕ) : ℝ))) ^ 2 *
            (5 * (1 + Real.log (2 * ((2 * k * z₀ ^ 2 : ℕ) : ℝ)))) / (Real.log (z : ℝ)) ^ 2 := by
          dsimp only [Bnd]; ring
  linarith only [hlead_le, hqerr_le, herr_ap]

-- ============================================================================
-- Section 6: Constant lower bound on `∑ q ∈ Q, 1 / (q - 1)` via Chebyshev
-- ============================================================================

private lemma card_primes_Ioc_four_lower :
    ∃ T₀ : ℝ, 65536 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      (1 / 4 : ℝ) * t / Real.log t ≤ (((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime).card : ℝ) := by
  have hup := Chebyshev.eventually_primeCounting_le (ε := 1 / 100) (by norm_num)
  rw [Filter.eventually_atTop] at hup
  obtain ⟨M₁, hM₁⟩ := hup
  have hlog_o := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 1000 by norm_num)
  rw [Filter.eventually_atTop] at hlog_o
  obtain ⟨M₂, hM₂⟩ := hlog_o
  set T₀ := max (max (4 * M₁) (4 * M₂)) 65536
  refine ⟨T₀, le_max_right _ _, fun t ht => ?_⟩
  have ht65536 : 65536 ≤ t := (le_max_right _ _).trans ht
  have ht4M₁ : 4 * M₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have ht4M₂ : 4 * M₂ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have ht_pos : 0 < t := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hlog4_lt : Real.log 4 < 1.39 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have hlogt_ge : 8 * Real.log 4 ≤ Real.log t := by
    have hpow : (4 : ℝ) ^ 8 ≤ t := by norm_num; linarith
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlogt4 : (7 / 8 : ℝ) * Real.log t ≤ Real.log (t / 4) := by
    rw [Real.log_div ht_pos.ne' (by norm_num)]
    linarith
  have hlogt4_pos : 0 < Real.log (t / 4) := by linarith
  have hlo : (65 / 100 : ℝ) * t / Real.log t ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
    have hpi := Chebyshev.pi_ge' (x := t) (by linarith)
    have hlogt2 : Real.log (t + 2) ≤ (1 / 1000 : ℝ) * (t + 2) := by
      have h := hM₂ (t + 2) (by linarith)
      dsimp only [id] at h
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
        abs_of_nonneg (by linarith)] at h
      exact h
    have hnum : (65 / 100 : ℝ) * t ≤ (t - 1) * Real.log 2 - Real.log (t + 2) := by
      have h2 := Real.log_two_gt_d9
      nlinarith
    exact (div_le_div_of_nonneg_right hnum hlogt_pos.le).trans hpi
  have hhi : (Nat.primeCounting ⌊t / 4⌋₊ : ℝ) ≤ (40 / 100 : ℝ) * t / Real.log t := by
    have hpi := hM₁ (t / 4) (by linarith)
    have hnum : (Real.log 4 + 1 / 100) * (t / 4) ≤ (35 / 100 : ℝ) * t := by
      nlinarith only [hlog4_lt, ht_pos]
    calc (Nat.primeCounting ⌊t / 4⌋₊ : ℝ)
        ≤ (Real.log 4 + 1 / 100) * (t / 4) / Real.log (t / 4) := hpi
      _ ≤ (35 / 100 : ℝ) * t / Real.log (t / 4) := div_le_div_of_nonneg_right hnum hlogt4_pos.le
      _ ≤ (35 / 100 : ℝ) * t / ((7 / 8 : ℝ) * Real.log t) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogt4
      _ = (40 / 100 : ℝ) * t / Real.log t := by ring
  have hcard_eq : ((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime).card + Nat.primeCounting ⌊t / 4⌋₊ =
      Nat.primeCounting ⌊t⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_eq_filter_Icc_one]
    have hle : ⌊t / 4⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono (by linarith)
    have hunion : (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime =
        (Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime ∪ (Finset.Icc 1 ⌊t / 4⌋₊).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle' : p ≤ ⌊t / 4⌋₊
        · exact Or.inr ⟨⟨h1, hle'⟩, hp⟩
        · exact Or.inl ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨by omega, h2⟩, hp⟩
        · exact ⟨⟨h1, by omega⟩, hp⟩
    have hdisj : Disjoint ((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime)
        ((Finset.Icc 1 ⌊t / 4⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcard_r : (((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting ⌊t⌋₊ : ℝ) - (Nat.primeCounting ⌊t / 4⌋₊ : ℝ) := by
    have : (((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime).card : ℝ) +
        (Nat.primeCounting ⌊t / 4⌋₊ : ℝ) = (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
      exact_mod_cast hcard_eq
    linarith
  rw [hcard_r]
  have hsub : (65 / 100 : ℝ) * t / Real.log t - (40 / 100 : ℝ) * t / Real.log t =
      (1 / 4 : ℝ) * t / Real.log t := by ring
  linarith

private lemma sum_inv_Q_const_lower :
    ∃ U_Q : ℕ, 2 ≤ U_Q ∧ ∀ u : ℕ, U_Q ≤ u →
      let x : ℕ := u ^ 13
      let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
      (1 / 100 : ℝ) ≤ ∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := by
  obtain ⟨T₀, hT₀_ge, hpi⟩ := card_primes_Ioc_four_lower
  obtain ⟨U_log, hUlog⟩ :=
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.exists_large_log 100
  refine ⟨max (max (Nat.ceil T₀) U_log) 16, by omega, fun u hu => ?_⟩
  have huT₀ : T₀ ≤ (u : ℝ) := (Nat.le_ceil T₀).trans (by exact_mod_cast (le_trans (le_max_left _ _) (le_max_left _ _)).trans hu)
  have huL : U_log ≤ u := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hu
  have hu16 : 16 ≤ u := (le_max_right _ _).trans hu
  have hu2 : 2 ≤ u := by omega
  set x : ℕ := u ^ 13
  set Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < u) 13
  have hlogu_ge : (100 : ℝ) ≤ Real.log (u : ℝ) := hUlog u huL
  have hlogx_eq : Real.log (x : ℝ) = 13 * Real.log (u : ℝ) := by
    dsimp only [x]; push_cast; rw [Real.log_pow]; ring
  have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
  set a : ℝ := ((u ^ 4 : ℕ) : ℝ)
  set b : ℝ := ((u ^ 6 : ℕ) : ℝ)
  have ha_ge : T₀ ≤ a := by
    have : u ≤ u ^ 4 := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    exact huT₀.trans (show (u : ℝ) ≤ a by dsimp only [a]; exact_mod_cast this)
  have ha_pos : 0 < a := lt_of_lt_of_le (by linarith) ha_ge
  have hba_eq : b / a = (u : ℝ) ^ 2 := by
    dsimp only [a, b]; push_cast
    have hu_ne : (u : ℝ) ≠ 0 := by positivity
    field_simp
  have hba_ge : (16 : ℝ) ≤ b / a := by
    rw [hba_eq]
    have : (16 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu16
    nlinarith
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_lt : Real.log 4 < 1.39 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  set K : ℕ := ⌊Real.log (b / a) / Real.log 4⌋₊
  have hlogba : Real.log (b / a) = (2 / 13 : ℝ) * Real.log (x : ℝ) := by
    rw [hba_eq, Real.log_pow, hlogx_eq]; push_cast; ring
  have hK_ge : (1 / 13 : ℝ) * Real.log (x : ℝ) / Real.log 4 ≤ (K : ℝ) := by
    have h1 : Real.log (b / a) / Real.log 4 - 1 < (K : ℝ) := by
      have := Nat.lt_floor_add_one (Real.log (b / a) / Real.log 4)
      linarith
    rw [hlogba] at h1
    have h2 : (1 : ℝ) ≤ (1 / 13 : ℝ) * Real.log (x : ℝ) / Real.log 4 := by
      rw [one_le_div hlog4_pos]
      linarith
    have hhalf : (2 / 13 : ℝ) * Real.log (x : ℝ) / Real.log 4 =
        2 * ((1 / 13 : ℝ) * Real.log (x : ℝ) / Real.log 4) := by ring
    linarith only [h1, h2, hhalf]
  let B (k : ℕ) : Finset ℕ := (Finset.Ioc ⌊a * (4 : ℝ) ^ k⌋₊ ⌊a * (4 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime
  have hB_sub : ∀ k ∈ Finset.range K, B k ⊆ Q := by
    intro k hk q hq
    have hk_lt : k < K := Finset.mem_range.mp hk
    obtain ⟨hqIoc, hqp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_lo, hq_hi⟩ := Finset.mem_Ioc.mp hqIoc
    have hu4_lt_q : u ^ 4 < q := by
      have h1 : u ^ 4 ≤ ⌊a * (4 : ℝ) ^ k⌋₊ := by
        refine Nat.le_floor ?_
        have hpow : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
        simpa [a] using le_mul_of_one_le_right ha_pos.le hpow
      omega
    have hq_le_u6 : q ≤ u ^ 6 := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ Real.log (b / a) / Real.log 4 := by
        have : (k + 1 : ℕ) ≤ K := hk_lt
        exact (show ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) by exact_mod_cast this).trans
          (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog4_pos.le))
      have h4pow : (4 : ℝ) ^ (k + 1) ≤ b / a := by
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
        exact (le_div_iff₀ hlog4_pos).mp hk1
      have hmul : a * (4 : ℝ) ^ (k + 1) ≤ b := by
        have := (le_div_iff₀ ha_pos).mp h4pow
        linarith
      have hqr : (q : ℝ) ≤ b := ((show (q : ℝ) ≤ (⌊a * (4 : ℝ) ^ (k + 1)⌋₊ : ℝ) by exact_mod_cast hq_hi).trans
        (Nat.floor_le (by positivity))).trans hmul
      dsimp only [b] at hqr
      exact_mod_cast hqr
    have hq_le_x : q ≤ x := hq_le_u6.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hq_pow : q ^ 500 < x ^ 251 := by
      calc q ^ 500 ≤ (u ^ 6) ^ 500 := Nat.pow_le_pow_left hq_le_u6 500
        _ = u ^ 3000 := by rw [← pow_mul]
        _ < u ^ 3263 := Nat.pow_lt_pow_right (by omega) (by omega)
        _ = (u ^ 13) ^ 251 := by rw [← pow_mul]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hu4_lt_q, hq_le_x⟩, hqp, hq_pow⟩
  have hB_disj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) B := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq1 hq2
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ⌊a * (4 : ℝ) ^ (k₁ + 1)⌋₊ ≤ ⌊a * (4 : ℝ) ^ k₂⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)) ha_pos.le)
      omega
    · have hle : ⌊a * (4 : ℝ) ^ (k₂ + 1)⌋₊ ≤ ⌊a * (4 : ℝ) ^ k₁⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)) ha_pos.le)
      omega
  have hB_sum : ∀ k ∈ Finset.range K,
      (1 / 4 : ℝ) / Real.log (x : ℝ) ≤ ∑ q ∈ B k, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := by
    intro k hk
    set t : ℝ := a * (4 : ℝ) ^ (k + 1)
    have ht_ge : T₀ ≤ t :=
      ha_ge.trans (le_mul_of_one_le_right ha_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)))
    have ht_pos : 0 < t := by linarith
    have ht_le_x : t ≤ (x : ℝ) := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ Real.log (b / a) / Real.log 4 := by
        have : (k + 1 : ℕ) ≤ K := Finset.mem_range.mp hk
        exact (show ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) by exact_mod_cast this).trans
          (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog4_pos.le))
      have h4pow : (4 : ℝ) ^ (k + 1) ≤ b / a := by
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
        exact (le_div_iff₀ hlog4_pos).mp hk1
      have htb : t ≤ b := by have := (le_div_iff₀ ha_pos).mp h4pow; dsimp only [t]; linarith
      have hbx : b ≤ (x : ℝ) := by
        dsimp only [b, x]
        exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < u) (by omega : 6 ≤ 13)
      exact htb.trans hbx
    have ht4 : t / 4 = a * (4 : ℝ) ^ k := by dsimp only [t]; rw [pow_succ]; ring
    have hcard := hpi t ht_ge
    rw [ht4] at hcard
    have hterm : ∀ q ∈ B k, (1 : ℝ) / t ≤ (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := by
      intro q hq
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2
      have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
        have := hqp.two_le; exact_mod_cast (show 0 < q - 1 by omega)
      have hq_fl : q ≤ ⌊t⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ t := by
        have h1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
        have h2 : (q : ℝ) ≤ t := (show (q : ℝ) ≤ (⌊t⌋₊ : ℝ) by exact_mod_cast hq_fl).trans (Nat.floor_le ht_pos.le)
        exact h1.trans h2
      exact div_le_div_of_nonneg_left (by norm_num) hq1_pos hq1_le
    have hlog_le : Real.log t ≤ Real.log (x : ℝ) := Real.log_le_log ht_pos ht_le_x
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    calc (1 / 4 : ℝ) / Real.log (x : ℝ)
        ≤ (1 / 4 : ℝ) / Real.log t := div_le_div_of_nonneg_left (by norm_num) hlogt_pos hlog_le
      _ = ((1 / 4 : ℝ) * t / Real.log t) * ((1 : ℝ) / t) := by field_simp
      _ ≤ ((B k).card : ℝ) * ((1 : ℝ) / t) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _q ∈ B k, (1 : ℝ) / t := by simp
      _ ≤ ∑ q ∈ B k, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := Finset.sum_le_sum hterm
  have hbiUnion_sub : (Finset.range K).biUnion B ⊆ Q := Finset.biUnion_subset.mpr hB_sub
  calc (1 / 100 : ℝ)
      ≤ ((1 / 13 : ℝ) * Real.log (x : ℝ) / Real.log 4) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) := by
        have hEq : ((1 / 13 : ℝ) * Real.log (x : ℝ) / Real.log 4) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) =
            1 / (52 * Real.log 4) := by field_simp; ring
        rw [hEq, div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
    _ ≤ (K : ℝ) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) := mul_le_mul_of_nonneg_right hK_ge (by positivity)
    _ = ∑ _k ∈ Finset.range K, (1 / 4 : ℝ) / Real.log (x : ℝ) := by simp
    _ ≤ ∑ k ∈ Finset.range K, ∑ q ∈ B k, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := Finset.sum_le_sum hB_sum
    _ = ∑ q ∈ (Finset.range K).biUnion B, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := (Finset.sum_biUnion hB_disj).symm
    _ ≤ ∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub (fun _ _ _ => by positivity)

-- ============================================================================
-- Section 7: Final assembly of the near-boundary odd-progression bound
-- ============================================================================

private lemma sqrt8_bounds (n : ℕ) :
    let r := Nat.sqrt (Nat.sqrt (Nat.sqrt n))
    r ^ 8 ≤ n ∧ n < (r + 1) ^ 8 := by
  intro r
  set a := Nat.sqrt n
  set b := Nat.sqrt a
  have ha1 : a * a ≤ n := Nat.sqrt_le n
  have ha2 : n < (a + 1) * (a + 1) := Nat.lt_succ_sqrt n
  have hb1 : b * b ≤ a := Nat.sqrt_le a
  have hb2 : a < (b + 1) * (b + 1) := Nat.lt_succ_sqrt a
  have hr1 : r * r ≤ b := Nat.sqrt_le b
  have hr2 : b < (r + 1) * (r + 1) := Nat.lt_succ_sqrt b
  constructor
  · have h1 : r ^ 2 ≤ b := by nlinarith
    have h2 : r ^ 4 ≤ a := by
      calc r ^ 4 = (r ^ 2) * (r ^ 2) := by ring
        _ ≤ b * b := Nat.mul_le_mul h1 h1
        _ ≤ a := hb1
    calc r ^ 8 = (r ^ 4) * (r ^ 4) := by ring
      _ ≤ a * a := Nat.mul_le_mul h2 h2
      _ ≤ n := ha1
  · have h1 : b + 1 ≤ (r + 1) ^ 2 := by nlinarith
    have h2 : a + 1 ≤ (r + 1) ^ 4 := by
      have : a < (b + 1) ^ 2 := by nlinarith
      have : (b + 1) ^ 2 ≤ ((r + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      have : ((r + 1) ^ 2) ^ 2 = (r + 1) ^ 4 := by ring
      omega
    have h3 : n < (a + 1) ^ 2 := by nlinarith
    have h4 : (a + 1) ^ 2 ≤ ((r + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left h2 2
    have h5 : ((r + 1) ^ 4) ^ 2 = (r + 1) ^ 8 := by ring
    omega

private lemma main_param_bounds {u : ℕ} (hu2 : 2 ≤ u)
    (hlogu : ((10 : ℝ) ^ 40) ^ 32 ≤ Real.log (u : ℝ)) :
    let x : ℕ := u ^ 13
    let z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
    let L : ℕ := Nat.log 2 x
    let r : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt L))
    let z₀ : ℕ := 2 ^ r
    let X : ℝ := Real.log (x : ℝ)
    let t : ℝ := X ^ (1 / 32 : ℝ)
    4 ≤ x ∧ 0 < (x : ℝ) ∧ 0 < X ∧ (10 : ℝ) ^ 40 ≤ t ∧ t ^ 32 = X ∧
    1 ≤ L ∧ 2 ≤ z₀ ∧ 2 ≤ z ∧
    (1 / 8 : ℝ) * t ^ 4 ≤ Real.log (z₀ : ℝ) ∧ Real.log (z₀ : ℝ) ≤ 2 * t ^ 4 ∧
    (1 / 4 : ℝ) * t ^ 32 ≤ Real.log (z : ℝ) ∧
    Real.log (L : ℝ) ≤ 33 * t ∧
    1 + Real.log (((L ^ 6 : ℕ) : ℝ)) ≤ 200 * t ∧
    1 + Real.log ((2 * L ^ 6 : ℕ) : ℝ) ≤ 201 * t ∧
    1 + Real.log ((2 * L ^ 6 * z₀ ^ 2 : ℕ) : ℝ) ≤ 5 * t ^ 4 ∧
    1 + Real.log (2 * ((2 * L ^ 6 * z₀ ^ 2 : ℕ) : ℝ)) ≤ 5 * t ^ 4 ∧
    2 * L ^ 6 * z₀ ^ 2 ≤ z ∧ z₀ ^ 1000 ≤ x ^ 249 := by
  intro x z L r z₀ X t
  have hx_ge4 : 4 ≤ x := by
    dsimp only [x]
    calc 4 ≤ 2 ^ 13 := by norm_num
      _ ≤ u ^ 13 := Nat.pow_le_pow_left hu2 13
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hX_eq : X = 13 * Real.log (u : ℝ) := by
    dsimp only [X, x]; push_cast; rw [Real.log_pow]; ring
  have hX_ge : ((10 : ℝ) ^ 40) ^ 32 ≤ X := by
    have hnn : (0 : ℝ) ≤ ((10 : ℝ) ^ 40) ^ 32 := by positivity
    linarith only [hlogu, hX_eq, hnn]
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge
  have ht_ge : (10 : ℝ) ^ 40 ≤ t := by
    have h1 : (((10 : ℝ) ^ 40) ^ 32) ^ (1 / 32 : ℝ) ≤ X ^ (1 / 32 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hX_ge (by norm_num)
    have h2 : (((10 : ℝ) ^ 40) ^ 32) ^ (1 / 32 : ℝ) = (10 : ℝ) ^ 40 := by
      rw [← Real.rpow_natCast ((10 : ℝ) ^ 40) 32, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [h2] at h1
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have ht_ge10 : (10 : ℝ) ≤ t := by linarith only [ht_ge, show (10 : ℝ) ≤ (10 : ℝ) ^ 40 by norm_num]
  have ht32 : t ^ 32 = X := by
    dsimp only [t]
    rw [← Real.rpow_natCast (X ^ (1 / 32 : ℝ)) 32, ← Real.rpow_mul hX_pos.le]
    norm_num
  have ht_le_t4 : t ≤ t ^ 4 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 4 := pow_le_pow_right₀ (by linarith only [ht_ge10]) (by omega)
  have ht4_ge4 : (4 : ℝ) ≤ t ^ 4 := by linarith only [ht_ge10, ht_le_t4]
  have ht4_le_t32 : t ^ 4 * (10 : ℝ) ^ 40 ≤ t ^ 32 := by
    have h28 : (10 : ℝ) ^ 40 ≤ t ^ 28 := by
      calc (10 : ℝ) ^ 40 ≤ t := ht_ge
        _ = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 28 := pow_le_pow_right₀ (by linarith only [ht_ge10]) (by omega)
    calc t ^ 4 * (10 : ℝ) ^ 40 ≤ t ^ 4 * t ^ 28 := mul_le_mul_of_nonneg_left h28 (by positivity)
      _ = t ^ 32 := by ring
  have ht32_big : (1000 : ℝ) ≤ t ^ 32 := by
    have h1 : (10 : ℝ) ^ 32 ≤ t ^ 32 := pow_le_pow_left₀ (by norm_num) ht_ge10 32
    linarith only [h1, show (1000 : ℝ) ≤ (10 : ℝ) ^ 32 by norm_num]
  have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
  have hL_pos : 1 ≤ L := by
    have := Nat.log_mono_right (b := 2) hx_ge4
    have h4 : Nat.log 2 4 = 2 := by decide +kernel
    omega
  have hL_hi : (L : ℝ) ≤ 2 * t ^ 32 := by
    have h1 : 2 ^ L ≤ x := Nat.pow_log_le_self 2 (by omega)
    have h2 : Real.log (((2 ^ L : ℕ) : ℝ)) ≤ X := Real.log_le_log (by positivity) (by exact_mod_cast h1)
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h2
    have h3 : (1 / 2 : ℝ) * (L : ℝ) ≤ (L : ℝ) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left hlog2_lo.le (Nat.cast_nonneg L)
      linarith only [this]
    linarith only [h2, h3, ht32]
  have hL_lo : (1 / 2 : ℝ) * t ^ 32 ≤ (L : ℝ) := by
    have h1 : x < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    have h2 : X < Real.log (((2 ^ (L + 1) : ℕ) : ℝ)) := Real.log_lt_log hx_pos (by exact_mod_cast h1)
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h2
    have hL1 : ((L + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
      push_cast
      have h1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
      linarith only [h1']
    have h3 : ((L + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * (L : ℝ) := by
      have := mul_le_mul hL1 hlog2_hi.le (Real.log_nonneg (by norm_num)) (by positivity)
      linarith only [this]
    linarith only [h2, h3, ht32]
  have hr8 := sqrt8_bounds L
  have hr_hi : (r : ℝ) ≤ 2 * t ^ 4 := by
    have h1 : (r : ℝ) ^ 8 ≤ (2 * t ^ 4) ^ 8 := by
      have hr8_r : (r : ℝ) ^ 8 ≤ (L : ℝ) := by exact_mod_cast hr8.1
      have hpow : (2 * t ^ 4) ^ 8 = 256 * t ^ 32 := by ring
      have hnn : (0 : ℝ) ≤ t ^ 32 := by positivity
      linarith only [hr8_r, hL_hi, hpow, hnn]
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) h1
  have hr_lo : (1 / 4 : ℝ) * t ^ 4 ≤ (r : ℝ) := by
    have h1 : ((1 / 2 : ℝ) * t ^ 4) ^ 8 ≤ ((r + 1 : ℕ) : ℝ) ^ 8 := by
      have hr8_r : (L : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 8 := by exact_mod_cast hr8.2
      have hpow : ((1 / 2 : ℝ) * t ^ 4) ^ 8 = (1 / 256 : ℝ) * t ^ 32 := by ring
      have hnn : (0 : ℝ) ≤ t ^ 32 := by positivity
      linarith only [hr8_r, hL_lo, hpow, hnn]
    have h2 : (1 / 2 : ℝ) * t ^ 4 ≤ ((r + 1 : ℕ) : ℝ) := le_of_pow_le_pow_left₀ (by omega) (by positivity) h1
    push_cast at h2
    linarith only [h2, ht4_ge4]
  have hr_ge1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by linarith only [hr_lo, ht4_ge4]
    exact_mod_cast this
  have hz₀_ge2 : 2 ≤ z₀ := by
    dsimp only [z₀]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_ge1
  have hlogz₀_eq : Real.log (z₀ : ℝ) = (r : ℝ) * Real.log 2 := by
    dsimp only [z₀]; push_cast; rw [Real.log_pow]
  have hlogz₀_lo : (1 / 8 : ℝ) * t ^ 4 ≤ Real.log (z₀ : ℝ) := by
    have h1 := mul_le_mul hr_lo hlog2_lo.le (by norm_num) (Nat.cast_nonneg r)
    linarith only [h1, hlogz₀_eq]
  have hlogz₀_hi : Real.log (z₀ : ℝ) ≤ 2 * t ^ 4 := by
    have h1 := mul_le_mul hr_hi hlog2_hi.le (Real.log_nonneg (by norm_num)) (by positivity)
    linarith only [h1, hlogz₀_eq]
  have hz_pos_r : (1 / 2 : ℝ) * (x : ℝ) ^ (499 / 1000 : ℝ) ≤ (z : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((x : ℝ) ^ (499 / 1000 : ℝ))
    have hge2 : (2 : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) := by
      rw [← Real.log_le_log_iff (by norm_num) (by positivity), Real.log_rpow hx_pos]
      change Real.log 2 ≤ (499 / 1000 : ℝ) * X
      linarith only [hlog2_hi, ht32_big, ht32]
    linarith only [hfl, hge2]
  have hz_ge2 : 2 ≤ z := by
    have hge4 : (4 : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) := by
      rw [← Real.log_le_log_iff (by norm_num) (by positivity), Real.log_rpow hx_pos]
      change Real.log 4 ≤ (499 / 1000 : ℝ) * X
      have h4 : Real.log 4 < 2 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]; push_cast; linarith only [hlog2_hi]
      linarith only [h4, ht32_big, ht32]
    have h2r : (2 : ℝ) ≤ (z : ℝ) := by linarith only [hz_pos_r, hge4]
    exact_mod_cast h2r
  have hlogz_lo : (1 / 4 : ℝ) * t ^ 32 ≤ Real.log (z : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hz_pos_r
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx_pos] at h1
    have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hloghalf] at h1
    change -Real.log 2 + (499 / 1000 : ℝ) * X ≤ Real.log (z : ℝ) at h1
    linarith only [h1, hlog2_hi, ht32_big, ht32]
  have hlogt_le : Real.log t ≤ t := by linarith only [Real.log_le_sub_one_of_pos ht_pos]
  have hlogL_le : Real.log (L : ℝ) ≤ 33 * t := by
    have h1 := Real.log_le_log (by exact_mod_cast hL_pos) hL_hi
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    push_cast at h1
    linarith only [h1, hlog2_hi, hlogt_le, ht_ge10]
  have hlogL6_le : 1 + Real.log (((L ^ 6 : ℕ) : ℝ)) ≤ 200 * t := by
    push_cast; rw [Real.log_pow]; push_cast; linarith only [hlogL_le, ht_ge10]
  have hlog2L6_le : 1 + Real.log ((2 * L ^ 6 : ℕ) : ℝ) ≤ 201 * t := by
    push_cast; rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast
    linarith only [hlogL_le, hlog2_hi, ht_ge10]
  have h202_le : (202 : ℝ) * t ≤ t ^ 4 := by
    have h1 : (202 : ℝ) ≤ t ^ 3 :=
      (show (202 : ℝ) ≤ (10 : ℝ) ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) ht_ge10 3)
    have h2 := mul_le_mul_of_nonneg_right h1 ht_pos.le
    linarith only [h2, show t ^ 3 * t = t ^ 4 by ring]
  have hlogMmax_le : 1 + Real.log ((2 * L ^ 6 * z₀ ^ 2 : ℕ) : ℝ) ≤ 5 * t ^ 4 := by
    have h1 : ((2 * L ^ 6 * z₀ ^ 2 : ℕ) : ℝ) = ((2 * L ^ 6 : ℕ) : ℝ) * (z₀ : ℝ) ^ 2 := by push_cast; ring
    rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    push_cast at hlog2L6_le
    linarith only [hlog2L6_le, hlogz₀_hi, h202_le, ht_pos]
  have hlog2Mmax_le : 1 + Real.log (2 * ((2 * L ^ 6 * z₀ ^ 2 : ℕ) : ℝ)) ≤ 5 * t ^ 4 := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h1 : ((2 * L ^ 6 * z₀ ^ 2 : ℕ) : ℝ) = ((2 * L ^ 6 : ℕ) : ℝ) * (z₀ : ℝ) ^ 2 := by push_cast; ring
    rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    push_cast at hlog2L6_le
    linarith only [hlog2L6_le, hlogz₀_hi, hlog2_hi, h202_le, ht_ge10]
  have hMz_all : 2 * L ^ 6 * z₀ ^ 2 ≤ z := by
    have h5 : 5 * t ^ 4 ≤ (1 / 4 : ℝ) * t ^ 32 := by
      have hc : (5 : ℝ) ≤ (1 / 4 : ℝ) * (10 : ℝ) ^ 40 := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ t ^ 4 by positivity)
      linarith only [hmul, ht4_le_t32]
    have hlog_lt : Real.log ((2 * L ^ 6 * z₀ ^ 2 : ℕ) : ℝ) ≤ Real.log (z : ℝ) := by
      linarith only [hlogMmax_le, h5, hlogz_lo]
    have hle_r : ((2 * L ^ 6 * z₀ ^ 2 : ℕ) : ℝ) ≤ (z : ℝ) :=
      (Real.log_le_log_iff (by positivity) (by exact_mod_cast (show 0 < z by omega))).mp hlog_lt
    exact_mod_cast hle_r
  have hz₀_small : z₀ ^ 1000 ≤ x ^ 249 := by
    have h1 : 2000 * t ^ 4 ≤ 249 * t ^ 32 := by
      have hc : (2000 : ℝ) ≤ (249 : ℝ) * (10 : ℝ) ^ 40 := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ t ^ 4 by positivity)
      linarith only [hmul, ht4_le_t32]
    have hlog_le : Real.log (((z₀ ^ 1000 : ℕ) : ℝ)) ≤ Real.log (((x ^ 249 : ℕ) : ℝ)) := by
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      change 1000 * Real.log (z₀ : ℝ) ≤ 249 * X
      linarith only [hlogz₀_hi, h1, ht32]
    have hle_r : ((z₀ ^ 1000 : ℕ) : ℝ) ≤ ((x ^ 249 : ℕ) : ℝ) :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
    exact_mod_cast hle_r
  exact ⟨hx_ge4, hx_pos, hX_pos, ht_ge, ht32, hL_pos, hz₀_ge2, hz_ge2,
    hlogz₀_lo, hlogz₀_hi, hlogz_lo, hlogL_le, hlogL6_le, hlog2L6_le,
    hlogMmax_le, hlog2Mmax_le, hMz_all, hz₀_small⟩

private lemma main_lhs_le_double {u z₀ : ℕ} (hu2 : 2 ≤ u) (hz₀1 : 1 ≤ z₀)
    (hz₀_small : z₀ ^ 1000 ≤ (u ^ 13) ^ 249) :
    let x : ℕ := u ^ 13
    let z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
    let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
    let L : ℕ := Nat.log 2 x
    let S₀Of (k : ℕ) : Finset ℕ := (Finset.Icc 1 z₀).filter (fun e => Squarefree e ∧ Nat.Coprime e (2 * k))
    let G₀Of (k : ℕ) : ℝ := ∑ r ∈ S₀Of k, (1 : ℝ) / (psi r : ℝ)
    let thetaOf (k : ℕ) : ℕ → ℝ := fun e => (Nat.totient e : ℝ) * ∑ r ∈ (S₀Of k).filter (fun r => e ∣ r),
      ((μ (r / e) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G₀Of k * (psi r : ℝ)))
    ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => x / L ^ 6 < a * q ∧ a * q ≤ x / 2),
      ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
        (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2 ≤
    ∑ k ∈ Finset.Icc 1 (L ^ 6), ∑ m ∈ Finset.Ioc ((x / 2 - 1) / (2 * k)) ((x - 1) / (2 * k)),
      (∑ e ∈ (S₀Of k).filter (fun e => e ∣ m), thetaOf k e) ^ 2 *
      (∑ d ∈ Sodd.filter (fun d => d ∣ 2 * k * m + 1), lam d) ^ 2 := by
  intro x z S Sodd G lam R A Q L S₀Of G₀Of thetaOf
  have hx_ge4 : 4 ≤ x := by
    dsimp only [x]
    calc 4 ≤ 2 ^ 13 := by norm_num
      _ ≤ u ^ 13 := Nat.pow_le_pow_left hu2 13
  have hL_pos : 1 ≤ L := by
    have := Nat.log_mono_right (b := 2) hx_ge4
    have h4 : Nat.log 2 4 = 2 := by decide +kernel
    omega
  have hA_props : ∀ a ∈ A, 0 < a ∧ ∃ r₁ r₂ : ℕ, r₁.Prime ∧ r₂.Prime ∧ r₁ ≤ u ^ 4 ∧ r₂ ≤ u ^ 4 ∧
      x ^ 249 < r₁ ^ 1000 ∧ x ^ 249 < r₂ ^ 1000 ∧ a = r₁ * r₂ := by
    intro a ha
    obtain ⟨⟨r₁, r₂⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hprod
    have hr₁f := Finset.mem_filter.mp hr₁
    have hr₂f := Finset.mem_filter.mp hr₂
    exact ⟨Nat.mul_pos hr₁f.2.1.pos hr₂f.2.1.pos, r₁, r₂, hr₁f.2.1, hr₂f.2.1,
      (Finset.mem_Icc.mp hr₁f.1).2, (Finset.mem_Icc.mp hr₂f.1).2,
      hr₁f.2.2.1, hr₂f.2.2.1, rfl⟩
  let Ak (k : ℕ) : ℕ := (x / 2 - 1) / (2 * k)
  let Bk (k : ℕ) : ℕ := (x - 1) / (2 * k)
  let Qnear (a : ℕ) := Q.filter (fun q => x / L ^ 6 < a * q ∧ a * q ≤ x / 2)
  let Nset (a q : ℕ) := (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))])
  let Dom : Finset (Σ a : ℕ, Σ _q : ℕ, ℕ) :=
    A.sigma (fun a => (Qnear a).sigma (fun q => Nset a q))
  let Cod : Finset (Σ k : ℕ, ℕ) := (Finset.Icc 1 (L ^ 6)).sigma (fun k => Finset.Ioc (Ak k) (Bk k))
  let F : (Σ a : ℕ, Σ _q : ℕ, ℕ) → (Σ k : ℕ, ℕ) :=
    fun p => ⟨(p.2.2 - 1) / (2 * (p.1 * p.2.1)), p.1 * p.2.1⟩
  let w (km : Σ k : ℕ, ℕ) : ℝ :=
    (∑ e ∈ (S₀Of km.1).filter (fun e => e ∣ km.2), thetaOf km.1 e) ^ 2 *
    (∑ d ∈ Sodd.filter (fun d => d ∣ 2 * km.1 * km.2 + 1), lam d) ^ 2
  have hL_sig :
      ∑ a ∈ A, ∑ q ∈ Qnear a, ∑ n ∈ Nset a q, (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2 =
      ∑ p ∈ Dom, (∑ d ∈ Sodd.filter (fun d => d ∣ p.2.2), lam d) ^ 2 := by
    dsimp only [Dom]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_sigma]
  have hR_sig :
      ∑ k ∈ Finset.Icc 1 (L ^ 6), ∑ m ∈ Finset.Ioc (Ak k) (Bk k),
        (∑ e ∈ (S₀Of k).filter (fun e => e ∣ m), thetaOf k e) ^ 2 *
        (∑ d ∈ Sodd.filter (fun d => d ∣ 2 * k * m + 1), lam d) ^ 2 =
      ∑ km ∈ Cod, w km := by
    rw [Finset.sum_sigma']
  rw [hL_sig, hR_sig]
  have hF_prop : ∀ p ∈ Dom,
      F p ∈ Cod ∧
      2 * (F p).1 * (F p).2 + 1 = p.2.2 ∧
      w (F p) = (∑ d ∈ Sodd.filter (fun d => d ∣ p.2.2), lam d) ^ 2 := by
    intro p hp
    obtain ⟨ha, hqn⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hq, hn⟩ := Finset.mem_sigma.mp hqn
    obtain ⟨hqQ, hlo_aq, hhi_aq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hnIoc, hnmod⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ioc.mp hnIoc
    obtain ⟨ha_pos, r₁, r₂, hr₁, hr₂, _, _, hr₁_pow, hr₂_pow, ha_eq⟩ := hA_props p.1 ha
    obtain ⟨hqIoc, hqp, _⟩ := Finset.mem_filter.mp hqQ
    have haq_pos : 0 < p.1 * p.2.1 := Nat.mul_pos ha_pos hqp.pos
    have hn1 : 1 ≤ p.2.2 := by omega
    have hdvd : 2 * (p.1 * p.2.1) ∣ p.2.2 - 1 := (Nat.modEq_iff_dvd' hn1).mp hnmod.symm
    set k := (p.2.2 - 1) / (2 * (p.1 * p.2.1))
    set m := p.1 * p.2.1
    have h2km : 2 * k * m = p.2.2 - 1 := by
      have := Nat.mul_div_cancel' hdvd
      calc 2 * k * m = 2 * m * k := by ring
        _ = p.2.2 - 1 := this
    have h2km1 : 2 * k * m + 1 = p.2.2 := by omega
    have hk_pos : 1 ≤ k := by
      by_contra! h0
      have hk0 : k = 0 := Nat.lt_one_iff.mp h0
      rw [hk0] at h2km
      omega
    have hk_le : k ≤ L ^ 6 := by
      have hx_lt : x < L ^ 6 * m := by
        have h1 : x = L ^ 6 * (x / L ^ 6) + x % L ^ 6 := (Nat.div_add_mod x (L ^ 6)).symm
        have h2 : x % L ^ 6 < L ^ 6 := Nat.mod_lt x (pow_pos (by omega) 6)
        have h3 : L ^ 6 * (x / L ^ 6 + 1) ≤ L ^ 6 * m := Nat.mul_le_mul_left _ (by omega)
        have h4 : L ^ 6 * (x / L ^ 6 + 1) = L ^ 6 * (x / L ^ 6) + L ^ 6 := by ring
        omega
      have h2km_lt : 2 * k * m < L ^ 6 * m := by omega
      have : 2 * k < L ^ 6 := Nat.lt_of_mul_lt_mul_right h2km_lt
      omega
    have hm_Ioc : m ∈ Finset.Ioc (Ak k) (Bk k) := by
      refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
      · dsimp only [Ak]
        have h1 : (2 * k) * ((x / 2 - 1) / (2 * k)) ≤ x / 2 - 1 := Nat.mul_div_le _ _
        by_contra! hle
        have := Nat.mul_le_mul_left (2 * k) hle
        omega
      · dsimp only [Bk]
        exact (Nat.le_div_iff_mul_le (by omega)).mpr
          ((show m * (2 * k) = 2 * k * m by ring).trans_le (h2km.trans_le (Nat.sub_le_sub_right hn_hi 1)))
    have hF_cod : F p ∈ Cod := Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hm_Ioc⟩
    have hfilt1 : (S₀Of k).filter (fun e => e ∣ m) = {1} := by
      ext e
      simp only [S₀Of, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨he1, hez₀⟩, _, _⟩, hem⟩
        by_contra he_ne1
        set pr := e.minFac
        have hpr : pr.Prime := Nat.minFac_prime he_ne1
        have hpr_e : pr ∣ e := Nat.minFac_dvd e
        have hpr_le : pr ≤ z₀ := (Nat.le_of_dvd (by omega) hpr_e).trans hez₀
        have hpr_m : pr ∣ r₁ * r₂ * p.2.1 := by
          have : pr ∣ m := hpr_e.trans hem
          rwa [show m = r₁ * r₂ * p.2.1 by dsimp only [m]; rw [ha_eq]] at this
        have hpr_pow : pr ^ 1000 ≤ x ^ 249 := (Nat.pow_le_pow_left hpr_le 1000).trans hz₀_small
        rcases hpr.dvd_mul.mp hpr_m with hpr_a | hpr_q
        · rcases hpr.dvd_mul.mp hpr_a with h1 | h2
          · have heq := (Nat.prime_dvd_prime_iff_eq hpr hr₁).mp h1
            rw [heq] at hpr_pow; omega
          · have heq := (Nat.prime_dvd_prime_iff_eq hpr hr₂).mp h2
            rw [heq] at hpr_pow; omega
        · have heq := (Nat.prime_dvd_prime_iff_eq hpr hqp).mp hpr_q
          have hqgt : u ^ 4 < p.2.1 := (Finset.mem_Ioc.mp hqIoc).1
          have hu4_pow : x ^ 249 < (u ^ 4) ^ 1000 := by
            dsimp only [x]; rw [← pow_mul, ← pow_mul]
            exact Nat.pow_lt_pow_right (by omega) (by omega)
          have hq_pow : x ^ 249 < p.2.1 ^ 1000 := hu4_pow.trans (Nat.pow_lt_pow_left hqgt (by omega))
          rw [heq] at hpr_pow; omega
      · rintro rfl
        exact ⟨⟨⟨le_rfl, hz₀1⟩, squarefree_one, Nat.coprime_one_left _⟩, one_dvd m⟩
    have hth1 : thetaOf k 1 = 1 := (theta_props (z₀ := z₀) (k := k) hz₀1 hk_pos).2.2.1
    have hw_eq : w (F p) = (∑ d ∈ Sodd.filter (fun d => d ∣ p.2.2), lam d) ^ 2 := by
      dsimp only [w, F]
      change (∑ e ∈ (S₀Of k).filter (fun e => e ∣ m), thetaOf k e) ^ 2 *
        (∑ d ∈ Sodd.filter (fun d => d ∣ 2 * k * m + 1), lam d) ^ 2 =
        (∑ d ∈ Sodd.filter (fun d => d ∣ p.2.2), lam d) ^ 2
      rw [hfilt1, Finset.sum_singleton, hth1, one_pow, one_mul, h2km1]
    exact ⟨hF_cod, h2km1, hw_eq⟩
  have hF_inj : Set.InjOn F (↑Dom : Set (Σ a : ℕ, Σ _q : ℕ, ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := hF_prop p₁ hp₁
    have h2 := hF_prop p₂ hp₂
    have hn_eq : p₁.2.2 = p₂.2.2 := by rw [← h1.2.1, heq, h2.2.1]
    have hm_eq : p₁.1 * p₁.2.1 = p₂.1 * p₂.2.1 := congrArg Sigma.snd heq
    obtain ⟨ha₁, hqn₁⟩ := Finset.mem_sigma.mp hp₁
    obtain ⟨hq₁, _⟩ := Finset.mem_sigma.mp hqn₁
    obtain ⟨ha₂, hqn₂⟩ := Finset.mem_sigma.mp hp₂
    obtain ⟨hq₂, _⟩ := Finset.mem_sigma.mp hqn₂
    obtain ⟨_, r₁, r₂, hr₁, hr₂, hr₁_le, hr₂_le, _, _, ha₂_eq⟩ := hA_props p₂.1 ha₂
    obtain ⟨hq₁Ioc, hq₁p, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1
    obtain ⟨_, hq₂p, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1
    have hq₁_gt : u ^ 4 < p₁.2.1 := (Finset.mem_Ioc.mp hq₁Ioc).1
    have hcop_q1_a2 : Nat.Coprime p₁.2.1 p₂.1 := by
      rw [ha₂_eq]
      have hc1 : Nat.Coprime p₁.2.1 r₁ :=
        hq₁p.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr₁.pos (by omega))
      have hc2 : Nat.Coprime p₁.2.1 r₂ :=
        hq₁p.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr₂.pos (by omega))
      exact hc1.mul_right hc2
    have hq1_dvd_q2 : p₁.2.1 ∣ p₂.2.1 := by
      have hdvd : p₁.2.1 ∣ p₂.1 * p₂.2.1 := ⟨p₁.1, hm_eq.symm.trans (mul_comm p₁.1 p₁.2.1)⟩
      exact hcop_q1_a2.dvd_of_dvd_mul_left hdvd
    have hq_eq : p₁.2.1 = p₂.2.1 := (Nat.prime_dvd_prime_iff_eq hq₁p hq₂p).mp hq1_dvd_q2
    have ha_eq : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_right hq₁p.pos (by rwa [hq_eq] at hm_eq ⊢)
    cases p₁ with | mk a₁ qn₁ =>
    cases qn₁ with | mk q₁ n₁ =>
    cases p₂ with | mk a₂ qn₂ =>
    cases qn₂ with | mk q₂ n₂ =>
    dsimp only at ha_eq hq_eq hn_eq
    subst ha_eq; subst hq_eq; subst hn_eq; rfl
  have hsum_eq : ∑ p ∈ Dom, (∑ d ∈ Sodd.filter (fun d => d ∣ p.2.2), lam d) ^ 2 =
      ∑ km ∈ Dom.image F, w km := by
    rw [Finset.sum_image hF_inj]
    exact Finset.sum_congr rfl fun p hp => (hF_prop p hp).2.2.symm
  have himg_sub : Dom.image F ⊆ Cod := by
    intro km hkm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hkm
    exact (hF_prop p hp).1
  rw [hsum_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by dsimp only [w]; positivity

private lemma main_pieces_bound {x z L z₀ : ℕ} {X t : ℝ}
    (hx_pos : 0 < (x : ℝ)) (hX_pos : 0 < X) (hX_def : X = Real.log (x : ℝ))
    (ht_ge : (10 : ℝ) ^ 40 ≤ t) (ht32 : t ^ 32 = X)
    (hL_pos : 1 ≤ L) (hz₀_ge2 : 2 ≤ z₀) (hz_ge2 : 2 ≤ z)
    (hz_floor : (z : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ))
    (hlogz₀_lo : (1 / 8 : ℝ) * t ^ 4 ≤ Real.log (z₀ : ℝ))
    (hlogz₀_hi : Real.log (z₀ : ℝ) ≤ 2 * t ^ 4)
    (hlogz_lo : (1 / 4 : ℝ) * t ^ 32 ≤ Real.log (z : ℝ))
    (hlogL_le : Real.log (L : ℝ) ≤ 33 * t)
    (hlogL6_le : 1 + Real.log (((L ^ 6 : ℕ) : ℝ)) ≤ 200 * t)
    (hlog2L6_le : 1 + Real.log ((2 * L ^ 6 : ℕ) : ℝ) ≤ 201 * t)
    (hlogMmax_le : 1 + Real.log ((2 * L ^ 6 * z₀ ^ 2 : ℕ) : ℝ) ≤ 5 * t ^ 4)
    (hlog2Mmax_le : 1 + Real.log (2 * ((2 * L ^ 6 * z₀ ^ 2 : ℕ) : ℝ)) ≤ 5 * t ^ 4)
    (hMz_all : 2 * L ^ 6 * z₀ ^ 2 ≤ z) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    let S₀Of (k : ℕ) : Finset ℕ := (Finset.Icc 1 z₀).filter (fun e => Squarefree e ∧ Nat.Coprime e (2 * k))
    let G₀Of (k : ℕ) : ℝ := ∑ r ∈ S₀Of k, (1 : ℝ) / (psi r : ℝ)
    let thetaOf (k : ℕ) : ℕ → ℝ := fun e => (Nat.totient e : ℝ) * ∑ r ∈ (S₀Of k).filter (fun r => e ∣ r),
      ((μ (r / e) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G₀Of k * (psi r : ℝ)))
    ∑ k ∈ Finset.Icc 1 (L ^ 6), ∑ m ∈ Finset.Ioc ((x / 2 - 1) / (2 * k)) ((x - 1) / (2 * k)),
      (∑ e ∈ (S₀Of k).filter (fun e => e ∣ m), thetaOf k e) ^ 2 *
      (∑ d ∈ Sodd.filter (fun d => d ∣ 2 * k * m + 1), lam d) ^ 2 ≤
    (1 / 3200000000000000 : ℝ) * ((x : ℝ) / X) := by
  intro S Sodd G lam S₀Of G₀Of thetaOf
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have ht_ge10 : (10 : ℝ) ≤ t := by linarith only [ht_ge, show (10 : ℝ) ≤ (10 : ℝ) ^ 40 by norm_num]
  have ht_le_t4 : t ≤ t ^ 4 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 4 := pow_le_pow_right₀ (by linarith only [ht_ge10]) (by omega)
  have ht4_ge4 : (4 : ℝ) ≤ t ^ 4 := by linarith only [ht_ge10, ht_le_t4]
  have ht4_le_t32 : t ^ 4 * (10 : ℝ) ^ 40 ≤ t ^ 32 := by
    have h28 : (10 : ℝ) ^ 40 ≤ t ^ 28 := by
      calc (10 : ℝ) ^ 40 ≤ t := ht_ge
        _ = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 28 := pow_le_pow_right₀ (by linarith only [ht_ge10]) (by omega)
    calc t ^ 4 * (10 : ℝ) ^ 40 ≤ t ^ 4 * t ^ 28 := mul_le_mul_of_nonneg_left h28 (by positivity)
      _ = t ^ 32 := by ring
  have hlog2_hi : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
  have hlogt_le : Real.log t ≤ t := by linarith only [Real.log_le_sub_one_of_pos ht_pos]
  let Ak (k : ℕ) : ℕ := (x / 2 - 1) / (2 * k)
  let Bk (k : ℕ) : ℕ := (x - 1) / (2 * k)
  have hsum_k_le :
      ∑ k ∈ Finset.Icc 1 (L ^ 6), ∑ m ∈ Finset.Ioc (Ak k) (Bk k),
        (∑ e ∈ (S₀Of k).filter (fun e => e ∣ m), thetaOf k e) ^ 2 *
        (∑ d ∈ Sodd.filter (fun d => d ∣ 2 * k * m + 1), lam d) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 (L ^ 6),
        (((x : ℝ) / (2 * (k : ℝ))) * (6 * (201 * t)) ^ 2 / (((1 / 4 : ℝ) * t ^ 32) * ((1 / 8 : ℝ) * t ^ 4)) +
         ((x : ℝ) / (2 * (k : ℝ))) * (3 * t ^ 4) ^ 3 * (6 * (5 * t ^ 4)) ^ 2 * (5 * (5 * t ^ 4)) /
           ((1 / 4 : ℝ) * t ^ 32) ^ 2 +
         2 * (z₀ : ℝ) ^ 2 * (z : ℝ) ^ 2) := by
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hkL6⟩ := Finset.mem_Icc.mp hk
    have hAB : Ak k ≤ Bk k := Nat.div_le_div_right (by omega)
    have hMkz : 2 * k * z₀ ^ 2 ≤ z := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hkL6)).trans hMz_all
    have hbd := bound_double_sieve_of_k hAB hk1 hz₀_ge2 hz_ge2 hMkz
    have hBA_le : ((Bk k - Ak k : ℕ) : ℝ) ≤ (x : ℝ) / (2 * (k : ℝ)) := by
      have h1 : Bk k - Ak k ≤ x / (2 * k) := by
        have : Bk k ≤ x / (2 * k) := Nat.div_le_div_right (Nat.sub_le x 1)
        omega
      calc ((Bk k - Ak k : ℕ) : ℝ) ≤ ((x / (2 * k) : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ (x : ℝ) / ((2 * k : ℕ) : ℝ) := Nat.cast_div_le
        _ = (x : ℝ) / (2 * (k : ℝ)) := by push_cast; rfl
    have h2k_tot : ((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ) ≤ 6 * (201 * t) := by
      refine (nat_div_totient_le (by omega)).trans ?_
      have hlog_le : Real.log ((2 * k : ℕ) : ℝ) ≤ Real.log ((2 * L ^ 6 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hkL6)
      linarith only [hlog_le, hlog2L6_le]
    have hlogz_pos : 0 < Real.log (z : ℝ) := lt_of_lt_of_le (by positivity) hlogz_lo
    have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := lt_of_lt_of_le (by positivity) hlogz₀_lo
    have hp1 :
        ((Bk k - Ak k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) / (Nat.totient (2 * k) : ℝ)) ^ 2 /
          (Real.log (z : ℝ) * Real.log (z₀ : ℝ)) ≤
        ((x : ℝ) / (2 * (k : ℝ))) * (6 * (201 * t)) ^ 2 / (((1 / 4 : ℝ) * t ^ 32) * ((1 / 8 : ℝ) * t ^ 4)) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · exact mul_le_mul hBA_le (pow_le_pow_left₀ (by positivity) h2k_tot 2) (by positivity) (by positivity)
      · exact mul_le_mul hlogz_lo hlogz₀_lo (by positivity) hlogz_pos.le
    have hp2 :
        ((Bk k - Ak k : ℕ) : ℝ) * (1 + Real.log (z₀ : ℝ)) ^ 3 *
          (6 * (1 + Real.log ((2 * k * z₀ ^ 2 : ℕ) : ℝ))) ^ 2 *
          (5 * (1 + Real.log (2 * ((2 * k * z₀ ^ 2 : ℕ) : ℝ)))) / (Real.log (z : ℝ)) ^ 2 ≤
        ((x : ℝ) / (2 * (k : ℝ))) * (3 * t ^ 4) ^ 3 * (6 * (5 * t ^ 4)) ^ 2 * (5 * (5 * t ^ 4)) /
          ((1 / 4 : ℝ) * t ^ 32) ^ 2 := by
      have hz0_3 : 1 + Real.log (z₀ : ℝ) ≤ 3 * t ^ 4 := by linarith only [hlogz₀_hi, ht4_ge4]
      have hM_le_nat : 2 * k * z₀ ^ 2 ≤ 2 * L ^ 6 * z₀ ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hkL6)
      have hM_pos_nat : 1 ≤ 2 * k * z₀ ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
      have hM1 : 1 + Real.log ((2 * k * z₀ ^ 2 : ℕ) : ℝ) ≤ 5 * t ^ 4 := by
        have := Real.log_le_log (by positivity) (show ((2 * k * z₀ ^ 2 : ℕ) : ℝ) ≤ ((2 * L ^ 6 * z₀ ^ 2 : ℕ) : ℝ) by exact_mod_cast hM_le_nat)
        linarith only [this, hlogMmax_le]
      have hM2 : 1 + Real.log (2 * ((2 * k * z₀ ^ 2 : ℕ) : ℝ)) ≤ 5 * t ^ 4 := by
        have := Real.log_le_log (by positivity) (show 2 * ((2 * k * z₀ ^ 2 : ℕ) : ℝ) ≤ 2 * ((2 * L ^ 6 * z₀ ^ 2 : ℕ) : ℝ) by
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hM_le_nat) (by norm_num))
        linarith only [this, hlog2Mmax_le]
      have hlogM1_nn : 0 ≤ Real.log ((2 * k * z₀ ^ 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hM_pos_nat)
      have hlogM2_nn : 0 ≤ Real.log (2 * ((2 * k * z₀ ^ 2 : ℕ) : ℝ)) :=
        Real.log_nonneg (by
          have : (1 : ℝ) ≤ ((2 * k * z₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hM_pos_nat
          linarith only [this])
      refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ (by positivity) hlogz_lo 2)
      have ha1 : ((Bk k - Ak k : ℕ) : ℝ) * (1 + Real.log (z₀ : ℝ)) ^ 3 ≤
          ((x : ℝ) / (2 * (k : ℝ))) * (3 * t ^ 4) ^ 3 :=
        mul_le_mul hBA_le (pow_le_pow_left₀ (by positivity) hz0_3 3) (by positivity) (by positivity)
      have ha2 : ((Bk k - Ak k : ℕ) : ℝ) * (1 + Real.log (z₀ : ℝ)) ^ 3 *
            (6 * (1 + Real.log ((2 * k * z₀ ^ 2 : ℕ) : ℝ))) ^ 2 ≤
          ((x : ℝ) / (2 * (k : ℝ))) * (3 * t ^ 4) ^ 3 * (6 * (5 * t ^ 4)) ^ 2 :=
        mul_le_mul ha1 (pow_le_pow_left₀ (by positivity) (by linarith only [hM1]) 2) (by positivity) (by positivity)
      exact mul_le_mul ha2 (by linarith only [hM2]) (by positivity) (by positivity)
    exact hbd.trans (by linarith only [hp1, hp2])
  have hharm_L6 : ∑ k ∈ Finset.Icc 1 (L ^ 6), (1 : ℝ) / (k : ℝ) ≤ 200 * t :=
    (harmonic_le_one_add_log (Nat.one_le_pow 6 L hL_pos)).trans hlogL6_le
  have hsum_split :
      ∑ k ∈ Finset.Icc 1 (L ^ 6),
        (((x : ℝ) / (2 * (k : ℝ))) * (6 * (201 * t)) ^ 2 / (((1 / 4 : ℝ) * t ^ 32) * ((1 / 8 : ℝ) * t ^ 4)) +
         ((x : ℝ) / (2 * (k : ℝ))) * (3 * t ^ 4) ^ 3 * (6 * (5 * t ^ 4)) ^ 2 * (5 * (5 * t ^ 4)) /
           ((1 / 4 : ℝ) * t ^ 32) ^ 2 +
         2 * (z₀ : ℝ) ^ 2 * (z : ℝ) ^ 2) =
      ((x : ℝ) / 2 * (6 * (201 * t)) ^ 2 / (((1 / 4 : ℝ) * t ^ 32) * ((1 / 8 : ℝ) * t ^ 4))) *
        (∑ k ∈ Finset.Icc 1 (L ^ 6), (1 : ℝ) / (k : ℝ)) +
      ((x : ℝ) / 2 * (3 * t ^ 4) ^ 3 * (6 * (5 * t ^ 4)) ^ 2 * (5 * (5 * t ^ 4)) /
        ((1 / 4 : ℝ) * t ^ 32) ^ 2) *
        (∑ k ∈ Finset.Icc 1 (L ^ 6), (1 : ℝ) / (k : ℝ)) +
      ((L ^ 6 : ℕ) : ℝ) * (2 * (z₀ : ℝ) ^ 2 * (z : ℝ) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ => by ring
      · refine Finset.sum_congr rfl fun k _ => by ring
  have hpiece1 :
      ((x : ℝ) / 2 * (6 * (201 * t)) ^ 2 / (((1 / 4 : ℝ) * t ^ 32) * ((1 / 8 : ℝ) * t ^ 4))) *
        (∑ k ∈ Finset.Icc 1 (L ^ 6), (1 : ℝ) / (k : ℝ)) ≤
      (1 / 9600000000000000 : ℝ) * ((x : ℝ) / X) := by
    have h1 : ((x : ℝ) / 2 * (6 * (201 * t)) ^ 2 / (((1 / 4 : ℝ) * t ^ 32) * ((1 / 8 : ℝ) * t ^ 4))) *
          (∑ k ∈ Finset.Icc 1 (L ^ 6), (1 : ℝ) / (k : ℝ)) ≤
        ((x : ℝ) / 2 * (6 * (201 * t)) ^ 2 / (((1 / 4 : ℝ) * t ^ 32) * ((1 / 8 : ℝ) * t ^ 4))) * (200 * t) :=
      mul_le_mul_of_nonneg_left hharm_L6 (by positivity)
    refine h1.trans ?_
    rw [← ht32]
    have hsimp : ((x : ℝ) / 2 * (6 * (201 * t)) ^ 2 / (((1 / 4 : ℝ) * t ^ 32) * ((1 / 8 : ℝ) * t ^ 4))) * (200 * t) =
        (4654195200 : ℝ) / t * ((x : ℝ) / t ^ 32) := by
      have htne : t ≠ 0 := ht_pos.ne'
      field_simp; ring
    rw [hsimp]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ ht_pos]
    linarith only [show (4654195200 : ℝ) ≤ (1 / 9600000000000000 : ℝ) * (10 : ℝ) ^ 40 by norm_num, ht_ge]
  have hpiece2 :
      ((x : ℝ) / 2 * (3 * t ^ 4) ^ 3 * (6 * (5 * t ^ 4)) ^ 2 * (5 * (5 * t ^ 4)) /
        ((1 / 4 : ℝ) * t ^ 32) ^ 2) *
        (∑ k ∈ Finset.Icc 1 (L ^ 6), (1 : ℝ) / (k : ℝ)) ≤
      (1 / 9600000000000000 : ℝ) * ((x : ℝ) / X) := by
    have h1 : ((x : ℝ) / 2 * (3 * t ^ 4) ^ 3 * (6 * (5 * t ^ 4)) ^ 2 * (5 * (5 * t ^ 4)) /
          ((1 / 4 : ℝ) * t ^ 32) ^ 2) *
          (∑ k ∈ Finset.Icc 1 (L ^ 6), (1 : ℝ) / (k : ℝ)) ≤
        ((x : ℝ) / 2 * (3 * t ^ 4) ^ 3 * (6 * (5 * t ^ 4)) ^ 2 * (5 * (5 * t ^ 4)) /
          ((1 / 4 : ℝ) * t ^ 32) ^ 2) * (200 * t) :=
      mul_le_mul_of_nonneg_left hharm_L6 (by positivity)
    refine h1.trans ?_
    rw [← ht32]
    have hsimp : ((x : ℝ) / 2 * (3 * t ^ 4) ^ 3 * (6 * (5 * t ^ 4)) ^ 2 * (5 * (5 * t ^ 4)) /
          ((1 / 4 : ℝ) * t ^ 32) ^ 2) * (200 * t) =
        (972000000 : ℝ) / t ^ 7 * ((x : ℝ) / t ^ 32) := by
      have htne : t ≠ 0 := ht_pos.ne'
      field_simp; ring
    rw [hsimp]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have ht7 : (10 : ℝ) ^ 40 ≤ t ^ 7 := by
      calc (10 : ℝ) ^ 40 ≤ t := ht_ge
        _ = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 7 := pow_le_pow_right₀ (by linarith only [ht_ge10]) (by omega)
    rw [div_le_iff₀ (pow_pos ht_pos 7)]
    linarith only [show (972000000 : ℝ) ≤ (1 / 9600000000000000 : ℝ) * (10 : ℝ) ^ 40 by norm_num, ht7]
  have hpiece3 :
      ((L ^ 6 : ℕ) : ℝ) * (2 * (z₀ : ℝ) ^ 2 * (z : ℝ) ^ 2) ≤
      (1 / 9600000000000000 : ℝ) * ((x : ℝ) / X) := by
    have hz_le : (z : ℝ) ^ 2 ≤ (x : ℝ) ^ (998 / 1000 : ℝ) := by
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_floor 2
      have h3 : ((x : ℝ) ^ (499 / 1000 : ℝ)) ^ 2 = (x : ℝ) ^ (998 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
      rwa [h3] at h2
    have hx_split : (x : ℝ) = (x : ℝ) ^ (998 / 1000 : ℝ) * (x : ℝ) ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have hcore : (9600000000000000 : ℝ) * X * (((L ^ 6 : ℕ) : ℝ) * (2 * (z₀ : ℝ) ^ 2)) ≤
        (x : ℝ) ^ (2 / 1000 : ℝ) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity)]
      rw [Real.log_rpow hx_pos, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      have hlogC : Real.log (9600000000000000 : ℝ) ≤ 100 := by
        have h1 : (9600000000000000 : ℝ) ≤ (2 : ℝ) ^ 100 := by norm_num
        have h2 := Real.log_le_log (by norm_num) h1
        rw [Real.log_pow] at h2
        push_cast at h2
        linarith only [h2, hlog2_hi]
      have hlogX_le : Real.log X ≤ 32 * t := by
        rw [← ht32, Real.log_pow]; push_cast; linarith only [hlogt_le]
      have h100 : (100 : ℝ) ≤ t ^ 4 := by
        have : (100 : ℝ) ≤ t := by linarith only [ht_ge, show (100 : ℝ) ≤ (10 : ℝ) ^ 40 by norm_num]
        linarith only [this, ht_le_t4]
      have h235 : 235 * t ^ 4 ≤ (2 / 1000 : ℝ) * (t ^ 4 * (10 : ℝ) ^ 40) := by
        have hc : (235 : ℝ) ≤ (2 / 1000 : ℝ) * (10 : ℝ) ^ 40 := by norm_num
        have hmul := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ t ^ 4 by positivity)
        linarith only [hmul]
      have hsum_small : 100 + 32 * t + 6 * (33 * t) + 1 + 2 * (2 * t ^ 4) ≤ (2 / 1000 : ℝ) * t ^ 32 := by
        linarith only [h235, ht4_le_t32, ht_le_t4, h100]
      rw [← hX_def]
      linarith only [hlogC, hlogX_le, hlogL_le, hlog2_hi, hlogz₀_hi, hsum_small, ht32]
    have hmul_z : (9600000000000000 : ℝ) * X * (((L ^ 6 : ℕ) : ℝ) * (2 * (z₀ : ℝ) ^ 2 * (z : ℝ) ^ 2)) ≤
        (x : ℝ) := by
      calc (9600000000000000 : ℝ) * X * (((L ^ 6 : ℕ) : ℝ) * (2 * (z₀ : ℝ) ^ 2 * (z : ℝ) ^ 2))
          = (z : ℝ) ^ 2 * ((9600000000000000 : ℝ) * X * (((L ^ 6 : ℕ) : ℝ) * (2 * (z₀ : ℝ) ^ 2))) := by ring
        _ ≤ (x : ℝ) ^ (998 / 1000 : ℝ) * (x : ℝ) ^ (2 / 1000 : ℝ) :=
            mul_le_mul hz_le hcore (by positivity) (by positivity)
        _ = (x : ℝ) := hx_split.symm
    have hdiv : ((L ^ 6 : ℕ) : ℝ) * (2 * (z₀ : ℝ) ^ 2 * (z : ℝ) ^ 2) ≤
        (x : ℝ) / (9600000000000000 * X) :=
      (le_div_iff₀ (show (0 : ℝ) < 9600000000000000 * X by positivity)).mpr
        (by rw [mul_comm]; exact hmul_z)
    linarith only [hdiv, show (x : ℝ) / (9600000000000000 * X) = (1 / 9600000000000000 : ℝ) * ((x : ℝ) / X) by ring]
  have hcomb :
      (1 / 9600000000000000 : ℝ) * ((x : ℝ) / X) +
      (1 / 9600000000000000 : ℝ) * ((x : ℝ) / X) +
      (1 / 9600000000000000 : ℝ) * ((x : ℝ) / X) =
      (1 / 3200000000000000 : ℝ) * ((x : ℝ) / X) := by ring
  linarith only [hsum_k_le, hsum_split, hpiece1, hpiece2, hpiece3, hcomb]

theorem main_proof :
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  obtain ⟨U_A, _, hA_lo⟩ :=
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1.Helpers.sum_inv_totient_A_lower
  obtain ⟨U_Q, _, hQ_lo⟩ := sum_inv_Q_const_lower
  obtain ⟨U_log, hUlog⟩ :=
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.exists_large_log (((10 : ℝ) ^ 40) ^ 32)
  refine ⟨max (max U_A U_Q) (max U_log 10000), fun u hu => ?_⟩
  have huA : U_A ≤ u := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hu
  have huQ : U_Q ≤ u := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hu
  have huL : U_log ≤ u := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hu
  have hu10000 : 10000 ≤ u := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hu
  have hu2 : 2 ≤ u := by omega
  set x : ℕ := u ^ 13
  set z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
  set R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
    (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
  set A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
  set Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
  set L : ℕ := Nat.log 2 x
  set r : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt L))
  set z₀ : ℕ := 2 ^ r
  set X : ℝ := Real.log (x : ℝ)
  set t : ℝ := X ^ (1 / 32 : ℝ)
  obtain ⟨_, hx_pos, hX_pos, ht_ge, ht32, hL_pos, hz₀_ge2, hz_ge2,
    hlogz₀_lo, hlogz₀_hi, hlogz_lo, hlogL_le, hlogL6_le, hlog2L6_le,
    hlogMmax_le, hlog2Mmax_le, hMz_all, hz₀_small⟩ :=
    main_param_bounds hu2 (hUlog u huL)
  have htot_factor :
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) =
      (∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨⟨r₁, r₂⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hprod
    have hr₁p : r₁.Prime := (Finset.mem_filter.mp hr₁).2.1
    have hr₂p : r₂.Prime := (Finset.mem_filter.mp hr₂).2.1
    have hr₁_le : r₁ ≤ u ^ 4 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1).2
    have hr₂_le : r₂ ≤ u ^ 4 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).2
    obtain ⟨hqIoc, hqp, _⟩ := Finset.mem_filter.mp hq
    have hqgt : u ^ 4 < q := (Finset.mem_Ioc.mp hqIoc).1
    have hc1 : Nat.Coprime r₁ q := by
      rw [Nat.coprime_comm]; exact hqp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr₁p.pos (by omega))
    have hc2 : Nat.Coprime r₂ q := by
      rw [Nat.coprime_comm]; exact hqp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr₂p.pos (by omega))
    rw [Nat.totient_mul (hc1.mul_left hc2), Nat.totient_prime hqp]
    push_cast; ring
  have hRHS_lo :
      (1 / 3200000000000000 : ℝ) * ((x : ℝ) / X) ≤
      (1 / 4000 : ℝ) * (((x : ℝ) / 2) / X) * ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
    rw [htot_factor]
    have h1 : (1 / 4000000000 : ℝ) ≤ ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) := hA_lo u huA
    have h2 : (1 / 100 : ℝ) ≤ ∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := hQ_lo u huQ
    have hprod : (1 / 400000000000 : ℝ) ≤
        (∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
      calc (1 / 400000000000 : ℝ) = (1 / 4000000000 : ℝ) * (1 / 100 : ℝ) := by norm_num
        _ ≤ (∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ)) :=
            mul_le_mul h1 h2 (by norm_num) (by linarith only [h1])
    calc (1 / 3200000000000000 : ℝ) * ((x : ℝ) / X)
        = (1 / 4000 : ℝ) * (((x : ℝ) / 2) / X) * (1 / 400000000000 : ℝ) := by ring
      _ ≤ (1 / 4000 : ℝ) * (((x : ℝ) / 2) / X) *
            ((∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
  have hz₀1 : 1 ≤ z₀ := le_trans (by decide : 1 ≤ 2) hz₀_ge2
  have hstep1 := main_lhs_le_double hu2 hz₀1 hz₀_small
  have hstep2 := main_pieces_bound hx_pos hX_pos rfl ht_ge ht32 hL_pos hz₀_ge2 hz_ge2
    (Nat.floor_le (by positivity)) hlogz₀_lo hlogz₀_hi hlogz_lo hlogL_le hlogL6_le hlog2L6_le
    hlogMmax_le hlog2Mmax_le hMz_all
  exact (hstep1.trans hstep2).trans hRHS_lo

end OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2.main_proof
