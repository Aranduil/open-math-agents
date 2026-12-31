-- Reduction R1 for Higher-Rank Reciprocal-Coefficient Cancellation in GRH
-- (wp-grand-riemann-hypothesis.R1.H2.R1.H2.R1).
--
-- Proves unconditionally:
--   1. Large-exponent closure: for any b >= r, the triangle inequality combined with the
--      absolute summatory bound habs directly gives sum_{k=1}^m a(k) = O(m^b).
--   2. Discrete-exponent dyadic-block transfer: for any b > 1/2, picking a countable
--      unit-fraction exponent alpha = 1/2 + 1/(t + 1) <= b and decomposing [1, M] into
--      dyadic blocks [2^j, min(M, 2^(j+1) - 1)] sums the geometric series (2^alpha)^j
--      to deduce sum_{k=1}^m a(k) = O(m^b) from explicit dyadic-block bounds.
-- Splits higher-rank cuspidal automorphic L-functions (n >= 2) into three rank regimes:
--   H1: GL(2) cuspidal automorphic L-functions (n = 2),
--   H2: GL(3) cuspidal automorphic L-functions (n = 3),
--   H3: Higher-rank GL(n) cuspidal automorphic L-functions (4 <= n).
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H2_R1

namespace OMA.R_wp_grand_riemann_hypothesis_R1_H2_R1_H2_R1

open NumberField IsDedekindDomain OMA.S_wp_grand_riemann_hypothesis
open Finset Filter Asymptotics

section DyadicTransfer

private lemma rpow_two_pow (α : ℝ) (k : ℕ) :
    (((2 ^ k : ℕ) : ℝ)) ^ α = ((2 : ℝ) ^ α) ^ k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

private lemma sum_Icc_split (a : ℕ → ℂ) {M K : ℕ} (h1 : 1 ≤ K) (h2 : K ≤ M) :
    ∑ j ∈ Finset.Icc 1 M, a j =
      (∑ j ∈ Finset.Icc 1 (K - 1), a j) + ∑ j ∈ Finset.Icc K M, a j := by
  have hdisj : Disjoint (Finset.Icc 1 (K - 1)) (Finset.Icc K M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc 1 (K - 1) ∪ Finset.Icc K M = Finset.Icc 1 M := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma dyadic_prefix_bound (a : ℕ → ℂ) {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hdyad : ∀ M : ℕ, 1 ≤ M → ∀ N : ℕ, M ≤ N → N < 2 * M →
      ‖∑ j ∈ Finset.Icc M N, a j‖ ≤ C * (M : ℝ) ^ α) :
    ∀ k : ℕ, ∀ M : ℕ, 1 ≤ M → M < 2 ^ k →
      ‖∑ j ∈ Finset.Icc 1 M, a j‖ ≤ C * (((2 : ℝ) ^ α) ^ k - 1) / ((2 : ℝ) ^ α - 1)
  | 0, M, hM1, hMlt => by
    exfalso
    simp only [pow_zero] at hMlt
    omega
  | k + 1, M, hM1, hMlt => by
    let q : ℝ := (2 : ℝ) ^ α
    have hq1 : 1 < q := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα
    have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
    change ‖∑ j ∈ Finset.Icc 1 M, a j‖ ≤ C * (q ^ (k + 1) - 1) / (q - 1)
    by_cases hlt : M < 2 ^ k
    · have ih := dyadic_prefix_bound a hα hC hdyad k M hM1 hlt
      have hpow : q ^ k ≤ q ^ (k + 1) := by
        rw [pow_succ]
        have hqk0 : 0 ≤ q ^ k := pow_nonneg (by linarith) k
        nlinarith
      have hstep : C * (q ^ k - 1) / (q - 1) ≤ C * (q ^ (k + 1) - 1) / (q - 1) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hq_sub)
        nlinarith
      exact ih.trans hstep
    · have hge : 2 ^ k ≤ M := Nat.le_of_not_lt hlt
      have hMlt' : M < 2 * 2 ^ k := by
        simpa only [pow_succ, mul_comm] using hMlt
      by_cases hk0 : k = 0
      · subst hk0
        have hM_eq : M = 1 := by
          simp only [pow_zero, mul_one] at hge hMlt'
          omega
        subst hM_eq
        have hb := hdyad 1 (le_refl 1) 1 (le_refl 1) (by omega)
        simp only [Nat.cast_one, Real.one_rpow, mul_one] at hb
        have heq : C * (q ^ 1 - 1) / (q - 1) = C := by
          rw [pow_one]
          field_simp [ne_of_gt hq_sub]
        rwa [heq]
      · have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have h2k_ge2 : 2 ≤ 2 ^ k := by
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
        rw [sum_Icc_split a h2k_pos hge]
        have htri : ‖(∑ j ∈ Finset.Icc 1 (2 ^ k - 1), a j) + ∑ j ∈ Finset.Icc (2 ^ k) M, a j‖ ≤
            ‖∑ j ∈ Finset.Icc 1 (2 ^ k - 1), a j‖ + ‖∑ j ∈ Finset.Icc (2 ^ k) M, a j‖ :=
          norm_add_le _ _
        have hleft := dyadic_prefix_bound a hα hC hdyad k (2 ^ k - 1) (by omega) (by omega)
        have hright := hdyad (2 ^ k) h2k_pos M hge hMlt'
        rw [rpow_two_pow α k] at hright
        have halg : C * (q ^ k - 1) / (q - 1) + C * q ^ k = C * (q ^ (k + 1) - 1) / (q - 1) := by
          have hqne : q - 1 ≠ 0 := ne_of_gt hq_sub
          field_simp [hqne]
          rw [pow_succ]
          ring
        linarith

private lemma isBigO_of_dyadic_cancellation (a : ℕ → ℂ) {r : ℝ}
    (habs : Asymptotics.IsBigO Filter.atTop
      (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m, ‖a k‖) (fun m : ℕ => (m : ℝ) ^ r))
    (hdyad : ∀ t : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ M : ℕ, 1 ≤ M → ∀ N : ℕ, M ≤ N → N < 2 * M →
        ‖∑ k ∈ Finset.Icc M N, a k‖ ≤ C * (M : ℝ) ^ ((1 : ℝ) / 2 + 1 / ((t : ℝ) + 1))) :
    ∀ b : ℝ, 1 / 2 < b →
      Asymptotics.IsBigO Filter.atTop
        (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m, a k) (fun m : ℕ => (m : ℝ) ^ b) := by
  intro b hb
  by_cases hbr : r ≤ b
  · have h1 : Asymptotics.IsBigO Filter.atTop
        (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m, a k)
        (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m, ‖a k‖) := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun m => ?_)
      rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      exact norm_sum_le _ _
    have h2 : Asymptotics.IsBigO Filter.atTop
        (fun m : ℕ => (m : ℝ) ^ r) (fun m : ℕ => (m : ℝ) ^ b) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hm0 r),
        Real.norm_of_nonneg (Real.rpow_nonneg hm0 b)]
      exact Real.rpow_le_rpow_of_exponent_le hm1 hbr
    exact (h1.trans habs).trans h2
  · obtain ⟨t, ht⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
    let α : ℝ := (1 : ℝ) / 2 + 1 / ((t : ℝ) + 1)
    have hα_pos : 0 < α := by
      have ht0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have : (0 : ℝ) < 1 / ((t : ℝ) + 1) := one_div_pos.mpr ht0
      change (0 : ℝ) < (1 : ℝ) / 2 + 1 / ((t : ℝ) + 1)
      linarith
    have hα_le_b : α ≤ b := by
      change (1 : ℝ) / 2 + 1 / ((t : ℝ) + 1) ≤ b
      linarith
    obtain ⟨C, hC, hC_bound⟩ := hdyad t
    let q : ℝ := (2 : ℝ) ^ α
    have hq1 : 1 < q := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα_pos
    have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
    refine Asymptotics.IsBigO.of_bound (C * q / (q - 1)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
    have hm_ne : m ≠ 0 := by omega
    let j : ℕ := Nat.log 2 m
    have hlt : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    have hle : 2 ^ j ≤ m := Nat.pow_log_le_self 2 hm_ne
    have hpref := dyadic_prefix_bound a hα_pos hC hC_bound (j + 1) m hm hlt
    have hpow_le : q ^ (j + 1) ≤ q * (m : ℝ) ^ α := by
      rw [pow_succ, mul_comm (q ^ j) q, ← rpow_two_pow α j]
      have hcast : ((2 ^ j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
      have hrpow_le : (((2 ^ j : ℕ) : ℝ)) ^ α ≤ (m : ℝ) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcast (le_of_lt hα_pos)
      exact mul_le_mul_of_nonneg_left hrpow_le (by linarith)
    have hstep1 : C * (q ^ (j + 1) - 1) / (q - 1) ≤ C * q / (q - 1) * (m : ℝ) ^ α := by
      have hnum : C * (q ^ (j + 1) - 1) ≤ C * q * (m : ℝ) ^ α := by nlinarith
      calc C * (q ^ (j + 1) - 1) / (q - 1)
          ≤ (C * q * (m : ℝ) ^ α) / (q - 1) := div_le_div_of_nonneg_right hnum (le_of_lt hq_sub)
        _ = C * q / (q - 1) * (m : ℝ) ^ α := by ring
    have hstep2 : (m : ℝ) ^ α ≤ (m : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hm1 hα_le_b
    have hconst_nonneg : 0 ≤ C * q / (q - 1) := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hm0 b)]
    exact hpref.trans (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hconst_nonneg))

end DyadicTransfer

/-- Dyadic-block square-root cancellation at discrete exponents `1/2 + 1/(t + 1)` for
reciprocal Dirichlet coefficients of GL(2) cuspidal automorphic L-functions. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (φ : GLA K 2 → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
      (∀ v, v ∉ S → c v 0 = 1 ∧ ‖c v 2‖ = 1) →
    ∀ (a : ℕ → ℂ) (r : ℝ), 1 ≤ r →
      Asymptotics.IsBigO Filter.atTop
        (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m, ‖a k‖) (fun m : ℕ => (m : ℝ) ^ r) →
      (∀ z : ℂ, r < z.re → partialLFunction K 2 S c z * LSeries a z = 1) →
      ∀ t : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ M : ℕ, 1 ≤ M → ∀ N : ℕ, M ≤ N → N < 2 * M →
          ‖∑ k ∈ Finset.Icc M N, a k‖ ≤ C * (M : ℝ) ^ ((1 : ℝ) / 2 + 1 / ((t : ℝ) + 1))

/-- Dyadic-block square-root cancellation at discrete exponents `1/2 + 1/(t + 1)` for
reciprocal Dirichlet coefficients of GL(3) cuspidal automorphic L-functions. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (φ : GLA K 3 → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
      (∀ v, v ∉ S → c v 0 = 1 ∧ ‖c v 3‖ = 1) →
    ∀ (a : ℕ → ℂ) (r : ℝ), 1 ≤ r →
      Asymptotics.IsBigO Filter.atTop
        (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m, ‖a k‖) (fun m : ℕ => (m : ℝ) ^ r) →
      (∀ z : ℂ, r < z.re → partialLFunction K 3 S c z * LSeries a z = 1) →
      ∀ t : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ M : ℕ, 1 ≤ M → ∀ N : ℕ, M ≤ N → N < 2 * M →
          ‖∑ k ∈ Finset.Icc M N, a k‖ ≤ C * (M : ℝ) ^ ((1 : ℝ) / 2 + 1 / ((t : ℝ) + 1))

/-- Dyadic-block square-root cancellation at discrete exponents `1/2 + 1/(t + 1)` for
reciprocal Dirichlet coefficients of higher-rank GL(n) (`n >= 4`) cuspidal automorphic
L-functions. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 4 ≤ n →
    ∀ (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
      (∀ v, v ∉ S → c v 0 = 1 ∧ ‖c v n‖ = 1) →
    ∀ (a : ℕ → ℂ) (r : ℝ), 1 ≤ r →
      Asymptotics.IsBigO Filter.atTop
        (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m, ‖a k‖) (fun m : ℕ => (m : ℝ) ^ r) →
      (∀ z : ℂ, r < z.re → partialLFunction K n S c z * LSeries a z = 1) →
      ∀ t : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ M : ℕ, 1 ≤ M → ∀ N : ℕ, M ≤ N → N < 2 * M →
          ‖∑ k ∈ Finset.Icc M N, a k‖ ≤ C * (M : ℝ) ^ ((1 : ℝ) / 2 + 1 / ((t : ℝ) + 1))

theorem main : H1 → H2 → H3 → OMA.R_wp_grand_riemann_hypothesis_R1_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ n hn φ ω hcusp S c heig hnorm a r hr habs hinv
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt2
  · exact isBigO_of_dyadic_cancellation a habs (h1 K φ ω hcusp S c heig hnorm a r hr habs hinv)
  · rcases Nat.eq_or_lt_of_le hgt2 with rfl | hgt3
    · exact isBigO_of_dyadic_cancellation a habs (h2 K φ ω hcusp S c heig hnorm a r hr habs hinv)
    · exact isBigO_of_dyadic_cancellation a habs
        (h3 K n hgt3 φ ω hcusp S c heig hnorm a r hr habs hinv)

end OMA.R_wp_grand_riemann_hypothesis_R1_H2_R1_H2_R1
