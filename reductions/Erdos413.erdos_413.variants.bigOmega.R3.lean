import FormalConjectures.ErdosProblems.«413»
import Mathlib

-- Reduction Erdos413.erdos_413.variants.bigOmega.R3 of Erdős problem 413, Ω-barrier variant.
-- Credit: @granaria
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- (2,3)-power wheel. Take n in the dyadic block [2^k, 2^(k+1)] divisible by
--   M(k) = 2^(log₂(k+1)+1) * 3^(log₃(k+1)+1).
-- For every lag 1 ≤ j ≤ k+1 the 2- and 3-adic valuations of n - j are then exactly those of j, so
--   n - j = 2^a * 3^b * w,  a = v₂(j), b = v₃(j),  w coprime to 6,  Ω(n - j) = a + b + Ω(w).
-- Every prime factor of w is ≥ 5, hence 4^Ω(w) ≤ 5^Ω(w) ≤ w < 2^(k+1) and Ω(w) ≤ (k+1)/2, while
-- a + b ≤ log₂(k+1). This file proves that all lags j > L(k) = (k+1)/2 + log₂(k+1) pass the barrier
-- test unconditionally (lags j > k+1 by 2^Ω(m) ≤ m), so only the lags 1..L(k) remain: the short
-- lags 1..J₀(k) = 4(log₂ k + 1) are put into the candidate set S(k) (H1), and the middle lags
-- J₀(k) < j ≤ L(k) are handled by a first-moment bound on the number of failing lags (H2): if the
-- failures summed over S(k) are at most |S(k)|/2, some candidate has none and is a barrier ≥ 2^k.

namespace OMA.R_Erdos413_erdos_413_variants_bigOmega_R3

open ArithmeticFunction
open scoped Omega

/-- **Wheel candidates exist cofinally.** For arbitrarily large `k` the dyadic block
`[2^k, 2^(k+1)]` contains a multiple `n` of the wheel `M(k) = 2^(log₂(k+1)+1) * 3^(log₃(k+1)+1)`
passing the barrier test `Ω (n - j) ≤ j` at all short lags `1 ≤ j ≤ 4 (log₂ k + 1)` (the set of
failing short lags `j < Ω (n - j)` is empty). -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
    0 < ((Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
      2 ^ (Nat.log 2 (k + 1) + 1) * 3 ^ (Nat.log 3 (k + 1) + 1) ∣ n ∧
        ((Finset.Icc 1 (4 * (Nat.log 2 k + 1))).filter fun j : ℕ => j < Ω (n - j)) = ∅).card

/-- **First-moment bound on middle-lag defects.** For all large `k`, summed over the wheel
candidates `n` of `H1`, the number of middle lags `4 (log₂ k + 1) < j ≤ (k+1)/2 + log₂(k+1)` at
which the `(2,3)`-free cofactor `w = (n - j) / (2^v₂(j) * 3^v₃(j))` has too many prime factors,
`j < v₂(j) + v₃(j) + Ω w`, is at most half the number of candidates. (Vacuous when there are no
candidates, so it does not imply `H1`.) -/
def H2 : Prop :=
  ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
    2 * (∑ n ∈ (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter (fun n : ℕ =>
          2 ^ (Nat.log 2 (k + 1) + 1) * 3 ^ (Nat.log 3 (k + 1) + 1) ∣ n ∧
            ((Finset.Icc 1 (4 * (Nat.log 2 k + 1))).filter fun j : ℕ => j < Ω (n - j)) = ∅),
        ((Finset.Icc (4 * (Nat.log 2 k + 1) + 1) ((k + 1) / 2 + Nat.log 2 (k + 1))).filter
          fun j : ℕ => j < j.factorization 2 + j.factorization 3 +
            Ω ((n - j) / (2 ^ j.factorization 2 * 3 ^ j.factorization 3))).card)
      ≤ ((Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
          2 ^ (Nat.log 2 (k + 1) + 1) * 3 ^ (Nat.log 3 (k + 1) + 1) ∣ n ∧
            ((Finset.Icc 1 (4 * (Nat.log 2 k + 1))).filter fun j : ℕ => j < Ω (n - j)) = ∅).card

section

private theorem pow_omega_le (c m : ℕ) (hm : 1 ≤ m) (hc : ∀ p : ℕ, p.Prime → p ∣ m → c ≤ p) :
    c ^ Ω m ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases eq_or_lt_of_le hm with h1 | h1
    · simp [← h1]
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
      have hcp : c ≤ p := hc p hp hpd
      obtain ⟨q, rfl⟩ := hpd
      have hq : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | h
        · simp at h1
        · exact h
      have hqlt : q < p * q := by
        have := hp.two_le
        nlinarith
      have hΩ : Ω (p * q) = Ω q + 1 := by
        rw [cardFactors_mul hp.ne_zero (by omega), cardFactors_apply_prime hp]
        omega
      rw [hΩ, pow_succ]
      have := ih q hqlt hq fun r hr hrd => hc r hr (Dvd.dvd.mul_left hrd p)
      calc c ^ Ω q * c ≤ q * p := Nat.mul_le_mul this hcp
        _ = p * q := Nat.mul_comm q p

private theorem two_pow_omega_le (m : ℕ) (hm : 1 ≤ m) : 2 ^ Ω m ≤ m :=
  pow_omega_le 2 m hm fun _ hp _ => hp.two_le

private theorem five_pow_omega_le (w : ℕ) (hw : 1 ≤ w) (h2 : ¬ 2 ∣ w) (h3 : ¬ 3 ∣ w) :
    5 ^ Ω w ≤ w := by
  refine pow_omega_le 5 w hw fun p hp hpd => ?_
  have hp2 := hp.two_le
  have e2 : p ≠ 2 := fun h => h2 (h ▸ hpd)
  have e3 : p ≠ 3 := fun h => h3 (h ▸ hpd)
  have e4 : p ≠ 4 := fun h => by
    rw [h] at hp
    exact absurd hp (by norm_num)
  omega

private theorem omega_split (N a b : ℕ) (hN : N ≠ 0) (hg : 2 ^ a * 3 ^ b ∣ N) :
    Ω N = a + b + Ω (N / (2 ^ a * 3 ^ b)) := by
  obtain ⟨w, rfl⟩ := hg
  have hg0 : 2 ^ a * 3 ^ b ≠ 0 := by positivity
  have hw0 : w ≠ 0 := fun h => hN (by simp [h])
  rw [Nat.mul_div_cancel_left w (Nat.pos_of_ne_zero hg0), cardFactors_mul hg0 hw0,
    cardFactors_mul (by positivity) (by positivity),
    cardFactors_apply_prime_pow Nat.prime_two, cardFactors_apply_prime_pow Nat.prime_three]

/-- Valuation pinning: for a wheel multiple `n` and a lag `1 ≤ j ≤ k + 1`, `j < n`. -/
private theorem val23_pinning (k n j : ℕ) (hhi : n ≤ 2 ^ (k + 1))
    (hM : 2 ^ (Nat.log 2 (k + 1) + 1) * 3 ^ (Nat.log 3 (k + 1) + 1) ∣ n)
    (hj1 : 1 ≤ j) (hjk : j ≤ k + 1) (hjn : j < n) :
    2 ^ j.factorization 2 * 3 ^ j.factorization 3 ∣ n - j ∧
      j.factorization 2 + j.factorization 3 ≤ Nat.log 2 (k + 1) ∧
      Ω ((n - j) / (2 ^ j.factorization 2 * 3 ^ j.factorization 3)) ≤ (k + 1) / 2 := by
  have hj0 : j ≠ 0 := by omega
  have ha : 2 ^ j.factorization 2 ∣ j := Nat.ordProj_dvd j 2
  have hb : 3 ^ j.factorization 3 ∣ j := Nat.ordProj_dvd j 3
  have hcop : Nat.Coprime (2 ^ j.factorization 2) (3 ^ j.factorization 3) :=
    Nat.Coprime.pow _ _ (by norm_num)
  have hgj : 2 ^ j.factorization 2 * 3 ^ j.factorization 3 ∣ j :=
    hcop.mul_dvd_of_dvd_of_dvd ha hb
  have hale : j.factorization 2 ≤ Nat.log 2 (k + 1) :=
    Nat.le_log_of_pow_le (by norm_num) ((Nat.le_of_dvd (by omega) ha).trans hjk)
  have hble : j.factorization 3 ≤ Nat.log 3 (k + 1) :=
    Nat.le_log_of_pow_le (by norm_num) ((Nat.le_of_dvd (by omega) hb).trans hjk)
  have h2n : 2 ^ (j.factorization 2 + 1) ∣ n :=
    ((pow_dvd_pow 2 (by omega)).trans (Dvd.intro _ rfl)).trans hM
  have h3n : 3 ^ (j.factorization 3 + 1) ∣ n :=
    ((pow_dvd_pow 3 (by omega)).trans (Dvd.intro_left _ rfl)).trans hM
  have hgn : 2 ^ j.factorization 2 * 3 ^ j.factorization 3 ∣ n :=
    hcop.mul_dvd_of_dvd_of_dvd ((pow_dvd_pow 2 (Nat.le_succ _)).trans h2n)
      ((pow_dvd_pow 3 (Nat.le_succ _)).trans h3n)
  have hg : 2 ^ j.factorization 2 * 3 ^ j.factorization 3 ∣ n - j := Nat.dvd_sub hgn hgj
  have hab : j.factorization 2 + j.factorization 3 ≤ Nat.log 2 (k + 1) := by
    refine Nat.le_log_of_pow_le (by norm_num) (le_trans ?_ ((Nat.le_of_dvd (by omega) hgj).trans hjk))
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
  refine ⟨hg, hab, ?_⟩
  obtain ⟨w, hw⟩ := hg
  have hg0 : 0 < 2 ^ j.factorization 2 * 3 ^ j.factorization 3 := by positivity
  rw [hw, Nat.mul_div_cancel_left w hg0]
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · simp at hw; omega
    · exact h
  have hjsub : n - (n - j) = j := by omega
  have hw2 : ¬ 2 ∣ w := by
    rintro ⟨c, rfl⟩
    have h : 2 ^ (j.factorization 2 + 1) ∣ n - j :=
      ⟨3 ^ j.factorization 3 * c, by rw [hw]; ring⟩
    have hj' : 2 ^ (j.factorization 2 + 1) ∣ n - (n - j) := Nat.dvd_sub h2n h
    rw [hjsub] at hj'
    exact Nat.pow_succ_factorization_not_dvd hj0 Nat.prime_two hj'
  have hw3 : ¬ 3 ∣ w := by
    rintro ⟨c, rfl⟩
    have h : 3 ^ (j.factorization 3 + 1) ∣ n - j :=
      ⟨2 ^ j.factorization 2 * c, by rw [hw]; ring⟩
    have hj' : 3 ^ (j.factorization 3 + 1) ∣ n - (n - j) := Nat.dvd_sub h3n h
    rw [hjsub] at hj'
    exact Nat.pow_succ_factorization_not_dvd hj0 Nat.prime_three hj'
  have h5 : 5 ^ Ω w ≤ w := five_pow_omega_le w hw1 hw2 hw3
  have h4 : 2 ^ (2 * Ω w) ≤ 5 ^ Ω w := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) _
  have hwle : w ≤ n - j := by
    rw [hw]
    exact Nat.le_mul_of_pos_left w hg0
  have hlt : 2 ^ (2 * Ω w) < 2 ^ (k + 1) := by omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  omega

private theorem first_moment_pigeonhole (S : Finset ℕ) (d : ℕ → ℕ) (hS : 0 < S.card)
    (h : 2 * (∑ n ∈ S, d n) ≤ S.card) : ∃ n ∈ S, d n = 0 := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have : S.card ≤ ∑ n ∈ S, d n := by
    calc S.card = ∑ _n ∈ S, 1 := by simp
      _ ≤ ∑ n ∈ S, d n := Finset.sum_le_sum fun n hn => Nat.one_le_iff_ne_zero.mpr (hne n hn)
  omega

private theorem barrier_of_core (k n : ℕ) (hhi : n ≤ 2 ^ (k + 1))
    (hM : 2 ^ (Nat.log 2 (k + 1) + 1) * 3 ^ (Nat.log 3 (k + 1) + 1) ∣ n)
    (hS : ((Finset.Icc 1 (4 * (Nat.log 2 k + 1))).filter fun j : ℕ => j < Ω (n - j)) = ∅)
    (hD : ((Finset.Icc (4 * (Nat.log 2 k + 1) + 1) ((k + 1) / 2 + Nat.log 2 (k + 1))).filter
        fun j : ℕ => j < j.factorization 2 + j.factorization 3 +
          Ω ((n - j) / (2 ^ j.factorization 2 * 3 ^ j.factorization 3))).card = 0) :
    Erdos413.IsBarrier (fun m => (Ω m : ℝ)) n := by
  intro m hm
  have key : m + Ω m ≤ n := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · have e : n - (n - m) = m := by omega
      by_cases hbig : k + 1 < n - m
      · have h1 : 2 ^ Ω m ≤ m := two_pow_omega_le m hm0
        have h2 : 2 ^ Ω m < 2 ^ (k + 1) := by omega
        have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
        omega
      · by_cases hshort : n - m ≤ 4 * (Nat.log 2 k + 1)
        · have h := Finset.filter_eq_empty_iff.mp hS (Finset.mem_Icc.mpr ⟨by omega, hshort⟩)
          rw [e] at h
          omega
        · obtain ⟨hg, hab, hw⟩ := val23_pinning k n (n - m) hhi hM (by omega) (by omega) (by omega)
          have hΩ := omega_split (n - (n - m)) _ _ (by omega) hg
          rw [e] at hΩ hw
          by_cases hmid : n - m ≤ (k + 1) / 2 + Nat.log 2 (k + 1)
          · have hnot := (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hD))
              (Finset.mem_Icc.mpr ⟨by omega, hmid⟩)
            rw [e] at hnot
            omega
          · omega
  simp only []
  exact_mod_cast key

end

theorem main : H1 → H2 → type_of% @Erdos413.erdos_413.variants.bigOmega := by
  intro h1 h2
  obtain ⟨K₀, hK⟩ := h2
  apply Set.infinite_of_forall_exists_gt
  intro T
  obtain ⟨k, hk, hpos⟩ := h1 (max T K₀)
  obtain ⟨n, hn, hd⟩ := first_moment_pigeonhole _ _ hpos (hK k (le_trans (le_max_right _ _) hk))
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  obtain ⟨⟨hlo, hhi⟩, hM, hS⟩ := hn
  refine ⟨n, barrier_of_core k n hhi hM hS hd, ?_⟩
  have : k < 2 ^ k := Nat.lt_two_pow_self
  have := le_max_left T K₀
  omega

end OMA.R_Erdos413_erdos_413_variants_bigOmega_R3
