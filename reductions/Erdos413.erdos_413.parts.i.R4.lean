import FormalConjectures.ErdosProblems.«413»
import Mathlib

-- Reduction Erdos413.erdos_413.parts.i.R4 of Erdős Problem 413 — i
-- Growing primorial wheel, sub-logarithmic window compression, first-moment defect pigeonhole.

open ArithmeticFunction Finset
open scoped omega

namespace OMA.R_Erdos413_erdos_413_parts_i_R4

/- Parameters on the dyadic block [2^k, 2^(k+1)]:
   s  = max 2 (log₂ (log₂ k + 4))            wheel exponent, tends to infinity
   P  = product of all primes ≤ 2^s           the wheel
   J₀ = 4 * (log₂ k + 1)                      short lags, prescribed directly
   L  = k / s + log₂ (k + 1)                  compressed window, o(k)
   S  = wheel points n of the block with ω (n - j) ≤ j for all lags 1 ≤ j ≤ J₀
   defect n = number of lags J₀ < j ≤ L at which
              ω j + #{p ∣ n - j : p > 2^s} exceeds j.
   Lags above L need no hypothesis at all (proved below). -/

/- Supply: infinitely many blocks contain a wheel point with good short lags. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    0 < ((Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
      ((Finset.Icc 1 (2 ^ (max 2 (Nat.log 2 (Nat.log 2 k + 4))))).filter Nat.Prime).prod id ∣ n ∧
        ∀ j ≤ 4 * (Nat.log 2 k + 1), 1 ≤ j → ω (n - j) ≤ j).card

/- First moment: eventually the total defect over the intermediate lags is at most
   half the number of admissible wheel points. -/
def H2 : Prop :=
  ∃ K₀ : ℕ, ∀ k ≥ K₀,
    2 * (∑ n ∈ ((Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
        ((Finset.Icc 1 (2 ^ (max 2 (Nat.log 2 (Nat.log 2 k + 4))))).filter Nat.Prime).prod id ∣ n ∧
          ∀ j ≤ 4 * (Nat.log 2 k + 1), 1 ≤ j → ω (n - j) ≤ j),
      ((Finset.Icc (4 * (Nat.log 2 k + 1) + 1)
          (k / (max 2 (Nat.log 2 (Nat.log 2 k + 4))) + Nat.log 2 (k + 1))).filter fun j : ℕ =>
        j < ω j + ((n - j).primeFactors.filter fun p =>
          2 ^ (max 2 (Nat.log 2 (Nat.log 2 k + 4))) < p).card).card)
    ≤ ((Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
      ((Finset.Icc 1 (2 ^ (max 2 (Nat.log 2 (Nat.log 2 k + 4))))).filter Nat.Prime).prod id ∣ n ∧
        ∀ j ≤ 4 * (Nat.log 2 k + 1), 1 ≤ j → ω (n - j) ≤ j).card

section

private theorem two_pow_omega_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ ω m ≤ m := by
  rw [cardDistinctFactors_eq_card_primeFactors]
  calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ m.primeFactors, p :=
        prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private theorem small_prime_pinning {n j s : ℕ}
    (hP : ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id ∣ n) (hj : 1 ≤ j) (hjn : j ≤ n) :
    ω (n - j) ≤ ω j + ((n - j).primeFactors.filter fun p => 2 ^ s < p).card := by
  rw [cardDistinctFactors_eq_card_primeFactors, cardDistinctFactors_eq_card_primeFactors]
  have hsub : (n - j).primeFactors ⊆
      j.primeFactors ∪ ((n - j).primeFactors.filter fun p => 2 ^ s < p) := by
    intro p hp
    by_cases h : 2 ^ s < p
    · exact mem_union_right _ (mem_filter.2 ⟨hp, h⟩)
    · refine mem_union_left _ ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpn : p ∣ n :=
        (Finset.dvd_prod_of_mem id
          (mem_filter.2 ⟨mem_Icc.2 ⟨hpp.one_lt.le, not_lt.1 h⟩, hpp⟩)).trans hP
      have hpd : p ∣ n - j := Nat.dvd_of_mem_primeFactors hp
      have hpj : p ∣ j := (Nat.dvd_add_right hpd).1 (by rwa [Nat.sub_add_cancel hjn])
      exact Nat.mem_primeFactors.2 ⟨hpp, hpj, by omega⟩
  exact (card_le_card hsub).trans (card_union_le _ _)

private theorem rough_card_le {m k s : ℕ} (hm : 1 ≤ m) (hlt : m < 2 ^ (k + 1)) (hs : 1 ≤ s) :
    (m.primeFactors.filter fun p => 2 ^ s < p).card ≤ k / s := by
  have h : (2 ^ s) ^ (m.primeFactors.filter fun p => 2 ^ s < p).card ≤ m := by
    calc (2 ^ s) ^ (m.primeFactors.filter fun p => 2 ^ s < p).card
        = ∏ _p ∈ m.primeFactors.filter (fun p => 2 ^ s < p), 2 ^ s := (prod_const _).symm
      _ ≤ ∏ p ∈ m.primeFactors.filter (fun p => 2 ^ s < p), p :=
          prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (mem_filter.1 hp).2.le)
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
            (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  rw [← pow_mul] at h
  have h2 : s * (m.primeFactors.filter fun p => 2 ^ s < p).card < k + 1 :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).1 (h.trans_lt hlt)
  exact (Nat.le_div_iff_mul_le hs).2 (by rw [mul_comm]; omega)

/- Every lag L < j ≤ k + 1 is automatic at a wheel point. -/
private theorem sublog_window_compression {n j k s : ℕ}
    (hP : ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id ∣ n) (hs : 1 ≤ s)
    (hhi : n ≤ 2 ^ (k + 1)) (hj : 1 ≤ j) (hjn : j < n) (hjk : j ≤ k + 1) :
    ω (n - j) ≤ k / s + Nat.log 2 (k + 1) := by
  have hpin := small_prime_pinning hP hj hjn.le
  have hrough := rough_card_le (m := n - j) (k := k) (by omega) (by omega) hs
  have hωj : ω j ≤ Nat.log 2 (k + 1) :=
    Nat.le_log_of_pow_le (by norm_num) ((two_pow_omega_le hj).trans hjk)
  omega

private theorem first_moment_pigeonhole {S : Finset ℕ} {f : ℕ → ℕ} (hpos : 0 < S.card)
    (h : 2 * ∑ n ∈ S, f n ≤ S.card) : ∃ n ∈ S, f n = 0 := by
  by_contra hne
  push Not at hne
  have hle : S.card ≤ ∑ n ∈ S, f n := by
    simpa using Finset.card_nsmul_le_sum S f 1 (fun n hn => Nat.one_le_iff_ne_zero.2 (hne n hn))
  omega

private theorem infinite_of_unbounded {A : Set ℕ} (h : ∀ T, ∃ n ∈ A, T ≤ n) : A.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨b, hb⟩
  obtain ⟨n, hn, hbn⟩ := h (b + 1)
  have := hb hn
  omega

private theorem barrier_of_wheel {n k s J₀ : ℕ}
    (hP : ((Finset.Icc 1 (2 ^ s)).filter Nat.Prime).prod id ∣ n) (hs : 1 ≤ s)
    (hhi : n ≤ 2 ^ (k + 1))
    (hsmall : ∀ j ≤ J₀, 1 ≤ j → ω (n - j) ≤ j)
    (hdef : ∀ j ∈ Finset.Icc (J₀ + 1) (k / s + Nat.log 2 (k + 1)),
      ¬ j < ω j + ((n - j).primeFactors.filter fun p => 2 ^ s < p).card) :
    Erdos413.IsBarrier (fun m => (ω m : ℝ)) n := by
  have lag : ∀ j, 1 ≤ j → j ≤ n → ω (n - j) ≤ j := by
    intro j hj hjn
    by_cases h1 : j ≤ J₀
    · exact hsmall j h1 hj
    by_cases h2 : j ≤ k / s + Nat.log 2 (k + 1)
    · have hpin := small_prime_pinning hP hj hjn
      have := hdef j (mem_Icc.2 ⟨by omega, h2⟩)
      omega
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · simp
    by_cases h3 : j ≤ k + 1
    · have := sublog_window_compression hP hs hhi hj hlt h3
      omega
    · have hpow : 2 ^ ω (n - j) < 2 ^ (k + 1) :=
        (two_pow_omega_le (m := n - j) (by omega)).trans_lt (by omega)
      have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hpow
      omega
  intro m hmn
  have h := lag (n - m) (by omega) (by omega)
  rw [Nat.sub_sub_self hmn.le] at h
  show (m : ℝ) + (ω m : ℝ) ≤ (n : ℝ)
  exact_mod_cast (show m + ω m ≤ n by omega)

end

theorem main : H1 → H2 → type_of% @Erdos413.erdos_413.parts.i := by
  intro h1 h2
  apply infinite_of_unbounded
  intro T
  obtain ⟨K₀, hK⟩ := h2
  obtain ⟨k, hk, hpos⟩ := h1 (max K₀ T)
  obtain ⟨n, hnS, hd⟩ := first_moment_pigeonhole hpos (hK k ((le_max_left _ _).trans hk))
  obtain ⟨hblock, hP, hsmall⟩ := mem_filter.1 hnS
  obtain ⟨hlo, hhi⟩ := mem_Icc.1 hblock
  refine ⟨n, barrier_of_wheel hP (le_trans (by norm_num) (le_max_left _ _)) hhi hsmall
    (filter_eq_empty_iff.1 (card_eq_zero.1 hd)), ?_⟩
  have := Nat.lt_two_pow_self (n := k)
  have := (le_max_right K₀ T).trans hk
  omega

end OMA.R_Erdos413_erdos_413_parts_i_R4
