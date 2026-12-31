import FormalConjectures.ErdosProblems.«413»
import Mathlib

-- Reduction Erdos413.erdos_413.parts.i.R2 of Erdős Problem 413 (ω-barriers)
-- Credit: @granaria

/-
Dyadic 6-wheel with an unconditional divisor-moment tail.

Candidates are n = 6 * t in the dyadic interval [2 ^ k, 2 ^ (k + 1)], with L = Nat.log 2 k + 1.
The lags j = n - m are split into four ranges without a gap:

* j = 1, 2, 3: proved here from the wheel conditions (6t - 1 prime, 3t - 1 prime,
  ω (2t - 1) ≤ 2), since 6t - 2 = 2 (3t - 1) and 6t - 3 = 3 (2t - 1).
* 4 ≤ j ≤ 3 L: part of the sieve condition counted by H1.
* 3 L < j < 4 L ^ 2: the exceptional set bounded by H2.
* j ≥ 4 L ^ 2: proved here for all k ≥ 2, in ℕ only. From 2 ^ ω m ≤ d(m) and
  ∑_{m ≤ N} d(m) = ∑_{d ≤ N} N / d ≤ N (log₂ N + 1), the candidates n ≤ 2 ^ (k + 1) that fail
  at some lag j ≥ 4 L ^ 2 number fewer than 2 ^ (k - 2 L ^ 2).

So H1 only has to beat the explicit threshold 2 * 2 ^ (k - 2 L ^ 2), and H2 only has to keep
half of the candidates.
-/

open ArithmeticFunction
open scoped omega

namespace OMA.R_Erdos413_erdos_413_parts_i_R2

/-- **Abundance of wheel candidates.** At arbitrarily large dyadic scales `k`, more than
`2 * 2 ^ (k - 2 L ^ 2)` values `t` with `2 ^ k ≤ 6 t ≤ 2 ^ (k + 1)` satisfy the wheel conditions
(`6t - 1` prime, `3t - 1` prime, `ω (2t - 1) ≤ 2`) and the short-lag conditions
`ω (6t - j) ≤ j` for `4 ≤ j ≤ 3 L`, where `L = Nat.log 2 k + 1`. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K, 2 * 2 ^ (k - 2 * (Nat.log 2 k + 1) ^ 2) <
    ((Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6)).filter fun m : ℕ =>
      (6 * m - 1).Prime ∧ (3 * m - 1).Prime ∧ ω (2 * m - 1) ≤ 2 ∧
        ∀ j ≤ 3 * (Nat.log 2 k + 1), 4 ≤ j → ω (6 * m - j) ≤ j).card

/-- **Middle lags are rarely violated.** From some scale on, at most half of the wheel candidates
of `H1` fail at a lag `j` in the middle range `3 L < j < 4 L ^ 2`, that is, have
`j < ω (6t - j)` there. -/
def H2 : Prop :=
  ∃ K₀ : ℕ, ∀ k ≥ K₀,
    2 * (((Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6)).filter fun m : ℕ =>
      (6 * m - 1).Prime ∧ (3 * m - 1).Prime ∧ ω (2 * m - 1) ≤ 2 ∧
        ∀ j ≤ 3 * (Nat.log 2 k + 1), 4 ≤ j → ω (6 * m - j) ≤ j).filter fun m : ℕ =>
      ∃ j < 4 * (Nat.log 2 k + 1) ^ 2, 3 * (Nat.log 2 k + 1) < j ∧ j < ω (6 * m - j)).card ≤
    ((Finset.Icc ((2 ^ k + 5) / 6) (2 ^ (k + 1) / 6)).filter fun m : ℕ =>
      (6 * m - 1).Prime ∧ (3 * m - 1).Prime ∧ ω (2 * m - 1) ≤ 2 ∧
        ∀ j ≤ 3 * (Nat.log 2 k + 1), 4 ≤ j → ω (6 * m - j) ≤ j).card

section

private theorem omega_eq_card (n : ℕ) : ω n = n.primeFactors.card := by
  rw [cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

private theorem omega_mul_le (a b : ℕ) : ω (a * b) ≤ ω a + ω b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [omega_eq_card, omega_eq_card, omega_eq_card, Nat.primeFactors_mul (by omega) (by omega)]
  exact Finset.card_union_le _ _

private theorem two_pow_omega_le (m : ℕ) (hm : m ≠ 0) : 2 ^ ω m ≤ m.divisors.card := by
  rw [Nat.card_divisors hm, omega_eq_card, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => by norm_num) fun p hp => ?_
  have hp' := Nat.mem_primeFactors.1 hp
  have := Nat.Prime.factorization_pos_of_dvd hp'.1 hm hp'.2.1
  omega

private theorem harm_pow (N a : ℕ) : ∑ d ∈ Finset.Ico 1 (2 ^ a), N / d ≤ N * a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Finset.sum_Ico_consecutive _ Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by norm_num) (by omega : a ≤ a + 1))]
    have h2 : ∑ d ∈ Finset.Ico (2 ^ a) (2 ^ (a + 1)), N / d ≤ N := by
      calc ∑ d ∈ Finset.Ico (2 ^ a) (2 ^ (a + 1)), N / d
          ≤ ∑ _d ∈ Finset.Ico (2 ^ a) (2 ^ (a + 1)), N / 2 ^ a :=
            Finset.sum_le_sum fun d hd =>
              Nat.div_le_div_left (Finset.mem_Ico.1 hd).1 (by positivity)
        _ = 2 ^ a * (N / 2 ^ a) := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
            congr 1
            rw [pow_succ]
            omega
        _ ≤ N := Nat.mul_div_le N _
    rw [Nat.mul_succ]
    omega

private theorem harmonic (N : ℕ) : ∑ d ∈ Finset.Ioc 0 N, N / d ≤ N * (Nat.log 2 N + 1) := by
  refine le_trans (Finset.sum_le_sum_of_subset ?_) (harm_pow N _)
  intro d hd
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N
  simp only [Finset.mem_Ioc, Finset.mem_Ico] at hd ⊢
  omega

private theorem divisor_sum (N : ℕ) :
    ∑ m ∈ Finset.Ioc 0 N, m.divisors.card ≤ N * (Nat.log 2 N + 1) := by
  refine le_trans (le_of_eq ?_) (harmonic N)
  have h : ∀ m ∈ Finset.Ioc 0 N,
      m.divisors.card = ∑ d ∈ Finset.Ioc 0 N, if d ∣ m then 1 else 0 := by
    intro m hm
    rw [← Finset.card_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hm.1, (Nat.le_of_dvd hm.1 hd).trans hm.2⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.card_filter, Nat.Ioc_filter_dvd_card_eq_div]

private theorem loss (r J : ℕ) : (r - J) * 2 ^ J ≤ 2 ^ r := by
  rcases le_total r J with h | h
  · simp [Nat.sub_eq_zero_of_le h]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

private theorem countTail (D : Finset ℕ) (N J : ℕ)
    (hD : ∀ n ∈ D, n ≤ N ∧ ∃ m < n, J ≤ n - m ∧ n - m < ω m) :
    D.card * 2 ^ J ≤ N * (Nat.log 2 N + 1) := by
  have hsub : D ⊆ (Finset.Ioc 0 N).biUnion fun m => Finset.Ico (m + J) (m + ω m) := by
    intro n hn
    obtain ⟨hnN, m, hm, hJ, hω⟩ := hD n hn
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hω
    simp only [Finset.mem_biUnion, Finset.mem_Ioc, Finset.mem_Ico]
    exact ⟨m, ⟨by omega, by omega⟩, by omega, by omega⟩
  have hcard : D.card ≤ ∑ m ∈ Finset.Ioc 0 N, (ω m - J) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.card_Ico]
    omega
  calc D.card * 2 ^ J ≤ (∑ m ∈ Finset.Ioc 0 N, (ω m - J)) * 2 ^ J :=
        Nat.mul_le_mul_right _ hcard
    _ = ∑ m ∈ Finset.Ioc 0 N, (ω m - J) * 2 ^ J := Finset.sum_mul _ _ _
    _ ≤ ∑ m ∈ Finset.Ioc 0 N, m.divisors.card := Finset.sum_le_sum fun m hm =>
        (loss _ _).trans (two_pow_omega_le m (by have := (Finset.mem_Ioc.1 hm).1; omega))
    _ ≤ N * (Nat.log 2 N + 1) := divisor_sum N

private theorem tail (k L : ℕ) (hL : 2 ≤ L) (hkL : k < 2 ^ L) (T : Finset ℕ)
    (hT : ∀ t ∈ T, 6 * t ≤ 2 ^ (k + 1) ∧
      ∃ m < 6 * t, 4 * L ^ 2 ≤ 6 * t - m ∧ 6 * t - m < ω m) :
    T.card < 2 ^ (k - 2 * L ^ 2) := by
  have h := countTail (T.image fun t => 6 * t) (2 ^ (k + 1)) (4 * L ^ 2) (by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
    exact hT t ht)
  rw [Finset.card_image_of_injective _ (fun a b hab => by omega),
    Nat.log_pow (by norm_num)] at h
  have h1 : L + 3 ≤ 2 * L ^ 2 := by nlinarith
  have h2 : 2 ^ (L + 3) ≤ 2 ^ (2 * L ^ 2) := Nat.pow_le_pow_right (by norm_num) h1
  have h3 : 2 ^ (L + 3) = 2 ^ L * 8 := by rw [pow_add]; norm_num
  have h4 : 2 * (k + 1 + 1) < 2 ^ (2 * L ^ 2) := by omega
  have h5 : 2 ^ (k + 1) * (k + 1 + 1) < 2 ^ k * 2 ^ (2 * L ^ 2) := by
    rw [pow_succ, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left h4 (by positivity)
  have h6 : 2 ^ k * 2 ^ (2 * L ^ 2) ≤ 2 ^ (k - 2 * L ^ 2) * 2 ^ (4 * L ^ 2) := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h (lt_of_lt_of_le h5 h6))

private theorem exists_good (k L : ℕ) (hL : 2 ≤ L) (hkL : k < 2 ^ L) (A : Finset ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hA : ∀ t ∈ A, 6 * t ≤ 2 ^ (k + 1))
    (h1 : 2 * 2 ^ (k - 2 * L ^ 2) < A.card) (h2 : 2 * (A.filter P).card ≤ A.card) :
    ∃ t ∈ A, ¬ P t ∧ ∀ m < 6 * t, 4 * L ^ 2 ≤ 6 * t - m → ω m ≤ 6 * t - m := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : A ⊆ A.filter P ∪
      A.filter (fun t => ∃ m < 6 * t, 4 * L ^ 2 ≤ 6 * t - m ∧ 6 * t - m < ω m) := by
    intro t ht
    by_cases hP : P t
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht, hP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ht, hcon t ht hP⟩)
  have hT := tail k L hL hkL
    (A.filter (fun t => ∃ m < 6 * t, 4 * L ^ 2 ≤ 6 * t - m ∧ 6 * t - m < ω m)) (by
      intro t ht
      have := Finset.mem_filter.1 ht
      exact ⟨hA t this.1, this.2⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

private theorem lags (L t : ℕ) (h1 : (6 * t - 1).Prime) (h2 : (3 * t - 1).Prime)
    (h3 : ω (2 * t - 1) ≤ 2) (h4 : ∀ j ≤ 3 * L, 4 ≤ j → ω (6 * t - j) ≤ j)
    (h5 : ∀ j < 4 * L ^ 2, 3 * L < j → ω (6 * t - j) ≤ j)
    (h6 : ∀ m < 6 * t, 4 * L ^ 2 ≤ 6 * t - m → ω m ≤ 6 * t - m) :
    ∀ m < 6 * t, ω m ≤ 6 * t - m := by
  intro m hm
  have ht : 1 ≤ t := by
    have := h1.two_le
    omega
  by_cases c6 : 4 * L ^ 2 ≤ 6 * t - m
  · exact h6 m hm c6
  have hmj : 6 * t - (6 * t - m) = m := by omega
  by_cases c5 : 3 * L < 6 * t - m
  · have := h5 (6 * t - m) (by omega) c5
    rwa [hmj] at this
  by_cases c4 : 4 ≤ 6 * t - m
  · have := h4 (6 * t - m) (by omega) c4
    rwa [hmj] at this
  have hcases : m = 6 * t - 1 ∨ m = 2 * (3 * t - 1) ∨ m = 3 * (2 * t - 1) := by omega
  rcases hcases with rfl | rfl | rfl
  · rw [cardDistinctFactors_apply_prime h1]
    omega
  · have := omega_mul_le 2 (3 * t - 1)
    rw [cardDistinctFactors_apply_prime Nat.prime_two, cardDistinctFactors_apply_prime h2] at this
    omega
  · have := omega_mul_le 3 (2 * t - 1)
    rw [cardDistinctFactors_apply_prime Nat.prime_three] at this
    omega

private theorem barrier_of_lags (n : ℕ) (h : ∀ m < n, ω m ≤ n - m) :
    Erdos413.IsBarrier (fun m => (ω m : ℝ)) n := by
  intro m hm
  have key : m + ω m ≤ n := by
    have := h m hm
    omega
  show (m : ℝ) + (ω m : ℝ) ≤ (n : ℝ)
  exact_mod_cast key

private theorem infinite_of_unbounded (S : Set ℕ) (h : ∀ T : ℕ, ∃ n ∈ S, T ≤ n) :
    S.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨n, hn, hge⟩ := h (B + 1)
  have := hB hn
  omega

end

theorem main : H1 → H2 → type_of% @Erdos413.erdos_413.parts.i := by
  intro h1 h2
  obtain ⟨K₀, h2⟩ := h2
  apply infinite_of_unbounded
  intro T
  obtain ⟨k, hk, hcard⟩ := h1 (max T (max K₀ 2))
  have hkT : T ≤ k := le_trans (le_max_left _ _) hk
  have hkK : K₀ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk2 : 2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hL : 2 ≤ Nat.log 2 k + 1 := by
    have := Nat.log_pos (b := 2) (by norm_num) hk2
    omega
  have hkL : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  obtain ⟨t, htA, htP, htail⟩ := exists_good k (Nat.log 2 k + 1) hL hkL _ _ (by
    intro t ht
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 ht).1).2
    omega) hcard (h2 k hkK)
  obtain ⟨hIcc, hp1, hp2, hω3, hshort⟩ := Finset.mem_filter.1 htA
  push Not at htP
  refine ⟨6 * t, barrier_of_lags _ (lags _ t hp1 hp2 hω3 hshort htP htail), ?_⟩
  have h2k : k < 2 ^ k := Nat.lt_two_pow_self
  have := (Finset.mem_Icc.1 hIcc).1
  omega

end OMA.R_Erdos413_erdos_413_parts_i_R2
