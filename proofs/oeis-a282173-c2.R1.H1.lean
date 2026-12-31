import OMAReductions.R_oeis_a282173_c2_R1
import Mathlib

open Finset Nat

private lemma centralBinom_le_bound (n : ℕ) (hn : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Ioc n (2 * n)).filter Nat.Prime).card := by
  have n_pos : 0 < n := Nat.zero_lt_of_lt hn
  have n2_pos : 1 ≤ 2 * n := Nat.mul_pos (by decide) n_pos
  let f : ℕ → ℕ := fun p => p ^ (centralBinom n).factorization p
  let A := (range (2 * n / 3 + 1)).filter Nat.Prime
  let B := (Ioc n (2 * n)).filter Nat.Prime
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have h1 : p ≤ 2 * n / 3 := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hpA).1)
    have h2 : n < p := (mem_Ioc.mp (mem_filter.mp hpB).1).1
    omega
  have hsub : A ∪ B ⊆ range (2 * n + 1) := by
    intro p hp
    rw [mem_range]
    rcases mem_union.mp hp with hpA | hpB
    · have h1 := mem_range.mp (mem_filter.mp hpA).1
      omega
    · have h2 := (mem_Ioc.mp (mem_filter.mp hpB).1).2
      omega
  have hcb_eq : centralBinom n = (∏ p ∈ A, f p) * (∏ p ∈ B, f p) := by
    rw [← prod_union hdisj]
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    refine prod_subset hsub ?_
    intro p hp hnot
    by_cases hprime : Nat.Prime p
    · rw [mem_range, Nat.lt_succ_iff] at hp
      have hgt : 2 * n / 3 < p := by
        by_contra hle
        exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩))
      have hle_n : p ≤ n := by
        by_contra hgt_n
        exact hnot (mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hp⟩, hprime⟩))
      have h23 : 2 * n < 3 * p := by omega
      dsimp only [f]
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn hle_n h23, pow_zero]
    · dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom hprime, pow_zero]
  rw [hcb_eq]
  have hA : ∏ p ∈ A, f p ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    rw [← prod_filter_mul_prod_filter_not A (· ≤ sqrt (2 * n))]
    refine Nat.mul_le_mul ?_ ?_
    · refine (prod_le_prod' fun p _ => pow_factorization_choose_le (Nat.mul_pos (by decide) n_pos)).trans ?_
      rw [prod_const]
      refine pow_right_mono₀ n2_pos ?_
      have hcard : (Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      refine (card_le_card fun p hp => ?_).trans hcard.le
      obtain ⟨h1, h2⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_filter.mp h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := mem_filter.mp hp
        have hprime := (mem_filter.mp h1).2
        refine (pow_right_mono₀ hprime.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp (not_le.mp h2))
      · refine prod_le_prod_of_subset_of_one_le' (filter_subset _ _) ?_
        exact fun p hp _ => (mem_filter.mp hp).2.one_lt.le
  have hB : ∏ p ∈ B, f p ≤ (2 * n) ^ B.card := by
    refine (prod_le_prod' fun p _ => pow_factorization_choose_le (Nat.mul_pos (by decide) n_pos)).trans ?_
    rw [prod_const]
  exact Nat.mul_le_mul hA hB

private lemma two_mul_le_two_pow (k : ℕ) (hk : 10 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    omega

private lemma sq_ineq (k : ℕ) (hk : 10 ≤ k) :
    4 * (k + 1) ^ 2 * 2 ^ (k + 1) ≤ (2 ^ k - 2 * k) ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h2k : 2 * k ≤ 2 ^ k := two_mul_le_two_pow k hk
    have hstep1 : 2 * (2 ^ k - 2 * k) ≤ 2 ^ (k + 1) - 2 * (k + 1) := by
      rw [pow_succ]
      omega
    have hstep2 : 4 * (2 ^ k - 2 * k) ^ 2 ≤ (2 ^ (k + 1) - 2 * (k + 1)) ^ 2 := by
      have := Nat.pow_le_pow_left hstep1 2
      simpa [mul_pow] using this
    have hpoly : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
    calc 4 * (k + 1 + 1) ^ 2 * 2 ^ (k + 1 + 1)
        = 4 * (k + 2) ^ 2 * (2 * 2 ^ (k + 1)) := by rw [pow_succ]; ring
      _ ≤ 4 * (2 * (k + 1) ^ 2) * (2 * 2 ^ (k + 1)) := by gcongr
      _ = 4 * (4 * (k + 1) ^ 2 * 2 ^ (k + 1)) := by ring
      _ ≤ 4 * (2 ^ k - 2 * k) ^ 2 := Nat.mul_le_mul_left 4 ih
      _ ≤ (2 ^ (k + 1) - 2 * (k + 1)) ^ 2 := hstep2

private lemma sqrt_ineq (k : ℕ) (hk : 10 ≤ k) :
    2 * k + 2 * (k + 1) * sqrt (2 * 2 ^ k) ≤ 2 ^ k := by
  have h2k : 2 * k ≤ 2 ^ k := two_mul_le_two_pow k hk
  have hsq : (2 * (k + 1) * sqrt (2 * 2 ^ k)) ^ 2 ≤ (2 ^ k - 2 * k) ^ 2 := by
    calc (2 * (k + 1) * sqrt (2 * 2 ^ k)) ^ 2
        = 4 * (k + 1) ^ 2 * (sqrt (2 * 2 ^ k) * sqrt (2 * 2 ^ k)) := by ring
      _ ≤ 4 * (k + 1) ^ 2 * (2 * 2 ^ k) :=
        Nat.mul_le_mul_left _ (Nat.sqrt_le (2 * 2 ^ k))
      _ = 4 * (k + 1) ^ 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ (2 ^ k - 2 * k) ^ 2 := sq_ineq k hk
  have hle : 2 * (k + 1) * sqrt (2 * 2 ^ k) ≤ 2 ^ k - 2 * k :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  omega

theorem OMA.solution : OMA.R_oeis_a282173_c2_R1.H1 := by
  intro k hk
  set n := 2 ^ k
  set c := ((Ioc n (2 * n)).filter Nat.Prime).card
  have hn_ge : 1024 ≤ n := by
    calc 1024 = 2 ^ 10 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hlow : 4 ^ n < n * centralBinom n :=
    Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hup : centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ c :=
    centralBinom_le_bound n (by omega)
  have hlt : 4 ^ n < n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ c) :=
    lt_of_lt_of_le hlow (Nat.mul_le_mul_left n hup)
  have h2n : 2 * n = 2 ^ (k + 1) := by
    simp only [n, pow_succ, mul_comm]
  have h4n : 4 ^ n = 2 ^ (2 * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have h4div : 4 ^ (2 * n / 3) = 2 ^ (2 * (2 * n / 3)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have hpow : 2 ^ (2 * n) < 2 ^ (k + (k + 1) * sqrt (2 * n) + 2 * (2 * n / 3) + (k + 1) * c) := by
    calc 2 ^ (2 * n)
        = 4 ^ n := h4n.symm
      _ < n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ c) := hlt
      _ = 2 ^ k * ((2 ^ (k + 1)) ^ sqrt (2 * n) * 2 ^ (2 * (2 * n / 3)) * (2 ^ (k + 1)) ^ c) := by
        rw [h4div, h2n]
      _ = 2 ^ (k + (k + 1) * sqrt (2 * n) + 2 * (2 * n / 3) + (k + 1) * c) := by
        simp only [← pow_mul, ← pow_add]
        ring_nf
  have hexp : 2 * n < k + (k + 1) * sqrt (2 * n) + 2 * (2 * n / 3) + (k + 1) * c :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hdiv : 3 * (2 * n / 3) ≤ 2 * n := Nat.mul_div_le (2 * n) 3
  have hsq : 2 * k + 2 * (k + 1) * sqrt (2 * n) ≤ n := sqrt_ineq k hk
  linarith
