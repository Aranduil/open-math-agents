import OMAStatements.S_mo_224351_c2
import Mathlib

open OMA.S_mo_224351_c2

namespace OMA.P_mo_224351_c2

/-! ### Part 1: General weighted Simsun identity `∑ c n k * 2^(n - k) = (n + 1)!` -/

private lemma c_eq_zero_of_gt (n k : ℕ) (hk : n / 2 < k) : c n k = 0 := by
  cases n with
  | zero => simp [c]
  | succ m =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [c, hk, ↓reduceIte]

private lemma c_recurrence (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkle : k ≤ (n + 1) / 2) :
    c (n + 1) k = (k + 1) * c n k + (n + 2 - 2 * k) * c n (k - 1) := by
  cases k with
  | zero => omega
  | succ j =>
    have hnot : ¬ (n + 1) / 2 < j + 1 := by omega
    simp only [c, hnot, ↓reduceIte, Nat.add_sub_cancel]
    have hcoef : n + 1 - 2 * (j + 1) + 1 = n + 2 - 2 * (j + 1) := by omega
    rw [hcoef]

/-- Helper: the weighted sum over ANY upper bound `M ≥ n / 2` equals the same value. -/
private lemma weighted_sum_extend (n M : ℕ) (hM : n / 2 ≤ M) :
    ∑ k ∈ Finset.range (M + 1), c n k * 2 ^ (n - k) =
      ∑ k ∈ Finset.range (n / 2 + 1), c n k * 2 ^ (n - k) := by
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hnot
  rw [Finset.mem_range] at hk hnot
  rw [c_eq_zero_of_gt n k (by omega), zero_mul]

private lemma weighted_identity (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n / 2 + 1), c n k * 2 ^ (n - k) = (n + 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp [c, Finset.sum_range_succ]
  | succ r ih =>
    set n : ℕ := r + 1
    have hn1 : 1 ≤ n := by omega
    have hih := ih hn1
    change ∑ k ∈ Finset.range ((n + 1) / 2 + 1), c (n + 1) k * 2 ^ (n + 1 - k) =
      (n + 1 + 1).factorial
    -- Split `k = 0` and `k = j + 1`
    rw [Finset.sum_range_succ']
    have hc0 : c (n + 1) 0 = 1 := rfl
    rw [hc0, one_mul, Nat.sub_zero]
    -- Expand `c (n + 1) (j + 1)` using the recurrence
    have hexpand : ∑ j ∈ Finset.range ((n + 1) / 2),
        c (n + 1) (j + 1) * 2 ^ (n + 1 - (j + 1)) =
        (∑ j ∈ Finset.range ((n + 1) / 2), (j + 2) * c n (j + 1) * 2 ^ (n - j)) +
        (∑ j ∈ Finset.range ((n + 1) / 2), (n - 2 * j) * c n j * 2 ^ (n - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjlt : j < (n + 1) / 2 := Finset.mem_range.mp hj
      have hrec := c_recurrence n (j + 1) hn1 (by omega) (by omega)
      have hsub1 : n + 1 - (j + 1) = n - j := by omega
      have hsub2 : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
      rw [hrec, hsub1, hsub2, Nat.add_sub_cancel, add_mul]
    rw [hexpand]
    -- Express the first sum (shifted by `k = j + 1`) + the `k = 0` term `2^(n+1)`!
    have hsum1 : 2 ^ (n + 1) +
        ∑ j ∈ Finset.range ((n + 1) / 2), (j + 2) * c n (j + 1) * 2 ^ (n - j) =
        ∑ k ∈ Finset.range ((n + 1) / 2 + 1), 2 * (k + 1) * c n k * 2 ^ (n - k) := by
      rw [Finset.sum_range_succ']
      have hcn0 : c n 0 = 1 := rfl
      rw [hcn0, Nat.sub_zero, Nat.zero_add, mul_one, mul_one, pow_succ']
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjlt : j < (n + 1) / 2 := Finset.mem_range.mp hj
      have hpow : 2 ^ (n - j) = 2 * 2 ^ (n - (j + 1)) := by
        have : n - j = (n - (j + 1)) + 1 := by omega
        rw [this, pow_succ']
      rw [hpow]
      ring
    -- Extend the second sum to `range ((n + 1) / 2 + 1)` (the last term is 0!)
    have hsum2 : ∑ j ∈ Finset.range ((n + 1) / 2), (n - 2 * j) * c n j * 2 ^ (n - j) =
        ∑ k ∈ Finset.range ((n + 1) / 2 + 1), (n - 2 * k) * c n k * 2 ^ (n - k) := by
      rw [Finset.sum_range_succ]
      have hlast : (n - 2 * ((n + 1) / 2)) * c n ((n + 1) / 2) * 2 ^ (n - (n + 1) / 2) = 0 := by
        by_cases hpar : n % 2 = 0
        · have : (n + 1) / 2 = n / 2 := by omega
          have hsub : n - 2 * ((n + 1) / 2) = 0 := by omega
          rw [hsub, zero_mul, zero_mul]
        · have hgt : n / 2 < (n + 1) / 2 := by omega
          rw [c_eq_zero_of_gt n ((n + 1) / 2) hgt, mul_zero, zero_mul]
      rw [hlast, add_zero]
    have hcomb : (∑ j ∈ Finset.range ((n + 1) / 2), (j + 2) * c n (j + 1) * 2 ^ (n - j)) +
        (∑ j ∈ Finset.range ((n + 1) / 2), (n - 2 * j) * c n j * 2 ^ (n - j)) + 2 ^ (n + 1) =
        (n + 2) * ∑ k ∈ Finset.range ((n + 1) / 2 + 1), c n k * 2 ^ (n - k) := by
      have hreord : (∑ j ∈ Finset.range ((n + 1) / 2), (j + 2) * c n (j + 1) * 2 ^ (n - j)) +
          (∑ j ∈ Finset.range ((n + 1) / 2), (n - 2 * j) * c n j * 2 ^ (n - j)) + 2 ^ (n + 1) =
          (2 ^ (n + 1) +
            ∑ j ∈ Finset.range ((n + 1) / 2), (j + 2) * c n (j + 1) * 2 ^ (n - j)) +
          ∑ j ∈ Finset.range ((n + 1) / 2), (n - 2 * j) * c n j * 2 ^ (n - j) := by ring
      rw [hreord, hsum1, hsum2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hklt : k ≤ (n + 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkn : k ≤ n / 2
      · have hcoef : 2 * (k + 1) + (n - 2 * k) = n + 2 := by omega
        calc 2 * (k + 1) * c n k * 2 ^ (n - k) + (n - 2 * k) * c n k * 2 ^ (n - k)
            = (2 * (k + 1) + (n - 2 * k)) * (c n k * 2 ^ (n - k)) := by ring
          _ = (n + 2) * (c n k * 2 ^ (n - k)) := by rw [hcoef]
      · rw [c_eq_zero_of_gt n k (by omega)]
        ring
    rw [hcomb, weighted_sum_extend n ((n + 1) / 2) (by omega), hih, Nat.factorial_succ (n + 1)]

/-! ### Part 2: Exact odd-double-factorial identity -/

private lemma oddDoubleFact_mul (m : ℕ) :
    2 ^ m * m.factorial * oddDoubleFact m = (2 * m).factorial := by
  induction m with
  | zero => simp [oddDoubleFact]
  | succ k ih =>
    unfold oddDoubleFact at ih ⊢
    rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k)]
    calc 2 ^ k * 2 * ((k + 1) * k.factorial) * ((∏ j ∈ Finset.range k, (2 * j + 1)) * (2 * k + 1))
        = (2 * (k + 1)) * (2 * k + 1) * (2 ^ k * k.factorial * ∏ j ∈ Finset.range k, (2 * j + 1)) := by
            ring
      _ = (2 * (k + 1)) * (2 * k + 1) * (2 * k).factorial := by rw [ih]
      _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) := by ring

/-! ### Part 3: Sharp exponential improvement `4^p * A_p ≤ 2 * (2p - 1)!! * (2p + 1)!` -/

private lemma oddDoubleFact_ratio_bound (p k : ℕ) (hk : k ≤ p) :
    oddDoubleFact (p - k) * 2 ^ k ≤ 2 * oddDoubleFact p := by
  -- Induction on `k ≤ p`
  induction k with
  | zero =>
    simp only [Nat.sub_zero, pow_zero, mul_one]
    omega
  | succ j ih =>
    have hj : j ≤ p := by omega
    have hih := ih hj
    have hsplit : p - j = (p - (j + 1)) + 1 := by omega
    have hstep : oddDoubleFact (p - j) = oddDoubleFact (p - (j + 1)) * (2 * (p - (j + 1)) + 1) := by
      rw [hsplit, oddDoubleFact, Finset.prod_range_succ]
      rfl
    by_cases hlast : p - (j + 1) = 0
    · -- `j + 1 = p`, so `oddDoubleFact 0 = 1`; need `2 ^ p ≤ 2 * oddDoubleFact p`
      rw [hlast]
      simp only [oddDoubleFact, Finset.range_zero, Finset.prod_empty, one_mul]
      have hjp : j + 1 = p := by omega
      rw [hjp]
      -- Prove `2 ^ p ≤ 2 * oddDoubleFact p` for all `p ≥ 1` by induction on `p`
      have hpow_le : ∀ m : ℕ, 1 ≤ m → 2 ^ m ≤ 2 * oddDoubleFact m := by
        intro m hm
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
        induction r with
        | zero => simp [oddDoubleFact]
        | succ t iht =>
          have hih2 := iht (by omega)
          have hstep2 : oddDoubleFact (t + 1 + 1) = oddDoubleFact (t + 1) * (2 * (t + 1) + 1) := by
            unfold oddDoubleFact
            rw [Finset.prod_range_succ]
          rw [hstep2, pow_succ]
          have hge2 : 2 ≤ 2 * (t + 1) + 1 := by omega
          calc 2 ^ (t + 1) * 2
              ≤ (2 * oddDoubleFact (t + 1)) * 2 := Nat.mul_le_mul_right 2 hih2
            _ ≤ (2 * oddDoubleFact (t + 1)) * (2 * (t + 1) + 1) := Nat.mul_le_mul_left _ hge2
            _ = 2 * (oddDoubleFact (t + 1) * (2 * (t + 1) + 1)) := by ring
      exact hpow_le p (by omega)
    · -- `p - (j + 1) ≥ 1`, so `2 * (p - (j + 1)) + 1 ≥ 3 ≥ 2`!
      have hge2 : 2 ≤ 2 * (p - (j + 1)) + 1 := by omega
      rw [pow_succ]
      calc oddDoubleFact (p - (j + 1)) * (2 ^ j * 2)
          = (oddDoubleFact (p - (j + 1)) * 2) * 2 ^ j := by ring
        _ ≤ (oddDoubleFact (p - (j + 1)) * (2 * (p - (j + 1)) + 1)) * 2 ^ j :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hge2)
        _ = oddDoubleFact (p - j) * 2 ^ j := by rw [← hstep]
        _ ≤ 2 * oddDoubleFact p := hih

private lemma sharp_upper_bound (p : ℕ) (hp : 1 ≤ p) :
    4 ^ p * weightedSum p ≤ 2 * oddDoubleFact p * (2 * p + 1).factorial := by
  have hwid := weighted_identity (2 * p) (by omega)
  have hdiv : 2 * p / 2 = p := by omega
  rw [hdiv] at hwid
  rw [← hwid, weightedSum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hrat := oddDoubleFact_ratio_bound p k hkp
  have h4p : 4 ^ p = 2 ^ k * 2 ^ (2 * p - k) := by
    have h4 : (4 : ℕ) ^ p = 2 ^ (2 * p) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    rw [h4, ← pow_add, Nat.add_sub_of_le (by omega)]
  rw [h4p]
  calc 2 ^ k * 2 ^ (2 * p - k) * (c (2 * p) k * oddDoubleFact (p - k))
      = (oddDoubleFact (p - k) * 2 ^ k) * (c (2 * p) k * 2 ^ (2 * p - k)) := by ring
    _ ≤ (2 * oddDoubleFact p) * (c (2 * p) k * 2 ^ (2 * p - k)) :=
        Nat.mul_le_mul_right _ hrat

/-! ### Part 4: Lower bound and recovery of OP's benchmark upper bound -/

private lemma oddDoubleFact_le_two_pow_mul_fact (p : ℕ) (hp : 1 ≤ p) :
    2 * oddDoubleFact p ≤ 2 ^ p * p.factorial := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction r with
  | zero => simp [oddDoubleFact]
  | succ t ih =>
    have hih := ih (by omega)
    have hstep : oddDoubleFact (t + 1 + 1) = oddDoubleFact (t + 1) * (2 * (t + 1) + 1) := by
      unfold oddDoubleFact
      rw [Finset.prod_range_succ]
    rw [hstep, pow_succ, Nat.factorial_succ (t + 1)]
    have hle : 2 * (t + 1) + 1 ≤ 2 * (t + 1 + 1) := by omega
    calc 2 * (oddDoubleFact (t + 1) * (2 * (t + 1) + 1))
        = (2 * oddDoubleFact (t + 1)) * (2 * (t + 1) + 1) := by ring
      _ ≤ (2 ^ (t + 1) * (t + 1).factorial) * (2 * (t + 1 + 1)) :=
          Nat.mul_le_mul hih hle
      _ = 2 ^ (t + 1) * 2 * ((t + 1 + 1) * (t + 1).factorial) := by ring

private lemma lower_and_benchmark_bounds (p : ℕ) (hp : 1 ≤ p) :
    oddDoubleFact p ≤ weightedSum p ∧
    2 ^ p * weightedSum p ≤ p.factorial * (2 * p + 1).factorial := by
  refine ⟨?_, ?_⟩
  · -- `k = 0` term of `weightedSum p` is `c (2 * p) 0 * oddDoubleFact p = oddDoubleFact p`
    unfold weightedSum
    have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k => c (2 * p) k * oddDoubleFact (p - k))
      (fun _ _ => Nat.zero_le _) h0
    have hc0 : c (2 * p) 0 = 1 := by
      cases h2p : 2 * p with
      | zero => omega
      | succ m => rfl
    simpa [hc0] using hle
  · have hsharp := sharp_upper_bound p hp
    have hodd := oddDoubleFact_le_two_pow_mul_fact p hp
    have h4 : 4 ^ p = 2 ^ p * 2 ^ p := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow]
    have hmul : 2 ^ p * (2 ^ p * weightedSum p) ≤ 2 ^ p * (p.factorial * (2 * p + 1).factorial) := by
      calc 2 ^ p * (2 ^ p * weightedSum p)
          = 4 ^ p * weightedSum p := by rw [h4]; ring
        _ ≤ (2 * oddDoubleFact p) * (2 * p + 1).factorial := hsharp
        _ ≤ (2 ^ p * p.factorial) * (2 * p + 1).factorial := Nat.mul_le_mul_right _ hodd
        _ = 2 ^ p * (p.factorial * (2 * p + 1).factorial) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma main_proof :
    (∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n / 2 + 1), c n k * 2 ^ (n - k) = (n + 1).factorial) ∧
    (∀ m : ℕ, 2 ^ m * m.factorial * oddDoubleFact m = (2 * m).factorial) ∧
    (∀ p : ℕ, 1 ≤ p →
      4 ^ p * weightedSum p ≤ 2 * oddDoubleFact p * (2 * p + 1).factorial) ∧
    (∀ p : ℕ, 1 ≤ p →
      oddDoubleFact p ≤ weightedSum p ∧
      2 ^ p * weightedSum p ≤ p.factorial * (2 * p + 1).factorial) :=
  ⟨weighted_identity, oddDoubleFact_mul, sharp_upper_bound, lower_and_benchmark_bounds⟩

end OMA.P_mo_224351_c2

theorem OMA.solution : type_of% @OMA.S_mo_224351_c2.main :=
  OMA.P_mo_224351_c2.main_proof
