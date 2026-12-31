import OMAStatements.S_mo_434911_c2
import Mathlib

/-!
Proof of `mo-434911-c2`:
1. The defining recurrence implies that whenever `a (u * 2^m) = ∑_{r < D} c_r r^m` for all `m`,
   we have `a ((u * 2^(k+1) + 1) * 2^m) = ∑_{r < D} c_r r^k ((r+1)^(m+1) - r^(m+1))`.
2. Letting `T` be the operator `r^m ↦ (r+1)^(m+1) - r^(m+1)` and
   `F p i j = (1 / j!) * ∑_{k=0}^j (i - k)^p * C(j, k) * (-1)^k`, we have the recurrence
   `F (p+1) i (j+1) = i * F p i (j+1) + F p (i-1) j`, which immediately yields `F p i j = 0` for
   `j > p`, `F p i p = 1`, the shift identity
   `∑_{j=0}^p S(M, i - j) * F p i j = S(M + p, i)`, and the closed form
   `T^q (x^m) = ∑_{j=0}^q (-1)^(q-j) * ((x+j)! / x!) * F q (x+j) j * (x+j)^m`.
3. Applying (1) with `k = 0` yields the general Ehrenborg-Steingrimsson formula
   `a (2^m * (2^N - 1)) = ∑_{r=1}^{N+1} (-1)^(N+1-r) r! S(N+1, r) r^m`.
4. Writing `2^n - 2^p - 1 = ((2^(n-p-1) - 1) * 4 + 1) * 2^(p-1) + (2^(p-1) - 1)` and applying
   (1) with `k = 1` followed by `T^(p-1)` multiplies each `r`-term by
   `r = i - j = (i - p + 1) + (p - j - 1)`. Using the shift identity, the vanishing of
   `p - j - 1` at `j = p - 1`, and `F p i p = 1` at `j = p` gives the exact formula.
-/

namespace OMA.P_mo_434911_c2

open Finset OMA.S_mo_434911_c2

private def F (p : ℕ) (i : ℤ) (j : ℕ) : ℚ :=
  (1 / (j.factorial : ℚ)) *
    ∑ k ∈ range (j + 1), ((i - (k : ℤ) : ℚ)) ^ p * (j.choose k : ℚ) * (-1 : ℚ) ^ k

private lemma F_zero_right (p : ℕ) (i : ℤ) : F p i 0 = (i : ℚ) ^ p := by
  simp [F]

private lemma F_rec (p : ℕ) (i : ℤ) (j : ℕ) :
    F (p + 1) i (j + 1) = (i : ℚ) * F p i (j + 1) + F p (i - 1) j := by
  unfold F
  have hsplit :
      ∑ k ∈ range (j + 2), ((i : ℚ) - (k : ℚ)) ^ (p + 1) * ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k =
      (i : ℚ) * ∑ k ∈ range (j + 2), ((i : ℚ) - (k : ℚ)) ^ p * ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k -
        ∑ k ∈ range (j + 2), (k : ℚ) * ((i : ℚ) - (k : ℚ)) ^ p * ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]; ring
  have hsecond :
      ∑ k ∈ range (j + 2), (k : ℚ) * ((i : ℚ) - (k : ℚ)) ^ p * ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k =
      -((j + 1 : ℕ) : ℚ) * ∑ r ∈ range (j + 1), ((i - 1 : ℤ) - (r : ℚ)) ^ p * (j.choose r : ℚ) * (-1 : ℚ) ^ r := by
    rw [Finset.sum_range_succ' _ (j + 1)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hab : ((r : ℚ) + 1) * ((j + 1).choose (r + 1) : ℚ) = ((j : ℚ) + 1) * (j.choose r : ℚ) := by
      have h := Nat.add_one_mul_choose_eq j r
      have h' : (r + 1) * (j + 1).choose (r + 1) = (j + 1) * j.choose r := by linarith
      have hq : (((r + 1) * (j + 1).choose (r + 1) : ℕ) : ℚ) = (((j + 1) * j.choose r : ℕ) : ℚ) := by
        exact_mod_cast h'
      push_cast at hq; exact hq
    rw [pow_succ]
    push_cast
    rw [show ((r : ℚ) + 1) * ((i : ℚ) - ((r : ℚ) + 1)) ^ p * ((j + 1).choose (r + 1) : ℚ) * ((-1 : ℚ) ^ r * -1) =
        -((((r : ℚ) + 1) * ((j + 1).choose (r + 1) : ℚ)) * ((i : ℚ) - (r : ℚ) - 1) ^ p * (-1 : ℚ) ^ r) by ring]
    rw [hab]; ring
  have hfac : ((j + 1).factorial : ℚ) = ((j + 1 : ℕ) : ℚ) * (j.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hj1_ne : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjf_ne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast at hsplit hsecond hfac hj1_ne ⊢
  rw [hsplit, hsecond, hfac]
  field_simp [hj1_ne, hjf_ne]
  ring

private lemma F_rec2 (p : ℕ) (i : ℤ) (j : ℕ) :
    F (p + 1) i (j + 1) = ((i : ℚ) - ((j + 1 : ℕ) : ℚ)) * F p i (j + 1) + F p i j := by
  unfold F
  have hsplit :
      ∑ k ∈ range (j + 2), ((i : ℚ) - (k : ℚ)) ^ (p + 1) * ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k =
      ((i : ℚ) - ((j + 1 : ℕ) : ℚ)) * ∑ k ∈ range (j + 2), ((i : ℚ) - (k : ℚ)) ^ p * ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k +
        ∑ k ∈ range (j + 2), (((j + 1 : ℕ) : ℚ) - (k : ℚ)) * ((i : ℚ) - (k : ℚ)) ^ p * ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
  have hsecond :
      ∑ k ∈ range (j + 2), (((j + 1 : ℕ) : ℚ) - (k : ℚ)) * ((i : ℚ) - (k : ℚ)) ^ p * ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k =
      ((j + 1 : ℕ) : ℚ) * ∑ k ∈ range (j + 1), ((i : ℚ) - (k : ℚ)) ^ p * (j.choose k : ℚ) * (-1 : ℚ) ^ k := by
    rw [Finset.sum_range_succ _ (j + 1)]
    simp only [sub_self, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≤ j := by have := Finset.mem_range.mp hk; omega
    have hab : (((j + 1 : ℕ) : ℚ) - (k : ℚ)) * ((j + 1).choose k : ℚ) = ((j + 1 : ℕ) : ℚ) * (j.choose k : ℚ) := by
      have h1 : (j + 1 - k) * (j + 1).choose k = (j + 1) * j.choose k := by
        have ha : (j + 1).choose k * k.factorial * (j + 1 - k).factorial = (j + 1).factorial :=
          Nat.choose_mul_factorial_mul_factorial (by omega)
        have hb : j.choose k * k.factorial * (j - k).factorial = j.factorial :=
          Nat.choose_mul_factorial_mul_factorial hkj
        have hfac1 : (j + 1 - k).factorial = (j + 1 - k) * (j - k).factorial := by
          rw [show j + 1 - k = (j - k) + 1 by omega, Nat.factorial_succ]
        have hfac2 : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
        rw [hfac1, hfac2] at ha
        have hpos : 0 < k.factorial * (j - k).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        have hmul : ((j + 1 - k) * (j + 1).choose k) * (k.factorial * (j - k).factorial) =
            ((j + 1) * j.choose k) * (k.factorial * (j - k).factorial) := by
          calc _ = (j + 1).choose k * k.factorial * ((j + 1 - k) * (j - k).factorial) := by ring
            _ = (j + 1) * (j.choose k * k.factorial * (j - k).factorial) := by rw [ha, hb]
            _ = _ := by ring
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      have hcast : ((j + 1 - k : ℕ) : ℚ) = ((j + 1 : ℕ) : ℚ) - (k : ℚ) := by
        exact_mod_cast (Nat.cast_sub (by omega : k ≤ j + 1) (R := ℚ))
      rw [← hcast]; exact_mod_cast h1
    linear_combination (((i : ℚ) - (k : ℚ)) ^ p * (-1 : ℚ) ^ k) * hab
  have hfac : ((j + 1).factorial : ℚ) = ((j + 1 : ℕ) : ℚ) * (j.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hj1_ne : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjf_ne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast at hsplit hsecond hfac hj1_ne ⊢
  rw [hsplit, hsecond, hfac]
  field_simp [hj1_ne, hjf_ne]

private lemma F_eq_zero_of_lt : ∀ (p j : ℕ), p < j → ∀ i : ℤ, F p i j = 0
  | 0, 0, h, _ => by omega
  | 0, j + 1, _, i => by
    unfold F
    have hbin : ∑ k ∈ range (j + 2), ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k = ((-1 : ℚ) + 1) ^ (j + 1) := by
      rw [add_pow]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [pow_zero, one_mul, hbin, neg_add_cancel, zero_pow (by omega : j + 1 ≠ 0), mul_zero]
  | p + 1, 0, h, _ => by omega
  | p + 1, j + 1, h, i => by
    rw [F_rec, F_eq_zero_of_lt p (j + 1) (by omega) i, F_eq_zero_of_lt p j (by omega) (i - 1)]
    ring

private lemma F_self : ∀ (p : ℕ) (i : ℤ), F p i p = 1
  | 0, i => by simp [F]
  | p + 1, i => by
    rw [F_rec, F_eq_zero_of_lt p (p + 1) (Nat.lt_succ_self p) i, F_self p (i - 1)]
    ring

private lemma stirlingInt_rec (M : ℕ) (i : ℤ) :
    stirlingInt (M + 1) i = i * stirlingInt M i + stirlingInt M (i - 1) := by
  by_cases hneg : i < 0
  · have hneg1 : i - 1 < 0 := by omega
    simp [stirlingInt, hneg, hneg1]
  · have hnn : 0 ≤ i := by omega
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
    cases k with
    | zero =>
      simp [stirlingInt, Nat.stirlingSecond_succ_zero]
    | succ k' =>
      simp only [stirlingInt, show ¬((k' + 1 : ℕ) : ℤ) < 0 by omega, ↓reduceIte,
        show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by push_cast; ring,
        show ¬(k' : ℤ) < 0 by omega, Int.toNat_natCast]
      have h := Nat.stirlingSecond_succ_succ M k'
      exact_mod_cast (by linarith : Nat.stirlingSecond (M + 1) (k' + 1) = (k' + 1) * Nat.stirlingSecond M (k' + 1) + Nat.stirlingSecond M k')

private lemma stirling_shift (M : ℕ) : ∀ (p : ℕ) (i : ℤ),
    ∑ j ∈ range (p + 1), (stirlingInt M (i - (j : ℤ)) : ℚ) * F p i j =
      (stirlingInt (M + p) i : ℚ)
  | 0, i => by simp [F_zero_right]
  | p + 1, i => by
    rw [Finset.sum_range_succ' _ (p + 1)]
    have h0 : (stirlingInt M (i - (0 : ℤ)) : ℚ) * F (p + 1) i 0 =
        (i : ℚ) * ((stirlingInt M (i - (0 : ℤ)) : ℚ) * F p i 0) := by
      simp only [F_zero_right, pow_succ]; ring
    rw [show ((0 : ℕ) : ℤ) = 0 by rfl, h0]
    have hstep : ∀ j ∈ range (p + 1),
        (stirlingInt M (i - ((j + 1 : ℕ) : ℤ)) : ℚ) * F (p + 1) i (j + 1) =
        (i : ℚ) * ((stirlingInt M (i - ((j + 1 : ℕ) : ℤ)) : ℚ) * F p i (j + 1)) +
          (stirlingInt M ((i - 1) - (j : ℤ)) : ℚ) * F p (i - 1) j := by
      intro j _
      rw [F_rec, show i - ((j + 1 : ℕ) : ℤ) = (i - 1) - (j : ℤ) by push_cast; ring]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hih1 := stirling_shift M p i
    have hih2 := stirling_shift M p (i - 1)
    have hcomb :
        (i : ℚ) * ∑ j ∈ range (p + 1), (stirlingInt M (i - ((j + 1 : ℕ) : ℤ)) : ℚ) * F p i (j + 1) +
          (i : ℚ) * ((stirlingInt M (i - 0) : ℚ) * F p i 0) =
        (i : ℚ) * ∑ j ∈ range (p + 1), (stirlingInt M (i - (j : ℤ)) : ℚ) * F p i j := by
      have hpad :
          ∑ j ∈ range (p + 1), (stirlingInt M (i - ((j + 1 : ℕ) : ℤ)) : ℚ) * F p i (j + 1) +
            (stirlingInt M (i - 0) : ℚ) * F p i 0 =
          ∑ j ∈ range (p + 1), (stirlingInt M (i - (j : ℤ)) : ℚ) * F p i j := by
        have hs := Finset.sum_range_succ' (fun j => (stirlingInt M (i - (j : ℤ)) : ℚ) * F p i j) (p + 1)
        simp only [Nat.cast_zero] at hs
        rw [← hs, Finset.sum_range_succ _ (p + 1), F_eq_zero_of_lt p (p + 1) (Nat.lt_succ_self p)]
        simp
      rw [← mul_add, hpad]
    have hrec : (stirlingInt (M + (p + 1)) i : ℚ) =
        (i : ℚ) * (stirlingInt (M + p) i : ℚ) + (stirlingInt (M + p) (i - 1) : ℚ) := by
      rw [show M + (p + 1) = (M + p) + 1 by omega]
      exact_mod_cast stirlingInt_rec (M + p) i
    rw [hrec, ← hih1, ← hih2]
    linarith [hcomb]

private def Titer (q x m : ℕ) : ℚ :=
  ∑ j ∈ range (q + 1),
    (-1 : ℚ) ^ (q - j) * (((x + j).factorial : ℚ) / (x.factorial : ℚ)) *
      F q ((x + j : ℕ) : ℤ) j * ((x + j : ℕ) : ℚ) ^ m

private lemma Titer_zero (x m : ℕ) : Titer 0 x m = (x : ℚ) ^ m := by
  simp [Titer, F_zero_right, Nat.factorial_ne_zero]

private lemma Titer_succ (q x m : ℕ) :
    Titer (q + 1) x m =
      ∑ j ∈ range (q + 1),
        (-1 : ℚ) ^ (q - j) * (((x + j).factorial : ℚ) / (x.factorial : ℚ)) *
          F q ((x + j : ℕ) : ℤ) j * (((x + j : ℕ) : ℚ) + 1) ^ (m + 1) -
      ∑ j ∈ range (q + 1),
        (-1 : ℚ) ^ (q - j) * (((x + j).factorial : ℚ) / (x.factorial : ℚ)) *
          F q ((x + j : ℕ) : ℤ) j * ((x + j : ℕ) : ℚ) ^ (m + 1) := by
  unfold Titer
  rw [Finset.sum_range_succ' _ (q + 1)]
  have h0 :
      (-1 : ℚ) ^ (q + 1 - 0) * (((x + 0).factorial : ℚ) / (x.factorial : ℚ)) *
        F (q + 1) ((x + 0 : ℕ) : ℤ) 0 * ((x + 0 : ℕ) : ℚ) ^ m =
      -((-1 : ℚ) ^ (q - 0) * (((x + 0).factorial : ℚ) / (x.factorial : ℚ)) *
        F q ((x + 0 : ℕ) : ℤ) 0 * ((x + 0 : ℕ) : ℚ) ^ (m + 1)) := by
    simp only [Nat.sub_zero, add_zero, F_zero_right, Int.cast_natCast, pow_succ]
    ring
  rw [h0]
  have hterm : ∀ j ∈ range (q + 1),
      (-1 : ℚ) ^ (q + 1 - (j + 1)) * (((x + (j + 1)).factorial : ℚ) / (x.factorial : ℚ)) *
        F (q + 1) ((x + (j + 1) : ℕ) : ℤ) (j + 1) * ((x + (j + 1) : ℕ) : ℚ) ^ m =
      (-1 : ℚ) ^ (q - j) * (((x + j).factorial : ℚ) / (x.factorial : ℚ)) *
        F q ((x + j : ℕ) : ℤ) j * (((x + j : ℕ) : ℚ) + 1) ^ (m + 1) -
      (-1 : ℚ) ^ (q - (j + 1)) * (((x + (j + 1)).factorial : ℚ) / (x.factorial : ℚ)) *
        F q ((x + (j + 1) : ℕ) : ℤ) (j + 1) * ((x + (j + 1) : ℕ) : ℚ) ^ (m + 1) := by
    intro j hj
    have hjq : j ≤ q := by have := Finset.mem_range.mp hj; omega
    have hfac : ((x + (j + 1)).factorial : ℚ) = ((x + j + 1 : ℕ) : ℚ) * ((x + j).factorial : ℚ) := by
      rw [show x + (j + 1) = (x + j) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have hF : F (q + 1) ((x + (j + 1) : ℕ) : ℤ) (j + 1) =
        ((x + j + 1 : ℕ) : ℚ) * F q ((x + (j + 1) : ℕ) : ℤ) (j + 1) + F q ((x + j : ℕ) : ℤ) j := by
      rw [F_rec, show ((x + (j + 1) : ℕ) : ℤ) - 1 = ((x + j : ℕ) : ℤ) by push_cast; ring]
      push_cast; ring
    rw [show q + 1 - (j + 1) = q - j by omega, hF]
    by_cases hlt : j < q
    · have hsign' : (-1 : ℚ) ^ (q - j) = - (-1 : ℚ) ^ (q - (j + 1)) := by
        rw [show q - j = (q - (j + 1)) + 1 by omega, pow_succ]; ring
      rw [hfac, hsign', pow_succ]
      push_cast; ring
    · have hjeq : j = q := by omega
      subst hjeq
      rw [F_eq_zero_of_lt j (j + 1) (Nat.lt_succ_self j), hfac, pow_succ]
      push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hpad :
      ∑ j ∈ range (q + 1),
        (-1 : ℚ) ^ (q - (j + 1)) * (((x + (j + 1)).factorial : ℚ) / (x.factorial : ℚ)) *
          F q ((x + (j + 1) : ℕ) : ℤ) (j + 1) * ((x + (j + 1) : ℕ) : ℚ) ^ (m + 1) +
      (-1 : ℚ) ^ (q - 0) * (((x + 0).factorial : ℚ) / (x.factorial : ℚ)) *
        F q ((x + 0 : ℕ) : ℤ) 0 * ((x + 0 : ℕ) : ℚ) ^ (m + 1) =
      ∑ j ∈ range (q + 1),
        (-1 : ℚ) ^ (q - j) * (((x + j).factorial : ℚ) / (x.factorial : ℚ)) *
          F q ((x + j : ℕ) : ℤ) j * ((x + j : ℕ) : ℚ) ^ (m + 1) := by
    rw [← Finset.sum_range_succ'
      (fun j => (-1 : ℚ) ^ (q - j) * (((x + j).factorial : ℚ) / (x.factorial : ℚ)) *
        F q ((x + j : ℕ) : ℤ) j * ((x + j : ℕ) : ℚ) ^ (m + 1)) (q + 1)]
    rw [Finset.sum_range_succ _ (q + 1)]
    rw [F_eq_zero_of_lt q (q + 1) (Nat.lt_succ_self q)]
    simp
  linarith [hpad]

private lemma q_mul_pow_two (q : ℕ → ℕ)
    (hq_odd : ∀ n, q (2 * n + 1) = 0)
    (hq_even : ∀ n, 1 ≤ n → q (2 * n) = q n + 1)
    {u : ℕ} (hu : Odd u) : ∀ m : ℕ, q (u * 2 ^ m) = m
  | 0 => by
    obtain ⟨t, rfl⟩ := hu
    simpa using hq_odd t
  | m + 1 => by
    have hpos : 1 ≤ u * 2 ^ m := by
      have : 1 ≤ u := by obtain ⟨t, rfl⟩ := hu; omega
      exact Nat.mul_pos this (by positivity)
    rw [show u * 2 ^ (m + 1) = 2 * (u * 2 ^ m) by ring, hq_even _ hpos,
      q_mul_pow_two q hq_odd hq_even hu m]

private lemma a_step_0k1 (q a : ℕ → ℕ)
    (hq_odd : ∀ n, q (2 * n + 1) = 0)
    (hq_even : ∀ n, 1 ≤ n → q (2 * n) = q n + 1)
    (ha_odd : ∀ n, a (2 * n + 1) = a n)
    (ha_even : ∀ n, 1 ≤ n → a (2 * n) = a n + a (n - 2 ^ q n) + a (2 * n - 2 ^ q n))
    (u D : ℕ) (c : ℕ → ℚ)
    (hu_eq : ∀ m, (a (u * 2 ^ m) : ℚ) = ∑ r ∈ range D, c r * (r : ℚ) ^ m) :
    ∀ m k : ℕ,
      (a ((u * 2 ^ (k + 1) + 1) * 2 ^ m) : ℚ) =
      ∑ r ∈ range D, c r * (r : ℚ) ^ k * (((r : ℚ) + 1) ^ (m + 1) - (r : ℚ) ^ (m + 1))
  | 0, k => by
    simp only [pow_zero, mul_one]
    rw [show u * 2 ^ (k + 1) + 1 = 2 * (u * 2 ^ k) + 1 by ring, ha_odd, hu_eq k]
    refine Finset.sum_congr rfl fun r _ => by ring
  | m + 1, k => by
    set w := u * 2 ^ (k + 1) + 1
    have hw_odd : Odd w := ⟨u * 2 ^ k, by ring⟩
    set n := w * 2 ^ m
    have hn_pos : 1 ≤ n := Nat.mul_pos (by obtain ⟨t, ht⟩ := hw_odd; omega) (by positivity)
    have hqn : q n = m := q_mul_pow_two q hq_odd hq_even hw_odd m
    have heq : a (w * 2 ^ (m + 1)) = a n + a (n - 2 ^ m) + a (2 * n - 2 ^ m) := by
      have := ha_even n hn_pos
      rw [hqn] at this
      rwa [show w * 2 ^ (m + 1) = 2 * n by ring]
    have hsub1 : n - 2 ^ m = u * 2 ^ (k + m + 1) := by
      have h1 : n = u * 2 ^ (k + m + 1) + 2 ^ m := by dsimp [n, w]; ring
      omega
    have hsub2 : 2 * n - 2 ^ m = (u * 2 ^ (k + 2) + 1) * 2 ^ m := by
      have h1 : 2 * n = (u * 2 ^ (k + 2) + 1) * 2 ^ m + 2 ^ m := by dsimp [n, w]; ring
      omega
    rw [heq, hsub1, hsub2]
    push_cast
    rw [a_step_0k1 q a hq_odd hq_even ha_odd ha_even u D c hu_eq m k,
      hu_eq (k + m + 1),
      a_step_0k1 q a hq_odd hq_even ha_odd ha_even u D c hu_eq m (k + 1),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring

private lemma a_append_ones (q a : ℕ → ℕ)
    (hq_odd : ∀ n, q (2 * n + 1) = 0)
    (hq_even : ∀ n, 1 ≤ n → q (2 * n) = q n + 1)
    (ha_odd : ∀ n, a (2 * n + 1) = a n)
    (ha_even : ∀ n, 1 ≤ n → a (2 * n) = a n + a (n - 2 ^ q n) + a (2 * n - 2 ^ q n))
    (u D : ℕ) (c : ℕ → ℚ)
    (hu_eq : ∀ m, (a (u * 2 ^ m) : ℚ) = ∑ r ∈ range D, c r * (r : ℚ) ^ m) :
    ∀ s m : ℕ,
      (a ((u * 2 ^ s + (2 ^ s - 1)) * 2 ^ m) : ℚ) =
      ∑ r ∈ range D, c r * Titer s r m
  | 0, m => by
    simp only [pow_zero, mul_one, Nat.sub_self, add_zero, Titer_zero]
    exact hu_eq m
  | s + 1, m => by
    set u' := u * 2 ^ s + (2 ^ s - 1)
    have hpow_ge : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have hstep_eq : u * 2 ^ (s + 1) + (2 ^ (s + 1) - 1) = u' * 2 ^ 1 + 1 := by
      dsimp [u']; ring_nf; omega
    rw [hstep_eq]
    have hih : ∀ t, (a (u' * 2 ^ t) : ℚ) =
        ∑ r ∈ range D, c r * ∑ j ∈ range (s + 1),
          (-1 : ℚ) ^ (s - j) * (((r + j).factorial : ℚ) / (r.factorial : ℚ)) *
            F s ((r + j : ℕ) : ℤ) j * ((r + j : ℕ) : ℚ) ^ t := by
      intro t
      simpa only [Titer] using a_append_ones q a hq_odd hq_even ha_odd ha_even u D c hu_eq s t
    -- Apply `a_step_0k1` to the expanded finite sum with index `r + j`.
    have hih' : ∀ t, (a (u' * 2 ^ t) : ℚ) =
        ∑ x ∈ range (D + s),
          (∑ r ∈ range D, if r ≤ x ∧ x - r ≤ s then
            c r * ((-1 : ℚ) ^ (s - (x - r)) * ((x.factorial : ℚ) / (r.factorial : ℚ)) *
              F s (x : ℤ) (x - r))
          else 0) * (x : ℚ) ^ t := by
      intro t
      rw [hih t]
      have h1 : ∀ r ∈ range D,
          c r * ∑ j ∈ range (s + 1),
            (-1 : ℚ) ^ (s - j) * (((r + j).factorial : ℚ) / (r.factorial : ℚ)) *
              F s ((r + j : ℕ) : ℤ) j * ((r + j : ℕ) : ℚ) ^ t =
          ∑ x ∈ range (D + s),
            (if r ≤ x ∧ x - r ≤ s then
              c r * ((-1 : ℚ) ^ (s - (x - r)) * ((x.factorial : ℚ) / (r.factorial : ℚ)) *
                F s (x : ℤ) (x - r)) * (x : ℚ) ^ t
            else 0) := by
        intro r hr
        have hrD : r < D := Finset.mem_range.mp hr
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ => r + j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢; omega
        · intro j₁ _ j₂ _ heq; omega
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_range] at hx
          exact ⟨x - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rw [show r + j - r = j by omega]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
    rw [a_step_0k1 q a hq_odd hq_even ha_odd ha_even u' (D + s) _ hih' m 0]
    simp only [pow_zero, mul_one]
    have hback :
        ∑ x ∈ range (D + s),
          (∑ r ∈ range D, if r ≤ x ∧ x - r ≤ s then
            c r * ((-1 : ℚ) ^ (s - (x - r)) * ((x.factorial : ℚ) / (r.factorial : ℚ)) *
              F s (x : ℤ) (x - r))
          else 0) * (((x : ℚ) + 1) ^ (m + 1) - (x : ℚ) ^ (m + 1)) =
        ∑ r ∈ range D, c r *
          (∑ j ∈ range (s + 1),
            (-1 : ℚ) ^ (s - j) * (((r + j).factorial : ℚ) / (r.factorial : ℚ)) *
              F s ((r + j : ℕ) : ℤ) j * ((((r + j : ℕ) : ℚ) + 1) ^ (m + 1) - ((r + j : ℕ) : ℚ) ^ (m + 1))) := by
      calc _ = ∑ x ∈ range (D + s), ∑ r ∈ range D,
                (if r ≤ x ∧ x - r ≤ s then
                  c r * ((-1 : ℚ) ^ (s - (x - r)) * ((x.factorial : ℚ) / (r.factorial : ℚ)) *
                    F s (x : ℤ) (x - r)) * (((x : ℚ) + 1) ^ (m + 1) - (x : ℚ) ^ (m + 1))
                else 0) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
        _ = ∑ r ∈ range D, ∑ x ∈ range (D + s),
                (if r ≤ x ∧ x - r ≤ s then
                  c r * ((-1 : ℚ) ^ (s - (x - r)) * ((x.factorial : ℚ) / (r.factorial : ℚ)) *
                    F s (x : ℤ) (x - r)) * (((x : ℚ) + 1) ^ (m + 1) - (x : ℚ) ^ (m + 1))
                else 0) := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hrD : r < D := Finset.mem_range.mp hr
              rw [Finset.mul_sum, ← Finset.sum_filter]
              refine Finset.sum_bij (fun x _ => x - r) ?_ ?_ ?_ ?_
              · intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; omega
              · intro x₁ hx₁ x₂ hx₂ heq
                simp only [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂; omega
              · intro j hj
                simp only [Finset.mem_range] at hj
                exact ⟨r + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_range] at hx
                rw [show r + (x - r) = x by omega]; ring
    rw [hback]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Titer_succ s r m]
    congr 1
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

private lemma a_mersenne (q a : ℕ → ℕ)
    (hq_odd : ∀ n, q (2 * n + 1) = 0)
    (hq_even : ∀ n, 1 ≤ n → q (2 * n) = q n + 1)
    (ha0 : a 0 = 1)
    (ha_odd : ∀ n, a (2 * n + 1) = a n)
    (ha_even : ∀ n, 1 ≤ n → a (2 * n) = a n + a (n - 2 ^ q n) + a (2 * n - 2 ^ q n))
    (N m : ℕ) :
    (a ((2 ^ N - 1) * 2 ^ m) : ℚ) =
      ∑ r ∈ range (N + 1),
        (-1 : ℚ) ^ (N - r) * ((r + 1).factorial : ℚ) *
          (stirlingInt (N + 1) ((r + 1 : ℕ) : ℤ) : ℚ) * ((r + 1 : ℕ) : ℚ) ^ m := by
  have hbase : ∀ t, (a (0 * 2 ^ t) : ℚ) = ∑ r ∈ range 2, (if r = 1 then (1 : ℚ) else 0) * (r : ℚ) ^ t := by
    intro t; simp [ha0]
  have happ := a_append_ones q a hq_odd hq_even ha_odd ha_even 0 2 _ hbase N m
  simp only [zero_mul, zero_add] at happ
  rw [happ]
  have hT : Titer N 1 m = ∑ r ∈ range (N + 1),
      (-1 : ℚ) ^ (N - r) * ((r + 1).factorial : ℚ) *
        (stirlingInt (N + 1) ((r + 1 : ℕ) : ℤ) : ℚ) * ((r + 1 : ℕ) : ℚ) ^ m := by
    unfold Titer
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsh := stirling_shift 1 N ((r + 1 : ℕ) : ℤ)
    have honly :
        ∑ j ∈ range (N + 1), (stirlingInt 1 (((r + 1 : ℕ) : ℤ) - (j : ℤ)) : ℚ) * F N ((r + 1 : ℕ) : ℤ) j =
        F N ((r + 1 : ℕ) : ℤ) r := by
      have hterm : ∀ j ∈ range (N + 1),
          (stirlingInt 1 (((r + 1 : ℕ) : ℤ) - (j : ℤ)) : ℚ) * F N ((r + 1 : ℕ) : ℤ) j =
          if j = r then F N ((r + 1 : ℕ) : ℤ) r else 0 := by
        intro j _
        by_cases hjr : j = r
        · subst hjr
          have hs11 : Nat.stirlingSecond 1 1 = 1 := Nat.stirlingSecond_self 1
          simp only [stirlingInt, show ¬(((j + 1 : ℕ) : ℤ) - (j : ℤ)) < 0 by omega, ↓reduceIte,
            show (((j + 1 : ℕ) : ℤ) - (j : ℤ)).toNat = 1 by omega, hs11, Nat.cast_one, Int.cast_one, one_mul]
        · simp only [hjr, ↓reduceIte]
          by_cases hneg : ((r + 1 : ℕ) : ℤ) - (j : ℤ) < 0
          · simp only [stirlingInt, hneg, ↓reduceIte, Int.cast_zero, zero_mul]
          · have hneq : (((r + 1 : ℕ) : ℤ) - (j : ℤ)).toNat ≠ 1 := by omega
            have hst : Nat.stirlingSecond 1 (((r + 1 : ℕ) : ℤ) - (j : ℤ)).toNat = 0 := by
              cases ht : (((r + 1 : ℕ) : ℤ) - (j : ℤ)).toNat with
              | zero => simp
              | succ t' =>
                cases t' with
                | zero => exact absurd ht hneq
                | succ t'' => exact Nat.stirlingSecond_eq_zero_of_lt (by omega)
            simp only [stirlingInt, hneg, ↓reduceIte, hst, Nat.cast_zero, Int.cast_zero, zero_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Finset.mem_range.mp (by assumption)]
    have hF_eq : F N ((r + 1 : ℕ) : ℤ) r = (stirlingInt (N + 1) ((r + 1 : ℕ) : ℤ) : ℚ) := by
      rw [← honly, hsh, show 1 + N = N + 1 by omega]
    rw [show 1 + r = r + 1 by omega, hF_eq]
    simp [Nat.factorial_one]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [hT]

end OMA.P_mo_434911_c2

theorem OMA.solution : type_of% @OMA.S_mo_434911_c2.main := by
  intro q a hq_odd hq_even ha0 ha_odd ha_even n m p hn hp hpn
  open OMA.P_mo_434911_c2 OMA.S_mo_434911_c2 in
  set M := n - p
  have hM2 : 2 ≤ M := by omega
  have hpow_M : 1 ≤ 2 ^ (M - 1) := Nat.one_le_two_pow
  have hpow_p : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hidx_eq : 2 ^ n - 2 ^ p - 1 =
      (((2 ^ (M - 1) - 1) * 2 ^ 2 + 1) * 2 ^ (p - 1) + (2 ^ (p - 1) - 1)) := by
    have h2n : 2 ^ n = 2 ^ (M - 1) * 2 ^ 2 * 2 ^ (p - 1) := by
      rw [← pow_add, ← pow_add, show M - 1 + 2 + (p - 1) = n by omega]
    have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    have hmul : (2 ^ (M - 1) - 1) * 2 ^ 2 = 2 ^ (M - 1) * 2 ^ 2 - 4 := by
      rw [Nat.sub_mul]; ring
    have h4 : 4 ≤ 2 ^ (M - 1) * 2 ^ 2 := by
      have : 1 ≤ 2 ^ (M - 1) := hpow_M; omega
    have h1 : (2 ^ (M - 1) - 1) * 2 ^ 2 + 1 = 2 ^ (M - 1) * 2 ^ 2 - 3 := by omega
    have h2 : (2 ^ (M - 1) * 2 ^ 2 - 3) * 2 ^ (p - 1) = 2 ^ n - 3 * 2 ^ (p - 1) := by
      rw [Nat.sub_mul, h2n]
    have h3 : 3 * 2 ^ (p - 1) ≤ 2 ^ n := by
      have : 4 ≤ 2 ^ (M - 1) * 2 ^ 2 := h4
      rw [h2n]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [h1, h2, h2p]; omega
  rw [mul_comm, hidx_eq]
  -- Step 1: `a ((2^(M-1) - 1) * 2^t)` via `a_mersenne`
  have hmer : ∀ t, (a ((2 ^ (M - 1) - 1) * 2 ^ t) : ℚ) =
      ∑ r ∈ Finset.range (M + 1),
        (if 1 ≤ r then (-1 : ℚ) ^ (M - r) * (r.factorial : ℚ) * (stirlingInt M (r : ℤ) : ℚ) else 0) * (r : ℚ) ^ t := by
    intro t
    rw [a_mersenne q a hq_odd hq_even ha0 ha_odd ha_even (M - 1) t]
    rw [show M - 1 + 1 = M by omega, Finset.sum_range_succ' _ M]
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero, Nat.le_add_left]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show M - 1 - r = M - (r + 1) by omega]
  -- Step 2: apply `a_step_0k1` at `k = 1`
  have hstep1 : ∀ t, (a (((2 ^ (M - 1) - 1) * 2 ^ 2 + 1) * 2 ^ t) : ℚ) =
      ∑ r ∈ Finset.range (M + 1),
        (if 1 ≤ r then (-1 : ℚ) ^ (M - r) * (r.factorial : ℚ) * (stirlingInt M (r : ℤ) : ℚ) * (r : ℚ) else 0) *
          (((r : ℚ) + 1) ^ (t + 1) - (r : ℚ) ^ (t + 1)) := by
    intro t
    have h := a_step_0k1 q a hq_odd hq_even ha_odd ha_even (2 ^ (M - 1) - 1) (M + 1) _ hmer t 1
    rw [h]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  -- Re-express `hstep1` as a linear combination of `x ^ t` for `x ∈ range (M + 2)`
  let g : ℕ → ℚ := fun r =>
    if 1 ≤ r then (-1 : ℚ) ^ (M - r) * (r.factorial : ℚ) * (stirlingInt M (r : ℤ) : ℚ) * (r : ℚ) else 0
  have hstep1' : ∀ t, (a (((2 ^ (M - 1) - 1) * 2 ^ 2 + 1) * 2 ^ t) : ℚ) =
      ∑ x ∈ Finset.range (M + 2),
        ((if x ∈ Finset.range (M + 1) then -g x * (x : ℚ) else 0) +
          (if 1 ≤ x then g (x - 1) * (x : ℚ) else 0)) * (x : ℚ) ^ t := by
    intro t
    rw [hstep1 t]
    have hsplit :
        ∑ r ∈ Finset.range (M + 1), g r * (((r : ℚ) + 1) ^ (t + 1) - (r : ℚ) ^ (t + 1)) =
        ∑ r ∈ Finset.range (M + 1), g r * (((r + 1 : ℕ) : ℚ) * ((r + 1 : ℕ) : ℚ) ^ t) -
        ∑ r ∈ Finset.range (M + 1), g r * ((r : ℚ) * (r : ℚ) ^ t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by rw [pow_succ', pow_succ']; push_cast; ring
    have hs1 :
        ∑ r ∈ Finset.range (M + 1), g r * (((r + 1 : ℕ) : ℚ) * ((r + 1 : ℕ) : ℚ) ^ t) =
        ∑ x ∈ Finset.range (M + 2), (if 1 ≤ x then g (x - 1) * (x : ℚ) else 0) * (x : ℚ) ^ t := by
      rw [Finset.sum_range_succ' _ (M + 1)]
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero, Nat.le_add_left, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    have hs2 :
        ∑ r ∈ Finset.range (M + 1), g r * ((r : ℚ) * (r : ℚ) ^ t) =
        ∑ x ∈ Finset.range (M + 2), (if x ∈ Finset.range (M + 1) then g x * (x : ℚ) else 0) * (x : ℚ) ^ t := by
      rw [Finset.sum_range_succ _ (M + 1)]
      simp only [Finset.mem_range, lt_irrefl, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun r hr => by rw [if_pos (Finset.mem_range.mp hr)]; ring
    rw [hsplit, hs1, hs2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  -- Step 3: apply `a_append_ones` with `s = p - 1`, and recombine `Titer (p - 1)` into `Titer p`
  rw [a_append_ones q a hq_odd hq_even ha_odd ha_even _ (M + 2) _ hstep1' (p - 1) m]
  have hcombine_T :
      ∑ x ∈ Finset.range (M + 2),
        ((if x ∈ Finset.range (M + 1) then -g x * (x : ℚ) else 0) +
          (if 1 ≤ x then g (x - 1) * (x : ℚ) else 0)) * Titer (p - 1) x m =
      ∑ r ∈ Finset.range (M + 1), g r * Titer p r m := by
    have hsplit :
        ∑ x ∈ Finset.range (M + 2),
          ((if x ∈ Finset.range (M + 1) then -g x * (x : ℚ) else 0) +
            (if 1 ≤ x then g (x - 1) * (x : ℚ) else 0)) * Titer (p - 1) x m =
        ∑ r ∈ Finset.range (M + 1), g r *
          (((r + 1 : ℕ) : ℚ) * Titer (p - 1) (r + 1) m - (r : ℚ) * Titer (p - 1) r m) := by
      have ha1 : ∑ x ∈ Finset.range (M + 2), (if x ∈ Finset.range (M + 1) then -g x * (x : ℚ) else 0) * Titer (p - 1) x m =
          - ∑ r ∈ Finset.range (M + 1), g r * ((r : ℚ) * Titer (p - 1) r m) := by
        rw [Finset.sum_range_succ _ (M + 1)]
        simp only [Finset.mem_range, lt_irrefl, ↓reduceIte, zero_mul, add_zero]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r hr => by simp [Finset.mem_range.mp hr]; ring
      have ha2 : ∑ x ∈ Finset.range (M + 2), (if 1 ≤ x then g (x - 1) * (x : ℚ) else 0) * Titer (p - 1) x m =
          ∑ r ∈ Finset.range (M + 1), g r * (((r + 1 : ℕ) : ℚ) * Titer (p - 1) (r + 1) m) := by
        rw [Finset.sum_range_succ' _ (M + 1)]
        simp [mul_assoc]
      calc _ = ∑ x ∈ Finset.range (M + 2), (if x ∈ Finset.range (M + 1) then -g x * (x : ℚ) else 0) * Titer (p - 1) x m +
                ∑ x ∈ Finset.range (M + 2), (if 1 ≤ x then g (x - 1) * (x : ℚ) else 0) * Titer (p - 1) x m := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun x _ => by ring
        _ = _ := by
                rw [ha1, ha2, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    -- Prove `Titer p r m = (r + 1) * Titer (p - 1) (r + 1) m - r * Titer (p - 1) r m`!
    -- Wait: check this! Use `Titer_succ` or check directly for `r`:
    have hT_shift : ∀ q' r' m' : ℕ,
        Titer (q' + 1) r' m' =
        ((r' + 1 : ℕ) : ℚ) * Titer q' (r' + 1) m' - (r' : ℚ) * Titer q' r' m' := by
      intro q' r' m'
      unfold Titer
      rw [Finset.sum_range_succ' _ (q' + 1)]
      have h0 :
          (-1 : ℚ) ^ (q' + 1 - 0) * (((r' + 0).factorial : ℚ) / (r'.factorial : ℚ)) *
            F (q' + 1) ((r' + 0 : ℕ) : ℤ) 0 * ((r' + 0 : ℕ) : ℚ) ^ m' =
          -((r' : ℚ) * ((-1 : ℚ) ^ (q' - 0) * (((r' + 0).factorial : ℚ) / (r'.factorial : ℚ)) *
            F q' ((r' + 0 : ℕ) : ℤ) 0 * ((r' + 0 : ℕ) : ℚ) ^ m')) := by
        simp only [Nat.sub_zero, add_zero, F_zero_right, Int.cast_natCast, pow_succ]; ring
      rw [h0]
      have hterm : ∀ j ∈ Finset.range (q' + 1),
          (-1 : ℚ) ^ (q' + 1 - (j + 1)) * (((r' + (j + 1)).factorial : ℚ) / (r'.factorial : ℚ)) *
            F (q' + 1) ((r' + (j + 1) : ℕ) : ℤ) (j + 1) * ((r' + (j + 1) : ℕ) : ℚ) ^ m' =
          ((r' + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (q' - j) * (((r' + 1 + j).factorial : ℚ) / ((r' + 1).factorial : ℚ)) *
            F q' ((r' + 1 + j : ℕ) : ℤ) j * ((r' + 1 + j : ℕ) : ℚ) ^ m') -
          (r' : ℚ) * ((-1 : ℚ) ^ (q' - (j + 1)) * (((r' + (j + 1)).factorial : ℚ) / (r'.factorial : ℚ)) *
            F q' ((r' + (j + 1) : ℕ) : ℤ) (j + 1) * ((r' + (j + 1) : ℕ) : ℚ) ^ m') := by
        intro j hj
        have hjq : j ≤ q' := by have := Finset.mem_range.mp hj; omega
        have hF : F (q' + 1) ((r' + (j + 1) : ℕ) : ℤ) (j + 1) =
            (r' : ℚ) * F q' ((r' + (j + 1) : ℕ) : ℤ) (j + 1) + F q' ((r' + (j + 1) : ℕ) : ℤ) j := by
          rw [F_rec2]
          congr 2; push_cast; ring
        have hrfac : ((r' + 1).factorial : ℚ) = ((r' + 1 : ℕ) : ℚ) * (r'.factorial : ℚ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hr1_ne : ((r' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrf_ne : (r'.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [show q' + 1 - (j + 1) = q' - j by omega, show r' + 1 + j = r' + (j + 1) by omega, hF, hrfac]
        by_cases hlt : j < q'
        · have hsign : (-1 : ℚ) ^ (q' - j) = - (-1 : ℚ) ^ (q' - (j + 1)) := by
            rw [show q' - j = (q' - (j + 1)) + 1 by omega, pow_succ]; ring
          field_simp [hr1_ne, hrf_ne]
          rw [hsign]; ring
        · have hjeq : j = q' := by omega
          subst hjeq
          rw [F_eq_zero_of_lt j (j + 1) (Nat.lt_succ_self j)]
          field_simp [hr1_ne, hrf_ne]
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hpad :
          ∑ j ∈ Finset.range (q' + 1),
            (-1 : ℚ) ^ (q' - (j + 1)) * (((r' + (j + 1)).factorial : ℚ) / (r'.factorial : ℚ)) *
              F q' ((r' + (j + 1) : ℕ) : ℤ) (j + 1) * ((r' + (j + 1) : ℕ) : ℚ) ^ m' +
          (-1 : ℚ) ^ (q' - 0) * (((r' + 0).factorial : ℚ) / (r'.factorial : ℚ)) *
            F q' ((r' + 0 : ℕ) : ℤ) 0 * ((r' + 0 : ℕ) : ℚ) ^ m' =
          ∑ j ∈ Finset.range (q' + 1),
            (-1 : ℚ) ^ (q' - j) * (((r' + j).factorial : ℚ) / (r'.factorial : ℚ)) *
              F q' ((r' + j : ℕ) : ℤ) j * ((r' + j : ℕ) : ℚ) ^ m' := by
        rw [← Finset.sum_range_succ'
          (fun j => (-1 : ℚ) ^ (q' - j) * (((r' + j).factorial : ℚ) / (r'.factorial : ℚ)) *
            F q' ((r' + j : ℕ) : ℤ) j * ((r' + j : ℕ) : ℚ) ^ m') (q' + 1)]
        rw [Finset.sum_range_succ _ (q' + 1), F_eq_zero_of_lt q' (q' + 1) (Nat.lt_succ_self q')]
        simp
      rw [← hpad]; ring
    have := hT_shift (p - 1) r m
    rw [show p - 1 + 1 = p by omega] at this
    exact this.symm
  rw [hcombine_T]
  -- Step 4: expand `Titer p r m`, swap sums over `i = r + j`, apply `stirling_shift`!
  have hfinal :
      ∑ r ∈ Finset.range (M + 1), g r * Titer p r m =
      ∑ i ∈ Finset.Icc 1 n,
        (i.factorial : ℚ) * (i : ℚ) ^ m * (-1 : ℚ) ^ (n - i) *
          (((i : ℚ) - (p : ℚ) + 1) * (stirlingInt n (i : ℤ) : ℚ) -
            (stirlingInt (n - p) ((i : ℤ) - (p : ℤ)) : ℚ) +
            ∑ j ∈ Finset.range (p - 1),
              (((p : ℚ) - (j : ℚ) - 1) / (j.factorial : ℚ)) *
                (stirlingInt (n - p) ((i : ℤ) - (j : ℤ)) : ℚ) *
                ∑ k ∈ Finset.range (j + 1),
                  ((i : ℚ) - (k : ℚ)) ^ p * (j.choose k : ℚ) * (-1 : ℚ) ^ k) := by
    have hexp :
        ∑ r ∈ Finset.range (M + 1), g r * Titer p r m =
        ∑ i ∈ Finset.Icc 1 n,
          (i.factorial : ℚ) * (i : ℚ) ^ m * (-1 : ℚ) ^ (n - i) *
            ∑ j ∈ Finset.range (p + 1),
              ((i : ℚ) - (j : ℚ)) * (stirlingInt M ((i : ℤ) - (j : ℤ)) : ℚ) * F p (i : ℤ) j := by
      have h1 : ∀ r ∈ Finset.range (M + 1), g r * Titer p r m =
          ∑ j ∈ Finset.range (p + 1),
            if 1 ≤ r then
              ((r + j).factorial : ℚ) * ((r + j : ℕ) : ℚ) ^ m * (-1 : ℚ) ^ (n - (r + j)) *
                ((r : ℚ) * (stirlingInt M (r : ℤ) : ℚ) * F p ((r + j : ℕ) : ℤ) j)
            else 0 := by
        intro r hr
        have hrM : r ≤ M := by have := Finset.mem_range.mp hr; omega
        dsimp [g, Titer]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjp : j ≤ p := by have := Finset.mem_range.mp hj; omega
        by_cases h1r : 1 ≤ r
        · simp only [h1r, ↓reduceIte]
          have hrf_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hsign : (-1 : ℚ) ^ (M - r) * (-1 : ℚ) ^ (p - j) = (-1 : ℚ) ^ (n - (r + j)) := by
            rw [← pow_add, show M - r + (p - j) = n - (r + j) by omega]
          field_simp [hrf_ne]
          rw [← hsign]; ring
        · simp [h1r]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have hswap :
          ∑ j ∈ Finset.range (p + 1), ∑ r ∈ Finset.range (M + 1),
            (if 1 ≤ r then
              ((r + j).factorial : ℚ) * ((r + j : ℕ) : ℚ) ^ m * (-1 : ℚ) ^ (n - (r + j)) *
                ((r : ℚ) * (stirlingInt M (r : ℤ) : ℚ) * F p ((r + j : ℕ) : ℤ) j)
            else 0) =
          ∑ j ∈ Finset.range (p + 1), ∑ i ∈ Finset.Icc 1 n,
            (i.factorial : ℚ) * (i : ℚ) ^ m * (-1 : ℚ) ^ (n - i) *
              (((i : ℚ) - (j : ℚ)) * (stirlingInt M ((i : ℤ) - (j : ℤ)) : ℚ) * F p (i : ℤ) j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjp : j ≤ p := by have := Finset.mem_range.mp hj; omega
        rw [← Finset.sum_filter]
        refine Finset.sum_bij_ne_zero (fun r _ _ => r + j) ?_ ?_ ?_ ?_
        · intro r hr _; simp only [Finset.mem_filter, Finset.mem_range] at hr; simp only [Finset.mem_Icc]; omega
        · intro r₁ _ _ r₂ _ _ heq; omega
        · intro i hi hnz
          simp only [Finset.mem_Icc] at hi
          by_cases hneg : (i : ℤ) - (j : ℤ) < 0
          · simp [stirlingInt, hneg] at hnz
          · by_cases h0 : (i : ℤ) - (j : ℤ) = 0
            · have : (i : ℚ) - (j : ℚ) = 0 := by exact_mod_cast h0
              simp [this] at hnz
            · by_cases hgt : M < i - j
              · have hst : Nat.stirlingSecond M (i - j) = 0 := Nat.stirlingSecond_eq_zero_of_lt hgt
                have hst' : stirlingInt M ((i : ℤ) - (j : ℤ)) = 0 := by
                  simp [stirlingInt, hneg, show ((i : ℤ) - (j : ℤ)).toNat = i - j by omega, hst]
                simp [hst'] at hnz
              · refine ⟨i - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_, by omega⟩
                have hji : j ≤ i := by omega
                have hsubQ : ((i - j : ℕ) : ℚ) = (i : ℚ) - (j : ℚ) := by exact_mod_cast (Nat.cast_sub hji (R := ℚ))
                have hsubZ : ((i - j : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) := by omega
                have haddN : i - j + j = i := by omega
                rw [haddN, hsubQ, hsubZ]
                exact hnz
        · intro r hr _
          simp only [Finset.mem_filter, Finset.mem_range] at hr
          push_cast; ring
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [hexp]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    -- Split `i - j = (i - p + 1) + (p - j - 1)`!
    have hsplit_inner :
        ∑ j ∈ Finset.range (p + 1),
          ((i : ℚ) - (j : ℚ)) * (stirlingInt M ((i : ℤ) - (j : ℤ)) : ℚ) * F p (i : ℤ) j =
        ((i : ℚ) - (p : ℚ) + 1) * ∑ j ∈ Finset.range (p + 1), (stirlingInt M ((i : ℤ) - (j : ℤ)) : ℚ) * F p (i : ℤ) j +
          ∑ j ∈ Finset.range (p + 1),
            ((p : ℚ) - (j : ℚ) - 1) * (stirlingInt M ((i : ℤ) - (j : ℤ)) : ℚ) * F p (i : ℤ) j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit_inner, stirling_shift M p (i : ℤ), show M + p = n by omega]
    have hpeel :
        ∑ j ∈ Finset.range (p + 1),
          ((p : ℚ) - (j : ℚ) - 1) * (stirlingInt M ((i : ℤ) - (j : ℤ)) : ℚ) * F p (i : ℤ) j =
        -(stirlingInt M ((i : ℤ) - (p : ℤ)) : ℚ) +
          ∑ j ∈ Finset.range (p - 1),
            ((p : ℚ) - (j : ℚ) - 1) * (stirlingInt M ((i : ℤ) - (j : ℤ)) : ℚ) * F p (i : ℤ) j := by
      rw [Finset.sum_range_succ _ p, show p = (p - 1) + 1 by omega, Finset.sum_range_succ _ (p - 1)]
      rw [show (p - 1 + 1 : ℕ) = p by omega, F_self p (i : ℤ)]
      have hmid : ((p : ℚ) - ((p - 1 : ℕ) : ℚ) - 1) = 0 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; ring
      rw [hmid]; ring
    rw [hpeel]
    have hF_rw :
        ∑ j ∈ Finset.range (p - 1),
          ((p : ℚ) - (j : ℚ) - 1) * (stirlingInt M ((i : ℤ) - (j : ℤ)) : ℚ) * F p (i : ℤ) j =
        ∑ j ∈ Finset.range (p - 1),
          (((p : ℚ) - (j : ℚ) - 1) / (j.factorial : ℚ)) *
            (stirlingInt (n - p) ((i : ℤ) - (j : ℤ)) : ℚ) *
            ∑ k ∈ Finset.range (j + 1),
              ((i : ℚ) - (k : ℚ)) ^ p * (j.choose k : ℚ) * (-1 : ℚ) ^ k := by
      refine Finset.sum_congr rfl fun j _ => by unfold F; push_cast; ring
    rw [hF_rw]; ring
  exact hfinal
