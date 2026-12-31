import OMAReductions.R_oeis_a228289_R1
import Mathlib

namespace On05A228289

open Finset

private lemma choose_mul_fac_nat : ∀ a b : ℕ, b ≤ a →
    a.choose b * b.factorial * (a - b).factorial = a.factorial
  | _, 0, _ => by simp
  | 0, _ + 1, h => by omega
  | a + 1, b + 1, h => by
    rcases eq_or_lt_of_le h with hab | hlt
    · have : b = a := by omega
      subst this
      simp
    · have h1 := choose_mul_fac_nat a b (by omega)
      have h2 := choose_mul_fac_nat a (b + 1) (by omega)
      have hs1 : a + 1 - (b + 1) = a - b := by omega
      have hs2 : a - b = (a - (b + 1)) + 1 := by omega
      have hf : (a - b).factorial = (a - b) * (a - (b + 1)).factorial := by
        conv_lhs => rw [hs2, Nat.factorial_succ, ← hs2]
      rw [hs1, Nat.choose_succ_succ, add_mul, add_mul]
      calc
        a.choose b * (b + 1).factorial * (a - b).factorial +
            a.choose (b + 1) * (b + 1).factorial * (a - b).factorial
          = (b + 1) * (a.choose b * b.factorial * (a - b).factorial) +
            (a - b) * (a.choose (b + 1) * (b + 1).factorial * (a - (b + 1)).factorial) := by
              conv_lhs => lhs; rw [Nat.factorial_succ b]
              conv_lhs => rhs; rw [hf]
              ring
        _ = (b + 1) * a.factorial + (a - b) * a.factorial := by rw [h1, h2]
        _ = (b + 1 + (a - b)) * a.factorial := by ring
        _ = (a + 1) * a.factorial := by rw [show b + 1 + (a - b) = a + 1 by omega]
        _ = (a + 1).factorial := (Nat.factorial_succ a).symm

private lemma choose_cast (a b : ℕ) (h : b ≤ a) :
    ((a.choose b : ℕ) : ℚ) = (a.factorial : ℚ) / ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) := by
  have hd : (b.factorial : ℚ) * ((a - b).factorial : ℚ) ≠ 0 := by positivity
  refine eq_div_of_mul_eq hd ?_
  have hm := congrArg (Nat.cast (R := ℚ)) (choose_mul_fac_nat a b h)
  push_cast at hm
  simpa [mul_assoc] using hm

private lemma fac_succ_q (m : ℕ) :
    ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
  rw [Nat.factorial_succ]
  push_cast
  ring

private lemma fac_succ2_q (m : ℕ) :
    ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m : ℚ) + 1) * (m.factorial : ℚ) := by
  rw [fac_succ_q (m + 1), fac_succ_q m]
  push_cast
  ring

private lemma fac_2succ_q (m : ℕ) :
    ((2 * (m + 1)).factorial : ℚ) = (2 * (m : ℚ) + 2) * (2 * (m : ℚ) + 1) * ((2 * m).factorial : ℚ) := by
  rw [show 2 * (m + 1) = (2 * m) + 2 by omega, fac_succ2_q (2 * m)]
  push_cast
  ring

private lemma fac_2add2_q (m : ℕ) :
    ((2 * (m + 2)).factorial : ℚ) =
      (2 * (m : ℚ) + 4) * (2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 2) * (2 * (m : ℚ) + 1) *
        ((2 * m).factorial : ℚ) := by
  rw [show 2 * (m + 2) = 2 * (m + 1) + 2 by omega, fac_succ2_q (2 * (m + 1)), fac_2succ_q m]
  push_cast
  ring

private noncomputable def Fq (n j : ℕ) : ℚ :=
  if 2 * j ≤ n then
    (4 : ℚ) ^ (n - 2 * j) * ((2 * j).factorial : ℚ) * ((n + j).factorial : ℚ) /
      ((j.factorial : ℚ) ^ 5 * ((n - 2 * j).factorial : ℚ))
  else 0

private noncomputable def CF (n j : ℕ) : ℚ :=
  if 2 * j ≤ n + 1 then
    -12 * (j : ℚ) ^ 4 * (3 * (n : ℚ) + 1) * ((2 * j).factorial : ℚ) *
        ((n + j - 1).factorial : ℚ) * (4 : ℚ) ^ (n + 1 - 2 * j) /
      ((j.factorial : ℚ) ^ 5 * ((n + 1 - 2 * j).factorial : ℚ))
  else 0

private lemma fq_eq_sun_term (n j : ℕ) (hj : 2 * j ≤ n) :
    ((4 : ℤ) ^ (n - 2 * j) * (((2 * j).choose j ^ 2 * (3 * j).choose j : ℕ) : ℤ) *
        ((n + j).choose (3 * j) : ℤ) : ℚ) = Fq n j := by
  simp only [Fq, if_pos hj]
  push_cast
  rw [choose_cast (2 * j) j (by omega), choose_cast (3 * j) j (by omega),
    choose_cast (n + j) (3 * j) (by omega)]
  have h1 : 2 * j - j = j := by omega
  have h2 : 3 * j - j = 2 * j := by omega
  have h3 : n + j - 3 * j = n - 2 * j := by omega
  rw [h1, h2, h3]
  have hn1 : (j.factorial : ℚ) ≠ 0 := by positivity
  have hn2 : ((2 * j).factorial : ℚ) ≠ 0 := by positivity
  have hn3 : ((3 * j).factorial : ℚ) ≠ 0 := by positivity
  have hn4 : ((n - 2 * j).factorial : ℚ) ≠ 0 := by positivity
  field_simp

private def sunSum (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n / 2 + 1),
    (4 : ℤ) ^ (n - 2 * j) * (((2 * j).choose j ^ 2 * (3 * j).choose j : ℕ) : ℤ) *
      ((n + j).choose (3 * j) : ℤ)

private lemma sunSum_cast_range (n N : ℕ) (hN : n / 2 + 1 ≤ N) :
    (sunSum n : ℚ) = ∑ j ∈ Finset.range N, Fq n j := by
  unfold sunSum
  rw [Int.cast_sum]
  calc
    ∑ j ∈ Finset.range (n / 2 + 1),
        (((4 : ℤ) ^ (n - 2 * j) * (((2 * j).choose j ^ 2 * (3 * j).choose j : ℕ) : ℤ) *
          ((n + j).choose (3 * j) : ℤ) : ℤ) : ℚ)
      = ∑ j ∈ Finset.range (n / 2 + 1), Fq n j := by
          refine sum_congr rfl fun j hj => ?_
          simpa using fq_eq_sun_term n j (by have := mem_range.mp hj; omega)
    _ = ∑ j ∈ Finset.range N, Fq n j := by
          refine sum_subset (range_subset_range.mpr hN) fun j _ hj => ?_
          have hgt : ¬ 2 * j ≤ n := by
            intro hle
            exact hj (mem_range.mpr (by omega))
          simp [Fq, hgt]

private lemma cf_zero (n : ℕ) : CF n 0 = 0 := by
  simp [CF]

private lemma cf_top (n : ℕ) : CF n (n + 2) = 0 := by
  have h : ¬ 2 * (n + 2) ≤ n + 1 := by omega
  simp [CF, h]

private lemma f_zeil_core (j d : ℕ) :
    let n : ℚ := (d : ℚ) + 2 * (j : ℚ) + 1
    let s : ℕ := d + 3 * j
    n + 1 = (d : ℚ) + 2 * (j : ℚ) + 2 →
    ((n + 1) ^ 3 * ((4 : ℚ) ^ (d + 2) * ((2 * j).factorial : ℚ) * ((s + 2).factorial : ℚ) /
        ((j.factorial : ℚ) ^ 5 * ((d + 2).factorial : ℚ))) -
      2 * (2 * n + 1) * (5 * n ^ 2 + 5 * n + 2) *
        ((4 : ℚ) ^ (d + 1) * ((2 * j).factorial : ℚ) * ((s + 1).factorial : ℚ) /
          ((j.factorial : ℚ) ^ 5 * ((d + 1).factorial : ℚ))) +
      64 * n ^ 3 * ((4 : ℚ) ^ d * ((2 * j).factorial : ℚ) * (s.factorial : ℚ) /
        ((j.factorial : ℚ) ^ 5 * (d.factorial : ℚ)))) =
    (-12 * ((j : ℚ) + 1) ^ 4 * (3 * n + 1) * ((2 * (j + 1)).factorial : ℚ) *
        ((s + 1).factorial : ℚ) * (4 : ℚ) ^ d /
        ((((j + 1).factorial : ℚ) ^ 5) * (d.factorial : ℚ))) -
      (-12 * (j : ℚ) ^ 4 * (3 * n + 1) * ((2 * j).factorial : ℚ) * (s.factorial : ℚ) *
        (4 : ℚ) ^ (d + 2) / ((j.factorial : ℚ) ^ 5 * ((d + 2).factorial : ℚ))) := by
  intro n s _
  rw [fac_succ2_q d, fac_succ_q d, fac_succ2_q s, fac_succ_q s, fac_succ_q j, fac_2succ_q j]
  rw [pow_add (4 : ℚ) d 2, pow_add (4 : ℚ) d 1]
  have hs_q : (s : ℚ) = (d : ℚ) + 3 * (j : ℚ) := by push_cast [s]; ring
  dsimp only [n]
  rw [hs_q]
  have hdj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hdd : (d.factorial : ℚ) ≠ 0 := by positivity
  have hds : (s.factorial : ℚ) ≠ 0 := by positivity
  have hd2j : ((2 * j).factorial : ℚ) ≠ 0 := by positivity
  have hd1 : ((d : ℚ) + 1) ≠ 0 := by positivity
  have hd2 : ((d : ℚ) + 2) ≠ 0 := by positivity
  have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

private lemma f_zeil (n j : ℕ) (hn : 1 ≤ n) :
    ((n : ℚ) + 1) ^ 3 * Fq (n + 1) j -
        2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * Fq n j +
        64 * (n : ℚ) ^ 3 * Fq (n - 1) j =
      CF n (j + 1) - CF n j := by
  by_cases h1 : n + 2 ≤ 2 * j
  · have a1 : ¬ 2 * j ≤ n + 1 := by omega
    have a2 : ¬ 2 * j ≤ n := by omega
    have a3 : ¬ 2 * j ≤ n - 1 := by omega
    have a4 : ¬ 2 * (j + 1) ≤ n + 1 := by omega
    simp [Fq, CF, a1, a2, a3, a4]
  · by_cases h2 : 2 * j = n + 1
    · have a1 : 2 * j ≤ n + 1 := by omega
      have a2 : ¬ 2 * j ≤ n := by omega
      have a3 : ¬ 2 * j ≤ n - 1 := by omega
      have a4 : ¬ 2 * (j + 1) ≤ n + 1 := by omega
      simp only [Fq, CF, if_pos a1, if_neg a2, if_neg a3, if_neg a4]
      have hz1 : n + 1 - 2 * j = 0 := by omega
      let s : ℕ := n + j - 1
      have hs1 : n + 1 + j = s + 2 := by omega
      have hsq : (s : ℚ) = (n : ℚ) + (j : ℚ) - 1 := by
        have : s + 1 = n + j := by omega
        have hq := congrArg (Nat.cast (R := ℚ)) this
        push_cast at hq
        linarith
      have hnq : (n : ℚ) = 2 * (j : ℚ) - 1 := by
        have hq := congrArg (Nat.cast (R := ℚ)) h2
        push_cast at hq
        linarith
      rw [hz1, hs1, fac_succ2_q s]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul]
      have hden : (j.factorial : ℚ) ≠ 0 := by positivity
      rw [hsq, hnq]
      field_simp
      ring
    · by_cases h3 : 2 * j = n
      · have a1 : 2 * j ≤ n + 1 := by omega
        have a2 : 2 * j ≤ n := by omega
        have a3 : ¬ 2 * j ≤ n - 1 := by omega
        have a4 : ¬ 2 * (j + 1) ≤ n + 1 := by omega
        simp only [Fq, CF, if_pos a1, if_pos a2, if_neg a3, if_neg a4]
        have hz1 : n + 1 - 2 * j = 1 := by omega
        have hz2 : n - 2 * j = 0 := by omega
        let s : ℕ := n + j - 1
        have hs0 : n + j - 1 = s := rfl
        have hs1 : n + 1 + j = s + 2 := by omega
        have hs2 : n + j = s + 1 := by omega
        have hsq : (s : ℚ) = (n : ℚ) + (j : ℚ) - 1 := by
          have : s + 1 = n + j := by omega
          have hq := congrArg (Nat.cast (R := ℚ)) this
          push_cast at hq
          linarith
        have hnq : (n : ℚ) = 2 * (j : ℚ) := by
          have hq := congrArg (Nat.cast (R := ℚ)) h3
          push_cast at hq
          linarith
        rw [hz1, hz2, hs0, hs1, hs2, fac_succ2_q s, fac_succ_q s]
        simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
          Nat.cast_one, mul_one, one_mul]
        have hden : (j.factorial : ℚ) ≠ 0 := by positivity
        rw [hsq, hnq]
        field_simp
        ring
      · have a1 : 2 * j ≤ n + 1 := by omega
        have a2 : 2 * j ≤ n := by omega
        have a3 : 2 * j ≤ n - 1 := by omega
        have a4 : 2 * (j + 1) ≤ n + 1 := by omega
        simp only [Fq, CF, if_pos a1, if_pos a2, if_pos a3, if_pos a4]
        obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 * j + 1 := ⟨n - 1 - 2 * j, by omega⟩
        rw [show d + 2 * j + 1 + 1 - 2 * j = d + 2 by omega,
          show d + 2 * j + 1 - 2 * j = d + 1 by omega,
          show d + 2 * j + 1 - 1 - 2 * j = d by omega,
          show d + 2 * j + 1 + 1 - 2 * (j + 1) = d by omega,
          show d + 2 * j + 1 + 1 + j = d + 3 * j + 2 by omega,
          show d + 2 * j + 1 + j = d + 3 * j + 1 by omega,
          show d + 2 * j + 1 - 1 + j = d + 3 * j by omega,
          show d + 2 * j + 1 + (j + 1) - 1 = d + 3 * j + 1 by omega]
        push_cast
        exact f_zeil_core j d (by ring)

private lemma sunSum_rec (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℚ) + 1) ^ 3 * (sunSum (n + 1) : ℚ) -
        2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * (sunSum n : ℚ) +
        64 * (n : ℚ) ^ 3 * (sunSum (n - 1) : ℚ) = 0 := by
  rw [sunSum_cast_range (n + 1) (n + 2) (by omega),
    sunSum_cast_range n (n + 2) (by omega),
    sunSum_cast_range (n - 1) (n + 2) (by omega)]
  simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  have hsum : (∑ j ∈ Finset.range (n + 2),
      (((n : ℚ) + 1) ^ 3 * Fq (n + 1) j -
        2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * Fq n j +
        64 * (n : ℚ) ^ 3 * Fq (n - 1) j)) =
      ∑ j ∈ Finset.range (n + 2), (CF n (j + 1) - CF n j) := by
    refine sum_congr rfl fun j _ => f_zeil n j hn
  rw [hsum, sum_range_sub (CF n) (n + 2), cf_top, cf_zero, sub_zero]

private noncomputable def Gq (n i : ℕ) : ℚ :=
  if i ≤ n then
    ((2 * (n - i)).factorial : ℚ) * ((2 * i).factorial : ℚ) * (n.factorial : ℚ) ^ 2 /
      ((i.factorial : ℚ) ^ 4 * ((n - i).factorial : ℚ) ^ 4)
  else 0

private noncomputable def CG (n i : ℕ) : ℚ :=
  if i ≤ n + 1 then
    ((i : ℚ) ^ 3 *
        (4 * (i : ℚ) ^ 3 - 18 * (i : ℚ) ^ 2 * (n : ℚ) - 12 * (i : ℚ) ^ 2 +
          26 * (i : ℚ) * (n : ℚ) ^ 2 + 37 * (i : ℚ) * (n : ℚ) + 11 * (i : ℚ) -
          12 * (n : ℚ) ^ 3 - 26 * (n : ℚ) ^ 2 - 16 * (n : ℚ) - 2)) /
      (((n : ℚ) + 1) ^ 2 * (2 * (n : ℚ) + 1 - 2 * (i : ℚ))) * Gq (n + 1) i
  else 0

private lemma gq_eq_domb_term (n i : ℕ) (hi : i ≤ n) :
    (((n.choose i : ℤ) ^ 2 * ((2 * n - 2 * i).choose (n - i)) * ((2 * i).choose i)) : ℚ) =
      Gq n i := by
  simp only [Gq, if_pos hi]
  push_cast
  rw [choose_cast n i hi, choose_cast (2 * n - 2 * i) (n - i) (by omega),
    choose_cast (2 * i) i (by omega)]
  have h1 : 2 * n - 2 * i = 2 * (n - i) := by omega
  have h2 : 2 * (n - i) - (n - i) = n - i := by omega
  have h3 : 2 * i - i = i := by omega
  rw [h1, h2, h3]
  have hn1 : (i.factorial : ℚ) ≠ 0 := by positivity
  have hn2 : ((n - i).factorial : ℚ) ≠ 0 := by positivity
  field_simp

private lemma domb_cast_range (n N : ℕ) (hN : n + 1 ≤ N) :
    (OMA.S_oeis_a228289.domb n : ℚ) = ∑ i ∈ Finset.range N, Gq n i := by
  unfold OMA.S_oeis_a228289.domb
  push_cast
  calc
    ∑ i ∈ Finset.range (n + 1),
        (((n.choose i : ℤ) ^ 2 * ((2 * n - 2 * i).choose (n - i)) * ((2 * i).choose i)) : ℚ)
      = ∑ i ∈ Finset.range (n + 1), Gq n i := by
          refine sum_congr rfl fun i hi => ?_
          exact gq_eq_domb_term n i (by have := mem_range.mp hi; omega)
    _ = ∑ i ∈ Finset.range N, Gq n i := by
          refine sum_subset (range_subset_range.mpr hN) fun i _ hi => ?_
          have hgt : ¬ i ≤ n := by
            intro hle
            exact hi (mem_range.mpr (by omega))
          simp [Gq, hgt]

private lemma cg_zero (n : ℕ) : CG n 0 = 0 := by
  simp [CG]

private lemma cg_top (n : ℕ) : CG n (n + 2) = 0 := by
  have h : ¬ n + 2 ≤ n + 1 := by omega
  simp [CG, h]

private lemma odd_sub_ne_zero (n i : ℕ) :
    2 * (n : ℚ) + 1 - 2 * (i : ℚ) ≠ 0 := by
  intro h
  have h1 : ((2 * (n : ℤ) + 1 - 2 * (i : ℤ) : ℤ) : ℚ) = 0 := by
    push_cast
    exact h
  have h2 : 2 * (n : ℤ) + 1 - 2 * (i : ℤ) = 0 := Int.cast_injective h1
  omega

private lemma g_zeil_core (d i : ℕ) :
    let n : ℚ := (d : ℚ) + (i : ℚ) + 1
    let m : ℕ := d + i
    n = (m : ℚ) + 1 →
    ((n + 1) ^ 3 * (((2 * (d + 2)).factorial : ℚ) * ((2 * i).factorial : ℚ) *
        (((m + 2).factorial : ℚ) ^ 2) / ((i.factorial : ℚ) ^ 4 * ((d + 2).factorial : ℚ) ^ 4)) -
      2 * (2 * n + 1) * (5 * n ^ 2 + 5 * n + 2) *
        (((2 * (d + 1)).factorial : ℚ) * ((2 * i).factorial : ℚ) *
          (((m + 1).factorial : ℚ) ^ 2) / ((i.factorial : ℚ) ^ 4 * ((d + 1).factorial : ℚ) ^ 4)) +
      64 * n ^ 3 * (((2 * d).factorial : ℚ) * ((2 * i).factorial : ℚ) *
        ((m.factorial : ℚ) ^ 2) / ((i.factorial : ℚ) ^ 4 * (d.factorial : ℚ) ^ 4))) =
    (((i : ℚ) + 1) ^ 3 *
        (4 * ((i : ℚ) + 1) ^ 3 - 18 * ((i : ℚ) + 1) ^ 2 * n - 12 * ((i : ℚ) + 1) ^ 2 +
          26 * ((i : ℚ) + 1) * n ^ 2 + 37 * ((i : ℚ) + 1) * n + 11 * ((i : ℚ) + 1) -
          12 * n ^ 3 - 26 * n ^ 2 - 16 * n - 2) /
        ((n + 1) ^ 2 * (2 * (d : ℚ) + 1)) *
      (((2 * (d + 1)).factorial : ℚ) * ((2 * (i + 1)).factorial : ℚ) *
        (((m + 2).factorial : ℚ) ^ 2) / (((i + 1).factorial : ℚ) ^ 4 * ((d + 1).factorial : ℚ) ^ 4))) -
    ((i : ℚ) ^ 3 *
        (4 * (i : ℚ) ^ 3 - 18 * (i : ℚ) ^ 2 * n - 12 * (i : ℚ) ^ 2 +
          26 * (i : ℚ) * n ^ 2 + 37 * (i : ℚ) * n + 11 * (i : ℚ) -
          12 * n ^ 3 - 26 * n ^ 2 - 16 * n - 2) /
        ((n + 1) ^ 2 * (2 * (d : ℚ) + 3)) *
      (((2 * (d + 2)).factorial : ℚ) * ((2 * i).factorial : ℚ) *
        (((m + 2).factorial : ℚ) ^ 2) / ((i.factorial : ℚ) ^ 4 * ((d + 2).factorial : ℚ) ^ 4))) := by
  intro n m _
  rw [fac_succ2_q m, fac_succ_q m]
  rw [fac_succ2_q d, fac_succ_q d]
  rw [fac_2add2_q d, fac_2succ_q d]
  rw [fac_succ_q i, fac_2succ_q i]
  have hm_q : (m : ℚ) = (d : ℚ) + (i : ℚ) := by push_cast [m]; ring
  dsimp only [n]
  rw [hm_q]
  have hdm : (m.factorial : ℚ) ≠ 0 := by positivity
  have hdd : (d.factorial : ℚ) ≠ 0 := by positivity
  have hdi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hd2d : ((2 * d).factorial : ℚ) ≠ 0 := by positivity
  have hd2i : ((2 * i).factorial : ℚ) ≠ 0 := by positivity
  have h1 : ((d : ℚ) + (i : ℚ) + 2) ≠ 0 := by positivity
  have h2 : ((d : ℚ) + 1) ≠ 0 := by positivity
  have h3 : ((d : ℚ) + 2) ≠ 0 := by positivity
  have h4 : (2 * (d : ℚ) + 1) ≠ 0 := by positivity
  have h5 : (2 * (d : ℚ) + 3) ≠ 0 := by positivity
  have h6 : (2 * (d : ℚ) + 2) ≠ 0 := by positivity
  have h7 : (2 * (d : ℚ) + 4) ≠ 0 := by positivity
  have h8 : ((i : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

private lemma g_zeil (n i : ℕ) (hn : 1 ≤ n) :
    ((n : ℚ) + 1) ^ 3 * Gq (n + 1) i -
        2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * Gq n i +
        64 * (n : ℚ) ^ 3 * Gq (n - 1) i =
      CG n (i + 1) - CG n i := by
  by_cases h1 : n + 2 ≤ i
  · have a1 : ¬ i ≤ n + 1 := by omega
    have a2 : ¬ i ≤ n := by omega
    have a3 : ¬ i ≤ n - 1 := by omega
    have a4 : ¬ i + 1 ≤ n + 1 := by omega
    simp [Gq, CG, a1, a2, a3, a4]
  · by_cases h2 : i = n + 1
    · subst h2
      have a1 : n + 1 ≤ n + 1 := le_rfl
      have a2 : ¬ n + 1 ≤ n := by omega
      have a3 : ¬ n + 1 ≤ n - 1 := by omega
      have a4 : ¬ (n + 1) + 1 ≤ n + 1 := by omega
      simp only [Gq, CG, if_pos a1, if_neg a2, if_neg a3, if_neg a4, Nat.sub_self,
        mul_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one, sub_zero, add_zero]
      push_cast
      have hden1 : (2 * (n : ℚ) + 1 - 2 * ((n : ℚ) + 1)) ≠ 0 := by
        have := odd_sub_ne_zero n (n + 1)
        push_cast at this
        exact this
      have hden2 : ((n : ℚ) + 1) ≠ 0 := by positivity
      have hden3 : (((n + 1).factorial : ℚ)) ≠ 0 := by positivity
      field_simp
      ring
    · by_cases h3 : i = n
      · rw [h3]
        have a1 : n ≤ n + 1 := by omega
        have a2 : n ≤ n := le_rfl
        have a3 : ¬ n ≤ n - 1 := by omega
        have a4 : n + 1 ≤ n + 1 := le_rfl
        simp only [Gq, CG, if_pos a1, if_pos a2, if_neg a3, if_pos a4,
          Nat.sub_self, mul_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one,
          add_zero]
        have hs1 : n + 1 - n = 1 := by omega
        rw [hs1]
        simp only [mul_one, Nat.factorial_one, Nat.cast_one, one_pow, one_mul]
        rw [show (2 : ℕ).factorial = 2 by decide]
        rw [fac_succ_q n, fac_2succ_q n]
        push_cast
        have hden1 : (2 * (n : ℚ) + 1 - 2 * (n : ℚ)) ≠ 0 := odd_sub_ne_zero n n
        have hden2 : (2 * (n : ℚ) + 1 - 2 * ((n : ℚ) + 1)) ≠ 0 := by
          have := odd_sub_ne_zero n (n + 1)
          push_cast at this
          exact this
        have hden3 : (n.factorial : ℚ) ≠ 0 := by positivity
        have hden4 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
        have hden5 : ((n : ℚ) + 1) ≠ 0 := by positivity
        field_simp
        ring
      · have a1 : i ≤ n + 1 := by omega
        have a2 : i ≤ n := by omega
        have a3 : i ≤ n - 1 := by omega
        have a4 : i + 1 ≤ n + 1 := by omega
        simp only [Gq, CG, if_pos a1, if_pos a2, if_pos a3, if_pos a4]
        obtain ⟨d, rfl⟩ : ∃ d, n = d + i + 1 := ⟨n - 1 - i, by omega⟩
        rw [show d + i + 1 + 1 - i = d + 2 by omega,
          show d + i + 1 - i = d + 1 by omega,
          show d + i + 1 - 1 - i = d by omega,
          show d + i + 1 + 1 - (i + 1) = d + 1 by omega,
          show d + i + 1 + 1 = (d + i) + 2 by omega,
          show d + i + 1 = (d + i) + 1 by omega,
          show (d + i) + 1 - 1 = d + i by omega]
        push_cast
        have hsub1 : 2 * ((d : ℚ) + (i : ℚ) + 1) + 1 - 2 * ((i : ℚ) + 1) = 2 * (d : ℚ) + 1 := by ring
        have hsub2 : 2 * ((d : ℚ) + (i : ℚ) + 1) + 1 - 2 * (i : ℚ) = 2 * (d : ℚ) + 3 := by ring
        rw [hsub1, hsub2]
        exact g_zeil_core d i (by push_cast; ring)

private lemma domb_rec (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℚ) + 1) ^ 3 * (OMA.S_oeis_a228289.domb (n + 1) : ℚ) -
        2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) *
          (OMA.S_oeis_a228289.domb n : ℚ) +
        64 * (n : ℚ) ^ 3 * (OMA.S_oeis_a228289.domb (n - 1) : ℚ) = 0 := by
  rw [domb_cast_range (n + 1) (n + 2) (by omega),
    domb_cast_range n (n + 2) (by omega),
    domb_cast_range (n - 1) (n + 2) (by omega)]
  simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  have hsum : (∑ i ∈ Finset.range (n + 2),
      (((n : ℚ) + 1) ^ 3 * Gq (n + 1) i -
        2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * Gq n i +
        64 * (n : ℚ) ^ 3 * Gq (n - 1) i)) =
      ∑ i ∈ Finset.range (n + 2), (CG n (i + 1) - CG n i) := by
    refine sum_congr rfl fun i _ => g_zeil n i hn
  rw [hsum, sum_range_sub (CG n) (n + 2), cg_top, cg_zero, sub_zero]

private lemma domb_eq_sunSum_pair :
    ∀ n : ℕ, OMA.S_oeis_a228289.domb n = sunSum n ∧ OMA.S_oeis_a228289.domb (n + 1) = sunSum (n + 1)
  | 0 => by
    constructor <;> decide
  | n + 1 => by
    have ih := domb_eq_sunSum_pair n
    refine ⟨ih.2, ?_⟩
    have hn : 1 ≤ n + 1 := by omega
    have hr1 := domb_rec (n + 1) hn
    have hr2 := sunSum_rec (n + 1) hn
    have hprev : (OMA.S_oeis_a228289.domb n : ℚ) = (sunSum n : ℚ) := by exact_mod_cast ih.1
    have hcurr : (OMA.S_oeis_a228289.domb (n + 1) : ℚ) = (sunSum (n + 1) : ℚ) := by
      exact_mod_cast ih.2
    simp only [Nat.add_sub_cancel] at hr1 hr2
    have hmul : (((n + 1 : ℕ) : ℚ) + 1) ^ 3 * (OMA.S_oeis_a228289.domb (n + 2) : ℚ) =
        (((n + 1 : ℕ) : ℚ) + 1) ^ 3 * (sunSum (n + 2) : ℚ) := by
      linear_combination hr1 - hr2 +
        2 * (2 * ((n + 1 : ℕ) : ℚ) + 1) * (5 * ((n + 1 : ℕ) : ℚ) ^ 2 + 5 * ((n + 1 : ℕ) : ℚ) + 2) *
          (hcurr) -
        64 * ((n + 1 : ℕ) : ℚ) ^ 3 * (hprev)
    have hnz : (((n + 1 : ℕ) : ℚ) + 1) ^ 3 ≠ 0 := by positivity
    have hq : (OMA.S_oeis_a228289.domb (n + 2) : ℚ) = (sunSum (n + 2) : ℚ) :=
      mul_left_cancel₀ hnz hmul
    exact_mod_cast hq

end On05A228289

theorem OMA.solution : OMA.R_oeis_a228289_R1.H1 := by
  intro k
  exact (On05A228289.domb_eq_sunSum_pair k).1
