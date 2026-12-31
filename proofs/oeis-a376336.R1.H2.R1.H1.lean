import OMAReductions.R_oeis_a376336_R1_H2_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.Algebra.Ring.NegOnePow


namespace A376336Packed

open scoped BigOperators
open Finset.HasAntidiagonal

private theorem boundedDigits (b : ℤ) (i : ℕ) (d : ℕ → ℤ) (hb : 1 < b)
    (hd : ∀ k < i, 0 ≤ d k ∧ d k < b) :
    0 ≤ ∑ k ∈ Finset.range i, d k * b ^ k ∧ (∑ k ∈ Finset.range i, d k * b ^ k) < b ^ i := by
  have hp : 0 < b := by omega
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨hl, hh⟩ := ih (fun k hk => hd k (by omega))
    obtain ⟨hi0, hi1⟩ := hd i (by omega)
    rw [Finset.sum_range_succ, pow_succ]
    refine ⟨add_nonneg hl (mul_nonneg hi0 (pow_nonneg hp.le i)), ?_⟩
    calc
      _ < b ^ i + d i * b ^ i := add_lt_add_of_lt_of_le hh le_rfl
      _ = (d i + 1) * b ^ i := by ring
      _ ≤ b * b ^ i := mul_le_mul_of_nonneg_right (by omega) (pow_nonneg hp.le i)
      _ = b ^ i * b := mul_comm _ _

theorem digitInPackedSum (b : ℤ) (i : ℕ) (d : ℕ → ℤ) (hb : 1 < b)
    (hd : ∀ k ≤ i, 0 ≤ d k ∧ d k < b) :
    ((∑ k ∈ Finset.range (i + 1), d k * b ^ k) / b ^ i) % b = d i := by
  obtain ⟨hl, hu⟩ := boundedDigits b i d hb (fun k hk => hd k hk.le)
  have hz : b ^ i ≠ 0 := (pow_pos (by omega : 0 < b) i).ne'
  rw [Finset.sum_range_succ, Int.add_mul_ediv_right _ _ hz, Int.ediv_eq_zero_of_lt hl hu,
    zero_add, Int.emod_eq_of_lt (hd i le_rfl).1 (hd i le_rfl).2]

theorem truncatedEval (b : ℤ) (i : ℕ) (p : Polynomial ℤ) :
    p.eval b % b ^ (i + 1) = (∑ k ∈ Finset.range (i + 1), p.coeff k * b ^ k) % b ^ (i + 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Int.add_emod, hp, hq]
    simp only [Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
    exact (Int.add_emod _ _ _).symm
  | monomial n a =>
    rw [Polynomial.eval_monomial]
    by_cases h : n < i + 1
    · have hsum : (∑ k ∈ Finset.range (i + 1), (Polynomial.monomial n a).coeff k * b ^ k) =
          a * b ^ n := by
        rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn
          simp [Polynomial.coeff_monomial, Ne.symm hkn]
        · intro hn
          exact (hn (Finset.mem_range.mpr h)).elim
      rw [hsum]
    · have hsum : (∑ k ∈ Finset.range (i + 1), (Polynomial.monomial n a).coeff k * b ^ k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkn : n ≠ k := by have := Finset.mem_range.mp hk; omega
        simp [Polynomial.coeff_monomial, hkn]
      rw [hsum, Int.zero_emod]
      exact Int.emod_eq_zero_of_dvd ⟨a * b ^ (n - (i + 1)), by
        rw [show b ^ n = b ^ (i + 1) * b ^ (n - (i + 1)) by
          rw [← pow_add]; congr 1; omega]
        ring⟩

private theorem offset_eq_geom (b : ℤ) (i : ℕ) (hb : 1 < b) :
    (b ^ i - 1) / (b - 1) = ∑ k ∈ Finset.range i, b ^ k := by
  rw [← geom_sum_mul, Int.mul_ediv_cancel _ (by omega : b - 1 ≠ 0)]

theorem packedCoeff (b mid : ℤ) (i : ℕ) (p : Polynomial ℤ) (hb : 1 < b)
    (hd : ∀ k ≤ i, 0 ≤ p.coeff k + mid ∧ p.coeff k + mid < b) :
    ((((p.eval b + mid * ((b ^ (i + 1) - 1) / (b - 1))) % b ^ (i + 1)) / b ^ i) % b) =
      p.coeff i + mid := by
  let d := fun k => p.coeff k + mid
  have hs : (∑ k ∈ Finset.range (i + 1), p.coeff k * b ^ k) +
      mid * (∑ k ∈ Finset.range (i + 1), b ^ k) = ∑ k ∈ Finset.range (i + 1), d k * b ^ k := by
    simp only [d, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have ⟨hl, hh⟩ := boundedDigits b (i + 1) d hb (fun k hk => hd k (by omega))
  rw [offset_eq_geom b (i + 1) hb, Int.add_emod, truncatedEval, ← Int.add_emod, hs,
    Int.emod_eq_of_lt hl hh]
  exact digitInPackedSum b i d hb hd

private theorem digit_mod (b w : ℤ) (i : ℕ) (hb : 1 < b) :
    ((w % b ^ (i + 1)) / b ^ i) % b = (w / b ^ i) % b := by
  have hz : b ^ i ≠ 0 := (pow_pos (by omega : 0 < b) _).ne'
  have he : w % b ^ (i + 1) + (w / b ^ (i + 1) * b) * b ^ i = w := by
    rw [mul_assoc, ← pow_succ', Int.emod_add_ediv_mul]
  calc
    _ = ((w % b ^ (i + 1)) / b ^ i + (w / b ^ (i + 1)) * b) % b :=
      (Int.add_mul_emod_self_right ..).symm
    _ = _ := by rw [← Int.add_mul_ediv_right _ _ hz, he]

theorem packedWideCoeff (b mid : ℤ) (i count : ℕ) (p : Polynomial ℤ) (hb : 1 < b)
    (hi : i < count) (hd : ∀ k ≤ i, 0 ≤ p.coeff k + mid ∧ p.coeff k + mid < b) :
    ((((p.eval b + mid * ((b ^ count - 1) / (b - 1))) % b ^ count) / b ^ i) % b) =
      p.coeff i + mid := by
  let w := (p.eval b + mid * ((b ^ count - 1) / (b - 1))) % b ^ count
  change (w / b ^ i) % b = _
  rw [← digit_mod b w i hb]
  have he : w % b ^ (i + 1) =
      (p.eval b + mid * ((b ^ (i + 1) - 1) / (b - 1))) % b ^ (i + 1) := by
    dsimp only [w]
    rw [Int.emod_emod_of_dvd _ (pow_dvd_pow b (by omega : i + 1 ≤ count)),
      offset_eq_geom b count hb, offset_eq_geom b (i + 1) hb]
    have hsub : Finset.range (i + 1) ⊆ Finset.range count := Finset.range_subset_range.mpr (by omega)
    rw [← Finset.sum_sdiff hsub, mul_add, add_left_comm]
    have hdiv : b ^ (i + 1) ∣ mid * ∑ k ∈ Finset.range count \ Finset.range (i + 1), b ^ k := by
      apply dvd_mul_of_dvd_right
      apply Finset.dvd_sum
      intro k hk
      exact pow_dvd_pow b (by have := (Finset.mem_sdiff.mp hk).2; simp only [Finset.mem_range, not_lt] at this; exact this)
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, mul_comm (b ^ (i + 1)) q, add_comm, Int.add_mul_emod_self_right]
  rw [he]
  exact packedCoeff b mid i p hb hd

end A376336Packed


namespace A376336Euler

open Filter
open scoped BigOperators Polynomial PowerSeries

abbrev eulerIndices : Finset ℤ := Int.instLocallyFiniteOrder.finsetIcc (-138 : ℤ) 138

/-- The finite Euler polynomial containing every term of degree at most 27802. -/
noncomputable def eulerPoly : ℤ[X] :=
  ∑ k ∈ A376336Euler.eulerIndices, Polynomial.monomial (pentagonal k) (k.negOnePow : ℤ)

private theorem bounded_index {k : ℤ} (h : pentagonal k ≤ 27802) :
    k ∈ A376336Euler.eulerIndices := by
  change k ∈ Finset.Icc (-138 : ℤ) 138
  rw [Finset.mem_Icc]
  constructor
  · by_contra! hlow
    have hlt : pentagonal (-138) < pentagonal k :=
      pentagonal_strictAntiOn (show k ∈ Set.Iic 0 by change k ≤ 0; omega)
        (by decide : (-138 : ℤ) ∈ Set.Iic 0) hlow
    have hb : 27802 ≤ pentagonal (-138) := by decide
    omega
  · by_contra! hhigh
    have hlt : pentagonal 138 < pentagonal k :=
      pentagonal_strictMonoOn (by decide : (138 : ℤ) ∈ Set.Ici 0)
        (show k ∈ Set.Ici 0 by change 0 ≤ k; omega) hhigh
    have hb : 27802 ≤ pentagonal 138 := by decide
    omega

private theorem coeff_euler (i : ℕ) (hi : i ≤ 27802) :
    eulerPoly.coeff i = (PowerSeries.pentagonalSeries ℤ).coeff i := by
  by_cases h : i ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    have hk := bounded_index hi
    calc
      eulerPoly.coeff (pentagonal k) = (k.negOnePow : ℤ) := by
        simp [eulerPoly, Polynomial.coeff_monomial, hk]
      _ = _ := by
        rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
        rfl
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h, eulerPoly, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k _
    rw [Polynomial.coeff_monomial, if_neg (fun eq => h ⟨k, eq⟩)]

private theorem coeff_power_bound (e i : ℕ) :
    |(eulerPoly ^ e).coeff i| ≤ (eulerIndices.card : ℤ) ^ e := by
  induction e generalizing i with
  | zero => rcases i with _ | i <;> simp [Polynomial.coeff_one]
  | succ e ih =>
    rw [pow_succ']
    change |((∑ k ∈ eulerIndices, Polynomial.monomial (pentagonal k) (k.negOnePow : ℤ)) *
      eulerPoly ^ e).coeff i| ≤ (eulerIndices.card : ℤ) ^ (e + 1)
    rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ eulerIndices, (eulerIndices.card : ℤ) ^ e := by
        apply Finset.sum_le_sum
        intro k hk
        rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow_mul']
        split_ifs with h
        · have hs : |(k.negOnePow : ℤ)| = 1 := by
            rcases Int.even_or_odd k with he | ho
            · simp [Int.negOnePow_even _ he]
            · simp [Int.negOnePow_odd _ ho]
          rw [abs_mul, hs, one_mul]
          exact ih _
        · simp only [mul_zero, abs_zero]
          positivity
      _ = _ := by simp [pow_succ']

private theorem coeff_prod_range (m i : ℕ) (hi : i < m) :
    (∏ j ∈ Finset.range m, (1 - PowerSeries.X ^ (j + 1) : ℤ⟦X⟧)).coeff i =
      (PowerSeries.pentagonalSeries ℤ).coeff i := by
  obtain ⟨t, ht⟩ := eventually_atTop.1 (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ i)
  let s := t ∪ Finset.range m
  have hr : Finset.range m ⊆ s := Finset.subset_union_right
  have hlarge := ht s Finset.subset_union_left
  rw [← Finset.prod_sdiff hr, mul_comm,
    PowerSeries.coeff_mul_prod_one_sub_of_lt_order] at hlarge
  · exact hlarge
  · intro j hj
    have hjm : m ≤ j := Nat.le_of_not_gt (fun h => (Finset.mem_sdiff.1 hj).2 (Finset.mem_range.2 h))
    rw [PowerSeries.order_X_pow, Nat.cast_lt]
    omega

private theorem coeff_pow_agree {p q : ℤ[X]} {n : ℕ}
    (h : ∀ i ≤ n, p.coeff i = q.coeff i) (e : ℕ) :
    ∀ i ≤ n, (p ^ e).coeff i = (q ^ e).coeff i := by
  induction e with
  | zero => simp
  | succ e ih =>
    intro i hi
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl (fun ij hij => ?_)
    have hsum : ij.1 + ij.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    rw [ih _ (by omega), h _ (by omega)]

theorem tau_eq (m : ℕ) (hm : 1 ≤ m) (hu : m ≤ 27803) :
    OMA.S_oeis_a376336.tau m = (eulerPoly ^ 24).coeff (m - 1) := by
  let q : ℤ[X] := ∏ j ∈ Finset.Icc 1 m, (1 - Polynomial.X ^ j)
  have hq : (q : ℤ⟦X⟧) = ∏ j ∈ Finset.range m, (1 - PowerSeries.X ^ (j + 1)) := by
    change Polynomial.coeToPowerSeries.ringHom q = _
    dsimp only [q]
    rw [map_prod, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    simp [add_comm]
  have hcoeff : ∀ i ≤ m - 1, q.coeff i = eulerPoly.coeff i := by
    intro i hi
    rw [← Polynomial.coeff_coe, hq, coeff_prod_range m i (by omega), coeff_euler i (by omega)]
  rw [OMA.S_oeis_a376336.tau, Finset.prod_pow]
  exact coeff_pow_agree hcoeff 24 _ le_rfl

end A376336Euler


namespace A376336Numeric

open scoped BigOperators

def size : ℕ := 27803
def radix : ℤ := 2 ^ 224
def tauMidpoint : ℤ := 2 ^ 223
def modulus : ℤ := radix ^ size

def evalEuler : ℤ :=
  ∑ k ∈ A376336Euler.eulerIndices, (k.negOnePow : ℤ) * radix ^ pentagonal k

private def step (a b : ℤ) : ℤ := (a * b) % modulus

def exponent24 (a : ℤ) : ℤ :=
  let x := a % modulus
  let x3 := step (step x x) x
  let x6 := step x3 x3
  let x12 := step x6 x6
  step x12 x12

private theorem step_mod (a b : ℤ) : step (a % modulus) (b % modulus) = (a * b) % modulus :=
  (Int.mul_emod a b modulus).symm

theorem exponent24_eq (a : ℤ) : exponent24 a = a ^ 24 % modulus := by
  have h2 : step (a % modulus) (a % modulus) = a ^ 2 % modulus := by
    rw [step_mod, pow_two]
  have h3 : step (a ^ 2 % modulus) (a % modulus) = a ^ 3 % modulus := by
    rw [step_mod]
    exact congrArg (· % modulus) (pow_succ a 2).symm
  have sq (j : ℕ) : step (a ^ j % modulus) (a ^ j % modulus) = a ^ (j + j) % modulus := by
    rw [step_mod, pow_add]
  simp only [exponent24, h2, h3, sq]

def offset : ℤ := tauMidpoint * ((modulus - 1) / (radix - 1))

def pack : ℤ := (exponent24 evalEuler + offset) % modulus

theorem pack_eq : pack = (evalEuler ^ 24 + offset) % modulus := by
  rw [pack, exponent24_eq, Int.add_emod, Int.emod_emod]
  exact (Int.add_emod _ _ _).symm

def readAt (word : ℤ) (m : ℕ) : ℤ := word / radix ^ (m - 1) % radix - tauMidpoint

end A376336Numeric
namespace A376336Finite

open A376336Euler A376336Packed A376336Numeric
open OMA.S_oeis_a376336

private theorem evalEuler_eq : eulerPoly.eval radix = evalEuler := by
  simp only [eulerPoly, evalEuler, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

private theorem read_tau (m : ℕ) (hm : 1 ≤ m) (hmmax : m ≤ size) : readAt pack m = tau m := by
  have hidx : m - 1 < size := by omega
  have hcard : eulerIndices.card = 277 := by
    change (Finset.Icc (-138 : ℤ) 138).card = _
    rw [Int.card_Icc]
    decide
  have hmid : (eulerIndices.card : ℤ) ^ 24 < tauMidpoint := by rw [hcard]; decide
  have hbase : 2 * tauMidpoint = radix := by decide
  have hd : ∀ k ≤ m - 1, 0 ≤ (eulerPoly ^ 24).coeff k + tauMidpoint ∧
      (eulerPoly ^ 24).coeff k + tauMidpoint < radix := by
    intro k hk
    have hbound := coeff_power_bound 24 k
    have hpair := abs_le.mp hbound
    omega
  have h := packedWideCoeff radix tauMidpoint (m - 1) size (eulerPoly ^ 24) (by decide) hidx hd
  rw [Polynomial.eval_pow, evalEuler_eq] at h
  rw [readAt, pack_eq, offset, modulus, h, add_sub_cancel_right]
  exact (tau_eq m hm hmmax).symm

private def checked (word : ℤ) (n : ℕ) : List ℕ → Bool
  | [] => true
  | m :: rest => (decide (1 ≤ m ∧ m ≤ n ^ 2 ∧ m ≤ size) &&
      decide (readAt word m % (n : ℤ) = 0)) && checked word (n + 1) rest

private theorem witnessSound (rows : List ℕ) (start : ℕ) (hc : checked pack start rows = true)
    (n : ℕ) (hl : start ≤ n) (hu : n < start + rows.length) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := by
  induction rows generalizing start with
  | nil => simp at hu; omega
  | cons m rest ih =>
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases eq_or_lt_of_le hl with he | hlt
    · subst n
      refine ⟨m, hc.1.1.1, hc.1.1.2.1, Int.dvd_iff_emod_eq_zero.mpr ?_⟩
      rw [← read_tau m hc.1.1.1 hc.1.1.2.2]
      exact hc.1.2
    · simp only [List.length_cons] at hu
      exact ih (start + 1) hc.2 (by omega) (by omega)

private def indices0 : List ℕ := [1637, 62, 973, 283, 27, 13, 1528, 239, 3373, 1285, 353, 1291, 61, 10, 739, 14, 239, 712, 3691, 10, 5791, 4297, 201, 214, 1195]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified0 : checked pack 401 indices0 = true := by decide +kernel
private theorem range0 (n : ℕ) (hl : 401 ≤ n) (hu : n < 426) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices0 401 verified0 n hl hu

private def indices1 : List ℕ := [137, 45, 223, 56, 19, 5711, 6, 1483, 139, 59, 243, 89, 2069, 1063, 8, 15, 461, 229, 191, 59, 577, 11, 12, 499, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified1 : checked pack 426 indices1 = true := by decide +kernel
private theorem range1 (n : ℕ) (hl : 426 ≤ n) (hu : n < 451) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices1 426 verified1 n hl hu

private def indices2 : List ℕ := [1439, 1567, 701, 1663, 35, 178, 1979, 4157, 717, 10, 1223, 24, 4441, 26, 278, 653, 397, 21, 31, 335, 1667, 122, 19, 50, 445]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified2 : checked pack 451 indices2 = true := by decide +kernel
private theorem range2 (n : ℕ) (hl : 451 ≤ n) (hu : n < 476) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices2 451 verified2 n hl hu

private def indices3 : List ℕ := [514, 107, 1789, 769, 8, 1259, 16, 5, 152, 2129, 18, 11813, 18, 194, 15, 2371, 514, 1031, 623, 24, 278, 269, 227, 2309, 125]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified3 : checked pack 476 indices3 = true := by decide +kernel
private theorem range3 (n : ℕ) (hl : 476 ≤ n) (hu : n < 501) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices3 476 verified3 n hl hu

private def indices4 : List ℕ := [926, 571, 31, 6, 269, 19, 77, 242, 283, 239, 2131, 8, 178, 1153, 1289, 38, 536, 271, 509, 35, 41, 32, 797, 1051, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified4 : checked pack 501 indices4 = true := by decide +kernel
private theorem range4 (n : ℕ) (hl : 501 ≤ n) (hu : n < 526) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices4 501 verified4 n hl hu

private def indices5 : List ℕ := [23563, 2347, 8, 20, 535, 183, 178, 1799, 59, 1115, 31, 1250, 2351, 19, 15, 1423, 1117, 701, 478, 1215, 14, 2141, 331, 9, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified5 : checked pack 526 indices5 = true := by decide +kernel
private theorem range5 (n : ℕ) (hl : 526 ≤ n) (hu : n < 551) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices5 526 verified5 n hl hu

private def indices6 : List ℕ := [1157, 10, 75, 443, 955, 239, 2689, 417, 133, 10, 1514, 3911, 1873, 134, 2099, 83, 27, 274, 3011, 89, 1019, 56, 8663, 257, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified6 : checked pack 551 indices6 = true := by decide +kernel
private theorem range6 (n : ℕ) (hl : 551 ≤ n) (hu : n < 576) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices6 551 verified6 n hl hu

private def indices7 : List ℕ := [12, 503, 3989, 2549, 59, 227, 863, 856, 4138, 55, 2903, 4673, 15, 5827, 109, 359, 191, 307, 24, 717, 11, 1277, 7, 239, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified7 : checked pack 576 indices7 = true := by decide +kernel
private theorem range7 (n : ℕ) (hl : 576 ≤ n) (hu : n < 601) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices7 576 verified7 n hl hu

private def indices8 : List ℕ := [3631, 19, 93, 1402, 152, 269, 17327, 356, 26, 45, 469, 478, 17293, 1129, 1285, 24, 23, 797, 2903, 139, 9, 173, 59, 14, 499]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified8 : checked pack 601 indices8 = true := by decide +kernel
private theorem range8 (n : ℕ) (hl : 601 ≤ n) (hu : n < 626) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices8 601 verified8 n hl hu

private def indices9 : List ℕ := [10082, 712, 1667, 13187, 10, 3271, 50, 8594, 1789, 605, 107, 21, 104, 269, 8, 2131, 446, 8933, 7, 38, 3433, 733, 18, 488, 175]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified9 : checked pack 626 indices9 = true := by decide +kernel
private theorem range9 (n : ℕ) (hl : 626 ≤ n) (hu : n < 651) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices9 626 verified9 n hl hu

private def indices10 : List ℕ := [278, 194, 1741, 243, 1609, 514, 2069, 201, 131, 8, 8161, 1051, 461, 454, 89, 382, 32, 463, 1154, 155, 72, 6, 3347, 149, 120]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified10 : checked pack 651 indices10 = true := by decide +kernel
private theorem range10 (n : ℕ) (hl : 651 ≤ n) (hu : n < 676) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices10 651 verified10 n hl hu

private def indices11 : List ℕ := [77, 3121, 2099, 2351, 239, 3326, 337, 4231, 178, 1655, 57, 4157, 38, 749, 5, 1381, 463, 24, 929, 239, 26, 257, 1163, 653, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified11 : checked pack 676 indices11 = true := by decide +kernel
private theorem range11 (n : ℕ) (hl : 676 ≤ n) (hu : n < 701) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices11 676 verified11 n hl hu

private def indices12 : List ℕ := [6833, 33, 5237, 8, 335, 839, 269, 122, 1999, 269, 75, 118, 337, 257, 56, 1250, 3578, 27, 10427, 10, 797, 4231, 48, 1402, 295]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified12 : checked pack 701 indices12 = true := by decide +kernel
private theorem range12 (n : ℕ) (hl : 701 ≤ n) (hu : n < 726) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices12 701 verified12 n hl hu

private def indices13 : List ℕ := [152, 2633, 7, 27, 2069, 2753, 18, 3989, 338, 15, 4, 248, 514, 1171, 955, 623, 243, 541, 278, 55, 853, 454, 1514, 223, 125]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified13 : checked pack 726 indices13 = true := by decide +kernel
private theorem range13 (n : ℕ) (hl : 726 ≤ n) (hu : n < 751) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices13 726 verified13 n hl hu

private def indices14 : List ℕ := [18553, 134, 1142, 91, 809, 6, 599, 3449, 38, 178, 1681, 242, 243, 8663, 478, 401, 427, 8, 1193, 19, 2306, 5098, 10181, 57, 599]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified14 : checked pack 751 indices14 = true := by decide +kernel
private theorem range14 (n : ℕ) (hl : 751 ≤ n) (hu : n < 776) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices14 751 verified14 n hl hu

private def indices15 : List ℕ := [863, 542, 1033, 4799, 35, 1096, 263, 78, 21, 8335, 2102, 3671, 359, 27803, 50, 1567, 24, 63, 853, 535, 2554, 9049, 89, 10867, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified15 : checked pack 776 indices15 = true := by decide +kernel
private theorem range15 (n : ℕ) (hl : 776 ≤ n) (hu : n < 801) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices15 776 verified15 n hl hu

private def indices16 : List ℕ := [118, 1637, 16552, 62, 5, 973, 2351, 538, 821, 27, 7369, 26, 2234, 1528, 485, 239, 1691, 3373, 21, 1285, 3793, 353, 2293, 1594, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified16 : checked pack 801 indices16 = true := by decide +kernel
private theorem range16 (n : ℕ) (hl : 801 ≤ n) (hu : n < 826) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices16 801 verified16 n hl hu

private def indices17 : List ℕ := [61, 7517, 10, 3251, 739, 443, 14, 771, 239, 2315, 712, 834, 3691, 14929, 10, 416, 5791, 3911, 8594, 385, 201, 152, 214, 83, 1195]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified17 : checked pack 826 indices17 = true := by decide +kernel
private theorem range17 (n : ℕ) (hl : 826 ≤ n) (hu : n < 851) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices17 826 verified17 n hl hu

private def indices18 : List ℕ := [191, 274, 3517, 45, 89, 223, 3163, 56, 1031, 19, 257, 5711, 17467, 6, 509, 1483, 3989, 139, 200, 59, 217, 486, 863, 89, 125]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified18 : checked pack 851 indices18 = true := by decide +kernel
private theorem range18 (n : ℕ) (hl : 851 ≤ n) (hu : n < 876) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices18 851 verified18 n hl hu

private def indices19 : List ℕ := [2243, 6007, 1063, 2903, 8, 373, 15, 1667, 911, 218, 229, 23929, 191, 363, 59, 72, 883, 5963, 11, 625, 12, 11, 499, 1093, 40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified19 : checked pack 876 indices19 = true := by decide +kernel
private theorem range19 (n : ℕ) (hl : 876 ≤ n) (hu : n < 901) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices19 876 verified19 n hl hu

private def indices20 : List ℕ := [6121, 1439, 38, 1567, 3505, 701, 571, 1663, 269, 35, 2083, 178, 1816, 1979, 45, 5387, 1609, 717, 9437, 10, 2258, 1223, 959, 24, 3299]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified20 : checked pack 901 indices20 = true := by decide +kernel
private theorem range20 (n : ℕ) (hl : 901 ≤ n) (hu : n < 926) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices20 901 verified20 n hl hu

private def indices21 : List ℕ := [4441, 1061, 32, 7207, 278, 267, 1306, 173, 397, 1912, 21, 13451, 31, 10082, 335, 3229, 1667, 1028, 122, 15, 19, 12899, 50, 2963, 445]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified21 : checked pack 926 indices21 = true := by decide +kernel
private theorem range21 (n : ℕ) (hl : 926 ≤ n) (hu : n < 951) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices21 926 verified21 n hl hu

private def indices22 : List ℕ := [3578, 514, 6907, 107, 7489, 3578, 104, 769, 353, 8, 1993, 1259, 669, 16, 2549, 5, 13043, 152, 6866, 2129, 2711, 18, 717, 11813, 275]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified22 : checked pack 951 indices22 = true := by decide +kernel
private theorem range22 (n : ℕ) (hl : 951 ≤ n) (hu : n < 976) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices22 951 verified22 n hl hu

private def indices23 : List ℕ := [36, 128, 194, 472, 15, 243, 2371, 7121, 514, 359, 1031, 201, 623, 19, 24, 5273, 278, 2102, 269, 6385, 227, 5813, 2309, 573, 200]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
private theorem verified23 : checked pack 976 indices23 = true := by decide +kernel
private theorem range23 (n : ℕ) (hl : 976 ≤ n) (hu : n < 1001) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := witnessSound indices23 976 verified23 n hl hu

theorem finite : OMA.R_oeis_a376336_R1_H2_R1.H1 := by
  intro n hn hu
  let k := (n - 401) / 25
  have hk : k < 24 := by dsimp [k]; omega
  have hl : 401 + 25 * k ≤ n := by dsimp [k]; omega
  have hh : n < (401 + 25 * k) + 25 := by dsimp [k]; omega
  interval_cases k
  · exact range0 n hl hh
  · exact range1 n hl hh
  · exact range2 n hl hh
  · exact range3 n hl hh
  · exact range4 n hl hh
  · exact range5 n hl hh
  · exact range6 n hl hh
  · exact range7 n hl hh
  · exact range8 n hl hh
  · exact range9 n hl hh
  · exact range10 n hl hh
  · exact range11 n hl hh
  · exact range12 n hl hh
  · exact range13 n hl hh
  · exact range14 n hl hh
  · exact range15 n hl hh
  · exact range16 n hl hh
  · exact range17 n hl hh
  · exact range18 n hl hh
  · exact range19 n hl hh
  · exact range20 n hl hh
  · exact range21 n hl hh
  · exact range22 n hl hh
  · exact range23 n hl hh

end A376336Finite

theorem OMA.solution : OMA.R_oeis_a376336_R1_H2_R1.H1 := A376336Finite.finite
