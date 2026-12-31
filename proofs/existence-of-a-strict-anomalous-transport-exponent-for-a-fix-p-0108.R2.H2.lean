import OMAReductions.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R2
import Mathlib

/-!
A power-law lower bound for the averaged second moment of a quasiperiodic quantum walk

This proves H2 of the reduction R2: for some a > 0 and all natural numbers n, the
quantity log(1 + moment2 ⌈exp n⌉) is at least a n.
The proof gives constants c > 0 and a = log(4913/3600)/log 60 > 0 such that
moment2 T ≥ c T^a for all large T.

Scope
It does not prove H1 or H3 of that reduction. In particular it does not show
that the transport exponent exists or that it is below 1. No attempt is made to optimize a.

Credit
D. Damanik, J. Fillman and D. C. Ong, Spreading estimates for quantum walks on the
integer lattice via power-law bounds on transfer matrices (2016), derive lower
transport bounds from transfer matrix bounds, for which one spectral parameter is
enough (Theorem 2.1), and apply this to walks with Fibonacci coins in a range of coin
angles (Theorem 7.1). The lower bound in Theorem 7.1 is (p − 3τ − η)/(p(1 + τ)) with τ
at least 16, so it is positive only for p > 3τ + η; here p = 2. The method for transfer matrices
goes back to D. Damanik and S. Tcheremchantsev, Power law bounds on transfer
matrices and quantum dynamics in one dimension (2003). The present proof follows
the same general approach, at one spectral parameter where the solutions are
explicit for these two coins. No priority is claimed.

Outline
At the spectral parameter i, the transfer matrix of a coin exchanges a + ib and
a − ib up to a phase and a factor 1/3 or 2/3 or its inverse. Hence the solutions
grow and decay like 2 to the power ±S(n), with S(n) the alternating sum of w(1), …, w(n).
The shift symmetry of w at Fibonacci numbers gives a linear recursion for the sums
of 4^S and 4^(−S). It bounds them above by a multiple of 42^j up to F_(6j+11), and
below by F_(6j+6)/2 on the sites F_(6j+9) < n ≤ F_(6j+10).
The generating function of the walk, damped at rate d = k/42^j, solves the stationary
equation near i. A flux inequality on the left half-line shows that its data at the
origin are not small, and a perturbation bound carries one explicit profile to the
far window. Truncating at T = 60^j and the Cauchy–Schwarz inequality give
T² moment2 T ≥ c 4913^j. Monotonicity of T · moment2 T covers the other times.
-/

namespace QWLower

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108

lemma alpha_sq : alpha ^ 2 = 1 - alpha := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold alpha
  nlinarith

lemma alpha_bounds : 0.618 < alpha ∧ alpha < 0.6181 := by
  have h1 : (2.236 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 5 < 2.2362 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold alpha
  constructor <;> linarith

lemma alpha_pos : 0 < alpha := by linarith [alpha_bounds.1]

/-- Consecutive Fibonacci numbers approximate the inverse golden ratio. -/
lemma fib_alpha (k : ℕ) :
    (Nat.fib (k + 1) : ℝ) * alpha - Nat.fib k = (-1) ^ k * alpha ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (Nat.fib (k + 1 + 1) : ℝ) = Nat.fib k + Nat.fib (k + 1) := by
      exact_mod_cast Nat.fib_add_two
    rw [h]
    have e : (-1 : ℝ) ^ (k + 1) * alpha ^ (k + 1 + 1) =
        - alpha * ((-1) ^ k * alpha ^ (k + 1)) := by ring
    rw [e, ← ih]
    linear_combination (Nat.fib (k + 1) : ℝ) * alpha_sq

lemma form_ne_zero (m p : ℤ) (hm : m ≠ 0) : m ^ 2 - m * p - p ^ 2 ≠ 0 := by
  intro h
  have h5 : Irrational (Real.sqrt 5) := by
    simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
  have hz : (m + 2 * p) ^ 2 = 5 * m ^ 2 := by linarith
  have hr : ((m : ℝ) + 2 * p) ^ 2 = 5 * (m : ℝ) ^ 2 := by exact_mod_cast hz
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hs : Real.sqrt 5 = |((m : ℝ) + 2 * p) / m| := by
    rw [← Real.sqrt_sq_eq_abs, div_pow, hr, mul_div_assoc, div_self (pow_ne_zero 2 hm'), mul_one]
  apply h5
  refine ⟨|((m : ℚ) + 2 * p) / m|, ?_⟩
  rw [hs]
  push_cast
  rfl

lemma fib_pow_le (k : ℕ) :
    (Nat.fib (k + 4) : ℝ) * alpha ^ (k + 4) ≤ 0.4523 ∧
      (Nat.fib (k + 5) : ℝ) * alpha ^ (k + 5) ≤ 0.4523 := by
  obtain ⟨h1, h2⟩ := alpha_bounds
  have hs := alpha_sq
  induction k with
  | zero =>
    have e4 : alpha ^ 4 = 2 - 3 * alpha := by linear_combination (alpha ^ 2 - alpha + 2) * hs
    have e5 : alpha ^ 5 = 5 * alpha - 3 := by
      linear_combination (alpha ^ 3 - alpha ^ 2 + 2 * alpha - 3) * hs
    have f4 : Nat.fib 4 = 3 := by decide
    have f5 : Nat.fib 5 = 5 := by decide
    simp only [zero_add, f4, f5, e4, e5]
    constructor
    · push_cast; linarith
    · push_cast; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  | succ k ih =>
    refine ⟨by simpa only [show k + 1 + 4 = k + 5 by omega] using ih.2, ?_⟩
    have h : (Nat.fib (k + 1 + 5) : ℝ) = Nat.fib (k + 4) + Nat.fib (k + 5) := by
      exact_mod_cast (Nat.fib_add_two (n := k + 4))
    have e : (Nat.fib (k + 1 + 5) : ℝ) * alpha ^ (k + 1 + 5) =
        (1 - alpha) * ((Nat.fib (k + 4) : ℝ) * alpha ^ (k + 4)) +
          alpha * ((Nat.fib (k + 5) : ℝ) * alpha ^ (k + 5)) := by
      rw [h, ← hs]; ring
    rw [e]
    nlinarith [ih.1, ih.2]

/-- A multiple `m α` with `1 ≤ m ≤ F_(k+4) + 1` is farther than `α^(k+5)` from every integer. -/
lemma far_from_int (k : ℕ) (m p : ℤ) (hm : 1 ≤ m) (hmk : m ≤ Nat.fib (k + 4) + 1) :
    alpha ^ (k + 5) < |(m : ℝ) * alpha - p| := by
  by_contra! hle
  obtain ⟨h1, h2⟩ := alpha_bounds
  have hs := alpha_sq
  have hF := (fib_pow_le k).1
  have hint : (1 : ℝ) ≤ |(m : ℝ) ^ 2 - m * p - p ^ 2| := by
    have := Int.one_le_abs (form_ne_zero m p (by omega))
    exact_mod_cast this
  have hfac : (m : ℝ) ^ 2 - m * p - p ^ 2 =
      ((m : ℝ) * alpha - p) * (m * (1 + alpha) + p) := by
    linear_combination (-(m : ℝ) ^ 2) * hs
  rw [hfac, abs_mul] at hint
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : (m : ℝ) ≤ Nat.fib (k + 4) + 1 := by exact_mod_cast hmk
  set e := alpha ^ (k + 5) with he
  have he0 : 0 < e := pow_pos alpha_pos _
  have he1 : e ≤ 0.0915 := by
    have h5 : e ≤ alpha ^ 5 := pow_le_pow_of_le_one alpha_pos.le (by linarith) (by omega)
    have e5 : alpha ^ 5 = 5 * alpha - 3 := by
      linear_combination (alpha ^ 3 - alpha ^ 2 + 2 * alpha - 3) * hs
    linarith
  have hFe : (Nat.fib (k + 4) : ℝ) * e ≤ 0.4523 * alpha := by
    have : (Nat.fib (k + 4) : ℝ) * e = ((Nat.fib (k + 4) : ℝ) * alpha ^ (k + 4)) * alpha := by
      rw [he]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hF alpha_pos.le
  have hme : (m : ℝ) * e ≤ 0.372 := by nlinarith
  have hb : |(m : ℝ) * (1 + alpha) + p| ≤ m * (1 + 2 * alpha) + e := by
    have := abs_le.1 hle
    rw [abs_le]
    constructor <;> nlinarith
  have := mul_le_mul hle hb (abs_nonneg _) he0.le
  nlinarith

lemma floor_shift (k : ℕ) (m : ℤ) (hm : 1 ≤ m) (hmk : m ≤ Nat.fib (k + 4) + 1) :
    Int.floor (((Nat.fib (k + 5) + m : ℤ) : ℝ) * alpha) =
      Nat.fib (k + 4) + Int.floor ((m : ℝ) * alpha) := by
  rw [Int.floor_eq_iff]
  have hf := fib_alpha (k + 4)
  have h1 := far_from_int k m (Int.floor ((m : ℝ) * alpha)) hm hmk
  have h2 := far_from_int k m (Int.floor ((m : ℝ) * alpha) + 1) hm hmk
  have h3 := Int.floor_le ((m : ℝ) * alpha)
  have h4 := Int.lt_floor_add_one ((m : ℝ) * alpha)
  rw [abs_of_nonneg (by linarith)] at h1
  push_cast at h2 ⊢
  rw [abs_of_neg (by linarith)] at h2
  have he : |(-1 : ℝ) ^ (k + 4) * alpha ^ (k + 4 + 1)| = alpha ^ (k + 5) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos alpha_pos _)]
  have h5 := abs_le.1 he.le
  rw [← hf] at h5
  have e1 : (Nat.fib (k + 4 + 1) : ℝ) = Nat.fib (k + 5) := rfl
  rw [e1] at h5
  constructor <;> linarith [h5.1, h5.2]

/-- The first `F_(k+4)` coins repeat after a shift by `F_(k+5)` sites. -/
lemma fibWord_shift (k : ℕ) (m : ℤ) (hm : 1 ≤ m) (hmk : m ≤ Nat.fib (k + 4)) :
    fibWord (Nat.fib (k + 5) + m) = fibWord m := by
  have a := floor_shift k m hm (by omega)
  have b := floor_shift k (m + 1) (by omega) (by omega)
  unfold fibWord
  rw [add_assoc, a, b]
  ring

lemma fibWord_eq (x a b : ℤ) (h1 : (b : ℝ) ≤ ((x + 1 : ℤ) : ℝ) * alpha)
    (h2 : ((x + 1 : ℤ) : ℝ) * alpha < b + 1) (h3 : (a : ℝ) ≤ (x : ℝ) * alpha)
    (h4 : (x : ℝ) * alpha < a + 1) : fibWord x = b - a := by
  unfold fibWord
  rw [Int.floor_eq_iff.2 ⟨h1, h2⟩, Int.floor_eq_iff.2 ⟨h3, h4⟩]

lemma fibWord_values : fibWord 0 = 0 ∧ fibWord 1 = 1 ∧ fibWord 2 = 0 ∧ fibWord 3 = 1 ∧
    fibWord 4 = 1 ∧ fibWord 5 = 0 := by
  obtain ⟨h1, h2⟩ := alpha_bounds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fibWord_eq 0 0 0] <;> norm_num <;> linarith
  · rw [fibWord_eq 1 0 1] <;> norm_num <;> linarith
  · rw [fibWord_eq 2 1 1] <;> norm_num <;> linarith
  · rw [fibWord_eq 3 1 2] <;> norm_num <;> linarith
  · rw [fibWord_eq 4 2 3] <;> norm_num <;> linarith
  · rw [fibWord_eq 5 3 3] <;> norm_num <;> linarith

lemma fibWord_cases (x : ℤ) : fibWord x = 0 ∨ fibWord x = 1 := by
  obtain ⟨h1, h2⟩ := alpha_bounds
  have a1 := Int.floor_le ((x : ℝ) * alpha)
  have a2 := Int.lt_floor_add_one ((x : ℝ) * alpha)
  have b1 := Int.floor_le (((x + 1 : ℤ) : ℝ) * alpha)
  have b2 := Int.lt_floor_add_one (((x + 1 : ℤ) : ℝ) * alpha)
  have e : ((x + 1 : ℤ) : ℝ) * alpha = x * alpha + alpha := by push_cast; ring
  rw [e] at b1 b2
  unfold fibWord
  rw [e]
  have c1 : Int.floor ((x : ℝ) * alpha) < Int.floor ((x : ℝ) * alpha + alpha) + 1 := by
    exact_mod_cast (show ((Int.floor ((x : ℝ) * alpha) : ℤ) : ℝ) <
      (Int.floor ((x : ℝ) * alpha + alpha) : ℤ) + 1 by linarith)
  have c2 : Int.floor ((x : ℝ) * alpha + alpha) < Int.floor ((x : ℝ) * alpha) + 2 := by
    exact_mod_cast (show ((Int.floor ((x : ℝ) * alpha + alpha) : ℤ) : ℝ) <
      (Int.floor ((x : ℝ) * alpha) : ℤ) + 2 by linarith)
  omega

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

/-- Alternating partial sums of the coin sequence. -/
noncomputable def altSum (n : ℕ) : ℤ :=
  ∑ j ∈ range n, (-1) ^ (j + 1) * fibWord ((j : ℤ) + 1)

lemma altSum_succ (n : ℕ) :
    altSum (n + 1) = altSum n + (-1) ^ (n + 1) * fibWord ((n : ℤ) + 1) :=
  sum_range_succ _ _

lemma altSum_shift (k m : ℕ) (hm : m ≤ Nat.fib (k + 4)) :
    altSum (Nat.fib (k + 5) + m) =
      altSum (Nat.fib (k + 5)) + (-1) ^ Nat.fib (k + 5) * altSum m := by
  induction m with
  | zero => simp [altSum]
  | succ m ih =>
    rw [← add_assoc, altSum_succ, altSum_succ, ih (by omega)]
    have h := fibWord_shift k ((m : ℤ) + 1) (by omega) (by exact_mod_cast hm)
    push_cast
    rw [add_assoc (Nat.fib (k + 5) : ℤ), h]
    ring

/-- Sums of `4^(s S(n))` over `1 ≤ n ≤ F_k`. -/
noncomputable def powSum (s : ℤ) (k : ℕ) : ℝ :=
  ∑ n ∈ range (Nat.fib k), (4 : ℝ) ^ (s * altSum (n + 1))

lemma powSum_nonneg (s : ℤ) (k : ℕ) : 0 ≤ powSum s k :=
  sum_nonneg fun _ _ => by positivity

/-- The part of the sum over the last block. -/
lemma window_eq (s : ℤ) (k : ℕ) :
    ∑ m ∈ range (Nat.fib (k + 4)), (4 : ℝ) ^ (s * altSum (Nat.fib (k + 5) + m + 1)) =
      (4 : ℝ) ^ (s * altSum (Nat.fib (k + 5))) *
        powSum (s * (-1) ^ Nat.fib (k + 5)) (k + 4) := by
  unfold powSum
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [add_assoc, altSum_shift k (m + 1) (by have := mem_range.1 hm; omega),
    ← zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0)]
  congr 1
  ring

lemma powSum_step (s : ℤ) (k : ℕ) :
    powSum s (k + 6) = powSum s (k + 5) + (4 : ℝ) ^ (s * altSum (Nat.fib (k + 5))) *
        powSum (s * (-1) ^ Nat.fib (k + 5)) (k + 4) := by
  rw [← window_eq]
  have h : Nat.fib (k + 6) = Nat.fib (k + 5) + Nat.fib (k + 4) := by
    rw [show k + 6 = k + 4 + 2 by omega, Nat.fib_add_two]; ring_nf
  unfold powSum
  rw [h, sum_range_add]

lemma altSum_fib_step (k : ℕ) :
    altSum (Nat.fib (k + 6)) =
      altSum (Nat.fib (k + 5)) + (-1) ^ Nat.fib (k + 5) * altSum (Nat.fib (k + 4)) := by
  rw [← altSum_shift k _ le_rfl]
  congr 1
  rw [show k + 6 = k + 4 + 2 by omega, Nat.fib_add_two]; ring_nf

lemma sign_step (k : ℕ) :
    (-1 : ℤ) ^ Nat.fib (k + 6) = (-1) ^ Nat.fib (k + 5) * (-1) ^ Nat.fib (k + 4) := by
  rw [← pow_add]
  congr 1
  rw [show k + 6 = k + 4 + 2 by omega, Nat.fib_add_two]; ring_nf

/-- The six-periodic table of signs and alternating sums at Fibonacci numbers. -/
lemma table (j : ℕ) :
    ((-1 : ℤ) ^ Nat.fib (6 * j + 4) = -1 ∧ altSum (Nat.fib (6 * j + 4)) = -2) ∧
    ((-1 : ℤ) ^ Nat.fib (6 * j + 5) = -1 ∧ altSum (Nat.fib (6 * j + 5)) = -1) ∧
    ((-1 : ℤ) ^ Nat.fib (6 * j + 6) = 1 ∧ altSum (Nat.fib (6 * j + 6)) = 1) ∧
    ((-1 : ℤ) ^ Nat.fib (6 * j + 7) = -1 ∧ altSum (Nat.fib (6 * j + 7)) = 0) ∧
    ((-1 : ℤ) ^ Nat.fib (6 * j + 8) = -1 ∧ altSum (Nat.fib (6 * j + 8)) = -1) ∧
    ((-1 : ℤ) ^ Nat.fib (6 * j + 9) = 1 ∧ altSum (Nat.fib (6 * j + 9)) = -1) := by
  have aux (k : ℕ) (h4 : (-1 : ℤ) ^ Nat.fib (k + 4) = -1 ∧ altSum (Nat.fib (k + 4)) = -2)
      (h5 : (-1 : ℤ) ^ Nat.fib (k + 5) = -1 ∧ altSum (Nat.fib (k + 5)) = -1) :
      ((-1 : ℤ) ^ Nat.fib (k + 6) = 1 ∧ altSum (Nat.fib (k + 6)) = 1) ∧
      ((-1 : ℤ) ^ Nat.fib (k + 7) = -1 ∧ altSum (Nat.fib (k + 7)) = 0) ∧
      ((-1 : ℤ) ^ Nat.fib (k + 8) = -1 ∧ altSum (Nat.fib (k + 8)) = -1) ∧
      ((-1 : ℤ) ^ Nat.fib (k + 9) = 1 ∧ altSum (Nat.fib (k + 9)) = -1) ∧
      ((-1 : ℤ) ^ Nat.fib (k + 10) = -1 ∧ altSum (Nat.fib (k + 10)) = -2) ∧
      ((-1 : ℤ) ^ Nat.fib (k + 11) = -1 ∧ altSum (Nat.fib (k + 11)) = -1) := by
    have h6 : (-1 : ℤ) ^ Nat.fib (k + 6) = 1 ∧ altSum (Nat.fib (k + 6)) = 1 := by
      rw [sign_step k, altSum_fib_step k, h4.1, h4.2, h5.1, h5.2]; norm_num
    have h7 : (-1 : ℤ) ^ Nat.fib (k + 7) = -1 ∧ altSum (Nat.fib (k + 7)) = 0 := by
      rw [sign_step (k + 1), altSum_fib_step (k + 1), h5.1, h5.2, h6.1, h6.2]; norm_num
    have h8 : (-1 : ℤ) ^ Nat.fib (k + 8) = -1 ∧ altSum (Nat.fib (k + 8)) = -1 := by
      rw [sign_step (k + 2), altSum_fib_step (k + 2), h6.1, h6.2, h7.1, h7.2]; norm_num
    have h9 : (-1 : ℤ) ^ Nat.fib (k + 9) = 1 ∧ altSum (Nat.fib (k + 9)) = -1 := by
      rw [sign_step (k + 3), altSum_fib_step (k + 3), h7.1, h7.2, h8.1, h8.2]; norm_num
    have h10 : (-1 : ℤ) ^ Nat.fib (k + 10) = -1 ∧ altSum (Nat.fib (k + 10)) = -2 := by
      rw [sign_step (k + 4), altSum_fib_step (k + 4), h8.1, h8.2, h9.1, h9.2]; norm_num
    have h11 : (-1 : ℤ) ^ Nat.fib (k + 11) = -1 ∧ altSum (Nat.fib (k + 11)) = -1 := by
      rw [sign_step (k + 5), altSum_fib_step (k + 5), h9.1, h9.2, h10.1, h10.2]; norm_num
    exact ⟨h6, h7, h8, h9, h10, h11⟩
  induction j with
  | zero =>
    obtain ⟨-, w1, w2, w3, w4, w5⟩ := fibWord_values
    have f4 : Nat.fib 4 = 3 := by decide
    have f5 : Nat.fib 5 = 5 := by decide
    have h4 : (-1 : ℤ) ^ Nat.fib (0 + 4) = -1 ∧ altSum (Nat.fib (0 + 4)) = -2 := by
      simp only [zero_add, f4]
      norm_num [altSum, sum_range_succ, w1, w2, w3]
    have h5 : (-1 : ℤ) ^ Nat.fib (0 + 5) = -1 ∧ altSum (Nat.fib (0 + 5)) = -1 := by
      simp only [zero_add, f5]
      norm_num [altSum, sum_range_succ, w1, w2, w3, w4, w5]
    obtain ⟨h6, h7, h8, h9, -, -⟩ := aux 0 h4 h5
    exact ⟨h4, h5, h6, h7, h8, h9⟩
  | succ j ih =>
    obtain ⟨a4, a5, -⟩ := ih
    obtain ⟨-, -, -, -, h10, h11⟩ := aux (6 * j) a4 a5
    obtain ⟨h6, h7, h8, h9, -, -⟩ := aux (6 * j + 6) h10 h11
    exact ⟨h10, h11, h6, h7, h8, h9⟩

/-- Six steps of the recursion for the pair of sums. -/
lemma six_steps (j : ℕ) :
    let P := fun i => powSum 1 (6 * j + i)
    let Q := fun i => powSum (-1) (6 * j + i)
    (P 6 = P 5 + 1 / 4 * Q 4 ∧ Q 6 = Q 5 + 4 * P 4) ∧
    (P 7 = P 6 + 4 * P 5 ∧ Q 7 = Q 6 + 1 / 4 * Q 5) ∧
    (P 8 = P 7 + Q 6 ∧ Q 8 = Q 7 + P 6) ∧
    (P 9 = P 8 + 1 / 4 * Q 7 ∧ Q 9 = Q 8 + 4 * P 7) ∧
    (P 10 = P 9 + 1 / 4 * P 8 ∧ Q 10 = Q 9 + 4 * Q 8) ∧
    (P 11 = P 10 + 1 / 16 * Q 9 ∧ Q 11 = Q 10 + 16 * P 9) := by
  intro P Q
  obtain ⟨-, h5, h6, h7, h8, h9⟩ := table j
  obtain ⟨h10, -⟩ := table (j + 1)
  have e10 : 6 * (j + 1) + 4 = 6 * j + 5 + 5 := by ring
  rw [e10] at h10
  dsimp only [P, Q]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := powSum_step 1 (6 * j); rw [h5.1, h5.2] at this; norm_num at this ⊢; exact this
  · have := powSum_step (-1) (6 * j); rw [h5.1, h5.2] at this; norm_num at this ⊢; exact this
  · have := powSum_step 1 (6 * j + 1); rw [h6.1, h6.2] at this; norm_num at this ⊢; exact this
  · have := powSum_step (-1) (6 * j + 1); rw [h6.1, h6.2] at this; norm_num at this ⊢; exact this
  · have := powSum_step 1 (6 * j + 2); rw [h7.1, h7.2] at this; norm_num at this ⊢; exact this
  · have := powSum_step (-1) (6 * j + 2); rw [h7.1, h7.2] at this; norm_num at this ⊢; exact this
  · have := powSum_step 1 (6 * j + 3); rw [h8.1, h8.2] at this; norm_num at this ⊢; exact this
  · have := powSum_step (-1) (6 * j + 3); rw [h8.1, h8.2] at this; norm_num at this ⊢; exact this
  · have := powSum_step 1 (6 * j + 4); rw [h9.1, h9.2] at this; norm_num at this ⊢; exact this
  · have := powSum_step (-1) (6 * j + 4); rw [h9.1, h9.2] at this; norm_num at this ⊢; exact this
  · have := powSum_step 1 (6 * j + 5); rw [h10.1, h10.2] at this; norm_num at this ⊢; exact this
  · have := powSum_step (-1) (6 * j + 5); rw [h10.1, h10.2] at this; norm_num at this ⊢; exact this

/-- The sums up to `F_(6j+11)` are at most a constant times `42^j`. -/
lemma powSum_upper : ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
    powSum 1 (6 * j + 11) + powSum (-1) (6 * j + 11) ≤ C * 42 ^ j := by
  let V (j : ℕ) : ℝ := 48 * powSum 1 (6 * j + 4) + 3 * powSum (-1) (6 * j + 4) +
    52 * powSum 1 (6 * j + 5) + 13 * powSum (-1) (6 * j + 5)
  have hV (j : ℕ) : 0 ≤ V j := by
    have a := powSum_nonneg 1 (6 * j + 4)
    have b := powSum_nonneg (-1) (6 * j + 4)
    have c := powSum_nonneg 1 (6 * j + 5)
    have d := powSum_nonneg (-1) (6 * j + 5)
    dsimp only [V]; positivity
  have step (j : ℕ) : V (j + 1) ≤ 42 * V j := by
    have a := powSum_nonneg 1 (6 * j + 4)
    have b := powSum_nonneg (-1) (6 * j + 4)
    have c := powSum_nonneg 1 (6 * j + 5)
    have d := powSum_nonneg (-1) (6 * j + 5)
    obtain ⟨h6, h7, h8, h9, h10, h11⟩ := six_steps j
    dsimp only [V]
    rw [show 6 * (j + 1) + 4 = 6 * j + 10 by ring, show 6 * (j + 1) + 5 = 6 * j + 11 by ring]
    linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2]
  have bd (j : ℕ) : V j ≤ V 0 * 42 ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; linarith [step j]
  refine ⟨42 * V 0 + 1, by linarith [hV 0], fun j => ?_⟩
  have h := bd (j + 1)
  have a := powSum_nonneg 1 (6 * (j + 1) + 4)
  have b := powSum_nonneg (-1) (6 * (j + 1) + 4)
  have c := powSum_nonneg 1 (6 * (j + 1) + 5)
  have d := powSum_nonneg (-1) (6 * (j + 1) + 5)
  dsimp only [V] at h
  rw [show 6 * (j + 1) + 5 = 6 * j + 11 by ring] at h c d
  have hp : (0 : ℝ) < 42 ^ j := by positivity
  rw [pow_succ] at h
  dsimp only [V]
  nlinarith

lemma powSum_add_ge (k : ℕ) : 2 * (Nat.fib k : ℝ) ≤ powSum 1 k + powSum (-1) k := by
  unfold powSum
  rw [← sum_add_distrib]
  have : ∀ n ∈ range (Nat.fib k), (2 : ℝ) ≤
      (4 : ℝ) ^ (1 * altSum (n + 1)) + (4 : ℝ) ^ (-1 * altSum (n + 1)) := by
    intro n _
    rw [one_mul, neg_one_mul, zpow_neg]
    have hp : (0 : ℝ) < (4 : ℝ) ^ altSum (n + 1) := by positivity
    have hi := mul_inv_cancel₀ hp.ne'
    have hq := inv_pos.2 hp
    nlinarith [sq_nonneg ((4 : ℝ) ^ altSum (n + 1) - ((4 : ℝ) ^ altSum (n + 1))⁻¹)]
  have h := sum_le_sum this
  simp only [sum_const, card_range, nsmul_eq_mul] at h
  linarith

/-- On the window of sites after `F_(6j+9)`, both weights have a large sum. -/
lemma window_lower (j : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (1 / 2 : ℝ) * Nat.fib (6 * j + 6) ≤
      ∑ m ∈ range (Nat.fib (6 * j + 8)),
        (4 : ℝ) ^ (s * altSum (Nat.fib (6 * j + 9) + m + 1)) := by
  have h := window_eq s (6 * j + 4)
  obtain ⟨-, -, -, -, -, h9⟩ := table j
  rw [show 6 * j + 4 + 5 = 6 * j + 9 by ring, show 6 * j + 4 + 4 = 6 * j + 8 by ring,
    h9.1, h9.2, mul_one] at h
  rw [h]
  have g := powSum_add_ge (6 * j + 6)
  have a := powSum_nonneg 1 (6 * j + 6)
  have b := powSum_nonneg (-1) (6 * j + 6)
  have c := powSum_nonneg 1 (6 * j + 5)
  have d := powSum_nonneg (-1) (6 * j + 5)
  obtain ⟨-, h7, h8, -⟩ := six_steps j
  rcases hs with rfl | rfl
  · norm_num
    linarith [h7.1, h7.2, h8.1, h8.2]
  · norm_num
    linarith [h7.1, h7.2, h8.1, h8.2]

lemma fib_six (k : ℕ) : Nat.fib (k + 6) = 8 * Nat.fib (k + 1) + 5 * Nat.fib k := by
  have h (n : ℕ) : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have := h k; have := h (k + 1); have := h (k + 2); have := h (k + 3); have := h (k + 4)
  simp only [add_assoc] at *
  norm_num at *
  omega

lemma fib_ge (j i : ℕ) (hi : 6 ≤ i) : 17 ^ j ≤ Nat.fib (6 * j + i) := by
  induction j with
  | zero =>
    rw [pow_zero, Nat.mul_zero, Nat.zero_add]
    exact Nat.fib_pos.2 (by omega)
  | succ j ih =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hi
    have h1 := fib_six (6 * j + (6 + l))
    have h (n : ℕ) : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have a1 := h (6 * j + 5 + l)
    have a2 := h (6 * j + 4 + l)
    have a3 := h (6 * j + 3 + l)
    have a4 := h (6 * j + 2 + l)
    rw [show 6 * (j + 1) + (6 + l) = 6 * j + (6 + l) + 6 by ring, h1, pow_succ]
    ring_nf at *
    omega

lemma fib_le (j i : ℕ) : Nat.fib (6 * j + i) ≤ 64 ^ j * 2 ^ i := by
  have h (n : ℕ) : Nat.fib n ≤ 2 ^ n ∧ Nat.fib (n + 1) ≤ 2 ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have a : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      rw [show n + 1 + 1 = n + 2 by ring, a, pow_succ, pow_succ]
      have b := ih.1
      have c := ih.2
      rw [pow_succ] at c
      omega
  have h1 := (h (6 * j + i)).1
  rwa [pow_add, pow_mul, show 2 ^ 6 = 64 by norm_num] at h1

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

lemma coin_cases (x : ℤ) : (coinU x = 3 / 5 ∧ coinV x = 4 / 5 ∧ fibWord x = 0) ∨
    (coinU x = 12 / 13 ∧ coinV x = 5 / 13 ∧ fibWord x = 1) := by
  rcases fibWord_cases x with h | h
  · left; simp [coinU, coinV, h]
  · right; simp [coinU, coinV, h]

lemma stateAt_succ (t : ℕ) : stateAt (t + 1) = walkStep (stateAt t) := by
  unfold stateAt
  rw [Function.iterate_succ_apply']

lemma stateAt_zero : stateAt 0 = initState := rfl

/-- After `t` steps the walk is supported in `[-t, t]`. -/
lemma stateAt_support (t : ℕ) : ∀ x : ℤ, (t : ℤ) < |x| → stateAt t x = 0 := by
  induction t with
  | zero =>
    intro x hx
    have : x ≠ 0 := by rintro rfl; simp at hx
    simp [stateAt_zero, initState, this]
  | succ t ih =>
    intro x hx
    push_cast at hx
    have h1 : stateAt t (x - 1) = 0 := ih _ (by
      have := abs_sub_abs_le_abs_sub x (x - 1)
      rw [show x - (x - 1) = 1 by ring, abs_one] at this
      omega)
    have h2 : stateAt t (x + 1) = 0 := ih _ (by
      have := abs_sub_abs_le_abs_sub x (x + 1)
      rw [show x - (x + 1) = -1 by ring, abs_neg, abs_one] at this
      omega)
    rw [stateAt_succ]
    simp [walkStep, h1, h2]

lemma probAt_nonneg (t : ℕ) (x : ℤ) : 0 ≤ probAt t x :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

lemma probAt_support (t : ℕ) (x : ℤ) (hx : (t : ℤ) < |x|) : probAt t x = 0 := by
  simp [probAt, stateAt_support t x hx]

lemma coin_norm (x : ℤ) (a b : ℂ) :
    Complex.normSq (coinU x * a + coinV x * b) + Complex.normSq (-coinV x * a + coinU x * b) =
      Complex.normSq a + Complex.normSq b := by
  rcases coin_cases x with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rw [h1, h2] <;>
    simp [Complex.normSq_apply] <;> ring

/-- Total probability is one. -/
lemma probAt_hasSum (t : ℕ) : HasSum (probAt t) 1 := by
  induction t with
  | zero =>
    have h : probAt 0 = fun x => if x = 0 then 1 else 0 := by
      funext x
      by_cases hx : x = 0 <;> simp [probAt, stateAt_zero, initState, hx]
    rw [h]
    exact hasSum_ite_eq 0 1
  | succ t ih =>
    let f (x : ℤ) : ℝ :=
      Complex.normSq (coinU x * (stateAt t x).1 + coinV x * (stateAt t x).2)
    let g (x : ℤ) : ℝ :=
      Complex.normSq (-coinV x * (stateAt t x).1 + coinU x * (stateAt t x).2)
    have hfg (x : ℤ) : f x + g x = probAt t x := coin_norm x _ _
    have hf : Summable f := Summable.of_nonneg_of_le (fun _ => Complex.normSq_nonneg _)
      (fun x => by rw [← hfg x]; exact le_add_of_nonneg_right (Complex.normSq_nonneg _))
      ih.summable
    have hg : Summable g := Summable.of_nonneg_of_le (fun _ => Complex.normSq_nonneg _)
      (fun x => by rw [← hfg x]; exact le_add_of_nonneg_left (Complex.normSq_nonneg _))
      ih.summable
    have hs : (∑' x, f x) + ∑' x, g x = 1 := by
      have h := hf.hasSum.add hg.hasSum
      simp only [hfg] at h
      exact h.unique ih
    have hf' := (Equiv.subRight (1 : ℤ)).hasSum_iff.2 hf.hasSum
    have hg' := (Equiv.addRight (1 : ℤ)).hasSum_iff.2 hg.hasSum
    have h := hf'.add hg'
    rw [hs] at h
    convert h using 1
    funext x
    simp [probAt, stateAt_succ, walkStep, f, g]

lemma probAt_le_one (t : ℕ) (x : ℤ) : probAt t x ≤ 1 :=
  le_hasSum (probAt_hasSum t) x fun y _ => probAt_nonneg t y

lemma state_norm_le (t : ℕ) (x : ℤ) : ‖(stateAt t x).1‖ ≤ 1 ∧ ‖(stateAt t x).2‖ ≤ 1 := by
  have h := probAt_le_one t x
  unfold probAt at h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  constructor <;> nlinarith [norm_nonneg (stateAt t x).1, norm_nonneg (stateAt t x).2]

lemma second_moment_summable (t : ℕ) :
    Summable fun x : ℤ => (x : ℝ) ^ 2 * probAt t x := by
  refine summable_of_ne_finset_zero (s := Icc (-(t : ℤ)) t) fun x hx => ?_
  rw [probAt_support t x, mul_zero]
  by_contra! h
  exact hx (mem_Icc.2 (abs_le.1 h))

/-- A finite window at distance at least `R` bounds the second moment from below. -/
lemma window_le_moment (T : ℕ) (hT : 0 < T) (R : ℝ) (hR : 0 < R) (W : Finset ℤ)
    (hW : ∀ x ∈ W, R ≤ x) :
    R ^ 2 * ∑ t ∈ range (T + 1), ∑ x ∈ W, probAt t x ≤ T * moment2 T := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have e : (T : ℝ) * moment2 T = ∑ t ∈ Icc 1 T, ∑' x : ℤ, ((x : ℝ) ^ 2) * probAt t x := by
    unfold moment2; field_simp
  have h0 : ∑ x ∈ W, probAt 0 x = 0 := by
    refine sum_eq_zero fun x hx => probAt_support 0 x ?_
    have h1 : (0 : ℝ) < x := hR.trans_le (hW x hx)
    have h2 : (0 : ℤ) < x := by exact_mod_cast h1
    simpa using h2.ne'
  have hr : ∑ t ∈ range (T + 1), ∑ x ∈ W, probAt t x =
      ∑ t ∈ Icc 1 T, ∑ x ∈ W, probAt t x := by
    have hI : Icc 1 T = Ico (0 + 1) (T + 1) := by ext i; simp only [mem_Icc, mem_Ico]; omega
    rw [sum_range_succ', h0, add_zero, hI, range_eq_Ico]
    exact Finset.sum_Ico_add' (fun t => ∑ x ∈ W, probAt t x) 0 T 1
  rw [e, hr, mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [mul_sum]
  refine le_trans (sum_le_sum fun x hx => ?_)
    ((second_moment_summable t).sum_le_tsum W fun x _ =>
      mul_nonneg (sq_nonneg _) (probAt_nonneg t x))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le (hW x hx) 2) (probAt_nonneg t x)

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset Filter Topology

/-- The damped phase `-i (1 - d)`. -/
noncomputable def phase (d : ℝ) : ℂ := -Complex.I * ((1 - d : ℝ) : ℂ)

lemma phase_norm {d : ℝ} (h1 : d ≤ 1 / 2) : ‖phase d‖ = 1 - d := by
  rw [phase, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]

/-- Damped generating functions of the two components of the walk. -/
noncomputable def genP (d : ℝ) (x : ℤ) : ℂ := ∑' t : ℕ, phase d ^ t * (stateAt t x).1
noncomputable def genM (d : ℝ) (x : ℤ) : ℂ := ∑' t : ℕ, phase d ^ t * (stateAt t x).2

section
variable {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1 / 2)
include h0 h1

lemma summable_of_bdd (a : ℕ → ℂ) (ha : ∀ t, ‖a t‖ ≤ 1) :
    Summable fun t => phase d ^ t * a t := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (r := 1 - d) (by linarith) (by linarith)) fun t => ?_
  rw [norm_mul, norm_pow, phase_norm h1]
  exact mul_le_of_le_one_right (pow_nonneg (by linarith) _) (ha t)

lemma tail_bound (a : ℕ → ℂ) (ha : ∀ t, ‖a t‖ ≤ 1) (n : ℕ) :
    ‖(∑' t, phase d ^ t * a t) - ∑ t ∈ range n, phase d ^ t * a t‖ ≤ (1 - d) ^ n / d := by
  have hs := summable_of_bdd h0 h1 a ha
  rw [← hs.sum_add_tsum_nat_add n, add_sub_cancel_left]
  have hg := (hasSum_geometric_of_lt_one (r := 1 - d) (by linarith) (by linarith)).mul_left
    ((1 - d) ^ n)
  rw [show (1 - d) ^ n * (1 - (1 - d))⁻¹ = (1 - d) ^ n / d by
    rw [div_eq_mul_inv]; congr 2; ring] at hg
  refine tsum_of_norm_bounded hg fun t => ?_
  rw [norm_mul, norm_pow, phase_norm h1, add_comm, pow_add]
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg (by linarith) _)
    (pow_nonneg (by linarith) _)) (ha _)

lemma genP_step (x : ℤ) : genP d x = (if x = 0 then 1 else 0) +
    phase d * (coinU (x - 1) * genP d (x - 1) + coinV (x - 1) * genM d (x - 1)) := by
  have s := summable_of_bdd h0 h1 _ fun t => (state_norm_le t x).1
  have s1 := summable_of_bdd h0 h1 _ fun t => (state_norm_le t (x - 1)).1
  have s2 := summable_of_bdd h0 h1 _ fun t => (state_norm_le t (x - 1)).2
  unfold genP genM
  rw [s.tsum_eq_zero_add]
  congr 1
  · by_cases hx : x = 0 <;> simp [stateAt_zero, initState, hx]
  · rw [← tsum_mul_left, ← tsum_mul_left, ← (s1.mul_left _).tsum_add (s2.mul_left _),
      ← tsum_mul_left]
    refine tsum_congr fun t => ?_
    rw [stateAt_succ, walkStep]
    ring

lemma genM_step (x : ℤ) : genM d x =
    phase d * (-coinV (x + 1) * genP d (x + 1) + coinU (x + 1) * genM d (x + 1)) := by
  have s := summable_of_bdd h0 h1 _ fun t => (state_norm_le t x).2
  have s1 := summable_of_bdd h0 h1 _ fun t => (state_norm_le t (x + 1)).1
  have s2 := summable_of_bdd h0 h1 _ fun t => (state_norm_le t (x + 1)).2
  unfold genP genM
  rw [s.tsum_eq_zero_add]
  have hz : phase d ^ 0 * (stateAt 0 x).2 = 0 := by
    by_cases hx : x = 0 <;> simp [stateAt_zero, initState, hx]
  rw [hz, zero_add, ← tsum_mul_left, ← tsum_mul_left,
    ← (s1.mul_left _).tsum_add (s2.mul_left _), ← tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [stateAt_succ, walkStep]
  ring

lemma genP_decay (n : ℕ) : ‖genP d (-(n : ℤ))‖ ≤ (1 - d) ^ n / d := by
  have h := tail_bound h0 h1 _ (fun t => (state_norm_le t (-(n : ℤ))).1) n
  rw [sum_eq_zero, sub_zero] at h
  · exact h
  · intro t ht
    rw [stateAt_support t]
    · simp
    · rw [abs_neg, Nat.abs_cast]; exact_mod_cast mem_range.1 ht

/-- No net flux comes back from the left half-line. -/
lemma left_flux : ‖genP d 0 - 1‖ ≤ ‖genM d (-1)‖ := by
  have key (x : ℤ) : ‖genP d (x + 1) - (if x + 1 = 0 then 1 else 0)‖ ^ 2 +
      ‖genM d (x - 1)‖ ^ 2 ≤ ‖genP d x‖ ^ 2 + ‖genM d x‖ ^ 2 := by
    rw [genP_step h0 h1 (x + 1), genM_step h0 h1 (x - 1), add_sub_cancel_left,
      show x + 1 - 1 = x by ring, show x - 1 + 1 = x by ring, norm_mul, norm_mul, mul_pow,
      mul_pow, ← mul_add, phase_norm h1, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, coin_norm, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by linarith) (by linarith))
  have hn (n : ℕ) : ‖genP d 0 - 1‖ ^ 2 - ‖genM d (-1)‖ ^ 2 ≤
      ‖genP d (-((n + 1 : ℕ) : ℤ))‖ ^ 2 - ‖genM d (-((n + 1 : ℕ) : ℤ) - 1)‖ ^ 2 := by
    induction n with
    | zero =>
      have h := key (-1)
      norm_num at h ⊢
      linarith
    | succ n ih =>
      have h := key (-((n + 1 + 1 : ℕ) : ℤ))
      have e : -((n + 1 + 1 : ℕ) : ℤ) + 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e, if_neg (by push_cast; omega), sub_zero] at h
      have e' : -((n + 1 + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [← e'] at ih
      linarith
  have ht : Tendsto (fun n : ℕ => ((1 - d) ^ (n + 1) / d) ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - d) (by linarith)
      (by linarith)).comp (tendsto_add_atTop_nat 1)
    simpa using (h.div_const d).pow 2
  have h := ge_of_tendsto' ht fun n => (hn n).trans ((sub_le_self _ (sq_nonneg _)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (genP_decay h0 h1 (n + 1)) 2))
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

/-- The data entering the right half-line cannot be small. -/
lemma right_data : 1 / 11 ≤ max ‖genP d 1‖ ‖genM d 0‖ := by
  have hl := left_flux h0 h1
  have hp := genP_step h0 h1 1
  have hm := genM_step h0 h1 (-1)
  obtain ⟨c1, c2⟩ : coinU 0 = 3 / 5 ∧ coinV 0 = 4 / 5 := by
    simp [coinU, coinV, fibWord_values.1]
  norm_num [c1, c2] at hp hm
  have hr := phase_norm (d := d) h1
  set a := genP d 1
  set b := genM d 0
  set y := genP d 0
  have e1 : (1 - d) * ‖3 * y + 4 * b‖ = 5 * ‖a‖ := by
    rw [← hr, ← norm_mul]
    have : phase d * (3 * y + 4 * b) = 5 * a := by rw [hp]; ring
    rw [this, norm_mul]; norm_num
  have e2 : ‖genM d (-1)‖ ≤ ‖y‖ + ‖b‖ := by
    rw [hm, norm_mul, hr]
    have : ‖-(4 / 5 * y) + 3 / 5 * b‖ ≤ ‖y‖ + ‖b‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_mul, norm_mul]
      norm_num
      linarith [norm_nonneg y, norm_nonneg b]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans this
  have e3 : 3 * ‖y‖ ≤ ‖3 * y + 4 * b‖ + 4 * ‖b‖ := by
    have h := norm_sub_le (3 * y + 4 * b) (4 * b)
    rw [add_sub_cancel_right, norm_mul, norm_mul] at h
    norm_num at h
    exact h
  have e4 : 1 ≤ ‖y‖ + ‖y - 1‖ := by
    have h := norm_sub_le y (y - 1)
    rwa [show y - (y - 1) = 1 by ring, norm_one] at h
  have m1 := le_max_left ‖a‖ ‖b‖
  have m2 := le_max_right ‖a‖ ‖b‖
  have e5 : ‖3 * y + 4 * b‖ ≤ 10 * ‖a‖ := by nlinarith [norm_nonneg (3 * y + 4 * b)]
  linarith

end

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

/-- A small perturbation of two constant sequences keeps the larger one large. -/
lemma pert_stable (c1 c2 : ℕ → ℂ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (h1 : ∀ n, ‖c1 (n + 1) - c1 n‖ ≤ g n * max ‖c1 n‖ ‖c2 n‖)
    (h2 : ∀ n, ‖c2 (n + 1) - c2 n‖ ≤ g n * max ‖c1 n‖ ‖c2 n‖)
    (N : ℕ) (hN : ∑ n ∈ range N, g n ≤ 1 / 4) :
    (∀ n ≤ N, max ‖c1 0‖ ‖c2 0‖ / 2 ≤ ‖c1 n‖) ∨
      (∀ n ≤ N, max ‖c1 0‖ ‖c2 0‖ / 2 ≤ ‖c2 n‖) := by
  set m := max ‖c1 0‖ ‖c2 0‖ with hm
  have m0 : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
  have part (n : ℕ) (hn : n ≤ N) : ∑ i ∈ range n, g i ≤ 1 / 4 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono hn) fun i _ _ => hg i).trans hN
  have key (n : ℕ) (hn : n ≤ N) : ‖c1 n - c1 0‖ ≤ 2 * m * ∑ i ∈ range n, g i ∧
      ‖c2 n - c2 0‖ ≤ 2 * m * ∑ i ∈ range n, g i := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih (by omega)
      have p := part n (by omega)
      have b1 : ‖c1 n‖ ≤ 2 * m := by
        have := norm_le_insert' (c1 n) (c1 0)
        have := le_max_left ‖c1 0‖ ‖c2 0‖
        nlinarith
      have b2 : ‖c2 n‖ ≤ 2 * m := by
        have := norm_le_insert' (c2 n) (c2 0)
        have := le_max_right ‖c1 0‖ ‖c2 0‖
        nlinarith
      have b := mul_le_mul_of_nonneg_left (max_le b1 b2) (hg n)
      rw [sum_range_succ]
      constructor
      · have := norm_sub_le_norm_sub_add_norm_sub (c1 (n + 1)) (c1 n) (c1 0)
        linarith [h1 n]
      · have := norm_sub_le_norm_sub_add_norm_sub (c2 (n + 1)) (c2 n) (c2 0)
        linarith [h2 n]
  rcases le_total ‖c2 0‖ ‖c1 0‖ with h | h
  · left
    intro n hn
    have e : m = ‖c1 0‖ := max_eq_left h
    have := (key n hn).1
    have := part n hn
    have := norm_sub_norm_le (c1 0) (c1 n)
    rw [norm_sub_rev] at this
    nlinarith
  · right
    intro n hn
    have e : m = ‖c2 0‖ := max_eq_right h
    have := (key n hn).2
    have := part n hn
    have := norm_sub_norm_le (c2 0) (c2 n)
    rw [norm_sub_rev] at this
    nlinarith

/-- One transfer step at the phase `-i r`, in the coordinates `a + i b`, `a - i b`. -/
lemma transfer_step {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1 / 2) (u v q : ℝ)
    (hu : 3 / 5 ≤ u) (huv : u ^ 2 + v ^ 2 = 1) (hq : q * u = 1 - v) (hq0 : 0 < q)
    (a b a' b' y : ℂ) (ha : a' = phase d * (u * a + v * y)) (hb : b = phase d * (-v * a + u * y))
    (hy : b' = y) :
    ‖(a' + Complex.I * b') + Complex.I * q * (a - Complex.I * b)‖ ≤
        10 / 3 * d * (‖a + Complex.I * b‖ + ‖a - Complex.I * b‖) ∧
      ‖(a' - Complex.I * b') + Complex.I * (q⁻¹ : ℝ) * (a + Complex.I * b)‖ ≤
        10 / 3 * d * (‖a + Complex.I * b‖ + ‖a - Complex.I * b‖) := by
  subst hy
  have u0 : 0 < u := by linarith
  have r0 : 0 < 1 - d := by linarith
  have uc : (u : ℂ) ≠ 0 := by exact_mod_cast u0.ne'
  have rc : ((1 - d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  let k : ℝ := d / (1 - d)
  have k0 : 0 ≤ k := div_nonneg h0.le r0.le
  have k1 : k ≤ 2 * d := by
    dsimp only [k]; rw [div_le_iff₀ r0]; nlinarith
  have kr : (1 + k) * (1 - d) = 1 := by dsimp only [k]; field_simp; ring
  have krc : (1 + (k : ℂ)) * ((1 - d : ℝ) : ℂ) = 1 := by exact_mod_cast kr
  have qi : q⁻¹ * u = 1 + v := by
    have : q * (1 + v) = u := by
      have h : u * (q * (1 + v)) = u * u := by
        rw [← mul_assoc, mul_comm u q, hq]; nlinarith
      exact mul_left_cancel₀ u0.ne' h
    rw [inv_mul_eq_iff_eq_mul₀ hq0.ne']; exact this.symm
  have qc : (q : ℂ) * u = 1 - v := by exact_mod_cast hq
  have qic : ((q⁻¹ : ℝ) : ℂ) * u = 1 + v := by exact_mod_cast qi
  have huvc : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 = 1 := by exact_mod_cast huv
  have hb2 : (u : ℂ) * b' = v * a + Complex.I * (1 + k) * b := by
    rw [hb, phase]
    linear_combination (-(1 + (k : ℂ)) * ((1 - d : ℝ) : ℂ) * (v * a - u * b')) * I2 +
      (v * a - u * b') * krc
  have ha2 : (u : ℂ) * a' = -Complex.I * (1 - d) * a + v * b := by
    rw [ha, hb, phase]
    push_cast
    linear_combination (-Complex.I * (1 - (d : ℂ)) * a) * huvc
  have na : ‖a‖ ≤ (‖a + Complex.I * b‖ + ‖a - Complex.I * b‖) / 2 := by
    have h := norm_add_le (a + Complex.I * b) (a - Complex.I * b)
    rw [show a + Complex.I * b + (a - Complex.I * b) = 2 * a by ring, norm_mul] at h
    norm_num at h; linarith
  have nb : ‖b‖ ≤ (‖a + Complex.I * b‖ + ‖a - Complex.I * b‖) / 2 := by
    have h := norm_sub_le (a + Complex.I * b) (a - Complex.I * b)
    rw [show a + Complex.I * b - (a - Complex.I * b) = 2 * Complex.I * b by ring, norm_mul,
      norm_mul, Complex.norm_I] at h
    norm_num at h; linarith
  have fin (z : ℂ) (hz : ‖(u : ℂ) * z‖ ≤ d * ‖a‖ + k * ‖b‖) :
      ‖z‖ ≤ 10 / 3 * d * (‖a + Complex.I * b‖ + ‖a - Complex.I * b‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos u0] at hz
    have e1 : 3 / 5 * ‖z‖ ≤ u * ‖z‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    have e2 : k * ‖b‖ ≤ 2 * d * ‖b‖ := mul_le_mul_of_nonneg_right k1 (norm_nonneg _)
    have e3 := mul_le_mul_of_nonneg_left na h0.le
    have e4 := mul_le_mul_of_nonneg_left nb h0.le
    have e5 : 0 ≤ d * (‖a + Complex.I * b‖ + ‖a - Complex.I * b‖) := by positivity
    nlinarith
  constructor
  · apply fin
    have e : (u : ℂ) * ((a' + Complex.I * b') + Complex.I * q * (a - Complex.I * b)) =
        Complex.I * d * a - k * b := by
      linear_combination ha2 + Complex.I * hb2 + (Complex.I * (a - Complex.I * b)) * qc +
        (k * b + v * b) * I2
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    simp [abs_of_pos h0, abs_of_nonneg k0]
  · apply fin
    have e : (u : ℂ) * ((a' - Complex.I * b') + Complex.I * (q⁻¹ : ℝ) * (a + Complex.I * b)) =
        Complex.I * d * a + k * b := by
      linear_combination ha2 - Complex.I * hb2 + (Complex.I * (a + Complex.I * b)) * qic +
        (-k * b + v * b) * I2
    rw [e]
    refine (norm_add_le _ _).trans ?_
    simp [abs_of_pos h0, abs_of_nonneg k0]

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

/-- Weight of one explicit branch after `n` coins. -/
noncomputable def wt (n : ℕ) : ℝ := (2 : ℝ) ^ altSum n * (if Even n then 1 else 3)

noncomputable def brX (d : ℝ) (n : ℕ) : ℂ :=
  genP d ((n : ℤ) + 1) + (-1) ^ n * Complex.I * genM d n
noncomputable def brY (d : ℝ) (n : ℕ) : ℂ :=
  genP d ((n : ℤ) + 1) - (-1) ^ n * Complex.I * genM d n

lemma wt_pos (n : ℕ) : 0 < wt n := by
  unfold wt; split_ifs <;> positivity

lemma four_eq (n : ℕ) : (4 : ℝ) ^ altSum n = ((2 : ℝ) ^ altSum n) ^ 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_zpow, sq]

lemma wt_sq (n : ℕ) : (4 : ℝ) ^ altSum n ≤ wt n ^ 2 ∧ wt n ^ 2 ≤ 9 * (4 : ℝ) ^ altSum n := by
  have h := four_eq n
  have p : (0 : ℝ) < (4 : ℝ) ^ altSum n := by positivity
  unfold wt
  split_ifs
  · rw [mul_one, ← h]; constructor <;> linarith
  · rw [mul_pow, ← h]; constructor <;> linarith

lemma branch_step {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1 / 2) (n : ℕ) :
    ∃ ρ : ℝ, 1 / 3 ≤ ρ ∧ ρ ≤ 3 ∧ wt (n + 1) = ρ * wt n ∧
      ‖brX d (n + 1) + Complex.I * ρ * brX d n‖ ≤ 10 / 3 * d * (‖brX d n‖ + ‖brY d n‖) ∧
      ‖brY d (n + 1) + Complex.I * (ρ⁻¹ : ℝ) * brY d n‖ ≤
        10 / 3 * d * (‖brX d n‖ + ‖brY d n‖) := by
  have e1 := genP_step h0 h1 ((n : ℤ) + 1 + 1)
  have e2 := genM_step h0 h1 (n : ℤ)
  rw [if_neg (by omega), zero_add, add_sub_cancel_right] at e1
  obtain ⟨u, v, q, cu, cv, hu, huv, hqu, hq1, hq2, hw⟩ : ∃ u v q : ℝ,
      coinU ((n : ℤ) + 1) = u ∧ coinV ((n : ℤ) + 1) = v ∧ 3 / 5 ≤ u ∧ u ^ 2 + v ^ 2 = 1 ∧
      q * u = 1 - v ∧ 1 / 3 ≤ q ∧ q ≤ 2 / 3 ∧ (2 : ℝ) ^ fibWord ((n : ℤ) + 1) = 3 * q := by
    rcases coin_cases ((n : ℤ) + 1) with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact ⟨3 / 5, 4 / 5, 1 / 3, by rw [a]; push_cast; rfl, by rw [b]; push_cast; rfl,
        by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [c]; norm_num⟩
    · exact ⟨12 / 13, 5 / 13, 2 / 3, by rw [a]; push_cast; rfl, by rw [b]; push_cast; rfl,
        by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [c]; norm_num⟩
  have q0 : 0 < q := by linarith
  rw [cu, cv] at e1 e2
  obtain ⟨t1, t2⟩ := transfer_step h0 h1 u v q hu huv hqu q0 _ _ _ _ _ e1 e2 rfl
  have w2 : (2 : ℝ) ^ (altSum (n + 1)) =
      2 ^ altSum n * (2 : ℝ) ^ ((-1) ^ (n + 1) * fibWord ((n : ℤ) + 1)) := by
    rw [altSum_succ, zpow_add₀ (by norm_num)]
  have c1 : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
  rcases Nat.even_or_odd n with hn | hn
  · have hn' : ¬ Even (n + 1) := by rw [Nat.even_add_one]; simpa using hn
    refine ⟨q⁻¹, ?_, ?_, ?_, ?_, ?_⟩
    · rw [le_inv_comm₀ (by norm_num) q0]; linarith
    · rw [inv_le_comm₀ q0 (by norm_num)]; linarith
    · unfold wt
      rw [w2, if_pos hn, if_neg hn', (hn.add_one).neg_one_pow, neg_one_mul, zpow_neg, hw]
      field_simp
    · unfold brX brY
      rw [hn.neg_one_pow, (hn.add_one).neg_one_pow, c1]
      convert t2 using 2 <;> ring_nf
    · unfold brX brY
      rw [hn.neg_one_pow, (hn.add_one).neg_one_pow, c1, inv_inv]
      convert t1 using 2 <;> ring_nf
  · have hn' : Even (n + 1) := hn.add_one
    have hn2 : ¬ Even n := Nat.not_even_iff_odd.2 hn
    refine ⟨q, hq1, by linarith, ?_, ?_, ?_⟩
    · unfold wt
      rw [w2, if_pos hn', if_neg hn2, hn'.neg_one_pow, one_mul, hw]
      ring
    · unfold brX brY
      rw [hn.neg_one_pow, hn'.neg_one_pow, c1]
      convert t1 using 2 <;> ring_nf
    · unfold brX brY
      rw [hn.neg_one_pow, hn'.neg_one_pow, c1]
      convert t2 using 2 <;> ring_nf

lemma gauge_one (n : ℕ) (x y : ℂ) {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    Complex.I ^ (n + 1) * y * ((r * W)⁻¹ : ℝ) - Complex.I ^ n * x * (W⁻¹ : ℝ) =
      Complex.I ^ (n + 1) * (y + Complex.I * r * x) * ((r * W)⁻¹ : ℝ) := by
  have rc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have wc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp
  linear_combination (-(Complex.I ^ n) * x * r) * I2

lemma gauge_two (n : ℕ) (x y : ℂ) {r W : ℝ} (hr : 0 < r) :
    Complex.I ^ (n + 1) * y * (r * W : ℝ) - Complex.I ^ n * x * (W : ℝ) =
      Complex.I ^ (n + 1) * (y + Complex.I * (r⁻¹ : ℝ) * x) * (r * W : ℝ) := by
  have rc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp
  linear_combination (-(Complex.I ^ n) * x * W) * I2

/-- As long as the perturbation is small, one of the two explicit profiles is a lower bound. -/
lemma right_growth {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1 / 2) (N : ℕ)
    (hN : ∑ n ∈ range N, 100 * d * ((4 : ℝ) ^ altSum n + ((4 : ℝ) ^ altSum n)⁻¹) ≤ 1 / 4) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ n ≤ N, 1 / 10000 * (4 : ℝ) ^ (s * altSum n) ≤
      ‖genP d ((n : ℤ) + 1)‖ ^ 2 + ‖genM d n‖ ^ 2 := by
  let c1 (n : ℕ) : ℂ := Complex.I ^ n * brX d n * ((wt n)⁻¹ : ℝ)
  let c2 (n : ℕ) : ℂ := Complex.I ^ n * brY d n * (wt n : ℝ)
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have nIn (n : ℕ) : ‖Complex.I ^ n‖ = 1 := by rw [norm_pow, Complex.norm_I, one_pow]
  have n1 (n : ℕ) : ‖c1 n‖ = ‖brX d n‖ * (wt n)⁻¹ := by
    dsimp only [c1]
    rw [norm_mul, norm_mul, nIn, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (wt_pos n))]
  have n2 (n : ℕ) : ‖c2 n‖ = ‖brY d n‖ * wt n := by
    dsimp only [c2]
    rw [norm_mul, norm_mul, nIn, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (wt_pos n)]
  have x1 (n : ℕ) : ‖brX d n‖ = ‖c1 n‖ * wt n := by
    rw [n1, mul_assoc, inv_mul_cancel₀ (wt_pos n).ne', mul_one]
  have y1 (n : ℕ) : ‖brY d n‖ = ‖c2 n‖ * (wt n)⁻¹ := by
    rw [n2, mul_assoc, mul_inv_cancel₀ (wt_pos n).ne', mul_one]
  let g (n : ℕ) : ℝ := 100 * d * ((4 : ℝ) ^ altSum n + ((4 : ℝ) ^ altSum n)⁻¹)
  have hg (n : ℕ) : 0 ≤ g n := by dsimp only [g]; positivity
  have steps (n : ℕ) : ‖c1 (n + 1) - c1 n‖ ≤ g n * max ‖c1 n‖ ‖c2 n‖ ∧
      ‖c2 (n + 1) - c2 n‖ ≤ g n * max ‖c1 n‖ ‖c2 n‖ := by
    obtain ⟨ρ, r1, r2, hw, hx, hy⟩ := branch_step h0 h1 n
    have r0 : 0 < ρ := by linarith
    have rc : (ρ : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    have w0 := wt_pos n
    have wc : (wt n : ℂ) ≠ 0 := by exact_mod_cast w0.ne'
    set W := wt n with hW
    set m := max ‖c1 n‖ ‖c2 n‖ with hm
    have m1 : ‖c1 n‖ ≤ m := le_max_left _ _
    have m2 : ‖c2 n‖ ≤ m := le_max_right _ _
    have m0 : 0 ≤ m := (norm_nonneg _).trans m1
    have wi : 0 < W⁻¹ := inv_pos.2 w0
    have total : ‖brX d n‖ + ‖brY d n‖ ≤ m * (W + W⁻¹) := by
      rw [x1, y1, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right m1 w0.le)
        (mul_le_mul_of_nonneg_right m2 wi.le)
    have total' : 10 / 3 * d * (‖brX d n‖ + ‖brY d n‖) ≤ 10 / 3 * d * (m * (W + W⁻¹)) :=
      mul_le_mul_of_nonneg_left total (by positivity)
    obtain ⟨s1, s2⟩ := wt_sq n
    rw [← hW] at s1 s2
    set F := (4 : ℝ) ^ altSum n with hF
    have F0 : 0 < F := by positivity
    have Fi : 0 < F⁻¹ := inv_pos.2 F0
    have FF : F * F⁻¹ = 1 := mul_inv_cancel₀ F0.ne'
    have WW : W * W⁻¹ = 1 := mul_inv_cancel₀ w0.ne'
    have s3 : (W⁻¹) ^ 2 ≤ F⁻¹ := by rw [inv_pow]; exact inv_anti₀ F0 s1
    have one_le : 1 ≤ F + F⁻¹ := by
      nlinarith [sq_nonneg (F - F⁻¹)]
    have dm : 0 ≤ d * m := mul_nonneg h0.le m0
    constructor
    · have e : c1 (n + 1) - c1 n = Complex.I ^ (n + 1) *
          (brX d (n + 1) + Complex.I * ρ * brX d n) * ((wt (n + 1))⁻¹ : ℝ) := by
        dsimp only [c1]
        rw [hw]
        exact gauge_one n _ _ r0 w0
      have wi' : 0 < (wt (n + 1))⁻¹ := inv_pos.2 (wt_pos _)
      rw [e, norm_mul, norm_mul, nIn, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos wi']
      have ri : ρ⁻¹ ≤ 3 := by rw [inv_le_comm₀ r0 (by norm_num)]; linarith
      have w3 : (wt (n + 1))⁻¹ ≤ 3 * W⁻¹ := by
        rw [hw, mul_inv]; exact mul_le_mul_of_nonneg_right ri wi.le
      have h := mul_le_mul (hx.trans total') w3 wi'.le (by positivity)
      refine h.trans ?_
      have : 10 / 3 * d * (m * (W + W⁻¹)) * (3 * W⁻¹) = 10 * (d * m) * (1 + W⁻¹ ^ 2) := by
        linear_combination (10 * d * m) * WW
      rw [this]
      have : g n * m = 100 * (d * m) * (F + F⁻¹) := by dsimp only [g]; ring
      rw [this]
      nlinarith
    · have e : c2 (n + 1) - c2 n = Complex.I ^ (n + 1) *
          (brY d (n + 1) + Complex.I * (ρ⁻¹ : ℝ) * brY d n) * (wt (n + 1) : ℝ) := by
        dsimp only [c2]
        rw [hw]
        exact gauge_two n _ _ r0
      have wi' : 0 < wt (n + 1) := wt_pos _
      rw [e, norm_mul, norm_mul, nIn, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos wi']
      have w3 : wt (n + 1) ≤ 3 * W := by
        rw [hw]; exact mul_le_mul_of_nonneg_right r2 w0.le
      have h := mul_le_mul (hy.trans total') w3 wi'.le (by positivity)
      refine h.trans ?_
      have : 10 / 3 * d * (m * (W + W⁻¹)) * (3 * W) = 10 * (d * m) * (W ^ 2 + 1) := by
        linear_combination (10 * d * m) * WW
      rw [this]
      have : g n * m = 100 * (d * m) * (F + F⁻¹) := by dsimp only [g]; ring
      rw [this]
      nlinarith
  have start : 1 / 11 ≤ max ‖c1 0‖ ‖c2 0‖ := by
    refine (right_data h0 h1).trans ?_
    have w1 : wt 0 = 1 := by simp [wt, altSum]
    rw [n1, n2, w1, inv_one, mul_one, mul_one]
    have ex : brX d 0 = genP d 1 + Complex.I * genM d 0 := by simp [brX]
    have ey : brY d 0 = genP d 1 - Complex.I * genM d 0 := by simp [brY]
    have a1 := le_max_left ‖brX d 0‖ ‖brY d 0‖
    have a2 := le_max_right ‖brX d 0‖ ‖brY d 0‖
    refine max_le ?_ ?_
    · have h := norm_add_le (brX d 0) (brY d 0)
      rw [show brX d 0 + brY d 0 = 2 * genP d 1 by rw [ex, ey]; ring, norm_mul] at h
      norm_num at h; linarith
    · have h := norm_sub_le (brX d 0) (brY d 0)
      rw [show brX d 0 - brY d 0 = 2 * Complex.I * genM d 0 by rw [ex, ey]; ring, norm_mul,
        norm_mul, Complex.norm_I] at h
      norm_num at h; linarith
  have par (z : ℂ) (n : ℕ) (hz : ‖z‖ ≤ ‖genP d ((n : ℤ) + 1)‖ + ‖genM d n‖) :
      ‖z‖ ^ 2 ≤ 2 * (‖genP d ((n : ℤ) + 1)‖ ^ 2 + ‖genM d n‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg z) hz 2
    nlinarith [sq_nonneg (‖genP d ((n : ℤ) + 1)‖ - ‖genM d n‖)]
  have sgn (n : ℕ) : ‖(-1 : ℂ) ^ n * Complex.I * genM d n‖ = ‖genM d n‖ := by
    simp
  have px (n : ℕ) := par (brX d n) n ((norm_add_le _ _).trans (by rw [sgn]))
  have py (n : ℕ) := par (brY d n) n ((norm_sub_le _ _).trans (by rw [sgn]))
  rcases pert_stable c1 c2 g hg (fun n => (steps n).1) (fun n => (steps n).2) N hN with h | h
  · refine ⟨1, Or.inl rfl, fun n hn => ?_⟩
    have a : 1 / 22 ≤ ‖c1 n‖ := by linarith [h n hn]
    have b := px n
    have e := (wt_sq n).1
    have p : (0 : ℝ) < (4 : ℝ) ^ altSum n := by positivity
    have c : (1 / 22 : ℝ) ^ 2 ≤ ‖c1 n‖ ^ 2 := pow_le_pow_left₀ (by norm_num) a 2
    have k := mul_le_mul c e p.le (sq_nonneg _)
    rw [x1, mul_pow] at b
    rw [one_mul]
    linarith
  · refine ⟨-1, Or.inr rfl, fun n hn => ?_⟩
    have a : 1 / 22 ≤ ‖c2 n‖ := by linarith [h n hn]
    have b := py n
    have e := (wt_sq n).2
    have p : (0 : ℝ) < (4 : ℝ) ^ altSum n := by positivity
    have w0 := wt_pos n
    have e' : (9 * (4 : ℝ) ^ altSum n)⁻¹ ≤ ((wt n)⁻¹) ^ 2 := by
      rw [inv_pow]; exact inv_anti₀ (by positivity) e
    have c : (1 / 22 : ℝ) ^ 2 ≤ ‖c2 n‖ ^ 2 := pow_le_pow_left₀ (by norm_num) a 2
    have k := mul_le_mul c e' (by positivity) (sq_nonneg _)
    rw [y1, mul_pow] at b
    rw [neg_one_mul, zpow_neg]
    rw [mul_inv] at k
    have p' : (0 : ℝ) < ((4 : ℝ) ^ altSum n)⁻¹ := inv_pos.2 p
    linarith

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset Filter Topology

lemma geometric_exp_small (K k : ℝ) (hK : 0 ≤ K) (hk : 0 < k) :
    Tendsto (fun j : ℕ => K ^ j * Real.exp (-(k * (10 / 7 : ℝ) ^ j))) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 10 / 7)).eventually (eventually_gt_atTop K)).exists
  have hpos : (0 : ℝ) < (10 / 7 : ℝ) ^ m := by positivity
  have hq : Tendsto (fun j : ℕ => ((m.factorial : ℝ) / k ^ m) * (K / (10 / 7 : ℝ) ^ m) ^ j)
      atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hK hpos.le)
      ((div_lt_one hpos).2 hm)).const_mul ((m.factorial : ℝ) / k ^ m)
    simpa using this
  refine squeeze_zero (fun j => by positivity) (fun j => ?_) hq
  have hy : 0 < k * (10 / 7 : ℝ) ^ j := by positivity
  have h := Real.pow_div_factorial_le_exp _ hy.le m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h2 : Real.exp (-(k * (10 / 7 : ℝ) ^ j)) ≤ m.factorial / (k * (10 / 7 : ℝ) ^ j) ^ m := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact h
  refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg hK j)).trans (le_of_eq ?_)
  have e (q : ℝ) (hq : 0 < q) : K ^ j * ((m.factorial : ℝ) / (k * q ^ j) ^ m) =
      (m.factorial : ℝ) / k ^ m * (K / q ^ m) ^ j := by
    rw [mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm j m]
    field_simp
  exact e _ (by norm_num)

lemma gen_sq_le {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1 / 2) (a : ℕ → ℂ) (ha : ∀ t, ‖a t‖ ≤ 1)
    (T : ℕ) : ‖∑' t, phase d ^ t * a t‖ ^ 2 ≤
      2 * ((T : ℝ) + 1) * ∑ t ∈ range (T + 1), ‖a t‖ ^ 2 + 2 * ((1 - d) ^ (T + 1) / d) ^ 2 := by
  have h := tail_bound h0 h1 a ha (T + 1)
  set z := ∑' t, phase d ^ t * a t
  set w := ∑ t ∈ range (T + 1), phase d ^ t * a t with hw
  have a1 : ‖z‖ ≤ ‖w‖ + (1 - d) ^ (T + 1) / d := by
    have := norm_le_insert' z w; linarith
  have a2 : ‖w‖ ≤ ∑ t ∈ range (T + 1), ‖a t‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
    rw [norm_mul, norm_pow, phase_norm h1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by linarith) (by linarith))
  have a3 : (∑ t ∈ range (T + 1), ‖a t‖) ^ 2 ≤ ((T : ℝ) + 1) * ∑ t ∈ range (T + 1), ‖a t‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := range (T + 1)) (f := fun t => ‖a t‖)
    rw [card_range] at this
    exact_mod_cast this
  have a4 := pow_le_pow_left₀ (norm_nonneg _) a1 2
  have a5 := pow_le_pow_left₀ (norm_nonneg _) a2 2
  nlinarith [sq_nonneg (‖w‖ - (1 - d) ^ (T + 1) / d)]

lemma gen_le_prob {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1 / 2) (T : ℕ) (x : ℤ) :
    ‖genP d x‖ ^ 2 ≤ 2 * ((T : ℝ) + 1) * ∑ t ∈ range (T + 1), probAt t x +
        2 * ((1 - d) ^ (T + 1) / d) ^ 2 ∧
      ‖genM d x‖ ^ 2 ≤ 2 * ((T : ℝ) + 1) * ∑ t ∈ range (T + 1), probAt t x +
        2 * ((1 - d) ^ (T + 1) / d) ^ 2 := by
  have T0 : (0 : ℝ) ≤ 2 * ((T : ℝ) + 1) := by positivity
  constructor
  · refine (gen_sq_le h0 h1 _ (fun t => (state_norm_le t x).1) T).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) T0) le_rfl
    rw [← Complex.normSq_eq_norm_sq]
    exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
  · refine (gen_sq_le h0 h1 _ (fun t => (state_norm_le t x).2) T).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) T0) le_rfl
    rw [← Complex.normSq_eq_norm_sq]
    exact le_add_of_nonneg_left (Complex.normSq_nonneg _)

/-- The generating function on a far window controls the time-averaged second moment. -/
lemma moment_from_window {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1 / 2) (T : ℕ) (hT : 0 < T)
    (A B : ℕ) (hA : 0 < A) :
    (A : ℝ) ^ 2 * (∑ m ∈ range B, (‖genP d (((A + m + 1 : ℕ) : ℤ) + 1)‖ ^ 2 +
        ‖genM d ((A + m + 1 : ℕ) : ℤ)‖ ^ 2) - 4 * B * ((1 - d) ^ (T + 1) / d) ^ 2) ≤
      8 * (T : ℝ) ^ 2 * moment2 T := by
  let W : Finset ℤ := Icc (A : ℤ) (A + B + 1)
  let f (x : ℤ) : ℝ := ∑ t ∈ range (T + 1), probAt t x
  have f0 (x : ℤ) : 0 ≤ f x := sum_nonneg fun t _ => probAt_nonneg t x
  have sub (i : ℕ) (hi : i ≤ 1) :
      ∑ m ∈ range B, f (((A + m + 1 : ℕ) : ℤ) + i) ≤ ∑ x ∈ W, f x := by
    rw [← sum_image (s := range B) (g := fun m : ℕ => ((A + m + 1 : ℕ) : ℤ) + i) (f := f)
      (by intro a _ b _ h; dsimp only at h; omega)]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => f0 x
    intro x hx
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hx
    have := mem_range.1 hm
    rw [mem_Icc]
    constructor <;> push_cast <;> omega
  have s0 := sub 0 (by omega)
  have s1 := sub 1 le_rfl
  simp only [Nat.cast_zero, add_zero] at s0
  rw [Nat.cast_one] at s1
  have hw := window_le_moment T hT A (by exact_mod_cast hA) W
    (fun x hx => by exact_mod_cast (mem_Icc.1 hx).1)
  rw [sum_comm] at hw
  change (A : ℝ) ^ 2 * ∑ x ∈ W, f x ≤ _ at hw
  set e := ((1 - d) ^ (T + 1) / d) ^ 2
  have hs : ∑ m ∈ range B, (‖genP d (((A + m + 1 : ℕ) : ℤ) + 1)‖ ^ 2 +
      ‖genM d ((A + m + 1 : ℕ) : ℤ)‖ ^ 2) ≤
      2 * ((T : ℝ) + 1) * (2 * ∑ x ∈ W, f x) + 4 * B * e := by
    have : ∑ m ∈ range B, (‖genP d (((A + m + 1 : ℕ) : ℤ) + 1)‖ ^ 2 +
        ‖genM d ((A + m + 1 : ℕ) : ℤ)‖ ^ 2) ≤
        ∑ m ∈ range B, ((2 * ((T : ℝ) + 1) * f (((A + m + 1 : ℕ) : ℤ) + 1) + 2 * e) +
          (2 * ((T : ℝ) + 1) * f ((A + m + 1 : ℕ) : ℤ) + 2 * e)) :=
      sum_le_sum fun m _ => add_le_add (gen_le_prob h0 h1 T _).1 (gen_le_prob h0 h1 T _).2
    refine this.trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    simp only [← mul_sum]
    simp only [sum_const, card_range, nsmul_eq_mul]
    have T0 : (0 : ℝ) ≤ 2 * ((T : ℝ) + 1) := by positivity
    have := mul_le_mul_of_nonneg_left (add_le_add s1 s0) T0
    linarith
  have T1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hM : 0 ≤ (A : ℝ) ^ 2 * ∑ x ∈ W, f x :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => f0 x)
  have h3 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 hs) (sq_nonneg (A : ℝ))
  refine h3.trans ?_
  calc (A : ℝ) ^ 2 * (2 * ((T : ℝ) + 1) * (2 * ∑ x ∈ W, f x))
      = 4 * ((T : ℝ) + 1) * ((A : ℝ) ^ 2 * ∑ x ∈ W, f x) := by ring
    _ ≤ 8 * T * ((A : ℝ) ^ 2 * ∑ x ∈ W, f x) :=
        mul_le_mul_of_nonneg_right (by linarith) hM
    _ ≤ 8 * T * (T * moment2 T) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

/-- Growth of the averaged second moment along the times `60^j`. -/
lemma moment_geometric : ∀ᶠ j : ℕ in atTop,
    (1 / 320000 : ℝ) * (4913 / 3600) ^ j ≤ moment2 (60 ^ j) := by
  obtain ⟨C, C0, hC⟩ := powSum_upper
  set k : ℝ := 1 / (400 * (C + 2)) with hk
  have k0 : 0 < k := by positivity
  have k1 : k ≤ 1 / 2 := by
    rw [hk]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsmall := (geometric_exp_small 112896 (2 * k) (by norm_num) (by positivity)).const_mul
    (1024 / k ^ 2)
  rw [mul_zero] at hsmall
  filter_upwards [hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40000))] with j hj
  have p42 : (1 : ℝ) ≤ 42 ^ j := one_le_pow₀ (by norm_num)
  set d : ℝ := k / 42 ^ j with hd
  have d0 : 0 < d := by positivity
  have d1 : d ≤ 1 / 2 := (div_le_self k0.le p42).trans k1
  have dk : d * 42 ^ j = k := by rw [hd]; field_simp
  have hN : ∑ n ∈ range (Nat.fib (6 * j + 11)),
      100 * d * ((4 : ℝ) ^ altSum n + ((4 : ℝ) ^ altSum n)⁻¹) ≤ 1 / 4 := by
    rw [← mul_sum]
    have h1 : ∑ n ∈ range (Nat.fib (6 * j + 11)),
        ((4 : ℝ) ^ altSum n + ((4 : ℝ) ^ altSum n)⁻¹) ≤ 2 + C * 42 ^ j := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.le_succ (Nat.fib (6 * j + 11)))) fun _ _ _ => by positivity) ?_
      rw [sum_range_succ']
      have h := hC j
      unfold powSum at h
      rw [← sum_add_distrib] at h
      simp only [one_mul, neg_one_mul, zpow_neg] at h
      have z : altSum 0 = 0 := by simp [altSum]
      rw [z]
      norm_num at h ⊢
      linarith
    have h2 : 100 * d * ((C + 2) * 42 ^ j) = 1 / 4 := by
      rw [show 100 * d * ((C + 2) * 42 ^ j) = 100 * (C + 2) * (d * 42 ^ j) by ring, dk, hk]
      field_simp; norm_num
    rw [← h2]
    exact mul_le_mul_of_nonneg_left (h1.trans (by nlinarith)) (by positivity)
  obtain ⟨s, hs, hg⟩ := right_growth d0 d1 _ hN
  have hwin := window_lower j s hs
  have f6 : (17 : ℝ) ^ j ≤ Nat.fib (6 * j + 6) := by exact_mod_cast fib_ge j 6 le_rfl
  have f9 : (17 : ℝ) ^ j ≤ Nat.fib (6 * j + 9) := by exact_mod_cast fib_ge j 9 (by norm_num)
  have f8 : (Nat.fib (6 * j + 8) : ℝ) ≤ 64 ^ j * 256 := by exact_mod_cast fib_le j 8
  have hsum : (17 : ℝ) ^ j / 20000 ≤ ∑ m ∈ range (Nat.fib (6 * j + 8)),
      (‖genP d (((Nat.fib (6 * j + 9) + m + 1 : ℕ) : ℤ) + 1)‖ ^ 2 +
        ‖genM d ((Nat.fib (6 * j + 9) + m + 1 : ℕ) : ℤ)‖ ^ 2) := by
    refine le_trans ?_ (sum_le_sum fun m hm => hg (Nat.fib (6 * j + 9) + m + 1) ?_)
    · rw [← mul_sum]; linarith
    · have h1 := mem_range.1 hm
      have a : Nat.fib (6 * j + 10) = Nat.fib (6 * j + 8) + Nat.fib (6 * j + 9) :=
        Nat.fib_add_two
      have b : Nat.fib (6 * j + 10) ≤ Nat.fib (6 * j + 11) := Nat.fib_le_fib_succ
      omega
  have T0 : 0 < 60 ^ j := by positivity
  have hmom := moment_from_window d0 d1 (60 ^ j) T0 (Nat.fib (6 * j + 9)) (Nat.fib (6 * j + 8))
    (Nat.fib_pos.2 (by omega))
  have herr : 4 * (Nat.fib (6 * j + 8) : ℝ) * ((1 - d) ^ (60 ^ j + 1) / d) ^ 2 ≤ 1 / 40000 := by
    refine le_trans ?_ hj.le
    have e1 : (1 - d) ^ (60 ^ j + 1) ≤ Real.exp (-(k * (10 / 7 : ℝ) ^ j)) := by
      have a1 : (1 - d) ^ (60 ^ j + 1) ≤ (1 - d) ^ (60 ^ j) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ _)
      have a2 : (1 - d) ^ (60 ^ j) ≤ Real.exp (-d) ^ (60 ^ j) :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg d) _
      refine a1.trans (a2.trans (le_of_eq ?_))
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      rw [hd, show (10 / 7 : ℝ) = 60 / 42 by norm_num, div_pow]
      ring
    have e2 : ((1 - d) ^ (60 ^ j + 1)) ^ 2 ≤ Real.exp (-(2 * k * (10 / 7 : ℝ) ^ j)) := by
      refine (pow_le_pow_left₀ (pow_nonneg (by linarith) _) e1 2).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [div_pow]
    have e3 : ((1 - d) ^ (60 ^ j + 1)) ^ 2 / d ^ 2 ≤
        Real.exp (-(2 * k * (10 / 7 : ℝ) ^ j)) / d ^ 2 :=
      div_le_div_of_nonneg_right e2 (by positivity)
    have e4 := mul_le_mul (mul_le_mul_of_nonneg_left f8 (by norm_num : (0 : ℝ) ≤ 4)) e3
      (by positivity) (by positivity)
    refine e4.trans (le_of_eq ?_)
    rw [hd, div_pow, show (112896 : ℝ) = 64 * (42 * 42) by norm_num, mul_pow, mul_pow]
    field_simp
    ring
  have p17 : (1 : ℝ) ≤ 17 ^ j := one_le_pow₀ (by norm_num)
  have hdiff : (17 : ℝ) ^ j / 40000 ≤ ∑ m ∈ range (Nat.fib (6 * j + 8)),
      (‖genP d (((Nat.fib (6 * j + 9) + m + 1 : ℕ) : ℤ) + 1)‖ ^ 2 +
        ‖genM d ((Nat.fib (6 * j + 9) + m + 1 : ℕ) : ℤ)‖ ^ 2) -
      4 * (Nat.fib (6 * j + 8) : ℝ) * ((1 - d) ^ (60 ^ j + 1) / d) ^ 2 := by linarith
  have h9 := mul_le_mul (pow_le_pow_left₀ (by positivity) f9 2) hdiff (by positivity)
    (by positivity)
  have hfin := h9.trans hmom
  push_cast at hfin
  have e1 : ((17 : ℝ) ^ j) ^ 2 * (17 ^ j / 40000) = 4913 ^ j / 40000 := by
    rw [show (4913 : ℝ) = 17 * (17 * 17) by norm_num, mul_pow, mul_pow]; ring
  have e2 : ((60 : ℝ) ^ j) ^ 2 = 3600 ^ j := by
    rw [show (3600 : ℝ) = 60 * 60 by norm_num, mul_pow]; ring
  rw [e1, e2] at hfin
  rw [div_pow]
  have p36 : (0 : ℝ) < 3600 ^ j := by positivity
  rw [mul_div_assoc', div_le_iff₀ p36]
  linarith

lemma moment2_total_mono {A B : ℕ} (h : A ≤ B) : (A : ℝ) * moment2 A ≤ B * moment2 B := by
  have e (T : ℕ) : (T : ℝ) * moment2 T =
      ∑ t ∈ Icc 1 T, ∑' x : ℤ, ((x : ℝ) ^ 2) * probAt t x := by
    unfold moment2
    by_cases hT : T = 0
    · simp [hT]
    · field_simp
  rw [e, e]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) fun t _ _ =>
    tsum_nonneg fun x => mul_nonneg (sq_nonneg _) (probAt_nonneg t x)

/-- A power-law lower bound for the averaged second moment at all large times. -/
theorem moment_power : ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ᶠ T : ℕ in atTop, c * (T : ℝ) ^ a ≤ moment2 T := by
  let a : ℝ := Real.log (4913 / 3600) / Real.log 60
  have l60 : 0 < Real.log 60 := Real.log_pos (by norm_num)
  have lq : 0 < Real.log (4913 / 3600) := Real.log_pos (by norm_num)
  have a0 : 0 < a := div_pos lq l60
  have ha : (60 : ℝ) ^ a = 4913 / 3600 := by
    rw [Real.rpow_def_of_pos (by norm_num), show Real.log 60 * a = Real.log (4913 / 3600) by
      dsimp only [a]; field_simp, Real.exp_log (by norm_num)]
  refine ⟨a, 1 / 320000 / 60 * (3600 / 4913), a0, by norm_num, ?_⟩
  have hl : Tendsto (fun T : ℕ => Nat.log 60 T) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (60 ^ b)] with T hT
    exact Nat.le_log_of_pow_le (by norm_num) hT
  filter_upwards [hl.eventually moment_geometric, eventually_gt_atTop 0] with T hT hT0
  set j := Nat.log 60 T
  have b1 : 60 ^ j ≤ T := Nat.pow_log_le_self 60 hT0.ne'
  have b2 : T < 60 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
  have h1 := moment2_total_mono b1
  have T0 : (0 : ℝ) < T := by exact_mod_cast hT0
  have b2' : (T : ℝ) ≤ 60 ^ (j + 1) := by exact_mod_cast b2.le
  have h2 : (T : ℝ) ^ a ≤ (4913 / 3600) ^ (j + 1) := by
    refine (Real.rpow_le_rpow T0.le b2' a0.le).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      ha, Real.rpow_natCast]
  push_cast at h1
  have p60 : (0 : ℝ) < 60 ^ j := by positivity
  have m0 : 0 ≤ moment2 (60 ^ j) := le_trans (by positivity) hT
  have mT : 0 ≤ moment2 T := by
    have : 0 ≤ (T : ℝ) * moment2 T := le_trans (mul_nonneg p60.le m0) h1
    exact nonneg_of_mul_nonneg_right this T0
  have h3 : moment2 (60 ^ j) ≤ 60 * moment2 T := by
    have : (60 : ℝ) ^ j * moment2 (60 ^ j) ≤ 60 ^ j * (60 * moment2 T) := by
      refine h1.trans ((mul_le_mul_of_nonneg_right b2' mT).trans (le_of_eq ?_))
      ring
    exact le_of_mul_le_mul_left this p60
  rw [pow_succ] at h2
  linarith

/-- The averaged second moment at the times `⌈exp n⌉` grows at least exponentially in `n`. -/
theorem sampled_growth : ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
    a * n ≤ Real.log (1 + moment2 ⌈Real.exp (n : ℝ)⌉₊) := by
  obtain ⟨a, c, a0, c0, h⟩ := moment_power
  refine ⟨a / 2, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => ⌈Real.exp (n : ℝ)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
  have hc : ∀ᶠ n : ℕ in atTop, -Real.log c ≤ a / 2 * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < a / 2)).eventually
      (eventually_ge_atTop _)
  filter_upwards [ht.eventually h, hc] with n hn hn2
  have e : Real.exp (n : ℝ) ≤ (⌈Real.exp (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : c * Real.exp (n * a) ≤ 1 + moment2 ⌈Real.exp (n : ℝ)⌉₊ := by
    rw [Real.exp_mul]
    have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.exp_pos _).le e a0.le) c0.le
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul c0.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  linarith

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset Filter Topology

lemma moment2_pos (T : ℕ) (hT : 0 < T) : 9 / 25 ≤ (T : ℝ) * moment2 T := by
  have h := window_le_moment 1 one_pos 1 one_pos {1} (by simp)
  have h1 := moment2_total_mono (show 1 ≤ T by omega)
  have p : probAt 1 1 = 9 / 25 := by
    have c : coinU 0 = 3 / 5 := by simp [coinU, fibWord_values.1]
    have e : stateAt 1 = walkStep initState := by rw [stateAt_succ 0, stateAt_zero]
    simp only [probAt, e, walkStep, initState]
    norm_num [c, Complex.normSq_apply]
  simp only [sum_singleton] at h
  rw [sum_range_succ, p] at h
  have q : 0 ≤ ∑ t ∈ range 1, probAt t 1 := sum_nonneg fun t _ => probAt_nonneg t 1
  simp only [one_pow, one_mul, Nat.cast_one] at h h1
  linarith

/-- The same growth from the initial sample on. -/
theorem sampled_growth_all : ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ,
    a * (n : ℝ) ≤ Real.log (1 + moment2 ⌈Real.exp (n : ℝ)⌉₊) := by
  obtain ⟨a, a0, h⟩ := sampled_growth
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let B : ℝ := (⌈Real.exp (N : ℝ)⌉₊ : ℝ)
  have B0 : 0 < B := (Real.exp_pos _).trans_le (Nat.le_ceil _)
  let L : ℝ := Real.log (1 + 9 / 25 / B)
  have L0 : 0 < L := Real.log_pos (by linarith [show 0 < 9 / 25 / B by positivity])
  refine ⟨min a (L / (N + 1)), lt_min a0 (by positivity), fun n => ?_⟩
  rcases le_total N n with hn | hn
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)).trans (hN n hn)
  · have t0 : 0 < ⌈Real.exp (n : ℝ)⌉₊ := Nat.ceil_pos.2 (Real.exp_pos _)
    have m := moment2_pos _ t0
    have tr : (0 : ℝ) < (⌈Real.exp (n : ℝ)⌉₊ : ℝ) := by exact_mod_cast t0
    have tb : (⌈Real.exp (n : ℝ)⌉₊ : ℝ) ≤ B := by
      have hr : (n : ℝ) ≤ N := by exact_mod_cast hn
      exact Nat.cast_le.2 (Nat.ceil_mono (Real.exp_le_exp.2 hr))
    have hn' : (n : ℝ) ≤ N + 1 := by
      have : (n : ℝ) ≤ N := by exact_mod_cast hn
      linarith
    have k : 9 / 25 / B ≤ moment2 ⌈Real.exp (n : ℝ)⌉₊ := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 9 / 25) tr tb
      refine this.trans ((div_le_iff₀ tr).2 ?_)
      linarith
    have k2 : L ≤ Real.log (1 + moment2 ⌈Real.exp (n : ℝ)⌉₊) :=
      Real.log_le_log (by positivity) (by linarith)
    refine le_trans ?_ k2
    have k3 : L / (N + 1) * n ≤ L := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hn' L0.le
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)).trans k3

/-- Any limiting exponent is positive. -/
theorem exponent_pos (b : ℝ)
    (hb : Tendsto (fun T : ℕ => Real.log (moment2 T) / (2 * Real.log (T : ℝ))) atTop (𝓝 b)) :
    0 < b := by
  obtain ⟨a, c, a0, c0, h⟩ := moment_power
  have hl : Tendsto (fun T : ℕ => Real.log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : ∀ᶠ T : ℕ in atTop, -Real.log c ≤ a / 2 * Real.log (T : ℝ) :=
    (hl.const_mul_atTop (by positivity : 0 < a / 2)).eventually (eventually_ge_atTop _)
  have key : a / 4 ≤ b := by
    refine ge_of_tendsto hb ?_
    filter_upwards [h, hc, hl.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
      with T h1 h2 h3 h4
    have T0 : (0 : ℝ) < T := by exact_mod_cast h4
    have h5 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul c0.ne' (Real.rpow_pos_of_pos T0 a).ne', Real.log_rpow T0] at h5
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

end

end QWLower

theorem OMA.solution : OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R2.H2 :=
  QWLower.sampled_growth_all
