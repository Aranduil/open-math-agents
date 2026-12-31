import OMAReductions.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R2
import Mathlib

/-!
A doubling bound for the averaged second moment of a quasiperiodic quantum walk

This proves H3 of the reduction R2. With g(n) = log(1 + moment2 ⌈exp n⌉), there is a
constant B such that |log(moment2 T) − g(⌊log T⌋)| ≤ B for all large T.
The main estimate is a doubling property. For 1000 ≤ N and T ≤ 4N, the sum over
t ≤ T of 1 + ∑ x² P_t(x) is at most 4 · 2^770 times the same sum over t ≤ N.

Scope
It does not prove H1 or H2 of that reduction. In particular it does not show that the
transport exponent exists. The constants are not optimized.

Credit
The use of transfer matrices to bound the spreading of quantum walks, also for Fibonacci
coins, follows D. Damanik, J. Fillman and D. C. Ong, Spreading estimates for quantum
walks on the integer lattice via power-law bounds on transfer matrices (2016). The trace
recursion for Fibonacci words and the use of the Cayley–Hamilton theorem on repeated
blocks are standard tools for quasiperiodic operators. Harnack's inequality and the
Schwarz lemma are classical. Some lemmas on the Fibonacci word, on the walk and on its
generating function are shared with our proofs for H2 and H3 of the reduction R1.
No priority is claimed.

Outline
Let G be the generating function of the walk at a point z with 9/10 ≤ |z| < 1, and let t_k
be the trace of the transfer matrix over the first fib(k+1) sites.
1. Among any three consecutive sites, one is the middle of two equal adjacent blocks with
trace t_k or t_(k+1), if k ≥ 4 and the site is far enough from the origin. There the
Cayley–Hamilton theorem links the values of G at three sites.
2. If |t_k| ≤ 3, a fixed part of the mass of G on a half-line lies beyond fib(k) − 2.
If k ≥ 4 and |t_k| and |t_(k+1)| are at least 220, the mass decays geometrically on the scale
fib(k+2).
3. After the first two consecutive traces above 3, the traces grow at least like 2^i.
4. Let e ≤ 1/10. In the punctured disc t_k omits the interval [−2, 2]. Harnack's inequality therefore
shows that a very large trace at |z| = 1 − e is still at least 220 at 1 − e/2 on the
same ray. So the spatial scale of G at the second point is at most a fixed multiple of its
scale at the first point.
5. Integration over the circle compares the damped time sums of 1 + ∑ x² P_t(x) for the
damping parameters e and e/2. An absorption argument removes the damping.
-/

namespace QWDouble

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

/-- Exact value of `fib (k + 1) * alpha - fib k`. -/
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

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108

/-- Coordinates of an integer pair in the basis given by consecutive Fibonacci numbers. -/
lemma fib_rep (k : ℕ) (d p : ℤ) : ∃ a b : ℤ,
    d = a * Nat.fib (k + 1) + b * Nat.fib (k + 2) ∧ p = a * Nat.fib k + b * Nat.fib (k + 1) := by
  induction k with
  | zero => exact ⟨d - p, p, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨a, b, h1, h2⟩ := ih
    refine ⟨b - a, a, ?_, ?_⟩
    · rw [h1, show k + 1 + 2 = k + 1 + 1 + 1 by ring, show k + 1 + 1 = k + 2 by ring,
        show k + 2 + 1 = k + 1 + 2 by ring, Nat.fib_add_two (n := k + 1)]
      push_cast; ring
    · rw [h2, show k + 1 + 1 = k + 2 by ring, Nat.fib_add_two (n := k)]
      push_cast; ring

/-- The error `d α - p` in these coordinates. -/
lemma rep_err (k : ℕ) (d p a b : ℤ) (h1 : d = a * Nat.fib (k + 1) + b * Nat.fib (k + 2))
    (h2 : p = a * Nat.fib k + b * Nat.fib (k + 1)) :
    (d : ℝ) * alpha - p = (-1) ^ k * alpha ^ (k + 1) * (a - b * alpha) := by
  have e1 := fib_alpha k
  have e2 := fib_alpha (k + 1)
  rw [h1, h2]
  push_cast
  rw [show k + 1 + 1 = k + 2 by ring] at e2
  have e3 : (a * (Nat.fib (k + 1) : ℝ) + b * Nat.fib (k + 2)) * alpha -
      (a * Nat.fib k + b * Nat.fib (k + 1)) =
      a * ((Nat.fib (k + 1) : ℝ) * alpha - Nat.fib k) +
        b * ((Nat.fib (k + 2) : ℝ) * alpha - Nat.fib (k + 1)) := by ring
  rw [e3, e1, e2]; ring

/-- The translation by `fib (k + 1)` changes the integer part at `m` irregularly. -/
def Bad (k : ℕ) (m : ℤ) : Prop :=
  Int.floor (((Nat.fib (k + 1) + m : ℤ) : ℝ) * alpha) ≠ Nat.fib k + Int.floor ((m : ℝ) * alpha)

/-- At an irregular `m`, the number `m α` is one-sidedly close to an integer. -/
lemma bad_near {k : ℕ} {m : ℤ} (h : Bad k m) : ∃ (p : ℤ) (t : ℝ),
    (m : ℝ) * alpha - p = (-1) ^ k * alpha ^ (k + 1) * (-t) ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (Even k → 0 < t) ∧ (¬ Even k → t < 1) := by
  have b0 : 0 < alpha ^ (k + 1) := pow_pos alpha_pos _
  have b1 : alpha ^ (k + 1) ≤ 1 := pow_le_one₀ alpha_pos.le (by linarith [alpha_bounds.2])
  have e := fib_alpha k
  have f1 := Int.floor_le ((m : ℝ) * alpha)
  have f2 := Int.lt_floor_add_one ((m : ℝ) * alpha)
  have ex : ((Nat.fib (k + 1) + m : ℤ) : ℝ) * alpha =
      Nat.fib k + (-1) ^ k * alpha ^ (k + 1) + m * alpha := by push_cast; linarith
  unfold Bad at h
  rw [ex, Ne, Int.floor_eq_iff, not_and_or, not_le, not_lt] at h
  push_cast at h
  set β := alpha ^ (k + 1)
  by_cases hk : Even k
  · rw [hk.neg_one_pow] at h ⊢
    have h' : (Int.floor ((m : ℝ) * alpha) : ℝ) + 1 ≤ β + m * alpha := by
      rcases h with h | h <;> linarith
    refine ⟨Int.floor ((m : ℝ) * alpha) + 1,
      ((Int.floor ((m : ℝ) * alpha) : ℝ) + 1 - m * alpha) / β, ?_, ?_, ?_, ?_, ?_⟩
    · push_cast; field_simp; ring
    · exact div_nonneg (by linarith) b0.le
    · rw [div_le_one b0]; linarith
    · intro _; exact div_pos (by linarith) b0
    · intro h; exact absurd hk h
  · rw [(Nat.not_even_iff_odd.1 hk).neg_one_pow] at h ⊢
    have h' : (m : ℝ) * alpha - Int.floor ((m : ℝ) * alpha) < β := by
      rcases h with h | h <;> linarith
    refine ⟨Int.floor ((m : ℝ) * alpha), (m * alpha - Int.floor ((m : ℝ) * alpha)) / β,
      ?_, ?_, ?_, ?_, ?_⟩
    · field_simp
    · exact div_nonneg (by linarith) b0.le
    · rw [div_le_one b0]; linarith
    · intro h; exact absurd h hk
    · intro _; rw [div_lt_one b0]; exact h'

/-- For positive integers `f` and `g`: if `|b α - a| < 1`, then `a f + b g` is zero or has
absolute value at least `g`. -/
lemma rep_cases {f g : ℤ} (hf : 0 < f) (hg : 0 < g) {a b : ℤ} (h1 : -1 < (b : ℝ) * alpha - a)
    (h2 : (b : ℝ) * alpha - a < 1) : a * f + b * g = 0 ∨ g ≤ a * f + b * g ∨
      a * f + b * g ≤ -g := by
  have a0 := alpha_pos
  have a1 := alpha_bounds.2
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have hb' : (b : ℝ) ≤ -1 := by exact_mod_cast (by omega : b ≤ -1)
    have : (a : ℝ) < 1 := by nlinarith
    have ha : a ≤ 0 := by
      have : a < 1 := by exact_mod_cast this
      omega
    right; right; nlinarith
  · subst hb
    simp only [Int.cast_zero, zero_mul, zero_sub] at h1 h2
    have h3 : a < 1 := by exact_mod_cast (by linarith : (a : ℝ) < 1)
    have h4 : -1 < a := by exact_mod_cast (by linarith : (-1 : ℝ) < a)
    left; rw [show a = 0 by omega]; ring
  · have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    have : (-1 : ℝ) < a := by nlinarith
    have ha : 0 ≤ a := by
      have : -1 < a := by exact_mod_cast this
      omega
    right; left; nlinarith

lemma unit_ne (k : ℕ) : ((-1 : ℝ) ^ k * alpha ^ (k + 1)) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_pos alpha_pos _).ne'

lemma fib_pos' (k : ℕ) : (0 : ℤ) < Nat.fib (k + 1) := by exact_mod_cast Nat.fib_pos.2 (by omega)

/-- There is no irregular point among `1, …, fib (k + 2) - 1`. -/
lemma not_bad (k : ℕ) (m : ℤ) (h1 : 1 ≤ m) (h2 : m < Nat.fib (k + 2)) : ¬ Bad k m := by
  intro h
  obtain ⟨p, t, e, t0, t1, te, tO⟩ := bad_near h
  obtain ⟨a, b, r1, r2⟩ := fib_rep k m p
  rw [rep_err k m p a b r1 r2] at e
  have e' := mul_left_cancel₀ (unit_ne k) e
  have f1 := fib_pos' k
  have f2 := fib_pos' (k + 1)
  rw [show k + 1 + 1 = k + 2 by ring] at f2
  rcases t1.eq_or_lt with ht | ht
  · -- the extreme value
    have a0 := alpha_pos
    have a1 := alpha_bounds.2
    rcases lt_trichotomy b 0 with hb | hb | hb
    · have hb' : (b : ℝ) ≤ -1 := by exact_mod_cast (by omega : b ≤ -1)
      have : (a : ℝ) < 0 := by nlinarith
      have ha : a < 0 := by exact_mod_cast this
      nlinarith
    · subst hb
      have : (a : ℝ) = -1 := by simp only [Int.cast_zero, zero_mul, sub_zero] at e'; linarith
      have : a = -1 := by exact_mod_cast this
      subst this; omega
    · have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
      have : (-1 : ℝ) < a := by nlinarith
      have ha : 0 ≤ a := by
        have : -1 < a := by exact_mod_cast this
        omega
      nlinarith
  · rcases rep_cases f1 f2 (a := a) (b := b) (by linarith) (by linarith) with h | h | h <;> omega

/-- Two different irregular points are at distance at least `fib (k + 2)`. -/
lemma bad_gap {k : ℕ} {m n : ℤ} (hm : Bad k m) (hn : Bad k n) (h1 : m - n < Nat.fib (k + 2))
    (h2 : -(Nat.fib (k + 2) : ℤ) < m - n) : m = n := by
  obtain ⟨p, t, e, t0, t1, te, tO⟩ := bad_near hm
  obtain ⟨q, s, e2, s0, s1, se, so⟩ := bad_near hn
  obtain ⟨a, b, r1, r2⟩ := fib_rep k (m - n) (p - q)
  have e3 := rep_err k (m - n) (p - q) a b r1 r2
  have e4 : ((m - n : ℤ) : ℝ) * alpha - (p - q : ℤ) =
      (-1) ^ k * alpha ^ (k + 1) * (s - t) := by push_cast; linear_combination e - e2
  rw [e4] at e3
  have e' := mul_left_cancel₀ (unit_ne k) e3
  have f1 := fib_pos' k
  have f2 := fib_pos' (k + 1)
  rw [show k + 1 + 1 = k + 2 by ring] at f2
  have lt : -1 < t - s ∧ t - s < 1 := by
    by_cases hk : Even k
    · constructor <;> linarith [te hk, se hk]
    · constructor <;> linarith [tO hk, so hk]
  rcases rep_cases f1 f2 (a := a) (b := b) (by linarith [lt.1]) (by linarith [lt.2])
    with h | h | h <;> omega

/-- For `k ≥ 1` the word after an irregular point repeats its first `fib (k + 1)` letters. -/
lemma bad_restart {k : ℕ} (hk : 1 ≤ k) {m : ℤ} (hm : Bad k m) (i : ℤ) (h1 : 1 ≤ i)
    (h2 : i ≤ Nat.fib (k + 1)) : fibWord (m + i) = fibWord i := by
  obtain ⟨p, t, e, t0, t1, te, tO⟩ := bad_near hm
  have b0 : 0 < alpha ^ (k + 1) := pow_pos alpha_pos _
  have f1 := fib_pos' k
  have f2 := fib_pos' (k + 1)
  rw [show k + 1 + 1 = k + 2 by ring] at f2
  have f3 : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
    exact_mod_cast Nat.fib_add_two
  have f4 : (0 : ℤ) < Nat.fib k := by exact_mod_cast Nat.fib_pos.2 hk
  have key (i : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ Nat.fib (k + 1) + 1) :
      Int.floor (((m + i : ℤ) : ℝ) * alpha) = p + Int.floor ((i : ℝ) * alpha) := by
    by_contra hne
    have g1 := Int.floor_le ((i : ℝ) * alpha)
    have g2 := Int.lt_floor_add_one ((i : ℝ) * alpha)
    rw [Int.floor_eq_iff, not_and_or, not_le, not_lt] at hne
    push_cast at hne
    -- a point `i` close to an integer on the other side
    have : ∃ (q : ℤ) (s : ℝ), (i : ℝ) * alpha - q = (-1) ^ k * alpha ^ (k + 1) * s ∧
        0 ≤ s ∧ s < 1 := by
      by_cases ev : Even k
      · rw [ev.neg_one_pow] at e ⊢
        have tp := te ev
        have : 0 < alpha ^ (k + 1) * t := by positivity
        refine ⟨Int.floor ((i : ℝ) * alpha),
          ((i : ℝ) * alpha - Int.floor ((i : ℝ) * alpha)) / alpha ^ (k + 1), by field_simp,
          div_nonneg (by linarith) b0.le, ?_⟩
        rw [div_lt_one b0]
        have : alpha ^ (k + 1) * t ≤ alpha ^ (k + 1) := mul_le_of_le_one_right b0.le t1
        rcases hne with h | h <;> linarith
      · rw [(Nat.not_even_iff_odd.1 ev).neg_one_pow] at e ⊢
        have tl := tO ev
        have : 0 ≤ alpha ^ (k + 1) * t := by positivity
        refine ⟨Int.floor ((i : ℝ) * alpha) + 1,
          ((Int.floor ((i : ℝ) * alpha) : ℝ) + 1 - i * alpha) / alpha ^ (k + 1),
          by push_cast; field_simp; ring, div_nonneg (by linarith) b0.le, ?_⟩
        rw [div_lt_one b0]
        have : alpha ^ (k + 1) * t < alpha ^ (k + 1) := mul_lt_of_lt_one_right b0 tl
        rcases hne with h | h <;> linarith
    obtain ⟨q, s, e5, s0, s1⟩ := this
    obtain ⟨a, b, r1, r2⟩ := fib_rep k i q
    rw [rep_err k i q a b r1 r2] at e5
    have e' := mul_left_cancel₀ (unit_ne k) e5
    have a0 := alpha_pos
    have a1 := alpha_bounds.2
    rcases lt_trichotomy b 0 with hb | hb | hb
    · rcases rep_cases f1 f2 (a := a) (b := b) (by linarith) (by linarith) with h | h | h
      · omega
      · have hb' : (b : ℝ) ≤ -1 := by exact_mod_cast (by omega : b ≤ -1)
        have : (a : ℝ) < 1 := by nlinarith
        have ha : a ≤ 0 := by
          have : a < 1 := by exact_mod_cast this
          omega
        nlinarith
      · omega
    · rcases rep_cases f1 f2 (a := a) (b := b) (by linarith) (by linarith) with h | h | h
      · omega
      · subst hb
        have h3 : a < 1 := by exact_mod_cast (by push_cast at e'; linarith : (a : ℝ) < 1)
        nlinarith
      · omega
    · have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
      have : (0 : ℝ) < a := by nlinarith
      have ha : 0 < a := by exact_mod_cast this
      nlinarith
  unfold fibWord
  rw [add_assoc, key i h1 (by omega), key (i + 1) (by omega) (by omega)]
  ring

/-- No irregular point of level `k` lies in the window around `y`. -/
def Cov (k : ℕ) (y : ℤ) : Prop := ∀ m, y - Nat.fib (k + 1) + 1 ≤ m → m ≤ y + 1 → ¬ Bad k m

/-- For `k ≥ 4`, among three consecutive points one satisfies `Cov` at the level `k` or `k + 1`. -/
lemma cover {k : ℕ} (hk : 4 ≤ k) (y : ℤ) :
    ∃ s : ℤ, 0 ≤ s ∧ s ≤ 2 ∧ (Cov k (y - s) ∨ Cov (k + 1) (y - s)) := by
  by_contra! hcon
  have h0 := hcon 0 le_rfl (by norm_num)
  have h2 := hcon 2 (by norm_num) le_rfl
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have F0 : (3 : ℤ) ≤ Nat.fib (j + 1) := by
    exact_mod_cast (show Nat.fib 4 ≤ Nat.fib (j + 1) from Nat.fib_mono (by omega))
  have F2 : (Nat.fib (j + 1 + 2) : ℤ) = Nat.fib (j + 1) + Nat.fib (j + 1 + 1) := by
    exact_mod_cast Nat.fib_add_two
  have F3 : (Nat.fib (j + 1 + 1 + 2) : ℤ) = Nat.fib (j + 1 + 1) + Nat.fib (j + 1 + 2) := by
    exact_mod_cast Nat.fib_add_two
  have F1 : (Nat.fib (j + 1) : ℤ) ≤ Nat.fib (j + 1 + 1) := by
    exact_mod_cast Nat.fib_mono (by omega)
  have get (i : ℕ) (y : ℤ) (h : ¬ Cov i y) :
      ∃ m, y - Nat.fib (i + 1) + 1 ≤ m ∧ m ≤ y + 1 ∧ Bad i m := by
    unfold Cov at h; push Not at h; exact h
  obtain ⟨m, a1, a2, a3⟩ := get _ _ h0.1
  obtain ⟨m', b1, b2, b3⟩ := get _ _ h2.1
  obtain ⟨n, c1, c2, c3⟩ := get _ _ h0.2
  obtain ⟨n', d1, d2, d3⟩ := get _ _ h2.2
  rw [show j + 1 + 1 + 1 = j + 1 + 2 by ring] at c1 d1
  have e1 : m = m' := bad_gap a3 b3 (by omega) (by omega)
  have e2 : n = n' := bad_gap c3 d3 (by omega) (by omega)
  subst e1 e2
  obtain ⟨p, t, e, t0, t1, te, tO⟩ := bad_near a3
  obtain ⟨q, s, e', s0, s1, se, so⟩ := bad_near c3
  obtain ⟨a, b, r1, r2⟩ := fib_rep j (m - n) (p - q)
  have e3 := rep_err j (m - n) (p - q) a b r1 r2
  have e4 : ((m - n : ℤ) : ℝ) * alpha - (p - q : ℤ) =
      (-1) ^ j * alpha ^ (j + 1) * (alpha * t + alpha ^ 2 * s) := by
    push_cast; linear_combination e - e'
  rw [e4] at e3
  have e5 := mul_left_cancel₀ (unit_ne j) e3
  have al0 := alpha_pos
  have al1 := alpha_bounds.2
  have al2 := alpha_sq
  have lt : 0 < alpha * t + alpha ^ 2 * s ∧ alpha * t + alpha ^ 2 * s < 1 := by
    have sq0 : 0 < alpha ^ 2 := by positivity
    by_cases ev : Even (j + 1)
    · have h1 := te ev
      have h2 := so (by rw [Nat.even_add_one]; exact not_not.2 ev)
      constructor
      · positivity
      · nlinarith [mul_le_mul_of_nonneg_left t1 al0.le, mul_lt_mul_of_pos_left h2 sq0]
    · have h1 := tO ev
      have h2 := se (by rw [Nat.even_add_one]; exact ev)
      constructor
      · positivity
      · nlinarith [mul_lt_mul_of_pos_left h1 al0, mul_le_mul_of_nonneg_left s1 sq0.le]
  rw [e5] at lt
  obtain ⟨l1, l2⟩ := lt
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have hb' : (b : ℝ) ≤ -1 := by exact_mod_cast (by omega : b ≤ -1)
    have : (a : ℝ) < 1 := by nlinarith
    have ha : a ≤ 0 := by
      have : a < 1 := by exact_mod_cast this
      omega
    nlinarith
  · subst hb
    simp only [Int.cast_zero, zero_mul, sub_zero] at l1 l2
    have h3 : 0 < a := by exact_mod_cast l1
    have h4 : a < 1 := by exact_mod_cast l2
    omega
  · have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    have : (0 : ℝ) < a := by nlinarith
    have ha : 0 < a := by exact_mod_cast this
    nlinarith

/-- The translation by `fib (k + 1)` keeps the letter at `m` if `m` and `m + 1` are regular. -/
lemma word_shift {k : ℕ} {m : ℤ} (h1 : ¬ Bad k m) (h2 : ¬ Bad k (m + 1)) :
    fibWord (Nat.fib (k + 1) + m) = fibWord m := by
  unfold Bad at h1 h2
  push Not at h1 h2
  unfold fibWord
  rw [add_assoc, h1, h2]; ring

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Matrix

/-- Transfer matrix at the site `y` and the spectral parameter `z`. -/
noncomputable def TZ (z : ℂ) (y : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if fibWord (y : ℤ) = 0 then !![5 / 3 * z, 4 / 3; 4 / 3, 5 / 3 * z⁻¹]
  else !![13 / 12 * z, 5 / 12; 5 / 12, 13 / 12 * z⁻¹]

lemma TZ_det {z : ℂ} (hz : z ≠ 0) (y : ℕ) : (TZ z y).det = 1 := by
  unfold TZ; split_ifs <;> rw [det_fin_two_of] <;> field_simp <;> norm_num

/-- Product of the matrices at the sites `x + 1, …, x + L`. -/
noncomputable def PZ (z : ℂ) : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | _, 0 => 1
  | x, L + 1 => PZ z (x + 1) L * TZ z (x + 1)

lemma PZ_append (z : ℂ) (L K x : ℕ) : PZ z x (L + K) = PZ z (x + L) K * PZ z x L := by
  induction L generalizing x with
  | zero => simp [PZ]
  | succ L ih =>
    rw [show L + 1 + K = (L + K) + 1 by ring, PZ, ih, PZ, Matrix.mul_assoc,
      show x + 1 + L = x + (L + 1) by ring]

lemma PZ_one (z : ℂ) (x : ℕ) : PZ z x 1 = TZ z (x + 1) := by simp [PZ]

lemma PZ_det {z : ℂ} (hz : z ≠ 0) (L x : ℕ) : (PZ z x L).det = 1 := by
  induction L generalizing x with
  | zero => simp [PZ]
  | succ L ih => rw [PZ, det_mul, ih, TZ_det hz, one_mul]

lemma PZ_shift (z : ℂ) (L x y : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ L → fibWord ((x + i : ℕ) : ℤ) = fibWord ((y + i : ℕ) : ℤ)) :
    PZ z x L = PZ z y L := by
  induction L generalizing x y with
  | zero => rfl
  | succ L ih =>
    have h1 := ih (x + 1) (y + 1) fun i hi hL => by
      have := h (i + 1) (by omega) (by omega)
      rwa [show x + 1 + i = x + (i + 1) by ring, show y + 1 + i = y + (i + 1) by ring]
    have h2 : TZ z (x + 1) = TZ z (y + 1) := by
      unfold TZ; rw [h 1 le_rfl (by omega)]
    rw [PZ, PZ, h1, h2]

/-- Trace of the block of the first `fib (k + 1)` sites. -/
noncomputable def tr (z : ℂ) (k : ℕ) : ℂ := (PZ z 0 (Nat.fib (k + 1))).trace

/-- The trace does not change if the window slides over a repeated letter. -/
lemma trace_slide {z : ℂ} (hz : z ≠ 0) (x L : ℕ)
    (h : fibWord ((x + L + 1 : ℕ) : ℤ) = fibWord ((x + 1 : ℕ) : ℤ)) :
    (PZ z (x + 1) L).trace = (PZ z x L).trace := by
  have e1 : PZ z x (L + 1) = TZ z (x + L + 1) * PZ z x L := by rw [PZ_append, PZ_one]
  have e2 : TZ z (x + L + 1) = TZ z (x + 1) := by unfold TZ; rw [h]
  rw [PZ, e2] at e1
  have hu : IsUnit (TZ z (x + 1)).det := by rw [TZ_det hz]; exact isUnit_one
  have e3 : PZ z (x + 1) L = TZ z (x + 1) * PZ z x L * (TZ z (x + 1))⁻¹ := by
    rw [← e1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [e3, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

/-- For `k ≥ 1`, a window of `fib (k + 1)` sites that starts at a regular site has the trace of
the first block. -/
lemma window_trace {z : ℂ} (hz : z ≠ 0) {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    Bad k (x + 1) ∨ (PZ z x (Nat.fib (k + 1))).trace = tr z k := by
  induction x with
  | zero => right; rfl
  | succ x ih =>
    by_cases b2 : Bad k ((x + 1 : ℕ) + 1)
    · exact Or.inl b2
    right
    by_cases b1 : Bad k (x + 1)
    · unfold tr
      congr 1
      refine PZ_shift z _ _ _ fun i hi hL => ?_
      rw [zero_add]
      have := bad_restart hk b1 i (by exact_mod_cast hi) (by exact_mod_cast hL)
      push_cast at this ⊢; exact this
    · rw [← ih.resolve_left b1]
      refine trace_slide hz _ _ ?_
      push_cast at b2 ⊢
      have := word_shift b1 b2
      rw [← this]; congr 1; ring

/-- Cayley–Hamilton for a pair of equal adjacent windows. -/
lemma three_term {z : ℂ} (hz : z ≠ 0) {k : ℕ} (hk : 1 ≤ k) (Φ : ℕ → Fin 2 → ℂ)
    (hΦ : ∀ i, Φ (i + 1) = TZ z (i + 1) *ᵥ Φ i) (x : ℕ)
    (hc : Cov k ((x + Nat.fib (k + 1) : ℕ) : ℤ)) :
    Φ (x + 2 * Nat.fib (k + 1)) + Φ x = tr z k • Φ (x + Nat.fib (k + 1)) := by
  have pr (L x : ℕ) : Φ (x + L) = PZ z x L *ᵥ Φ x := by
    induction L generalizing x with
    | zero => simp [PZ]
    | succ L ih =>
      rw [show x + (L + 1) = x + 1 + L by ring, ih, hΦ, PZ, Matrix.mulVec_mulVec]
  set f := Nat.fib (k + 1) with hf
  have nb (m : ℤ) (h1 : (x : ℤ) + 1 ≤ m) (h2 : m ≤ x + f + 1) : ¬ Bad k m :=
    hc m (by push_cast; omega) (by push_cast; omega)
  have fp : 0 < f := Nat.fib_pos.2 (by omega)
  have e1 : PZ z (x + f) f = PZ z x f := by
    refine PZ_shift z _ _ _ fun i hi hL => ?_
    have := word_shift (nb (x + i) (by omega) (by omega)) (nb (x + i + 1) (by omega) (by omega))
    push_cast; rw [← this, ← hf]; congr 1; ring
  have e2 : (PZ z x f).trace = tr z k :=
    (window_trace hz hk x).resolve_left (nb _ le_rfl (by omega))
  have e3 : Φ (x + 2 * f) = PZ z x f *ᵥ (PZ z x f *ᵥ Φ x) := by
    rw [show x + 2 * f = x + f + f by ring, pr f (x + f), e1, pr f x]
  have d := PZ_det hz f x
  rw [e3, pr f x, ← e2]
  generalize PZ z x f = M at d ⊢
  rw [det_fin_two] at d
  funext i
  fin_cases i
  · simp [trace_fin_two]
    linear_combination (-(Φ x 0)) * d
  · simp [trace_fin_two]
    linear_combination (-(Φ x 1)) * d

/-- Trace recursion, for `z ≠ 0` and `k ≥ 1`. -/
lemma tr_rec {z : ℂ} (hz : z ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    tr z (k + 3) = tr z (k + 2) * tr z (k + 1) - tr z k := by
  have bl (k : ℕ) (hk : 1 ≤ k) : PZ z 0 (Nat.fib (k + 3)) =
      PZ z 0 (Nat.fib (k + 1)) * PZ z 0 (Nat.fib (k + 2)) := by
    rw [show Nat.fib (k + 3) = Nat.fib (k + 2) + Nat.fib (k + 1) by
      rw [show k + 3 = k + 1 + 2 by ring, Nat.fib_add_two, add_comm], PZ_append]
    congr 1
    refine PZ_shift z _ _ _ fun i hi hL => ?_
    have h2 : 2 ≤ Nat.fib (k + 2) := Nat.fib_mono (show 3 ≤ k + 2 by omega)
    have h3 : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have := word_shift (k := k + 1) (m := i) (not_bad _ _ (by omega) (by rw [h3]; push_cast; omega))
      (not_bad _ _ (by omega) (by rw [h3]; push_cast; omega))
    push_cast; rw [zero_add, zero_add, ← this]
  have d := PZ_det hz (Nat.fib (k + 2)) 0
  unfold tr
  rw [bl (k + 1) (by omega), show k + 1 + 1 = k + 2 by ring, show k + 1 + 2 = k + 3 by ring,
    bl k hk]
  generalize PZ z 0 (Nat.fib (k + 1)) = M
  generalize PZ z 0 (Nat.fib (k + 2)) = N at d ⊢
  rw [det_fin_two] at d
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (-(M 0 0 + M 1 1)) * d

lemma tr_one (z : ℂ) : tr z 1 = 13 / 12 * (z + z⁻¹) := by
  have : Nat.fib (1 + 1) = 1 := rfl
  rw [tr, this, PZ_one, TZ, if_neg (by simp [fibWord_values.2.1])]
  simp [trace_fin_two]; ring

/-- Entries of the block products are analytic away from zero. -/
lemma PZ_diff (L x : ℕ) (i j : Fin 2) : DifferentiableOn ℂ (fun z => PZ z x L i j) {0}ᶜ := by
  induction L generalizing x i j with
  | zero => simp only [PZ]; exact differentiableOn_const _
  | succ L ih =>
    have t (i j : Fin 2) : DifferentiableOn ℂ (fun z => TZ z (x + 1) i j) {0}ᶜ := by
      have inv : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) {0}ᶜ := differentiableOn_inv
      unfold TZ
      split_ifs <;> fin_cases i <;> fin_cases j <;> simp <;>
        first | exact differentiableOn_const _ | exact differentiableOn_id.const_mul _ | exact inv.const_mul _
    simp only [PZ, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((ih _ _ _).mul (t _ _)).add ((ih _ _ _).mul (t _ _))

lemma tr_diff (k : ℕ) : DifferentiableOn ℂ (fun z => tr z k) {0}ᶜ := by
  simp only [tr, trace_fin_two]
  exact (PZ_diff _ _ _ _).add (PZ_diff _ _ _ _)

lemma mv0 (a b c d : ℂ) (v : Fin 2 → ℂ) : (!![a, b; c, d] *ᵥ v) 0 = a * v 0 + b * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma mv1 (a b c d : ℂ) (v : Fin 2 → ℂ) : (!![a, b; c, d] *ᵥ v) 1 = c * v 0 + d * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Flux loss at one site, strict for a nonzero vector. -/
lemma flux_site {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ < 1) (y : ℕ) (v : Fin 2 → ℂ) :
    ‖(TZ z y *ᵥ v) 0‖ ^ 2 - ‖(TZ z y *ᵥ v) 1‖ ^ 2 ≤ ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2 ∧
    (v ≠ 0 → ‖(TZ z y *ᵥ v) 0‖ ^ 2 - ‖(TZ z y *ᵥ v) 1‖ ^ 2 < ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2) := by
  have gen (u w : ℝ) (hu : u ≠ 0) (huw : u ^ 2 + w ^ 2 = 1) (x' y' : ℂ)
      (hx : x' = (1 / u) * z * v 0 + (w / u) * v 1)
      (hy : y' = (w / u) * v 0 + (1 / u) * z⁻¹ * v 1) :
      ‖x'‖ ^ 2 - ‖y'‖ ^ 2 = ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2 - (1 - ‖z‖ ^ 2) * (‖v 0‖ ^ 2 + ‖y'‖ ^ 2) ∧
      (v 0 = 0 → y' = 0 → v 1 = 0) := by
    have uc : (u : ℂ) ≠ 0 := by exact_mod_cast hu
    have uwc : (u : ℂ) ^ 2 + (w : ℂ) ^ 2 = 1 := by exact_mod_cast huw
    have a1 : v 1 = z * (u * y' - w * v 0) := by rw [hy]; field_simp; ring
    have a2 : x' = z * (u * v 0 + w * y') := by
      rw [hx, hy]; field_simp
      linear_combination (-(z * v 0)) * uwc
    refine ⟨?_, fun q1 q2 => by rw [a1, q1, q2]; ring⟩
    have k : ‖(u : ℂ) * v 0 + w * y'‖ ^ 2 + ‖(u : ℂ) * y' - w * v 0‖ ^ 2 =
        ‖v 0‖ ^ 2 + ‖y'‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      linear_combination ((v 0).re ^ 2 + (v 0).im ^ 2 + y'.re ^ 2 + y'.im ^ 2) * huw
    have a3 : ‖x'‖ ^ 2 + ‖v 1‖ ^ 2 = ‖z‖ ^ 2 * (‖v 0‖ ^ 2 + ‖y'‖ ^ 2) := by
      rw [a2, a1, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, k]
    linarith
  have fin (x' y' : ℂ) (h : (‖x'‖ ^ 2 - ‖y'‖ ^ 2 =
      ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2 - (1 - ‖z‖ ^ 2) * (‖v 0‖ ^ 2 + ‖y'‖ ^ 2)))
      (h' : v 0 = 0 → y' = 0 → v 1 = 0) :
      ‖x'‖ ^ 2 - ‖y'‖ ^ 2 ≤ ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2 ∧
      (v ≠ 0 → ‖x'‖ ^ 2 - ‖y'‖ ^ 2 < ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2) := by
    have hz : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    rw [h]
    refine ⟨by nlinarith [mul_nonneg hz.le (by positivity : 0 ≤ ‖v 0‖ ^ 2 + ‖y'‖ ^ 2)],
      fun hv => ?_⟩
    have : 0 < ‖v 0‖ ^ 2 + ‖y'‖ ^ 2 := by
      by_contra hn
      have q1 : ‖v 0‖ = 0 := by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖y'‖]
      have q2 : ‖y'‖ = 0 := by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖y'‖]
      rw [norm_eq_zero] at q1 q2
      apply hv; funext i; fin_cases i
      · exact q1
      · exact h' q1 q2
    linarith [mul_pos hz this]
  unfold TZ
  split_ifs
  · obtain ⟨g1, g2⟩ := gen (3 / 5) (4 / 5) (by norm_num) (by norm_num) _ _ rfl rfl
    have e0 : (!![5 / 3 * z, 4 / 3; 4 / 3, 5 / 3 * z⁻¹] *ᵥ v) 0 =
        (1 / ((3 / 5 : ℝ) : ℂ)) * z * v 0 + (((4 / 5 : ℝ) : ℂ) / ((3 / 5 : ℝ) : ℂ)) * v 1 := by
      rw [mv0]; push_cast; ring
    have e1 : (!![5 / 3 * z, 4 / 3; 4 / 3, 5 / 3 * z⁻¹] *ᵥ v) 1 =
        (((4 / 5 : ℝ) : ℂ) / ((3 / 5 : ℝ) : ℂ)) * v 0 + (1 / ((3 / 5 : ℝ) : ℂ)) * z⁻¹ * v 1 := by
      rw [mv1]; push_cast; ring
    rw [e0, e1]
    exact fin _ _ g1 g2
  · obtain ⟨g1, g2⟩ := gen (12 / 13) (5 / 13) (by norm_num) (by norm_num) _ _ rfl rfl
    have e0 : (!![13 / 12 * z, 5 / 12; 5 / 12, 13 / 12 * z⁻¹] *ᵥ v) 0 =
        (1 / ((12 / 13 : ℝ) : ℂ)) * z * v 0 + (((5 / 13 : ℝ) : ℂ) / ((12 / 13 : ℝ) : ℂ)) * v 1 := by
      rw [mv0]; push_cast; ring
    have e1 : (!![13 / 12 * z, 5 / 12; 5 / 12, 13 / 12 * z⁻¹] *ᵥ v) 1 =
        (((5 / 13 : ℝ) : ℂ) / ((12 / 13 : ℝ) : ℂ)) * v 0 + (1 / ((12 / 13 : ℝ) : ℂ)) * z⁻¹ * v 1 := by
      rw [mv1]; push_cast; ring
    rw [e0, e1]
    exact fin _ _ g1 g2

/-- Inside the punctured disc no block trace lies in the real interval `[-2, 2]`. -/
lemma tr_ne {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ < 1) (k : ℕ) (r : ℝ) (hr : |r| ≤ 2) :
    tr z k ≠ r := by
  intro ht
  have loss (L x : ℕ) (v : Fin 2 → ℂ) :
      ‖(PZ z x L *ᵥ v) 0‖ ^ 2 - ‖(PZ z x L *ᵥ v) 1‖ ^ 2 ≤ ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2 := by
    induction L generalizing x v with
    | zero => simp [PZ]
    | succ L ih =>
      rw [PZ, ← Matrix.mulVec_mulVec]
      exact (ih _ _).trans (flux_site h0 h1 _ v).1
  obtain ⟨L, hL⟩ : ∃ L, Nat.fib (k + 1) = L + 1 :=
    ⟨Nat.fib (k + 1) - 1, by have := Nat.fib_pos.2 (show 0 < k + 1 by omega); omega⟩
  -- an eigenvalue of modulus one
  have s0 : 0 ≤ 4 - r ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  obtain ⟨q, sq⟩ : ∃ q : ℝ, q ^ 2 = 4 - r ^ 2 := ⟨_, Real.sq_sqrt s0⟩
  obtain ⟨l, hl⟩ : ∃ l : ℂ, l = ⟨r / 2, q / 2⟩ := ⟨_, rfl⟩
  have l1 : ‖l‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, hl, Complex.normSq_apply]; nlinarith
  have l2 : l ^ 2 - r * l + 1 = 0 := by
    rw [hl]
    apply Complex.ext <;> simp [pow_two] <;> nlinarith
  have d := PZ_det h0 (Nat.fib (k + 1)) 0
  unfold tr at ht
  set M := PZ z 0 (Nat.fib (k + 1)) with hM
  have dz : (M - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    rw [det_fin_two] at d ⊢
    rw [trace_fin_two] at ht
    simp
    linear_combination d + l2 - l * ht
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 dz
  have ev : M *ᵥ v = l • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv'
    exact hv'
  have st : ‖(M *ᵥ v) 0‖ ^ 2 - ‖(M *ᵥ v) 1‖ ^ 2 < ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2 := by
    rw [hM, hL, PZ, ← Matrix.mulVec_mulVec]
    exact (loss _ _ _).trans_lt ((flux_site h0 h1 _ v).2 hv)
  rw [ev] at st
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, l1, one_mul] at st
  exact lt_irrefl _ st

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Matrix Finset

/-- Squared Euclidean norm. -/
noncomputable def N2 (v : Fin 2 → ℂ) : ℝ := ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2

lemma N2_nonneg (v : Fin 2 → ℂ) : 0 ≤ N2 v := by unfold N2; positivity

lemma nrm_add (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

lemma N2_step {z : ℂ} (h1 : 9 / 10 ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) (y : ℕ) (v : Fin 2 → ℂ) :
    N2 (TZ z y *ᵥ v) ≤ 11 * N2 v := by
  have z0 : 0 < ‖z‖ := by linarith
  have zi : ‖z⁻¹‖ ^ 2 ≤ 100 / 81 := by
    rw [norm_inv, inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    have := pow_le_pow_left₀ (by norm_num) h1 2
    norm_num at this ⊢; linarith
  have zz : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ z0.le h2
  have gen (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 2 * (p ^ 2 * (100 / 81) + q ^ 2) ≤ 11) :
      N2 (!![(p : ℂ) * z, (q : ℂ); (q : ℂ), (p : ℂ) * z⁻¹] *ᵥ v) ≤ 11 * N2 v := by
    unfold N2
    rw [mv0, mv1]
    have a := nrm_add ((p : ℂ) * z * v 0) ((q : ℂ) * v 1)
    have b := nrm_add ((q : ℂ) * v 0) ((p : ℂ) * z⁻¹ * v 1)
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at a b
    have c := mul_le_mul_of_nonneg_left zz (by positivity : 0 ≤ p ^ 2 * ‖v 0‖ ^ 2)
    have d := mul_le_mul_of_nonneg_left zi (by positivity : 0 ≤ p ^ 2 * ‖v 1‖ ^ 2)
    have e := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
    nlinarith [mul_nonneg (sq_nonneg p) (sq_nonneg ‖v 0‖)]
  unfold TZ
  split_ifs
  · have := gen (5 / 3) (4 / 3) (by norm_num) (by norm_num) (by norm_num)
    push_cast at this; exact this
  · have := gen (13 / 12) (5 / 12) (by norm_num) (by norm_num) (by norm_num)
    push_cast at this; exact this

/-- A solution of the transfer equation on the half-line with finite mass, for a parameter `z`
with `9 / 10 ≤ ‖z‖ < 1`. -/
structure Sol (z : ℂ) (Φ : ℕ → Fin 2 → ℂ) : Prop where
  lo : 9 / 10 ≤ ‖z‖
  hi : ‖z‖ < 1
  eq : ∀ i, Φ (i + 1) = TZ z (i + 1) *ᵥ Φ i
  sm : Summable fun i => N2 (Φ i)

lemma Sol.ne {z : ℂ} {Φ : ℕ → Fin 2 → ℂ} (h : Sol z Φ) : z ≠ 0 := by
  intro hz; have := h.lo; rw [hz, norm_zero] at this; norm_num at this

/-- Mass at the indices from `Y` on. -/
noncomputable def Tl (Φ : ℕ → Fin 2 → ℂ) (Y : ℕ) : ℝ := ∑' i, N2 (Φ (i + Y))

section
variable {z : ℂ} {Φ : ℕ → Fin 2 → ℂ} (h : Sol z Φ)
include h

lemma Tl_sm (Y : ℕ) : Summable fun i => N2 (Φ (i + Y)) := (summable_nat_add_iff Y).2 h.sm

omit h in
lemma Tl_nonneg (Y : ℕ) : 0 ≤ Tl Φ Y := tsum_nonneg fun _ => N2_nonneg _

lemma Tl_split (Y K : ℕ) : ∑ i ∈ range K, N2 (Φ (i + Y)) + Tl Φ (Y + K) = Tl Φ Y := by
  have := (Tl_sm h Y).sum_add_tsum_nat_add K
  rw [Tl, Tl, ← this]
  congr 1
  exact tsum_congr fun i => by rw [show i + K + Y = i + (Y + K) by ring]

lemma Tl_anti {Y Z : ℕ} (hYZ : Y ≤ Z) : Tl Φ Z ≤ Tl Φ Y := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hYZ
  rw [← Tl_split h Y K]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => N2_nonneg _)

lemma Tl_part (Y K : ℕ) : ∑ i ∈ range K, N2 (Φ (i + Y)) ≤ Tl Φ Y := by
  rw [← Tl_split h Y K]; exact le_add_of_nonneg_right (Tl_nonneg _)

lemma three (k : ℕ) (hk : 1 ≤ k) (x : ℕ) (hc : Cov k ((x + Nat.fib (k + 1) : ℕ) : ℤ)) :
    (N2 (Φ x) ≤ 2 * (‖tr z k‖ ^ 2 * N2 (Φ (x + Nat.fib (k + 1))) +
      N2 (Φ (x + 2 * Nat.fib (k + 1))))) ∧
    ‖tr z k‖ ^ 2 * N2 (Φ (x + Nat.fib (k + 1))) ≤
      2 * (N2 (Φ x) + N2 (Φ (x + 2 * Nat.fib (k + 1)))) := by
  have e := three_term h.ne hk Φ h.eq x hc
  have g (i : Fin 2) := congrFun e i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at g
  set A := Φ x
  set B := Φ (x + Nat.fib (k + 1))
  set C := Φ (x + 2 * Nat.fib (k + 1))
  constructor
  · have k1 (i : Fin 2) : ‖A i‖ ^ 2 ≤ 2 * (‖tr z k‖ ^ 2 * ‖B i‖ ^ 2 + ‖C i‖ ^ 2) := by
      have := nrm_add (tr z k * B i) (-(C i))
      rw [show tr z k * B i + -(C i) = A i by linear_combination -(g i), norm_neg, norm_mul,
        mul_pow] at this
      exact this
    unfold N2; linarith [k1 0, k1 1]
  · have k1 (i : Fin 2) : ‖tr z k‖ ^ 2 * ‖B i‖ ^ 2 ≤ 2 * (‖A i‖ ^ 2 + ‖C i‖ ^ 2) := by
      have := nrm_add (A i) (C i)
      rw [show A i + C i = tr z k * B i by linear_combination g i, norm_mul, mul_pow] at this
      exact this
    unfold N2; linarith [k1 0, k1 1]

/-- If the block trace of level `k` is at most `3`, then a fixed part of the mass has index at
least `fib k - 1`. -/
lemma mass_far (k : ℕ) (hk : 1 ≤ k) (ht : ‖tr z k‖ ≤ 3) :
    Tl Φ 0 ≤ 21 * Tl Φ (Nat.fib k - 1) := by
  set g := Nat.fib k - 1 with hg
  have f3 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have fk : 0 < Nat.fib k := Nat.fib_pos.2 hk
  have fm : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
  have t9 : ‖tr z k‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg (tr z k)]
  have pt (x : ℕ) (hx : x ∈ range g) : N2 (Φ (x + 0)) ≤
      18 * N2 (Φ (x + Nat.fib (k + 1))) + 2 * N2 (Φ (x + 2 * Nat.fib (k + 1))) := by
    have hx' := mem_range.1 hx
    have := (three h k hk x (fun m h1 h2 => not_bad k m (by push_cast at h1; omega)
      (by rw [f3]; push_cast at h2 ⊢; omega))).1
    rw [add_zero]
    have := mul_le_mul_of_nonneg_right t9 (N2_nonneg (Φ (x + Nat.fib (k + 1))))
    linarith
  have s := sum_le_sum pt
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at s
  have a1 := (Tl_part h (Nat.fib (k + 1)) g).trans (Tl_anti h (show g ≤ Nat.fib (k + 1) by omega))
  have a2 := (Tl_part h (2 * Nat.fib (k + 1)) g).trans
    (Tl_anti h (show g ≤ 2 * Nat.fib (k + 1) by omega))
  have a3 := Tl_split h 0 g
  rw [zero_add] at a3
  linarith

/-- If `k ≥ 4`, the block traces of levels `k` and `k + 1` are at least `220` in modulus and
`Y ≥ fib (k + 2) + 2`, then the mass from `Y` on is at most one sixteenth of the mass from
`Y - (fib (k + 2) + 2)` on. -/
lemma mass_decay (k : ℕ) (hk : 4 ≤ k) (h1 : 220 ≤ ‖tr z k‖) (h2 : 220 ≤ ‖tr z (k + 1)‖) (Y : ℕ)
    (hY : Nat.fib (k + 2) + 2 ≤ Y) : Tl Φ Y ≤ Tl Φ (Y - (Nat.fib (k + 2) + 2)) / 16 := by
  set L := Nat.fib (k + 2) + 2 with hL
  have fm : Nat.fib (k + 1) ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega)
  have st (y : ℕ) : N2 (Φ (y + 1)) ≤ 11 * N2 (Φ y) := by
    rw [h.eq]; exact N2_step h.lo h.hi.le _ _
  -- the sum over the twelve neighbours `y - s ± f`
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ, ∀ y, R y = ∑ s ∈ range 3, ∑ f ∈ ({Nat.fib (k + 1), Nat.fib (k + 2)} : Finset ℕ),
      (N2 (Φ (y - s - f)) + N2 (Φ (y - s + f))) := ⟨_, fun _ => rfl⟩
  have pt (y : ℕ) (hy : Y ≤ y) : N2 (Φ y) ≤ 242 / 48400 * R y := by
    have one (j : ℕ) (hj : 4 ≤ j) (hf : Nat.fib (j + 1) ∈ ({Nat.fib (k + 1), Nat.fib (k + 2)} : Finset ℕ))
        (hl : Nat.fib (j + 1) ≤ Nat.fib (k + 2)) (ht : 220 ≤ ‖tr z j‖) (s : ℕ) (hs : s ≤ 2)
        (hc : Cov j ((y : ℤ) - s)) : N2 (Φ (y - s)) ≤ 2 / 48400 * R y := by
      have e1 : y - s - Nat.fib (j + 1) + Nat.fib (j + 1) = y - s := by omega
      have e2 : y - s - Nat.fib (j + 1) + 2 * Nat.fib (j + 1) = y - s + Nat.fib (j + 1) := by omega
      have := (three h j (by omega) (y - s - Nat.fib (j + 1)) (by
        rw [e1, Nat.cast_sub (by omega)]; exact hc)).2
      rw [e1, e2] at this
      have t2 : (48400 : ℝ) ≤ ‖tr z j‖ ^ 2 := by nlinarith
      have t3 := mul_le_mul_of_nonneg_right t2 (N2_nonneg (Φ (y - s)))
      have t4 : N2 (Φ (y - s - Nat.fib (j + 1))) + N2 (Φ (y - s + Nat.fib (j + 1))) ≤ R y := by
        rw [hR]
        have q1 := single_le_sum (f := fun f => N2 (Φ (y - s - f)) + N2 (Φ (y - s + f)))
          (fun f _ => add_nonneg (N2_nonneg _) (N2_nonneg _)) hf
        exact q1.trans (single_le_sum (f := fun s => ∑ f ∈ ({Nat.fib (k + 1), Nat.fib (k + 2)} : Finset ℕ),
          (N2 (Φ (y - s - f)) + N2 (Φ (y - s + f))))
          (fun s _ => sum_nonneg fun f _ => add_nonneg (N2_nonneg _) (N2_nonneg _))
          (mem_range.2 (by omega : s < 3)))
      linarith
    obtain ⟨s, s0, s2, hc⟩ := cover hk (y : ℤ)
    obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le s0
    have s2' : s ≤ 2 := by exact_mod_cast s2
    have b : N2 (Φ (y - s)) ≤ 2 / 48400 * R y := by
      rcases hc with hc | hc
      · exact one k hk (by simp) fm h1 s s2' hc
      · exact one (k + 1) (by omega) (by simp) le_rfl h2 s s2' hc
    have c : N2 (Φ y) ≤ 121 * N2 (Φ (y - s)) := by
      have p := N2_nonneg (Φ (y - s))
      interval_cases s
      · rw [Nat.sub_zero] at p ⊢; linarith
      · have := st (y - 1); rw [show y - 1 + 1 = y by omega] at this; linarith
      · have a := st (y - 2)
        have b := st (y - 1)
        rw [show y - 2 + 1 = y - 1 by omega] at a
        rw [show y - 1 + 1 = y by omega] at b
        linarith
    linarith
  have sg (s f : ℕ) (hs : s < 3) (hf : f ≤ Nat.fib (k + 2)) :
      HasSum (fun i => N2 (Φ (i + Y - s - f))) (Tl Φ (Y - s - f)) ∧
      HasSum (fun i => N2 (Φ (i + Y - s + f))) (Tl Φ (Y - s + f)) := by
    constructor
    · rw [show (fun i => N2 (Φ (i + Y - s - f))) = fun i => N2 (Φ (i + (Y - s - f))) from
        funext fun i => by congr 2; omega]
      exact (Tl_sm h (Y - s - f)).hasSum
    · rw [show (fun i => N2 (Φ (i + Y - s + f))) = fun i => N2 (Φ (i + (Y - s + f))) from
        funext fun i => by congr 2; omega]
      exact (Tl_sm h (Y - s + f)).hasSum
  have sR : HasSum (fun i => R (i + Y)) (∑ s ∈ range 3, ∑ f ∈ ({Nat.fib (k + 1), Nat.fib (k + 2)} : Finset ℕ),
      (Tl Φ (Y - s - f) + Tl Φ (Y - s + f))) := by
    simp only [hR]
    refine hasSum_sum fun s hs => hasSum_sum fun f hf => ?_
    have hf' : f ≤ Nat.fib (k + 2) := by
      rw [mem_insert, mem_singleton] at hf; rcases hf with rfl | rfl <;> omega
    exact (sg s f (mem_range.1 hs) hf').1.add (sg s f (mem_range.1 hs) hf').2
  have m := hasSum_le (fun i => pt (i + Y) (by omega)) (Tl_sm h Y).hasSum (sR.mul_left (242 / 48400))
  change Tl Φ Y ≤ _ at m
  have T0 : 0 ≤ Tl Φ (Y - L) := Tl_nonneg _
  have b : ∑ s ∈ range 3, ∑ f ∈ ({Nat.fib (k + 1), Nat.fib (k + 2)} : Finset ℕ),
      (Tl Φ (Y - s - f) + Tl Φ (Y - s + f)) ≤ 12 * Tl Φ (Y - L) := by
    calc _ ≤ ∑ s ∈ range 3, 4 * Tl Φ (Y - L) := by
          refine sum_le_sum fun s hs => ?_
          have hs' := mem_range.1 hs
          calc _ ≤ ∑ f ∈ ({Nat.fib (k + 1), Nat.fib (k + 2)} : Finset ℕ), 2 * Tl Φ (Y - L) := by
                refine sum_le_sum fun f hf => ?_
                have hf' : f ≤ Nat.fib (k + 2) := by
                  rw [mem_insert, mem_singleton] at hf; rcases hf with rfl | rfl <;> omega
                have a := Tl_anti h (show Y - L ≤ Y - s - f by omega)
                have b := Tl_anti h (show Y - L ≤ Y - s + f by omega)
                linarith
            _ ≤ 4 * Tl Φ (Y - L) := by
                rw [sum_const, nsmul_eq_mul]
                have : ((({Nat.fib (k + 1), Nat.fib (k + 2)} : Finset ℕ).card : ℕ) : ℝ) ≤ 2 := by
                  exact_mod_cast card_le_two
                nlinarith
      _ = 12 * Tl Φ (Y - L) := by rw [sum_const, card_range]; norm_num; ring
  linarith

/-- Second moment bound from two consecutive large traces. -/
lemma moment_le (k : ℕ) (hk : 4 ≤ k) (h1 : 220 ≤ ‖tr z k‖) (h2 : 220 ≤ ‖tr z (k + 1)‖) (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ) + 1) ^ 2 * N2 (Φ i) ≤ 2 * ((Nat.fib (k + 2) : ℝ) + 2) ^ 2 * Tl Φ 0 := by
  set L := Nat.fib (k + 2) + 2 with hL
  have Lc : (Nat.fib (k + 2) : ℝ) + 2 = (L : ℝ) := by rw [hL]; push_cast; ring
  rw [Lc]
  have T0 := Tl_nonneg (Φ := Φ) 0
  have dec (m : ℕ) : Tl Φ (m * L) ≤ Tl Φ 0 / 16 ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := mass_decay h k hk h1 h2 ((m + 1) * L) (Nat.le_mul_of_pos_left _ (by omega))
      rw [← hL, show (m + 1) * L - L = m * L by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]] at this
      rw [pow_succ, ← div_div]; linarith
  have main (m : ℕ) : ∑ i ∈ range (m * L), ((i : ℝ) + 1) ^ 2 * N2 (Φ i) ≤
      (2 - 2 / 4 ^ m) * ((L : ℝ) ^ 2 * Tl Φ 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (m + 1) * L = m * L + L by ring, sum_range_add]
      have piece : ∑ x ∈ range L, (((m * L + x : ℕ) : ℝ) + 1) ^ 2 * N2 (Φ (m * L + x)) ≤
          (((m : ℝ) + 1) * L) ^ 2 * (Tl Φ 0 / 16 ^ m) := by
        refine le_trans (sum_le_sum (g := fun x => (((m : ℝ) + 1) * L) ^ 2 * N2 (Φ (x + m * L)))
          fun x hx => ?_) ?_
        · have hx' : ((x : ℝ) + 1) ≤ L := by exact_mod_cast mem_range.1 hx
          rw [add_comm x]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (N2_nonneg _)
          push_cast; linarith
        · rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left ((Tl_part h _ _).trans (dec m)) (by positivity)
      have m4 : ((m : ℝ) + 1) ^ 2 ≤ 4 ^ m := by
        have : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
        calc _ ≤ ((2 : ℝ) ^ m) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
          _ = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have e16 : (16 : ℝ) ^ m = 4 ^ m * 4 ^ m := by rw [← mul_pow]; norm_num
      have p4 : (0 : ℝ) < 4 ^ m := by positivity
      have w : (((m : ℝ) + 1) * L) ^ 2 * (Tl Φ 0 / 16 ^ m) ≤ 1 / 4 ^ m * ((L : ℝ) ^ 2 * Tl Φ 0) := by
        have : (((m : ℝ) + 1) * L) ^ 2 * (Tl Φ 0 / 16 ^ m) =
            (((m : ℝ) + 1) ^ 2 / 16 ^ m) * ((L : ℝ) ^ 2 * Tl Φ 0) := by ring
        rw [this]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [e16, div_le_div_iff₀ (by positivity) p4]; nlinarith
      have e4 : (2 : ℝ) / 4 ^ (m + 1) = 1 / 2 * (1 / 4 ^ m) := by rw [pow_succ]; field_simp; norm_num
      have e5 : (2 : ℝ) / 4 ^ m = 2 * (1 / 4 ^ m) := by ring
      rw [e4]; rw [e5] at ih
      have : 0 ≤ 1 / (4 : ℝ) ^ m * ((L : ℝ) ^ 2 * Tl Φ 0) := by positivity
      linarith
  have nL : n ≤ n * L := Nat.le_mul_of_pos_right _ (by omega)
  calc _ ≤ ∑ i ∈ range (n * L), ((i : ℝ) + 1) ^ 2 * N2 (Φ i) :=
        sum_le_sum_of_subset_of_nonneg (range_mono nL) fun _ _ _ =>
          mul_nonneg (by positivity) (N2_nonneg _)
    _ ≤ _ := main n
    _ ≤ 2 * ((L : ℝ) ^ 2 * Tl Φ 0) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
    _ = _ := by ring

end

end

section
open Metric Set

/-- Two-sided Harnack inequality at half the radius for the real part of an analytic function,
if this real part is positive on the ball. -/
lemma harnack {f : ℂ → ℂ} {c z : ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hp : ∀ w ∈ ball c r, 0 < (f w).re) (hz : dist z c ≤ r / 2) :
    (f c).re / 3 ≤ (f z).re ∧ (f z).re ≤ 3 * (f c).re := by
  have hc : c ∈ ball c r := mem_ball_self hr
  have hzb : z ∈ ball c r := lt_of_le_of_lt hz (by linarith)
  have a0 := hp c hc
  have nz (w : ℂ) (hw : w ∈ ball c r) : f w + star (f c) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [hp w hw]
  have dφ : DifferentiableOn ℂ (fun w => (f w - f c) / (f w + star (f c))) (ball c r) :=
    (hf.sub_const _).div (hf.add_const _) nz
  have lt (w : ℂ) (hw : w ∈ ball c r) :
      ‖(f w - f c) / (f w + star (f c))‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.2 (nz w hw))]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    nlinarith [mul_pos (hp w hw) a0]
  have s := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1) dφ (fun w hw => by
    simp only [sub_self, zero_div, mem_closedBall, dist_zero_right]; exact lt w hw) hzb
  simp only [sub_self, zero_div, dist_zero_right] at s
  have s2 : ‖(f z - f c) / (f z + star (f c))‖ ≤ 1 / 2 := by
    refine s.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq ?_)
    field_simp
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (nz z hzb))] at s2
  have s3 := pow_le_pow_left₀ (norm_nonneg _) s2 2
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply] at s3
  simp at s3
  have hzp := hp z hzb
  have s4 : ((f z).re - (f c).re) ^ 2 ≤ (((f z).re + (f c).re) / 2) ^ 2 := by
    nlinarith [sq_nonneg ((f z).im - (f c).im)]
  have := abs_le_of_sq_le_sq' s4 (by linarith)
  constructor <;> linarith [this.1, this.2]

/-- A nonvanishing analytic function with values in the unit disc is, at half the radius, in
modulus at most the cube root of the modulus of its value at the centre. -/
lemma cube_bound {w : ℂ → ℂ} {c z : ℂ} {r : ℝ} (hr : 0 < r) (hw : DifferentiableOn ℂ w (ball c r))
    (h0 : ∀ x ∈ ball c r, w x ≠ 0) (h1 : ∀ x ∈ ball c r, ‖w x‖ < 1) (hz : dist z c ≤ r / 2) :
    ‖w z‖ ^ 3 ≤ ‖w c‖ := by
  have hc : c ∈ ball c r := mem_ball_self hr
  have hzb : z ∈ ball c r := lt_of_le_of_lt hz (by linarith)
  have dw : DifferentiableOn ℂ (fun x => deriv w x / w x) (ball c r) :=
    (hw.deriv isOpen_ball).div hw h0
  obtain ⟨F, hF⟩ := dw.isExactOn_ball
  have hE (x : ℂ) (hx : x ∈ ball c r) : HasDerivAt (fun y => w y * Complex.exp (-F y)) 0 x := by
    have a := (hw.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
    have b := (hF x hx).neg.cexp
    have k : w x * (deriv w x / w x) = deriv w x := mul_div_cancel₀ _ (h0 x hx)
    have s : HasDerivAt (fun y => w y * Complex.exp (-F y)) (deriv w x * Complex.exp (-F x) +
        w x * (Complex.exp (-F x) * -(deriv w x / w x))) x := a.mul b
    have e : deriv w x * Complex.exp (-F x) +
        w x * (Complex.exp (-F x) * -(deriv w x / w x)) = 0 := by
      linear_combination (-Complex.exp (-F x)) * k
    rwa [e] at s
  obtain ⟨k, hk⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
    (fun x hx => (hE x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hE x hx).deriv)
  have wx (x : ℂ) (hx : x ∈ ball c r) : w x = k * Complex.exp (F x) := by
    rw [← hk x hx, mul_assoc, ← Complex.exp_add]; simp
  have k0 : k ≠ 0 := fun h => h0 c hc (by rw [wx c hc, h, zero_mul])
  have wn (x : ℂ) (hx : x ∈ ball c r) :
      ‖w x‖ = Real.exp (-((-F x - Complex.log k).re)) := by
    rw [wx x hx, norm_mul, Complex.norm_exp]
    simp only [Complex.sub_re, Complex.neg_re, Complex.log_re]
    rw [show -(-(F x).re - Real.log ‖k‖) = Real.log ‖k‖ + (F x).re by ring, Real.exp_add,
      Real.exp_log (norm_pos_iff.2 k0)]
  have dF : DifferentiableOn ℂ (fun x => -F x - Complex.log k) (ball c r) :=
    fun x hx => ((hF x hx).differentiableAt.neg.sub_const _).differentiableWithinAt
  have hp (x : ℂ) (hx : x ∈ ball c r) : 0 < (-F x - Complex.log k).re := by
    have := h1 x hx
    rw [wn x hx, Real.exp_lt_one_iff] at this
    linarith
  have := (harnack hr dF hp hz).1
  rw [wn z hzb, wn c hc, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  push_cast; linarith

/-- If an analytic function omits the interval `[-2, 2]` and has modulus at least `10793862`
at the centre, then its modulus is at least `220` at half the radius. -/
lemma large_stays {t : ℂ → ℂ} {c z : ℂ} {r : ℝ} (hr : 0 < r) (ht : DifferentiableOn ℂ t (ball c r))
    (hn : ∀ x ∈ ball c r, ∀ s : ℝ, |s| ≤ 2 → t x ≠ s) (hz : dist z c ≤ r / 2)
    (hc : 10793862 ≤ ‖t c‖) : 220 ≤ ‖t z‖ := by
  have hcb : c ∈ ball c r := mem_ball_self hr
  have hzb : z ∈ ball c r := lt_of_le_of_lt hz (by linarith)
  have n1 (x : ℂ) (hx : x ∈ ball c r) : t x + 2 ≠ 0 := fun h =>
    hn x hx (-2) (by norm_num) (by push_cast; linear_combination h)
  obtain ⟨q, hq⟩ : ∃ q : ℂ → ℂ, ∀ x, q x = (t x - 2) / (t x + 2) := ⟨_, fun _ => rfl⟩
  have sl (x : ℂ) (hx : x ∈ ball c r) : q x ∈ Complex.slitPlane := by
    by_contra h
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = -(q x).re := ⟨_, rfl⟩
    have s0 : 0 ≤ s := by linarith
    have e : q x = -(s : ℂ) := by apply Complex.ext <;> simp [hs, h2]
    rw [hq, div_eq_iff (n1 x hx)] at e
    have sp : (1 + s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + s : ℝ) ≠ 0)
    refine hn x hx (2 * (1 - s) / (1 + s)) ?_ ?_
    · rw [abs_div, abs_of_pos (by linarith : 0 < 1 + s), div_le_iff₀ (by linarith), abs_le]
      constructor <;> linarith
    · push_cast
      rw [eq_div_iff sp]; linear_combination e
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, ∀ x, g x = q x ^ (1 / 2 : ℂ) := ⟨_, fun _ => rfl⟩
  have gsq (x : ℂ) : g x ^ 2 = q x := by
    rw [hg, ← Complex.cpow_nat_mul]; norm_num
  have gre (x : ℂ) (hx : x ∈ ball c r) : 0 < (g x).re := by
    have q0 := Complex.slitPlane_ne_zero (sl x hx)
    rw [hg, Complex.cpow_def_of_ne_zero q0, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have im : (Complex.log (q x) * (1 / 2)).im = (q x).arg / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal,
        Complex.log_im]; ring
    rw [im]
    have a1 := Complex.neg_pi_lt_arg (q x)
    have a2 := lt_of_le_of_ne (Complex.arg_le_pi (q x)) (Complex.slitPlane_arg_ne_pi (sl x hx))
    constructor <;> linarith
  have dg : DifferentiableOn ℂ g (ball c r) := by
    have : DifferentiableOn ℂ (fun x => q x ^ (1 / 2 : ℂ)) (ball c r) := by
      have dq : DifferentiableOn ℂ q (ball c r) :=
        ((ht.sub_const 2).div (ht.add_const 2) n1).congr fun x _ => hq x
      exact dq.cpow_const fun x hx => sl x hx
    exact this.congr fun x _ => hg x
  have n2 (x : ℂ) (hx : x ∈ ball c r) : 1 + g x ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith [gre x hx]
  have n3 (x : ℂ) (hx : x ∈ ball c r) : 1 - g x ≠ 0 := fun h => by
    have e : g x = 1 := by linear_combination -h
    have e2 := gsq x
    rw [e, hq, eq_div_iff (n1 x hx)] at e2
    have : (4 : ℂ) = 0 := by linear_combination e2
    norm_num at this
  obtain ⟨w, hw⟩ : ∃ w : ℂ → ℂ, ∀ x, w x = (1 - g x) / (1 + g x) := ⟨_, fun _ => rfl⟩
  have w0 (x : ℂ) (hx : x ∈ ball c r) : w x ≠ 0 := by
    rw [hw]; exact div_ne_zero (n3 x hx) (n2 x hx)
  have w1 (x : ℂ) (hx : x ∈ ball c r) : ‖w x‖ < 1 := by
    rw [hw, norm_div, div_lt_one (norm_pos_iff.2 (n2 x hx))]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    nlinarith [gre x hx]
  have dw : DifferentiableOn ℂ w (ball c r) :=
    (((differentiableOn_const 1).sub dg).div ((differentiableOn_const 1).add dg) n2).congr
      fun x _ => hw x
  have tw (x : ℂ) (hx : x ∈ ball c r) : t x = w x + (w x)⁻¹ := by
    have a := n2 x hx
    have b := n3 x hx
    have e2 := gsq x
    rw [hq, eq_div_iff (n1 x hx)] at e2
    rw [hw, inv_div, div_add_div _ _ a b, eq_div_iff (mul_ne_zero a b)]
    linear_combination -e2
  have cb := cube_bound hr dw w0 w1 hz
  -- small at the centre
  have p1 : 0 < ‖w c‖ := norm_pos_iff.2 (w0 c hcb)
  have p2 : 0 < ‖w z‖ := norm_pos_iff.2 (w0 z hzb)
  have c1 : ‖w c‖ ≤ 1 / 221 ^ 3 := by
    have : ‖t c‖ ≤ ‖w c‖ + ‖w c‖⁻¹ := by
      rw [tw c hcb, ← norm_inv]; exact norm_add_le _ _
    have l : (221 : ℝ) ^ 3 ≤ ‖w c‖⁻¹ := by norm_num; linarith [w1 c hcb]
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ ‖w c‖ * ‖w c‖⁻¹ := mul_le_mul_of_nonneg_left l p1.le
      _ = 1 := mul_inv_cancel₀ p1.ne'
  have c2 : ‖w z‖ ≤ 1 / 221 := by
    by_contra! h
    have := pow_lt_pow_left₀ h (by positivity) (three_ne_zero)
    rw [div_pow, one_pow] at this
    linarith
  have c3 : 221 ≤ ‖w z‖⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) p2]; linarith [c2, show (221 : ℝ)⁻¹ = 1 / 221 by norm_num]
  have : ‖w z‖⁻¹ - ‖w z‖ ≤ ‖t z‖ := by
    rw [tw z hzb, add_comm, ← norm_inv]
    have := norm_sub_norm_le (w z)⁻¹ (-w z)
    rwa [norm_neg, sub_neg_eq_add] at this
  linarith [w1 z hzb]

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset Metric Filter Topology

lemma fib_double (k n : ℕ) (hk : 1 ≤ k) : Nat.fib (k + n) ≤ 2 ^ n * Nat.fib k := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨j, hj⟩ : ∃ j, k + n = j + 1 := ⟨k + n - 1, by omega⟩
    have a : Nat.fib (k + (n + 1)) = Nat.fib j + Nat.fib (j + 1) := by
      rw [show k + (n + 1) = j + 2 by omega, Nat.fib_add_two]
    have b : Nat.fib j ≤ Nat.fib (j + 1) := Nat.fib_mono (by omega)
    rw [hj] at ih
    rw [a, pow_succ, mul_right_comm]; omega

/-- If the traces at two consecutive levels are above `3` and the one before is at most `3`,
the later traces are bounded below by `3 * 2 ^ i`. -/
lemma growth {z : ℂ} (hz : z ≠ 0) {k : ℕ} (hk : 1 ≤ k) (h0 : ‖tr z k‖ ≤ 3)
    (h1 : 3 < ‖tr z (k + 1)‖) (h2 : 3 < ‖tr z (k + 2)‖) (i : ℕ) :
    3 * 2 ^ i ≤ ‖tr z (k + 2 + i)‖ := by
  have key : ∀ i : ℕ, 3 < ‖tr z (k + 1 + i)‖ ∧ 3 * 2 ^ i ≤ ‖tr z (k + 2 + i)‖ ∧
      3 < ‖tr z (k + 2 + i)‖ ∧
      3 * ‖tr z (k + i)‖ ≤ ‖tr z (k + 1 + i)‖ * ‖tr z (k + 2 + i)‖ := by
    intro i
    induction i with
    | zero => refine ⟨h1, by simpa using h2.le, h2, ?_⟩; simp only [add_zero]; nlinarith
    | succ i ih =>
      obtain ⟨a1, a2, a3, a4⟩ := ih
      have r := tr_rec hz (show 1 ≤ k + i by omega)
      rw [show k + i + 3 = k + 2 + (i + 1) by ring, show k + i + 2 = k + 2 + i by ring,
        show k + i + 1 = k + 1 + i by ring] at r
      have l : ‖tr z (k + 2 + i)‖ * ‖tr z (k + 1 + i)‖ - ‖tr z (k + i)‖ ≤
          ‖tr z (k + 2 + (i + 1))‖ := by
        rw [r, ← norm_mul]; exact norm_sub_norm_le _ _
      have d1 : 2 * ‖tr z (k + 2 + i)‖ ≤ ‖tr z (k + 2 + (i + 1))‖ := by nlinarith
      have d2 : 2 * ‖tr z (k + 1 + i)‖ ≤ ‖tr z (k + 2 + (i + 1))‖ := by nlinarith
      refine ⟨by rw [show k + 1 + (i + 1) = k + 2 + i by ring]; exact a3, ?_, by linarith, ?_⟩
      · rw [pow_succ]; linarith
      · rw [show k + (i + 1) = k + 1 + i by ring, show k + 1 + (i + 1) = k + 2 + i by ring]
        nlinarith
  exact (key i).2.1

/-- Either the finite-mass solutions at `z` have no mass, or there is a scale `F` with a lower
bound for the second moments at `z` and an upper bound for those at `z'`. -/
theorem scale {z z' : ℂ} {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 10) (hz : ‖z‖ = 1 - e)
    (hd : dist z' z ≤ e / 2) :
    (∀ Φ, Sol z Φ → Tl Φ 0 = 0) ∨ ∃ F : ℝ, 1 ≤ F ∧
      (∀ Φ, Sol z Φ → (Summable fun i : ℕ => ((i : ℝ) + 1) ^ 2 * N2 (Φ i)) →
        F ^ 2 * Tl Φ 0 ≤ 21 * ∑' i : ℕ, ((i : ℝ) + 1) ^ 2 * N2 (Φ i)) ∧
      (∀ Φ, Sol z' Φ → ∀ n, ∑ i ∈ range n, ((i : ℝ) + 1) ^ 2 * N2 (Φ i) ≤
        2 ^ 55 * F ^ 2 * Tl Φ 0) := by
  classical
  have z0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have z1 : ‖z‖ < 1 := by linarith
  by_cases hE : ∃ k, 1 ≤ k ∧ 3 < ‖tr z k‖ ∧ 3 < ‖tr z (k + 1)‖
  · right
    obtain ⟨m1, m2, m3⟩ := Nat.find_spec hE
    have mn := fun j (hj : j < Nat.find hE) => Nat.find_min hE hj
    set E := Nat.find hE
    have t1 : ‖tr z 1‖ ≤ 3 := by
      rw [tr_one, norm_mul]
      have a : ‖z + z⁻¹‖ ≤ 1 + 10 / 9 := by
        refine (norm_add_le _ _).trans (add_le_add z1.le ?_)
        rw [norm_inv, hz, inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
      norm_num
      linarith
    have E2 : 2 ≤ E := by
      by_contra h
      have : E = 1 := by omega
      rw [this] at m2; linarith
    obtain ⟨k, hk⟩ : ∃ k, E = k + 1 := ⟨E - 1, by omega⟩
    have k1 : 1 ≤ k := by omega
    have kl : ‖tr z k‖ ≤ 3 := by
      by_contra! h
      exact mn k (by omega) ⟨k1, h, by rw [← hk]; exact m2⟩
    rw [hk] at m2 m3
    have F1 : 1 ≤ Nat.fib k := Nat.fib_pos.2 k1
    refine ⟨Nat.fib k, by exact_mod_cast F1, fun Φ h sm => ?_, fun Φ h n => ?_⟩
    · have a := mass_far h k k1 kl
      set g := Nat.fib k - 1 with hg
      have gg : (g : ℝ) + 1 = Nat.fib k := by exact_mod_cast (by omega : g + 1 = Nat.fib k)
      have b : (Nat.fib k : ℝ) ^ 2 * Tl Φ g ≤ ∑' i : ℕ, ((i : ℝ) + 1) ^ 2 * N2 (Φ i) := by
        rw [← sm.sum_add_tsum_nat_add g, Tl, ← tsum_mul_left]
        refine le_trans (Summable.tsum_le_tsum (fun i => ?_) ((Tl_sm h g).mul_left _)
          ((summable_nat_add_iff g).2 sm))
          (le_add_of_nonneg_left (sum_nonneg fun _ _ => mul_nonneg (by positivity) (N2_nonneg _)))
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (N2_nonneg _)
        rw [← gg]; push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have c := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (Nat.fib k : ℝ) ^ 2)
      linarith
    · have big (i : ℕ) (hi : 22 ≤ i) : 220 ≤ ‖tr z' (k + 2 + i)‖ := by
        have sub : ball z e ⊆ {0}ᶜ := by
          intro x hx h
          rw [Set.mem_singleton_iff] at h
          rw [h, mem_ball, dist_zero_left, hz] at hx; linarith
        refine large_stays (t := fun x => tr x (k + 2 + i)) e0 ((tr_diff _).mono sub)
          (fun x hx s hs => tr_ne (sub hx) ?_ _ s hs) hd ?_
        · have := norm_sub_norm_le x z
          rw [mem_ball, dist_eq_norm] at hx; linarith
        · refine le_trans ?_ (growth z0 k1 kl m2 m3 i)
          calc (10793862 : ℝ) ≤ 3 * 2 ^ 22 := by norm_num
            _ ≤ 3 * 2 ^ i := mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) hi) (by norm_num)
      have a := moment_le h (k + 2 + 22) (by omega) (big 22 le_rfl) (big 23 (by norm_num)) n
      refine a.trans (mul_le_mul_of_nonneg_right ?_ (Tl_nonneg _))
      have b : (Nat.fib (k + 2 + 22 + 2) : ℝ) ≤ 2 ^ 26 * Nat.fib k := by
        exact_mod_cast fib_double k 26 k1
      have F1' : (1 : ℝ) ≤ Nat.fib k := by exact_mod_cast F1
      have c : (Nat.fib (k + 2 + 22 + 2) : ℝ) + 2 ≤ 2 ^ 27 * Nat.fib k := by norm_num at b ⊢; linarith
      have d := pow_le_pow_left₀ (by positivity) c 2
      calc _ ≤ 2 * (2 ^ 27 * (Nat.fib k : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left d (by norm_num)
        _ = _ := by ring
  · left
    push Not at hE
    intro Φ h
    have lim : Tendsto (fun Y => Tl Φ Y) atTop (𝓝 0) := tendsto_sum_nat_add fun i => N2 (Φ i)
    have T0 := Tl_nonneg (Φ := Φ) 0
    by_contra hne
    have pos : 0 < Tl Φ 0 / 22 := by have := lt_of_le_of_ne T0 (Ne.symm hne); positivity
    obtain ⟨Y, hY⟩ := (lim.eventually (gt_mem_nhds pos)).exists_forall_of_atTop
    have far (k : ℕ) (h5 : 5 ≤ k) (hkY : Y + 1 ≤ k) (ht : ‖tr z k‖ ≤ 3) : False := by
      have a := mass_far h k (by omega) ht
      have b := hY (Nat.fib k - 1) (by have := Nat.le_fib_self h5; omega)
      linarith
    by_cases ht : ‖tr z (Y + 5)‖ ≤ 3
    · exact far _ (by omega) (by omega) ht
    · exact far (Y + 5 + 1) (by omega) (by omega) (hE _ (by omega) (not_le.1 ht))

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset Filter Topology

/-- Generating functions of the two components of the walk. -/
noncomputable def gP (z : ℂ) (x : ℤ) : ℂ := ∑' t : ℕ, z ^ t * (stateAt t x).1
noncomputable def gM (z : ℂ) (x : ℤ) : ℂ := ∑' t : ℕ, z ^ t * (stateAt t x).2

section
variable {z : ℂ} (hz : ‖z‖ < 1)
include hz

lemma gen_summable (a : ℕ → ℂ) (ha : ∀ t, ‖a t‖ ≤ 1) : Summable fun t => z ^ t * a t := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) fun t => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) _) (ha t)

lemma gP_step (x : ℤ) (hx : x ≠ 0) : gP z x =
    z * (coinU (x - 1) * gP z (x - 1) + coinV (x - 1) * gM z (x - 1)) := by
  have s := gen_summable hz _ fun t => (state_norm_le t x).1
  have s1 := gen_summable hz _ fun t => (state_norm_le t (x - 1)).1
  have s2 := gen_summable hz _ fun t => (state_norm_le t (x - 1)).2
  unfold gP gM
  rw [s.tsum_eq_zero_add]
  have h0 : z ^ 0 * (stateAt 0 x).1 = 0 := by simp [stateAt_zero, initState, hx]
  rw [h0, zero_add, ← tsum_mul_left, ← tsum_mul_left,
    ← (s1.mul_left _).tsum_add (s2.mul_left _), ← tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [stateAt_succ, walkStep]
  ring

lemma gM_step (x : ℤ) : gM z x =
    z * (-coinV (x + 1) * gP z (x + 1) + coinU (x + 1) * gM z (x + 1)) := by
  have s := gen_summable hz _ fun t => (state_norm_le t x).2
  have s1 := gen_summable hz _ fun t => (state_norm_le t (x + 1)).1
  have s2 := gen_summable hz _ fun t => (state_norm_le t (x + 1)).2
  unfold gP gM
  rw [s.tsum_eq_zero_add]
  have h0 : z ^ 0 * (stateAt 0 x).2 = 0 := by
    by_cases hx : x = 0 <;> simp [stateAt_zero, initState, hx]
  rw [h0, zero_add, ← tsum_mul_left, ← tsum_mul_left,
    ← (s1.mul_left _).tsum_add (s2.mul_left _), ← tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [stateAt_succ, walkStep]
  ring

lemma gen_tail (a : ℕ → ℂ) (ha : ∀ t, ‖a t‖ ≤ 1) (n : ℕ) (h0 : ∀ t < n, a t = 0) :
    ‖∑' t, z ^ t * a t‖ ≤ ‖z‖ ^ n * (1 - ‖z‖)⁻¹ := by
  have hs := gen_summable hz a ha
  rw [← hs.sum_add_tsum_nat_add n, sum_eq_zero fun t ht => by
    rw [h0 t (mem_range.1 ht), mul_zero], zero_add]
  refine tsum_of_norm_bounded
    ((hasSum_geometric_of_lt_one (norm_nonneg z) hz).mul_left (‖z‖ ^ n)) fun t => ?_
  rw [norm_mul, norm_pow, add_comm, pow_add]
  exact mul_le_of_le_one_right (by positivity) (ha _)

lemma gen_decay (x : ℤ) : ‖gP z x‖ ≤ ‖z‖ ^ x.natAbs * (1 - ‖z‖)⁻¹ ∧
    ‖gM z x‖ ≤ ‖z‖ ^ x.natAbs * (1 - ‖z‖)⁻¹ := by
  have h (t : ℕ) (ht : t < x.natAbs) : stateAt t x = 0 :=
    stateAt_support t x (by rw [Int.abs_eq_natAbs]; exact_mod_cast ht)
  exact ⟨gen_tail hz _ (fun t => (state_norm_le t x).1) _ fun t ht => by rw [h t ht]; rfl,
    gen_tail hz _ (fun t => (state_norm_le t x).2) _ fun t ht => by rw [h t ht]; rfl⟩

end

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset Metric Filter Topology

lemma sum_congr_iff {β : Type*} {f g : β → ℝ} {a : ℝ} (h : ∀ b, f b = g b) :
    HasSum f a ↔ HasSum g a := by rw [funext h]

/-- Squared size of the generating function at the site `x`. -/
noncomputable def den (z : ℂ) (x : ℤ) : ℝ := ‖gP z x‖ ^ 2 + ‖gM z x‖ ^ 2

lemma den_nonneg (z : ℂ) (x : ℤ) : 0 ≤ den z x := by unfold den; positivity

section
variable {z : ℂ} (hz : ‖z‖ < 1)
include hz

lemma gP_zero : gP z 0 = 1 + z * (coinU (-1) * gP z (-1) + coinV (-1) * gM z (-1)) := by
  have s := gen_summable hz _ fun t => (state_norm_le t 0).1
  have s1 := gen_summable hz _ fun t => (state_norm_le t (-1)).1
  have s2 := gen_summable hz _ fun t => (state_norm_le t (-1)).2
  unfold gP gM
  rw [s.tsum_eq_zero_add]
  congr 1
  · simp [stateAt_zero, initState]
  · rw [← tsum_mul_left, ← tsum_mul_left, ← (s1.mul_left _).tsum_add (s2.mul_left _),
      ← tsum_mul_left]
    refine tsum_congr fun t => ?_
    rw [stateAt_succ, walkStep]
    simp only [zero_sub]
    ring

lemma sq_decay (x : ℤ) : ‖gP z x‖ ^ 2 ≤ (‖z‖ ^ 2) ^ x.natAbs * ((1 - ‖z‖)⁻¹) ^ 2 ∧
    ‖gM z x‖ ^ 2 ≤ (‖z‖ ^ 2) ^ x.natAbs * ((1 - ‖z‖)⁻¹) ^ 2 := by
  obtain ⟨a, b⟩ := gen_decay hz x
  have e : (‖z‖ ^ x.natAbs * (1 - ‖z‖)⁻¹) ^ 2 = (‖z‖ ^ 2) ^ x.natAbs * ((1 - ‖z‖)⁻¹) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm x.natAbs]
  rw [← e]
  exact ⟨pow_le_pow_left₀ (norm_nonneg _) a 2, pow_le_pow_left₀ (norm_nonneg _) b 2⟩

lemma wt_summable : Summable fun x : ℤ => (1 + (x : ℝ) ^ 2) * (‖z‖ ^ 2) ^ x.natAbs := by
  have q : ‖(‖z‖ ^ 2 : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have s : Summable fun n : ℕ => (1 + (n : ℝ) ^ 2) * (‖z‖ ^ 2) ^ n := by
    have a := summable_geometric_of_norm_lt_one q
    have b := summable_pow_mul_geometric_of_norm_lt_one 2 q
    exact (a.add b).congr fun n => by ring
  refine Summable.of_nat_of_neg (by simpa using s) ?_
  simpa using s

lemma P_summable : Summable fun x : ℤ => (1 + (x : ℝ) ^ 2) * ‖gP z x‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => by
    have := mul_le_mul_of_nonneg_left (sq_decay hz x).1 (by positivity : 0 ≤ 1 + (x : ℝ) ^ 2)
    rwa [← mul_assoc] at this) ((wt_summable hz).mul_right _)

lemma M_summable : Summable fun x : ℤ => (1 + (x : ℝ) ^ 2) * ‖gM z x‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => by
    have := mul_le_mul_of_nonneg_left (sq_decay hz x).2 (by positivity : 0 ≤ 1 + (x : ℝ) ^ 2)
    rwa [← mul_assoc] at this) ((wt_summable hz).mul_right _)

lemma P_summable0 : Summable fun x : ℤ => ‖gP z x‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun x => by nlinarith [sq_nonneg ‖gP z x‖, mul_nonneg (sq_nonneg (x : ℝ)) (sq_nonneg ‖gP z x‖)])
    (P_summable hz)

lemma M_summable0 : Summable fun x : ℤ => ‖gM z x‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun x => by nlinarith [sq_nonneg ‖gM z x‖, mul_nonneg (sq_nonneg (x : ℝ)) (sq_nonneg ‖gM z x‖)])
    (M_summable hz)

lemma den_summable : Summable (den z) := (P_summable0 hz).add (M_summable0 hz)

/-- Energy identity for the stationary equation. -/
lemma mass_identity : (1 - ‖z‖ ^ 2) * ∑' x, den z x = 2 * (gP z 0).re - 1 := by
  have sP := P_summable0 hz
  have sM := M_summable0 hz
  -- after one step
  have e (x : ℤ) : ‖gP z (x + 1) - (if x + 1 = 0 then 1 else 0)‖ ^ 2 + ‖gM z (x - 1)‖ ^ 2 =
      ‖z‖ ^ 2 * den z x := by
    have a : gP z (x + 1) - (if x + 1 = 0 then 1 else 0) =
        z * (coinU x * gP z x + coinV x * gM z x) := by
      by_cases hx : x + 1 = 0
      · have : x = -1 := by omega
        subst this
        rw [if_pos hx, show (-1 : ℤ) + 1 = 0 by norm_num, gP_zero hz]; ring
      · have := gP_step hz (x + 1) hx
        rw [show x + 1 - 1 = x by ring] at this
        rw [if_neg hx, sub_zero, this]
    have b : gM z (x - 1) = z * (-coinV x * gP z x + coinU x * gM z x) := by
      have := gM_step hz (x - 1)
      rwa [show x - 1 + 1 = x by ring] at this
    have n := coin_norm x (gP z x) (gM z x)
    simp only [Complex.normSq_eq_norm_sq] at n
    rw [a, b, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, n, den]
  have f1 : HasSum (fun x : ℤ => ‖gP z x - (if x = 0 then 1 else 0)‖ ^ 2)
      ((∑' x, ‖gP z x‖ ^ 2) + (1 - 2 * (gP z 0).re)) := by
    have h := sP.hasSum.add (hasSum_ite_eq (0 : ℤ) (1 - 2 * (gP z 0).re))
    refine (sum_congr_iff fun x => ?_).2 h
    by_cases hx : x = 0
    · subst hx
      simp only [if_true]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp; ring
    · simp [hx]
  have f1' := (Equiv.addRight (1 : ℤ)).hasSum_iff.2 f1
  have f2' := (Equiv.subRight (1 : ℤ)).hasSum_iff.2 sM.hasSum
  have f3 := f1'.add f2'
  have f4 : HasSum (fun x => ‖z‖ ^ 2 * den z x) (‖z‖ ^ 2 * ∑' x, den z x) :=
    (den_summable hz).hasSum.mul_left _
  have f5 := f3.unique ((sum_congr_iff fun x => by simpa using e x).2 f4)
  have f6 : ∑' x, den z x = (∑' x, ‖gP z x‖ ^ 2) + ∑' x, ‖gM z x‖ ^ 2 := sP.tsum_add sM
  rw [f6] at f5 ⊢
  linarith

lemma mass_pos : 0 < ∑' x, den z x := by
  have h := mass_identity hz
  have n0 : 0 ≤ ∑' x, den z x := tsum_nonneg (den_nonneg z)
  refine lt_of_le_of_ne n0 fun h0 => ?_
  rw [← h0, mul_zero] at h
  have a := (den_summable hz).le_tsum 0 fun x _ => den_nonneg z x
  rw [← h0, den] at a
  have : ‖gP z 0‖ = 0 := by nlinarith [sq_nonneg ‖gP z 0‖, sq_nonneg ‖gM z 0‖]
  rw [norm_eq_zero] at this
  rw [this] at h; norm_num at h

end

lemma gP_diff : DifferentiableOn ℂ (fun z => gP z 0) (ball 0 1) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  obtain ⟨q, q1, q2⟩ := exists_between hw
  have q0 : 0 ≤ q := (norm_nonneg w).trans q1.le
  have : DifferentiableOn ℂ (fun z => ∑' t : ℕ, z ^ t * (stateAt t 0).1) (ball 0 q) :=
    Complex.differentiableOn_tsum_of_summable_norm (summable_geometric_of_lt_one q0 q2)
      (fun t => ((differentiable_id.pow t).mul_const _).differentiableOn) isOpen_ball
      fun t x hx => by
        rw [mem_ball_zero_iff] at hx
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (by positivity) (state_norm_le t 0).1).trans
          (pow_le_pow_left₀ (norm_nonneg _) hx.le t)
  exact (this.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 q1))).differentiableWithinAt

/-- Comparison of the total masses for two damping parameters. -/
lemma mass_compare {z z' : ℂ} {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 10) (hz : ‖z‖ = 1 - e)
    (hz' : ‖z'‖ = 1 - e / 2) (hd : dist z' z ≤ e / 2) :
    ∑' x, den z' x ≤ 6 * ∑' x, den z x := by
  have sub : ball z e ⊆ ball (0 : ℂ) 1 := by
    intro x hx
    have := norm_sub_norm_le x z
    rw [mem_ball, dist_eq_norm] at hx; rw [mem_ball_zero_iff]; linarith
  have re (x : ℂ) (hx : ‖x‖ < 1) : (2 * gP x 0 - 1).re = (1 - ‖x‖ ^ 2) * ∑' y, den x y := by
    rw [mass_identity hx]; simp
  have h := (harnack (f := fun x => 2 * gP x 0 - 1) e0 (((gP_diff.mono sub).const_mul 2).sub_const 1)
    (fun x hx => by
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 (sub hx)
      rw [re x hx1]
      exact mul_pos (by nlinarith [norm_nonneg x]) (mass_pos hx1)) hd).2
  rw [re z (by linarith), re z' (by linarith), hz, hz'] at h
  have m := (mass_pos (show ‖z‖ < 1 by linarith)).le
  have a : 1 - (1 - e) ^ 2 ≤ 2 * (1 - (1 - e / 2) ^ 2) := by nlinarith
  have b := mul_le_mul_of_nonneg_right a m
  have c : 0 < 1 - (1 - e / 2) ^ 2 := by nlinarith
  refine le_of_mul_le_mul_left ?_ c
  linarith

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset Metric Filter Topology Matrix

/-- The word is symmetric under `y ↦ -1 - y` for `y ≥ 1`. -/
lemma fibWord_neg (y : ℤ) (hy : 1 ≤ y) : fibWord (-1 - y) = fibWord y := by
  have ni (m p : ℤ) (hm : m ≠ 0) : (m : ℝ) * alpha ≠ p := by
    intro h
    refine form_ne_zero m p hm ?_
    have : ((m : ℝ) ^ 2 - m * p - (p : ℝ) ^ 2) = 0 := by
      rw [← h]; linear_combination (-(m : ℝ) ^ 2) * alpha_sq
    exact_mod_cast this
  have fn (m : ℤ) (hm : m ≠ 0) :
      Int.floor (((-m : ℤ) : ℝ) * alpha) = -Int.floor ((m : ℝ) * alpha) - 1 := by
    rw [Int.floor_eq_iff]
    have a1 := Int.floor_le ((m : ℝ) * alpha)
    have a2 := Int.lt_floor_add_one ((m : ℝ) * alpha)
    have a3 := lt_of_le_of_ne a1 (ni m _ hm).symm
    push_cast
    constructor <;> linarith
  unfold fibWord
  rw [show -1 - y + 1 = -y by ring, show -1 - y = -(y + 1) by ring, fn y (by omega),
    fn (y + 1) (by omega)]
  ring

lemma coin_neg (y : ℤ) (hy : 1 ≤ y) : coinU (-1 - y) = coinU y ∧ coinV (-1 - y) = coinV y := by
  simp only [coinU, coinV, fibWord_neg y hy, and_self]

/-- The walk equation at one site in transfer form. -/
lemma walk_transfer {z : ℂ} (hz : z ≠ 0) (y : ℕ) {a a' b b' : ℂ}
    (h1 : a' = z * (coinU (y : ℤ) * a + coinV (y : ℤ) * b'))
    (h2 : b = z * (-coinV (y : ℤ) * a + coinU (y : ℤ) * b')) :
    (![a', b'] : Fin 2 → ℂ) = TZ z y *ᵥ ![a, b] := by
  rcases coin_cases (y : ℤ) with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · rw [c1, c2] at h1 h2
    rw [TZ, if_pos c3]
    funext i; fin_cases i
    · change a' = (_ *ᵥ _) 0
      rw [mv0, h1, h2]; simp; ring
    · change b' = (_ *ᵥ _) 1
      rw [mv1, h2]; simp; field_simp; ring
  · rw [c1, c2] at h1 h2
    rw [TZ, if_neg (by rw [c3]; norm_num)]
    funext i; fin_cases i
    · change a' = (_ *ᵥ _) 0
      rw [mv0, h1, h2]; simp; ring
    · change b' = (_ *ᵥ _) 1
      rw [mv1, h2]; simp; field_simp; ring

/-- Data of the generating function on the right half-line (`PR`) and on the reflected left
half-line (`PL`). -/
noncomputable def PR (z : ℂ) (i : ℕ) : Fin 2 → ℂ := ![gP z ((i : ℤ) + 1), gM z (i : ℤ)]
noncomputable def PL (z : ℂ) (i : ℕ) : Fin 2 → ℂ := ![gM z (-2 - (i : ℤ)), -gP z (-1 - (i : ℤ))]

lemma N2_R (z : ℂ) (i : ℕ) : N2 (PR z i) = ‖gP z ((i : ℤ) + 1)‖ ^ 2 + ‖gM z (i : ℤ)‖ ^ 2 := by
  simp [N2, PR]
lemma N2_L (z : ℂ) (i : ℕ) :
    N2 (PL z i) = ‖gM z (-2 - (i : ℤ))‖ ^ 2 + ‖gP z (-1 - (i : ℤ))‖ ^ 2 := by simp [N2, PL]

lemma int_sum0 {f : ℤ → ℝ} (hf : Summable f) :
    HasSum (fun i : ℕ => f ((i : ℤ) + 1)) (∑' i : ℕ, f ((i : ℤ) + 1)) ∧
    HasSum (fun i : ℕ => f (-1 - (i : ℤ))) (∑' i : ℕ, f (-1 - (i : ℤ))) ∧
    ∑' x, f x = f 0 + ∑' i : ℕ, f ((i : ℤ) + 1) + ∑' i : ℕ, f (-1 - (i : ℤ)) := by
  have i1 : Function.Injective fun i : ℕ => (i : ℤ) := fun a b h => by simpa using h
  have i2 : Function.Injective fun i : ℕ => (i : ℤ) + 1 := fun a b h => by simpa using h
  have i3 : Function.Injective fun i : ℕ => -1 - (i : ℤ) := fun a b h => by simpa using h
  have s1 := hf.comp_injective i1
  have s2 := (hf.comp_injective i2).hasSum
  have s3 := (hf.comp_injective i3).hasSum
  refine ⟨s2, s3, ?_⟩
  have s3' : HasSum (fun i : ℕ => f (-((i : ℤ) + 1))) (∑' i : ℕ, f (-1 - (i : ℤ))) := by
    have e : (fun i : ℕ => f (-((i : ℤ) + 1))) = fun i : ℕ => f (-1 - (i : ℤ)) := by
      funext i; congr 1; ring
    rw [e]; exact s3
  have t := (HasSum.of_nat_of_neg_add_one s1.hasSum s3').tsum_eq
  rw [t]
  congr 1
  have := s1.tsum_eq_zero_add
  simp only [Function.comp_apply] at this ⊢
  rw [this]; push_cast; rfl

lemma int_sum1 {f : ℤ → ℝ} (hf : Summable f) :
    HasSum (fun i : ℕ => f (i : ℤ)) (∑' i : ℕ, f (i : ℤ)) ∧
    HasSum (fun i : ℕ => f (-2 - (i : ℤ))) (∑' i : ℕ, f (-2 - (i : ℤ))) ∧
    ∑' x, f x = f (-1) + ∑' i : ℕ, f (i : ℤ) + ∑' i : ℕ, f (-2 - (i : ℤ)) := by
  have hg : Summable fun x : ℤ => f (x - 1) := (Equiv.subRight (1 : ℤ)).summable_iff.2 hf
  obtain ⟨a, b, c⟩ := int_sum0 hg
  have e1 : (fun i : ℕ => f ((i : ℤ) + 1 - 1)) = fun i : ℕ => f (i : ℤ) := by
    funext i; congr 1; ring
  have e2 : (fun i : ℕ => f (-1 - (i : ℤ) - 1)) = fun i : ℕ => f (-2 - (i : ℤ)) := by
    funext i; congr 1; ring
  rw [e1] at a c
  rw [e2] at b c
  refine ⟨a, b, ?_⟩
  rw [← (Equiv.subRight (1 : ℤ)).tsum_eq f]
  exact c

/-- Weighted size of the generating function. -/
noncomputable def VV (z : ℂ) : ℝ := ∑' x : ℤ, (1 + (x : ℝ) ^ 2) * den z x

section
variable {z : ℂ} (hz : ‖z‖ < 1)
include hz

lemma VV_summable : Summable fun x : ℤ => (1 + (x : ℝ) ^ 2) * den z x :=
  ((P_summable hz).add (M_summable hz)).congr fun x => by unfold den; ring

/-- The total mass is the mass on the two half-lines plus two terms at the source. -/
lemma mass_split : (Summable fun i => N2 (PR z i)) ∧ (Summable fun i => N2 (PL z i)) ∧
    ∑' x, den z x = Tl (PR z) 0 + Tl (PL z) 0 + ‖gP z 0‖ ^ 2 + ‖gM z (-1)‖ ^ 2 := by
  obtain ⟨a1, a2, a3⟩ := int_sum0 (P_summable0 hz)
  obtain ⟨b1, b2, b3⟩ := int_sum1 (M_summable0 hz)
  have r := a1.add b1
  have l := b2.add a2
  simp only [← N2_R] at r
  simp only [← N2_L] at l
  refine ⟨r.summable, l.summable, ?_⟩
  have e : ∑' x, den z x = (∑' x, ‖gP z x‖ ^ 2) + ∑' x, ‖gM z x‖ ^ 2 :=
    (P_summable0 hz).tsum_add (M_summable0 hz)
  have r' : Tl (PR z) 0 = _ := r.tsum_eq
  have l' : Tl (PL z) 0 = _ := l.tsum_eq
  rw [e, a3, b3, r', l']; ring

/-- Lower bound for the weighted mass by the second moments on the two half-lines, and upper
bound by these second moments and the total mass. -/
lemma VV_split : (Summable fun i : ℕ => ((i : ℝ) + 1) ^ 2 * N2 (PR z i)) ∧
    (Summable fun i : ℕ => ((i : ℝ) + 1) ^ 2 * N2 (PL z i)) ∧
    (∑' i : ℕ, ((i : ℝ) + 1) ^ 2 * N2 (PR z i)) + ∑' i : ℕ, ((i : ℝ) + 1) ^ 2 * N2 (PL z i) ≤
      2 * VV z ∧
    VV z ≤ 2 * (∑' x, den z x) + (∑' i : ℕ, ((i : ℝ) + 1) ^ 2 * N2 (PR z i)) +
      4 * ∑' i : ℕ, ((i : ℝ) + 1) ^ 2 * N2 (PL z i) := by
  obtain ⟨a1, a2, a3⟩ := int_sum0 (P_summable hz)
  obtain ⟨b1, b2, b3⟩ := int_sum1 (M_summable hz)
  obtain ⟨m1, m2, m3⟩ := mass_split hz
  have eV : VV z = (∑' x : ℤ, (1 + (x : ℝ) ^ 2) * ‖gP z x‖ ^ 2) +
      ∑' x : ℤ, (1 + (x : ℝ) ^ 2) * ‖gM z x‖ ^ 2 := by
    rw [← (P_summable hz).tsum_add (M_summable hz)]
    exact tsum_congr fun x => by unfold den; ring
  have r := a1.add b1
  have l := b2.add a2
  have pr (i : ℕ) : ((i : ℝ) + 1) ^ 2 * N2 (PR z i) ≤
      2 * ((1 + (((i : ℤ) + 1 : ℤ) : ℝ) ^ 2) * ‖gP z ((i : ℤ) + 1)‖ ^ 2 +
        (1 + (((i : ℤ) : ℤ) : ℝ) ^ 2) * ‖gM z (i : ℤ)‖ ^ 2) := by
    rw [N2_R]; push_cast
    have p := sq_nonneg ‖gP z ((i : ℤ) + 1)‖
    have q := sq_nonneg ‖gM z (i : ℤ)‖
    have w1 : ((i : ℝ) + 1) ^ 2 ≤ 2 * (1 + ((i : ℝ) + 1) ^ 2) := by nlinarith [sq_nonneg ((i : ℝ) + 1)]
    have w2 : ((i : ℝ) + 1) ^ 2 ≤ 2 * (1 + (i : ℝ) ^ 2) := by nlinarith [sq_nonneg ((i : ℝ) - 1)]
    linarith [mul_le_mul_of_nonneg_right w1 p, mul_le_mul_of_nonneg_right w2 q]
  have pl (i : ℕ) : ((i : ℝ) + 1) ^ 2 * N2 (PL z i) ≤
      2 * ((1 + ((-2 - (i : ℤ) : ℤ) : ℝ) ^ 2) * ‖gM z (-2 - (i : ℤ))‖ ^ 2 +
        (1 + ((-1 - (i : ℤ) : ℤ) : ℝ) ^ 2) * ‖gP z (-1 - (i : ℤ))‖ ^ 2) := by
    rw [N2_L]; push_cast
    have p := sq_nonneg ‖gM z (-2 - (i : ℤ))‖
    have q := sq_nonneg ‖gP z (-1 - (i : ℤ))‖
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have w1 : ((i : ℝ) + 1) ^ 2 ≤ 2 * (1 + (-2 - (i : ℝ)) ^ 2) := by nlinarith
    have w2 : ((i : ℝ) + 1) ^ 2 ≤ 2 * (1 + (-1 - (i : ℝ)) ^ 2) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right w1 p, mul_le_mul_of_nonneg_right w2 q]
  have sr : Summable fun i : ℕ => ((i : ℝ) + 1) ^ 2 * N2 (PR z i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (by positivity) (N2_nonneg _)) pr
      (r.mul_left 2).summable
  have sl : Summable fun i : ℕ => ((i : ℝ) + 1) ^ 2 * N2 (PL z i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (by positivity) (N2_nonneg _)) pl
      (l.mul_left 2).summable
  have p0 := sq_nonneg ‖gP z 0‖
  have q0 := sq_nonneg ‖gM z (-1)‖
  refine ⟨sr, sl, ?_, ?_⟩
  · have x1 := hasSum_le pr sr.hasSum (r.mul_left 2)
    have x2 := hasSum_le pl sl.hasSum (l.mul_left 2)
    rw [eV, a3, b3]
    push_cast at *
    nlinarith
  · have y1 := hasSum_le (fun i : ℕ => (by
        rw [N2_R]; push_cast
        have q := sq_nonneg ‖gM z (i : ℤ)‖
        have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have : (i : ℝ) ^ 2 ≤ ((i : ℝ) + 1) ^ 2 := by nlinarith
        linarith [mul_le_mul_of_nonneg_right this q] :
      (1 + (((i : ℤ) + 1 : ℤ) : ℝ) ^ 2) * ‖gP z ((i : ℤ) + 1)‖ ^ 2 +
        (1 + (((i : ℤ) : ℤ) : ℝ) ^ 2) * ‖gM z (i : ℤ)‖ ^ 2 ≤
        N2 (PR z i) + ((i : ℝ) + 1) ^ 2 * N2 (PR z i))) r (m1.hasSum.add sr.hasSum)
    have y2 := hasSum_le (fun i : ℕ => (by
        rw [N2_L]; push_cast
        have p := sq_nonneg ‖gM z (-2 - (i : ℤ))‖
        have q := sq_nonneg ‖gP z (-1 - (i : ℤ))‖
        have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have w1 : (-2 - (i : ℝ)) ^ 2 ≤ 4 * ((i : ℝ) + 1) ^ 2 := by nlinarith
        have w2 : (-1 - (i : ℝ)) ^ 2 ≤ 4 * ((i : ℝ) + 1) ^ 2 := by nlinarith
        linarith [mul_le_mul_of_nonneg_right w1 p, mul_le_mul_of_nonneg_right w2 q] :
      (1 + ((-2 - (i : ℤ) : ℤ) : ℝ) ^ 2) * ‖gM z (-2 - (i : ℤ))‖ ^ 2 +
        (1 + ((-1 - (i : ℤ) : ℤ) : ℝ) ^ 2) * ‖gP z (-1 - (i : ℤ))‖ ^ 2 ≤
        N2 (PL z i) + 4 * (((i : ℝ) + 1) ^ 2 * N2 (PL z i)))) l
        (m2.hasSum.add (sl.hasSum.mul_left 4))
    have t1 : ∑' i, N2 (PR z i) = Tl (PR z) 0 := rfl
    have t2 : ∑' i, N2 (PL z i) = Tl (PL z) 0 := rfl
    rw [t1] at y1
    rw [t2] at y2
    have n1 := Tl_nonneg (Φ := PR z) 0
    have n2 := Tl_nonneg (Φ := PL z) 0
    rw [eV, a3, b3, m3]
    push_cast at *
    nlinarith

/-- For `9 / 10 ≤ ‖z‖ < 1`, the right half-line data are a finite-mass solution of the transfer
equation. The next lemma is the same statement for the reflected left half-line. -/
lemma sol_R (h9 : 9 / 10 ≤ ‖z‖) : Sol z (PR z) := by
  have z0 : z ≠ 0 := by intro h; rw [h, norm_zero] at h9; norm_num at h9
  refine ⟨h9, hz, fun i => ?_, (mass_split hz).1⟩
  refine walk_transfer z0 (i + 1) ?_ ?_
  · have := gP_step hz ((i : ℤ) + 2) (by omega)
    rw [show (i : ℤ) + 2 - 1 = i + 1 by ring] at this
    push_cast; rw [show (i : ℤ) + 1 + 1 = i + 2 by ring]; exact this
  · have := gM_step hz (i : ℤ); push_cast; exact this

lemma sol_L (h9 : 9 / 10 ≤ ‖z‖) : Sol z (PL z) := by
  have z0 : z ≠ 0 := by intro h; rw [h, norm_zero] at h9; norm_num at h9
  refine ⟨h9, hz, fun i => ?_, (mass_split hz).2.1⟩
  obtain ⟨c1, c2⟩ := coin_neg ((i : ℤ) + 1) (by omega)
  rw [show -1 - ((i : ℤ) + 1) = -2 - i by ring] at c1 c2
  refine walk_transfer z0 (i + 1) ?_ ?_
  · have := gM_step hz (-2 - ((i : ℤ) + 1))
    rw [show -2 - ((i : ℤ) + 1) + 1 = -2 - i by ring, c1, c2] at this
    push_cast
    rw [this, show -1 - ((i : ℤ) + 1) = -2 - i by ring]; ring
  · have := gP_step hz (-1 - (i : ℤ)) (by omega)
    rw [show -1 - (i : ℤ) - 1 = -2 - i by ring, c1, c2] at this
    push_cast
    rw [this, show -1 - ((i : ℤ) + 1) = -2 - i by ring]; ring

/-- The two half-lines carry a fixed part of the mass. -/
lemma mass_half (h9 : 9 / 10 ≤ ‖z‖) : ∑' x, den z x ≤ 8 * (Tl (PR z) 0 + Tl (PL z) 0) := by
  obtain ⟨m1, m2, m3⟩ := mass_split hz
  have z0 : 0 < ‖z‖ := by linarith
  have zn : z ≠ 0 := norm_pos_iff.1 z0
  have zi : ‖z⁻¹‖ ^ 2 ≤ 100 / 81 := by
    rw [norm_inv, inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    have := pow_le_pow_left₀ (by norm_num) h9 2
    norm_num at this ⊢; linarith
  -- recovering the data at the source
  have gen (x : ℤ) (a b c : ℂ) (u v : ℂ) (hc : (u = 3 / 5 ∧ v = 4 / 5) ∨ (u = 12 / 13 ∧ v = 5 / 13))
      (h : a = z * (u * c + v * b)) : ‖c‖ ^ 2 ≤ 7 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have A := sq_nonneg ‖a‖
    have B := sq_nonneg ‖b‖
    have A' := mul_le_mul_of_nonneg_right zi A
    rw [norm_inv, inv_pow] at A'
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e : c = 5 / 3 * (z⁻¹ * a) + -(4 / 3) * b := by rw [h]; field_simp; ring
      have k := nrm_add (5 / 3 * (z⁻¹ * a)) (-(4 / 3) * b)
      rw [← e] at k
      simp only [norm_mul, mul_pow] at k
      norm_num at k
      linarith
    · have e : c = 13 / 12 * (z⁻¹ * a) + -(5 / 12) * b := by rw [h]; field_simp; ring
      have k := nrm_add (13 / 12 * (z⁻¹ * a)) (-(5 / 12) * b)
      rw [← e] at k
      simp only [norm_mul, mul_pow] at k
      norm_num at k
      linarith
  have cc (x : ℤ) : (coinU x = 3 / 5 ∧ coinV x = 4 / 5) ∨ (coinU x = 12 / 13 ∧ coinV x = 5 / 13) := by
    rcases coin_cases x with ⟨a, b, -⟩ | ⟨a, b, -⟩
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr ⟨a, b⟩
  have r0 : ‖gP z 0‖ ^ 2 ≤ 7 * N2 (PR z 0) := by
    have := gP_step hz 1 (by norm_num)
    rw [show (1 : ℤ) - 1 = 0 by norm_num] at this
    have k := gen 0 _ _ _ _ _ (cc 0) this
    rw [N2_R]; simpa using k
  have l0 : ‖gM z (-1)‖ ^ 2 ≤ 7 * N2 (PL z 0) := by
    have := gM_step hz (-2)
    rw [show (-2 : ℤ) + 1 = -1 by norm_num] at this
    have k := gen 0 (gM z (-2)) (-gP z (-1)) (gM z (-1)) _ _ (cc (-1)) (by rw [this]; ring)
    rw [norm_neg] at k
    rw [N2_L]; simpa using k
  have r1 : N2 (PR z 0) ≤ Tl (PR z) 0 := m1.le_tsum 0 fun _ _ => N2_nonneg _
  have l1 : N2 (PL z 0) ≤ Tl (PL z) 0 := m2.le_tsum 0 fun _ _ => N2_nonneg _
  rw [m3]; linarith

end

/-- Let `0 < e ≤ 1 / 10`. If `z` and `z'` have moduli `1 - e` and `1 - e / 2` and distance at most
`e / 2`, the weighted mass at `z'` is at most `2 ^ 70` times the one at `z`. -/
theorem pointwise {z z' : ℂ} {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 10) (hz : ‖z‖ = 1 - e)
    (hz' : ‖z'‖ = 1 - e / 2) (hd : dist z' z ≤ e / 2) : VV z' ≤ 2 ^ 70 * VV z := by
  have a1 : ‖z‖ < 1 := by linarith
  have b1 : ‖z'‖ < 1 := by linarith
  have a9 : 9 / 10 ≤ ‖z‖ := by linarith
  have b9 : 9 / 10 ≤ ‖z'‖ := by linarith
  have mc := mass_compare e0 e1 hz hz' hd
  have mh := mass_half a1 a9
  have mp := mass_pos a1
  obtain ⟨s1, s2, s3, -⟩ := VV_split a1
  obtain ⟨t1, t2, -, t4⟩ := VV_split b1
  obtain ⟨-, -, m3⟩ := mass_split b1
  rcases scale e0 e1 hz hd with h | ⟨F, F1, lo, up⟩
  · rw [h _ (sol_R a1 a9), h _ (sol_L a1 a9)] at mh
    linarith
  · have l1 := lo _ (sol_R a1 a9) s1
    have l2 := lo _ (sol_L a1 a9) s2
    have u1 : ∑' i : ℕ, ((i : ℝ) + 1) ^ 2 * N2 (PR z' i) ≤ 2 ^ 55 * F ^ 2 * Tl (PR z') 0 :=
      t1.tsum_le_of_sum_range_le (up _ (sol_R b1 b9))
    have u2 : ∑' i : ℕ, ((i : ℝ) + 1) ^ 2 * N2 (PL z' i) ≤ 2 ^ 55 * F ^ 2 * Tl (PL z') 0 :=
      t2.tsum_le_of_sum_range_le (up _ (sol_L b1 b9))
    obtain ⟨G, hG⟩ : ∃ G : ℝ, G = F ^ 2 := ⟨_, rfl⟩
    have G1 : 1 ≤ G := by rw [hG]; exact one_le_pow₀ F1
    rw [← hG] at l1 l2 u1 u2
    have r0 := Tl_nonneg (Φ := PR z') 0
    have l0 := Tl_nonneg (Φ := PL z') 0
    have p0 := sq_nonneg ‖gP z' 0‖
    have q0 := sq_nonneg ‖gM z' (-1)‖
    set m := ∑' x, den z x
    set m' := ∑' x, den z' x
    have hm' : Tl (PR z') 0 + Tl (PL z') 0 ≤ m' := by rw [m3]; linarith
    have m0' : 0 ≤ m' := by linarith
    have c1 : 2 ^ 55 * G * (Tl (PR z') 0 + Tl (PL z') 0) ≤ 2 ^ 55 * G * m' :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    have c2 : 0 ≤ 2 ^ 55 * G * Tl (PR z') 0 := by positivity
    have c3 : m' ≤ G * m' := le_mul_of_one_le_left m0' G1
    have c4 : VV z' ≤ 2 ^ 58 * (G * m') := by linarith
    have c5 : G * m' ≤ G * (6 * m) := mul_le_mul_of_nonneg_left mc (by linarith)
    have c6 : G * m ≤ G * (8 * (Tl (PR z) 0 + Tl (PL z) 0)) :=
      mul_le_mul_of_nonneg_left mh (by linarith)
    have c7 : G * m ≤ 8 * (21 * (2 * VV z)) := by linarith
    have v0 : 0 ≤ VV z := by
      have : 0 < G * m := by positivity
      linarith
    linarith

end

section
open MeasureTheory AddCircle

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The power series with coefficients `c` on the unit circle, as a continuous function. -/
noncomputable def serC (c : ℕ → ℂ) : C(AddCircle (1 : ℝ), ℂ) := ∑' t : ℕ, c t • fourier (t : ℤ)

lemma ser_hasSum {c : ℕ → ℂ} (hc : Summable fun t => ‖c t‖) :
    HasSum (fun t : ℕ => c t • (fourier (t : ℤ) : C(AddCircle (1 : ℝ), ℂ))) (serC c) := by
  refine (Summable.of_norm ?_).hasSum
  simpa only [norm_smul, fourier_norm, mul_one] using hc

lemma ser_apply {c : ℕ → ℂ} (hc : Summable fun t => ‖c t‖) (θ : AddCircle (1 : ℝ)) :
    serC c θ = ∑' t : ℕ, (fourier 1 θ) ^ t * c t := by
  have h := (ser_hasSum hc).map (ContinuousMap.evalCLM ℂ θ) (ContinuousMap.evalCLM ℂ θ).continuous
  refine (h.tsum_eq.symm.trans (tsum_congr fun t => ?_))
  have e : (fourier (t : ℤ) θ : ℂ) = (fourier 1 θ) ^ t := by
    simp [fourier_apply, AddCircle.toCircle_nsmul]
  simp only [Function.comp_apply, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
    smul_eq_mul, e]
  ring

/-- Parseval's identity for an absolutely convergent power series on the unit circle. -/
lemma parseval {c : ℕ → ℂ} (hc : Summable fun t => ‖c t‖) :
    HasSum (fun t => ‖c t‖ ^ 2) (∫ θ, ‖serC c θ‖ ^ 2 ∂haarAddCircle) := by
  let L := ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := (1 : ℝ))) ℂ
  have hL : HasSum (fun t : ℕ => c t • (fourierLp 2 (t : ℤ) : Lp ℂ 2 (haarAddCircle (T := (1 : ℝ)))))
      (L (serC c)) := by
    have := (ser_hasSum hc).mapL L
    simpa only [map_smul] using this
  have co (t : ℕ) : inner ℂ (fourierLp 2 (t : ℤ)) (L (serC c)) = c t := by
    have h := hL.mapL (innerSL ℂ (fourierLp 2 (t : ℤ)))
    simp only [innerSL_apply_apply, inner_smul_right] at h
    have ef : (fun k : ℕ => c k * inner ℂ (fourierLp 2 (t : ℤ) : Lp ℂ 2 (haarAddCircle (T := (1 : ℝ))))
        (fourierLp 2 (k : ℤ))) = fun k => if k = t then c t else 0 := by
      funext k
      have := orthonormal_iff_ite.1 (orthonormal_fourier (T := (1 : ℝ))) (t : ℤ) (k : ℤ)
      rw [this]
      by_cases hk : k = t
      · simp [hk]
      · rw [if_neg hk, if_neg (by exact_mod_cast Ne.symm hk), mul_zero]
    rw [ef] at h
    exact h.unique (hasSum_ite_eq t (c t))
  have h := hL.mapL (innerSL ℂ (L (serC c)))
  simp only [innerSL_apply_apply, inner_smul_right] at h
  have e : inner ℂ (L (serC c)) (L (serC c)) =
      ((∫ θ, ‖serC c θ‖ ^ 2 ∂haarAddCircle : ℝ) : ℂ) := by
    rw [ContinuousMap.inner_toLp]
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ))
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
  rw [e] at h
  have h' := Complex.hasSum_re h
  rw [Complex.ofReal_re] at h'
  convert h' using 1
  funext t
  rw [← inner_conj_symm, co, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma ser_integrable (c : ℕ → ℂ) :
    Integrable (fun θ => ‖serC c θ‖ ^ 2) (haarAddCircle (T := (1 : ℝ))) :=
  (by fun_prop : Continuous fun θ => ‖serC c θ‖ ^ 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset Filter Topology MeasureTheory AddCircle

/-- Point of the unit circle with angle `θ`. -/
noncomputable def om (θ : AddCircle (1 : ℝ)) : ℂ := fourier 1 θ

lemma om_norm (θ : AddCircle (1 : ℝ)) : ‖om θ‖ = 1 := by
  rw [om, fourier_apply]; exact Circle.norm_coe _

lemma zr_norm {r : ℝ} (h0 : 0 < r) (θ : AddCircle (1 : ℝ)) : ‖(r : ℂ) * om θ‖ = r := by
  rw [norm_mul, om_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]

/-- Weighted probability `∑ (1 + x²) P_t(x)`. -/
noncomputable def ah (t : ℕ) : ℝ := ∑' x : ℤ, (1 + (x : ℝ) ^ 2) * probAt t x

lemma ah_hasSum (t : ℕ) : HasSum (fun x : ℤ => (1 + (x : ℝ) ^ 2) * probAt t x) (ah t) := by
  refine ((probAt_hasSum t).summable.add (second_moment_summable t)).congr (fun x => ?_) |>.hasSum
  ring

lemma ah_eq (t : ℕ) : ah t = 1 + ∑' x : ℤ, (x : ℝ) ^ 2 * probAt t x := by
  have h := (probAt_hasSum t).add (second_moment_summable t).hasSum
  refine (ah_hasSum t).unique ((sum_congr_iff fun x => ?_).2 h)
  ring

lemma ah_nonneg (t : ℕ) : 0 ≤ ah t :=
  tsum_nonneg fun x => mul_nonneg (by positivity) (probAt_nonneg t x)

lemma ah_le (t : ℕ) : ah t ≤ 1 + (t : ℝ) ^ 2 := by
  have h := hasSum_le (fun x => ?_) (ah_hasSum t) ((probAt_hasSum t).mul_left (1 + (t : ℝ) ^ 2))
  · rwa [mul_one] at h
  · by_cases hx : (t : ℤ) < |x|
    · rw [probAt_support t x hx]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (probAt_nonneg t x)
      have : |(x : ℝ)| ≤ t := by exact_mod_cast not_lt.1 hx
      have := sq_le_sq' (by linarith [abs_nonneg (x : ℝ), neg_abs_le (x : ℝ)] : -(t : ℝ) ≤ x)
        ((le_abs_self _).trans this)
      linarith

lemma ah_summable {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Summable fun t => (r ^ 2) ^ t * ah t := by
  have q : ‖(r ^ 2 : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; exact pow_lt_one₀ h0.le h1 two_ne_zero
  have a := summable_geometric_of_norm_lt_one q
  have b := summable_pow_mul_geometric_of_norm_lt_one 2 q
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (by positivity) (ah_nonneg t)) (fun t => ?_)
    (a.add b)
  have := mul_le_mul_of_nonneg_left (ah_le t) (by positivity : 0 ≤ (r ^ 2) ^ t)
  linarith

section
variable {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
include h0 h1

/-- The circle average of the density at a site is the damped time sum of the probability. -/
lemma avg (x : ℤ) : Continuous (fun θ => den ((r : ℂ) * om θ) x) ∧
    HasSum (fun t : ℕ => (r ^ 2) ^ t * probAt t x)
      (∫ θ, den ((r : ℂ) * om θ) x ∂haarAddCircle) := by
  have gen (a : ℕ → ℂ) (ha : ∀ t, ‖a t‖ ≤ 1) :
      ∃ c : ℕ → ℂ, (∀ t, ‖c t‖ ^ 2 = (r ^ 2) ^ t * ‖a t‖ ^ 2) ∧ (Summable fun t => ‖c t‖) ∧
        ∀ θ, serC c θ = ∑' t, ((r : ℂ) * om θ) ^ t * a t := by
    have nc (t : ℕ) : ‖(r : ℂ) ^ t * a t‖ = r ^ t * ‖a t‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le]
    have sm : Summable fun t => ‖(r : ℂ) ^ t * a t‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_)
        (summable_geometric_of_lt_one h0.le h1)
      rw [nc]; exact mul_le_of_le_one_right (by positivity) (ha t)
    refine ⟨fun t => (r : ℂ) ^ t * a t, fun t => ?_, sm, fun θ => ?_⟩
    · rw [nc, mul_pow, ← pow_mul, ← pow_mul, mul_comm t]
    · rw [ser_apply sm]
      refine tsum_congr fun t => ?_
      rw [om, mul_pow]; ring
  obtain ⟨c, c1, c2, c3⟩ := gen _ fun t => (state_norm_le t x).1
  obtain ⟨d, d1, d2, d3⟩ := gen _ fun t => (state_norm_le t x).2
  have e : (fun θ => den ((r : ℂ) * om θ) x) = fun θ => ‖serC c θ‖ ^ 2 + ‖serC d θ‖ ^ 2 := by
    funext θ; rw [c3, d3]; rfl
  rw [e]
  refine ⟨by fun_prop, ?_⟩
  rw [integral_add (ser_integrable c) (ser_integrable d)]
  refine (sum_congr_iff fun t => ?_).2 ((parseval c2).add (parseval d2))
  rw [c1, d1, probAt, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]; ring

/-- The circle average of the weighted mass. -/
lemma VV_avg : ∫⁻ θ, ENNReal.ofReal (VV ((r : ℂ) * om θ)) ∂haarAddCircle =
    ENNReal.ofReal (∑' t, (r ^ 2) ^ t * ah t) := by
  have zl (θ : AddCircle (1 : ℝ)) : ‖(r : ℂ) * om θ‖ < 1 := by rw [zr_norm h0]; exact h1
  have a1 (θ : AddCircle (1 : ℝ)) : ENNReal.ofReal (VV ((r : ℂ) * om θ)) =
      ∑' x : ℤ, ENNReal.ofReal ((1 + (x : ℝ) ^ 2) * den ((r : ℂ) * om θ) x) :=
    ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (by positivity) (den_nonneg _ _))
      (VV_summable (zl θ))
  simp only [a1]
  rw [lintegral_tsum fun x => ((((avg h0 h1 x).1.const_mul
    (1 + (x : ℝ) ^ 2)).measurable).ennreal_ofReal).aemeasurable]
  have a2 (x : ℤ) : ∫⁻ θ, ENNReal.ofReal ((1 + (x : ℝ) ^ 2) * den ((r : ℂ) * om θ) x) ∂haarAddCircle =
      ∑' t : ℕ, ENNReal.ofReal ((r ^ 2) ^ t * ((1 + (x : ℝ) ^ 2) * probAt t x)) := by
    have ct := (avg h0 h1 x).1.const_mul (1 + (x : ℝ) ^ 2)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun θ => mul_nonneg (by positivity) (den_nonneg _ _)),
      integral_const_mul]
    have s := (avg h0 h1 x).2.mul_left (1 + (x : ℝ) ^ 2)
    rw [← s.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun t => mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (probAt_nonneg t x))) s.summable]
    exact tsum_congr fun t => by congr 1; ring
  simp only [a2]
  rw [ENNReal.tsum_comm, ENNReal.ofReal_tsum_of_nonneg
    (fun t => mul_nonneg (by positivity) (ah_nonneg t)) (ah_summable h0 h1)]
  refine tsum_congr fun t => ?_
  have s := (ah_hasSum t).mul_left ((r ^ 2) ^ t)
  rw [← s.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (probAt_nonneg t x))) s.summable]

end

/-- Damped time sum of the weighted probabilities. -/
noncomputable def AW (e : ℝ) : ℝ := ∑' t, ((1 - e) ^ 2) ^ t * ah t

/-- For `0 < e ≤ 1 / 10`, halving the damping parameter `e` costs at most the factor `2 ^ 70`. -/
theorem AW_half {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 10) : AW (e / 2) ≤ 2 ^ 70 * AW e := by
  have r0 : 0 < 1 - e := by linarith
  have r1 : 0 < 1 - e / 2 := by linarith
  have pt (θ : AddCircle (1 : ℝ)) : VV (((1 - e / 2 : ℝ) : ℂ) * om θ) ≤
      2 ^ 70 * VV (((1 - e : ℝ) : ℂ) * om θ) := by
    refine pointwise e0 e1 (zr_norm r0 θ) (zr_norm r1 θ) (le_of_eq ?_)
    rw [dist_eq_norm, ← sub_mul, norm_mul, om_norm, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]; ring
  have n0 : 0 ≤ AW e := tsum_nonneg fun t => mul_nonneg (by positivity) (ah_nonneg t)
  have m := lintegral_mono (μ := haarAddCircle (T := (1 : ℝ)))
    fun θ => ENNReal.ofReal_le_ofReal (pt θ)
  rw [VV_avg r1 (by linarith)] at m
  simp only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ 70)] at m
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, VV_avg r0 (by linarith),
    ← ENNReal.ofReal_mul (by positivity)] at m
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) n0)).1 m

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset Filter Topology

/-- Partial sums of the weighted probabilities. -/
noncomputable def SW (n : ℕ) : ℝ := ∑ t ∈ range (n + 1), ah t

lemma AW_iter {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 10) (n : ℕ) :
    AW (e / 2 ^ n) ≤ (2 ^ 70) ^ n * AW e := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have := AW_half (e := e / 2 ^ n) (by positivity) ((div_le_self e0.le p).trans e1)
    rw [pow_succ, ← div_div]
    refine this.trans ?_
    rw [show ((2 : ℝ) ^ 70) ^ (n + 1) = 2 ^ 70 * (2 ^ 70) ^ n from pow_succ' _ _, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

/-- For `N ≥ 1000`, the damped sum with parameter `100 / N` is at most twice the partial sum up
to `N`. -/
lemma AW_le (N : ℕ) (hN : 1000 ≤ N) : AW (100 / N) ≤ 2 * SW N := by
  have N0 : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 100 / N := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have eN : e * N = 100 := by rw [he]; field_simp
  have e1 : e ≤ 1 / 10 := by rw [he, div_le_iff₀ (by positivity)]; linarith
  rw [← he]
  have sm := ah_summable (r := 1 - e) (by linarith) (by linarith)
  have sm2 := ah_summable (r := 1 - e / 2) (by linarith) (by linarith)
  have q : ((1 - e / 2) ^ 2) ^ N ≤ 1 / 2 ^ 71 := by
    have a : (1 - e / 2) ^ 2 ≤ Real.exp (-e) := by
      have := Real.add_one_le_exp (-(e / 2))
      have := pow_le_pow_left₀ (by linarith) (by linarith : 1 - e / 2 ≤ Real.exp (-(e / 2))) 2
      rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(e / 2) = -e by push_cast; ring] at this
    have b := pow_le_pow_left₀ (by positivity) a N
    rw [← Real.exp_nat_mul, show (N : ℝ) * -e = -100 by linarith, Real.exp_neg] at b
    refine b.trans ?_
    rw [one_div]
    refine inv_anti₀ (by positivity) ?_
    have c : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have d := pow_le_pow_left₀ (by norm_num) c 100
    rw [← Real.exp_nat_mul] at d
    norm_num at d ⊢
    linarith
  have tail : AW e ≤ SW N + 1 / 2 ^ 71 * AW (e / 2) := by
    have g : HasSum (fun t => if t ∈ range (N + 1) then ah t else 0) (SW N) := by
      have k : HasSum (fun t => if t ∈ range (N + 1) then ah t else 0)
          (∑ t ∈ range (N + 1), if t ∈ range (N + 1) then ah t else 0) :=
        hasSum_sum_of_ne_finset_zero fun t ht => if_neg ht
      have e : (∑ t ∈ range (N + 1), if t ∈ range (N + 1) then ah t else 0) = SW N :=
        sum_congr rfl fun t ht => if_pos ht
      rwa [e] at k
    refine hasSum_le (fun t => ?_) sm.hasSum (g.add (sm2.hasSum.mul_left (1 / 2 ^ 71)))
    have a0 := ah_nonneg t
    split_ifs with ht
    · have : ((1 - e) ^ 2) ^ t ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
      have b : 0 ≤ 1 / 2 ^ 71 * (((1 - e / 2) ^ 2) ^ t * ah t) := by positivity
      have := mul_le_mul_of_nonneg_right this a0
      linarith
    · rw [mem_range, not_lt] at ht
      have c0 : 0 ≤ (1 - e / 2) ^ 2 := by positivity
      have c1 : (1 - e / 2) ^ 2 ≤ 1 := by nlinarith
      have c2 : (1 - e) ^ 2 ≤ (1 - e / 2) ^ 2 * (1 - e / 2) ^ 2 := by
        have : 1 - e ≤ (1 - e / 2) ^ 2 := by nlinarith
        have := pow_le_pow_left₀ (by linarith) this 2
        linarith
      have c3 := pow_le_pow_left₀ (by positivity) c2 t
      rw [mul_pow] at c3
      have c4 : ((1 - e / 2) ^ 2) ^ t ≤ 1 / 2 ^ 71 :=
        (pow_le_pow_of_le_one c0 c1 (by omega : N ≤ t)).trans q
      have c5 := c3.trans (mul_le_mul_of_nonneg_right c4 (pow_nonneg c0 t))
      have := mul_le_mul_of_nonneg_right c5 a0
      linarith
  have hh := AW_half e0 e1
  linarith

/-- Doubling property of the partial sums. -/
theorem SW_doubling (N T : ℕ) (hN : 1000 ≤ N) (hT : T ≤ 4 * N) :
    SW T ≤ 4 * (2 ^ 70) ^ 11 * SW N := by
  have N0 : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have T0 : (T : ℝ) ≤ 4 * N := by exact_mod_cast hT
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 100 / N := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have eN : e * N = 100 := by rw [he]; field_simp
  have e1 : e ≤ 1 / 10 := by rw [he, div_le_iff₀ (by positivity)]; linarith
  have a := AW_le N hN
  rw [← he] at a
  have b := AW_iter e0 e1 11
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = e / 2 ^ 11 := ⟨_, rfl⟩
  rw [← hf] at b
  have f0 : 0 < f := by rw [hf]; positivity
  have fe : f * 2048 = e := by rw [hf]; norm_num
  have f1 : f ≤ 1 / 10 := by linarith
  have fT : f * T ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left T0 f0.le
    nlinarith
  have c : SW T ≤ 2 * AW f := by
    have sm := ah_summable (r := 1 - f) (by linarith) (by linarith)
    have h := sm.sum_le_tsum (range (T + 1)) fun t _ => mul_nonneg (by positivity) (ah_nonneg t)
    change _ ≤ AW f at h
    have l : 1 / 2 * SW T ≤ ∑ t ∈ range (T + 1), ((1 - f) ^ 2) ^ t * ah t := by
      rw [SW, mul_sum]
      refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ (ah_nonneg t)
      have u := one_add_mul_le_pow (a := -f) (by linarith) (2 * T)
      rw [← sub_eq_add_neg, pow_mul] at u
      push_cast at u
      have v := pow_le_pow_of_le_one (by positivity : 0 ≤ (1 - f) ^ 2) (by nlinarith)
        (Nat.lt_succ_iff.1 (mem_range.1 ht))
      linarith
    linarith
  have s0 : 0 ≤ SW N := sum_nonneg fun t _ => ah_nonneg t
  have := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ (2 ^ 70) ^ 11)
  linarith

lemma state_parity (t : ℕ) : ∀ x : ℤ, ¬ Even (x + t) → stateAt t x = 0 := by
  induction t with
  | zero =>
    intro x hx
    have : x ≠ 0 := by rintro rfl; simp at hx
    simp [stateAt_zero, initState, this]
  | succ t ih =>
    intro x hx
    have h1 : stateAt t (x - 1) = 0 := ih _ (by
      intro h; apply hx; obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by push_cast; linarith⟩)
    have h2 : stateAt t (x + 1) = 0 := ih _ (by
      intro h; apply hx; obtain ⟨k, hk⟩ := h; exact ⟨k, by push_cast; linarith⟩)
    rw [stateAt_succ]
    simp [walkStep, h1, h2]

/-- Second moment at the time `t`. -/
noncomputable def a2 (t : ℕ) : ℝ := ∑' x : ℤ, (x : ℝ) ^ 2 * probAt t x

lemma a2_nonneg (t : ℕ) : 0 ≤ a2 t :=
  tsum_nonneg fun x => mul_nonneg (sq_nonneg _) (probAt_nonneg t x)

lemma a2_zero : a2 0 = 0 := by
  have : ∀ x : ℤ, (x : ℝ) ^ 2 * probAt 0 x = 0 := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · rw [probAt_support 0 x (by simpa using hx), mul_zero]
  simp [a2, this]

lemma a2_odd {t : ℕ} (ht : ¬ Even t) : 1 ≤ a2 t := by
  refine hasSum_le (fun x => ?_) (probAt_hasSum t) (second_moment_summable t).hasSum
  by_cases hx : x = 0
  · subst hx
    have : stateAt t 0 = 0 := state_parity t 0 (by rw [zero_add]; exact_mod_cast ht)
    simp [probAt, this]
  · have : (1 : ℝ) ≤ (x : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ x ^ 2 := by have := pow_pos (abs_pos.2 hx) 2; rw [sq_abs] at this; omega
      exact_mod_cast this
    exact le_mul_of_one_le_left (probAt_nonneg t x) this

lemma moment_sum (T : ℕ) (hT : 0 < T) : (T : ℝ) * moment2 T = ∑ t ∈ range (T + 1), a2 t := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have e : (T : ℝ) * moment2 T = ∑ t ∈ Icc 1 T, a2 t := by unfold moment2 a2; field_simp
  have hI : Icc 1 T = Ico (0 + 1) (T + 1) := by ext i; simp only [mem_Icc, mem_Ico]; omega
  rw [e, sum_range_succ', a2_zero, add_zero, hI, range_eq_Ico]
  exact (Finset.sum_Ico_add' a2 0 T 1).symm

lemma SW_eq (T : ℕ) (hT : 0 < T) : SW T = T + 1 + T * moment2 T := by
  rw [moment_sum T hT, SW, sum_congr rfl fun t _ => ah_eq t, sum_add_distrib]
  simp [a2]

lemma moment_low (T : ℕ) (hT : 0 < T) : 1 / 2 ≤ moment2 T := by
  have k (n : ℕ) : (n : ℝ) / 2 ≤ ∑ t ∈ range (n + 1), a2 t ∧
      ((n + 1 : ℕ) : ℝ) / 2 ≤ ∑ t ∈ range (n + 1 + 1), a2 t := by
    induction n with
    | zero =>
      have := a2_odd (t := 1) (by decide)
      simp [sum_range_succ, a2_zero]; linarith
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [sum_range_succ, sum_range_succ]
      have p := a2_nonneg (n + 1)
      have q := a2_nonneg (n + 1 + 1)
      have r : 1 ≤ a2 (n + 1) + a2 (n + 1 + 1) := by
        by_cases h : Even (n + 1)
        · linarith [a2_odd (t := n + 1 + 1) (by rw [Nat.even_add_one]; exact not_not.2 h)]
        · linarith [a2_odd h]
      push_cast; linarith [ih.1]
  have h := (k T).1
  rw [← moment_sum T hT] at h
  have T0 : (0 : ℝ) < T := by exact_mod_cast hT
  refine le_of_mul_le_mul_left ?_ T0
  linarith

/-- For all large `T`, the numbers `log (moment2 T)` and `log (1 + moment2 ⌈exp n⌉)` with
`n = ⌊log T⌋` differ by at most a constant. -/
theorem log_comparison : ∃ B : ℝ, ∀ᶠ T : ℕ in atTop,
    |Real.log (moment2 T) - Real.log (1 + moment2 ⌈Real.exp ((⌊Real.log (T : ℝ)⌋₊ : ℕ) : ℝ)⌉₊)| ≤ B := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 4 * (2 ^ 70) ^ 11 := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by rw [hC]; norm_num
  refine ⟨Real.log (2 * C) + Real.log 6, ?_⟩
  filter_upwards [eventually_ge_atTop 4000] with T hT
  have T4 : (4000 : ℝ) ≤ T := by exact_mod_cast hT
  have T0 : (0 : ℝ) < T := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊Real.log (T : ℝ)⌋₊ := ⟨_, rfl⟩
  rw [← hk]
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈Real.exp (k : ℝ)⌉₊ := ⟨_, rfl⟩
  rw [← hN]
  have l1 : (k : ℝ) ≤ Real.log T := by
    rw [hk]; exact Nat.floor_le (Real.log_nonneg (by linarith))
  have l2 : Real.log T < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
  have NT : N ≤ T := by rw [hN]; exact Nat.ceil_le.2 ((Real.le_log_iff_exp_le T0).1 l1)
  have TN : (T : ℝ) ≤ 4 * N := by
    have a := (Real.log_lt_iff_lt_exp T0).1 l2
    rw [Real.exp_add] at a
    have b : Real.exp (k : ℝ) ≤ N := by rw [hN]; exact Nat.le_ceil _
    have c : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have := mul_le_mul b c (Real.exp_pos _).le (Nat.cast_nonneg N)
    linarith
  have N1 : (1000 : ℝ) ≤ N := by linarith
  have N1' : 1000 ≤ N := by exact_mod_cast N1
  have d := SW_doubling N T N1' (by exact_mod_cast TN)
  rw [← hC, SW_eq T (by omega), SW_eq N (by omega)] at d
  have mT := moment_low T (by omega)
  have mN := moment_low N (by omega)
  have NT' : (N : ℝ) ≤ T := by exact_mod_cast NT
  have up : moment2 T ≤ 2 * C * (1 + moment2 N) := by
    refine le_of_mul_le_mul_left ?_ T0
    have a : (N : ℝ) + 1 + N * moment2 N ≤ 2 * (N * (1 + moment2 N)) := by nlinarith
    have b := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ C)
    have c := mul_le_mul_of_nonneg_right NT' (by positivity : 0 ≤ 2 * C * (1 + moment2 N))
    linarith
  have lo : 1 + moment2 N ≤ 6 * moment2 T := by
    have a : (N : ℝ) * moment2 N ≤ T * moment2 T := by
      rw [moment_sum N (by omega), moment_sum T (by omega)]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun t _ _ => a2_nonneg t
    have b : (N : ℝ) * moment2 N ≤ N * (4 * moment2 T) := by
      have := mul_le_mul_of_nonneg_right TN (by linarith : 0 ≤ moment2 T)
      linarith
    have := le_of_mul_le_mul_left b (by linarith)
    linarith
  have e1 := Real.log_le_log (by linarith) up
  have e2 := Real.log_le_log (by linarith) lo
  rw [Real.log_mul (by positivity) (by linarith)] at e1 e2
  have p1 : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have p2 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith

end

end QWDouble

theorem OMA.solution : OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R2.H3 :=
  QWDouble.log_comparison
