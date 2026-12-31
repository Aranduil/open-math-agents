import OMAReductions.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1
import Mathlib

/-!
A power-saving upper bound for the averaged second moment of a quasiperiodic quantum walk

This proves H3 of the reduction R1: if log(moment2 T)/(2 log T) converges to a real
number β₂, then β₂ < 1.
With φ the golden ratio and B = φ^4 · 4801/4800, the proof gives
moment2 T ≤ 1456 · fib(4n+3)^2 whenever n ≥ 1, T ≥ 1 and 1536 T ≤ B^n.
Along the times T = ⌊B^n/1536⌋ this bounds the exponent by
(4 log φ + d/2)/(4 log φ + d) < 1, where d = log(4801/4800).

Scope
It does not prove H1 or H2 of that reduction. In particular it does not show that the
transport exponent exists or that it is positive. No attempt is made to optimize the
constants.

Credit
D. Damanik, J. Fillman and D. C. Ong, Spreading estimates for quantum walks on the
integer lattice via power-law bounds on transfer matrices (2016), derive upper
transport bounds from the growth of transfer matrices (Theorem 2.5). They apply this to
walks with Fibonacci coins (Theorem 7.1) when both rotation angles lie between π/4 and
π/2 and a coupling parameter is large. The coins here have the angles arccos(3/5) and
arccos(12/13), and the second is below π/4. The commutator invariant of the Fibonacci
trace map, used below, is standard. Some basic lemmas on Fibonacci words and on the walk
are shared with our separate proof of step H2 of the same reduction. No priority is claimed.

Outline
For a spectral parameter on the unit circle, the transfer matrices lie in SU(1,1). The
sum S of M* M over the partial products M of a block is a Hermitian form with equal
diagonal entries. Let D be the square root of its determinant. Over Fibonacci blocks,
D(k+2) ≥ D(k+1) + D(k), by the reversed Cauchy–Schwarz inequality.
Equality nearly holds at three consecutive levels only if two consecutive block
matrices almost preserve one form. The commutator invariant excludes this when the
squared sine of the angle is at least 1/10, and growing traces exclude it otherwise.
Hence D(4n+1) ≥ B^n/3 on the whole circle, while the block has fib(4n+2) sites.
For the generating function of the walk, damped by ρ² per step, the flux across a block
falls by a factor of at least 8 as soon as (1 − ρ²) D ≥ 64. The word repeats its first
fib(4n+2) letters after each Fibonacci number from fib(4n+3) on, so the flux decays along
both half-lines faster than the squared distance grows. Parseval's identity on the
circle turns this into the bound for moment2.
-/

namespace QWUpper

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

/-- A multiple `m α` with `1 ≤ m ≤ fib (k + 4) + 1` is farther than `α ^ (k + 5)` from every
integer. -/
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

/-- The letters `1, …, fib (k + 4)` are repeated after the site `fib (k + 5)`. -/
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
/-- The matrix `[[a + i b, c + i d], [c - i d, a - i b]]`. -/
structure Mob where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- The Hermitian form `[[p, q + i r], [q - i r, p]]`. -/
structure Frm where
  p : ℝ
  q : ℝ
  r : ℝ

def Mob.mul (M N : Mob) : Mob :=
  ⟨M.a * N.a - M.b * N.b + M.c * N.c + M.d * N.d,
   M.a * N.b + M.b * N.a + M.d * N.c - M.c * N.d,
   M.a * N.c - M.b * N.d + M.c * N.a + M.d * N.b,
   M.a * N.d + M.b * N.c + M.d * N.a - M.c * N.b⟩

def Mob.det (M : Mob) : ℝ := M.a ^ 2 + M.b ^ 2 - M.c ^ 2 - M.d ^ 2

def Mob.one : Mob := ⟨1, 0, 0, 0⟩

def Frm.add (S T : Frm) : Frm := ⟨S.p + T.p, S.q + T.q, S.r + T.r⟩
def Frm.zero : Frm := ⟨0, 0, 0⟩
def Frm.one : Frm := ⟨1, 0, 0⟩

/-- The pulled back form `M* S M`. -/
def act (M : Mob) (S : Frm) : Frm :=
  ⟨S.p * (M.a ^ 2 + M.b ^ 2 + M.c ^ 2 + M.d ^ 2) +
      2 * (S.q * (M.a * M.c - M.b * M.d) + S.r * (M.a * M.d + M.b * M.c)),
   2 * S.p * (M.a * M.c + M.b * M.d) + S.q * (M.a ^ 2 - M.b ^ 2 + M.c ^ 2 - M.d ^ 2) +
      2 * S.r * (M.a * M.b + M.c * M.d),
   2 * S.p * (M.a * M.d - M.b * M.c) + S.r * (M.a ^ 2 - M.b ^ 2 - M.c ^ 2 + M.d ^ 2) +
      2 * S.q * (M.c * M.d - M.a * M.b)⟩

def mix (S T : Frm) : ℝ := S.p * T.p - S.q * T.q - S.r * T.r

lemma mul_assoc' (M N K : Mob) : (M.mul N).mul K = M.mul (N.mul K) := by
  simp only [Mob.mul, Mob.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma one_mul' (M : Mob) : Mob.one.mul M = M := by
  cases M; simp [Mob.mul, Mob.one]

lemma mul_one' (M : Mob) : M.mul Mob.one = M := by
  cases M; simp [Mob.mul, Mob.one]

lemma det_mul (M N : Mob) : (M.mul N).det = M.det * N.det := by
  simp only [Mob.mul, Mob.det]; ring

lemma act_mul (M N : Mob) (S : Frm) : act (M.mul N) S = act N (act M S) := by
  simp only [act, Mob.mul, Frm.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

lemma act_add (M : Mob) (S T : Frm) : act M (S.add T) = (act M S).add (act M T) := by
  simp only [act, Frm.add, Frm.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

lemma act_one (S : Frm) : act Mob.one S = S := by
  cases S; simp [act, Mob.one]

lemma act_zero (M : Mob) : act M Frm.zero = Frm.zero := by simp [act, Frm.zero]

lemma add_assoc' (S T U : Frm) : (S.add T).add U = S.add (T.add U) := by
  simp only [Frm.add, Frm.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

lemma zero_add' (S : Frm) : Frm.zero.add S = S := by cases S; simp [Frm.zero, Frm.add]
lemma add_zero' (S : Frm) : S.add Frm.zero = S := by cases S; simp [Frm.zero, Frm.add]

lemma mix_act (M : Mob) (S T : Frm) : mix (act M S) (act M T) = M.det ^ 2 * mix S T := by
  simp only [mix, act, Mob.det]; ring

lemma mix_comm (S T : Frm) : mix S T = mix T S := by simp only [mix]; ring

lemma mix_add (S T U : Frm) : mix S (T.add U) = mix S T + mix S U := by
  simp only [mix, Frm.add]; ring

/-- Positive definite forms. -/
def Pos (S : Frm) : Prop := 0 < S.p ∧ 0 < mix S S

/-- Square root of the determinant of a form. -/
noncomputable def D (S : Frm) : ℝ := Real.sqrt (mix S S)

lemma D_sq {S : Frm} (h : Pos S) : D S ^ 2 = mix S S := Real.sq_sqrt h.2.le
lemma D_pos {S : Frm} (h : Pos S) : 0 < D S := Real.sqrt_pos.2 h.2

/-- Reversed Cauchy-Schwarz inequality. -/
lemma mix_ge' {S T : Frm} (hS : 0 ≤ S.p) (hS' : 0 ≤ mix S S) (hT : 0 ≤ T.p)
    (hT' : 0 ≤ mix T T) : D S * D T ≤ mix S T := by
  have e : D S * D T = Real.sqrt (mix S S * mix T T) := (Real.sqrt_mul hS' _).symm
  rw [e]
  have h1 : 0 ≤ mix S T := by
    have a : (S.q * T.q + S.r * T.r) ^ 2 ≤ (S.p * T.p) ^ 2 := by
      have c : (S.q * T.q + S.r * T.r) ^ 2 ≤ (S.q ^ 2 + S.r ^ 2) * (T.q ^ 2 + T.r ^ 2) := by
        nlinarith [sq_nonneg (S.q * T.r - S.r * T.q)]
      refine c.trans ?_
      rw [mul_pow]
      simp only [mix] at hS' hT'
      exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    have := abs_le_of_sq_le_sq' a (mul_nonneg hS hT)
    simp only [mix]; linarith [this.2]
  refine Real.sqrt_le_iff.2 ⟨h1, ?_⟩
  have k : 0 ≤ (S.p * T.q - S.q * T.p) ^ 2 + (S.p * T.r - S.r * T.p) ^ 2 -
      (S.q * T.r - S.r * T.q) ^ 2 := by
    rcases hS.eq_or_lt with h0 | h0
    · simp only [mix, ← h0] at hS'
      have q0 : S.q = 0 := by nlinarith [sq_nonneg S.q, sq_nonneg S.r]
      have r0 : S.r = 0 := by nlinarith [sq_nonneg S.q, sq_nonneg S.r]
      simp [q0, r0, ← h0]
    · set x := S.p * T.q - S.q * T.p
      set y := S.p * T.r - S.r * T.p
      have e1 : S.p * (S.q * T.r - S.r * T.q) = S.q * y - S.r * x := by simp only [x, y]; ring
      have e2 : (S.q * y - S.r * x) ^ 2 ≤ (S.q ^ 2 + S.r ^ 2) * (x ^ 2 + y ^ 2) := by
        nlinarith [sq_nonneg (S.q * x + S.r * y)]
      have e3 : (S.q ^ 2 + S.r ^ 2) * (x ^ 2 + y ^ 2) ≤ S.p ^ 2 * (x ^ 2 + y ^ 2) := by
        simp only [mix] at hS'
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      rw [← e1, mul_pow] at e2
      have := le_of_mul_le_mul_left (e2.trans e3) (by positivity)
      linarith
  simp only [mix]
  nlinarith [k]

lemma mix_ge {S T : Frm} (hS : Pos S) (hT : Pos T) : D S * D T ≤ mix S T :=
  mix_ge' hS.1.le hS.2.le hT.1.le hT.2.le

lemma pos_add {S T : Frm} (hS : Pos S) (hT : Pos T) : Pos (S.add T) := by
  refine ⟨add_pos hS.1 hT.1, ?_⟩
  have h := mix_ge hS hT
  have h2 := mul_pos (D_pos hS) (D_pos hT)
  have e : mix (S.add T) (S.add T) = mix S S + 2 * mix S T + mix T T := by
    simp only [mix, Frm.add]; ring
  rw [e]; linarith [hS.2, hT.2]

lemma D_act {M : Mob} (hM : M.det = 1) (S : Frm) : D (act M S) = D S := by
  unfold D; rw [mix_act, hM]; norm_num

lemma mix_act' {M : Mob} (hM : M.det = 1) (S T : Frm) :
    mix (act M S) (act M T) = mix S T := by rw [mix_act, hM]; norm_num

lemma pos_act {M : Mob} (hM : M.det = 1) {S : Frm} (hS : Pos S) : Pos (act M S) := by
  refine ⟨?_, by rw [mix_act' hM]; exact hS.2⟩
  have hx : mix (⟨1, 0, 0⟩ : Frm) (act M S) = (act M S).p := by simp [mix]
  have h1 : Pos (act M ⟨1, 0, 0⟩) := by
    refine ⟨?_, by rw [mix_act' hM]; norm_num [mix]⟩
    simp only [act, Mob.det] at *; nlinarith [sq_nonneg M.c, sq_nonneg M.d]
  -- the value is the common diagonal entry of M* S M; it is positive by the Cauchy-Schwarz inequality
  have hs := hS.2
  have hp := hS.1
  simp only [mix] at hs
  simp only [act]
  simp only [Mob.det] at hM
  set X := M.a * M.c - M.b * M.d
  set Y := M.a * M.d + M.b * M.c
  set E := M.a ^ 2 + M.b ^ 2 + M.c ^ 2 + M.d ^ 2
  have hE : 0 < E := by simp only [E]; nlinarith [sq_nonneg M.c, sq_nonneg M.d]
  have hXY : 4 * (X ^ 2 + Y ^ 2) = E ^ 2 - 1 := by
    have : 4 * (X ^ 2 + Y ^ 2) = E ^ 2 - (M.a ^ 2 + M.b ^ 2 - M.c ^ 2 - M.d ^ 2) ^ 2 := by
      simp only [X, Y, E]; ring
    rw [this, hM]; ring
  have k : (2 * (S.q * X + S.r * Y)) ^ 2 < (S.p * E) ^ 2 := by
    have k1 : (S.q * X + S.r * Y) ^ 2 ≤ (S.q ^ 2 + S.r ^ 2) * (X ^ 2 + Y ^ 2) := by
      nlinarith [sq_nonneg (S.q * Y - S.r * X)]
    have k2 : (S.q ^ 2 + S.r ^ 2) * (4 * (X ^ 2 + Y ^ 2)) ≤ S.p ^ 2 * (E ^ 2 - 1) := by
      rw [hXY]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by rw [← hXY]; positivity)
    nlinarith [pow_pos hp 2]
  have := (abs_lt_of_sq_lt_sq' k (by positivity)).1
  linarith

/-- The sum of two forms is close to the first one if both are close to each other. -/
lemma mix_self_add {S T : Frm} (hS : Pos S) (hT : Pos T) {c : ℝ} (hc : 1 ≤ c)
    (h : mix S T ≤ c * (D S * D T)) : mix S (S.add T) ≤ c * (D S * D (S.add T)) := by
  have a0 := D_pos hS
  have b0 := D_pos hT
  have hg := mix_ge hS hT
  have hA := pos_add hS hT
  have w0 := D_pos hA
  have a2 := D_sq hS
  have b2 := D_sq hT
  have w2 := D_sq hA
  have e : mix (S.add T) (S.add T) = mix S S + 2 * mix S T + mix T T := by
    simp only [mix, Frm.add]; ring
  rw [e, ← a2, ← b2] at w2
  rw [mix_add, ← a2]
  set a := D S
  set b := D T
  set w := D (S.add T)
  set m := mix S T
  have hab := mul_pos a0 b0
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [show (c * (a * w)) ^ 2 = c ^ 2 * a ^ 2 * w ^ 2 by ring, w2]
  -- m = a b t with 1 ≤ t ≤ c
  have c2 : 1 ≤ c ^ 2 := by nlinarith
  have k1 : m ^ 2 ≤ c ^ 2 * a ^ 2 * b ^ 2 := by
    have := pow_le_pow_left₀ (hab.le.trans hg) h 2
    linarith [this, show (c * (a * b)) ^ 2 = c ^ 2 * a ^ 2 * b ^ 2 by ring]
  have k2 : 0 ≤ (c ^ 2 - 1) * (a ^ 4 + 2 * a ^ 2 * m) :=
    mul_nonneg (by linarith) (by have := hab.le.trans hg; positivity)
  nlinarith

/-- Triangle inequality for the distance of forms, in terms of the hyperbolic cosine. -/
lemma mix_triangle {S T U : Frm} (hS : Pos S) (hT : Pos T) (hU : Pos U) {c : ℝ}
    (h1 : mix S T ≤ c * (D S * D T)) (h2 : mix T U ≤ c * (D T * D U)) :
    mix S U ≤ (2 * c ^ 2 - 1) * (D S * D U) := by
  have a0 := D_pos hS
  have b0 := D_pos hT
  have c0 := D_pos hU
  have g1 := mix_ge hS hT
  have g2 := mix_ge hT hU
  have a2 := D_sq hS
  have b2 := D_sq hT
  have u2 := D_sq hU
  have gram : 0 ≤ mix S S * mix T T * mix U U + 2 * mix S T * mix T U * mix S U -
      mix S S * mix T U ^ 2 - mix T T * mix S U ^ 2 - mix U U * mix S T ^ 2 := by
    have : mix S S * mix T T * mix U U + 2 * mix S T * mix T U * mix S U -
      mix S S * mix T U ^ 2 - mix T T * mix S U ^ 2 - mix U U * mix S T ^ 2 =
      (S.p * (T.q * U.r - T.r * U.q) - S.q * (T.p * U.r - T.r * U.p) +
        S.r * (T.p * U.q - T.q * U.p)) ^ 2 := by simp only [mix]; ring
    rw [this]; positivity
  rw [← a2, ← b2, ← u2] at gram
  set a := D S
  set b := D T
  set u := D U
  obtain ⟨x, hx⟩ : ∃ x, mix S T = x * (a * b) := ⟨mix S T / (a * b), by field_simp⟩
  obtain ⟨y, hy⟩ : ∃ y, mix T U = y * (b * u) := ⟨mix T U / (b * u), by field_simp⟩
  obtain ⟨z, hz⟩ : ∃ z, mix S U = z * (a * u) := ⟨mix S U / (a * u), by field_simp⟩
  rw [hx] at h1 g1 gram
  rw [hy] at h2 g2 gram
  rw [hz] at gram ⊢
  have x1 : 1 ≤ x := le_of_mul_le_mul_right (by linarith) (mul_pos a0 b0)
  have y1 : 1 ≤ y := le_of_mul_le_mul_right (by linarith) (mul_pos b0 c0)
  have xc := le_of_mul_le_mul_right h1 (mul_pos a0 b0)
  have yc := le_of_mul_le_mul_right h2 (mul_pos b0 c0)
  have g : 0 ≤ (a * b * u) ^ 2 * (1 + 2 * x * y * z - y ^ 2 - z ^ 2 - x ^ 2) := by linarith
  have g' := nonneg_of_mul_nonneg_right g (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have xx : x ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by linarith) xc 2
  have yy : y ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by linarith) yc 2
  have xy : x * y ≤ c ^ 2 := by nlinarith
  have k : (z - x * y) ^ 2 ≤ (c ^ 2 - 1) ^ 2 := by
    have : (x ^ 2 - 1) * (y ^ 2 - 1) ≤ (c ^ 2 - 1) * (c ^ 2 - 1) :=
      mul_le_mul (by linarith) (by linarith) (by nlinarith) (by nlinarith)
    nlinarith
  have := (abs_le_of_sq_le_sq' k (by nlinarith)).2
  linarith

/-- Pairing of the traceless part of `M` with the axis of the form `S`. -/
def mu (M : Mob) (S : Frm) : ℝ := M.b * S.p + M.c * S.r - M.d * S.q

lemma mix_act_self {M : Mob} (hM : M.det = 1) (S : Frm) :
    mix S (act M S) = 2 * (mix S S * M.a ^ 2 + mu M S ^ 2) - mix S S := by
  have e : mix S (act M S) = 2 * (mix S S * M.a ^ 2 + mu M S ^ 2) - mix S S * M.det := by
    simp only [mix, act, mu, Mob.det]; ring
  rw [e, hM, mul_one]

/-- The scalar product of traceless parts, and the commutator invariant. -/
def tl (M N : Mob) : ℝ := M.b * N.b - M.c * N.c - M.d * N.d
def comm (M N : Mob) : ℝ := tl M N ^ 2 - tl M M * tl N N

lemma comm_mul (M N : Mob) (hM : M.det = 1) (hN : N.det = 1) :
    comm N (M.mul N) = comm M N := by
  have e : comm N (M.mul N) = N.det * comm M N + 0 * M.det := by
    simp only [comm, tl, Mob.mul, Mob.det]; ring
  rw [e, hN]; ring

lemma final_bound {m n e f y h : ℝ} (e0 : 0 ≤ e) (f0 : 0 ≤ f) (eh : e ≤ h) (fh : f ≤ h)
    (mh : m ^ 2 ≤ 1 + h) (nh : n ^ 2 ≤ 1 + h) (yy : y ^ 2 ≤ e * f) :
    (m * n + y) ^ 2 - (m ^ 2 - e) * (n ^ 2 - f) ≤ 4 * h * (1 + h) := by
  have h0 : 0 ≤ h := e0.trans eh
  have k : 2 * (m * n) * y ≤ m ^ 2 * f + n ^ 2 * e := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : 4 * (m * n) ^ 2 * y ^ 2 ≤ 4 * (m * n) ^ 2 * (e * f) :=
      mul_le_mul_of_nonneg_left yy (by positivity)
    linarith [sq_nonneg (m ^ 2 * f - n ^ 2 * e)]
  have k1 : m ^ 2 * f ≤ (1 + h) * h := mul_le_mul mh fh f0 (by linarith)
  have k2 : n ^ 2 * e ≤ (1 + h) * h := mul_le_mul nh eh e0 (by linarith)
  linarith

/-- If two matrices of determinant one both almost preserve the same positive definite form, their
commutator invariant is at most `4 h (1 + h)`. -/
lemma comm_le {M N : Mob} (hM : M.det = 1) (hN : N.det = 1) {S : Frm} (hS : Pos S) {h : ℝ}
    (h1 : mix S (act M S) ≤ (1 + 2 * h) * mix S S)
    (h2 : mix S (act N S) ≤ (1 + 2 * h) * mix S S) :
    comm M N ≤ 4 * h * (1 + h) := by
  rw [mix_act_self hM] at h1
  rw [mix_act_self hN] at h2
  have gram : 0 ≤ mix S S * (tl M M * tl N N - tl M N ^ 2) - mu M S ^ 2 * tl N N -
      mu N S ^ 2 * tl M M + 2 * mu M S * mu N S * tl M N := by
    have : mix S S * (tl M M * tl N N - tl M N ^ 2) - mu M S ^ 2 * tl N N -
      mu N S ^ 2 * tl M M + 2 * mu M S * mu N S * tl M N =
      (S.p * (M.c * N.d - M.d * N.c) - (-S.r) * (M.b * N.d - M.d * N.b) +
        S.q * (M.b * N.c - M.c * N.b)) ^ 2 := by simp only [mix, tl, mu]; ring
    rw [this]; positivity
  have rcs (K : Mob) : mix S S * tl K K ≤ mu K S ^ 2 := by
    have hp := hS.1
    have hs := hS.2
    have e : S.p ^ 2 * (mu K S ^ 2 - mix S S * tl K K) =
        (S.p ^ 2 - S.q ^ 2 - S.r ^ 2) * ((K.c * S.p + K.b * S.r) ^ 2 + (K.d * S.p - K.b * S.q) ^ 2)
          + ((K.c * S.p + K.b * S.r) * S.r - (K.d * S.p - K.b * S.q) * S.q) ^ 2 := by
      simp only [mix, tl, mu]; ring
    have hs' : 0 < S.p ^ 2 - S.q ^ 2 - S.r ^ 2 := by simp only [mix] at hs; linarith
    have : 0 ≤ S.p ^ 2 * (mu K S ^ 2 - mix S S * tl K K) := by rw [e]; positivity
    linarith [nonneg_of_mul_nonneg_right this (by positivity)]
  have r1 := rcs M
  have r2 := rcs N
  have t1 : tl M M = 1 - M.a ^ 2 := by simp only [tl, Mob.det] at *; linarith
  have t2 : tl N N = 1 - N.a ^ 2 := by simp only [tl, Mob.det] at *; linarith
  have d2 := D_sq hS
  have d0 := D_pos hS
  rw [← d2] at h1 h2 gram r1 r2
  set d := D S
  obtain ⟨m, hm⟩ : ∃ m, mu M S = m * d := ⟨mu M S / d, by field_simp⟩
  obtain ⟨n, hn⟩ : ∃ n, mu N S = n * d := ⟨mu N S / d, by field_simp⟩
  rw [hm] at h1 r1 gram
  rw [hn] at h2 r2 gram
  have dd : 0 < d ^ 2 := by positivity
  have h1' : M.a ^ 2 + m ^ 2 ≤ 1 + h := le_of_mul_le_mul_left (by linarith) dd
  have h2' : N.a ^ 2 + n ^ 2 ≤ 1 + h := le_of_mul_le_mul_left (by linarith) dd
  have r1' : tl M M ≤ m ^ 2 := le_of_mul_le_mul_left (by linarith) dd
  have r2' : tl N N ≤ n ^ 2 := le_of_mul_le_mul_left (by linarith) dd
  have gr : 0 ≤ d ^ 2 * (tl M M * tl N N - tl M N ^ 2 - m ^ 2 * tl N N - n ^ 2 * tl M M +
      2 * m * n * tl M N) := by linarith
  have gr' := nonneg_of_mul_nonneg_right gr dd
  obtain ⟨e, he⟩ : ∃ e, e = m ^ 2 - tl M M := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = n ^ 2 - tl N N := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = tl M N - m * n := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by linarith
  have f0 : 0 ≤ f := by linarith
  have eh : e ≤ h := by linarith
  have fh : f ≤ h := by linarith
  have h0 : 0 ≤ h := e0.trans eh
  have mh : m ^ 2 ≤ 1 + h := by nlinarith [sq_nonneg M.a]
  have nh : n ^ 2 ≤ 1 + h := by nlinarith [sq_nonneg N.a]
  have t1' : tl M M = m ^ 2 - e := by linarith
  have t2' : tl N N = n ^ 2 - f := by linarith
  have t3' : tl M N = m * n + y := by linarith
  unfold comm
  rw [t1', t2', t3'] at gr' ⊢
  have yy : y ^ 2 ≤ e * f := by linarith
  exact final_bound e0 f0 eh fh mh nh yy

lemma trace_le {M : Mob} (hM : M.det = 1) {S : Frm} (hS : Pos S) {h : ℝ}
    (h1 : mix S (act M S) ≤ (1 + 2 * h) * mix S S) : M.a ^ 2 ≤ 1 + h := by
  rw [mix_act_self hM] at h1
  exact le_of_mul_le_mul_left (by nlinarith [sq_nonneg (mu M S)]) hS.2

end

section
/-- Transfer matrices of the two coins at the spectral parameter `c + i s`. -/
noncomputable def T0 (c s : ℝ) : Mob := ⟨5 / 3 * c, 5 / 3 * s, 4 / 3, 0⟩
noncomputable def T1 (c s : ℝ) : Mob := ⟨13 / 12 * c, 13 / 12 * s, 5 / 12, 0⟩

noncomputable def MM (c s : ℝ) : ℕ → Mob
  | 0 => T0 c s
  | 1 => T1 c s
  | n + 2 => (MM c s n).mul (MM c s (n + 1))

noncomputable def SS (c s : ℝ) : ℕ → Frm
  | 0 => Frm.one
  | 1 => Frm.one
  | n + 2 => (SS c s (n + 1)).add (act (MM c s (n + 1)) (SS c s n))

section
variable {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
include hcs

lemma T0_det : (T0 c s).det = 1 := by simp only [T0, Mob.det]; linarith
lemma T1_det : (T1 c s).det = 1 := by simp only [T1, Mob.det]; linarith

lemma MM_det (n : ℕ) : (MM c s n).det = 1 ∧ (MM c s (n + 1)).det = 1 := by
  induction n with
  | zero => exact ⟨T0_det hcs, T1_det hcs⟩
  | succ n ih => exact ⟨ih.2, by rw [MM, det_mul, ih.1, ih.2, one_mul]⟩

omit hcs in
lemma pos_one : Pos Frm.one := by simp [Pos, Frm.one, mix]

lemma SS_pos (n : ℕ) : Pos (SS c s n) ∧ Pos (SS c s (n + 1)) := by
  induction n with
  | zero => exact ⟨pos_one, pos_one⟩
  | succ n ih => exact ⟨ih.2, pos_add ih.2 (pos_act (MM_det hcs n).2 ih.1)⟩

lemma MM_comm (n : ℕ) : comm (MM c s n) (MM c s (n + 1)) = 9 / 16 * s ^ 2 := by
  induction n with
  | zero => simp only [MM, T0, T1, comm, tl]; ring
  | succ n ih => rw [← ih, MM]; exact comm_mul _ _ (MM_det hcs n).1 (MM_det hcs n).2

omit hcs in
lemma trace_rec (M N : Mob) (hN : N.det = 1) :
    (N.mul (M.mul N)).a = 2 * N.a * (M.mul N).a - M.a := by
  have e : (N.mul (M.mul N)).a = 2 * N.a * (M.mul N).a - M.a * N.det := by
    simp only [Mob.mul, Mob.det]; ring
  rw [e, hN, mul_one]

/-- If `s ^ 2 < 1 / 10`, the half traces from the index `1` on have absolute value at least
`41 / 40`, and they do not decrease in absolute value. -/
lemma trace_gap (h : s ^ 2 < 1 / 10) (n : ℕ) :
    41 / 40 ≤ |(MM c s (n + 1)).a| ∧ |(MM c s (n + 1)).a| ≤ |(MM c s (n + 2)).a| ∧
      |(MM c s n).a| ≤ |(MM c s (n + 2)).a| := by
  induction n with
  | zero =>
    have hc : 9 / 10 < |c| ^ 2 := by rw [sq_abs]; linarith
    have hc1 : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg s])
    have hc0 : 0.948 ≤ |c| := by nlinarith [abs_nonneg c]
    have e0 : |(MM c s 0).a| = 5 / 3 * |c| := by
      simp only [MM, T0, abs_mul]; norm_num
    have e1 : |(MM c s 1).a| = 13 / 12 * |c| := by
      simp only [MM, T1, abs_mul]; norm_num
    have e2 : 2 ≤ |(MM c s 2).a| := by
      refine le_trans ?_ (le_abs_self _)
      simp only [MM, T0, T1, Mob.mul]
      nlinarith
    rw [zero_add, zero_add, e0, e1]
    refine ⟨by linarith, by linarith, by linarith⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e : (MM c s (n + 3)).a =
        2 * (MM c s (n + 1)).a * (MM c s (n + 2)).a - (MM c s n).a :=
      trace_rec _ _ (MM_det hcs n).2
    have k : 2 * |(MM c s (n + 1)).a| * |(MM c s (n + 2)).a| - |(MM c s n).a| ≤
        |(MM c s (n + 3)).a| := by
      rw [e]
      refine le_trans (le_of_eq ?_) (abs_sub_abs_le_abs_sub _ _)
      rw [abs_mul, abs_mul]; norm_num
    have k2 : |(MM c s (n + 2)).a| ≤ |(MM c s (n + 3)).a| := by nlinarith
    exact ⟨h1.trans h2, k2, h2.trans k2⟩

/-- No positive definite form is almost preserved by two consecutive block matrices. -/
lemma exclusion (n : ℕ) {S : Frm} (hS : Pos S)
    (h1 : mix S (act (MM c s n) S) ≤ (1 + 2 * (321 / 25600)) * mix S S)
    (h2 : mix S (act (MM c s (n + 1)) S) ≤ (1 + 2 * (321 / 25600)) * mix S S) : False := by
  have d := MM_det hcs n
  rcases lt_or_ge (s ^ 2) (1 / 10) with h | h
  · have a := (trace_gap hcs h n).1
    have b := trace_le d.2 hS h2
    rw [← sq_abs] at b
    nlinarith
  · have a := comm_le d.1 d.2 hS h1 h2
    rw [MM_comm hcs] at a
    linarith

omit hcs in
lemma DD_one : D (SS c s 0) = 1 ∧ D (SS c s 1) = 1 := by
  simp [SS, D, Frm.one, mix]

lemma window (n : ℕ)
    (h1 : mix (SS c s (n + 1)) (act (MM c s (n + 1)) (SS c s n)) ≤
      161 / 160 * (D (SS c s (n + 1)) * D (SS c s n)))
    (h2 : mix (SS c s (n + 2)) (act (MM c s (n + 2)) (SS c s (n + 1))) ≤
      161 / 160 * (D (SS c s (n + 2)) * D (SS c s (n + 1))))
    (h3 : mix (SS c s (n + 3)) (act (MM c s (n + 3)) (SS c s (n + 2))) ≤
      161 / 160 * (D (SS c s (n + 3)) * D (SS c s (n + 2)))) : False := by
  have p0 := (SS_pos hcs n).1
  have p1 := (SS_pos hcs n).2
  have p2 := (SS_pos hcs (n + 1)).2
  have p3 := (SS_pos hcs (n + 2)).2
  have m1 := (MM_det hcs n).2
  have m2 := (MM_det hcs (n + 1)).2
  have m3 := (MM_det hcs (n + 2)).2
  have a1 : mix (SS c s (n + 1)) (SS c s (n + 2)) ≤
      161 / 160 * (D (SS c s (n + 1)) * D (SS c s (n + 2))) :=
    mix_self_add p1 (pos_act m1 p0) (by norm_num) (by rw [D_act m1]; exact h1)
  have a2 : mix (SS c s (n + 2)) (SS c s (n + 3)) ≤
      161 / 160 * (D (SS c s (n + 2)) * D (SS c s (n + 3))) :=
    mix_self_add p2 (pos_act m2 p1) (by norm_num) (by rw [D_act m2]; exact h2)
  refine exclusion hcs (n + 2) p2 ?_ ?_
  · have := mix_triangle p2 (pos_act m2 p1) (pos_act m2 p2) (c := 161 / 160)
      (by rw [D_act m2]; exact h2) (by rw [mix_act' m2, D_act m2, D_act m2]; exact a1)
    rw [D_act m2, ← sq, D_sq p2] at this
    exact this.trans_eq (by ring)
  · have := mix_triangle p2 p3 (pos_act m3 p2) (c := 161 / 160) a2
      (by rw [D_act m3]; exact h3)
    rw [D_act m3, ← sq, D_sq p2] at this
    exact this.trans_eq (by ring)

lemma D_succ_sq (n : ℕ) : D (SS c s (n + 2)) ^ 2 = D (SS c s (n + 1)) ^ 2 +
    2 * mix (SS c s (n + 1)) (act (MM c s (n + 1)) (SS c s n)) + D (SS c s n) ^ 2 := by
  have m1 := (MM_det hcs n).2
  rw [D_sq (SS_pos hcs (n + 1)).2, D_sq (SS_pos hcs n).2, D_sq (SS_pos hcs n).1,
    ← mix_act' m1 (SS c s n), SS]
  simp only [mix, Frm.add]; ring

lemma D_grow (n : ℕ) : D (SS c s (n + 1)) + D (SS c s n) ≤ D (SS c s (n + 2)) := by
  have h := D_succ_sq hcs n
  have g := mix_ge (SS_pos hcs n).2 (pos_act (MM_det hcs n).2 (SS_pos hcs n).1)
  rw [D_act (MM_det hcs n).2] at g
  refine le_of_sq_le_sq ?_ (D_pos (SS_pos hcs (n + 1)).2).le
  nlinarith

lemma D_mono (n : ℕ) : D (SS c s n) ≤ D (SS c s (n + 1)) := by
  cases n with
  | zero => rw [zero_add, DD_one.1, DD_one.2]
  | succ n => linarith [D_grow hcs n, D_pos (SS_pos hcs n).1]

lemma D_gain (n : ℕ) (h : 161 / 160 * (D (SS c s (n + 1)) * D (SS c s n)) <
      mix (SS c s (n + 1)) (act (MM c s (n + 1)) (SS c s n))) :
    D (SS c s (n + 1)) + 641 / 640 * D (SS c s n) ≤ D (SS c s (n + 2)) := by
  have h' := D_succ_sq hcs n
  have m := D_mono hcs n
  have d0 := D_pos (SS_pos hcs n).1
  refine le_of_sq_le_sq ?_ (D_pos (SS_pos hcs (n + 1)).2).le
  nlinarith [mul_le_mul_of_nonneg_right m d0.le]

/-- Growth potential. -/
noncomputable def Ph (c s : ℝ) (n : ℕ) : ℝ :=
  Real.goldenRatio * D (SS c s (n + 1)) + D (SS c s n)

omit hcs in
lemma gold : 1.618 < Real.goldenRatio ∧ Real.goldenRatio < 1.6181 ∧
    Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := by
  have h1 : (2.236 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 5 < 2.2362 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨?_, ?_, Real.goldenRatio_sq⟩ <;> unfold Real.goldenRatio <;> linarith

lemma Ph_step (n : ℕ) : Real.goldenRatio * Ph c s n ≤ Ph c s (n + 1) := by
  obtain ⟨g1, -, g3⟩ := gold
  have h := mul_le_mul_of_nonneg_left (D_grow hcs n) (by linarith : 0 ≤ Real.goldenRatio)
  have e : Real.goldenRatio ^ 2 * D (SS c s (n + 1)) =
      (Real.goldenRatio + 1) * D (SS c s (n + 1)) := by rw [g3]
  unfold Ph
  change _ ≤ Real.goldenRatio * D (SS c s (n + 2)) + _
  linarith

lemma Ph_pos (n : ℕ) : 0 < Ph c s n := by
  have a := D_pos (SS_pos hcs n).1
  have b := D_pos (SS_pos hcs n).2
  have g : 0 < Real.goldenRatio := by linarith [gold.1]
  unfold Ph; positivity

/-- A block sum that is not close to its predecessor pulled back by the block matrix gives an extra
gain. -/
lemma Ph_gain (n : ℕ) (h : 161 / 160 * (D (SS c s (n + 2)) * D (SS c s (n + 1))) <
      mix (SS c s (n + 2)) (act (MM c s (n + 2)) (SS c s (n + 1)))) :
    Real.goldenRatio ^ 2 * (4801 / 4800) * Ph c s n ≤ Ph c s (n + 2) := by
  obtain ⟨g1, g2, g3⟩ := gold
  have p0 := Ph_pos hcs n
  have s1 := Ph_step hcs n
  have s2 := Ph_step hcs (n + 1)
  have hg := D_gain hcs (n + 1) h
  have d1 := D_pos (SS_pos hcs n).2
  have m0 := D_mono hcs n
  set g := Real.goldenRatio
  rcases le_total (D (SS c s (n + 2))) (4 * D (SS c s (n + 1))) with hc | hc
  · have u : Ph c s (n + 1) ≤ 7.5 * D (SS c s (n + 1)) := by
      unfold Ph; nlinarith
    have k : g * (4801 / 4800) * Ph c s (n + 1) ≤ Ph c s (n + 2) := by
      have e : g * Ph c s (n + 1) + g / 640 * D (SS c s (n + 1)) ≤ Ph c s (n + 2) := by
        have := mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ g)
        unfold Ph; change _ ≤ g * D (SS c s (n + 1 + 2)) + D (SS c s (n + 2))
        nlinarith
      have := mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ g / 4800)
      linarith
    have := mul_le_mul_of_nonneg_left s1 (by linarith : 0 ≤ g * (4801 / 4800))
    linarith
  · have a : 4 * g * D (SS c s (n + 1)) ≤ Ph c s (n + 1) := by
      unfold Ph; change _ ≤ g * D (SS c s (n + 2)) + _
      have := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ g)
      linarith
    have b : Ph c s n ≤ (g + 1) * D (SS c s (n + 1)) := by unfold Ph; linarith
    have k : g * (4801 / 4800) * Ph c s n ≤ Ph c s (n + 1) := by
      refine le_trans ?_ a
      have := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ g * (4801 / 4800))
      refine this.trans ?_
      have : (4801 / 4800) * (g + 1) ≤ 4 := by linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ g * D (SS c s (n + 1)))
      linarith
    have := mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ g)
    linarith

/-- Guaranteed growth factor of the potential per four levels. -/
noncomputable def BB : ℝ := Real.goldenRatio ^ 4 * (4801 / 4800)

lemma Ph_four (n : ℕ) : BB * Ph c s n ≤ Ph c s (n + 4) := by
  have g0 : 0 < Real.goldenRatio := by linarith [gold.1]
  have s0 := Ph_step hcs n
  have s1 := Ph_step hcs (n + 1)
  have s2 := Ph_step hcs (n + 2)
  have s3 := Ph_step hcs (n + 3)
  unfold BB
  by_contra! hcon
  refine window hcs (n + 1) ?_ ?_ ?_ <;> by_contra! h <;> refine absurd ?_ (not_le.2 hcon)
  · have := Ph_gain hcs n h
    have a := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ Real.goldenRatio ^ 2)
    have b := mul_le_mul_of_nonneg_left s2 g0.le
    linarith
  · have := Ph_gain hcs (n + 1) h
    have a := mul_le_mul_of_nonneg_left s0
      (by positivity : 0 ≤ Real.goldenRatio ^ 3 * (4801 / 4800))
    have b := mul_le_mul_of_nonneg_left this g0.le
    linarith
  · have := Ph_gain hcs (n + 2) h
    have a := mul_le_mul_of_nonneg_left s0
      (by positivity : 0 ≤ Real.goldenRatio ^ 3 * (4801 / 4800))
    have b := mul_le_mul_of_nonneg_left s1
      (by positivity : 0 ≤ Real.goldenRatio ^ 2 * (4801 / 4800))
    linarith

/-- Lower bound for the block forms, uniform on the unit circle. -/
theorem D_lower (n : ℕ) : BB ^ n / 3 ≤ D (SS c s (4 * n + 1)) := by
  obtain ⟨g1, g2, -⟩ := gold
  have B0 : 0 < BB := by unfold BB; positivity
  have h : BB ^ n ≤ Ph c s (4 * n) := by
    induction n with
    | zero =>
      simp only [pow_zero, mul_zero, Ph, zero_add, DD_one.1, DD_one.2]; linarith
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih B0.le).trans (Ph_four hcs (4 * n))
  have m := D_mono hcs (4 * n)
  have d := D_pos (SS_pos hcs (4 * n)).2
  have : Ph c s (4 * n) ≤ 3 * D (SS c s (4 * n + 1)) := by unfold Ph; nlinarith
  linarith

end

end

section
/-- The vector of quadratic quantities of a pair of complex numbers. -/
noncomputable def vec (x z : ℂ) : Frm :=
  ⟨‖x‖ ^ 2 + ‖z‖ ^ 2, -2 * (x.re * z.re + x.im * z.im), 2 * (x.re * z.im - x.im * z.re)⟩

lemma nsq (x : ℂ) : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma vec_mix (x z : ℂ) : mix (vec x z) (vec x z) = (‖x‖ ^ 2 - ‖z‖ ^ 2) ^ 2 := by
  simp only [mix, vec, nsq]; ring

/-- The matrix `M` maps the pair `(x, z)` to `(x', z')`. -/
def Maps (M : Mob) (x z x' z' : ℂ) : Prop :=
  x' = (⟨M.a, M.b⟩ : ℂ) * x + (⟨M.c, M.d⟩ : ℂ) * z ∧
  z' = (⟨M.c, -M.d⟩ : ℂ) * x + (⟨M.a, -M.b⟩ : ℂ) * z

lemma mix_maps {M : Mob} {x z x' z' : ℂ} (h : Maps M x z x' z') (S : Frm) :
    mix (act M S) (vec x z) = mix S (vec x' z') := by
  obtain ⟨rfl, rfl⟩ := h
  simp only [mix, act, vec, nsq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

lemma flux_maps {M : Mob} (hM : M.det = 1) {x z x' z' : ℂ} (h : Maps M x z x' z') :
    ‖x'‖ ^ 2 - ‖z'‖ ^ 2 = ‖x‖ ^ 2 - ‖z‖ ^ 2 := by
  obtain ⟨rfl, rfl⟩ := h
  have e : ‖x‖ ^ 2 - ‖z‖ ^ 2 = M.det * (‖x‖ ^ 2 - ‖z‖ ^ 2) := by rw [hM, one_mul]
  rw [e]
  simp only [nsq, Mob.det, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

/-- Let `S` be positive semidefinite and `0 < ρ ≤ 1`. If the flux stays nonnegative under
`diag (ρ, 1/ρ)`, the value of `S` falls at most by the square of the factor by which the
flux falls (stated without division). -/
lemma damp {S : Frm} (hp : 0 ≤ S.p) (hS : 0 ≤ mix S S) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1)
    {x z : ℂ} (hJ : 0 ≤ ‖(ρ : ℂ) * x‖ ^ 2 - ‖z / (ρ : ℂ)‖ ^ 2) :
    (‖(ρ : ℂ) * x‖ ^ 2 - ‖z / (ρ : ℂ)‖ ^ 2) ^ 2 * mix S (vec x z) ≤
      (‖x‖ ^ 2 - ‖z‖ ^ 2) ^ 2 * mix S (vec ((ρ : ℂ) * x) (z / (ρ : ℂ))) := by
  have e1 : ‖(ρ : ℂ) * x‖ = ρ * ‖x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
  have e2 : ‖z / (ρ : ℂ)‖ = ‖z‖ / ρ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le]
  have r0 : (ρ : ℝ) ≠ 0 := h0.ne'
  have cr : ((ρ : ℂ) * x).re * (z / (ρ : ℂ)).re + ((ρ : ℂ) * x).im * (z / (ρ : ℂ)).im =
      x.re * z.re + x.im * z.im := by
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.div_ofReal_re,
      Complex.div_ofReal_im]
    field_simp
  have ci : ((ρ : ℂ) * x).re * (z / (ρ : ℂ)).im - ((ρ : ℂ) * x).im * (z / (ρ : ℂ)).re =
      x.re * z.im - x.im * z.re := by
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.div_ofReal_re,
      Complex.div_ofReal_im]
    field_simp
  simp only [mix, vec, cr, ci, e1, e2] at *
  have hn : ‖x‖ ^ 2 * ‖z‖ ^ 2 =
      (x.re * z.re + x.im * z.im) ^ 2 + (x.re * z.im - x.im * z.re) ^ 2 := by
    rw [nsq, nsq]; ring
  have a0 := norm_nonneg x
  have b0 := norm_nonneg z
  set α := ‖x‖
  set β := ‖z‖
  set u := x.re * z.re + x.im * z.im
  set v := x.re * z.im - x.im * z.re
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = β / ρ := ⟨_, rfl⟩
  have g0 : 0 ≤ γ := by rw [hγ]; positivity
  have hb : β = ρ * γ := by rw [hγ]; field_simp
  rw [← hγ] at hJ ⊢
  have ga : γ ≤ ρ * α := by
    have : γ ^ 2 ≤ (ρ * α) ^ 2 := by linarith
    exact le_of_sq_le_sq this (by positivity)
  -- the cross term
  obtain ⟨X, hX⟩ : ∃ X, X = -(S.q * (-2 * u)) - S.r * (2 * v) := ⟨_, rfl⟩
  have X2 : -(2 * S.p * (α * β)) ≤ X := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).1
    have k1 : X ^ 2 ≤ 4 * ((S.q ^ 2 + S.r ^ 2) * (u ^ 2 + v ^ 2)) := by
      rw [hX]; nlinarith [sq_nonneg (S.q * v + S.r * u)]
    have k2 : (S.q ^ 2 + S.r ^ 2) * (u ^ 2 + v ^ 2) ≤ S.p ^ 2 * (u ^ 2 + v ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    rw [← hn] at k1 k2
    nlinarith
  have lam : ((ρ * α) ^ 2 - γ ^ 2) ^ 2 ≤ (α ^ 2 - β ^ 2) ^ 2 := by
    have : (ρ * α) ^ 2 - γ ^ 2 ≤ α ^ 2 - β ^ 2 := by
      rw [hb]
      have : ρ ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
      nlinarith [sq_nonneg α, sq_nonneg γ]
    exact pow_le_pow_left₀ hJ this 2
  have key : ((ρ * α) ^ 2 - γ ^ 2) ^ 2 * (α - β) ^ 2 ≤ (α ^ 2 - β ^ 2) ^ 2 * (ρ * α - γ) ^ 2 := by
    have s1 : ρ * α + γ ≤ α + β := by
      rw [hb]
      have h2 : (1 - ρ) * γ ≤ (1 - ρ) * α :=
        mul_le_mul_of_nonneg_left (ga.trans (mul_le_of_le_one_left a0 h1)) (by linarith)
      linarith
    have s2 : (ρ * α + γ) ^ 2 ≤ (α + β) ^ 2 := pow_le_pow_left₀ (by positivity) s1 2
    have := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ ((ρ * α - γ) * (α - β)) ^ 2)
    linarith
  have t1 := mul_le_mul_of_nonneg_left key hp
  have t2 := mul_le_mul_of_nonneg_left X2 (sub_nonneg.2 lam)
  have cross : ρ * α * γ = α * β := by rw [hb]; ring
  have fin1 : S.p * (α ^ 2 + β ^ 2) - S.q * (-2 * u) - S.r * (2 * v) =
      S.p * (α ^ 2 + β ^ 2) + X := by rw [hX]; ring
  have fin2 : S.p * ((ρ * α) ^ 2 + γ ^ 2) - S.q * (-2 * u) - S.r * (2 * v) =
      S.p * ((ρ * α) ^ 2 + γ ^ 2) + X := by rw [hX]; ring
  rw [fin1, fin2]
  have e3 : (ρ * α - γ) ^ 2 = (ρ * α) ^ 2 + γ ^ 2 - 2 * (α * β) := by rw [← cross]; ring
  rw [e3] at t1
  linarith

section
variable (T : ℕ → Mob)

/-- Product of the matrices at the sites `x + 1, …, x + L`. -/
def prodM : ℕ → ℕ → Mob
  | _, 0 => Mob.one
  | x, L + 1 => (prodM (x + 1) L).mul (T (x + 1))

/-- Sum of `M* M` over the partial products `M` at the sites `x + 1, …, x + L`, each taken
before its site is crossed. -/
def sumS : ℕ → ℕ → Frm
  | _, 0 => Frm.zero
  | x, L + 1 => Frm.one.add (act (T (x + 1)) (sumS (x + 1) L))

lemma prodM_append (L K x : ℕ) :
    prodM T x (L + K) = (prodM T (x + L) K).mul (prodM T x L) := by
  induction L generalizing x with
  | zero => simp [prodM, mul_one']
  | succ L ih =>
    rw [show L + 1 + K = (L + K) + 1 by ring, prodM, ih, prodM, mul_assoc',
      show x + 1 + L = x + (L + 1) by ring]

lemma sumS_append (L K x : ℕ) :
    sumS T x (L + K) = (sumS T x L).add (act (prodM T x L) (sumS T (x + L) K)) := by
  induction L generalizing x with
  | zero => simp [sumS, prodM, act_one, zero_add']
  | succ L ih =>
    rw [show L + 1 + K = (L + K) + 1 by ring, sumS, ih, sumS, prodM, act_mul, act_add,
      add_assoc', show x + 1 + L = x + (L + 1) by ring]

lemma shift_eq (L : ℕ) (x y : ℕ) (h : ∀ i, 1 ≤ i → i ≤ L → T (x + i) = T (y + i)) :
    prodM T x L = prodM T y L ∧ sumS T x L = sumS T y L := by
  induction L generalizing x y with
  | zero => exact ⟨rfl, rfl⟩
  | succ L ih =>
    obtain ⟨h1, h2⟩ := ih (x + 1) (y + 1) fun i hi hL => by
      have := h (i + 1) (by omega) (by omega)
      rwa [show x + 1 + i = x + (i + 1) by ring, show y + 1 + i = y + (i + 1) by ring]
    rw [prodM, prodM, sumS, sumS, h1, h2, h 1 le_rfl (by omega)]
    exact ⟨rfl, rfl⟩

variable {T} (hT : ∀ x, (T x).det = 1)
include hT

lemma sumS_nonneg (L x : ℕ) : 0 ≤ (sumS T x L).p ∧ 0 ≤ mix (sumS T x L) (sumS T x L) := by
  suffices h : sumS T x L = Frm.zero ∨ Pos (sumS T x L) by
    rcases h with h | h
    · rw [h]; simp [Frm.zero, mix]
    · exact ⟨h.1.le, h.2.le⟩
  induction L generalizing x with
  | zero => exact Or.inl rfl
  | succ L ih =>
    right
    have p1 : Pos Frm.one := by simp [Pos, Frm.one, mix]
    rcases ih (x + 1) with h | h
    · rw [sumS, h, act_zero, add_zero']; exact p1
    · exact pos_add p1 (pos_act (hT _) h)

/-- Telescoped flux loss over a block. -/
lemma block_loss {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (a b : ℕ → ℂ) (L : ℕ) (x : ℕ)
    (hs : ∀ i, x ≤ i → i < x + L → Maps (T (i + 1)) (ρ * a (i + 1)) (b i / ρ)
      (a (i + 2) / ρ) (ρ * b (i + 1)))
    (hJ : 0 < ‖a (x + L + 1)‖ ^ 2 - ‖b (x + L)‖ ^ 2) :
    ‖a (x + L + 1)‖ ^ 2 - ‖b (x + L)‖ ^ 2 ≤ ‖a (x + 1)‖ ^ 2 - ‖b x‖ ^ 2 ∧
    (1 - ρ ^ 2) * mix (sumS T x L) (vec (a (x + 1)) (b x)) *
        (‖a (x + L + 1)‖ ^ 2 - ‖b (x + L)‖ ^ 2) ^ 2 ≤
      (‖a (x + 1)‖ ^ 2 - ‖b x‖ ^ 2) ^ 2 * ((‖a (x + 1)‖ ^ 2 - ‖b x‖ ^ 2) -
        (‖a (x + L + 1)‖ ^ 2 - ‖b (x + L)‖ ^ 2)) := by
  induction L generalizing x with
  | zero => simp [sumS, Frm.zero, mix]
  | succ L ih =>
    have ih' := ih (x + 1) (fun i hi hL => hs i (by omega) (by omega))
      (by rw [show x + 1 + L = x + (L + 1) by ring]; exact hJ)
    rw [show x + 1 + L = x + (L + 1) by ring] at ih'
    obtain ⟨i1, i2⟩ := ih'
    have st := hs x le_rfl (by omega)
    have fl := flux_maps (hT (x + 1)) st
    have r2 : ρ ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
    have nm (y : ℂ) : ‖(ρ : ℂ) * y‖ ^ 2 = ρ ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le, mul_pow]
    have nd (y : ℂ) : ρ ^ 2 * ‖y / (ρ : ℂ)‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_pow]; field_simp
    -- the four fluxes
    obtain ⟨J2, e2⟩ : ∃ J, J = ‖a (x + 1 + 1)‖ ^ 2 - ‖b (x + 1)‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨J1, e1⟩ : ∃ J, J = ‖(ρ : ℂ) * a (x + 1)‖ ^ 2 - ‖b x / (ρ : ℂ)‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨J0, e0⟩ : ∃ J, J = ‖a (x + 1)‖ ^ 2 - ‖b x‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨JL, eL⟩ : ∃ J, J = ‖a (x + (L + 1) + 1)‖ ^ 2 - ‖b (x + (L + 1))‖ ^ 2 := ⟨_, rfl⟩
    rw [← e2, ← eL] at i1 i2
    rw [← eL] at hJ
    rw [← e0, ← eL]
    have l2 : J2 ≤ J1 := by
      rw [e1, ← fl, e2, nm]
      have := nd (a (x + 2))
      change ‖a (x + 2)‖ ^ 2 - _ ≤ _
      nlinarith [sq_nonneg ‖a (x + 2) / (ρ : ℂ)‖, sq_nonneg ‖b (x + 1)‖]
    have l1 : (1 - ρ ^ 2) * (‖(ρ : ℂ) * a (x + 1)‖ ^ 2 + ‖b x / (ρ : ℂ)‖ ^ 2) ≤ J0 - J1 := by
      rw [e0, e1, ← nd (b x), nm]
      nlinarith [mul_nonneg (sq_nonneg (1 - ρ ^ 2)) (sq_nonneg ‖a (x + 1)‖)]
    have J2p : 0 < J2 := hJ.trans_le i1
    have J1p : 0 < J1 := J2p.trans_le l2
    have l1' : J1 ≤ J0 := by
      have : 0 ≤ (1 - ρ ^ 2) * (‖(ρ : ℂ) * a (x + 1)‖ ^ 2 + ‖b x / (ρ : ℂ)‖ ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    refine ⟨by linarith, ?_⟩
    -- damping after the step
    obtain ⟨pn, dn⟩ := sumS_nonneg hT L (x + 1)
    obtain ⟨pn', dn'⟩ := sumS_nonneg hT (L + 1) x
    have ea : (ρ : ℂ) * (a (x + 2) / ρ) = a (x + 2) := by
      field_simp [show (ρ : ℂ) ≠ 0 by exact_mod_cast h0.ne']
    have eb : (ρ : ℂ) * b (x + 1) / ρ = b (x + 1) := by
      field_simp [show (ρ : ℂ) ≠ 0 by exact_mod_cast h0.ne']
    have d1 := damp pn dn h0 h1 (x := a (x + 2) / ρ) (z := ρ * b (x + 1))
      (by rw [ea, eb]; change 0 ≤ ‖a (x + 1 + 1)‖ ^ 2 - _; rw [← e2]; exact J2p.le)
    rw [ea, eb, fl, ← e1] at d1
    change (‖a (x + 1 + 1)‖ ^ 2 - _) ^ 2 * _ ≤ _ at d1
    rw [← e2] at d1
    have d2 := damp pn' dn' h0 h1 (x := a (x + 1)) (z := b x) (by rw [← e1]; exact J1p.le)
    rw [← e1, ← e0] at d2
    have e3 : mix (sumS T x (L + 1)) (vec (ρ * a (x + 1)) (b x / ρ)) =
        (‖(ρ : ℂ) * a (x + 1)‖ ^ 2 + ‖b x / (ρ : ℂ)‖ ^ 2) +
          mix (sumS T (x + 1) L) (vec (a (x + 2) / ρ) (ρ * b (x + 1))) := by
      rw [← mix_maps st, sumS, mix_comm, mix_add, mix_comm _ (act _ _)]
      congr 1
      simp [mix, vec, Frm.one]
    rw [e3] at d2
    set N := ‖(ρ : ℂ) * a (x + 1)‖ ^ 2 + ‖b x / (ρ : ℂ)‖ ^ 2
    set G := mix (sumS T (x + 1) L) (vec (a (x + 1 + 1)) (b (x + 1)))
    set H := mix (sumS T (x + 1) L) (vec (a (x + 2) / ρ) (ρ * b (x + 1)))
    set F := mix (sumS T x (L + 1)) (vec (a (x + 1)) (b x))
    have d1' : J2 ^ 2 * H ≤ J1 ^ 2 * G := d1
    have δ0 : 0 ≤ 1 - ρ ^ 2 := by linarith
    -- bound for H
    have hH : (1 - ρ ^ 2) * H * JL ^ 2 ≤ J1 ^ 2 * (J2 - JL) := by
      have q1 := mul_le_mul_of_nonneg_left d1' (mul_nonneg δ0 (sq_nonneg JL))
      have q2 := mul_le_mul_of_nonneg_left i2 (sq_nonneg J1)
      have : J2 ^ 2 * ((1 - ρ ^ 2) * H * JL ^ 2) ≤ J2 ^ 2 * (J1 ^ 2 * (J2 - JL)) := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have hN : (1 - ρ ^ 2) * N * JL ^ 2 ≤ J1 ^ 2 * (J0 - J1) := by
      have q1 : JL ^ 2 ≤ J1 ^ 2 := pow_le_pow_left₀ hJ.le (i1.trans l2) 2
      have q2 := mul_le_mul l1 q1 (sq_nonneg _) (by linarith)
      linarith
    have q3 := mul_le_mul_of_nonneg_left d2 (mul_nonneg δ0 (sq_nonneg JL))
    have q4 : (1 - ρ ^ 2) * (N + H) * JL ^ 2 ≤ J1 ^ 2 * (J0 - JL) := by
      have := mul_nonneg (sq_nonneg J1) (sub_nonneg.2 l2)
      linarith
    have q5 := mul_le_mul_of_nonneg_left q4 (sq_nonneg J0)
    have : J1 ^ 2 * ((1 - ρ ^ 2) * F * JL ^ 2) ≤ J1 ^ 2 * (J0 ^ 2 * (J0 - JL)) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)

/-- A nonnegative flux falls at least by the factor eight over a block whose form is large. -/
lemma block_contract {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (a b : ℕ → ℂ) (L : ℕ) (x : ℕ)
    (hs : ∀ i, x ≤ i → i < x + L → Maps (T (i + 1)) (ρ * a (i + 1)) (b i / ρ)
      (a (i + 2) / ρ) (ρ * b (i + 1)))
    (hx : 0 ≤ ‖a (x + 1)‖ ^ 2 - ‖b x‖ ^ 2)
    (hD : 64 ≤ (1 - ρ ^ 2) * D (sumS T x L)) :
    ‖a (x + L + 1)‖ ^ 2 - ‖b (x + L)‖ ^ 2 ≤ (‖a (x + 1)‖ ^ 2 - ‖b x‖ ^ 2) / 8 := by
  rcases le_or_gt (‖a (x + L + 1)‖ ^ 2 - ‖b (x + L)‖ ^ 2) 0 with h | h
  · linarith
  obtain ⟨l1, l2⟩ := block_loss hT h0 h1 a b L x hs h
  obtain ⟨pn, dn⟩ := sumS_nonneg hT L x
  have r2 : ρ ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  have g := mix_ge' pn dn (T := vec (a (x + 1)) (b x)) (by simp only [vec]; positivity)
    (by rw [vec_mix]; positivity)
  have e : D (vec (a (x + 1)) (b x)) = ‖a (x + 1)‖ ^ 2 - ‖b x‖ ^ 2 := by
    rw [D, vec_mix, Real.sqrt_sq hx]
  rw [e] at g
  set J0 := ‖a (x + 1)‖ ^ 2 - ‖b x‖ ^ 2
  set JL := ‖a (x + L + 1)‖ ^ 2 - ‖b (x + L)‖ ^ 2
  have J0p : 0 < J0 := h.trans_le l1
  have q1 := mul_le_mul_of_nonneg_left g (by linarith : 0 ≤ 1 - ρ ^ 2)
  have q2 := mul_le_mul_of_nonneg_right hD J0p.le
  have q3 := mul_le_mul_of_nonneg_right (q2.trans (by linarith : _ ≤
    (1 - ρ ^ 2) * mix (sumS T x L) (vec (a (x + 1)) (b x)))) (sq_nonneg JL)
  have q4 : J0 * (64 * JL ^ 2) ≤ J0 * J0 ^ 2 := by
    have := mul_nonneg (sq_nonneg J0) h.le
    linarith
  have q5 := le_of_mul_le_mul_left q4 J0p
  have : (8 * JL) ^ 2 ≤ J0 ^ 2 := by linarith
  have := le_of_sq_le_sq this J0p.le
  linarith

end

end

section
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset Filter Topology

/-- Transfer matrix at the site `y`. -/
noncomputable def TT (c s : ℝ) (y : ℕ) : Mob := if fibWord (y : ℤ) = 0 then T0 c s else T1 c s

lemma TT_det {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (y : ℕ) : (TT c s y).det = 1 := by
  unfold TT; split_ifs
  · exact T0_det h
  · exact T1_det h

/-- The matrices at the sites `1, …, fib (k + 4)` are repeated after the site `fib (k + 5)`. -/
lemma TT_shift (c s : ℝ) (k i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ Nat.fib (k + 4)) :
    TT c s (Nat.fib (k + 5) + i) = TT c s i := by
  unfold TT
  rw [show ((Nat.fib (k + 5) + i : ℕ) : ℤ) = (Nat.fib (k + 5) : ℤ) + (i : ℤ) by push_cast; ring,
    fibWord_shift k i (by exact_mod_cast h1) (by exact_mod_cast h2)]

lemma block_step (c s : ℝ) (j : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ Nat.fib (j + 1) → TT c s (Nat.fib (j + 2) + i) = TT c s i)
    (h1 : prodM (TT c s) 0 (Nat.fib (j + 1)) = MM c s j ∧
      sumS (TT c s) 0 (Nat.fib (j + 1)) = SS c s j)
    (h2 : prodM (TT c s) 0 (Nat.fib (j + 2)) = MM c s (j + 1) ∧
      sumS (TT c s) 0 (Nat.fib (j + 2)) = SS c s (j + 1)) :
    prodM (TT c s) 0 (Nat.fib (j + 3)) = MM c s (j + 2) ∧
      sumS (TT c s) 0 (Nat.fib (j + 3)) = SS c s (j + 2) := by
  obtain ⟨e1, e2⟩ := shift_eq (TT c s) (Nat.fib (j + 1)) (Nat.fib (j + 2)) 0
    (fun i hi hL => by rw [zero_add]; exact h i hi hL)
  rw [show Nat.fib (j + 3) = Nat.fib (j + 2) + Nat.fib (j + 1) by
    rw [show j + 3 = j + 1 + 2 by ring, Nat.fib_add_two, add_comm],
    prodM_append, sumS_append, zero_add, e1, e2, h1.1, h1.2, h2.1, h2.2]
  exact ⟨rfl, rfl⟩

/-- The products and sums over the first `fib (j + 2)` and `fib (j + 3)` sites are the
recursive block matrices and forms. -/
lemma block_eq (c s : ℝ) (j : ℕ) :
    (prodM (TT c s) 0 (Nat.fib (j + 2)) = MM c s (j + 1) ∧
      sumS (TT c s) 0 (Nat.fib (j + 2)) = SS c s (j + 1)) ∧
    (prodM (TT c s) 0 (Nat.fib (j + 3)) = MM c s (j + 2) ∧
      sumS (TT c s) 0 (Nat.fib (j + 3)) = SS c s (j + 2)) := by
  obtain ⟨-, w1, w2, w3, w4, w5⟩ := fibWord_values
  have t1 : TT c s 1 = T1 c s := by simp [TT, w1]
  have t2 : TT c s 2 = T0 c s := by simp [TT, w2]
  have t3 : TT c s 3 = T1 c s := by simp [TT, w3]
  have t4 : TT c s 4 = T1 c s := by simp [TT, w4]
  have t5 : TT c s 5 = T0 c s := by simp [TT, w5]
  induction j with
  | zero =>
    have f2 : Nat.fib 2 = 1 := rfl
    have f3 : Nat.fib 3 = 2 := rfl
    simp only [zero_add, f2, f3]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp [prodM, t1, MM, one_mul']
    · simp [sumS, act_zero, add_zero', SS]
    · simp [prodM, t1, t2, MM, one_mul']
    · simp [sumS, t1, act_zero, add_zero', SS, MM]
  | succ j ih =>
    refine ⟨ih.2, block_step c s (j + 1) (fun i hi hL => ?_) ih.1 ih.2⟩
    match j, hL with
    | 0, hL =>
      have : i = 1 := le_antisymm hL hi
      subst this
      exact t3.trans t1.symm
    | 1, hL =>
      have hL' : i ≤ 2 := hL
      interval_cases i
      · exact t4.trans t1.symm
      · exact t5.trans t2.symm
    | j + 2, hL => exact TT_shift c s j i hi hL

section
variable {c s ρ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (h0 : 0 < ρ) (h1 : ρ < 1) (a b : ℕ → ℂ)
  (ha : ∀ i : ℕ, a (i + 2) = (ρ : ℂ) ^ 2 * ⟨c, s⟩ *
    (coinU (i + 1 : ℕ) * a (i + 1) + coinV (i + 1 : ℕ) * b (i + 1)))
  (hb : ∀ i : ℕ, b i = (ρ : ℂ) ^ 2 * ⟨c, s⟩ *
    (-coinV (i + 1 : ℕ) * a (i + 1) + coinU (i + 1 : ℕ) * b (i + 1)))
include hcs h0 ha hb

omit hcs ha hb in
lemma maps_aux (hcs : c ^ 2 + s ^ 2 = 1) {M : Mob} {u v : ℝ} {x x' z z' : ℂ} (hu : u ≠ 0)
    (huv : u ^ 2 + v ^ 2 = 1) (hM : M = ⟨c / u, s / u, v / u, 0⟩)
    (hx : x' = (ρ : ℂ) ^ 2 * ⟨c, s⟩ * (u * x + v * z'))
    (hz : z = (ρ : ℂ) ^ 2 * ⟨c, s⟩ * (-v * x + u * z')) :
    Maps M (ρ * x) (z / ρ) (x' / ρ) (ρ * z') := by
  have r : (ρ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have u' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have w : (⟨c, s⟩ : ℂ) * ⟨c, -s⟩ = 1 := by
    apply Complex.ext <;> simp <;> nlinarith
  have uv : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 = 1 := by exact_mod_cast huv
  have m1 : (⟨c / u, s / u⟩ : ℂ) = ⟨c, s⟩ / u := by
    apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
  have m2 : (⟨v / u, 0⟩ : ℂ) = v / u := by
    apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
  have m3 : (⟨c / u, -(s / u)⟩ : ℂ) = ⟨c, -s⟩ / u := by
    apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im, neg_div]
  subst hM
  unfold Maps
  simp only [neg_zero, m1, m2, m3]
  rw [hx, hz]
  generalize (⟨c, s⟩ : ℂ) = ω at *
  generalize (⟨c, -s⟩ : ℂ) = ω' at *
  constructor
  · field_simp
    linear_combination (ω * x) * uv
  · field_simp
    linear_combination (v * x - u * z') * w

lemma maps_site (i : ℕ) : Maps (TT c s (i + 1)) (ρ * a (i + 1)) (b i / ρ)
    (a (i + 2) / ρ) (ρ * b (i + 1)) := by
  have h2 := ha i
  have h3 := hb i
  rcases coin_cases ((i + 1 : ℕ) : ℤ) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · rw [e1, e2] at h2 h3
    refine maps_aux h0 hcs (u := 3 / 5) (v := 4 / 5) (by norm_num) (by norm_num) ?_
      (by rw [h2]; push_cast; ring) (by rw [h3]; push_cast; ring)
    rw [TT, if_pos e3, T0, Mob.mk.injEq]
    refine ⟨by ring, by ring, by norm_num, rfl⟩
  · rw [e1, e2] at h2 h3
    refine maps_aux h0 hcs (u := 12 / 13) (v := 5 / 13) (by norm_num) (by norm_num) ?_
      (by rw [h2]; push_cast; ring) (by rw [h3]; push_cast; ring)
    rw [TT, if_neg (by rw [e3]; norm_num), T1, Mob.mk.injEq]
    refine ⟨by ring, by ring, by norm_num, rfl⟩

omit h0 in
lemma flux_loss (i : ℕ) : (‖a (i + 1)‖ ^ 2 - ‖b i‖ ^ 2) - (‖a (i + 2)‖ ^ 2 - ‖b (i + 1)‖ ^ 2) =
    (1 - ρ ^ 4) * (‖a (i + 1)‖ ^ 2 + ‖b (i + 1)‖ ^ 2) := by
  have hw : ‖(⟨c, s⟩ : ℂ)‖ ^ 2 = 1 := by rw [nsq]; exact hcs
  have hn := coin_norm ((i + 1 : ℕ) : ℤ) (a (i + 1)) (b (i + 1))
  simp only [Complex.normSq_eq_norm_sq] at hn
  have hr : ‖(ρ : ℂ) ^ 2‖ ^ 2 = ρ ^ 4 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  have e1 : ‖a (i + 2)‖ ^ 2 = ρ ^ 4 *
      ‖coinU (i + 1 : ℕ) * a (i + 1) + coinV (i + 1 : ℕ) * b (i + 1)‖ ^ 2 := by
    rw [ha i, norm_mul, norm_mul, mul_pow, mul_pow, hw, hr, mul_one]
  have e2 : ‖b i‖ ^ 2 = ρ ^ 4 *
      ‖-coinV (i + 1 : ℕ) * a (i + 1) + coinU (i + 1 : ℕ) * b (i + 1)‖ ^ 2 := by
    rw [hb i, norm_mul, norm_mul, mul_pow, mul_pow, hw, hr, mul_one]
  rw [e1, e2]
  linear_combination (-ρ ^ 4) * hn

include h1 in
/-- Weighted bound on a half-line for a damped stationary solution. -/
theorem half_bound (hdec : Tendsto (fun i => ‖b i‖ ^ 2) atTop (𝓝 0)) (n : ℕ) (hn : 1 ≤ n)
    (hD : 64 ≤ (1 - ρ ^ 2) * (BB ^ n / 3)) (Y Z : ℕ) :
    (1 - ρ ^ 4) * ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 * (‖a (i + 1)‖ ^ 2 + ‖b (i + 1)‖ ^ 2) ≤
      9 * (Nat.fib (4 * n + 3) : ℝ) ^ 2 *
        ((1 - ρ ^ 4) * ∑ i ∈ range Z, (‖a (i + 1)‖ ^ 2 + ‖b (i + 1)‖ ^ 2) + ‖a (Z + 1)‖ ^ 2) := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → ℝ, ∀ i, J i = ‖a (i + 1)‖ ^ 2 - ‖b i‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have fl (i : ℕ) : J i - J (i + 1) = (1 - ρ ^ 4) * (‖a (i + 1)‖ ^ 2 + ‖b (i + 1)‖ ^ 2) := by
    rw [hJ, hJ]; exact flux_loss hcs a b ha hb i
  have κ : 0 ≤ 1 - ρ ^ 4 := by linarith [pow_le_one₀ (n := 4) h0.le h1.le]
  have an : Antitone J := antitone_nat_of_succ_le fun i => by
    have := mul_nonneg κ (by positivity : 0 ≤ ‖a (i + 1)‖ ^ 2 + ‖b (i + 1)‖ ^ 2)
    linarith [fl i]
  have J0 (i : ℕ) : 0 ≤ J i := by
    have h : Tendsto (fun k => -‖b k‖ ^ 2) atTop (𝓝 0) := by simpa using hdec.neg
    refine le_of_tendsto h ?_
    filter_upwards [eventually_ge_atTop i] with k hk
    refine le_trans ?_ (an hk)
    rw [hJ]; linarith [sq_nonneg ‖a (k + 1)‖]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- positions of the blocks
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ i, N i = Nat.fib (4 * (m + 1) + 3 + i) := ⟨_, fun _ => rfl⟩
  have Nmono (i : ℕ) : N i ≤ N (i + 1) := by rw [hN, hN]; exact Nat.fib_mono (by omega)
  have con (i : ℕ) : J (N (i + 1)) ≤ J (N i) / 8 := by
    have hN' : N i = Nat.fib (4 * m + 2 + i + 5) := by rw [hN]; congr 1; ring
    have f1 : Nat.fib (4 * (m + 1) + 2) ≤ Nat.fib (4 * m + 2 + i + 4) :=
      Nat.fib_mono (by omega)
    have f2 : N i + Nat.fib (4 * (m + 1) + 2) ≤ N (i + 1) := by
      have : N (i + 1) = Nat.fib (4 * m + 2 + i + 4) + Nat.fib (4 * m + 2 + i + 5) := by
        rw [hN, show 4 * (m + 1) + 3 + (i + 1) = 4 * m + 2 + i + 4 + 2 by ring, Nat.fib_add_two]
      omega
    refine (an f2).trans ?_
    have e : sumS (TT c s) (N i) (Nat.fib (4 * (m + 1) + 2)) = SS c s (4 * (m + 1) + 1) := by
      rw [← (block_eq c s (4 * (m + 1))).1.2]
      refine (shift_eq (TT c s) _ _ 0 fun k hk hL => ?_).2
      rw [zero_add, hN']
      exact TT_shift c s _ k hk (hL.trans f1)
    have := block_contract (TT_det hcs) h0 h1.le a b (Nat.fib (4 * (m + 1) + 2)) (N i)
      (fun k _ _ => maps_site hcs h0 a b ha hb k) (by rw [← hJ]; exact J0 _) (by
        rw [e]
        exact hD.trans (mul_le_mul_of_nonneg_left (D_lower hcs (m + 1))
          (by linarith [pow_le_one₀ (n := 2) h0.le h1.le])))
    rw [hJ, hJ]; exact this
  have con' (i : ℕ) : J (N i) ≤ J 0 / 8 ^ i := by
    induction i with
    | zero => simpa using an (Nat.zero_le _)
    | succ i ih => refine (con i).trans ?_; rw [pow_succ, ← div_div]; linarith
  have Nd (i : ℕ) : (N i : ℝ) ≤ 2 ^ i * N 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have : N (i + 1) ≤ 2 * N i := by
        rw [hN, hN, show 4 * (m + 1) + 3 + (i + 1) = 4 * (m + 1) + 2 + i + 2 by ring,
          Nat.fib_add_two, show 4 * (m + 1) + 3 + i = 4 * (m + 1) + 2 + i + 1 by ring]
        have := Nat.fib_mono (show 4 * (m + 1) + 2 + i ≤ 4 * (m + 1) + 2 + i + 1 by omega)
        omega
      have : (N (i + 1) : ℝ) ≤ 2 * N i := by exact_mod_cast this
      rw [pow_succ]; linarith
  have piece (P Q : ℕ) (hPQ : P ≤ Q) : ∑ i ∈ Ico P Q, ((i : ℝ) + 1) ^ 2 * (J i - J (i + 1)) ≤
      (Q : ℝ) ^ 2 * J P := by
    calc _ ≤ ∑ i ∈ Ico P Q, (Q : ℝ) ^ 2 * (J i - J (i + 1)) := by
          refine sum_le_sum fun i hi => ?_
          have h2 : (i : ℝ) + 1 ≤ Q := by exact_mod_cast (mem_Ico.1 hi).2
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 2)
            (sub_nonneg.2 (an (Nat.le_succ i)))
      _ = (Q : ℝ) ^ 2 * (J P - J Q) := by
          rw [← mul_sum]; congr 1
          have := sum_Ico_sub J hPQ
          have e : ∑ i ∈ Ico P Q, (J i - J (i + 1)) = -∑ i ∈ Ico P Q, (J (i + 1) - J i) := by
            rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
          rw [e, this]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [J0 Q]) (by positivity)
  have main (i : ℕ) : ∑ k ∈ range (N i), ((k : ℝ) + 1) ^ 2 * (J k - J (k + 1)) ≤
      (9 - 8 / 2 ^ i) * ((N 0 : ℝ) ^ 2 * J 0) := by
    induction i with
    | zero =>
      have := piece 0 (N 0) (Nat.zero_le _)
      rw [← range_eq_Ico] at this
      norm_num; exact this
    | succ i ih =>
      rw [← sum_range_add_sum_Ico _ (Nmono i)]
      have h2 := piece _ _ (Nmono i)
      have h3 : (N (i + 1) : ℝ) ^ 2 * J (N i) ≤ (2 ^ (i + 1) * N 0) ^ 2 * (J 0 / 8 ^ i) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nd _) 2) (con' i) (J0 _) (by positivity)
      have h4 : (2 ^ (i + 1) * (N 0 : ℝ)) ^ 2 * (J 0 / 8 ^ i) =
          4 / 2 ^ i * ((N 0 : ℝ) ^ 2 * J 0) := by
        rw [show (8 : ℝ) ^ i = 2 ^ i * 2 ^ i * 2 ^ i by rw [← mul_pow, ← mul_pow]; norm_num]
        field_simp; ring
      have h5 : (8 : ℝ) / 2 ^ (i + 1) = 4 / 2 ^ i := by rw [pow_succ]; field_simp; ring
      have h6 : (8 : ℝ) / 2 ^ i = 4 / 2 ^ i + 4 / 2 ^ i := by ring
      rw [h5]; rw [h6] at ih; linarith
  have big : ∃ i, Y ≤ N i := by
    refine ⟨Y + 5, ?_⟩
    rw [hN]
    exact (Nat.le_fib_self (by omega : 5 ≤ Y + 5)).trans (Nat.fib_mono (by omega)) |>.trans' (by omega)
  obtain ⟨i, hi⟩ := big
  have e1 : (1 - ρ ^ 4) * ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 * (‖a (i + 1)‖ ^ 2 + ‖b (i + 1)‖ ^ 2) =
      ∑ k ∈ range Y, ((k : ℝ) + 1) ^ 2 * (J k - J (k + 1)) := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [fl]; ring
  have e2 : (1 - ρ ^ 4) * ∑ i ∈ range Z, (‖a (i + 1)‖ ^ 2 + ‖b (i + 1)‖ ^ 2) = J 0 - J Z := by
    rw [mul_sum, ← sum_range_sub' J]; exact sum_congr rfl fun k _ => (fl k).symm
  have e3 : J Z ≤ ‖a (Z + 1)‖ ^ 2 := by rw [hJ]; linarith [sq_nonneg ‖b Z‖]
  have e4 : N 0 = Nat.fib (4 * (m + 1) + 3) := by rw [hN, add_zero]
  rw [e1, e2, ← e4]
  calc _ ≤ ∑ k ∈ range (N i), ((k : ℝ) + 1) ^ 2 * (J k - J (k + 1)) :=
        sum_le_sum_of_subset_of_nonneg (range_mono hi) fun k _ _ =>
          mul_nonneg (by positivity) (sub_nonneg.2 (an (Nat.le_succ k)))
    _ ≤ _ := main i
    _ ≤ 9 * ((N 0 : ℝ) ^ 2 * J 0) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (mul_nonneg (by positivity) (J0 0))
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (show J 0 ≤ J 0 - J Z + ‖a (Z + 1)‖ ^ 2 by linarith)
          (by positivity : 0 ≤ 9 * (N 0 : ℝ) ^ 2)
        linarith

end

/-- Reflection symmetry of the word away from the origin. -/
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

lemma om_sq (θ : AddCircle (1 : ℝ)) : (om θ).re ^ 2 + (om θ).im ^ 2 = 1 := by
  rw [← nsq, om_norm, one_pow]

section
variable {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)

/-- Damped spectral parameter. -/
noncomputable def zz (ρ : ℝ) (θ : AddCircle (1 : ℝ)) : ℂ := (ρ : ℂ) ^ 2 * om θ

include h0 h1

lemma zz_norm (θ : AddCircle (1 : ℝ)) : ‖zz ρ θ‖ < 1 := by
  rw [zz, norm_mul, om_norm, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le]
  exact pow_lt_one₀ h0.le h1 two_ne_zero

/-- Pointwise bound on the right half-line. -/
lemma right_half (θ : AddCircle (1 : ℝ)) (n : ℕ) (hn : 1 ≤ n)
    (hD : 64 ≤ (1 - ρ ^ 2) * (BB ^ n / 3)) (Y Z : ℕ) :
    (1 - ρ ^ 4) * ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 *
        (‖gP (zz ρ θ) ((i : ℤ) + 1)‖ ^ 2 + ‖gM (zz ρ θ) ((i : ℤ) + 1)‖ ^ 2) ≤
      9 * (Nat.fib (4 * n + 3) : ℝ) ^ 2 * ((1 - ρ ^ 4) * ∑ i ∈ range Z,
        (‖gP (zz ρ θ) ((i : ℤ) + 1)‖ ^ 2 + ‖gM (zz ρ θ) ((i : ℤ) + 1)‖ ^ 2) +
          ‖gP (zz ρ θ) ((Z : ℤ) + 1)‖ ^ 2) := by
  have hz := zz_norm h0 h1 θ
  have h := half_bound (om_sq θ) h0 h1 (fun i => gP (zz ρ θ) (i : ℤ)) (fun i => gM (zz ρ θ) (i : ℤ))
    (fun i => by
      have := gP_step hz ((i : ℤ) + 2) (by omega)
      rw [show (i : ℤ) + 2 - 1 = i + 1 by ring] at this
      push_cast
      exact this)
    (fun i => by have := gM_step hz (i : ℤ); push_cast; exact this)
    (by
      have t : Tendsto (fun i : ℕ => (‖zz ρ θ‖ ^ i * (1 - ‖zz ρ θ‖)⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hz).mul_const
          (1 - ‖zz ρ θ‖)⁻¹).pow 2
      refine squeeze_zero (fun _ => by positivity) (fun i => ?_) t
      have := (gen_decay hz (i : ℤ)).2
      rw [Int.natAbs_natCast] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2) n hn hD Y Z
  push_cast at h
  exact h

/-- Pointwise bound on the left half-line. -/
lemma left_half (θ : AddCircle (1 : ℝ)) (n : ℕ) (hn : 1 ≤ n)
    (hD : 64 ≤ (1 - ρ ^ 2) * (BB ^ n / 3)) (Y Z : ℕ) :
    (1 - ρ ^ 4) * ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 *
        (‖gM (zz ρ θ) (-1 - ((i : ℤ) + 1))‖ ^ 2 + ‖gP (zz ρ θ) (-1 - ((i : ℤ) + 1))‖ ^ 2) ≤
      9 * (Nat.fib (4 * n + 3) : ℝ) ^ 2 * ((1 - ρ ^ 4) * ∑ i ∈ range Z,
        (‖gM (zz ρ θ) (-1 - ((i : ℤ) + 1))‖ ^ 2 + ‖gP (zz ρ θ) (-1 - ((i : ℤ) + 1))‖ ^ 2) +
          ‖gM (zz ρ θ) (-1 - ((Z : ℤ) + 1))‖ ^ 2) := by
  have hz := zz_norm h0 h1 θ
  have h := half_bound (om_sq θ) h0 h1 (fun i => gM (zz ρ θ) (-1 - (i : ℤ)))
    (fun i => -gP (zz ρ θ) (-1 - (i : ℤ)))
    (fun i => by
      have := gM_step hz (-1 - ((i : ℤ) + 2))
      obtain ⟨c1, c2⟩ := coin_neg ((i : ℤ) + 1) (by omega)
      rw [show -1 - ((i : ℤ) + 2) + 1 = -1 - ((i : ℤ) + 1) by ring, c1, c2] at this
      push_cast
      rw [this, zz, om]; ring)
    (fun i => by
      have := gP_step hz (-1 - (i : ℤ)) (by omega)
      obtain ⟨c1, c2⟩ := coin_neg ((i : ℤ) + 1) (by omega)
      rw [show -1 - (i : ℤ) - 1 = -1 - ((i : ℤ) + 1) by ring, c1, c2] at this
      push_cast
      rw [this, zz, om]; ring)
    (by
      have t : Tendsto (fun i : ℕ => (‖zz ρ θ‖ ^ i * (1 - ‖zz ρ θ‖)⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hz).mul_const
          (1 - ‖zz ρ θ‖)⁻¹).pow 2
      refine squeeze_zero (fun _ => by positivity) (fun i => ?_) t
      have := (gen_decay hz (-1 - (i : ℤ))).1
      rw [norm_neg]
      refine pow_le_pow_left₀ (norm_nonneg _) (this.trans ?_) 2
      refine mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (norm_nonneg _) hz.le (by omega)) (inv_nonneg.2 (by linarith)))
    n hn hD Y Z
  simp only [norm_neg] at h
  push_cast at h
  exact h

/-- The circle averages of the two generating functions at a site add up to the damped time
sum of the position probability. -/
lemma avg (x : ℤ) :
    Integrable (fun θ => ‖gP (zz ρ θ) x‖ ^ 2) haarAddCircle ∧
    Integrable (fun θ => ‖gM (zz ρ θ) x‖ ^ 2) haarAddCircle ∧
    HasSum (fun t : ℕ => (ρ ^ 4) ^ t * probAt t x)
      ((∫ θ, ‖gP (zz ρ θ) x‖ ^ 2 ∂haarAddCircle) + ∫ θ, ‖gM (zz ρ θ) x‖ ^ 2 ∂haarAddCircle) := by
  have r2 : ρ ^ 2 < 1 := pow_lt_one₀ h0.le h1 two_ne_zero
  have gen (a : ℕ → ℂ) (ha : ∀ t, ‖a t‖ ≤ 1) :
      ∃ c : ℕ → ℂ, (∀ t, ‖c t‖ ^ 2 = (ρ ^ 4) ^ t * ‖a t‖ ^ 2) ∧ (Summable fun t => ‖c t‖) ∧
        ∀ θ, serC c θ = ∑' t, zz ρ θ ^ t * a t := by
    have nc (t : ℕ) : ‖((ρ : ℂ) ^ 2) ^ t * a t‖ = (ρ ^ 2) ^ t * ‖a t‖ := by
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le]
    have sm : Summable fun t => ‖((ρ : ℂ) ^ 2) ^ t * a t‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_)
        (summable_geometric_of_lt_one (by positivity) r2)
      rw [nc]; exact mul_le_of_le_one_right (by positivity) (ha t)
    refine ⟨fun t => ((ρ : ℂ) ^ 2) ^ t * a t, fun t => ?_, sm, fun θ => ?_⟩
    · rw [nc, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    · rw [ser_apply sm]
      refine tsum_congr fun t => ?_
      rw [zz, om, mul_pow]; ring
  obtain ⟨c, c1, c2, c3⟩ := gen _ fun t => (state_norm_le t x).1
  obtain ⟨d, d1, d2, d3⟩ := gen _ fun t => (state_norm_le t x).2
  have e1 : (fun θ => ‖gP (zz ρ θ) x‖ ^ 2) = fun θ => ‖serC c θ‖ ^ 2 := by
    funext θ; rw [c3]; rfl
  have e2 : (fun θ => ‖gM (zz ρ θ) x‖ ^ 2) = fun θ => ‖serC d θ‖ ^ 2 := by
    funext θ; rw [d3]; rfl
  rw [e1, e2]
  refine ⟨ser_integrable c, ser_integrable d, ?_⟩
  convert (parseval c2).add (parseval d2) using 1
  funext t
  rw [c1, d1, probAt, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]; ring

/-- Damped time sum of the position probability. -/
noncomputable def AA (ρ : ℝ) (x : ℤ) : ℝ := ∑' t : ℕ, (ρ ^ 4) ^ t * probAt t x

lemma AA_nonneg (x : ℤ) : 0 ≤ AA ρ x :=
  tsum_nonneg fun t => mul_nonneg (by positivity) (probAt_nonneg t x)

/-- The damped sums over any finite set of sites are at most `1 / (1 - ρ^4)`. -/
lemma AA_sum (W : Finset ℤ) : (1 - ρ ^ 4) * ∑ x ∈ W, AA ρ x ≤ 1 := by
  have r4 : ρ ^ 4 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hs : HasSum (fun t : ℕ => ∑ x ∈ W, (ρ ^ 4) ^ t * probAt t x) (∑ x ∈ W, AA ρ x) :=
    hasSum_sum fun x _ => (avg h0 h1 x).2.2.summable.hasSum
  have hg := hasSum_geometric_of_lt_one (r := ρ ^ 4) (by positivity) r4
  have := hasSum_le (fun t => ?_) hs hg
  · have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 - ρ ^ 4)
    rwa [mul_inv_cancel₀ (by linarith)] at this
  · rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity)
      (sum_le_hasSum W (fun x _ => probAt_nonneg t x) (probAt_hasSum t))

/-- Integration of a pointwise half-line bound. -/
lemma integrate_half (p : ℕ → ℤ) (hp : Function.Injective p) (f g : ℤ → AddCircle (1 : ℝ) → ℝ)
    (hf : ∀ x, Integrable (f x) haarAddCircle) (hg : ∀ x, Integrable (g x) haarAddCircle)
    (hf0 : ∀ x θ, 0 ≤ f x θ) (hg0 : ∀ x θ, 0 ≤ g x θ)
    (hA : ∀ x, (∫ θ, f x θ ∂haarAddCircle) + ∫ θ, g x θ ∂haarAddCircle = AA ρ x)
    {C : ℝ} (hC : 0 ≤ C) (Y : ℕ)
    (h : ∀ θ, ∀ Z : ℕ, (1 - ρ ^ 4) * ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 *
        (f (p i) θ + g (p i) θ) ≤
      C * ((1 - ρ ^ 4) * ∑ i ∈ range Z, (f (p i) θ + g (p i) θ) + f (p Z) θ)) :
    (1 - ρ ^ 4) * ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 * AA ρ (p i) ≤ 2 * C := by
  have r4 : ρ ^ 4 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have part (Z : ℕ) : (1 - ρ ^ 4) * ∑ i ∈ range Z, AA ρ (p i) ≤ 1 := by
    have := AA_sum h0 h1 ((range Z).map ⟨p, hp⟩)
    rwa [sum_map] at this
  have sm : Summable fun i => AA ρ (p i) := by
    refine summable_of_sum_range_le (c := 1 / (1 - ρ ^ 4)) (fun i => AA_nonneg h0 h1 _) fun Z => ?_
    rw [le_div_iff₀ (by linarith), mul_comm]; exact part Z
  obtain ⟨Z, hZ⟩ := (sm.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)).exists
  have ifg (x : ℤ) : Integrable (fun θ => f x θ + g x θ) haarAddCircle := (hf x).add (hg x)
  have eA (x : ℤ) : ∫ θ, (f x θ + g x θ) ∂haarAddCircle = AA ρ x := by
    rw [integral_add (hf x) (hg x), hA]
  have m := integral_mono (μ := haarAddCircle (T := (1 : ℝ)))
    ((integrable_finsetSum (range Y) fun i _ => (ifg (p i)).const_mul (((i : ℝ) + 1) ^ 2)).const_mul
      (1 - ρ ^ 4))
    (((integrable_finsetSum (range Z) fun i _ => ifg (p i)).const_mul (1 - ρ ^ 4)).add
      (hf (p Z)) |>.const_mul C) (fun θ => h θ Z)
  simp only [Pi.add_apply] at m
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ => (ifg (p i)).const_mul (((i : ℝ) + 1) ^ 2),
    integral_add ((integrable_finsetSum (range Z) fun i _ => ifg (p i)).const_mul (1 - ρ ^ 4))
      (hf (p Z)), integral_const_mul, integral_finsetSum _ fun i _ => ifg (p i)] at m
  simp only [integral_const_mul, eA] at m
  have b : ∫ θ, f (p Z) θ ∂haarAddCircle ≤ 1 := by
    have : 0 ≤ ∫ θ, g (p Z) θ ∂haarAddCircle := integral_nonneg (hg0 _)
    linarith [hA (p Z)]
  refine m.trans ?_
  have := mul_le_mul_of_nonneg_left (add_le_add (part Z) b) hC
  linarith

/-- Damped second moment on a finite window. -/
lemma damped_moment (n : ℕ) (hn : 1 ≤ n) (hD : 64 ≤ (1 - ρ ^ 2) * (BB ^ n / 3)) (Y : ℕ) :
    (1 - ρ ^ 4) * (∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 * AA ρ ((i : ℤ) + 1) +
      (AA ρ (-1) + ∑ i ∈ range Y, ((i : ℝ) + 2) ^ 2 * AA ρ (-1 - ((i : ℤ) + 1)))) ≤
        91 * (Nat.fib (4 * n + 3) : ℝ) ^ 2 := by
  have r4 : ρ ^ 4 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have N1 : (1 : ℝ) ≤ (Nat.fib (4 * n + 3) : ℝ) ^ 2 := by
    have : 0 < Nat.fib (4 * n + 3) := Nat.fib_pos.2 (by omega)
    exact one_le_pow₀ (by exact_mod_cast this)
  have a := integrate_half h0 h1 (fun i => (i : ℤ) + 1) (fun i j h => by simpa using h)
    (fun x θ => ‖gP (zz ρ θ) x‖ ^ 2) (fun x θ => ‖gM (zz ρ θ) x‖ ^ 2)
    (fun x => (avg h0 h1 x).1) (fun x => (avg h0 h1 x).2.1) (fun _ _ => by positivity)
    (fun _ _ => by positivity) (fun x => (avg h0 h1 x).2.2.tsum_eq.symm)
    (C := 9 * (Nat.fib (4 * n + 3) : ℝ) ^ 2) (by positivity) Y
    (fun θ Z => right_half h0 h1 θ n hn hD Y Z)
  have b := integrate_half h0 h1 (fun i => -1 - ((i : ℤ) + 1)) (fun i j h => by simpa using h)
    (fun x θ => ‖gM (zz ρ θ) x‖ ^ 2) (fun x θ => ‖gP (zz ρ θ) x‖ ^ 2)
    (fun x => (avg h0 h1 x).2.1) (fun x => (avg h0 h1 x).1) (fun _ _ => by positivity)
    (fun _ _ => by positivity)
    (fun x => by rw [add_comm]; exact (avg h0 h1 x).2.2.tsum_eq.symm)
    (C := 9 * (Nat.fib (4 * n + 3) : ℝ) ^ 2) (by positivity) Y
    (fun θ Z => left_half h0 h1 θ n hn hD Y Z)
  have c := AA_sum h0 h1 {-1}
  rw [sum_singleton] at c
  have d : ∑ i ∈ range Y, ((i : ℝ) + 2) ^ 2 * AA ρ (-1 - ((i : ℤ) + 1)) ≤
      4 * ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 * AA ρ (-1 - ((i : ℤ) + 1)) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (AA_nonneg h0 h1 _)
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  have d' := mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ 1 - ρ ^ 4)
  linarith

end

/-- The second moment as a finite sum over the two half-lines. -/
lemma second_moment_eq (t Y : ℕ) (h : t ≤ Y) : ∑' x : ℤ, ((x : ℝ) ^ 2) * probAt t x =
    ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 * probAt t ((i : ℤ) + 1) +
      (probAt t (-1) + ∑ i ∈ range Y, ((i : ℝ) + 2) ^ 2 * probAt t (-1 - ((i : ℤ) + 1))) := by
  have p : HasSum (fun i : ℕ => (((i : ℤ) : ℝ) ^ 2) * probAt t (i : ℤ))
      (∑ i ∈ range (Y + 1), (((i : ℤ) : ℝ) ^ 2) * probAt t (i : ℤ)) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by
      rw [probAt_support t, mul_zero]
      rw [mem_range] at hi
      rw [Nat.abs_cast]; exact_mod_cast (by omega : t < i)
  have q : HasSum (fun i : ℕ => (((-((i : ℤ) + 1) : ℤ) : ℝ) ^ 2) * probAt t (-((i : ℤ) + 1)))
      (∑ i ∈ range (Y + 1), (((-((i : ℤ) + 1) : ℤ) : ℝ) ^ 2) * probAt t (-((i : ℤ) + 1))) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by
      rw [probAt_support t, mul_zero]
      rw [mem_range] at hi
      rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : t < i + 1)
  rw [(HasSum.of_nat_of_neg_add_one (f := fun x : ℤ => ((x : ℝ) ^ 2) * probAt t x) p q).tsum_eq,
    sum_range_succ', sum_range_succ' _ Y]
  congr 1
  · push_cast; simp
  · rw [add_comm]
    congr 1
    · norm_num
    · refine sum_congr rfl fun i _ => ?_
      rw [show -(((i + 1 : ℕ) : ℤ) + 1) = -1 - ((i : ℤ) + 1) by push_cast; ring]
      push_cast; ring

/-- Upper bound for the averaged second moment. -/
theorem moment_upper (n T : ℕ) (hn : 1 ≤ n) (hT : 1 ≤ T) (h : 1536 * (T : ℝ) ≤ BB ^ n) :
    moment2 T ≤ 1456 * (Nat.fib (4 * n + 3) : ℝ) ^ 2 := by
  have T1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / (8 * T) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have eT : 8 * T * e = 1 := by rw [he]; field_simp
  have e1 : e ≤ 1 / 8 := by nlinarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 - e := ⟨_, rfl⟩
  have h0 : 0 < ρ := by linarith
  have h1 : ρ < 1 := by linarith
  have k2 : e ≤ 1 - ρ ^ 2 := by rw [hρ]; nlinarith
  have k4 : e ≤ 1 - ρ ^ 4 := by
    have : ρ ^ 4 ≤ ρ ^ 2 := pow_le_pow_of_le_one h0.le h1.le (by norm_num)
    linarith
  have half : 1 / 2 ≤ (ρ ^ 4) ^ T := by
    rw [← pow_mul]
    have := one_add_mul_le_pow (a := -e) (by linarith) (4 * T)
    rw [← sub_eq_add_neg, ← hρ] at this
    push_cast at this
    linarith
  have hD : 64 ≤ (1 - ρ ^ 2) * (BB ^ n / 3) := by
    have := mul_le_mul k2 (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 3))
      (by positivity) (by linarith)
    linarith
  have dm := damped_moment h0 h1 n hn hD T
  have sA (x : ℤ) : ∑ t ∈ Icc 1 T, (ρ ^ 4) ^ t * probAt t x ≤ AA ρ x :=
    (avg h0 h1 x).2.2.summable.sum_le_tsum _
      fun t _ => mul_nonneg (by positivity) (probAt_nonneg t x)
  have key : (ρ ^ 4) ^ T * ∑ t ∈ Icc 1 T, ∑' x : ℤ, ((x : ℝ) ^ 2) * probAt t x ≤
      ∑ i ∈ range T, ((i : ℝ) + 1) ^ 2 * AA ρ ((i : ℤ) + 1) +
      (AA ρ (-1) + ∑ i ∈ range T, ((i : ℝ) + 2) ^ 2 * AA ρ (-1 - ((i : ℤ) + 1))) := by
    calc _ ≤ ∑ t ∈ Icc 1 T, (ρ ^ 4) ^ t * ∑' x : ℤ, ((x : ℝ) ^ 2) * probAt t x := by
          rw [mul_sum]
          refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_
            (tsum_nonneg fun x => mul_nonneg (sq_nonneg _) (probAt_nonneg t x))
          exact pow_le_pow_of_le_one (by positivity) (by linarith) (mem_Icc.1 ht).2
      _ = ∑ i ∈ range T, ((i : ℝ) + 1) ^ 2 * (∑ t ∈ Icc 1 T, (ρ ^ 4) ^ t * probAt t ((i : ℤ) + 1)) +
          (∑ t ∈ Icc 1 T, (ρ ^ 4) ^ t * probAt t (-1) + ∑ i ∈ range T, ((i : ℝ) + 2) ^ 2 *
            (∑ t ∈ Icc 1 T, (ρ ^ 4) ^ t * probAt t (-1 - ((i : ℤ) + 1)))) := by
          rw [sum_congr rfl fun t ht => by
            rw [second_moment_eq t T (mem_Icc.1 ht).2, mul_add, mul_add]]
          rw [sum_add_distrib, sum_add_distrib]
          congr 1
          · simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          · congr 1
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ _ := add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sA _) (sq_nonneg _))
          (add_le_add (sA _) (sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (sA _) (sq_nonneg _)))
  set R := ∑ i ∈ range T, ((i : ℝ) + 1) ^ 2 * AA ρ ((i : ℤ) + 1) +
      (AA ρ (-1) + ∑ i ∈ range T, ((i : ℝ) + 2) ^ 2 * AA ρ (-1 - ((i : ℤ) + 1)))
  have S0 : 0 ≤ ∑ t ∈ Icc 1 T, ∑' x : ℤ, ((x : ℝ) ^ 2) * probAt t x :=
    sum_nonneg fun t _ => tsum_nonneg fun x => mul_nonneg (sq_nonneg _) (probAt_nonneg t x)
  unfold moment2
  set S := ∑ t ∈ Icc 1 T, ∑' x : ℤ, ((x : ℝ) ^ 2) * probAt t x
  have a1 : 1 / 2 * S ≤ R := (mul_le_mul_of_nonneg_right half S0).trans key
  have a2 : e * R ≤ 91 * (Nat.fib (4 * n + 3) : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right k4 (by linarith)).trans dm
  have a3 : 1 / (T : ℝ) = 8 * e := by rw [he]; field_simp
  rw [a3]
  have := mul_le_mul_of_nonneg_left a1 e0.le
  linarith

lemma fib_le_gold (n : ℕ) : (Nat.fib n : ℝ) ≤ Real.goldenRatio ^ n ∧
    (Nat.fib (n + 1) : ℝ) ≤ Real.goldenRatio ^ (n + 1) := by
  obtain ⟨g1, -, g3⟩ := gold
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [Nat.fib_add_two]; push_cast
    have : Real.goldenRatio ^ (n + 1 + 1) =
        Real.goldenRatio ^ n + Real.goldenRatio ^ (n + 1) := by
      rw [pow_succ, pow_succ]; linear_combination Real.goldenRatio ^ n * g3
    rw [this]; exact add_le_add ih.1 ih.2

/-- Any limiting exponent is smaller than one. -/
theorem exponent_lt_one (b : ℝ)
    (hb : Tendsto (fun T : ℕ => Real.log (moment2 T) / (2 * Real.log (T : ℝ))) atTop (𝓝 b)) :
    b < 1 := by
  obtain ⟨g1, -, -⟩ := gold
  have g0 : 0 < Real.goldenRatio := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log Real.goldenRatio := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Real.log (4801 / 4800) := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; exact Real.log_pos (by linarith)
  have d0 : 0 < d := by rw [hd]; exact Real.log_pos (by norm_num)
  have hB : Real.log BB = 4 * l + d := by
    rw [BB, Real.log_mul (by positivity) (by norm_num), Real.log_pow, hl, hd]; norm_num
  have B1 : 1 < BB := by
    unfold BB; nlinarith [one_lt_pow₀ (by linarith : 1 < Real.goldenRatio) (by norm_num : 4 ≠ 0)]
  -- the sequence of times
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ, ∀ n, T n = ⌊BB ^ n / 1536⌋₊ := ⟨_, fun _ => rfl⟩
  have tB : Tendsto (fun n : ℕ => BB ^ n / 1536) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt B1).atTop_div_const (by norm_num)
  have tT : Tendsto T atTop atTop := by
    have := tendsto_nat_floor_atTop.comp tB
    refine this.congr fun n => (hT n).symm
  have lim := hb.comp tT
  obtain ⟨q, hq⟩ : ∃ q, q = (4 * l + d / 2) / (4 * l + d) := ⟨_, rfl⟩
  have q1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  have q0 : 0 < q := by rw [hq]; positivity
  have qe : q * (4 * l + d) = 4 * l + d / 2 := by rw [hq]; field_simp
  refine lt_of_le_of_lt (le_of_tendsto lim ?_) q1
  have big : ∀ᶠ n : ℕ in atTop, Real.log 1456 + 6 * l + 2 * q * Real.log 3072 ≤ d * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop d0).eventually (eventually_ge_atTop _)
  filter_upwards [big, tT.eventually (eventually_ge_atTop 2), eventually_ge_atTop 1]
    with n h1 h2 h3
  have T2 : (2 : ℝ) ≤ T n := by exact_mod_cast h2
  have f1 : (T n : ℝ) ≤ BB ^ n / 1536 := by rw [hT]; exact Nat.floor_le (by positivity)
  have f2 : BB ^ n / 1536 < T n + 1 := by rw [hT]; exact Nat.lt_floor_add_one _
  have up := moment_upper n (T n) h3 (by omega) (by linarith)
  have F : (Nat.fib (4 * n + 3) : ℝ) ^ 2 ≤ Real.goldenRatio ^ (8 * n + 6) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (fib_le_gold (4 * n + 3)).1 2).trans_eq ?_
    rw [← pow_mul]; congr 1; ring
  have up' : moment2 (T n) ≤ 1456 * Real.goldenRatio ^ (8 * n + 6) := by linarith
  have G1 : 1 ≤ Real.goldenRatio ^ (8 * n + 6) := one_le_pow₀ (by linarith)
  have L1 : Real.log (moment2 (T n)) ≤ Real.log 1456 + (8 * n + 6) * l := by
    have e : Real.log (1456 * Real.goldenRatio ^ (8 * n + 6)) =
        Real.log 1456 + (8 * n + 6) * l := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hl]; push_cast; ring
    rw [← e]
    have m0 : 0 ≤ moment2 (T n) := mul_nonneg (by positivity) (sum_nonneg fun t _ =>
      tsum_nonneg fun x => mul_nonneg (sq_nonneg _) (probAt_nonneg t x))
    rcases m0.eq_or_lt with m | m
    · rw [← m, Real.log_zero]; exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log m up'
  have L2 : n * (4 * l + d) - Real.log 3072 ≤ Real.log (T n) := by
    rw [← hB, ← Real.log_pow, ← Real.log_div (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have L0 : 0 < Real.log (T n) := Real.log_pos (by linarith)
  change Real.log (moment2 (T n)) / (2 * Real.log (T n)) ≤ q
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left L2 q0.le
  have e : q * (n * (4 * l + d)) = n * (4 * l + d / 2) := by rw [← qe]; ring
  linarith

end

end QWUpper

theorem OMA.solution : OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1.H3 :=
  fun b hb => QWUpper.exponent_lt_one b hb
