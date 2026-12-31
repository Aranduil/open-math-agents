import OMAReductions.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1
import Mathlib

/-!
The transport exponent of a Fibonacci quantum walk exists

This proves H1 of the reduction R1: there is a real number β₂ such that
log(moment2 T)/(2 log T) converges to β₂ as T tends to infinity. The walk is the one of
the problem, with coins given by the Fibonacci word, started at the origin in the state (1, 0).

Scope
The proof gives existence only. It gives no formula and no numerical value for β₂.
That any such limit is positive (H2) and less than one (H3) is proved in our separate
files for this reduction. Together with those two files and the reduction, this file
gives the statement of the problem.
Nothing is claimed for other coins, other initial states or other moments.

Credit
D. Damanik, P. Munger and W. N. Yessen, Orthogonal polynomials on the unit circle with
Fibonacci Verblunsky coefficients, I (2013) and II (2013), study the trace map for such
walks and prove, for all coin angles, positive lower bounds for the transport exponents
(II, Theorem 2.1). D. Damanik, J. Fillman and D. C. Ong, Spreading estimates for quantum
walks on the integer lattice via power-law bounds on transfer matrices (2016), bound the
spreading by transfer matrices, also for Fibonacci coins.
For a related model, the Fibonacci Hamiltonian, D. Damanik, A. Gorodetski and W. Yessen,
The Fibonacci Hamiltonian (2016), Theorem 1.2, prove that the upper and lower
time-averaged exponents agree in the limit of large moments; they name the unitary
(CMV) case as one to which their methods should extend. F. Piéchon, Phys. Rev. Lett. 76
(1996) 4372, gives a heuristic formula for the exponents of all moments of the Fibonacci chain.
The work on the Fibonacci Hamiltonian uses the hyperbolicity of the trace map. The proof
below uses elementary estimates in its place.
An earlier manuscript by PythonProgrammer77 with OpenAI Codex, Existence of the second-moment
transport exponent for the fixed Fibonacci quantum walk (29 December 2026), linked from the
submission of the reduction R1.H1.R1, proposes a written proof of the whole conjecture, with
bounds for the exponent; it is offered there for review. We knew that it existed but did not
open it until the proof below was complete, and we have not checked it.
The trace map, its invariant and the use of the Cayley–Hamilton theorem on repeated
blocks are standard tools. Long parts of this file on the walk, its generating function
and the transfer matrices are copied from our proofs of H3 of R1 and of H3 of R2.
No priority is claimed.

Outline
1. For the damping d the sum B(d) of e^(-dt)(1 + ∑ x² P_t(x)) is, by Parseval's identity, the mean
over the circle of the weighted mass of the generating function. A limit for
log B(d)/log(1/d) as d tends to 0 gives the limit of the theorem. Let α be the limes superior.
It is enough to bound B(d) below by a constant times d^(-β), for each β < α.
2. Let Q_k be the sum of M* M over the partial products M of a block of level k, D_k² its
determinant and F_k the number of sites of the block. At an angle θ let k be the last level
up to which the orbit of the trace map stays bounded by 3 and d D_k ≤ e. The weighted mass at θ
is at most a constant times F_k² tr Q_k. A lower bound of the same form holds for bounded
orbits. Angles with small sine contribute a bounded amount. In an explicit frame tr Q_k/D_k
is comparable to a sum of two products of factors along the orbit.
3. Let x_k be half the trace of the block of level k. Where |x_k| < 1, the derivative of x_k in
θ has modulus at least D_k √(1 - x_k²)/2, so at least a constant times D_k where |x_k| ≤ 1 - c,
for a fixed c > 0. The trace map preserves an invariant surface and its area. So the distance
of two orbits is contracted once their middle coordinates are matched by moving θ.
Hence orbit pieces that start and end near one point can be joined in any order.
4. A scale d at which B(d) is large gives, by counting visits to small cells, many separated
orbit pieces that return to one cell and have a large sum of weights.
5. Joining these pieces freely, and stopping when D_k reaches 1/d up to a constant, gives
many separated angles at every small scale, and with step 2 the lower bound for B(d).
-/

/-!
# Copied from our proof of H3 of the reduction R1
Blocks, forms, their determinants, and the loss of flux.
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
structure QForm where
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

def QForm.add (S T : QForm) : QForm := ⟨S.p + T.p, S.q + T.q, S.r + T.r⟩
def QForm.zero : QForm := ⟨0, 0, 0⟩
def QForm.one : QForm := ⟨1, 0, 0⟩

/-- The pulled back form `M* S M`. -/
def act (M : Mob) (S : QForm) : QForm :=
  ⟨S.p * (M.a ^ 2 + M.b ^ 2 + M.c ^ 2 + M.d ^ 2) +
      2 * (S.q * (M.a * M.c - M.b * M.d) + S.r * (M.a * M.d + M.b * M.c)),
   2 * S.p * (M.a * M.c + M.b * M.d) + S.q * (M.a ^ 2 - M.b ^ 2 + M.c ^ 2 - M.d ^ 2) +
      2 * S.r * (M.a * M.b + M.c * M.d),
   2 * S.p * (M.a * M.d - M.b * M.c) + S.r * (M.a ^ 2 - M.b ^ 2 - M.c ^ 2 + M.d ^ 2) +
      2 * S.q * (M.c * M.d - M.a * M.b)⟩

def mix (S T : QForm) : ℝ := S.p * T.p - S.q * T.q - S.r * T.r

lemma mul_assoc' (M N K : Mob) : (M.mul N).mul K = M.mul (N.mul K) := by
  simp only [Mob.mul, Mob.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma one_mul' (M : Mob) : Mob.one.mul M = M := by
  cases M; simp [Mob.mul, Mob.one]

lemma mul_one' (M : Mob) : M.mul Mob.one = M := by
  cases M; simp [Mob.mul, Mob.one]

lemma det_mul (M N : Mob) : (M.mul N).det = M.det * N.det := by
  simp only [Mob.mul, Mob.det]; ring

lemma act_mul (M N : Mob) (S : QForm) : act (M.mul N) S = act N (act M S) := by
  simp only [act, Mob.mul, QForm.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

lemma act_add (M : Mob) (S T : QForm) : act M (S.add T) = (act M S).add (act M T) := by
  simp only [act, QForm.add, QForm.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

lemma act_one (S : QForm) : act Mob.one S = S := by
  cases S; simp [act, Mob.one]

lemma act_zero (M : Mob) : act M QForm.zero = QForm.zero := by simp [act, QForm.zero]

lemma add_assoc' (S T U : QForm) : (S.add T).add U = S.add (T.add U) := by
  simp only [QForm.add, QForm.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

lemma zero_add' (S : QForm) : QForm.zero.add S = S := by cases S; simp [QForm.zero, QForm.add]
lemma add_zero' (S : QForm) : S.add QForm.zero = S := by cases S; simp [QForm.zero, QForm.add]

lemma mix_act (M : Mob) (S T : QForm) : mix (act M S) (act M T) = M.det ^ 2 * mix S T := by
  simp only [mix, act, Mob.det]; ring

lemma mix_comm (S T : QForm) : mix S T = mix T S := by simp only [mix]; ring

lemma mix_add (S T U : QForm) : mix S (T.add U) = mix S T + mix S U := by
  simp only [mix, QForm.add]; ring

/-- Positive definite forms. -/
def Pos (S : QForm) : Prop := 0 < S.p ∧ 0 < mix S S

/-- Square root of the determinant of a form. -/
noncomputable def D (S : QForm) : ℝ := Real.sqrt (mix S S)

lemma D_sq {S : QForm} (h : Pos S) : D S ^ 2 = mix S S := Real.sq_sqrt h.2.le
lemma D_pos {S : QForm} (h : Pos S) : 0 < D S := Real.sqrt_pos.2 h.2

/-- Reversed Cauchy-Schwarz inequality. -/
lemma mix_ge' {S T : QForm} (hS : 0 ≤ S.p) (hS' : 0 ≤ mix S S) (hT : 0 ≤ T.p)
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

lemma mix_ge {S T : QForm} (hS : Pos S) (hT : Pos T) : D S * D T ≤ mix S T :=
  mix_ge' hS.1.le hS.2.le hT.1.le hT.2.le

lemma pos_add {S T : QForm} (hS : Pos S) (hT : Pos T) : Pos (S.add T) := by
  refine ⟨add_pos hS.1 hT.1, ?_⟩
  have h := mix_ge hS hT
  have h2 := mul_pos (D_pos hS) (D_pos hT)
  have e : mix (S.add T) (S.add T) = mix S S + 2 * mix S T + mix T T := by
    simp only [mix, QForm.add]; ring
  rw [e]; linarith [hS.2, hT.2]

lemma D_act {M : Mob} (hM : M.det = 1) (S : QForm) : D (act M S) = D S := by
  unfold D; rw [mix_act, hM]; norm_num

lemma mix_act' {M : Mob} (hM : M.det = 1) (S T : QForm) :
    mix (act M S) (act M T) = mix S T := by rw [mix_act, hM]; norm_num

lemma pos_act {M : Mob} (hM : M.det = 1) {S : QForm} (hS : Pos S) : Pos (act M S) := by
  refine ⟨?_, by rw [mix_act' hM]; exact hS.2⟩
  have hx : mix (⟨1, 0, 0⟩ : QForm) (act M S) = (act M S).p := by simp [mix]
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
lemma mix_self_add {S T : QForm} (hS : Pos S) (hT : Pos T) {c : ℝ} (hc : 1 ≤ c)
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
    simp only [mix, QForm.add]; ring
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
lemma mix_triangle {S T U : QForm} (hS : Pos S) (hT : Pos T) (hU : Pos U) {c : ℝ}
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
def mu (M : Mob) (S : QForm) : ℝ := M.b * S.p + M.c * S.r - M.d * S.q

lemma mix_act_self {M : Mob} (hM : M.det = 1) (S : QForm) :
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
lemma comm_le {M N : Mob} (hM : M.det = 1) (hN : N.det = 1) {S : QForm} (hS : Pos S) {h : ℝ}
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

lemma trace_le {M : Mob} (hM : M.det = 1) {S : QForm} (hS : Pos S) {h : ℝ}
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

noncomputable def SS (c s : ℝ) : ℕ → QForm
  | 0 => QForm.one
  | 1 => QForm.one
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
lemma pos_one : Pos QForm.one := by simp [Pos, QForm.one, mix]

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
lemma exclusion (n : ℕ) {S : QForm} (hS : Pos S)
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
  simp [SS, D, QForm.one, mix]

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
  simp only [mix, QForm.add]; ring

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
noncomputable def vec (x z : ℂ) : QForm :=
  ⟨‖x‖ ^ 2 + ‖z‖ ^ 2, -2 * (x.re * z.re + x.im * z.im), 2 * (x.re * z.im - x.im * z.re)⟩

lemma nsq (x : ℂ) : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma vec_mix (x z : ℂ) : mix (vec x z) (vec x z) = (‖x‖ ^ 2 - ‖z‖ ^ 2) ^ 2 := by
  simp only [mix, vec, nsq]; ring

/-- The matrix `M` maps the pair `(x, z)` to `(x', z')`. -/
def Maps (M : Mob) (x z x' z' : ℂ) : Prop :=
  x' = (⟨M.a, M.b⟩ : ℂ) * x + (⟨M.c, M.d⟩ : ℂ) * z ∧
  z' = (⟨M.c, -M.d⟩ : ℂ) * x + (⟨M.a, -M.b⟩ : ℂ) * z

lemma mix_maps {M : Mob} {x z x' z' : ℂ} (h : Maps M x z x' z') (S : QForm) :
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
lemma damp {S : QForm} (hp : 0 ≤ S.p) (hS : 0 ≤ mix S S) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1)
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
def sumS : ℕ → ℕ → QForm
  | _, 0 => QForm.zero
  | x, L + 1 => QForm.one.add (act (T (x + 1)) (sumS (x + 1) L))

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
  suffices h : sumS T x L = QForm.zero ∨ Pos (sumS T x L) by
    rcases h with h | h
    · rw [h]; simp [QForm.zero, mix]
    · exact ⟨h.1.le, h.2.le⟩
  induction L generalizing x with
  | zero => exact Or.inl rfl
  | succ L ih =>
    right
    have p1 : Pos QForm.one := by simp [Pos, QForm.one, mix]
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
  | zero => simp [sumS, QForm.zero, mix]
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
      simp [mix, vec, QForm.one]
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

/-!
# Copied from our proof of H3 of the reduction R2
The word, the walk, transfer matrices, the generating function and its mean over the circle.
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
  · simp [trace_fin_two, mulVec, dotProduct, mul_apply, Fin.sum_univ_two]
    linear_combination (-(Φ x 0)) * d
  · simp [trace_fin_two, mulVec, dotProduct, mul_apply, Fin.sum_univ_two]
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

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
noncomputable section
namespace QX

/-! # The orbit on the circle. `x_k`, `D_k`, `tr Q_k` are `X k θ`, `DD k θ`, `TQ k θ`. -/

/-- half trace of the block matrix of level `k` -/
def X (k : ℕ) (θ : ℝ) : ℝ := (MM (Real.cos θ) (Real.sin θ) k).a
/-- the form `Q_k` -/
def QQ (k : ℕ) (θ : ℝ) : QForm := SS (Real.cos θ) (Real.sin θ) k
/-- square root of the determinant of `Q_k` -/
def DD (k : ℕ) (θ : ℝ) : ℝ := QWUpper.D (QQ k θ)
/-- trace of `Q_k` -/
def TQ (k : ℕ) (θ : ℝ) : ℝ := 2 * (QQ k θ).p
/-- number of sites of the block of level `k`: `F 0 = F 1 = 1` -/
def F (k : ℕ) : ℝ := (Nat.fib (k + 1) : ℝ)

/-- trace space, with the maximum norm -/
abbrev V3 := ℝ × ℝ × ℝ
/-- the trace map -/
def tm (p : V3) : V3 := (2 * p.1 * p.2.1 - p.2.2, p.1, p.2.1)
/-- the invariant -/
def Gi (p : V3) : ℝ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 2 * p.1 * p.2.1 * p.2.2 - 1
/-- derivative of `tm` at `p` -/
def dtm (p v : V3) : V3 := (2 * (p.1 * v.2.1 + p.2.1 * v.1) - v.2.2, v.1, v.2.1)
/-- derivative of the iterate `tm^[m]` at `p` -/
def dtmN : ℕ → V3 → V3 → V3
  | 0, _, v => v
  | m + 1, p, v => dtmN m (tm p) (dtm p v)
/-- derivative of `Gi` at `p` -/
def dGi (p v : V3) : ℝ := 2 * ((p.1 - p.2.1 * p.2.2) * v.1 + (p.2.1 - p.1 * p.2.2) * v.2.1 +
  (p.2.2 - p.1 * p.2.1) * v.2.2)

/-- `p_k = (x_{k+1}, x_k, x_{k-1})`, with `x_{-1} = 5/4`; so `tm (pt k θ) = pt (k+1) θ` for all `k`. -/
def pt : ℕ → ℝ → V3
  | 0, θ => (X 1 θ, X 0 θ, 5 / 4)
  | k + 1, θ => (X (k + 2) θ, X (k + 1) θ, X k θ)
/-- derivative of `pt k` in `θ` -/
def dpt : ℕ → ℝ → V3
  | 0, θ => (deriv (X 1) θ, deriv (X 0) θ, 0)
  | k + 1, θ => (deriv (X (k + 2)) θ, deriv (X (k + 1)) θ, deriv (X k) θ)
/-- the invariant of the orbit -/
def Iv (θ : ℝ) : ℝ := 9 / 16 * Real.sin θ ^ 2

/-- the box of size `R`, with bounds for the invariant -/
def Box (R : ℝ) : Set V3 :=
  {p | |p.1| ≤ R ∧ |p.2.1| ≤ R ∧ |p.2.2| ≤ R ∧ 9 / 160 ≤ Gi p ∧ Gi p ≤ 9 / 16}
/-- good to level `k`, for the box `R` -/
def GoodR (R θ : ℝ) (k : ℕ) : Prop := 1 / 10 ≤ Real.sin θ ^ 2 ∧ ∀ i ≤ k, pt i θ ∈ Box R
/-- good to level `k` -/
abbrev Good (θ : ℝ) (k : ℕ) : Prop := GoodR 4 θ k

/-! # Labels and weights -/

/-- the sign of a label -/
def val (b : Bool) : ℝ := if b then 1 else -1
/-- the label at time `i` if it is `b` at time `0` -/
def lb (b : Bool) (i : ℕ) : Bool := xor b i.bodd
def nu (p : V3) : ℝ := Real.sqrt (Gi p / (1 + Gi p))
def h11 (p : V3) : ℝ := p.2.1 ^ 2 / (1 + Gi p) - 1
def h22 (p : V3) : ℝ := p.2.2 ^ 2 / (1 + Gi p) - 1
def h12 (b : Bool) (p : V3) : ℝ := p.1 - p.2.1 * p.2.2 / (1 + Gi p) + val b * nu p * p.1
def h21 (b : Bool) (p : V3) : ℝ := p.1 - p.2.1 * p.2.2 / (1 + Gi p) - val b * nu p * p.1
/-- squared norm of the matrix `H(p, b)` -/
def hn (b : Bool) (p : V3) : ℝ := h11 p ^ 2 + h12 b p ^ 2 + h21 b p ^ 2 + h22 p ^ 2
/-- the factor by which the weight grows in one step -/
def ff (b : Bool) (p : V3) : ℝ :=
  Real.sqrt (((1 - val b * nu p) ^ 2 * ((p.2.1 * h21 b p + p.2.2 * h11 p) ^ 2 +
    (p.2.1 * h22 p + p.2.2 * h12 b p) ^ 2) + (h11 p ^ 2 + h12 b p ^ 2)) / hn b p)
/-- product of the factors over the times `a, …, a + l - 1`, with label `b` at time `a` -/
def pf (b : Bool) (a l : ℕ) (θ : ℝ) : ℝ := ∏ i ∈ range l, ff (lb b i) (pt (a + i) θ)
/-- weight of an orbit up to level `k`, with label `b` at time `0` -/
def Wt (β : ℝ) (b : Bool) (k : ℕ) (θ : ℝ) : ℝ := F k ^ 2 * pf b 0 k θ * DD k θ ^ (-β)
/-- weight of the piece at the times `a, …, a + l`, with label `b` at time `a` -/
def lw (β : ℝ) (b : Bool) (l : ℕ) (θ : ℝ) (a : ℕ) : ℝ :=
  Real.goldenRatio ^ (2 * l) * pf b a l θ * (DD (a + l) θ / DD a θ) ^ (-β)

/-! # Matrices and frames -/

/-- the matrix of a `Mob` -/
def mat (M : Mob) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(⟨M.a, M.b⟩ : ℂ), (⟨M.c, M.d⟩ : ℂ); (⟨M.c, -M.d⟩ : ℂ), (⟨M.a, -M.b⟩ : ℂ)]
/-- the matrix `M_k` -/
def Mk (k : ℕ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := mat (MM (Real.cos θ) (Real.sin θ) k)
/-- value of a form at a vector -/
def qf (S : QForm) (v : Fin 2 → ℂ) : ℝ := mix S (vec (v 0) (v 1))
/-- the source vector `T_0 e_1` -/
def bv (z : ℂ) : Fin 2 → ℂ := ![5 / 3 * z, 4 / 3]
/-- the parameter `exp (-d/2 + i θ)` -/
def zz (d θ : ℝ) : ℂ := Complex.exp (⟨-d / 2, θ⟩ : ℂ)
/-- sum of the squared entries of the partial products of the first block of level `k` -/
def QZ (z : ℂ) (k : ℕ) : ℝ :=
  ∑ n ∈ range (Nat.fib (k + 1)), ∑ i : Fin 2, ∑ j : Fin 2, ‖PZ z 0 n i j‖ ^ 2

/-- `E` brings all `M_k` to one explicit form with diagonal entries read off the orbit and real off-diagonal entries `b k`, `c k`;
the label at time `0` is `s`. -/
def Red (s : Bool) (θ : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) (b c : ℕ → ℝ) : Prop :=
  E.det = 1 ∧ ∀ k, Mk k θ * E = E *
    !![((X k θ * (1 + val (lb s k) * nu (pt 0 θ)) : ℝ) : ℂ), ((b k : ℝ) : ℂ);
       ((c k : ℝ) : ℂ), ((X k θ * (1 - val (lb s k) * nu (pt 0 θ)) : ℝ) : ℂ)]
/-- the length of `(b (k+1), b k)` -/
def len (b : ℕ → ℝ) (k : ℕ) : ℝ := Real.sqrt (b (k + 1) ^ 2 + b k ^ 2)

/-- real normal pairs over `p`; the label is `s` -/
def NP (R : ℝ) (s : Bool) (p : V3) (A B : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  p ∈ Box R ∧ ∃ b b' c c' : ℝ, b ^ 2 + b' ^ 2 = 1 ∧
    b * c = h11 p ∧ b * c' = h12 s p ∧ b' * c = h21 s p ∧ b' * c' = h22 p ∧
    A = !![p.2.1 * (1 + val s * nu p), b; c, p.2.1 * (1 - val s * nu p)] ∧
    B = !![p.2.2 * (1 - val s * nu p), b'; c', p.2.2 * (1 + val s * nu p)]
/-- the block forms `R_n` for a pair `(A, B)`: started from `(1, 1)`, first the current form and
then the one before -/
def RR (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ×
      Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ
  | 0 => (1, 1, A, B)
  | n + 1 =>
    let r := RR A B n
    (r.1 + r.2.2.1.transpose * r.2.1 * r.2.2.1, r.1, r.2.2.2 * r.2.2.1, r.2.2.1)

/-- `g` is a frame at level `k + 1`, with constant `C`: the matrices of the levels `k + 1`, `k` are
bounded in it, the forms `Q_{k-1}`, …, `Q_{k+1}` are isotropic, and its size is that of `Q_{k+1}`. -/
structure IsFrame (C θ : ℝ) (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  det : g.det = 1
  bd1 : ∀ i j, ‖(g⁻¹ * Mk (k + 1) θ * g) i j‖ ≤ C
  bd0 : ∀ i j, ‖(g⁻¹ * Mk k θ * g) i j‖ ≤ C
  lo : ∀ w, DD (k + 1) θ * N2 w ≤ C * qf (QQ (k - 1) θ) (g.mulVec w)
  up : ∀ w, qf (QQ (k + 1) θ) (g.mulVec w) ≤ C * DD (k + 1) θ * N2 w
  size : ∀ i j, ‖g i j‖ ^ 2 * DD (k + 1) θ ≤ C * TQ (k + 1) θ
  src : TQ (k + 1) θ ≤ C * DD (k + 1) θ * N2 (g⁻¹.mulVec (bv (zz 0 θ)))

/-! # The walk on all integers -/

/-- total mass of the generating function -/
def mass (z : ℂ) : ℝ := ∑' x : ℤ, den z x
/-- transfer matrix at an integer site -/
def TI (z : ℂ) (x : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if fibWord x = 0 then !![5 / 3 * z, 4 / 3; 4 / 3, 5 / 3 * z⁻¹]
  else !![13 / 12 * z, 5 / 12; 5 / 12, 13 / 12 * z⁻¹]
/-- product over the sites `x + 1, …, x + L` -/
def PI (z : ℂ) : ℤ → ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | _, 0 => 1
  | x, L + 1 => PI z (x + 1) L * TI z (x + 1)
/-- the generating function in transfer form -/
def Psi (z : ℂ) (x : ℤ) : Fin 2 → ℂ := ![gP z (x + 1), gM z x]
/-- the homogeneous solution with value `e_1` at `-1` -/
def Phih (z : ℂ) (x : ℤ) : Fin 2 → ℂ :=
  if -1 ≤ x then (PI z (-1) (x + 1).toNat).mulVec ![1, 0]
  else (PI z x (-1 - x).toNat)⁻¹.mulVec ![1, 0]
/-- the source term of the three-term relation with centre `c` and half width `f` -/
def err (z : ℂ) (c : ℤ) (f : ℕ) : Fin 2 → ℂ :=
  if c - f < -1 ∧ -1 ≤ c then -Phih z (c - f)
  else if c < -1 ∧ -1 ≤ c + f then Phih z (c + f) else 0
/-- the left vector at site `0`, continued across the source without it -/
def PsL (z : ℂ) : Fin 2 → ℂ := (TI z 0 * TI z (-1)).mulVec (Psi z (-2))

/-- damped sum of `1 + ` second moment -/
def BB (d : ℝ) : ℝ := ∑' t : ℕ, Real.exp (-(d * t)) * ah t
/-- `k` is the last level up to which the orbit stays in `Box 3` and `d D_k ≤ e` -/
def KS (e d θ : ℝ) (k : ℕ) : Prop :=
  (∀ i ≤ k, pt i θ ∈ Box 3) ∧ d * DD k θ ≤ e ∧ ¬(pt (k + 1) θ ∈ Box 3 ∧ d * DD (k + 1) θ ≤ e)

/-! # Loops -/

/-- `(θ, a)` starts a piece of length `l`, after time `t₀` -/
def IsPiece (t₀ l : ℕ) (r : ℝ × ℕ) : Prop :=
  t₀ ≤ r.2 ∧ 25 / 169 ≤ Real.sin r.1 ^ 2 ∧ ∀ i ≤ r.2 + l, pt i r.1 ∈ Box 3
/-- the pieces of length `l` are pairwise more than `s` apart -/
def Sep (s : ℝ) (l : ℕ) (R : Finset (ℝ × ℕ)) : Prop :=
  ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∃ i ≤ l, s < dist (pt (r.2 + i) r.1) (pt (r'.2 + i) r'.1)

/-- the path `st` from time `a` to time `e - 1` runs through the loops of the list, joined by
single steps -/
def Follows {S : Type} (st : ℕ → S) : ℕ → List (S × ℕ) → ℕ → Prop
  | a, [], e => a = e
  | a, (c, l) :: L, e => st a = c ∧ st (a + l) = c ∧ Follows st (a + l + 1) L e
/-- product over the loops of a list, with their starting times -/
def prodL {S : Type} (w : ℕ → S → ℕ → ℝ) : ℕ → List (S × ℕ) → ℝ
  | _, [] => 1
  | a, (c, l) :: L => w a c l * prodL w (a + l + 1) L
/-- the values of `r` at the loops of a list -/
def repL {S ρ : Type} (r : ℕ → S → ℕ → ρ) : ℕ → List (S × ℕ) → List ρ
  | _, [] => []
  | a, (c, l) :: L => r a c l :: repL r (a + l + 1) L
/-- `P` holds at all loops of a list -/
def allL {S : Type} (P : ℕ → S → ℕ → Prop) : ℕ → List (S × ℕ) → Prop
  | _, [] => True
  | a, (c, l) :: L => P a c l ∧ allL P (a + l + 1) L

/-- step H1 of the reduction R1 -/
def MainStatement : Prop := ∃ β₂ : ℝ,
  Filter.Tendsto (fun T : ℕ => Real.log (moment2 T) / (2 * Real.log (T : ℝ)))
    Filter.atTop (nhds β₂)

end QX
end
end

namespace QX
end QX
namespace QX.A1
end QX.A1
namespace QX.A2
end QX.A2
namespace QX.A3
end QX.A3
namespace QX.A4
end QX.A4
namespace QX.A5
end QX.A5
namespace QX.A6
end QX.A6
namespace QX.A7
end QX.A7
namespace QX.A8
end QX.A8
namespace QX.H1
end QX.H1
namespace QX.H2
end QX.H2
namespace QX.H3
end QX.H3
namespace QX.K0
end QX.K0
namespace QX.K1
end QX.K1
namespace QX.K2
end QX.K2
namespace QX.K3
end QX.K3
namespace QX.K4
end QX.K4
namespace QX.K5
end QX.K5
namespace QX.L1
end QX.L1
namespace QX.O
end QX.O
namespace QX.R0
end QX.R0
namespace QX.S1
end QX.S1
namespace QX.U1
end QX.U1
namespace QX.U2
end QX.U2
namespace QX.U3
end QX.U3
namespace QX.V1
end QX.V1
namespace QX.Z
end QX.Z

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem X_rec (k : ℕ) (θ : ℝ) : X (k + 3) θ = 2 * X (k + 2) θ * X (k + 1) θ - X k θ := by
  have h := QWUpper.trace_rec (MM (Real.cos θ) (Real.sin θ) k) (MM (Real.cos θ) (Real.sin θ) (k + 1))
    (QWUpper.MM_det (Real.cos_sq_add_sin_sq θ) k).2
  have e : X (k + 3) θ = ((MM (Real.cos θ) (Real.sin θ) (k + 1)).mul
      ((MM (Real.cos θ) (Real.sin θ) k).mul (MM (Real.cos θ) (Real.sin θ) (k + 1)))).a := rfl
  have e2 : X (k + 2) θ = ((MM (Real.cos θ) (Real.sin θ) k).mul
      (MM (Real.cos θ) (Real.sin θ) (k + 1))).a := rfl
  rw [e, h, e2]; unfold X; ring

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem X_two (θ : ℝ) : X 2 θ = 2 * X 1 θ * X 0 θ - 5 / 4 := by
  have h := Real.cos_sq_add_sin_sq θ
  simp only [X, MM, QWUpper.T0, QWUpper.T1, Mob.mul]
  linear_combination (-(65 / 36 : ℝ)) * h

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem tm_pt (k : ℕ) (θ : ℝ) : tm (pt k θ) = pt (k + 1) θ := by
  cases k with
  | zero => simp only [pt, tm, X_two, zero_add]
  | succ k => simp only [pt, tm, X_rec]

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem iter_pt (k i : ℕ) (θ : ℝ) : tm^[i] (pt k θ) = pt (k + i) θ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, tm_pt]; rfl

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem Gi_tm (p : V3) : Gi (tm p) = Gi p := by
  simp only [Gi, tm]; ring

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem Gi_iter (i : ℕ) (p : V3) : Gi (tm^[i] p) = Gi p := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Gi_tm, ih]

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem Gi_pt (k : ℕ) (θ : ℝ) : Gi (pt k θ) = Iv θ := by
  have h := Real.cos_sq_add_sin_sq θ
  have h0 : Gi (pt 0 θ) = Iv θ := by
    simp only [pt, Gi, Iv, X, MM, QWUpper.T0, QWUpper.T1]
    linear_combination (-(9 / 16) : ℝ) * h
  have := Gi_iter k (pt 0 θ)
  rwa [iter_pt, zero_add, h0] at this

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem DD_pos (k : ℕ) (θ : ℝ) : 0 < DD k θ :=
  QWUpper.D_pos (QWUpper.SS_pos (Real.cos_sq_add_sin_sq θ) k).1

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem DD_zero (θ : ℝ) : DD 0 θ = 1 := QWUpper.DD_one.1

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem DD_one (θ : ℝ) : DD 1 θ = 1 := QWUpper.DD_one.2

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem DD_grow (k : ℕ) (θ : ℝ) : DD (k + 1) θ + DD k θ ≤ DD (k + 2) θ :=
  QWUpper.D_grow (Real.cos_sq_add_sin_sq θ) k

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem DD_succ (k : ℕ) (θ : ℝ) : DD k θ ≤ DD (k + 1) θ :=
  QWUpper.D_mono (Real.cos_sq_add_sin_sq θ) k

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem DD_mono {j k : ℕ} (h : j ≤ k) (θ : ℝ) : DD j θ ≤ DD k θ :=
  monotone_nat_of_le_succ (f := fun n => DD n θ) (fun n => DD_succ n θ) h

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem DD_ge (k : ℕ) (θ : ℝ) : 1 ≤ DD k θ := by
  rw [← DD_zero θ]; exact DD_mono (Nat.zero_le k) θ

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem DD_two (k : ℕ) (θ : ℝ) : 2 * DD k θ ≤ DD (k + 2) θ := by
  linarith [DD_grow k θ, DD_succ k θ]

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem DD_pow (k j : ℕ) (θ : ℝ) :
    DD k θ * Real.sqrt 2 ^ j ≤ Real.sqrt 2 * DD (k + j) θ := by
  have s := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have s0 := Real.sqrt_nonneg (2 : ℝ)
  have s1 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp only [pow_zero, add_zero, mul_one]; nlinarith [DD_pos k θ]
    | 1 =>
      rw [pow_one, mul_comm]
      exact mul_le_mul_of_nonneg_left (DD_succ k θ) s0
    | j + 2 =>
      have h := ih j (by omega)
      have g := mul_le_mul_of_nonneg_left (DD_two (k + j) θ) s0
      have e : DD k θ * Real.sqrt 2 ^ (j + 2) = 2 * (DD k θ * Real.sqrt 2 ^ j) := by
        rw [pow_add, pow_two, s]; ring
      rw [e, ← add_assoc]; linarith

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem F_le_DD (k : ℕ) (θ : ℝ) : F k ≤ DD k θ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rw [DD_zero]; simp [F]
    | 1 => rw [DD_one]; simp [F]
    | k + 2 =>
      have a := ih k (by omega)
      have b := ih (k + 1) (by omega)
      have e : F (k + 2) = F k + F (k + 1) := by
        unfold F; rw [show k + 2 + 1 = k + 1 + 2 by ring, Nat.fib_add_two]; push_cast; rfl
      rw [e]; linarith [DD_grow k θ]

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem F_pos (k : ℕ) : 0 < F k := by
  unfold F; exact_mod_cast Nat.fib_pos.2 (Nat.succ_pos k)

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem box_mono {R S : ℝ} (h : R ≤ S) {p : V3} (hp : p ∈ Box R) : p ∈ Box S :=
  ⟨hp.1.trans h, hp.2.1.trans h, hp.2.2.1.trans h, hp.2.2.2⟩

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem good_mono {R S θ : ℝ} {j k : ℕ} (hR : R ≤ S) (h : j ≤ k) (g : GoodR R θ k) :
    GoodR S θ j := ⟨g.1, fun i hi => box_mono hR (g.2 i (hi.trans h))⟩

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem good_of_box {R θ : ℝ} {k : ℕ} (h : ∀ i ≤ k, pt i θ ∈ Box R) : GoodR R θ k := by
  refine ⟨?_, h⟩
  have := (h 0 (Nat.zero_le k)).2.2.2.1
  rw [Gi_pt] at this; unfold Iv at this; linarith

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem good_box3 {θ : ℝ} {k : ℕ} (h : ∀ i ≤ k, pt i θ ∈ Box 3) : Good θ k :=
  good_mono (by norm_num) le_rfl (good_of_box h)

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace O

theorem dist_Iv (θ θ' : ℝ) : |Iv θ - Iv θ'| ≤ 9 / 8 * |θ - θ'| := by
  have a : |Real.sin θ - Real.sin θ'| ≤ |θ - θ'| := by
    have := Real.abs_sin_sub_sin_le θ θ'
    exact this
  have b : |Real.sin θ + Real.sin θ'| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    linarith [Real.abs_sin_le_one θ, Real.abs_sin_le_one θ']
  have e : Iv θ - Iv θ' = 9 / 16 * ((Real.sin θ - Real.sin θ') * (Real.sin θ + Real.sin θ')) := by
    unfold Iv; ring
  rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 16)]
  nlinarith [mul_le_mul a b (abs_nonneg _) (abs_nonneg _)]

end O
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open Finset
namespace QX
namespace A1

lemma X_zero_eq (θ : ℝ) : X 0 θ = 5 / 3 * Real.cos θ := by simp only [X, MM, QWUpper.T0]
lemma X_one_eq (θ : ℝ) : X 1 θ = 13 / 12 * Real.cos θ := by simp only [X, MM, QWUpper.T1]
lemma X_two_eq (θ : ℝ) : X 2 θ = 65 / 18 * Real.cos θ ^ 2 - 5 / 4 := by
  rw [O.X_two, X_zero_eq, X_one_eq]; ring

lemma low (k : ℕ) (θ : ℝ) :
    2 * (|X (k + 2) θ| * |X (k + 1) θ|) - |X k θ| ≤ |X (k + 3) θ| := by
  have h := abs_sub_abs_le_abs_sub (2 * X (k + 2) θ * X (k + 1) θ) (X k θ)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  rw [O.X_rec]; linarith

lemma high (k : ℕ) (θ : ℝ) :
    |X (k + 3) θ| ≤ 2 * (|X (k + 2) θ| * |X (k + 1) θ|) + |X k θ| := by
  have h := abs_sub (2 * X (k + 2) θ * X (k + 1) θ) (X k θ)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  rw [O.X_rec]; linarith

lemma grow (θ : ℝ) (j : ℕ) : ∀ k : ℕ, |X k θ| ≤ |X (k + 1) θ| → |X (k + 1) θ| ≤ |X (k + 2) θ| →
    3 / 2 ≤ |X (k + 1) θ| → |X (k + 2) θ| * 2 ^ j ≤ |X (k + 2 + j) θ| := by
  induction j with
  | zero => intro k _ _ _; rw [pow_zero, mul_one, add_zero]
  | succ j ih =>
    intro k h1 h2 h3
    have h4 := low k θ
    have h5 : 2 * |X (k + 2) θ| ≤ |X (k + 3) θ| := by nlinarith
    have h6 := ih (k + 1) h2 (by change |X (k + 2) θ| ≤ |X (k + 3) θ|; linarith)
      (h3.trans h2)
    change |X (k + 3) θ| * 2 ^ j ≤ |X (k + 1 + 2 + j) θ| at h6
    rw [show k + 2 + (j + 1) = k + 1 + 2 + j by ring, pow_succ]
    have h7 : (0 : ℝ) < 2 ^ j := by positivity
    nlinarith

lemma up (n : ℕ) : ∀ B : ℝ, 1 ≤ B → ∃ R : ℝ, B ≤ R ∧ ∀ (θ : ℝ) (k : ℕ), |X k θ| ≤ B →
    |X (k + 1) θ| ≤ B → |X (k + 2) θ| ≤ B → ∀ a ≤ n, |X (k + 2 + a) θ| ≤ R := by
  induction n with
  | zero =>
    intro B _
    refine ⟨B, le_rfl, fun θ k _ _ h a ha => ?_⟩
    rw [Nat.le_zero.1 ha]; exact h
  | succ n ih =>
    intro B hB
    obtain ⟨R, hR, H⟩ := ih (2 * (B * B) + B) (by nlinarith)
    have hBB : B ≤ 2 * (B * B) + B := by nlinarith
    refine ⟨R, hBB.trans hR, fun θ k h0 h1 h2 a ha => ?_⟩
    rcases a with _ | a
    · exact h2.trans (hBB.trans hR)
    · have h3 := high k θ
      have h4 := mul_le_mul h2 h1 (abs_nonneg _) (by linarith)
      have := H θ (k + 1) (h1.trans hBB) (h2.trans hBB)
        (by change |X (k + 3) θ| ≤ _; linarith) a (by omega)
      rwa [show k + 2 + (a + 1) = k + 1 + 2 + a by ring]

lemma next (x t r I : ℝ) (hI : x ^ 2 + t ^ 2 + r ^ 2 - 2 * x * t * r - 1 = I) (h1 : I ≤ 9 / 16)
    (hx : 3 < |x|) (hr : |r| ≤ 3) : 214 / 100 < |2 * x * t - r| := by
  have ab := abs_mul x t
  have t0 := abs_nonneg t
  rcases lt_or_ge 1 |t| with ht | ht
  · have h := abs_sub_abs_le_abs_sub (2 * x * t) r
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ab] at h
    rw [mul_assoc]; nlinarith
  · have hx2 : 9 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith
    have e : (x * t - r) ^ 2 = I - (x ^ 2 - 1) * (1 - t ^ 2) := by rw [← hI]; ring
    have p := mul_nonneg (by linarith : 0 ≤ x ^ 2 - 1) (by linarith : 0 ≤ 1 - t ^ 2)
    have h3 : |x * t - r| ≤ 3 / 4 := abs_le_of_sq_le_sq (by rw [e]; linarith) (by norm_num)
    have h4 : 119 / 128 ≤ t ^ 2 := by nlinarith [sq_nonneg (x * t - r)]
    have h5 : 964 / 1000 < |t| := by
      by_contra hc
      rw [← sq_abs] at h4
      nlinarith [not_lt.1 hc]
    have h := abs_sub_abs_le_abs_sub (x * t) (-(x * t - r))
    rw [abs_neg, ab, show x * t - -(x * t - r) = 2 * x * t - r by ring] at h
    nlinarith

lemma start (θ : ℝ) : |X 0 θ| ≤ 3 ∧ |X 1 θ| ≤ 3 ∧ |X 2 θ| ≤ 3 := by
  have h := abs_le.1 (Real.abs_cos_le_one θ)
  have h2 : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  have h3 := sq_nonneg (Real.cos θ)
  rw [X_zero_eq, X_one_eq, X_two_eq]
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

lemma Iv_le (θ : ℝ) : Iv θ ≤ 9 / 16 := by
  unfold Iv; linarith [Real.sin_sq_le_one θ]

/-- Escape: what follows the first value above 3. -/
theorem first_exceed : ∃ R₂ : ℝ, 4 ≤ R₂ ∧ ∀ (θ : ℝ) (m : ℕ), (∀ i < m, |X i θ| ≤ 3) →
    3 < |X m θ| → 3 ≤ m ∧ 9 < |X (m + 2) θ| ∧ (∀ a, 4 ≤ a → 115 ≤ |X (m + a) θ|) ∧
      ∀ a ≤ 7, |X (m + a) θ| ≤ R₂ := by
  obtain ⟨R, hR, H⟩ := up 8 4 (by norm_num)
  refine ⟨R, hR, fun θ m hm hx => ?_⟩
  obtain ⟨s0, s1, s2⟩ := start θ
  have h3 : 3 ≤ m := by
    by_contra hc
    have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl | rfl <;> linarith
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have b0 := hm n (by omega)
  have b1 := hm (n + 1) (by omega)
  have b2 := hm (n + 2) (by omega)
  have hG := O.Gi_pt (n + 2) θ
  change X (n + 3) θ ^ 2 + X (n + 2) θ ^ 2 + X (n + 1) θ ^ 2 -
    2 * X (n + 3) θ * X (n + 2) θ * X (n + 1) θ - 1 = Iv θ at hG
  have hy := next _ _ _ _ hG (Iv_le θ) hx b1
  have e4 : X (n + 4) θ = 2 * X (n + 3) θ * X (n + 2) θ - X (n + 1) θ := O.X_rec (n + 1) θ
  rw [← e4] at hy
  have l5 : 2 * (|X (n + 4) θ| * |X (n + 3) θ|) - |X (n + 2) θ| ≤ |X (n + 5) θ| := low (n + 2) θ
  have l6 : 2 * (|X (n + 5) θ| * |X (n + 4) θ|) - |X (n + 3) θ| ≤ |X (n + 6) θ| := low (n + 3) θ
  have l7 : 2 * (|X (n + 6) θ| * |X (n + 5) θ|) - |X (n + 4) θ| ≤ |X (n + 7) θ| := low (n + 4) θ
  have c5 : 98 / 10 < |X (n + 5) θ| := by nlinarith
  have d1 : |X (n + 3) θ| ≤ |X (n + 5) θ| := by nlinarith
  have d2 : |X (n + 4) θ| ≤ |X (n + 5) θ| := by nlinarith
  have c6 : 3 * |X (n + 5) θ| ≤ |X (n + 6) θ| := by nlinarith
  have c7 : 5 * |X (n + 6) θ| ≤ |X (n + 7) θ| := by nlinarith
  refine ⟨h3, by change 9 < |X (n + 5) θ|; linarith, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, a = 4 + j := ⟨a - 4, by omega⟩
    have g := grow θ j (n + 5) (by change _ ≤ |X (n + 6) θ|; linarith)
      (by change |X (n + 6) θ| ≤ |X (n + 7) θ|; linarith)
      (by change _ ≤ |X (n + 6) θ|; linarith)
    rw [show n + 3 + (4 + j) = n + 5 + 2 + j by ring]
    refine le_trans ?_ g
    change 115 ≤ |X (n + 7) θ| * 2 ^ j
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  · have := H θ n (by linarith) (by linarith) (by linarith) (a + 1) (by omega)
    rwa [show n + 3 + a = n + 2 + (a + 1) by ring]

/-- Escape at angles with small sine. -/
theorem big_cos : ∃ a₁ : ℕ, 4 ≤ a₁ ∧ ∀ θ : ℝ, Real.sin θ ^ 2 < 25 / 169 →
    ∀ a, a₁ ≤ a → 115 ≤ |X a θ| := by
  refine ⟨10, by norm_num, fun θ hs a ha => ?_⟩
  have h := Real.cos_sq_add_sin_sq θ
  have c1 := Real.abs_cos_le_one θ
  have c0 : 12 / 13 < |Real.cos θ| := by
    by_contra hc
    have := sq_abs (Real.cos θ)
    nlinarith [not_lt.1 hc, abs_nonneg (Real.cos θ)]
  have x0 : |X 0 θ| = 5 / 3 * |Real.cos θ| := by
    rw [X_zero_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3)]
  have x1 : |X 1 θ| = 13 / 12 * |Real.cos θ| := by
    rw [X_one_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 12)]
  have x2 : 65 / 18 * |Real.cos θ| ^ 2 - 5 / 4 ≤ |X 2 θ| := by
    rw [X_two_eq, sq_abs]; exact le_abs_self _
  have y1 : 1 < |X 1 θ| := by rw [x1]; linarith
  have y2 : 18 / 10 < |X 2 θ| := by nlinarith
  have y02 : |X 0 θ| ≤ |X 2 θ| := by rw [x0]; nlinarith
  have l3 := low 0 θ
  have l4 := low 1 θ
  simp only [Nat.zero_add, Nat.reduceAdd] at l3 l4
  have y3 : |X 2 θ| ≤ |X 3 θ| := by nlinarith
  have y12 : |X 1 θ| ≤ |X 2 θ| := by linarith
  have y4 : |X 3 θ| ≤ |X 4 θ| := by nlinarith
  obtain ⟨j, rfl⟩ : ∃ j, a = 10 + j := ⟨a - 10, by omega⟩
  have g := grow θ (6 + j) 2 y3 y4 (by linarith)
  rw [show 10 + j = 2 + 2 + (6 + j) by ring]
  refine le_trans ?_ g
  have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h4 : 18 / 10 < |X (2 + 2) θ| := by change _ < |X 4 θ|; linarith
  rw [pow_add]; nlinarith

theorem pt_start {θ : ℝ} (h : 25 / 169 ≤ Real.sin θ ^ 2) : pt 0 θ ∈ Box 3 ∧ pt 1 θ ∈ Box 3 := by
  obtain ⟨s0, s1, s2⟩ := start θ
  have hI := Iv_le θ
  have hI' : 9 / 160 ≤ Iv θ := by unfold Iv; linarith
  refine ⟨⟨s1, s0, ?_, ?_, ?_⟩, ⟨s2, s1, s0, ?_, ?_⟩⟩
  · change |(5 / 4 : ℝ)| ≤ 3
    rw [abs_of_pos (by norm_num)]; norm_num
  all_goals rw [O.Gi_pt]; assumption

end A1

namespace A2

lemma seq_small (u : ℕ → ℝ) (h1 : ∀ i, 1 ≤ u i) (h4 : ∀ i, u i ≤ 4)
    (h : ∀ i, 2 * (u (i + 2) * u (i + 1)) - u i ≤ u (i + 3)) :
    ∃ i, u (i + 1) ≤ 11 / 10 ∧ u (i + 2) ≤ 11 / 10 ∧ u (i + 3) ≤ 11 / 10 := by
  have st (i : ℕ) : (u (i + 2) - u i) + (u (i + 1) + u (i + 2) - 2) ≤ u (i + 3) - u (i + 1) := by
    nlinarith [h i, mul_nonneg (sub_nonneg.2 (h1 (i + 1))) (sub_nonneg.2 (h1 (i + 2)))]
  have mono : Monotone fun i => u (i + 2) - u i := monotone_nat_of_le_succ fun i => by
    change u (i + 2) - u i ≤ u (i + 3) - u (i + 1)
    linarith [st i, h1 (i + 1), h1 (i + 2)]
  have neg (i : ℕ) : u (i + 2) - u i ≤ 0 := by
    by_contra hc
    have hc := not_le.1 hc
    have lin (j : ℕ) : u i + j * (u (i + 2) - u i) ≤ u (i + 2 * j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have m := mono (show i ≤ i + 2 * j by omega)
        change u (i + 2) - u i ≤ u (i + 2 * j + 2) - u (i + 2 * j) at m
        rw [show i + 2 * (j + 1) = i + 2 * j + 2 by ring]
        push_cast; linarith
    obtain ⟨j, hj⟩ := exists_nat_gt (4 / (u (i + 2) - u i))
    rw [div_lt_iff₀ hc] at hj
    linarith [lin j, h4 (i + 2 * j), h1 i]
  by_contra! hcon
  have big (i : ℕ) : 1 / 10 ≤ u (i + 1) + u (i + 2) - 2 := by
    by_contra hc
    have hc := not_le.1 hc
    have n := neg (i + 1)
    change u (i + 3) - u (i + 1) ≤ 0 at n
    have := hcon i (by linarith [h1 (i + 2)]) (by linarith [h1 (i + 1)])
    linarith [h1 (i + 2)]
  have sum (n : ℕ) : u 2 - u 0 + n * (1 / 10) ≤ u (n + 2) - u n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := st n
      rw [show n + 1 + 2 = n + 3 by ring]
      push_cast; linarith [big n]
  have s := sum 31
  have n := neg 31
  have a := h1 2
  have b := h4 0
  norm_num at s n; linarith

lemma Gi_small (a b c : ℝ) (ha : 1 ≤ |a|) (hb : 1 ≤ |b|) (hc : 1 ≤ |c|) (ha' : |a| ≤ 11 / 10)
    (hb' : |b| ≤ 11 / 10) (hc' : |c| ≤ 11 / 10) (h : 9 / 160 ≤ Gi (a, b, c))
    (h' : Gi (a, b, c) ≤ 9 / 16) : False := by
  change 9 / 160 ≤ a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b * c - 1 at h
  change a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b * c - 1 ≤ 9 / 16 at h'
  have e : |a * b * c| = |a| * |b| * |c| := by rw [abs_mul, abs_mul]
  rw [← sq_abs a, ← sq_abs b, ← sq_abs c] at h h'
  obtain ⟨x, hx⟩ : ∃ x, |a| = 1 + x := ⟨|a| - 1, by ring⟩
  obtain ⟨y, hy⟩ : ∃ y, |b| = 1 + y := ⟨|b| - 1, by ring⟩
  obtain ⟨z, hz⟩ : ∃ z, |c| = 1 + z := ⟨|c| - 1, by ring⟩
  rw [hx] at ha ha' h h' e
  rw [hy] at hb hb' h h' e
  rw [hz] at hc hc' h h' e
  have x0 : 0 ≤ x := by linarith
  have y0 : 0 ≤ y := by linarith
  have z0 : 0 ≤ z := by linarith
  rcases le_total 0 (a * b * c) with hp | hp
  · rw [abs_of_nonneg hp] at e
    have e2 : 2 * a * b * c = 2 * ((1 + x) * (1 + y) * (1 + z)) := by rw [← e]; ring
    rw [e2] at h
    have q1 := mul_nonneg x0 y0
    have q2 := mul_nonneg x0 z0
    have q3 := mul_nonneg y0 z0
    have q4 := mul_nonneg q1 z0
    have r1 : x ^ 2 ≤ 1 / 100 := by nlinarith
    have r2 : y ^ 2 ≤ 1 / 100 := by nlinarith
    have r3 : z ^ 2 ≤ 1 / 100 := by nlinarith
    nlinarith
  · have e2 : 2 * a * b * c = 2 * (a * b * c) := by ring
    rw [e2] at h'
    nlinarith

/-- No bounded orbit of the box has all its values at least 1 in modulus. -/
theorem some_small (p : V3) (h : ∀ i, tm^[i] p ∈ Box 4) : ∃ i, |(tm^[i] p).2.1| < 1 := by
  by_contra! hc
  have s (i : ℕ) : tm^[i + 1] p = tm (tm^[i] p) := Function.iterate_succ_apply' tm i p
  have a1 (i : ℕ) : (tm^[i + 1] p).2.1 = (tm^[i] p).1 := by rw [s]; rfl
  have a2 (i : ℕ) : (tm^[i + 1] p).2.2 = (tm^[i] p).2.1 := by rw [s]; rfl
  have a3 (i : ℕ) : (tm^[i + 3] p).2.1 =
      2 * (tm^[i + 2] p).2.1 * (tm^[i + 1] p).2.1 - (tm^[i] p).2.1 := by
    rw [a1 (i + 2), a1 (i + 1), ← a2 i, s (i + 1)]; rfl
  obtain ⟨i, h1, h2, h3⟩ := seq_small (fun i => |(tm^[i] p).2.1|) hc (fun i => (h i).2.1)
    (fun i => by
      have g := abs_sub_abs_le_abs_sub (2 * (tm^[i + 2] p).2.1 * (tm^[i + 1] p).2.1)
        (tm^[i] p).2.1
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at g
      change 2 * (|(tm^[i + 2] p).2.1| * |(tm^[i + 1] p).2.1|) - |(tm^[i] p).2.1| ≤
        |(tm^[i + 3] p).2.1|
      rw [a3]; linarith)
  have e : tm^[i + 2] p = ((tm^[i + 3] p).2.1, (tm^[i + 2] p).2.1, (tm^[i + 1] p).2.1) := by
    rw [a1 (i + 2), ← a2 (i + 1)]
  have b := (h (i + 2)).2.2.2
  rw [e] at b
  exact Gi_small _ _ _ (hc _) (hc _) (hc _) h3 h2 h1 b.1 b.2

lemma tm_cont : Continuous tm := by unfold tm; fun_prop
lemma Gi_cont : Continuous Gi := by unfold Gi; fun_prop

lemma box_closed (R : ℝ) : IsClosed (Box R) := by
  have c1 : Continuous fun p : V3 => |p.1| := continuous_fst.abs
  have c2 : Continuous fun p : V3 => |p.2.1| := (continuous_fst.comp continuous_snd).abs
  have c3 : Continuous fun p : V3 => |p.2.2| := (continuous_snd.comp continuous_snd).abs
  exact (isClosed_le c1 continuous_const).inter ((isClosed_le c2 continuous_const).inter
    ((isClosed_le c3 continuous_const).inter ((isClosed_le continuous_const Gi_cont).inter
      (isClosed_le Gi_cont continuous_const))))

lemma box_compact (R : ℝ) : IsCompact (Box R) := by
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
    IsCompact (Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))).of_isClosed_subset
    (box_closed R) fun p hp => ?_
  exact ⟨abs_le.1 hp.1, abs_le.1 hp.2.1, abs_le.1 hp.2.2.1⟩

/-- Every window of bounded length has a middle coordinate well inside `[-1, 1]`. -/
theorem good_index : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ ∀ p : V3,
    (∀ i ≤ m₀, tm^[i] p ∈ Box 4) → ∃ i < m₀, |(tm^[i] p).2.1| ≤ 1 - c₀ := by
  by_contra! hcon
  let K : ℕ → Set V3 := fun m => ⋂ i : ℕ, ⋂ _ : i ≤ m,
    (tm^[i]) ⁻¹' (Box 4 ∩ {q : V3 | 1 - 1 / ((m : ℝ) + 2) ≤ |q.2.1|})
  have mem (m : ℕ) (p : V3) : p ∈ K m ↔ ∀ i ≤ m,
      tm^[i] p ∈ Box 4 ∧ 1 - 1 / ((m : ℝ) + 2) ≤ |(tm^[i] p).2.1| := by
    simp only [K, Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
  have c2 : Continuous fun p : V3 => |p.2.1| := (continuous_fst.comp continuous_snd).abs
  have cl (m : ℕ) : IsClosed (K m) := isClosed_iInter fun i => isClosed_iInter fun _ =>
    ((box_closed 4).inter (isClosed_le continuous_const c2)).preimage (tm_cont.iterate i)
  have dec (m : ℕ) : K (m + 1) ⊆ K m := fun p hp => by
    rw [mem] at hp ⊢
    intro i hi
    refine ⟨(hp i (by omega)).1, le_trans ?_ (hp i (by omega)).2⟩
    have : 1 / (((m + 1 : ℕ) : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    linarith
  have ne (m : ℕ) : (K m).Nonempty := by
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    obtain ⟨p, hp, hq⟩ := hcon (m + 1) (by omega) (1 / ((m : ℝ) + 2)) (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith)
    exact ⟨p, (mem m p).2 fun i hi => ⟨hp i (by omega), (hq i (by omega)).le⟩⟩
  have c0 : IsCompact (K 0) := (box_compact 4).of_isClosed_subset (cl 0) fun p hp =>
    ((mem 0 p).1 hp 0 le_rfl).1
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K dec ne c0 cl
  have hp (m : ℕ) := (mem m p).1 (Set.mem_iInter.1 hp m)
  obtain ⟨i, hi⟩ := some_small p fun i => (hp i i le_rfl).1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hi)
  have h1 := (hp (max i n) i (le_max_left _ _)).2
  have h2 : 1 / (((max i n : ℕ) : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by
      have : (n : ℝ) ≤ ((max i n : ℕ) : ℝ) := by exact_mod_cast le_max_right i n
      linarith)
  linarith

end A2
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace A1

theorem good_three {θ : ℝ} {k : ℕ} (h : Good θ k) (i : ℕ) (hi : i + 1 ≤ k) : |X i θ| ≤ 3 := by
  obtain ⟨R₂, -, H⟩ := first_exceed
  by_contra hc
  classical
  have ex : ∃ n, 3 < |X n θ| := ⟨i, not_le.1 hc⟩
  have h1 := Nat.find_spec ex
  have h2 : Nat.find ex ≤ i := Nat.find_min' ex (not_le.1 hc)
  have h3 := (H θ (Nat.find ex) (fun j hj => not_lt.1 (Nat.find_min ex hj)) h1).2.1
  have h4 := (h.2 (Nat.find ex + 1) (by omega)).1
  change |X (Nat.find ex + 2) θ| ≤ 4 at h4
  linarith

end A1
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace A1

theorem kstar : ∃ ks : ℕ, ∀ (θ : ℝ) (k : ℕ), ks ≤ k → Good θ k → 25 / 169 ≤ Real.sin θ ^ 2 := by
  obtain ⟨a₁, -, H⟩ := big_cos
  refine ⟨a₁, fun θ k hk h => ?_⟩
  by_contra hc
  have h1 := H θ (not_le.1 hc) k hk
  have h2 : |X k θ| ≤ 4 := by
    cases k with
    | zero => exact (h.2 0 le_rfl).2.1
    | succ k => exact (h.2 (k + 1) le_rfl).2.1
  linarith

end A1
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open Finset
namespace QX
namespace A3

lemma mat_mul (M N : Mob) : mat (M.mul N) = mat M * mat N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mat, Mob.mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue] <;>
    apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

lemma mat_det (M : Mob) : (mat M).det = ((M.det : ℝ) : ℂ) := by
  rw [mat, Matrix.det_fin_two_of]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Mob.det,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring

lemma Mk_succ (k : ℕ) (θ : ℝ) : Mk (k + 2) θ = Mk k θ * Mk (k + 1) θ := by
  unfold Mk; rw [← mat_mul]; rfl

lemma Mk_det (k : ℕ) (θ : ℝ) : (Mk k θ).det = 1 := by
  unfold Mk
  rw [mat_det, (QWUpper.MM_det (Real.cos_sq_add_sin_sq θ) k).1, Complex.ofReal_one]

lemma val_lb_succ (s : Bool) (k : ℕ) : val (lb s (k + 1)) = -val (lb s k) := by
  unfold lb val
  rw [Nat.bodd_succ]
  cases s <;> cases k.bodd <;> simp

lemma val_sq (b : Bool) : val b ^ 2 = 1 := by cases b <;> norm_num [val]

lemma Iv_nonneg (θ : ℝ) : 0 ≤ Iv θ := by unfold Iv; positivity

lemma nu_pt (k : ℕ) (θ : ℝ) : nu (pt k θ) = nu (pt 0 θ) := by
  unfold nu; rw [O.Gi_pt, O.Gi_pt]

lemma nu_sq {p : V3} (h : 0 ≤ Gi p) : nu p ^ 2 = Gi p / (1 + Gi p) := by
  unfold nu; exact Real.sq_sqrt (by positivity)

/-- the real relations between the entries at three consecutive levels -/
lemma red_real {s : Bool} {θ : ℝ} {E : Matrix (Fin 2) (Fin 2) ℂ} {b c : ℕ → ℝ}
    (h : Red s θ E b c) (k : ℕ) :
    (X k θ * (1 + val (lb s k) * nu (pt 0 θ))) * (X k θ * (1 - val (lb s k) * nu (pt 0 θ))) -
      b k * c k = 1 ∧
    X (k + 2) θ * (1 + val (lb s k) * nu (pt 0 θ)) =
      (X k θ * (1 + val (lb s k) * nu (pt 0 θ))) * (X (k + 1) θ * (1 - val (lb s k) * nu (pt 0 θ)))
        + b k * c (k + 1) ∧
    b (k + 2) = (X k θ * (1 + val (lb s k) * nu (pt 0 θ))) * b (k + 1) +
      b k * (X (k + 1) θ * (1 + val (lb s k) * nu (pt 0 θ))) ∧
    c (k + 2) = c k * (X (k + 1) θ * (1 - val (lb s k) * nu (pt 0 θ))) +
      (X k θ * (1 - val (lb s k) * nu (pt 0 θ))) * c (k + 1) ∧
    X (k + 2) θ * (1 - val (lb s k) * nu (pt 0 θ)) = c k * b (k + 1) +
      (X k θ * (1 - val (lb s k) * nu (pt 0 θ))) *
        (X (k + 1) θ * (1 + val (lb s k) * nu (pt 0 θ))) := by
  obtain ⟨hE, H⟩ := h
  have hu : IsUnit E.det := by rw [hE]; exact isUnit_one
  have h0 := H k
  have h1 := H (k + 1)
  have h2 := H (k + 2)
  have v1 := val_lb_succ s k
  have v2 : val (lb s (k + 2)) = val (lb s k) := by rw [val_lb_succ, val_lb_succ, neg_neg]
  rw [v1] at h1
  rw [v2] at h2
  constructor
  · have d := congrArg Matrix.det h0
    rw [Matrix.det_mul, Matrix.det_mul, Mk_det, hE, one_mul, one_mul, Matrix.det_fin_two_of] at d
    have d' := d.symm
    exact_mod_cast d'
  · rw [Mk_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h0, Matrix.mul_assoc] at h2
    have e := congrArg (fun Z => E⁻¹ * Z) h2
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul] at e
    have e00 := congrFun (congrFun e 0) 0
    have e01 := congrFun (congrFun e 0) 1
    have e10 := congrFun (congrFun e 1) 0
    have e11 := congrFun (congrFun e 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at e00 e01 e10 e11
    norm_cast at e00 e01 e10 e11
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Recursion of the off-diagonal entries. -/
theorem red_rec {s : Bool} {θ : ℝ} {E : Matrix (Fin 2) (Fin 2) ℂ} {b c : ℕ → ℝ}
    (h : Red s θ E b c) (k : ℕ) :
    b (k + 2) = (1 - val (lb s (k + 1)) * nu (pt 0 θ)) * (X (k + 1) θ * b k + X k θ * b (k + 1)) ∧
    c (k + 2) = (1 + val (lb s (k + 1)) * nu (pt 0 θ)) * (X (k + 1) θ * c k + X k θ * c (k + 1)) := by
  obtain ⟨-, -, h1, h2, -⟩ := red_real h k
  rw [val_lb_succ]
  constructor
  · rw [h1]; ring
  · rw [h2]; ring

/-- Products of the off-diagonal entries. -/
theorem red_mul {s : Bool} {θ : ℝ} {E : Matrix (Fin 2) (Fin 2) ℂ} {b c : ℕ → ℝ}
    (h : Red s θ E b c) (k : ℕ) :
    b (k + 1) * c (k + 1) = h11 (pt (k + 1) θ) ∧
    b (k + 1) * c k = h12 (lb s (k + 1)) (pt (k + 1) θ) ∧
    b k * c (k + 1) = h21 (lb s (k + 1)) (pt (k + 1) θ) ∧
    b k * c k = h22 (pt (k + 1) θ) := by
  obtain ⟨d0, h1, -, -, h2⟩ := red_real h k
  obtain ⟨d1, -⟩ := red_real h (k + 1)
  have g : 0 ≤ Gi (pt (k + 1) θ) := by rw [O.Gi_pt]; exact Iv_nonneg θ
  have n := nu_sq g
  have w : (1 : ℝ) + Gi (pt (k + 1) θ) ≠ 0 := by positivity
  have n' : (1 + Gi (pt (k + 1) θ))⁻¹ = 1 - nu (pt 0 θ) ^ 2 := by
    rw [← nu_pt (k + 1), n]; field_simp; ring
  have v := val_sq (lb s k)
  rw [val_lb_succ] at d1
  unfold h11 h12 h21 h22
  simp only [div_eq_mul_inv, n', nu_pt (k + 1) θ, val_lb_succ]
  change _ = X (k + 1) θ ^ 2 * _ - 1 ∧ _ = X (k + 2) θ - X (k + 1) θ * X k θ * _ + _ * _ * X (k + 2) θ ∧
    _ = X (k + 2) θ - X (k + 1) θ * X k θ * _ - _ * _ * X (k + 2) θ ∧ _ = X k θ ^ 2 * _ - 1
  generalize val (lb s k) = σ at *
  generalize nu (pt 0 θ) = ν at *
  generalize X k θ = x at *
  generalize X (k + 1) θ = y at *
  generalize X (k + 2) θ = z at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -d1 - y ^ 2 * ν ^ 2 * v
  · linear_combination -h2 + x * y * ν ^ 2 * v
  · linear_combination -h1 + x * y * ν ^ 2 * v
  · linear_combination -d0 - x ^ 2 * ν ^ 2 * v

/-- Exchange of the two frame vectors reverses the label. -/
theorem flip {s : Bool} {θ : ℝ} {E : Matrix (Fin 2) (Fin 2) ℂ} {b c : ℕ → ℝ}
    (h : Red s θ E b c) :
    Red (!s) θ (E * !![0, 1; -1, 0]) (fun k => -c k) (fun k => -b k) := by
  obtain ⟨hE, H⟩ := h
  refine ⟨?_, fun k => ?_⟩
  · rw [Matrix.det_mul, hE, Matrix.det_fin_two_of]; ring
  · have v : val (lb (!s) k) = -val (lb s k) := by
      unfold lb val; cases s <;> cases k.bodd <;> simp
    rw [← Matrix.mul_assoc, H k, Matrix.mul_assoc, Matrix.mul_assoc, v]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
        Fin.mk_one, Fin.isValue] <;> push_cast <;> ring

/-- The matrix `H` has determinant 0 and is not 0. -/
theorem hn_pos (s : Bool) (p : V3) (h : 0 < Gi p) :
    h11 p * h22 p = h12 s p * h21 s p ∧ 0 < hn s p := by
  have w : (0 : ℝ) < 1 + Gi p := by linarith
  have n := nu_sq h.le
  have v := val_sq s
  have np : 0 < nu p := Real.sqrt_pos.2 (by positivity)
  constructor
  · have e : h12 s p * h21 s p = (p.1 - p.2.1 * p.2.2 / (1 + Gi p)) ^ 2 -
        Gi p / (1 + Gi p) * p.1 ^ 2 := by
      unfold h12 h21; rw [← n]; linear_combination -(nu p ^ 2 * p.1 ^ 2) * v
    have g : Gi p = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 2 * p.1 * p.2.1 * p.2.2 - 1 := rfl
    rw [e]; unfold h11 h22
    generalize Gi p = G at *
    field_simp
    linear_combination (1 + G) * g
  · by_contra hc
    unfold hn at hc
    have a1 : h11 p = 0 := by
      by_contra q; have := sq_pos_of_ne_zero q
      nlinarith [sq_nonneg (h12 s p), sq_nonneg (h21 s p), sq_nonneg (h22 p)]
    have a2 : h12 s p = 0 := by
      by_contra q; have := sq_pos_of_ne_zero q
      nlinarith [sq_nonneg (h11 p), sq_nonneg (h21 s p), sq_nonneg (h22 p)]
    have a3 : h21 s p = 0 := by
      by_contra q; have := sq_pos_of_ne_zero q
      nlinarith [sq_nonneg (h11 p), sq_nonneg (h12 s p), sq_nonneg (h22 p)]
    have a4 : h22 p = 0 := by
      by_contra q; have := sq_pos_of_ne_zero q
      nlinarith [sq_nonneg (h11 p), sq_nonneg (h12 s p), sq_nonneg (h21 s p)]
    unfold h12 at a2
    unfold h21 at a3
    have v0 : val s ≠ 0 := by intro q; rw [q] at v; norm_num at v
    have x0 : p.1 = 0 := by
      have : val s * nu p * p.1 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero v0 np.ne')
    have y0 : p.2.1 * p.2.2 = 0 := by
      have : p.2.1 * p.2.2 / (1 + Gi p) = 0 := by rw [x0] at a2; linarith
      exact (div_eq_zero_iff.1 this).resolve_right w.ne'
    unfold h11 at a1
    unfold h22 at a4
    rcases mul_eq_zero.1 y0 with q | q
    · rw [q] at a1; norm_num at a1
    · rw [q] at a4; norm_num at a4

end A3
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open Finset
namespace QX
namespace A3

/-- two vectors with prescribed products -/
lemma exists_mn (y1 y2 y3 κ : ℝ) (hκ : 0 < κ) (h : κ ^ 2 + y1 ^ 2 = y2 ^ 2 + y3 ^ 2) :
    ∃ m n : ℂ, m.re * n.re + m.im * n.im = y1 / (2 * κ) ∧ m.im * n.re - m.re * n.im = -1 / 2 ∧
      m.re * n.re - m.im * n.im = -(y2 / (2 * κ)) ∧ m.re * n.im + m.im * n.re = -(y3 / (2 * κ)) ∧
      ‖m‖ ^ 2 = κ ^ 2 + y1 ^ 2 ∧ ‖n‖ = 1 / (2 * κ) := by
  have nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hq : (⟨y2, y3⟩ : ℂ) ≠ 0 := by
    intro q
    have a := congrArg Complex.re q
    have b := congrArg Complex.im q
    simp only [Complex.zero_re, Complex.zero_im] at a b
    rw [a, b] at h; nlinarith [sq_nonneg y1, pow_pos hκ 2]
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (Complex.I * ⟨κ, y1⟩ / ⟨y2, y3⟩ : ℂ)
    (show 0 < 2 by norm_num)
  have nq : 0 < ‖(⟨y2, y3⟩ : ℂ)‖ := norm_pos_iff.2 hq
  have nn : ‖(⟨κ, y1⟩ : ℂ)‖ = ‖(⟨y2, y3⟩ : ℂ)‖ := by
    have : ‖(⟨κ, y1⟩ : ℂ)‖ ^ 2 = ‖(⟨y2, y3⟩ : ℂ)‖ ^ 2 := by rw [nsq, nsq]; exact h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have nu1 : ‖u‖ ^ 2 = 1 := by
    rw [← norm_pow, hu, norm_div, norm_mul, Complex.norm_I, one_mul, nn, div_self nq.ne']
  have nu2 : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 nu1
  have nu3 := nu1
  rw [nsq] at nu3
  have hu' : u ^ 2 * ⟨y2, y3⟩ = Complex.I * ⟨κ, y1⟩ := by rw [hu, div_mul_cancel₀ _ hq]
  have r1 := congrArg Complex.re hu'
  have r2 := congrArg Complex.im hu'
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at r1 r2
  refine ⟨⟨y2, y3⟩ * u, ⟨-u.re / (2 * κ), u.im / (2 * κ)⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Complex.mul_re, Complex.mul_im]
    field_simp; linear_combination -r1
  · simp only [Complex.mul_re, Complex.mul_im]
    field_simp; linear_combination -r2
  · simp only [Complex.mul_re, Complex.mul_im]
    field_simp; linear_combination -y2 * nu3
  · simp only [Complex.mul_re, Complex.mul_im]
    field_simp; linear_combination -y3 * nu3
  · rw [norm_mul, nu2, mul_one, nsq]; exact h.symm
  · have : ‖(⟨-u.re / (2 * κ), u.im / (2 * κ)⟩ : ℂ)‖ ^ 2 = (1 / (2 * κ)) ^ 2 := by
      rw [nsq]; field_simp; linear_combination nu3
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

/-- the matrix with columns `(m, i m*)`, `(n, i n*)` -/
noncomputable def EE (m n : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![m, n; ⟨m.im, m.re⟩, ⟨n.im, n.re⟩]

lemma EE_det {m n : ℂ} (h : m.im * n.re - m.re * n.im = -1 / 2) : (EE m n).det = 1 := by
  rw [EE, Matrix.det_fin_two_of]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im]
  · linear_combination -2 * h
  · ring

lemma EE_conj (M : Mob) {m n : ℂ} (h : m.im * n.re - m.re * n.im = -1 / 2) :
    mat M * EE m n = EE m n *
      !![((M.a - 2 * (M.b * (m.re * n.re + m.im * n.im) + M.c * (m.re * n.re - m.im * n.im) +
            M.d * (m.re * n.im + m.im * n.re)) : ℝ) : ℂ),
         ((-2 * (M.b * (n.re ^ 2 + n.im ^ 2) + M.c * (n.re ^ 2 - n.im ^ 2) +
            2 * M.d * (n.re * n.im)) : ℝ) : ℂ);
         ((2 * (M.b * (m.re ^ 2 + m.im ^ 2) + M.c * (m.re ^ 2 - m.im ^ 2) +
            2 * M.d * (m.re * m.im)) : ℝ) : ℂ),
         ((M.a + 2 * (M.b * (m.re * n.re + m.im * n.im) + M.c * (m.re * n.re - m.im * n.im) +
            M.d * (m.re * n.im + m.im * n.re)) : ℝ) : ℂ)] := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨m1, m2⟩ := m
  obtain ⟨n1, n2⟩ := n
  simp only at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mat, EE, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue] <;>
    apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
  · linear_combination (2 * (-b * m2 + c * m2 - d * m1)) * h
  · linear_combination (2 * (b * m1 + c * m1 + d * m2)) * h
  · linear_combination (2 * (-b * n2 + c * n2 - d * n1)) * h
  · linear_combination (2 * (b * n1 + c * n1 + d * n2)) * h
  · linear_combination (2 * (b * m1 + c * m1 + d * m2)) * h
  · linear_combination (2 * (-b * m2 + c * m2 - d * m1)) * h
  · linear_combination (2 * (b * n1 + c * n1 + d * n2)) * h
  · linear_combination (2 * (-b * n2 + c * n2 - d * n1)) * h

lemma EE_inv {m n : ℂ} (h : m.im * n.re - m.re * n.im = -1 / 2) :
    (EE m n)⁻¹ = !![⟨n.im, n.re⟩, -n; -⟨m.im, m.re⟩, m] := by
  rw [Matrix.inv_def, EE_det h, Ring.inverse_one, one_smul, EE, Matrix.adjugate_fin_two_of]

lemma norm_swap (m : ℂ) : ‖(⟨m.im, m.re⟩ : ℂ)‖ = ‖m‖ := by
  have : ‖(⟨m.im, m.re⟩ : ℂ)‖ ^ 2 = ‖m‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma zz_norm (θ : ℝ) : ‖zz 0 θ‖ = 1 := by
  unfold zz; rw [Complex.norm_exp]; norm_num

lemma src_ge {x y z : ℂ} (h : ‖x‖ = ‖y‖) (hz : ‖z‖ = 1) :
    ‖y‖ / 3 ≤ ‖x * (5 / 3 * z) + y * (4 / 3)‖ := by
  have a : ‖x * (5 / 3 * z)‖ = ‖y‖ * (5 / 3) := by
    rw [norm_mul, norm_mul, hz, h]; norm_num
  have b : ‖y * (4 / 3)‖ = ‖y‖ * (4 / 3) := by rw [norm_mul]; norm_num
  have t := norm_sub_norm_le (x * (5 / 3 * z)) (-(y * (4 / 3)))
  rw [norm_neg, sub_neg_eq_add, a, b] at t
  linarith

/-- the functional `tr (Y M) / 2` of a traceless `Y` -/
def Lam (y1 y2 y3 : ℝ) (M : Mob) : ℝ := -y1 * M.b + y2 * M.c + y3 * M.d

lemma Lam_rec (y1 y2 y3 : ℝ) (M N : Mob) (hN : N.det = 1) :
    Lam y1 y2 y3 (N.mul (M.mul N)) = 2 * (M.mul N).a * Lam y1 y2 y3 N + Lam y1 y2 y3 M := by
  have e : Lam y1 y2 y3 (N.mul (M.mul N)) =
      2 * (M.mul N).a * Lam y1 y2 y3 N + N.det * Lam y1 y2 y3 M := by
    simp only [Lam, Mob.mul, Mob.det]; ring
  rw [e, hN, one_mul]

lemma Lam_all (s : Bool) (θ y1 y2 y3 : ℝ)
    (h0 : Lam y1 y2 y3 (MM (Real.cos θ) (Real.sin θ) 0) = val s * X 0 θ)
    (h1 : Lam y1 y2 y3 (MM (Real.cos θ) (Real.sin θ) 1) = -val s * X 1 θ)
    (h2 : Lam y1 y2 y3 (MM (Real.cos θ) (Real.sin θ) 2) = val s * X 2 θ) (k : ℕ) :
    Lam y1 y2 y3 (MM (Real.cos θ) (Real.sin θ) k) = val (lb s k) * X k θ := by
  have l0 : val (lb s 0) = val s := by cases s <;> rfl
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rw [h0, l0]
    | 1 => rw [h1, val_lb_succ, l0]
    | 2 => rw [h2, val_lb_succ, val_lb_succ, l0, neg_neg]
    | k + 3 =>
      have a := ih k (by omega)
      have b := ih (k + 1) (by omega)
      have r := Lam_rec y1 y2 y3 (MM (Real.cos θ) (Real.sin θ) k)
        (MM (Real.cos θ) (Real.sin θ) (k + 1))
        (QWUpper.MM_det (Real.cos_sq_add_sin_sq θ) k).2
      rw [a, b] at r
      rw [O.X_rec, val_lb_succ, val_lb_succ, val_lb_succ]
      rw [val_lb_succ] at r
      refine Eq.trans r ?_
      change 2 * X (k + 2) θ * _ + _ = _
      ring

/-- The traceless `Y`: values on the first matrices, and its square. -/
lemma Y_data (s : Bool) (C S : ℝ) (hS : S ≠ 0) (h : C ^ 2 + S ^ 2 = 1) :
    ∃ y1 y2 y3 : ℝ, Lam y1 y2 y3 (MM C S 0) = val s * (MM C S 0).a ∧
      Lam y1 y2 y3 (MM C S 1) = -val s * (MM C S 1).a ∧
      Lam y1 y2 y3 (MM C S 2) = val s * (MM C S 2).a ∧
      S ^ 2 * (y2 ^ 2 + y3 ^ 2 - y1 ^ 2) = S ^ 2 + 16 / 9 ∧
      S ^ 2 * y1 ^ 2 = (77 / 27) ^ 2 * C ^ 2 := by
  have v := val_sq s
  refine ⟨val s * (77 * C / (27 * S)), val s * (130 / 27 * C),
    -val s * ((65 * (C ^ 2 - S ^ 2) + 20) / (27 * S)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Lam, MM, QWUpper.T0]; field_simp; ring
  · simp only [Lam, MM, QWUpper.T1]; field_simp; ring
  · simp only [Lam, MM, QWUpper.T0, QWUpper.T1, Mob.mul]; field_simp; ring
  · have e : S ^ 2 * ((val s * (130 / 27 * C)) ^ 2 +
        (-val s * ((65 * (C ^ 2 - S ^ 2) + 20) / (27 * S))) ^ 2 -
        (val s * (77 * C / (27 * S))) ^ 2) = val s ^ 2 * ((130 * C * S) ^ 2 +
        (65 * (C ^ 2 - S ^ 2) + 20) ^ 2 - (77 * C) ^ 2) / 729 := by field_simp; ring
    have c2 : C ^ 2 = 1 - S ^ 2 := by linarith
    rw [e, v]
    have e2 : (130 * C * S) ^ 2 + (65 * (C ^ 2 - S ^ 2) + 20) ^ 2 - (77 * C) ^ 2 =
        16900 * C ^ 2 * S ^ 2 + (65 * (C ^ 2 - S ^ 2) + 20) ^ 2 - 5929 * C ^ 2 := by ring
    rw [e2, c2]; ring
  · have e : S ^ 2 * (val s * (77 * C / (27 * S))) ^ 2 = val s ^ 2 * ((77 / 27) ^ 2 * C ^ 2) := by
      field_simp
    rw [e, v, one_mul]

lemma le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra q
  have := not_le.1 q
  nlinarith

lemma le_div_S {S x B N : ℝ} (hS : 1 / 10 ≤ S) (h : S * x = N) (hB : N ≤ B * S) : x ≤ B := by
  by_contra q
  have := mul_lt_mul_of_pos_left (not_le.1 q) (show 0 < S by linarith)
  linarith

/-- The frame with real entries, for both signs, and the size of the source in the frame. -/
theorem exists_red : ∃ C : ℝ, 1 ≤ C ∧ ∀ θ : ℝ, 1 / 10 ≤ Real.sin θ ^ 2 → ∀ s : Bool,
    ∃ (E : Matrix (Fin 2) (Fin 2) ℂ) (b c : ℕ → ℝ), Red s θ E b c ∧
      (∀ i j, ‖E i j‖ ≤ C) ∧ (∀ i j, ‖E⁻¹ i j‖ ≤ C) ∧
      ∀ i, 1 / C ≤ ‖(E⁻¹.mulVec (bv (zz 0 θ))) i‖ := by
  refine ⟨30, by norm_num, fun θ hS s => ?_⟩
  have hc := Real.cos_sq_add_sin_sq θ
  have S0 : Real.sin θ ≠ 0 := by intro q; rw [q] at hS; norm_num at hS
  obtain ⟨y1, y2, y3, a0, a1, a2, a3, a4⟩ := Y_data s (Real.cos θ) (Real.sin θ) S0 hc
  have L := Lam_all s θ y1 y2 y3 a0 a1 a2
  have gI : Gi (pt 0 θ) = 9 / 16 * Real.sin θ ^ 2 := O.Gi_pt 0 θ
  have gp : 0 < Gi (pt 0 θ) := by rw [gI]; linarith
  have np : 0 < nu (pt 0 θ) := Real.sqrt_pos.2 (by positivity)
  have n2 := nu_sq gp.le
  rw [gI] at n2
  have Sp : 0 < Real.sin θ ^ 2 := by linarith
  obtain ⟨ν, hν⟩ : ∃ ν, ν = nu (pt 0 θ) := ⟨_, rfl⟩
  rw [← hν] at np n2
  have k2 : Real.sin θ ^ 2 * (ν⁻¹) ^ 2 = Real.sin θ ^ 2 + 16 / 9 := by
    rw [inv_pow, n2, inv_div]
    have w : (9 / 16 * Real.sin θ ^ 2 : ℝ) ≠ 0 := by positivity
    rw [mul_div_assoc', div_eq_iff w]; ring
  have kp : 0 < ν⁻¹ := inv_pos.2 np
  have kk : (ν⁻¹) ^ 2 + y1 ^ 2 = y2 ^ 2 + y3 ^ 2 := by
    refine mul_left_cancel₀ Sp.ne' ?_
    linear_combination k2 - a3
  have kle : (ν⁻¹) ^ 2 ≤ 19 := le_div_S hS k2 (by linarith)
  have kge : 1 ≤ (ν⁻¹) ^ 2 := by
    by_contra q
    have := mul_lt_mul_of_pos_left (not_le.1 q) Sp
    linarith
  have yle : y1 ^ 2 ≤ 81 := le_div_S hS a4 (by linarith)
  have k5 : ν⁻¹ ≤ 5 := le_of_sq (by norm_num) (by linarith)
  have k1 : 1 ≤ ν⁻¹ := le_of_sq kp.le (by linarith)
  obtain ⟨m, n, e1, e2, e3, e4, e5, e6⟩ := exists_mn y1 y2 y3 ν⁻¹ kp kk
  have m1 : 1 ≤ ‖m‖ := le_of_sq (norm_nonneg m) (by linarith [sq_nonneg y1])
  have m2 : ‖m‖ ≤ 10 := le_of_sq (by norm_num) (by linarith)
  have n1 : 1 / 10 ≤ ‖n‖ := by
    rw [e6]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have n3 : ‖n‖ ≤ 1 := by
    rw [e6, div_le_one (by linarith)]; linarith
  have hd := EE_inv e2
  have half (y : ℝ) : y / (2 * ν⁻¹) = ν * y / 2 := by field_simp
  rw [half] at e1 e3 e4
  refine ⟨EE m n,
    fun k => -2 * ((MM (Real.cos θ) (Real.sin θ) k).b * (n.re ^ 2 + n.im ^ 2) +
      (MM (Real.cos θ) (Real.sin θ) k).c * (n.re ^ 2 - n.im ^ 2) +
            2 * (MM (Real.cos θ) (Real.sin θ) k).d * (n.re * n.im)),
    fun k => 2 * ((MM (Real.cos θ) (Real.sin θ) k).b * (m.re ^ 2 + m.im ^ 2) +
      (MM (Real.cos θ) (Real.sin θ) k).c * (m.re ^ 2 - m.im ^ 2) +
            2 * (MM (Real.cos θ) (Real.sin θ) k).d * (m.re * m.im)),
    ⟨EE_det e2, fun k => ?_⟩, ?_, ?_, ?_⟩
  · have l := L k
    unfold Lam at l
    unfold Mk
    rw [EE_conj _ e2, e1, e3, e4, ← hν]
    have x0 : X k θ = (MM (Real.cos θ) (Real.sin θ) k).a := rfl
    have x1 : (MM (Real.cos θ) (Real.sin θ) k).a - 2 * ((MM (Real.cos θ) (Real.sin θ) k).b *
        (ν * y1 / 2) + (MM (Real.cos θ) (Real.sin θ) k).c * -(ν * y2 / 2) +
        (MM (Real.cos θ) (Real.sin θ) k).d * -(ν * y3 / 2)) =
        X k θ * (1 + val (lb s k) * ν) := by rw [← x0]; linear_combination ν * l
    have x2 : (MM (Real.cos θ) (Real.sin θ) k).a + 2 * ((MM (Real.cos θ) (Real.sin θ) k).b *
        (ν * y1 / 2) + (MM (Real.cos θ) (Real.sin θ) k).c * -(ν * y2 / 2) +
        (MM (Real.cos θ) (Real.sin θ) k).d * -(ν * y3 / 2)) =
        X k θ * (1 - val (lb s k) * ν) := by rw [← x0]; linear_combination -ν * l
    rw [x1, x2]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [EE, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, norm_swap] <;> linarith
  · intro i j
    rw [hd]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, norm_swap, norm_neg] <;>
      linarith
  · intro i
    rw [hd]
    have z1 := zz_norm θ
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, bv, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · have := src_ge (x := ⟨n.im, n.re⟩) (y := -n) (by rw [norm_swap, norm_neg]) z1
      rw [norm_neg] at this
      linarith
    · have := src_ge (x := -⟨m.im, m.re⟩) (y := m) (by rw [norm_neg, norm_swap]) z1
      linarith

end A3
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open Finset
namespace QX
namespace A4

/-- the numerator in the definition of `ff` -/
noncomputable def nn (b : Bool) (p : V3) : ℝ :=
  (1 - val b * nu p) ^ 2 * ((p.2.1 * h21 b p + p.2.2 * h11 p) ^ 2 +
    (p.2.1 * h22 p + p.2.2 * h12 b p) ^ 2) + (h11 p ^ 2 + h12 b p ^ 2)

lemma ff_eq (b : Bool) (p : V3) : ff b p = Real.sqrt (nn b p / hn b p) := rfl

lemma val_nu_lt (b : Bool) (p : V3) (h : 0 < Gi p) : 0 < 1 - val b * nu p := by
  have n := A3.nu_sq h.le
  have v := A3.val_sq b
  have w : (0 : ℝ) < 1 + Gi p := by linarith
  have l : (val b * nu p) ^ 2 < 1 := by
    rw [mul_pow, v, one_mul, n, div_lt_one w]; linarith
  have := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 l)).2
  linarith

lemma nn_pos (b : Bool) (p : V3) (h : 0 < Gi p) : 0 < nn b p := by
  have w : (0 : ℝ) < 1 + Gi p := by linarith
  have s0 := pow_pos (val_nu_lt b p h) 2
  have hp := (A3.hn_pos b p h).2
  by_contra hc
  have t1 : 0 ≤ (1 - val b * nu p) ^ 2 * ((p.2.1 * h21 b p + p.2.2 * h11 p) ^ 2 +
    (p.2.1 * h22 p + p.2.2 * h12 b p) ^ 2) := by positivity
  unfold nn at hc
  have a1 : h11 p ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (h12 b p)]) (sq_nonneg _)
  have a2 : h12 b p ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (h11 p)]) (sq_nonneg _)
  have b1 := pow_eq_zero_iff two_ne_zero |>.1 a1
  have b2 := pow_eq_zero_iff two_ne_zero |>.1 a2
  have t2 : (1 - val b * nu p) ^ 2 * ((p.2.1 * h21 b p + p.2.2 * h11 p) ^ 2 +
    (p.2.1 * h22 p + p.2.2 * h12 b p) ^ 2) = 0 := le_antisymm (by linarith) t1
  have t3 := (mul_eq_zero.1 t2).resolve_left s0.ne'
  rw [b1, b2, mul_zero, add_zero, add_zero, mul_pow, mul_pow, ← mul_add] at t3
  have y0 : p.2.1 ≠ 0 := by
    intro q; unfold h11 at b1; rw [q] at b1; norm_num at b1
  have t4 := (mul_eq_zero.1 t3).resolve_left (pow_ne_zero 2 y0)
  unfold hn at hp
  rw [a1, a2] at hp
  linarith

theorem ff_pos (b : Bool) (p : V3) (h : 0 < Gi p) : 0 < ff b p := by
  rw [ff_eq]
  exact Real.sqrt_pos.2 (div_pos (nn_pos b p h) (A3.hn_pos b p h).2)

lemma Gi_pt_pos {θ : ℝ} (hs : 1 / 10 ≤ Real.sin θ ^ 2) (k : ℕ) : 0 < Gi (pt k θ) := by
  rw [O.Gi_pt]; unfold Iv; linarith

lemma prod_hn {s : Bool} {θ : ℝ} {E : Matrix (Fin 2) (Fin 2) ℂ} {b c : ℕ → ℝ}
    (h : Red s θ E b c) (k : ℕ) :
    (b (k + 1) ^ 2 + b k ^ 2) * (c (k + 1) ^ 2 + c k ^ 2) =
      hn (lb s (k + 1)) (pt (k + 1) θ) := by
  obtain ⟨a1, a2, a3, a4⟩ := A3.red_mul h k
  unfold hn; rw [← a1, ← a2, ← a3, ← a4]; ring

lemma prod_nn {s : Bool} {θ : ℝ} {E : Matrix (Fin 2) (Fin 2) ℂ} {b c : ℕ → ℝ}
    (h : Red s θ E b c) (k : ℕ) :
    (b (k + 2) ^ 2 + b (k + 1) ^ 2) * (c (k + 1) ^ 2 + c k ^ 2) =
      nn (lb s (k + 1)) (pt (k + 1) θ) := by
  obtain ⟨a1, a2, a3, a4⟩ := A3.red_mul h k
  unfold nn; rw [← a1, ← a2, ← a3, ← a4, (A3.red_rec h k).1, A3.nu_pt (k + 1)]
  change _ = _ * ((X (k + 1) θ * _ + X k θ * _) ^ 2 + (X (k + 1) θ * _ + X k θ * _) ^ 2) + _
  ring

theorem len_mul {s : Bool} {θ : ℝ} {E : Matrix (Fin 2) (Fin 2) ℂ} {b c : ℕ → ℝ}
    (hs : 1 / 10 ≤ Real.sin θ ^ 2) (h : Red s θ E b c) (k : ℕ) :
    0 < len b k ∧ 0 < len c k ∧
      len b k * len c k = Real.sqrt (hn (lb s (k + 1)) (pt (k + 1) θ)) := by
  have e := prod_hn h k
  have hp := (A3.hn_pos (lb s (k + 1)) (pt (k + 1) θ) (Gi_pt_pos hs _)).2
  rw [← e] at hp
  have p1 : 0 ≤ b (k + 1) ^ 2 + b k ^ 2 := by positivity
  have p2 : 0 ≤ c (k + 1) ^ 2 + c k ^ 2 := by positivity
  refine ⟨Real.sqrt_pos.2 (pos_of_mul_pos_left hp p2),
    Real.sqrt_pos.2 (pos_of_mul_pos_right hp p1), ?_⟩
  unfold len
  rw [← e, Real.sqrt_mul p1]

theorem ratio {s : Bool} {θ : ℝ} {E : Matrix (Fin 2) (Fin 2) ℂ} {b c : ℕ → ℝ}
    (hs : 1 / 10 ≤ Real.sin θ ^ 2) (h : Red s θ E b c) (k : ℕ) :
    len b (k + 1) = ff (lb s (k + 1)) (pt (k + 1) θ) * len b k := by
  obtain ⟨l1, l2, -⟩ := len_mul hs h k
  have q1 := Real.sqrt_pos.1 l1
  have q2 := Real.sqrt_pos.1 l2
  rw [ff_eq, ← prod_hn h k, ← prod_nn h k, mul_div_mul_right _ _ q2.ne']
  unfold len
  rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ q1.ne']

lemma Gi_smooth : ContDiff ℝ 1 Gi := by unfold Gi; fun_prop

lemma nu_smooth : ContDiffOn ℝ 1 nu {p | 0 < Gi p} := by
  have g := Gi_smooth.contDiffOn (s := {p | 0 < Gi p})
  unfold nu
  refine ContDiffOn.sqrt (g.div (contDiffOn_const.add g) ?_) ?_
  · intro p hp; have : 0 < Gi p := hp; positivity
  · intro p hp; have : 0 < Gi p := hp; positivity

lemma div_smooth {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiffOn ℝ 1 (fun p => f p / (1 + Gi p)) {p | 0 < Gi p} := by
  refine hf.contDiffOn.div (contDiffOn_const.add Gi_smooth.contDiffOn) ?_
  intro p hp; have : 0 < Gi p := hp; positivity

lemma h_smooth (b : Bool) : ContDiffOn ℝ 1 h11 {p | 0 < Gi p} ∧
    ContDiffOn ℝ 1 h22 {p | 0 < Gi p} ∧ ContDiffOn ℝ 1 (h12 b) {p | 0 < Gi p} ∧
    ContDiffOn ℝ 1 (h21 b) {p | 0 < Gi p} := by
  have x : ContDiffOn ℝ 1 (fun p : V3 => p.1) {p | 0 < Gi p} := contDiff_fst.contDiffOn
  have d := div_smooth (f := fun p => p.2.1 * p.2.2) (by fun_prop)
  have n := (contDiffOn_const (c := val b)).mul nu_smooth |>.mul x
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (div_smooth (f := fun p => p.2.1 ^ 2) (by fun_prop)).sub contDiffOn_const
  · exact (div_smooth (f := fun p => p.2.2 ^ 2) (by fun_prop)).sub contDiffOn_const
  · exact (x.sub d).add n
  · exact (x.sub d).sub n

lemma hn_smooth (b : Bool) : ContDiffOn ℝ 1 (hn b) {p | 0 < Gi p} := by
  obtain ⟨a1, a2, a3, a4⟩ := h_smooth b
  exact (((a1.pow 2).add (a3.pow 2)).add (a4.pow 2)).add (a2.pow 2)

lemma nn_smooth (b : Bool) : ContDiffOn ℝ 1 (nn b) {p | 0 < Gi p} := by
  obtain ⟨a1, a2, a3, a4⟩ := h_smooth b
  have y : ContDiffOn ℝ 1 (fun p : V3 => p.2.1) {p | 0 < Gi p} := by fun_prop
  have z : ContDiffOn ℝ 1 (fun p : V3 => p.2.2) {p | 0 < Gi p} := by fun_prop
  have n := (contDiffOn_const (c := (1 : ℝ))).sub ((contDiffOn_const (c := val b)).mul nu_smooth)
  exact ((n.pow 2).mul ((((y.mul a4).add (z.mul a1)).pow 2).add
    (((y.mul a2).add (z.mul a3)).pow 2))).add ((a1.pow 2).add (a3.pow 2))

lemma ff_smooth (b : Bool) : ContDiffOn ℝ 1 (ff b) {p | 0 < Gi p} := by
  have := ((nn_smooth b).div (hn_smooth b) fun p hp => (A3.hn_pos b p hp).2.ne').sqrt
    fun p hp => (div_pos (nn_pos b p hp) (A3.hn_pos b p hp).2).ne'
  exact this

lemma Box_sub (R : ℝ) : Box R ⊆ {p | 0 < Gi p} := by
  intro p hp
  have := hp.2.2.2.1
  change 0 < Gi p
  linarith

lemma Box_compact (R : ℝ) : IsCompact (Box R) := by
  have c := Gi_smooth.continuous
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have c1 : IsClosed {p : V3 | |p.1| ≤ R} := isClosed_le (by fun_prop) continuous_const
    have c2 : IsClosed {p : V3 | |p.2.1| ≤ R} := isClosed_le (by fun_prop) continuous_const
    have c3 : IsClosed {p : V3 | |p.2.2| ≤ R} := isClosed_le (by fun_prop) continuous_const
    have c4 : IsClosed {p : V3 | 9 / 160 ≤ Gi p} := isClosed_le continuous_const c
    have c5 : IsClosed {p : V3 | Gi p ≤ 9 / 16} := isClosed_le c continuous_const
    exact c1.inter (c2.inter (c3.inter (c4.inter c5)))
  · refine (Metric.isBounded_closedBall (x := (0 : V3)) (r := R)).subset ?_
    intro p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    exact max_le hp.1 (max_le hp.2.1 hp.2.2.1)

/-- two-sided bound of a positive continuous function on a compact set -/
lemma two_sided {K : Set V3} (hK : IsCompact K) {f : V3 → ℝ} (hf : ContinuousOn f K)
    (h0 : ∀ p ∈ K, 0 < f p) : ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ K, 1 / C ≤ f p ∧ f p ≤ C := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hf
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hf.inv₀ fun p hp => (h0 p hp).ne')
  refine ⟨max 1 (max A B), le_max_left _ _, fun p hp => ?_⟩
  have f0 := h0 p hp
  have a := (le_abs_self _).trans (hA p hp)
  have b := (le_abs_self _).trans (hB p hp)
  refine ⟨?_, a.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  rw [one_div]
  exact inv_le_of_inv_le₀ f0 (b.trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem ff_bound (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Bool) (p : V3), p ∈ Box R →
    1 / C ≤ ff b p ∧ ff b p ≤ C ∧ 1 / C ≤ hn b p ∧ hn b p ≤ C := by
  have H (b : Bool) : ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ Box R,
      1 / C ≤ ff b p ∧ ff b p ≤ C ∧ 1 / C ≤ hn b p ∧ hn b p ≤ C := by
    obtain ⟨C, hC, h⟩ := two_sided (Box_compact R) ((ff_smooth b).continuousOn.mono (Box_sub R))
      fun p hp => ff_pos b p (Box_sub R hp)
    obtain ⟨D, hD, h'⟩ := two_sided (Box_compact R) ((hn_smooth b).continuousOn.mono (Box_sub R))
      fun p hp => (A3.hn_pos b p (Box_sub R hp)).2
    refine ⟨max C D, hC.trans (le_max_left _ _), fun p hp => ⟨?_, ?_, ?_, ?_⟩⟩
    · exact (one_div_le_one_div_of_le (by linarith) (le_max_left _ _)).trans (h p hp).1
    · exact (h p hp).2.trans (le_max_left _ _)
    · exact (one_div_le_one_div_of_le (by linarith) (le_max_right _ _)).trans (h' p hp).1
    · exact (h' p hp).2.trans (le_max_right _ _)
  obtain ⟨C, hC, h⟩ := H true
  obtain ⟨D, hD, h'⟩ := H false
  refine ⟨max C D, hC.trans (le_max_left _ _), fun b p hp => ?_⟩
  have e1 := one_div_le_one_div_of_le (by linarith) (le_max_left C D)
  have e2 := one_div_le_one_div_of_le (by linarith) (le_max_right C D)
  have e3 := le_max_left C D
  have e4 := le_max_right C D
  cases b
  · obtain ⟨a1, a2, a3, a4⟩ := h' p hp
    exact ⟨e2.trans a1, a2.trans e4, e2.trans a3, a4.trans e4⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h p hp
    exact ⟨e1.trans a1, a2.trans e3, e1.trans a3, a4.trans e3⟩

theorem ff_lip : ∃ C r : ℝ, 1 ≤ C ∧ 0 < r ∧ ∀ (b : Bool) (p q : V3), p ∈ Box 4 → dist p q ≤ r →
    0 < ff b q ∧ |Real.log (ff b p) - Real.log (ff b q)| ≤ C * dist p q := by
  have oU : IsOpen {p : V3 | 0 < Gi p} := isOpen_lt continuous_const Gi_smooth.continuous
  obtain ⟨r, hr, hsub⟩ := (Box_compact 4).exists_cthickening_subset_open oU (Box_sub 4)
  have cK : IsCompact (Metric.cthickening r (Box 4)) := (Box_compact 4).cthickening
  have H (b : Bool) : ∃ C : ℝ, ∀ p ∈ Metric.cthickening r (Box 4),
      ‖fderiv ℝ (fun x => Real.log (ff b x)) p‖ ≤ C := by
    have s : ContDiffOn ℝ 1 (fun x => Real.log (ff b x)) {p | 0 < Gi p} :=
      (ff_smooth b).log fun p hp => (ff_pos b p hp).ne'
    exact cK.exists_bound_of_continuousOn
      ((s.continuousOn_fderiv_of_isOpen oU le_rfl).mono hsub)
  choose C hC using H
  refine ⟨max 1 (max (C true) (C false)), r, le_max_left _ _, hr, fun b p q hp hd => ?_⟩
  have bs : Metric.closedBall p r ⊆ Metric.cthickening r (Box 4) :=
    Metric.closedBall_subset_cthickening hp r
  have pq : p ∈ Metric.closedBall p r := Metric.mem_closedBall_self hr.le
  have qq : q ∈ Metric.closedBall p r := by rw [Metric.mem_closedBall, dist_comm]; exact hd
  refine ⟨ff_pos b q (hsub (bs qq)), ?_⟩
  have s : ContDiffOn ℝ 1 (fun x => Real.log (ff b x)) {p | 0 < Gi p} :=
    (ff_smooth b).log fun p hp => (ff_pos b p hp).ne'
  have m := (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le
    (f := fun x => Real.log (ff b x)) (C := C b) (𝕜 := ℝ)
    (fun x hx => (s.differentiableOn one_ne_zero).differentiableAt (oU.mem_nhds (hsub (bs hx))))
    (fun x hx => hC b x (bs hx)) qq pq
  rw [Real.norm_eq_abs, ← dist_eq_norm] at m
  refine m.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  cases b
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)

end A4
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace A4

theorem pf_pos (b : Bool) (a l : ℕ) (θ : ℝ) (h : 0 < Iv θ) : 0 < pf b a l θ := by
  unfold pf
  exact Finset.prod_pos fun i _ => ff_pos _ _ (by rw [O.Gi_pt]; exact h)

end A4
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (N2)
open Finset
namespace QX
namespace A5

/-- a real matrix of rank one is a product of a unit column and a row -/
lemma rank_one (a b c d : ℝ) (h : a * d = b * c) (h0 : 0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :
    ∃ u u' v v' : ℝ, u ^ 2 + u' ^ 2 = 1 ∧ u * v = a ∧ u * v' = b ∧ u' * v = c ∧ u' * v' = d := by
  rcases eq_or_lt_of_le (by positivity : 0 ≤ a ^ 2 + c ^ 2) with h1 | h1
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    have h2 : 0 < b ^ 2 + d ^ 2 := by linarith
    have n0 := Real.sqrt_pos.2 h2
    have n2 := Real.sq_sqrt h2.le
    refine ⟨b / √(b ^ 2 + d ^ 2), d / √(b ^ 2 + d ^ 2), 0, √(b ^ 2 + d ^ 2), ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, n2, ← add_div, div_self h2.ne']
    · rw [mul_zero, ha]
    · exact div_mul_cancel₀ _ n0.ne'
    · rw [mul_zero, hc]
    · exact div_mul_cancel₀ _ n0.ne'
  · have n0 := Real.sqrt_pos.2 h1
    have n2 := Real.sq_sqrt h1.le
    refine ⟨a / √(a ^ 2 + c ^ 2), c / √(a ^ 2 + c ^ 2), √(a ^ 2 + c ^ 2),
      (a * b + c * d) / √(a ^ 2 + c ^ 2), ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, n2, ← add_div, div_self h1.ne']
    · exact div_mul_cancel₀ _ n0.ne'
    · rw [div_mul_div_comm, ← sq, n2, div_eq_iff h1.ne']; linear_combination c * h
    · exact div_mul_cancel₀ _ n0.ne'
    · rw [div_mul_div_comm, ← sq, n2, div_eq_iff h1.ne']; linear_combination (-a) * h

lemma rank_unique {u u' v v' w w' y y' : ℝ} (hu : u ^ 2 + u' ^ 2 = 1) (hw : w ^ 2 + w' ^ 2 = 1)
    (h1 : u * v = w * y) (h2 : u * v' = w * y') (h3 : u' * v = w' * y) (h4 : u' * v' = w' * y')
    (h0 : 0 < (u * v) ^ 2 + (u * v') ^ 2 + (u' * v) ^ 2 + (u' * v') ^ 2) :
    (w = u ∧ w' = u' ∧ y = v ∧ y' = v') ∨ (w = -u ∧ w' = -u' ∧ y = -v ∧ y' = -v') := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = w * u + w' * u' := ⟨_, rfl⟩
  have y1 : y = κ * v := by rw [hκ]; linear_combination (-y) * hw - w * h1 - w' * h3
  have y2 : y' = κ * v' := by rw [hκ]; linear_combination (-y') * hw - w * h2 - w' * h4
  have key (s t : ℝ) (a : s * v = t * y) (b : s * v' = t * y') : s = t * κ := by
    have a' : (s - t * κ) * v = 0 := by rw [y1] at a; linarith
    have b' : (s - t * κ) * v' = 0 := by rw [y2] at b; linarith
    by_contra hne
    have hne' : s - t * κ ≠ 0 := sub_ne_zero.2 hne
    have q1 := (mul_eq_zero.1 a').resolve_left hne'
    have q2 := (mul_eq_zero.1 b').resolve_left hne'
    rw [q1, q2] at h0; norm_num at h0
  have k1 := key u w h1 h2
  have k2 := key u' w' h3 h4
  have k3 : κ ^ 2 = 1 := by
    rw [k1, k2] at hu; linear_combination hu - κ ^ 2 * hw
  rcases mul_self_eq_one_iff.1 ((sq κ).symm.trans k3) with e | e
  · left; rw [e] at k1 k2 y1 y2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · right; rw [e] at k1 k2 y1 y2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma box_G {R : ℝ} {p : V3} (hp : p ∈ Box R) : 0 < Gi p := by
  have := hp.2.2.2.1; linarith

theorem np_exists (R : ℝ) (s : Bool) (p : V3) (hp : p ∈ Box R) : ∃ A B, NP R s p A B := by
  obtain ⟨h, h0⟩ := A3.hn_pos s p (box_G hp)
  obtain ⟨u, u', v, v', h1, h2, h3, h4, h5⟩ := rank_one _ _ _ _ h h0
  exact ⟨_, _, hp, u, u', v, v', h1, h2, h3, h4, h5, rfl, rfl⟩

lemma conj_sign (a b c d : ℝ) : !![a, -b; -c, d] =
    (!![1, 0; 0, -1] * !![a, b; c, d] * !![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  congr! 3 <;> ring_nf

/-- The normal pair is unique up to conjugation by a diagonal sign matrix. -/
theorem np_unique (R : ℝ) (s : Bool) (p : V3) (A B A' B' : Matrix (Fin 2) (Fin 2) ℝ)
    (h : NP R s p A B) (h' : NP R s p A' B') :
    (A' = A ∧ B' = B) ∨
      (A' = !![1, 0; 0, -1] * A * !![1, 0; 0, -1] ∧ B' = !![1, 0; 0, -1] * B * !![1, 0; 0, -1]) := by
  obtain ⟨hp, u, u', v, v', h1, h2, h3, h4, h5, rfl, rfl⟩ := h
  obtain ⟨-, w, w', y, y', g1, g2, g3, g4, g5, rfl, rfl⟩ := h'
  have h0 := (A3.hn_pos s p (box_G hp)).2
  unfold hn at h0
  rcases rank_unique h1 g1 (h2.trans g2.symm) (h3.trans g3.symm) (h4.trans g4.symm)
    (h5.trans g5.symm) (by rw [h2, h3, h4, h5]; exact h0) with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨conj_sign _ _ _ _, conj_sign _ _ _ _⟩

lemma qf_eq (S : QForm) (v : Fin 2 → ℂ) : qf S v = S.p * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) +
    2 * S.q * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) -
    2 * S.r * ((v 0).re * (v 1).im - (v 0).im * (v 1).re) := by
  simp only [qf, mix, vec]; ring

/-- The recursion for the forms, as values at vectors. -/
theorem qf_succ (k : ℕ) (θ : ℝ) (v : Fin 2 → ℂ) :
    qf (QQ (k + 2) θ) v = qf (QQ (k + 1) θ) v + qf (QQ k θ) ((Mk (k + 1) θ).mulVec v) := by
  have m := QWUpper.mix_maps (M := MM (Real.cos θ) (Real.sin θ) (k + 1)) (x := v 0) (z := v 1)
    (x' := (Mk (k + 1) θ).mulVec v 0) (z' := (Mk (k + 1) θ).mulVec v 1)
    ⟨by simp only [Mk, mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one],
      by simp only [Mk, mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]⟩
    (SS (Real.cos θ) (Real.sin θ) k)
  unfold qf QQ
  rw [← m]
  change mix ((SS _ _ (k + 1)).add _) _ = _
  rw [QWUpper.mix_comm, QWUpper.mix_add, QWUpper.mix_comm, QWUpper.mix_comm (vec _ _) (QWUpper.act _ _)]

lemma nsq (x : ℂ) : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := QWUpper.nsq x

lemma qf_nonneg {S : QForm} (h : QWUpper.Pos S) (v : Fin 2 → ℂ) : 0 ≤ qf S v := by
  have e : S.p * (qf S v) * 2 = mix S S * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) +
      ((S.p * (v 0).re + S.q * (v 1).re - S.r * (v 1).im) ^ 2 +
       (S.p * (v 0).im + S.q * (v 1).im + S.r * (v 1).re) ^ 2 +
       (S.p * (v 1).re + S.q * (v 0).re + S.r * (v 0).im) ^ 2 +
       (S.p * (v 1).im + S.q * (v 0).im - S.r * (v 0).re) ^ 2) := by
    rw [qf_eq]; simp only [nsq, mix]; ring
  have h1 := h.1
  have h2 := h.2
  have : 0 ≤ S.p * (qf S v) * 2 := by rw [e]; positivity
  by_contra hc
  nlinarith [mul_pos h1 (neg_pos.2 (not_le.1 hc))]

lemma QQ_pos (k : ℕ) (θ : ℝ) : QWUpper.Pos (QQ k θ) :=
  (QWUpper.SS_pos (Real.cos_sq_add_sin_sq θ) k).1

/-- a form in a frame: coefficients of the Hermitian form and its determinant -/
lemma herm (S : QForm) (g : Matrix (Fin 2) (Fin 2) ℂ) : ∃ γ : ℂ,
    (∀ w, qf S (g.mulVec w) = qf S (fun i => g i 0) * ‖w 0‖ ^ 2 + qf S (fun i => g i 1) * ‖w 1‖ ^ 2 +
      2 * (((w 0).re * (w 1).re + (w 0).im * (w 1).im) * γ.re -
        ((w 0).re * (w 1).im - (w 0).im * (w 1).re) * γ.im)) ∧
    qf S (fun i => g i 0) * qf S (fun i => g i 1) - ‖γ‖ ^ 2 = mix S S * ‖g.det‖ ^ 2 := by
  refine ⟨⟨S.p * ((g 0 0).re * (g 0 1).re + (g 0 0).im * (g 0 1).im +
      (g 1 0).re * (g 1 1).re + (g 1 0).im * (g 1 1).im) +
      S.q * ((g 0 0).re * (g 1 1).re + (g 0 0).im * (g 1 1).im +
        (g 1 0).re * (g 0 1).re + (g 1 0).im * (g 0 1).im) -
      S.r * ((g 0 0).re * (g 1 1).im - (g 0 0).im * (g 1 1).re) +
      S.r * ((g 1 0).re * (g 0 1).im - (g 1 0).im * (g 0 1).re),
    S.p * ((g 0 0).re * (g 0 1).im - (g 0 0).im * (g 0 1).re +
      (g 1 0).re * (g 1 1).im - (g 1 0).im * (g 1 1).re) +
      S.q * ((g 0 0).re * (g 1 1).im - (g 0 0).im * (g 1 1).re +
        (g 1 0).re * (g 0 1).im - (g 1 0).im * (g 0 1).re) +
      S.r * ((g 0 0).re * (g 1 1).re + (g 0 0).im * (g 1 1).im) -
      S.r * ((g 1 0).re * (g 0 1).re + (g 1 0).im * (g 0 1).im)⟩, fun w => ?_, ?_⟩
  · simp only [qf_eq, nsq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  · rw [Matrix.det_fin_two]
    simp only [qf_eq, nsq, mix, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    ring

end A5

namespace U1

/-- Least eigenvalue of a positive form. -/
theorem N2_le_qf (k : ℕ) (θ : ℝ) (v : Fin 2 → ℂ) :
    DD k θ ^ 2 * N2 v ≤ TQ k θ * qf (QQ k θ) v := by
  have h := A5.QQ_pos k θ
  unfold DD TQ
  rw [QWUpper.D_sq h]
  obtain ⟨S, hS⟩ : ∃ S, S = QQ k θ := ⟨_, rfl⟩
  rw [← hS]
  have e : 2 * S.p * qf S v = mix S S * N2 v +
      ((S.p * (v 0).re + S.q * (v 1).re - S.r * (v 1).im) ^ 2 +
       (S.p * (v 0).im + S.q * (v 1).im + S.r * (v 1).re) ^ 2 +
       (S.p * (v 1).re + S.q * (v 0).re + S.r * (v 0).im) ^ 2 +
       (S.p * (v 1).im + S.q * (v 0).im - S.r * (v 0).re) ^ 2) := by
    rw [A5.qf_eq]; simp only [A5.nsq, mix, N2]; ring
  rw [e]
  exact le_add_of_nonneg_right (by positivity)

end U1
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (N2)
open Finset
open scoped Matrix
namespace QX
namespace A5

/-- the pair of matrices over `p` with unit column `(b, b')` -/
noncomputable def npf (s : Bool) (q : V3 × ℝ × ℝ) :
    V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
  (q.1, !![q.1.2.1 * (1 + val s * nu q.1), q.2.1;
      q.2.1 * h11 q.1 + q.2.2 * h21 s q.1, q.1.2.1 * (1 - val s * nu q.1)],
    !![q.1.2.2 * (1 - val s * nu q.1), q.2.2;
      q.2.1 * h12 s q.1 + q.2.2 * h22 q.1, q.1.2.2 * (1 + val s * nu q.1)])

/-- the defects of the equations for the unit column -/
noncomputable def npe (s : Bool) (q : V3 × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (q.2.1 * (q.2.1 * h11 q.1 + q.2.2 * h21 s q.1) - h11 q.1,
   q.2.1 * (q.2.1 * h12 s q.1 + q.2.2 * h22 q.1) - h12 s q.1,
   q.2.2 * (q.2.1 * h11 q.1 + q.2.2 * h21 s q.1) - h21 s q.1,
   q.2.2 * (q.2.1 * h12 s q.1 + q.2.2 * h22 q.1) - h22 q.1)

lemma circle_compact : IsCompact {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = 1} := by
  refine (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)).of_isClosed_subset
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u hu => ?_
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
  exact ⟨abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg u.2])),
    abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg u.1]))⟩

lemma np_cont (R : ℝ) (s : Bool) :
    ContinuousOn (npf s) (Box R ×ˢ {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = 1}) ∧
    ContinuousOn (npe s) (Box R ×ˢ {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = 1}) := by
  obtain ⟨a1, a2, a3, a4⟩ := A4.h_smooth s
  have m : Set.MapsTo (fun q : V3 × ℝ × ℝ => q.1) (Box R ×ˢ {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = 1})
    {p | 0 < Gi p} := fun q hq => A4.Box_sub R hq.1
  have f1 : ContinuousOn (fun q : V3 × ℝ × ℝ => q.1)
    (Box R ×ˢ {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = 1}) := continuous_fst.continuousOn
  have b1 := a1.continuousOn.comp f1 m
  have b2 := a2.continuousOn.comp f1 m
  have b3 := a3.continuousOn.comp f1 m
  have b4 := a4.continuousOn.comp f1 m
  have b5 := A4.nu_smooth.continuousOn.comp f1 m
  simp only [Function.comp_def] at b1 b2 b3 b4 b5
  have x : ContinuousOn (fun q : V3 × ℝ × ℝ => q.2.1)
    (Box R ×ˢ {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = 1}) := by fun_prop
  have x' : ContinuousOn (fun q : V3 × ℝ × ℝ => q.2.2)
    (Box R ×ˢ {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = 1}) := by fun_prop
  have y : ContinuousOn (fun q : V3 × ℝ × ℝ => q.1.2.1)
    (Box R ×ˢ {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = 1}) := by fun_prop
  have z : ContinuousOn (fun q : V3 × ℝ × ℝ => q.1.2.2)
    (Box R ×ˢ {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = 1}) := by fun_prop
  have o : ContinuousOn (fun _ : V3 × ℝ × ℝ => (1 : ℝ))
    (Box R ×ˢ {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = 1}) := continuousOn_const
  have n : ContinuousOn (fun q : V3 × ℝ × ℝ => val s * nu q.1)
    (Box R ×ˢ {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = 1}) := continuousOn_const.mul b5
  have c1 := (x.mul b1).add (x'.mul b4)
  have c2 := (x.mul b3).add (x'.mul b2)
  constructor
  · refine f1.prodMk (ContinuousOn.prodMk ?_ ?_)
    · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
      fin_cases i <;> fin_cases j
      · exact y.mul (o.add n)
      · exact x
      · exact c1
      · exact y.mul (o.sub n)
    · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
      fin_cases i <;> fin_cases j
      · exact z.mul (o.sub n)
      · exact x'
      · exact c2
      · exact z.mul (o.add n)
  · exact ((x.mul c1).sub b1).prodMk (((x.mul c2).sub b3).prodMk
      (((x'.mul c1).sub b4).prodMk ((x'.mul c2).sub b2)))

/-- The set of all normal pairs over one box is compact. -/
theorem np_compact (R : ℝ) (s : Bool) :
    IsCompact {q : V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ |
      NP R s q.1 q.2.1 q.2.2} := by
  have K := (A4.Box_compact R).prod circle_compact
  obtain ⟨h1, h2⟩ := np_cont R s
  have K' := K.of_isClosed_subset (h2.preimage_isClosed_of_isClosed K.isClosed
    (isClosed_singleton (x := (0 : ℝ × ℝ × ℝ × ℝ)))) Set.inter_subset_left
  have e := K'.image_of_continuousOn (h1.mono Set.inter_subset_left)
  convert e using 1
  ext ⟨p, A, B⟩
  constructor
  · rintro ⟨hp, b, b', c, c', g1, g2, g3, g4, g5, e1, e2⟩
    have k1 : c = b * h11 p + b' * h21 s p := by rw [← g2, ← g4]; linear_combination (-c) * g1
    have k2 : c' = b * h12 s p + b' * h22 p := by rw [← g3, ← g5]; linear_combination (-c') * g1
    refine ⟨(p, b, b'), ⟨⟨hp, g1⟩, ?_⟩, ?_⟩
    · change npe s (p, b, b') = 0
      unfold npe
      simp only
      rw [← k1, ← k2, g2, g3, g4, g5]
      simp only [sub_self]; rfl
    · unfold npf
      simp only
      rw [← k1, ← k2, ← e1, ← e2]
  · rintro ⟨⟨p', b, b'⟩, ⟨⟨hp, g1⟩, h0⟩, e⟩
    have h0 : npe s (p', b, b') = 0 := h0
    unfold npe at h0
    unfold npf at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨q1, h0⟩ := Prod.mk.inj h0
    obtain ⟨q2, h0⟩ := Prod.mk.inj h0
    obtain ⟨q3, q4⟩ := Prod.mk.inj h0
    exact ⟨hp, b, b', _, _, g1, sub_eq_zero.1 q1, sub_eq_zero.1 q2, sub_eq_zero.1 q3,
      sub_eq_zero.1 q4, rfl, rfl⟩

/-- entries of normal pairs are bounded -/
lemma np_bound (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : Bool) (p : V3) (A B : Matrix (Fin 2) (Fin 2) ℝ),
    NP R s p A B → (∀ i j, |A i j| ≤ C) ∧ ∀ i j, |B i j| ≤ C := by
  have H (s : Bool) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : V3) (A B : Matrix (Fin 2) (Fin 2) ℝ),
      NP R s p A B → (∀ i j, |A i j| ≤ C) ∧ ∀ i j, |B i j| ≤ C := by
    have h1 (i j : Fin 2) := (np_compact R s).exists_bound_of_continuousOn
      (f := fun q => q.2.1 i j) (by fun_prop)
    have h2 (i j : Fin 2) := (np_compact R s).exists_bound_of_continuousOn
      (f := fun q => q.2.2 i j) (by fun_prop)
    choose C1 h1 using h1
    choose C2 h2 using h2
    have a1 (i j : Fin 2) : C1 i j ≤ ∑ i, ∑ j, |C1 i j| :=
      (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |C1 i j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, |C1 i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    have a2 (i j : Fin 2) : C2 i j ≤ ∑ i, ∑ j, |C2 i j| :=
      (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |C2 i j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, |C2 i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    have p1 : 0 ≤ ∑ i, ∑ j, |C1 i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have p2 : 0 ≤ ∑ i, ∑ j, |C2 i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨1 + ∑ i, ∑ j, |C1 i j| + ∑ i, ∑ j, |C2 i j|, by linarith, fun p A B h => ⟨?_, ?_⟩⟩
    · intro i j; have := h1 i j (p, A, B) h; rw [Real.norm_eq_abs] at this
      linarith [a1 i j]
    · intro i j; have := h2 i j (p, A, B) h; rw [Real.norm_eq_abs] at this
      linarith [a2 i j]
  obtain ⟨C, hC, h⟩ := H true
  obtain ⟨D, hD, h'⟩ := H false
  refine ⟨max C D, hC.trans (le_max_left _ _), fun s p A B hn => ?_⟩
  cases s
  · exact ⟨fun i j => ((h' p A B hn).1 i j).trans (le_max_right _ _),
      fun i j => ((h' p A B hn).2 i j).trans (le_max_right _ _)⟩
  · exact ⟨fun i j => ((h p A B hn).1 i j).trans (le_max_left _ _),
      fun i j => ((h p A B hn).2 i j).trans (le_max_left _ _)⟩

end A5
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (N2)
open Finset
open scoped Matrix
namespace QX
namespace A5

/-- the determinants of a normal pair are 1, and that of the commutator is `-4 G` -/
lemma np_det {R : ℝ} {s : Bool} {p : V3} {A B : Matrix (Fin 2) (Fin 2) ℝ} (h : NP R s p A B) :
    A.det = 1 ∧ B.det = 1 ∧ (A * B - B * A).det = -4 * Gi p := by
  obtain ⟨hp, b, b', c, c', g1, g2, g3, g4, g5, rfl, rfl⟩ := h
  have G := box_G hp
  have G1 : (1 + Gi p) ≠ 0 := by positivity
  have n := A3.nu_sq G.le
  have v := A3.val_sq s
  obtain ⟨x, y, z⟩ := p
  obtain ⟨m, hm⟩ : ∃ m, m = val s * nu (x, y, z) := ⟨_, rfl⟩
  have m2 : m ^ 2 * (1 + Gi (x, y, z)) = Gi (x, y, z) := by
    rw [hm, mul_pow, v, n, one_mul, div_mul_cancel₀ _ G1]
  have k1 : (b * c + 1) * (1 + Gi (x, y, z)) = y ^ 2 := by
    rw [g2]; unfold h11; field_simp; ring
  have k4 : (b' * c' + 1) * (1 + Gi (x, y, z)) = z ^ 2 := by
    rw [g5]; unfold h22; field_simp; ring
  have k23 : (b * c' + b' * c) * (1 + Gi (x, y, z)) = 2 * x * (1 + Gi (x, y, z)) - 2 * y * z := by
    rw [g3, g4]; unfold h12 h21; field_simp; ring
  have k5 : b * c' - b' * c = 2 * m * x := by
    rw [g3, g4, hm]; unfold h12 h21; ring
  simp only [← hm]
  have eG : Gi (x, y, z) = x ^ 2 + y ^ 2 + z ^ 2 - 2 * x * y * z - 1 := rfl
  generalize Gi (x, y, z) = I at eG m2 k1 k4 k23 G1 ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    refine mul_right_cancel₀ G1 ?_
    linear_combination (-1) * k1 - y ^ 2 * m2
  · rw [Matrix.det_fin_two_of]
    refine mul_right_cancel₀ G1 ?_
    linear_combination (-1) * k4 - z ^ 2 * m2
  · have e : (!![y * (1 + m), b; c, y * (1 - m)] * !![z * (1 - m), b'; c', z * (1 + m)] -
        !![z * (1 - m), b'; c', z * (1 + m)] * !![y * (1 + m), b; c, y * (1 - m)] :
        Matrix (Fin 2) (Fin 2) ℝ).det =
        -(b * c' - b' * c) ^ 2 + 4 * m ^ 2 * (y * b' + z * b) * (z * c + y * c') := by
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [e, k5]
    refine mul_right_cancel₀ G1 ?_
    linear_combination (4 * m ^ 2 * z ^ 2) * k1 + (4 * m ^ 2 * y ^ 2) * k4 +
      (4 * m ^ 2 * y * z) * k23 - 4 * (1 + I) * m2 + 4 * m ^ 2 * (1 + I) * eG

lemma N2_nonneg (v : Fin 2 → ℂ) : 0 ≤ N2 v := by unfold N2; positivity

lemma dot_two (l w : Fin 2 → ℂ) : l ⬝ᵥ w = l 0 * w 0 + l 1 * w 1 := by
  simp only [dotProduct, Fin.sum_univ_two]

/-- two row vectors orthogonal to one nonzero vector -/
lemma perp {l m w : Fin 2 → ℂ} (hw : 0 < N2 w) (hl : 0 < N2 l) (h1 : l ⬝ᵥ w = 0) (h2 : m ⬝ᵥ w = 0) :
    ∃ α : ℂ, m = α • l := by
  rw [dot_two] at h1 h2
  have d : l 0 * m 1 = l 1 * m 0 := by
    have e0 : (l 0 * m 1 - l 1 * m 0) * w 0 = 0 := by linear_combination m 1 * h1 - l 1 * h2
    have e1 : (l 0 * m 1 - l 1 * m 0) * w 1 = 0 := by linear_combination l 0 * h2 - m 0 * h1
    by_contra hne
    have hne' := sub_ne_zero.2 hne
    have q0 := (mul_eq_zero.1 e0).resolve_left hne'
    have q1 := (mul_eq_zero.1 e1).resolve_left hne'
    unfold N2 at hw; rw [q0, q1] at hw; norm_num at hw
  by_cases h0 : l 0 = 0
  · have h3 : l 1 ≠ 0 := by
      intro h3; unfold N2 at hl; rw [h0, h3] at hl; norm_num at hl
    refine ⟨m 1 / l 1, ?_⟩
    funext i
    fin_cases i
    · change m 0 = m 1 / l 1 * l 0
      rw [h0, zero_mul] at d
      rw [h0, mul_zero]
      exact (mul_eq_zero.1 d.symm).resolve_left h3
    · exact (div_mul_cancel₀ _ h3).symm
  · refine ⟨m 0 / l 0, ?_⟩
    funext i
    fin_cases i
    · exact (div_mul_cancel₀ _ h0).symm
    · change m 1 = m 0 / l 0 * l 1
      rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination d

/-- a common left eigenvector annihilates the commutator -/
lemma three_zero {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det = 1) (hB : B.det = 1)
    {l w : Fin 2 → ℂ} (hw : 0 < N2 w) (hl : 0 < N2 l) (h1 : l ⬝ᵥ w = 0)
    (h2 : l ⬝ᵥ (B * A).mulVec w = 0) (h3 : l ⬝ᵥ (A * B * A).mulVec w = 0) :
    (A * B - B * A).det = 0 := by
  rw [Matrix.dotProduct_mulVec] at h2 h3
  obtain ⟨α, hα⟩ := perp hw hl h1 h2
  obtain ⟨β, hβ⟩ := perp hw hl h1 h3
  have ne (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det = 1) (c : ℂ) (h : l ᵥ* M = c • l) : c ≠ 0 := by
    rintro rfl
    have : l ᵥ* (M * M⁻¹) = 0 := by
      rw [← Matrix.vecMul_vecMul, h, zero_smul, Matrix.zero_vecMul]
    rw [Matrix.mul_nonsing_inv _ (by rw [hM]; exact isUnit_one), Matrix.vecMul_one] at this
    rw [this] at hl; unfold N2 at hl; norm_num at hl
  have α0 := ne _ (by rw [Matrix.det_mul, hA, hB, one_mul]) α hα
  -- `l A (B A) = β l` and `l (B A) = α l`, so `l A = (β / α) l`
  have k : l ᵥ* A = (β / α) • l := by
    have e : (l ᵥ* A - (β / α) • l) ᵥ* (B * A) = 0 := by
      rw [Matrix.sub_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hβ, Matrix.smul_vecMul, hα,
        smul_smul, div_mul_cancel₀ _ α0, sub_self]
    have : (l ᵥ* A - (β / α) • l) ᵥ* ((B * A) * (B * A)⁻¹) = 0 := by
      rw [← Matrix.vecMul_vecMul, e, Matrix.zero_vecMul]
    rw [Matrix.mul_nonsing_inv _ (by rw [Matrix.det_mul, hA, hB, one_mul]; exact isUnit_one),
      Matrix.vecMul_one] at this
    exact sub_eq_zero.1 this
  have a0 := ne A hA _ k
  have kB : l ᵥ* B = (α / (β / α)) • l := by
    have e : (l ᵥ* B - (α / (β / α)) • l) ᵥ* A = 0 := by
      rw [Matrix.sub_vecMul, Matrix.vecMul_vecMul, hα, Matrix.smul_vecMul, k, smul_smul,
        div_mul_cancel₀ _ a0, sub_self]
    have : (l ᵥ* B - (α / (β / α)) • l) ᵥ* (A * A⁻¹) = 0 := by
      rw [← Matrix.vecMul_vecMul, e, Matrix.zero_vecMul]
    rw [Matrix.mul_nonsing_inv _ (by rw [hA]; exact isUnit_one), Matrix.vecMul_one] at this
    exact sub_eq_zero.1 this
  have z : l ᵥ* (A * B - B * A) = 0 := by
    rw [Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, k, kB,
      Matrix.smul_vecMul, Matrix.smul_vecMul, k, kB, smul_smul, smul_smul, mul_comm, sub_self]
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨l, ?_, z⟩
  rintro rfl
  unfold N2 at hl; norm_num at hl

/-- upper bound, dominating row, and determinant of a form in a frame of determinant 1 -/
lemma form_up {S : QForm} (hS : QWUpper.Pos S) (g : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) :
    qf S (g.mulVec w) ≤ (qf S (fun i => g i 0) + qf S (fun i => g i 1)) * N2 w := by
  obtain ⟨γ, h, d⟩ := herm S g
  rw [h]
  have a0 := qf_nonneg hS (fun i => g i 0)
  have b0 := qf_nonneg hS (fun i => g i 1)
  generalize qf S (fun i => g i 0) = a at d a0 ⊢
  generalize qf S (fun i => g i 1) = b at d b0 ⊢
  have m0 : 0 ≤ mix S S * ‖g.det‖ ^ 2 := mul_nonneg hS.2.le (by positivity)
  have hγ : ‖γ‖ ^ 2 ≤ a * b := by linarith
  -- the cross term is at most `2 |γ| |w 0| |w 1|`
  have c1 : ((w 0).re * (w 1).re + (w 0).im * (w 1).im) * γ.re -
      ((w 0).re * (w 1).im - (w 0).im * (w 1).re) * γ.im ≤ ‖w 0‖ * ‖w 1‖ * ‖γ‖ := by
    have e : ((w 0).re * (w 1).re + (w 0).im * (w 1).im) * γ.re -
      ((w 0).re * (w 1).im - (w 0).im * (w 1).re) * γ.im = ((starRingEnd ℂ) (w 0) * w 1 * γ).re := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [e]
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
  have hγ' : ‖γ‖ ≤ (a + b) / 2 :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (a - b)]) (by positivity) |>.2
  have c2 : ‖w 0‖ * ‖w 1‖ * ‖γ‖ ≤ ‖w 0‖ * ‖w 1‖ * ((a + b) / 2) :=
    mul_le_mul_of_nonneg_left hγ' (by positivity)
  have c3 : 2 * (‖w 0‖ * ‖w 1‖ * ‖γ‖) ≤ b * ‖w 0‖ ^ 2 + a * ‖w 1‖ ^ 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have c4 : (2 * (‖w 0‖ * ‖w 1‖ * ‖γ‖)) ^ 2 = 4 * (‖w 0‖ * ‖w 1‖) ^ 2 * ‖γ‖ ^ 2 := by ring
    have c5 : 4 * (‖w 0‖ * ‖w 1‖) ^ 2 * ‖γ‖ ^ 2 ≤ 4 * (‖w 0‖ * ‖w 1‖) ^ 2 * (a * b) :=
      mul_le_mul_of_nonneg_left hγ (by positivity)
    rw [c4]
    nlinarith [sq_nonneg (b * ‖w 0‖ ^ 2 - a * ‖w 1‖ ^ 2)]
  unfold N2
  nlinarith

lemma form_row {S : QForm} (hS : QWUpper.Pos S) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ l : Fin 2 → ℂ, 1 ≤ N2 l ∧ ∀ w,
      (qf S (fun i => g i 0) + qf S (fun i => g i 1)) / 2 * ‖l ⬝ᵥ w‖ ^ 2 ≤ qf S (g.mulVec w) := by
  obtain ⟨γ, h, d⟩ := herm S g
  have a0 := qf_nonneg hS (fun i => g i 0)
  have b0 := qf_nonneg hS (fun i => g i 1)
  have q0 := fun w => qf_nonneg hS (g.mulVec w)
  generalize qf S (fun i => g i 0) = a at h d a0 ⊢
  generalize qf S (fun i => g i 1) = b at h d b0 ⊢
  have m0 : 0 ≤ mix S S * ‖g.det‖ ^ 2 := mul_nonneg hS.2.le (by positivity)
  have hγ : ‖γ‖ ^ 2 ≤ a * b := by linarith
  rw [nsq] at hγ
  rcases le_total b a with hab | hab
  · rcases a0.eq_or_lt with e | a1
    · refine ⟨![1, 0], by simp [N2], fun w => ?_⟩
      have : b = 0 := by linarith
      rw [← e, this]; simpa using q0 w
    · refine ⟨![1, γ / a], ?_, fun w => ?_⟩
      · simp only [N2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [norm_one, one_pow]; exact le_add_of_nonneg_right (by positivity)
      · have e : a * ‖(![1, γ / a] : Fin 2 → ℂ) ⬝ᵥ w‖ ^ 2 +
            (a * b - (γ.re ^ 2 + γ.im ^ 2)) / a * ‖w 1‖ ^ 2 = qf S (g.mulVec w) := by
          rw [h, dot_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, nsq,
            Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re,
            Complex.div_ofReal_im, Complex.one_re, Complex.one_im]
          field_simp
          ring
        rw [← e]
        have e1 : 0 ≤ (a * b - (γ.re ^ 2 + γ.im ^ 2)) / a * ‖w 1‖ ^ 2 :=
          mul_nonneg (div_nonneg (by linarith) a1.le) (by positivity)
        have e2 : (a + b) / 2 * ‖(![1, γ / a] : Fin 2 → ℂ) ⬝ᵥ w‖ ^ 2 ≤
            a * ‖(![1, γ / a] : Fin 2 → ℂ) ⬝ᵥ w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
  · rcases b0.eq_or_lt with e | b1
    · refine ⟨![1, 0], by simp [N2], fun w => ?_⟩
      have : a = 0 := by linarith
      rw [← e, this]; simpa using q0 w
    · refine ⟨![(starRingEnd ℂ) γ / b, 1], ?_, fun w => ?_⟩
      · simp only [N2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [norm_one, one_pow]; exact le_add_of_nonneg_left (by positivity)
      · have e : b * ‖(![(starRingEnd ℂ) γ / b, 1] : Fin 2 → ℂ) ⬝ᵥ w‖ ^ 2 +
            (a * b - (γ.re ^ 2 + γ.im ^ 2)) / b * ‖w 0‖ ^ 2 = qf S (g.mulVec w) := by
          rw [h, dot_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, nsq,
            Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re,
            Complex.div_ofReal_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
          field_simp
          ring
        rw [← e]
        have e1 : 0 ≤ (a * b - (γ.re ^ 2 + γ.im ^ 2)) / b * ‖w 0‖ ^ 2 :=
          mul_nonneg (div_nonneg (by linarith) b1.le) (by positivity)
        have e2 : (a + b) / 2 * ‖(![(starRingEnd ℂ) γ / b, 1] : Fin 2 → ℂ) ⬝ᵥ w‖ ^ 2 ≤
            b * ‖(![(starRingEnd ℂ) γ / b, 1] : Fin 2 → ℂ) ⬝ᵥ w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith

lemma mulVec_e0 (g : Matrix (Fin 2) (Fin 2) ℂ) : g.mulVec ![1, 0] = fun i => g i 0 := by
  funext i; rw [Matrix.mulVec, dot_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

lemma mulVec_e1 (g : Matrix (Fin 2) (Fin 2) ℂ) : g.mulVec ![0, 1] = fun i => g i 1 := by
  funext i; rw [Matrix.mulVec, dot_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

lemma N2_e : N2 ![1, 0] = 1 ∧ N2 ![0, 1] = 1 := by
  constructor <;> simp [N2]

/-- bounds of a form in a frame of determinant 1 bound the root of its determinant -/
lemma form_D {S : QForm} (hS : QWUpper.Pos S) {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : g.det = 1) :
    (∀ M : ℝ, 0 ≤ M → (∀ w, qf S (g.mulVec w) ≤ M * N2 w) → QWUpper.D S ≤ M) ∧
    (∀ m : ℝ, 0 < m → (∀ w, m * N2 w ≤ qf S (g.mulVec w)) → m ≤ QWUpper.D S) := by
  obtain ⟨γ, h, d⟩ := herm S g
  rw [hg, norm_one, one_pow, mul_one, ← QWUpper.D_sq hS] at d
  have D0 := QWUpper.D_pos hS
  have a0 := qf_nonneg hS (fun i => g i 0)
  have b0 := qf_nonneg hS (fun i => g i 1)
  constructor
  · intro M hM H
    have h1 := H ![1, 0]
    have h2 := H ![0, 1]
    rw [mulVec_e0, N2_e.1, mul_one] at h1
    rw [mulVec_e1, N2_e.2, mul_one] at h2
    refine (abs_le_of_sq_le_sq' ?_ hM).2
    have := mul_le_mul h1 h2 b0 hM
    nlinarith [sq_nonneg ‖γ‖]
  · intro m hm H
    have h1 := H ![1, 0]
    rw [mulVec_e0, N2_e.1, mul_one] at h1
    have h3 := H ![-γ, qf S (fun i => g i 0)]
    rw [h] at h3
    generalize qf S (fun i => g i 0) = a at h1 h3 d a0 ⊢
    generalize qf S (fun i => g i 1) = b at h3 d b0 ⊢
    simp only [N2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, nsq,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im] at h3
    rw [nsq] at d
    have h4 : m * a ^ 2 ≤ a * QWUpper.D S ^ 2 := by
      rw [← d]; nlinarith [mul_nonneg hm.le (add_nonneg (sq_nonneg γ.re) (sq_nonneg γ.im))]
    have a1 : 0 < a := by linarith
    have h5 : m * a ≤ QWUpper.D S ^ 2 := le_of_mul_le_mul_left (by linarith) a1
    refine (abs_le_of_sq_le_sq' ?_ D0.le).2
    nlinarith

end A5
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (N2)
open Finset
open scoped Matrix
namespace QX
namespace A5

lemma sphere_compact : IsCompact {v : Fin 2 → ℂ | N2 v = 1} := by
  have c : Continuous N2 := by unfold N2; fun_prop
  refine (isCompact_closedBall (0 : Fin 2 → ℂ) 1).of_isClosed_subset
    (isClosed_eq c continuous_const) fun v hv => ?_
  have hv : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 := hv
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2
  fin_cases i
  · change ‖v 0‖ ^ 2 ≤ 1 ^ 2; nlinarith [sq_nonneg ‖v 1‖]
  · change ‖v 1‖ ^ 2 ≤ 1 ^ 2; nlinarith [sq_nonneg ‖v 0‖]

/-- the sum of the three rows -/
noncomputable def tri (A B : Matrix (Fin 2) (Fin 2) ℝ) (l w : Fin 2 → ℂ) : ℝ :=
  ‖l ⬝ᵥ w‖ ^ 2 + ‖l ⬝ᵥ ((B * A).map Complex.ofReal).mulVec w‖ ^ 2 +
    ‖l ⬝ᵥ ((A * B * A).map Complex.ofReal).mulVec w‖ ^ 2

lemma tri_cont : Continuous (fun q : (V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) ×
    (Fin 2 → ℂ) × (Fin 2 → ℂ) => tri q.1.2.1 q.1.2.2 q.2.1 q.2.2) := by
  have a : Continuous (fun q : (V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) ×
    (Fin 2 → ℂ) × (Fin 2 → ℂ) => q.1.2.1) := by fun_prop
  have b : Continuous (fun q : (V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) ×
    (Fin 2 → ℂ) × (Fin 2 → ℂ) => q.1.2.2) := by fun_prop
  have l : Continuous (fun q : (V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) ×
    (Fin 2 → ℂ) × (Fin 2 → ℂ) => q.2.1) := by fun_prop
  have w : Continuous (fun q : (V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) ×
    (Fin 2 → ℂ) × (Fin 2 → ℂ) => q.2.2) := by fun_prop
  have ba := (b.matrix_mul a).matrix_map Complex.continuous_ofReal
  have aba := ((a.matrix_mul b).matrix_mul a).matrix_map Complex.continuous_ofReal
  exact (((l.dotProduct w).norm.pow 2).add ((l.dotProduct (ba.matrix_mulVec w)).norm.pow 2)).add
    ((l.dotProduct (aba.matrix_mulVec w)).norm.pow 2)

lemma map_mul_ofReal (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

lemma map_det_ofReal (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.map Complex.ofReal).det = ((A.det : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.map_apply]; push_cast; rfl

lemma tri_pos {R : ℝ} {s : Bool} {p : V3} {A B : Matrix (Fin 2) (Fin 2) ℝ} (h : NP R s p A B)
    {l w : Fin 2 → ℂ} (hl : 0 < N2 l) (hw : 0 < N2 w) : 0 < tri A B l w := by
  obtain ⟨hA, hB, hC⟩ := np_det h
  have G := box_G h.1
  refine lt_of_le_of_ne (by unfold tri; positivity) fun h0 => ?_
  unfold tri at h0
  have p1 := sq_nonneg ‖l ⬝ᵥ w‖
  have p2 := sq_nonneg ‖l ⬝ᵥ ((B * A).map Complex.ofReal).mulVec w‖
  have p3 := sq_nonneg ‖l ⬝ᵥ ((A * B * A).map Complex.ofReal).mulVec w‖
  have z1 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : ‖l ⬝ᵥ w‖ ^ 2 = 0))
  have z2 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (by linarith : ‖l ⬝ᵥ ((B * A).map Complex.ofReal).mulVec w‖ ^ 2 = 0))
  have z3 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (by linarith : ‖l ⬝ᵥ ((A * B * A).map Complex.ofReal).mulVec w‖ ^ 2 = 0))
  rw [map_mul_ofReal] at z2
  rw [map_mul_ofReal, map_mul_ofReal] at z3
  have q := three_zero (by rw [map_det_ofReal, hA, Complex.ofReal_one])
    (by rw [map_det_ofReal, hB, Complex.ofReal_one]) hw hl z1 z2 z3
  have e : (A.map Complex.ofReal * B.map Complex.ofReal -
      B.map Complex.ofReal * A.map Complex.ofReal) = (A * B - B * A).map Complex.ofReal := by
    rw [← map_mul_ofReal, ← map_mul_ofReal]
    ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, Complex.ofReal_sub]
  rw [e, map_det_ofReal, hC] at q
  have q := Complex.ofReal_eq_zero.1 q
  linarith

lemma N2_smul (a : ℂ) (v : Fin 2 → ℂ) : N2 (a • v) = ‖a‖ ^ 2 * N2 v := by
  simp only [N2, Pi.smul_apply, smul_eq_mul, norm_mul]; ring

lemma tri_smul (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℂ) (l w : Fin 2 → ℂ) :
    tri A B (a • l) (b • w) = ‖a‖ ^ 2 * ‖b‖ ^ 2 * tri A B l w := by
  unfold tri
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, norm_mul]
  ring

lemma three_one (R : ℝ) (s : Bool) : ∃ c : ℝ, 0 < c ∧ ∀ (p : V3)
    (A B : Matrix (Fin 2) (Fin 2) ℝ), NP R s p A B → ∀ l w : Fin 2 → ℂ,
      c * (N2 l * N2 w) ≤ tri A B l w := by
  obtain ⟨C, hC⟩ := ((np_compact R s).prod
    (sphere_compact.prod sphere_compact)).exists_bound_of_continuousOn
    (tri_cont.continuousOn.inv₀ fun q hq => (tri_pos hq.1 (by rw [hq.2.1]; exact one_pos)
      (by rw [hq.2.2]; exact one_pos)).ne')
  refine ⟨1 / (|C| + 1), by positivity, fun p A B h l w => ?_⟩
  have t0 : 0 ≤ tri A B l w := by unfold tri; positivity
  rcases (N2_nonneg l).eq_or_lt with hl | hl
  · rw [← hl, zero_mul, mul_zero]; exact t0
  rcases (N2_nonneg w).eq_or_lt with hw | hw
  · rw [← hw, mul_zero, mul_zero]; exact t0
  have nn {x : ℝ} (hx : 0 < x) : ‖(((√x)⁻¹ : ℝ) : ℂ)‖ ^ 2 = x⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hx.le]
  have b := hC ((p, A, B), (((√(N2 l))⁻¹ : ℝ) : ℂ) • l, (((√(N2 w))⁻¹ : ℝ) : ℂ) • w)
    ⟨h, by change N2 _ = 1; rw [N2_smul, nn hl, inv_mul_cancel₀ hl.ne'],
      by change N2 _ = 1; rw [N2_smul, nn hw, inv_mul_cancel₀ hw.ne']⟩
  have tp := tri_pos h hl hw
  change ‖(tri A B _ _)⁻¹‖ ≤ C at b
  rw [tri_smul, nn hl, nn hw, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity)] at b
  have b' : N2 l * N2 w ≤ (|C| + 1) * tri A B l w := by
    have e : ((N2 l)⁻¹ * (N2 w)⁻¹ * tri A B l w)⁻¹ * tri A B l w = N2 l * N2 w := by field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_right (b.trans (by linarith [le_abs_self C])) t0
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact b'

/-- Three rows that are never all parallel. -/
theorem three_rows (R : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ (s : Bool) (p : V3)
    (A B : Matrix (Fin 2) (Fin 2) ℝ), NP R s p A B → ∀ l w : Fin 2 → ℂ,
      c * (N2 l * N2 w) ≤ ‖l ⬝ᵥ w‖ ^ 2 +
        ‖l ⬝ᵥ ((B * A).map Complex.ofReal).mulVec w‖ ^ 2 +
        ‖l ⬝ᵥ ((A * B * A).map Complex.ofReal).mulVec w‖ ^ 2 := by
  obtain ⟨c, hc, h⟩ := three_one R true
  obtain ⟨d, hd, h'⟩ := three_one R false
  refine ⟨min c d, lt_min hc hd, fun s p A B hn l w => ?_⟩
  have q : 0 ≤ N2 l * N2 w := mul_nonneg (N2_nonneg l) (N2_nonneg w)
  cases s
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) q).trans (h' p A B hn l w)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) q).trans (h p A B hn l w)

lemma sin_of_box {R θ : ℝ} {k : ℕ} (h : pt k θ ∈ Box R) : 1 / 10 ≤ Real.sin θ ^ 2 := by
  have := h.2.2.2.1
  rw [O.Gi_pt] at this; unfold Iv at this; linarith

/-- one matrix in the scaled frame -/
lemma scale {M E : Matrix (Fin 2) (Fin 2) ℂ} {n m b c L : ℝ} (hL : 0 < L)
    (h : M * E = E * !![(n : ℂ), (b : ℂ); (c : ℂ), (m : ℂ)]) :
    M * (E * !![((√L : ℝ) : ℂ), 0; 0, (((√L)⁻¹ : ℝ) : ℂ)]) =
      E * !![((√L : ℝ) : ℂ), 0; 0, (((√L)⁻¹ : ℝ) : ℂ)] *
        (!![n, b / L; c * L, m] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  have q0 := Real.sqrt_pos.2 hL
  have q := Real.mul_self_sqrt hL.le
  have e1 : b * (√L)⁻¹ = √L * (b / L) := by field_simp; rw [sq, q]
  have e2 : c * √L = (√L)⁻¹ * (c * L) := by field_simp; rw [sq, q]
  have e1' : (b : ℂ) * (((√L)⁻¹ : ℝ) : ℂ) = ((√L : ℝ) : ℂ) * ((b / L : ℝ) : ℂ) := by
    exact_mod_cast e1
  have e2' : (c : ℂ) * ((√L : ℝ) : ℂ) = (((√L)⁻¹ : ℝ) : ℂ) * ((c * L : ℝ) : ℂ) := by
    exact_mod_cast e2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, mul_zero, zero_mul, add_zero, zero_add]
  · exact mul_comm _ _
  · exact e1'
  · exact e2'
  · exact mul_comm _ _

/-- In the scaled frame the two matrices are a real normal pair. -/
theorem pair {R : ℝ} {s : Bool} {θ : ℝ} {E : Matrix (Fin 2) (Fin 2) ℂ} {b c : ℕ → ℝ}
    (h : Red s θ E b c) (k : ℕ) (hp : pt (k + 1) θ ∈ Box R) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (hg : g = E * !![((Real.sqrt (len b k) : ℝ) : ℂ), 0; 0, (((Real.sqrt (len b k))⁻¹ : ℝ) : ℂ)]) :
    g.det = 1 ∧ ∃ A B, NP R (lb s (k + 1)) (pt (k + 1) θ) A B ∧
      Mk (k + 1) θ * g = g * A.map Complex.ofReal ∧ Mk k θ * g = g * B.map Complex.ofReal := by
  have L0 := (A4.len_mul (sin_of_box hp) h k).1
  have q0 := Real.sqrt_pos.2 L0
  have L2 : len b k ^ 2 = b (k + 1) ^ 2 + b k ^ 2 := by unfold len; exact Real.sq_sqrt (by positivity)
  obtain ⟨m1, m2, m3, m4⟩ := A3.red_mul h k
  have h1 := h.2 (k + 1)
  have h0 := h.2 k
  have hv : val (lb s k) = -val (lb s (k + 1)) := by rw [A3.val_lb_succ, neg_neg]
  rw [hv] at h0
  rw [← A3.nu_pt (k + 1) θ] at h0 h1
  subst hg
  refine ⟨?_, _, _, ⟨hp, b (k + 1) / len b k, b k / len b k, c (k + 1) * len b k, c k * len b k,
    ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩, ?_, ?_⟩
  · rw [Matrix.det_mul, h.1, one_mul, Matrix.det_fin_two_of, mul_zero, sub_zero,
      ← Complex.ofReal_mul, mul_inv_cancel₀ q0.ne', Complex.ofReal_one]
  · rw [div_pow, div_pow, ← add_div, L2, div_self (by rw [← L2]; positivity)]
  · rw [← m1]; field_simp
  · rw [← m2]; field_simp
  · rw [← m3]; field_simp
  · rw [← m4]; field_simp
  · exact scale L0 h1
  · refine scale L0 (h0.trans ?_)
    have e : (pt (k + 1) θ).2.2 = X k θ := rfl
    rw [e, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]

end A5
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (N2)
open Finset
open scoped Matrix
namespace QX
namespace A5

lemma ent_mul {A B : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ a)
    (hb : ∀ i j, ‖B i j‖ ≤ b) (i j : Fin 2) : ‖(A * B) i j‖ ≤ 2 * (a * b) := by
  have a0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 0)
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  linarith [mul_le_mul (ha i 0) (hb 0 j) (norm_nonneg _) a0,
    mul_le_mul (ha i 1) (hb 1 j) (norm_nonneg _) a0]

lemma N2_mulVec_le {A : Matrix (Fin 2) (Fin 2) ℂ} {a : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ a)
    (v : Fin 2 → ℂ) : N2 (A.mulVec v) ≤ 4 * a ^ 2 * N2 v := by
  have a0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 0)
  have r (i : Fin 2) : ‖A.mulVec v i‖ ^ 2 ≤ 2 * a ^ 2 * N2 v := by
    have h1 : ‖A.mulVec v i‖ ≤ a * (‖v 0‖ + ‖v 1‖) := by
      rw [Matrix.mulVec, dot_two]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (ha i 0) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (ha i 1) (norm_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    have h2 : (‖v 0‖ + ‖v 1‖) ^ 2 ≤ 2 * N2 v := by
      unfold N2; nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖)]
    calc (a * (‖v 0‖ + ‖v 1‖)) ^ 2 = a ^ 2 * (‖v 0‖ + ‖v 1‖) ^ 2 := by ring
      _ ≤ a ^ 2 * (2 * N2 v) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * a ^ 2 * N2 v := by ring
  have e : N2 (A.mulVec v) = ‖A.mulVec v 0‖ ^ 2 + ‖A.mulVec v 1‖ ^ 2 := rfl
  rw [e]; linarith [r 0, r 1]

lemma inv_mul_self' {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : g.det = 1) : g⁻¹ * g = 1 :=
  Matrix.nonsing_inv_mul _ (by rw [hg]; exact isUnit_one)

lemma mul_inv_self' {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : g.det = 1) : g * g⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [hg]; exact isUnit_one)

lemma N2_le_inv {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : g.det = 1) {a : ℝ}
    (ha : ∀ i j, ‖g⁻¹ i j‖ ≤ a) (w : Fin 2 → ℂ) : N2 w ≤ 4 * a ^ 2 * N2 (g.mulVec w) := by
  have h := N2_mulVec_le ha (g.mulVec w)
  rwa [Matrix.mulVec_mulVec, inv_mul_self' hg, Matrix.one_mulVec] at h

lemma qf_mono (k : ℕ) (θ : ℝ) (v : Fin 2 → ℂ) : qf (QQ k θ) v ≤ qf (QQ (k + 1) θ) v := by
  cases k with
  | zero => exact le_rfl
  | succ k => rw [qf_succ]; exact le_add_of_nonneg_right (qf_nonneg (QQ_pos k θ) _)

lemma qf_mono_le {j k : ℕ} (h : j ≤ k) (θ : ℝ) (v : Fin 2 → ℂ) :
    qf (QQ j θ) v ≤ qf (QQ k θ) v :=
  monotone_nat_of_le_succ (f := fun n => qf (QQ n θ) v) (fun n => qf_mono n θ v) h

lemma qf_zero (θ : ℝ) (v : Fin 2 → ℂ) : qf (QQ 0 θ) v = N2 v := by
  have e : QQ 0 θ = ⟨1, 0, 0⟩ := rfl
  rw [qf_eq, e]; unfold N2; ring

lemma N2_le_qf' (k : ℕ) (θ : ℝ) (v : Fin 2 → ℂ) : N2 v ≤ qf (QQ k θ) v := by
  rw [← qf_zero θ v]; exact qf_mono_le (Nat.zero_le k) θ v

/-- the matrices of one level are bounded on the circle -/
lemma Mk_bd (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ θ i j, ‖Mk k θ i j‖ ≤ C := by
  have base (p q r : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 5 / 3) (h2 : 0 ≤ r) (h3 : r ≤ 4 / 3) (θ : ℝ)
      (i j : Fin 2) : ‖mat ⟨p * Real.cos θ, p * Real.sin θ, r, 0⟩ i j‖ ≤ 4 := by
    have c := Real.abs_cos_le_one θ
    have s := Real.abs_sin_le_one θ
    have k1 : |p * Real.cos θ| ≤ 5 / 3 := by
      rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg (Real.cos θ)]
    have k2 : |p * Real.sin θ| ≤ 5 / 3 := by
      rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg (Real.sin θ)]
    have k3 : |r| ≤ 4 / 3 := by rwa [abs_of_nonneg h2]
    fin_cases i <;> fin_cases j <;> refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    · change |p * Real.cos θ| + |p * Real.sin θ| ≤ 4; linarith
    · change |r| + |(0 : ℝ)| ≤ 4; rw [abs_zero]; linarith
    · change |r| + |-(0 : ℝ)| ≤ 4; rw [neg_zero, abs_zero]; linarith
    · change |p * Real.cos θ| + |-(p * Real.sin θ)| ≤ 4; rw [abs_neg]; linarith
  have H : (∃ C : ℝ, 1 ≤ C ∧ ∀ θ i j, ‖Mk k θ i j‖ ≤ C) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ θ i j, ‖Mk (k + 1) θ i j‖ ≤ C := by
    induction k with
    | zero =>
      exact ⟨⟨4, by norm_num, fun θ i j => base (5 / 3) 0 (4 / 3) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) θ i j⟩,
        ⟨4, by norm_num, fun θ i j => base (13 / 12) 0 (5 / 12) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) θ i j⟩⟩
    | succ k ih =>
      obtain ⟨⟨C, hC, h⟩, D, hD, h'⟩ := ih
      refine ⟨⟨D, hD, h'⟩, 2 * (C * D), by nlinarith, fun θ i j => ?_⟩
      rw [A3.Mk_succ]
      exact ent_mul (h θ) (h' θ) i j
  exact H.1

lemma qf_bd (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ θ v, qf (QQ k θ) v ≤ C * N2 v := by
  have H : (∃ C : ℝ, 1 ≤ C ∧ ∀ θ v, qf (QQ k θ) v ≤ C * N2 v) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ θ v, qf (QQ (k + 1) θ) v ≤ C * N2 v := by
    induction k with
    | zero =>
      exact ⟨⟨1, le_rfl, fun θ v => by rw [qf_zero, one_mul]⟩,
        ⟨1, le_rfl, fun θ v => by
          have e : qf (QQ (0 + 1) θ) v = qf (QQ 0 θ) v := rfl
          rw [e, qf_zero, one_mul]⟩⟩
    | succ k ih =>
      obtain ⟨⟨C, hC, h⟩, D, hD, h'⟩ := ih
      obtain ⟨M, hM, hm⟩ := Mk_bd (k + 1)
      refine ⟨⟨D, hD, h'⟩, D + C * (4 * M ^ 2), by nlinarith [sq_nonneg M], fun θ v => ?_⟩
      rw [qf_succ]
      have a := h θ ((Mk (k + 1) θ).mulVec v)
      have b := mul_le_mul_of_nonneg_left (N2_mulVec_le (hm θ) v) (by linarith : 0 ≤ C)
      linarith [h' θ v]
  exact H.1

/-- a uniform bound over the first levels -/
lemma upto_bd {P : ℕ → ℝ → Prop} (hP : ∀ k C D, C ≤ D → P k C → P k D)
    (h : ∀ k, ∃ C : ℝ, 1 ≤ C ∧ P k C) (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ n, P k C := by
  induction n with
  | zero =>
    obtain ⟨C, hC, q⟩ := h 0
    exact ⟨C, hC, fun k hk => by rw [Nat.le_zero.1 hk]; exact q⟩
  | succ n ih =>
    obtain ⟨C, hC, q⟩ := ih
    obtain ⟨D, hD, r⟩ := h (n + 1)
    refine ⟨max C D, hC.trans (le_max_left _ _), fun k hk => ?_⟩
    rcases Nat.lt_or_ge n k with h1 | h1
    · rw [show k = n + 1 by omega]; exact hP _ _ _ (le_max_right _ _) r
    · exact hP _ _ _ (le_max_left _ _) (q k h1)

lemma len_le (b : ℕ → ℝ) (k : ℕ) : len b k ≤ |b (k + 1)| + |b k| := by
  unfold len
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_abs (b (k + 1)), sq_abs (b k), mul_nonneg (abs_nonneg (b (k + 1))) (abs_nonneg (b k))]

/-- the lengths of the first levels are bounded -/
lemma len_small (R C₀ : ℝ) (n : ℕ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ (s : Bool) (θ : ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℂ) (b c : ℕ → ℝ) (k : ℕ), k ≤ n → pt (k + 1) θ ∈ Box R →
    Red s θ E b c → (∀ i j, ‖E i j‖ ≤ C₀) → (∀ i j, ‖E⁻¹ i j‖ ≤ C₀) →
    1 / L ≤ len b k ∧ len b k ≤ L ∧ 1 / L ≤ len c k ∧ len c k ≤ L := by
  obtain ⟨M, hM, hm⟩ := upto_bd (P := fun k C => ∀ θ i j, ‖Mk k θ i j‖ ≤ C)
    (fun k C D h q θ i j => (q θ i j).trans h) Mk_bd (n + 1)
  obtain ⟨C, hC, hf⟩ := A4.ff_bound R
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * (C₀ * (2 * (M * C₀))) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; nlinarith [mul_nonneg (sq_nonneg C₀) (by linarith : 0 ≤ M)]
  have key (s : Bool) (θ : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ) (b c : ℕ → ℝ) (h : Red s θ E b c)
      (h1 : ∀ i j, ‖E i j‖ ≤ C₀) (h2 : ∀ i j, ‖E⁻¹ i j‖ ≤ C₀) (k : ℕ) (hk : k ≤ n + 1) :
      |b k| ≤ B ∧ |c k| ≤ B := by
    have e := h.2 k
    have e' : E⁻¹ * (Mk k θ * E) = !![((X k θ * (1 + val (lb s k) * nu (pt 0 θ)) : ℝ) : ℂ),
        ((b k : ℝ) : ℂ); ((c k : ℝ) : ℂ), ((X k θ * (1 - val (lb s k) * nu (pt 0 θ)) : ℝ) : ℂ)] := by
      rw [e, ← Matrix.mul_assoc, inv_mul_self' h.1, Matrix.one_mul]
    have q := ent_mul h2 (ent_mul (hm k hk θ) h1)
    rw [e', ← hB] at q
    have q1 := q 0 1
    have q2 := q 1 0
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.norm_real, Real.norm_eq_abs] at q1 q2
    exact ⟨q1, q2⟩
  refine ⟨C * (2 * B + 1), by nlinarith, fun s θ E b c k hk hp h h1 h2 => ?_⟩
  obtain ⟨p1, p2, p3⟩ := A4.len_mul (sin_of_box hp) h k
  obtain ⟨-, -, f1, -⟩ := hf (lb s (k + 1)) (pt (k + 1) θ) hp
  have b1 := (key s θ E b c h h1 h2 k (by omega))
  have b2 := (key s θ E b c h h1 h2 (k + 1) (by omega))
  have lb1 : len b k ≤ 2 * B + 1 := (len_le b k).trans (by linarith [b1.1, b2.1])
  have lc1 : len c k ≤ 2 * B + 1 := (len_le c k).trans (by linarith [b1.2, b2.2])
  have C0 : 0 < C := by linarith
  have h3 : 1 / C ≤ len b k * len c k := by
    rw [p3]
    refine Real.le_sqrt_of_sq_le (le_trans ?_ f1)
    rw [sq]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one C0).2 hC)
  have h4 : 1 ≤ C * (len b k * len c k) := by
    have := mul_le_mul_of_nonneg_left h3 C0.le
    rwa [mul_one_div_cancel C0.ne'] at this
  have B1 : 0 < 2 * B + 1 := by linarith
  refine ⟨?_, lb1.trans (by nlinarith), ?_, lc1.trans (by nlinarith)⟩
  · rw [div_le_iff₀ (by positivity)]
    calc 1 ≤ C * (len b k * len c k) := h4
      _ ≤ C * (len b k * (2 * B + 1)) := by gcongr
      _ = _ := by ring
  · rw [div_le_iff₀ (by positivity)]
    calc 1 ≤ C * (len b k * len c k) := h4
      _ ≤ C * ((2 * B + 1) * len c k) := by gcongr
      _ = _ := by ring

/-- the matrices of the later levels in the frame of one level -/
lemma word (C : ℝ) (hC : 1 ≤ C) (m : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ (θ : ℝ) (i : ℕ)
    (g A B : Matrix (Fin 2) (Fin 2) ℂ), Mk (i + 1) θ * g = g * A → Mk i θ * g = g * B →
    (∀ i j, ‖A i j‖ ≤ C) → (∀ i j, ‖B i j‖ ≤ C) →
    ∃ N, Mk (i + m) θ * g = g * N ∧ ∀ i j, ‖N i j‖ ≤ D := by
  have H : (∃ D : ℝ, 1 ≤ D ∧ ∀ (θ : ℝ) (i : ℕ)
      (g A B : Matrix (Fin 2) (Fin 2) ℂ), Mk (i + 1) θ * g = g * A → Mk i θ * g = g * B →
      (∀ i j, ‖A i j‖ ≤ C) → (∀ i j, ‖B i j‖ ≤ C) →
      ∃ N, Mk (i + m) θ * g = g * N ∧ ∀ i j, ‖N i j‖ ≤ D) ∧ ∃ D : ℝ, 1 ≤ D ∧ ∀ (θ : ℝ) (i : ℕ)
      (g A B : Matrix (Fin 2) (Fin 2) ℂ), Mk (i + 1) θ * g = g * A → Mk i θ * g = g * B →
      (∀ i j, ‖A i j‖ ≤ C) → (∀ i j, ‖B i j‖ ≤ C) →
      ∃ N, Mk (i + (m + 1)) θ * g = g * N ∧ ∀ i j, ‖N i j‖ ≤ D := by
    induction m with
    | zero => exact ⟨⟨C, hC, fun θ i g A B h1 h2 h3 h4 => ⟨B, h2, h4⟩⟩,
        ⟨C, hC, fun θ i g A B h1 h2 h3 h4 => ⟨A, h1, h3⟩⟩⟩
    | succ m ih =>
      obtain ⟨⟨D, hD, h⟩, D', hD', h'⟩ := ih
      refine ⟨⟨D', hD', h'⟩, 2 * (D * D'), by nlinarith, fun θ i g A B h1 h2 h3 h4 => ?_⟩
      obtain ⟨N, n1, n2⟩ := h θ i g A B h1 h2 h3 h4
      obtain ⟨N', n1', n2'⟩ := h' θ i g A B h1 h2 h3 h4
      refine ⟨N * N', ?_, ent_mul n2 n2'⟩
      rw [show i + (m + 1 + 1) = i + m + 2 by ring, A3.Mk_succ, Matrix.mul_assoc,
        show i + m + 1 = i + (m + 1) by ring, n1', ← Matrix.mul_assoc, n1, Matrix.mul_assoc]
  exact H.1

/-- upper bound of the later forms in the frame of one level -/
lemma up_all (C : ℝ) (hC : 1 ≤ C) (m : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ (θ : ℝ) (i : ℕ)
    (g A B : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ), Mk (i + 1) θ * g = g * A → Mk i θ * g = g * B →
    (∀ i j, ‖A i j‖ ≤ C) → (∀ i j, ‖B i j‖ ≤ C) → 0 ≤ t →
    (∀ w, qf (QQ (i + 1) θ) (g.mulVec w) ≤ t * N2 w) →
    ∀ w, qf (QQ (i + m) θ) (g.mulVec w) ≤ D * t * N2 w := by
  have H : (∃ D : ℝ, 1 ≤ D ∧ ∀ (θ : ℝ) (i : ℕ)
      (g A B : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ), Mk (i + 1) θ * g = g * A → Mk i θ * g = g * B →
      (∀ i j, ‖A i j‖ ≤ C) → (∀ i j, ‖B i j‖ ≤ C) → 0 ≤ t →
      (∀ w, qf (QQ (i + 1) θ) (g.mulVec w) ≤ t * N2 w) →
      ∀ w, qf (QQ (i + m) θ) (g.mulVec w) ≤ D * t * N2 w) ∧ ∃ D : ℝ, 1 ≤ D ∧ ∀ (θ : ℝ) (i : ℕ)
      (g A B : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ), Mk (i + 1) θ * g = g * A → Mk i θ * g = g * B →
      (∀ i j, ‖A i j‖ ≤ C) → (∀ i j, ‖B i j‖ ≤ C) → 0 ≤ t →
      (∀ w, qf (QQ (i + 1) θ) (g.mulVec w) ≤ t * N2 w) →
      ∀ w, qf (QQ (i + (m + 1)) θ) (g.mulVec w) ≤ D * t * N2 w := by
    induction m with
    | zero => exact ⟨⟨1, le_rfl, fun θ i g A B t h1 h2 h3 h4 h5 h6 w => by
          rw [one_mul]; exact (qf_mono i θ _).trans (h6 w)⟩,
        ⟨1, le_rfl, fun θ i g A B t h1 h2 h3 h4 h5 h6 w => by rw [one_mul]; exact h6 w⟩⟩
    | succ m ih =>
      obtain ⟨⟨D, hD, h⟩, D', hD', h'⟩ := ih
      obtain ⟨M, hM, hw⟩ := word C hC (m + 1)
      refine ⟨⟨D', hD', h'⟩, D' + D * (4 * M ^ 2), by nlinarith [sq_nonneg M],
        fun θ i g A B t h1 h2 h3 h4 h5 h6 w => ?_⟩
      obtain ⟨N, n1, n2⟩ := hw θ i g A B h1 h2 h3 h4
      have a := h θ i g A B t h1 h2 h3 h4 h5 h6 (N.mulVec w)
      have a' := h' θ i g A B t h1 h2 h3 h4 h5 h6 w
      have b := mul_le_mul_of_nonneg_left (N2_mulVec_le n2 w)
        (mul_nonneg (by linarith : 0 ≤ D) h5)
      rw [show i + (m + 1 + 1) = i + m + 2 by ring, qf_succ, Matrix.mulVec_mulVec,
        show i + m + 1 = i + (m + 1) by ring, n1, ← Matrix.mulVec_mulVec]
      linarith
  exact H.1

/-- lower bound for the block form some levels later -/
lemma low_all (R : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ (s : Bool) (p : V3) (θ : ℝ) (i : ℕ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) (A B : Matrix (Fin 2) (Fin 2) ℝ), NP R s p A B →
    Mk (i + 1) θ * g = g * A.map Complex.ofReal → Mk i θ * g = g * B.map Complex.ofReal →
    ∀ w, c * (qf (QQ (i + 1) θ) (fun j => g j 0) + qf (QQ (i + 1) θ) (fun j => g j 1)) * N2 w ≤
      qf (QQ (i + 4) θ) (g.mulVec w) := by
  obtain ⟨c, hc, h⟩ := three_rows R
  refine ⟨c / 2, by positivity, fun s p θ i g A B hn hA hB w => ?_⟩
  have P := QQ_pos (i + 1) θ
  obtain ⟨l, l1, hl⟩ := form_row P g
  have t0 := add_nonneg (qf_nonneg P (fun j => g j 0)) (qf_nonneg P (fun j => g j 1))
  generalize qf (QQ (i + 1) θ) (fun j => g j 0) + qf (QQ (i + 1) θ) (fun j => g j 1) = t at hl t0 ⊢
  have m2 : Mk (i + 2) θ * g = g * (B * A).map Complex.ofReal := by
    rw [A3.Mk_succ, Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hB, Matrix.mul_assoc, map_mul_ofReal]
  have m3 : Mk (i + 3) θ * g = g * (A * B * A).map Complex.ofReal := by
    rw [show i + 3 = i + 1 + 2 by ring, A3.Mk_succ, Matrix.mul_assoc, show i + 1 + 1 = i + 2 by ring,
      m2, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, ← map_mul_ofReal, Matrix.mul_assoc]
  have q4 := qf_succ (i + 2) θ (g.mulVec w)
  have q3 := qf_succ (i + 1) θ (g.mulVec w)
  rw [show i + 2 + 1 = i + 3 by ring, Matrix.mulVec_mulVec, m3, ← Matrix.mulVec_mulVec] at q4
  rw [show i + 1 + 1 = i + 2 by ring, Matrix.mulVec_mulVec, m2, ← Matrix.mulVec_mulVec] at q3
  have r1 := qf_mono (i + 1) θ (g.mulVec w)
  have r2 := qf_mono (i + 1) θ (g.mulVec (((A * B * A).map Complex.ofReal).mulVec w))
  have z := h s p A B hn l w
  have z' := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ t / 2)
  have y : c * (N2 w) ≤ c * (N2 l * N2 w) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (N2_nonneg w) l1) hc.le
  have y' := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ t / 2)
  have h1 := hl w
  have h2 := hl (((B * A).map Complex.ofReal).mulVec w)
  have h3 := hl (((A * B * A).map Complex.ofReal).mulVec w)
  change qf (QQ (i + 4) θ) _ = _ at q4
  change qf (QQ (i + 3) θ) _ = _ at q3
  change _ ≤ qf (QQ (i + 2) θ) _ at r1 r2
  rw [q4, q3]
  linarith

end A5
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (N2)
open Finset
open scoped Matrix
namespace QX
namespace A5

/-- the scaling matrix of a frame -/
noncomputable def dg (L : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((√L : ℝ) : ℂ), 0; 0, (((√L)⁻¹ : ℝ) : ℂ)]

lemma dg_mulVec (L : ℝ) (w : Fin 2 → ℂ) : (dg L).mulVec w =
    ![((√L : ℝ) : ℂ) * w 0, (((√L)⁻¹ : ℝ) : ℂ) * w 1] := by
  funext i
  rw [Matrix.mulVec, dot_two]
  fin_cases i
  · change ((√L : ℝ) : ℂ) * w 0 + 0 * w 1 = ((√L : ℝ) : ℂ) * w 0; ring
  · change 0 * w 0 + (((√L)⁻¹ : ℝ) : ℂ) * w 1 = (((√L)⁻¹ : ℝ) : ℂ) * w 1; ring

lemma N2_pair {L : ℝ} (hL : 0 < L) (x y : ℂ) :
    N2 ![((√L : ℝ) : ℂ) * x, (((√L)⁻¹ : ℝ) : ℂ) * y] = L * ‖x‖ ^ 2 + L⁻¹ * ‖y‖ ^ 2 := by
  simp only [N2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hL.le]

/-- the scaled coordinates of a vector -/
lemma dg_back {L : ℝ} (hL : 0 < L) (x : Fin 2 → ℂ) : ∃ u : Fin 2 → ℂ, (dg L).mulVec u = x ∧
    N2 u = L⁻¹ * ‖x 0‖ ^ 2 + L * ‖x 1‖ ^ 2 := by
  have q := Real.sqrt_pos.2 hL
  have q' : ((√L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast q.ne'
  refine ⟨![(((√L)⁻¹ : ℝ) : ℂ) * x 0, ((√L : ℝ) : ℂ) * x 1], ?_, ?_⟩
  · rw [dg_mulVec]
    funext i
    fin_cases i
    · change ((√L : ℝ) : ℂ) * ((((√L)⁻¹ : ℝ) : ℂ) * x 0) = x 0
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ q.ne', Complex.ofReal_one, one_mul]
    · change (((√L)⁻¹ : ℝ) : ℂ) * (((√L : ℝ) : ℂ) * x 1) = x 1
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ q.ne', Complex.ofReal_one, one_mul]
  · simp only [N2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hL.le]

/-- change between two frames with comparable lengths -/
lemma dg_change {L M K : ℝ} (hL : 0 < L) (hM : 0 < M) (h1 : L ≤ K * M) (h2 : M ≤ K * L)
    (w : Fin 2 → ℂ) : ∃ u, (dg M).mulVec w = (dg L).mulVec u ∧ N2 u ≤ K * N2 w ∧
      N2 w ≤ K * N2 u := by
  obtain ⟨u, h, e⟩ := dg_back hL ((dg M).mulVec w)
  have sM := Real.sq_sqrt hM.le
  rw [dg_mulVec] at e
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, sM] at e
  have r1 : L⁻¹ * M ≤ K := by rw [inv_mul_le_iff₀ hL]; linarith
  have r2 : L * M⁻¹ ≤ K := by rw [mul_inv_le_iff₀ hM]; exact h1
  have r3 : 1 ≤ K * (L⁻¹ * M) := by
    rw [← mul_inv_cancel₀ hL.ne']
    have := mul_le_mul_of_nonneg_right h1 (inv_pos.2 hL).le
    linarith
  have r4 : 1 ≤ K * (L * M⁻¹) := by
    rw [← mul_inv_cancel₀ hM.ne']
    have := mul_le_mul_of_nonneg_right h2 (inv_pos.2 hM).le
    linarith
  have p0 := sq_nonneg ‖w 0‖
  have p1 := sq_nonneg ‖w 1‖
  refine ⟨u, h.symm, ?_, ?_⟩
  · rw [e]; unfold N2
    linarith [mul_le_mul_of_nonneg_right r1 p0, mul_le_mul_of_nonneg_right r2 p1]
  · rw [e]; unfold N2
    linarith [mul_le_mul_of_nonneg_right r3 p0, mul_le_mul_of_nonneg_right r4 p1]

/-- lengths a bounded number of levels apart are comparable -/
lemma len_step (R : ℝ) (m : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (s : Bool) (θ : ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℂ) (b c : ℕ → ℝ) (i : ℕ), GoodR R θ (i + m) → Red s θ E b c →
    len b i ≤ K * len b (i + m) ∧ len b (i + m) ≤ K * len b i := by
  obtain ⟨C, hC, hf⟩ := A4.ff_bound R
  have C0 : 0 < C := by linarith
  induction m with
  | zero => exact ⟨1, le_rfl, fun s θ E b c i _ _ => ⟨by rw [one_mul]; rfl, by rw [one_mul]; rfl⟩⟩
  | succ m ih =>
    obtain ⟨K, hK, h⟩ := ih
    refine ⟨K * C, by nlinarith, fun s θ E b c i g r => ?_⟩
    obtain ⟨a1, a2⟩ := h s θ E b c i ⟨g.1, fun j hj => g.2 j (by omega)⟩ r
    obtain ⟨f1, f2, -, -⟩ := hf (lb s (i + m + 1)) (pt (i + m + 1) θ) (g.2 _ (by omega))
    have e := A4.ratio g.1 r (i + m)
    have l0 := (A4.len_mul g.1 r (i + m)).1
    have K0 : 0 ≤ K := by linarith
    rw [show i + (m + 1) = i + m + 1 by ring, e]
    have f1' : 1 ≤ C * ff (lb s (i + m + 1)) (pt (i + m + 1) θ) := by
      have := mul_le_mul_of_nonneg_left f1 C0.le
      rwa [mul_one_div_cancel C0.ne'] at this
    constructor
    · refine a1.trans ?_
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f1' l0.le) K0
      linarith
    · have q1 := mul_le_mul_of_nonneg_right f2 l0.le
      have q2 := mul_le_mul_of_nonneg_left a2 C0.le
      linarith

/-- the first levels -/
lemma sand_small (R C₀ : ℝ) (h0 : 1 ≤ C₀) : ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ (s : Bool) (θ : ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℂ) (b c' : ℕ → ℝ) (k : ℕ), k ≤ 4 → GoodR R θ (k + 1) →
    Red s θ E b c' → (∀ i j, ‖E i j‖ ≤ C₀) → (∀ i j, ‖E⁻¹ i j‖ ≤ C₀) → ∀ w,
      c * N2 w ≤ qf (QQ (k - 1) θ) ((E * dg (len b k)).mulVec w) ∧
      qf (QQ (k + 2) θ) ((E * dg (len b k)).mulVec w) ≤ C * N2 w := by
  obtain ⟨L, hL, hl⟩ := len_small R C₀ 4
  obtain ⟨M, hM, hm⟩ := upto_bd (P := fun k C => ∀ θ v, qf (QQ k θ) v ≤ C * N2 v)
    (fun k C D h q θ v => (q θ v).trans (mul_le_mul_of_nonneg_right h (N2_nonneg v))) qf_bd 6
  have L0 : 0 < L := by linarith
  have q1 : 1 ≤ C₀ ^ 2 := one_le_pow₀ h0
  refine ⟨1 / (4 * C₀ ^ 2 * L), M * (4 * C₀ ^ 2 * L), by positivity, ?_, ?_⟩
  · nlinarith [mul_le_mul hM (mul_le_mul q1 hL zero_le_one (by positivity)) (by norm_num)
      (by linarith)]
  intro s θ E b c' k hk g r e1 e2 w
  obtain ⟨l1, l2, -, -⟩ := hl s θ E b c' k hk (g.2 _ le_rfl) r e1 e2
  have lp : 0 < len b k := (by positivity : 0 < 1 / L).trans_le l1
  obtain ⟨u, hu, u1, u2⟩ := dg_change (L := 1) (M := len b k) (K := L) one_pos lp
    (by rw [div_le_iff₀ L0] at l1; linarith) (by linarith) w
  have eu : (dg 1).mulVec u = u := by
    rw [dg_mulVec, Real.sqrt_one, inv_one, Complex.ofReal_one, one_mul, one_mul]
    funext i; fin_cases i <;> rfl
  rw [eu] at hu
  rw [← Matrix.mulVec_mulVec, hu]
  constructor
  · rw [one_div, inv_mul_le_iff₀ (by positivity)]
    have a := N2_le_inv r.1 e2 u
    have b' := N2_le_qf' (k - 1) θ (E.mulVec u)
    calc N2 w ≤ L * N2 u := u2
      _ ≤ L * (4 * C₀ ^ 2 * N2 (E.mulVec u)) := mul_le_mul_of_nonneg_left a L0.le
      _ ≤ L * (4 * C₀ ^ 2 * qf (QQ (k - 1) θ) (E.mulVec u)) := by gcongr
      _ = _ := by ring
  · calc _ ≤ M * N2 (E.mulVec u) := hm (k + 2) (by omega) θ _
      _ ≤ M * (4 * C₀ ^ 2 * N2 u) := by gcongr; exact N2_mulVec_le e1 u
      _ ≤ M * (4 * C₀ ^ 2 * (L * N2 w)) := by gcongr
      _ = _ := by ring

/-- the later levels -/
lemma sand_large (R : ℝ) : ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ (s : Bool) (θ : ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℂ) (b c' : ℕ → ℝ) (i : ℕ), GoodR R θ (i + 6) →
    Red s θ E b c' → ∃ t : ℝ, 0 < t ∧ ∀ w,
      c * t * N2 w ≤ qf (QQ (i + 4) θ) ((E * dg (len b (i + 5))).mulVec w) ∧
      qf (QQ (i + 7) θ) ((E * dg (len b (i + 5))).mulVec w) ≤ C * t * N2 w := by
  obtain ⟨B, hB, hb⟩ := np_bound R
  obtain ⟨c, hc, hlow⟩ := low_all R
  obtain ⟨D, hD, hup⟩ := up_all B hB 7
  obtain ⟨K, hK, hk⟩ := len_step R 5
  have K0 : 0 < K := by linarith
  refine ⟨c / K, D * K, by positivity, by nlinarith, fun s θ E b c' i g r => ?_⟩
  obtain ⟨d, A, B', hn, hA, hB'⟩ := pair r i (g.2 (i + 1) (by omega)) _ rfl
  obtain ⟨k1, k2⟩ := hk s θ E b c' i ⟨g.1, fun j hj => g.2 j (by omega)⟩ r
  have p0 := (A4.len_mul g.1 r i).1
  have p5 := (A4.len_mul g.1 r (i + 5)).1
  change (E * dg (len b i)).det = 1 at d
  change _ * (E * dg (len b i)) = E * dg (len b i) * _ at hA hB'
  have P := QQ_pos (i + 1) θ
  have up := form_up P (E * dg (len b i))
  have lo := hlow _ _ θ i _ A B' hn hA hB'
  have tD := (form_D P d).1 _ (add_nonneg (qf_nonneg P _) (qf_nonneg P _)) up
  have t0 := (QWUpper.D_pos P).trans_le tD
  generalize qf (QQ (i + 1) θ) (fun j => (E * dg (len b i)) j 0) +
    qf (QQ (i + 1) θ) (fun j => (E * dg (len b i)) j 1) = t at up lo t0
  have nr (A : Matrix (Fin 2) (Fin 2) ℝ) (h : ∀ i j, |A i j| ≤ B) (i j : Fin 2) :
      ‖A.map Complex.ofReal i j‖ ≤ B := by
    rw [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]; exact h i j
  have up' := hup θ i _ _ _ t hA hB' (nr A (hb _ _ _ _ hn).1) (nr B' (hb _ _ _ _ hn).2) t0.le up
  refine ⟨t, t0, fun w => ?_⟩
  obtain ⟨u, hu, u1, u2⟩ := dg_change p0 p5 k1 k2 w
  rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_mulVec]
  constructor
  · refine le_trans ?_ (lo u)
    have := mul_le_mul_of_nonneg_left u2 (by positivity : 0 ≤ c / K * t)
    refine this.trans (le_of_eq ?_)
    field_simp
  · refine (up' u).trans ?_
    have := mul_le_mul_of_nonneg_left u1 (by positivity : 0 ≤ D * t)
    linarith

/-- the forms around level `k + 1` are comparable to one multiple of the unit form -/
lemma sandwich (R C₀ : ℝ) : ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ (s : Bool) (θ : ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℂ) (b c' : ℕ → ℝ) (k : ℕ), GoodR R θ (k + 1) →
    Red s θ E b c' → (∀ i j, ‖E i j‖ ≤ C₀) → (∀ i j, ‖E⁻¹ i j‖ ≤ C₀) → ∃ t : ℝ, 0 < t ∧ ∀ w,
      c * t * N2 w ≤ qf (QQ (k - 1) θ) ((E * dg (len b k)).mulVec w) ∧
      qf (QQ (k + 2) θ) ((E * dg (len b k)).mulVec w) ≤ C * t * N2 w := by
  obtain ⟨c1, C1, h1, h1', H1⟩ := sand_small R (max C₀ 1) (le_max_right _ _)
  obtain ⟨c2, C2, h2, h2', H2⟩ := sand_large R
  refine ⟨min c1 c2, max C1 C2, lt_min h1 h2, h1'.trans (le_max_left _ _),
    fun s θ E b c' k g r e1 e2 => ?_⟩
  rcases Nat.lt_or_ge 4 k with hk | hk
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 5 := ⟨k - 5, by omega⟩
    obtain ⟨t, t0, h⟩ := H2 s θ E b c' i g r
    refine ⟨t, t0, fun w => ⟨le_trans ?_ (h w).1, (h w).2.trans ?_⟩⟩
    · have := N2_nonneg w; gcongr; exact min_le_right _ _
    · have := N2_nonneg w; gcongr; exact le_max_right _ _
  · have h := H1 s θ E b c' k hk g r (fun i j => (e1 i j).trans (le_max_left _ _))
      (fun i j => (e2 i j).trans (le_max_left _ _))
    refine ⟨1, one_pos, fun w => ⟨le_trans ?_ (h w).1, (h w).2.trans ?_⟩⟩
    · have := N2_nonneg w; rw [mul_one]; gcongr; exact min_le_left _ _
    · have := N2_nonneg w; rw [mul_one]; gcongr; exact le_max_left _ _

lemma TQ_eq (k : ℕ) (θ : ℝ) : TQ k θ = qf (QQ k θ) ![1, 0] + qf (QQ k θ) ![0, 1] := by
  rw [qf_eq, qf_eq]; unfold TQ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_one, norm_zero,
    Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  ring

/-- size of the inverse frame -/
lemma inv_size {E : Matrix (Fin 2) (Fin 2) ℂ} (hE : E.det = 1) {K : ℝ}
    (h : ∀ i j, ‖E⁻¹ i j‖ ≤ K) {L : ℝ} (hL : 0 < L) : ∃ u v : Fin 2 → ℂ,
    (E * dg L).mulVec u = ![1, 0] ∧ (E * dg L).mulVec v = ![0, 1] ∧
      L + L⁻¹ ≤ 2 * K ^ 2 * (N2 u + N2 v) ∧ N2 u + N2 v ≤ 2 * K ^ 2 * (L + L⁻¹) := by
  obtain ⟨u, hu, u1⟩ := dg_back hL (E⁻¹.mulVec ![1, 0])
  obtain ⟨v, hv, v1⟩ := dg_back hL (E⁻¹.mulVec ![0, 1])
  refine ⟨u, v, ?_, ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_mulVec, mul_inv_self' hE, Matrix.one_mulVec]
  · rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_mulVec, mul_inv_self' hE, Matrix.one_mulVec]
  rw [mulVec_e0] at u1
  rw [mulVec_e1] at v1
  have hd : (E⁻¹).det = 1 := by
    have := congrArg Matrix.det (inv_mul_self' hE)
    rwa [Matrix.det_mul, hE, mul_one, Matrix.det_one] at this
  rw [Matrix.det_fin_two] at hd
  have s (i j : Fin 2) : ‖E⁻¹ i j‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
  have s00 := s 0 0
  have s01 := s 0 1
  have s10 := s 1 0
  have s11 := s 1 1
  have d1 : 1 ≤ (‖E⁻¹ 0 0‖ ^ 2 + ‖E⁻¹ 0 1‖ ^ 2) * (‖E⁻¹ 1 0‖ ^ 2 + ‖E⁻¹ 1 1‖ ^ 2) := by
    have a : 1 ≤ ‖E⁻¹ 0 0‖ * ‖E⁻¹ 1 1‖ + ‖E⁻¹ 0 1‖ * ‖E⁻¹ 1 0‖ := by
      rw [← norm_mul, ← norm_mul]
      calc (1 : ℝ) = ‖E⁻¹ 0 0 * E⁻¹ 1 1 - E⁻¹ 0 1 * E⁻¹ 1 0‖ := by rw [hd, norm_one]
        _ ≤ _ := norm_sub_le _ _
    nlinarith [sq_nonneg (‖E⁻¹ 0 0‖ * ‖E⁻¹ 1 0‖ - ‖E⁻¹ 0 1‖ * ‖E⁻¹ 1 1‖)]
  have p0 : 0 ≤ ‖E⁻¹ 0 0‖ ^ 2 + ‖E⁻¹ 0 1‖ ^ 2 := by positivity
  have p1 : 0 ≤ ‖E⁻¹ 1 0‖ ^ 2 + ‖E⁻¹ 1 1‖ ^ 2 := by positivity
  have e : N2 u + N2 v = L⁻¹ * (‖E⁻¹ 0 0‖ ^ 2 + ‖E⁻¹ 0 1‖ ^ 2) +
      L * (‖E⁻¹ 1 0‖ ^ 2 + ‖E⁻¹ 1 1‖ ^ 2) := by rw [u1, v1]; ring
  rw [e]
  have b0 : ‖E⁻¹ 0 0‖ ^ 2 + ‖E⁻¹ 0 1‖ ^ 2 ≤ 2 * K ^ 2 := by linarith
  have b1 : ‖E⁻¹ 1 0‖ ^ 2 + ‖E⁻¹ 1 1‖ ^ 2 ≤ 2 * K ^ 2 := by linarith
  generalize ‖E⁻¹ 0 0‖ ^ 2 + ‖E⁻¹ 0 1‖ ^ 2 = x at p0 d1 b0 ⊢
  generalize ‖E⁻¹ 1 0‖ ^ 2 + ‖E⁻¹ 1 1‖ ^ 2 = y at p1 d1 b1 ⊢
  have L1 := inv_pos.2 hL
  have x1 : 1 ≤ 2 * K ^ 2 * x := by
    linarith [mul_le_mul_of_nonneg_left b1 p0]
  have y1 : 1 ≤ 2 * K ^ 2 * y := by
    linarith [mul_le_mul_of_nonneg_right b0 p1]
  constructor
  · linarith [mul_le_mul_of_nonneg_left x1 L1.le, mul_le_mul_of_nonneg_left y1 hL.le]
  · linarith [mul_le_mul_of_nonneg_left b0 L1.le, mul_le_mul_of_nonneg_left b1 hL.le]

lemma dg_det {E : Matrix (Fin 2) (Fin 2) ℂ} (hE : E.det = 1) {L : ℝ} (hL : 0 < L) :
    (E * dg L).det = 1 := by
  unfold dg
  rw [Matrix.det_mul, hE, one_mul, Matrix.det_fin_two_of, mul_zero, sub_zero, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 hL).ne', Complex.ofReal_one]

/-- Isotropy of the block forms in the frame of `pair`. -/
theorem iso (R C₀ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : Bool) (θ : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ)
    (b c : ℕ → ℝ) (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ), GoodR R θ (k + 1) → Red s θ E b c →
    (∀ i j, ‖E i j‖ ≤ C₀) → (∀ i j, ‖E⁻¹ i j‖ ≤ C₀) →
    g = E * !![((Real.sqrt (len b k) : ℝ) : ℂ), 0; 0, (((Real.sqrt (len b k))⁻¹ : ℝ) : ℂ)] →
    (∀ w, DD (k + 1) θ * N2 w ≤ C * qf (QQ (k - 1) θ) (g.mulVec w)) ∧
    (∀ w, qf (QQ (k + 2) θ) (g.mulVec w) ≤ C * DD (k + 1) θ * N2 w) ∧
    DD (k + 1) θ * (len b k + (len b k)⁻¹) ≤ C * TQ (k + 1) θ ∧
    TQ (k + 1) θ ≤ C * DD (k + 1) θ * (len b k + (len b k)⁻¹) := by
  obtain ⟨c, C, hc, hC, H⟩ := sandwich R C₀
  obtain ⟨K, hK⟩ : ∃ K, K = max C₀ 1 := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by rw [hK]; exact le_max_right _ _
  have K2 : 1 ≤ 2 * K ^ 2 := by nlinarith
  have C0 : 0 < C := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = C / c := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have Zc : C = Z * c := by rw [hZ]; field_simp
  refine ⟨1 + Z * (2 * K ^ 2), by nlinarith, fun s θ E b c' k g hg r e1 e2 e => ?_⟩
  change g = E * dg (len b k) at e
  subst e
  have l0 := (A4.len_mul hg.1 r k).1
  obtain ⟨t, t0, h⟩ := H s θ E b c' k hg r e1 e2
  have dE := dg_det r.1 l0
  have P := QQ_pos (k + 1) θ
  have lo (w : Fin 2 → ℂ) : c * t * N2 w ≤ qf (QQ (k + 1) θ) ((E * dg (len b k)).mulVec w) :=
    (h w).1.trans (qf_mono_le (by omega) θ _)
  have up (w : Fin 2 → ℂ) : qf (QQ (k + 1) θ) ((E * dg (len b k)).mulVec w) ≤ C * t * N2 w :=
    (qf_mono (k + 1) θ _).trans (h w).2
  have D1 : DD (k + 1) θ ≤ C * t := (form_D P dE).1 _ (by positivity) up
  have D2 : c * t ≤ DD (k + 1) θ := (form_D P dE).2 _ (by positivity) lo
  have D3 : C * t ≤ Z * DD (k + 1) θ := by
    rw [Zc, mul_assoc]; exact mul_le_mul_of_nonneg_left D2 Z0.le
  have D0 := O.DD_pos (k + 1) θ
  have ZZ : Z ≤ 1 + Z * (2 * K ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left K2 Z0.le]
  refine ⟨fun w => ?_, fun w => ?_, ?_⟩
  · have n := N2_nonneg w
    have q := qf_nonneg (QQ_pos (k - 1) θ) ((E * dg (len b k)).mulVec w)
    calc _ ≤ C * t * N2 w := mul_le_mul_of_nonneg_right D1 n
      _ = Z * (c * t * N2 w) := by rw [Zc]; ring
      _ ≤ Z * qf (QQ (k - 1) θ) ((E * dg (len b k)).mulVec w) :=
        mul_le_mul_of_nonneg_left (h w).1 Z0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right ZZ q
  · have n := N2_nonneg w
    calc _ ≤ C * t * N2 w := (h w).2
      _ ≤ Z * DD (k + 1) θ * N2 w := mul_le_mul_of_nonneg_right D3 n
      _ ≤ _ := by gcongr
  · obtain ⟨u, v, hu, hv, s1, s2⟩ := inv_size (K := K) r.1
      (fun i j => (e2 i j).trans (by rw [hK]; exact le_max_left _ _)) l0
    have T := TQ_eq (k + 1) θ
    rw [← hu, ← hv] at T
    have T1 := add_le_add (lo u) (lo v)
    have T2 := add_le_add (up u) (up v)
    rw [← T, ← mul_add] at T1 T2
    have S0 : 0 < len b k + (len b k)⁻¹ := add_pos l0 (inv_pos.2 l0)
    generalize len b k + (len b k)⁻¹ = S at s1 s2 S0 ⊢
    have TQ0 : 0 ≤ TQ (k + 1) θ := by
      unfold TQ; have := P.1; linarith
    constructor
    · calc _ ≤ C * t * (2 * K ^ 2 * (N2 u + N2 v)) := mul_le_mul D1 s1 S0.le (by positivity)
        _ = Z * (2 * K ^ 2) * (c * t * (N2 u + N2 v)) := by rw [Zc]; ring
        _ ≤ Z * (2 * K ^ 2) * TQ (k + 1) θ := mul_le_mul_of_nonneg_left T1 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) TQ0
    · calc _ ≤ C * t * (N2 u + N2 v) := T2
        _ ≤ Z * DD (k + 1) θ * (2 * K ^ 2 * S) :=
          mul_le_mul D3 s2 (add_nonneg (N2_nonneg u) (N2_nonneg v)) (by positivity)
        _ = Z * (2 * K ^ 2) * (DD (k + 1) θ * S) := by ring
        _ ≤ (1 + Z * (2 * K ^ 2)) * (DD (k + 1) θ * S) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring

end A5
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (N2)
open Finset
open scoped Matrix
namespace QX
namespace A5

/-- Isotropy as it is used later. -/
theorem frame (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ : ℝ) (k : ℕ), GoodR R θ (k + 1) →
    ∃ g, IsFrame C θ k g := by
  obtain ⟨K, hK, hE⟩ := A3.exists_red
  obtain ⟨Z, hZ, hI⟩ := iso R K
  obtain ⟨B, hB, hb⟩ := np_bound R
  have K1 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have K0 : 0 < K := by linarith
  have hKZ : 1 ≤ K ^ 2 * Z := by nlinarith
  refine ⟨B + Z + K ^ 2 * Z, by linarith, fun θ k hg => ?_⟩
  obtain ⟨E, b, c, r, e1, e2, e3⟩ := hE θ hg.1 true
  obtain ⟨i1, i2, i3, i4⟩ := hI true θ E b c k _ hg r e1 e2 rfl
  obtain ⟨d, A, B', hn, hA, hB'⟩ := pair r k (hg.2 _ le_rfl) _ rfl
  have l0 := (A4.len_mul hg.1 r k).1
  have l1 := inv_pos.2 l0
  have D0 := O.DD_pos (k + 1) θ
  have T0 : 0 ≤ TQ (k + 1) θ := by unfold TQ; have := (QQ_pos (k + 1) θ).1; linarith
  change ∀ w, _ ≤ Z * qf _ ((E * dg (len b k)).mulVec w) at i1
  change ∀ w, qf _ ((E * dg (len b k)).mulVec w) ≤ _ at i2
  change (E * dg (len b k)).det = 1 at d
  change _ * (E * dg (len b k)) = E * dg (len b k) * _ at hA hB'
  have nr (A : Matrix (Fin 2) (Fin 2) ℝ) (h : ∀ i j, |A i j| ≤ B) (i j : Fin 2) :
      ‖A.map Complex.ofReal i j‖ ≤ B + Z + K ^ 2 * Z := by
    rw [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]; linarith [h i j]
  refine ⟨E * dg (len b k), d, fun i j => ?_, fun i j => ?_, fun w => ?_, fun w => ?_,
    fun i j => ?_, ?_⟩
  · rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, inv_mul_self' d, Matrix.one_mul]
    exact nr A (hb _ _ _ _ hn).1 i j
  · rw [Matrix.mul_assoc, hB', ← Matrix.mul_assoc, inv_mul_self' d, Matrix.one_mul]
    exact nr B' (hb _ _ _ _ hn).2 i j
  · exact (i1 w).trans (mul_le_mul_of_nonneg_right (by linarith)
      (qf_nonneg (QQ_pos (k - 1) θ) _))
  · refine (qf_mono (k + 1) θ _).trans ((i2 w).trans ?_)
    have := N2_nonneg w
    gcongr; linarith
  · have h1 : ‖(E * dg (len b k)) i j‖ ^ 2 ≤ K ^ 2 * (len b k + (len b k)⁻¹) := by
      have en (i j : Fin 2) : ‖E i j‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (e1 i j) 2
      have s := Real.sq_sqrt l0.le
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases j
      · change ‖E i 0 * ((√(len b k) : ℝ) : ℂ) + E i 1 * 0‖ ^ 2 ≤ _
        rw [mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, s]
        linarith [mul_le_mul_of_nonneg_right (en i 0) l0.le, mul_nonneg (sq_nonneg K) l1.le]
      · change ‖E i 0 * 0 + E i 1 * (((√(len b k))⁻¹ : ℝ) : ℂ)‖ ^ 2 ≤ _
        rw [mul_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          inv_pow, s]
        linarith [mul_le_mul_of_nonneg_right (en i 1) l1.le, mul_nonneg (sq_nonneg K) l0.le]
    calc _ ≤ K ^ 2 * (len b k + (len b k)⁻¹) * DD (k + 1) θ :=
          mul_le_mul_of_nonneg_right h1 D0.le
      _ = K ^ 2 * (DD (k + 1) θ * (len b k + (len b k)⁻¹)) := by ring
      _ ≤ K ^ 2 * (Z * TQ (k + 1) θ) := mul_le_mul_of_nonneg_left i3 (by positivity)
      _ = K ^ 2 * Z * TQ (k + 1) θ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) T0
  · obtain ⟨u, hu, u1⟩ := dg_back l0 (E⁻¹.mulVec (bv (zz 0 θ)))
    have e : (E * dg (len b k))⁻¹.mulVec (bv (zz 0 θ)) = u := by
      have q : (E * dg (len b k)).mulVec u = bv (zz 0 θ) := by
        rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_mulVec, mul_inv_self' r.1, Matrix.one_mulVec]
      rw [← q, Matrix.mulVec_mulVec, inv_mul_self' d, Matrix.one_mulVec]
    rw [e, u1]
    have en (i : Fin 2) : 1 ≤ K ^ 2 * ‖E⁻¹.mulVec (bv (zz 0 θ)) i‖ ^ 2 := by
      have h := e3 i
      rw [div_le_iff₀ K0] at h
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    have h2 : len b k + (len b k)⁻¹ ≤ K ^ 2 * ((len b k)⁻¹ * ‖E⁻¹.mulVec (bv (zz 0 θ)) 0‖ ^ 2 +
        len b k * ‖E⁻¹.mulVec (bv (zz 0 θ)) 1‖ ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left (en 0) l1.le, mul_le_mul_of_nonneg_left (en 1) l0.le]
    have h3 : 0 ≤ (len b k)⁻¹ * ‖E⁻¹.mulVec (bv (zz 0 θ)) 0‖ ^ 2 +
        len b k * ‖E⁻¹.mulVec (bv (zz 0 θ)) 1‖ ^ 2 := by positivity
    generalize (len b k)⁻¹ * ‖E⁻¹.mulVec (bv (zz 0 θ)) 0‖ ^ 2 +
        len b k * ‖E⁻¹.mulVec (bv (zz 0 θ)) 1‖ ^ 2 = Y at h2 h3 ⊢
    calc _ ≤ Z * DD (k + 1) θ * (len b k + (len b k)⁻¹) := i4
      _ ≤ Z * DD (k + 1) θ * (K ^ 2 * Y) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = K ^ 2 * Z * (DD (k + 1) θ * Y) := by ring
      _ ≤ (B + Z + K ^ 2 * Z) * (DD (k + 1) θ * Y) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

theorem D_step (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ : ℝ) (k : ℕ), GoodR R θ k →
    DD (k + 1) θ ≤ C * DD k θ ∧ TQ (k + 1) θ ≤ C * TQ k θ := by
  obtain ⟨K, hK, hE⟩ := A3.exists_red
  obtain ⟨Z, hZ, hI⟩ := iso R K
  have Z0 : 0 < Z := by linarith
  have ZZ : Z ≤ Z ^ 2 := by nlinarith
  refine ⟨Z ^ 2, by linarith, fun θ k hg => ?_⟩
  cases k with
  | zero =>
    have e : TQ (0 + 1) θ = 2 := by change 2 * (1 : ℝ) = 2; norm_num
    have e' : TQ 0 θ = 2 := by change 2 * (1 : ℝ) = 2; norm_num
    rw [zero_add, O.DD_one, O.DD_zero, ← zero_add 1, e, e']
    constructor <;> linarith
  | succ k =>
    obtain ⟨E, b, c, r, e1, e2, e3⟩ := hE θ hg.1 true
    obtain ⟨i1, i2, -, -⟩ := hI true θ E b c k _ hg r e1 e2 rfl
    have d := dg_det r.1 (A4.len_mul hg.1 r k).1
    change ∀ w, _ ≤ Z * qf _ ((E * dg (len b k)).mulVec w) at i1
    change ∀ w, qf _ ((E * dg (len b k)).mulVec w) ≤ _ at i2
    have D0 := O.DD_pos (k + 1) θ
    constructor
    · refine ((form_D (QQ_pos (k + 2) θ) d).1 _ (by positivity) i2).trans ?_
      exact mul_le_mul_of_nonneg_right ZZ D0.le
    · have key (v : Fin 2 → ℂ) : qf (QQ (k + 2) θ) v ≤ Z ^ 2 * qf (QQ (k + 1) θ) v := by
        have a := i1 ((E * dg (len b k))⁻¹.mulVec v)
        have a' := i2 ((E * dg (len b k))⁻¹.mulVec v)
        rw [Matrix.mulVec_mulVec, mul_inv_self' d, Matrix.one_mulVec] at a a'
        have m := qf_mono_le (show k - 1 ≤ k + 1 by omega) θ v
        calc _ ≤ Z * (DD (k + 1) θ * N2 ((E * dg (len b k))⁻¹.mulVec v)) := by
              rw [← mul_assoc]; exact a'
          _ ≤ Z * (Z * qf (QQ (k - 1) θ) v) := mul_le_mul_of_nonneg_left a Z0.le
          _ ≤ Z * (Z * qf (QQ (k + 1) θ) v) := by gcongr
          _ = _ := by ring
      rw [TQ_eq, TQ_eq]
      linarith [key ![1, 0], key ![0, 1]]

lemma pf_nonneg (b : Bool) (a l : ℕ) (θ : ℝ) : 0 ≤ pf b a l θ := by
  unfold pf; exact Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _

/-- the length as a product of the factors -/
lemma len_pf {s : Bool} {θ : ℝ} {E : Matrix (Fin 2) (Fin 2) ℂ} {b c : ℕ → ℝ}
    (hs : 1 / 10 ≤ Real.sin θ ^ 2) (h : Red s θ E b c) (m : ℕ) :
    len b m * ff s (pt 0 θ) = pf s 0 (m + 1) θ * len b 0 := by
  have l0 : lb s 0 = s := by cases s <;> rfl
  induction m with
  | zero =>
    unfold pf
    rw [Finset.prod_range_one, l0, zero_add, mul_comm]
  | succ m ih =>
    have e : pf s 0 (m + 1 + 1) θ = pf s 0 (m + 1) θ * ff (lb s (m + 1)) (pt (m + 1) θ) := by
      unfold pf
      rw [Finset.prod_range_succ, zero_add (m + 1)]
    rw [e, A4.ratio hs h m]
    linear_combination ff (lb s (m + 1)) (pt (m + 1) θ) * ih

/-- comparison of a product with the length, from bounds of the two end factors -/
lemma pf_len {C L l f p l' : ℝ} (hC : 0 < C) (hL : 0 < L) (hl : 0 < l) (hp : 0 ≤ p)
    (e : l * f = p * l') (f1 : 1 / C ≤ f) (f2 : f ≤ C) (l1 : 1 / L ≤ l') (l2 : l' ≤ L) :
    p ≤ C * L * l ∧ l ≤ C * L * p := by
  rw [div_le_iff₀ hC] at f1
  rw [div_le_iff₀ hL] at l1
  constructor
  · calc p ≤ p * (l' * L) := le_mul_of_one_le_right hp l1
      _ = L * (l * f) := by rw [e]; ring
      _ ≤ L * (l * C) := by gcongr
      _ = _ := by ring
  · calc l ≤ l * (f * C) := le_mul_of_one_le_right hl.le f1
      _ = C * (p * l') := by rw [← e]; ring
      _ ≤ C * (p * L) := by gcongr
      _ = _ := by ring

/-- The ratio `tr Q_k / D_k` is comparable to a sum of two products of factors. -/
theorem TQ_prod (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ : ℝ) (k : ℕ), GoodR R θ k →
    TQ k θ ≤ C * DD k θ * (pf true 0 k θ + pf false 0 k θ) ∧
    ∀ b, DD k θ * pf b 0 k θ ≤ C * TQ k θ := by
  obtain ⟨K, hK, hE⟩ := A3.exists_red
  obtain ⟨Z, hZ, hI⟩ := iso R K
  obtain ⟨L, hL, hl⟩ := len_small R K 0
  obtain ⟨C, hC, hf⟩ := A4.ff_bound R
  have C0 : 0 < C := by linarith
  have L0 : 0 < L := by linarith
  have Z0 : 0 < Z := by linarith
  have CL : 1 ≤ C * L := by nlinarith
  have CC : C * L ≤ C * (C * L) := le_mul_of_one_le_left (by positivity) hC
  have big : 1 ≤ C * (C * L) := by linarith
  refine ⟨Z * (C * (C * L)), by nlinarith, fun θ k hg => ?_⟩
  cases k with
  | zero =>
    have e' : TQ 0 θ = 2 := by change 2 * (1 : ℝ) = 2; norm_num
    have p (b : Bool) : pf b 0 0 θ = 1 := by unfold pf; exact Finset.prod_range_zero _
    have q : 1 ≤ Z * (C * (C * L)) := by nlinarith
    refine ⟨?_, fun b => ?_⟩
    · rw [e', p, p, O.DD_zero]; linarith
    · rw [e', p, O.DD_zero]; linarith
  | succ m =>
    obtain ⟨E, b, c, r, e1, e2, -⟩ := hE θ hg.1 true
    obtain ⟨-, -, i3, i4⟩ := hI true θ E b c m _ hg r e1 e2 rfl
    obtain ⟨a1, a2, a3, a4⟩ := hl true θ E b c 0 le_rfl (hg.2 1 (by omega)) r e1 e2
    have b0 := hg.2 0 (Nat.zero_le _)
    obtain ⟨p1, p2, p3⟩ := A4.len_mul hg.1 r m
    obtain ⟨-, -, h1, h2⟩ := hf (lb true (m + 1)) (pt (m + 1) θ) (hg.2 _ le_rfl)
    have nc (j : ℕ) : len (fun k => -c k) j = len c j := by unfold len; simp only [neg_sq]
    have t1 := len_pf hg.1 r m
    have t2 := len_pf hg.1 (A3.flip r) m
    rw [nc, nc] at t2
    change _ * ff false _ = pf false 0 (m + 1) θ * _ at t2
    have P1 := pf_nonneg true 0 (m + 1) θ
    have P2 := pf_nonneg false 0 (m + 1) θ
    obtain ⟨u1, u2⟩ := pf_len C0 L0 p1 P1 t1 (hf true _ b0).1 (hf true _ b0).2.1 a1 a2
    obtain ⟨v1, v2⟩ := pf_len C0 L0 p2 P2 t2 (hf false _ b0).1 (hf false _ b0).2.1 a3 a4
    have w1 : (len b m)⁻¹ ≤ C * len c m := by
      rw [inv_le_iff_one_le_mul₀ p1]
      have : 1 / C ≤ len b m * len c m := by
        rw [p3]
        refine Real.le_sqrt_of_sq_le (le_trans ?_ h1)
        rw [sq]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one C0).2 hC)
      rw [div_le_iff₀ C0] at this
      linarith
    have w2 : len c m ≤ C * (len b m)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ p1, mul_comm, p3]
      exact Real.sqrt_le_iff.2 ⟨C0.le, h2.trans (by nlinarith)⟩
    have D0 := O.DD_pos (m + 1) θ
    have p1' := inv_pos.2 p1
    generalize hp : pf true 0 (m + 1) θ = p at P1 u1 u2 ⊢
    generalize hq : pf false 0 (m + 1) θ = q at P2 v1 v2 ⊢
    have S1 : len b m + (len b m)⁻¹ ≤ C * (C * L) * (p + q) := by
      have x1 := mul_le_mul_of_nonneg_right CC P1
      have x2 := mul_le_mul_of_nonneg_left v2 C0.le
      linarith
    have S2 : p ≤ C * (C * L) * (len b m + (len b m)⁻¹) := by
      have x1 := mul_le_mul_of_nonneg_right CC p1.le
      have x2 : 0 ≤ C * (C * L) * (len b m)⁻¹ := by positivity
      linarith
    have S3 : q ≤ C * (C * L) * (len b m + (len b m)⁻¹) := by
      have x1 := mul_le_mul_of_nonneg_left w2 (by positivity : 0 ≤ C * L)
      have x2 : 0 ≤ C * (C * L) * len b m := by positivity
      linarith
    have fin (y : ℝ) (hy : y ≤ C * (C * L) * (len b m + (len b m)⁻¹)) :
        DD (m + 1) θ * y ≤ Z * (C * (C * L)) * TQ (m + 1) θ := by
      calc _ ≤ DD (m + 1) θ * (C * (C * L) * (len b m + (len b m)⁻¹)) := by gcongr
        _ = C * (C * L) * (DD (m + 1) θ * (len b m + (len b m)⁻¹)) := by ring
        _ ≤ C * (C * L) * (Z * TQ (m + 1) θ) := by gcongr
        _ = _ := by ring
    refine ⟨?_, fun b' => ?_⟩
    · calc _ ≤ Z * DD (m + 1) θ * (len b m + (len b m)⁻¹) := i4
        _ ≤ Z * DD (m + 1) θ * (C * (C * L) * (p + q)) := by gcongr
        _ = _ := by ring
    · cases b'
      · rw [hq]; exact fin _ S3
      · rw [hp]; exact fin _ S2

end A5
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open Finset
namespace QX
namespace A6

/-- componentwise derivative of a matrix function -/
def HD (M : ℝ → Mob) (N : Mob) (θ : ℝ) : Prop :=
  HasDerivAt (fun t => (M t).a) N.a θ ∧ HasDerivAt (fun t => (M t).b) N.b θ ∧
  HasDerivAt (fun t => (M t).c) N.c θ ∧ HasDerivAt (fun t => (M t).d) N.d θ

def gen (R : QForm) : Mob := ⟨0, R.p, -R.r, R.q⟩

/-- `(1 + T* T) / 2` -/
noncomputable def hf (M : Mob) : QForm :=
  ⟨(1 + (M.a ^ 2 + M.b ^ 2 + M.c ^ 2 + M.d ^ 2)) / 2, M.a * M.c + M.b * M.d,
    M.a * M.d - M.b * M.c⟩

noncomputable def RF (θ : ℝ) : ℕ → QForm
  | 0 => hf (QWUpper.T0 (Real.cos θ) (Real.sin θ))
  | 1 => hf (QWUpper.T1 (Real.cos θ) (Real.sin θ))
  | n + 2 => (RF θ (n + 1)).add (QWUpper.act (MM (Real.cos θ) (Real.sin θ) (n + 1)) (RF θ n))

lemma HD_base (κ v θ : ℝ) (h : κ ^ 2 - v ^ 2 = 1) :
    HD (fun t => ⟨κ * Real.cos t, κ * Real.sin t, v, 0⟩)
      (Mob.mul ⟨κ * Real.cos θ, κ * Real.sin θ, v, 0⟩
        (gen (hf ⟨κ * Real.cos θ, κ * Real.sin θ, v, 0⟩))) θ := by
  have hc := Real.cos_sq_add_sin_sq θ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((Real.hasDerivAt_cos θ).const_mul κ).congr_deriv ?_
    simp only [Mob.mul, gen, hf]
    linear_combination ((κ * Real.sin θ) * κ ^ 2 / 2) * hc + (κ * Real.sin θ) / 2 * h
  · refine ((Real.hasDerivAt_sin θ).const_mul κ).congr_deriv ?_
    simp only [Mob.mul, gen, hf]
    linear_combination (-(κ * Real.cos θ) * κ ^ 2 / 2) * hc - (κ * Real.cos θ) / 2 * h
  · refine (hasDerivAt_const θ v).congr_deriv ?_
    simp only [Mob.mul, gen, hf]; ring
  · refine (hasDerivAt_const θ (0 : ℝ)).congr_deriv ?_
    simp only [Mob.mul, gen, hf]
    linear_combination (-(κ ^ 2 * v / 2)) * hc - v / 2 * h

lemma gen_comm {N : Mob} (h : N.det = 1) (R : QForm) :
    (gen R).mul N = N.mul (gen (QWUpper.act N R)) := by
  have e : N.mul (gen (QWUpper.act N R)) = ⟨N.det * ((gen R).mul N).a, N.det * ((gen R).mul N).b,
      N.det * ((gen R).mul N).c, N.det * ((gen R).mul N).d⟩ := by
    simp only [Mob.mul, gen, QWUpper.act, Mob.det, Mob.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  rw [e, h]; simp only [one_mul]

lemma HD_mul {M N : ℝ → Mob} {R S : QForm} {θ : ℝ} (hN : (N θ).det = 1)
    (h1 : HD M ((M θ).mul (gen R)) θ) (h2 : HD N ((N θ).mul (gen S)) θ) :
    HD (fun t => (M t).mul (N t))
      (((M θ).mul (N θ)).mul (gen (S.add (QWUpper.act (N θ) R)))) θ := by
  have e := gen_comm hN R
  have e1 := congrArg Mob.a e
  have e2 := congrArg Mob.b e
  have e3 := congrArg Mob.c e
  have e4 := congrArg Mob.d e
  generalize QWUpper.act (N θ) R = Q at e1 e2 e3 e4 ⊢
  obtain ⟨a1, a2, a3, a4⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := h2
  simp only [Mob.mul, gen] at e1 e2 e3 e4 a1 a2 a3 a4 b1 b2 b3 b4
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((((a1.mul b1).sub (a2.mul b2)).add (a3.mul b3)).add (a4.mul b4)).congr_deriv ?_
    simp only [Mob.mul, gen, QForm.add]
    linear_combination (M θ).a * e1 - (M θ).b * e2 + (M θ).c * e3 + (M θ).d * e4
  · refine ((((a1.mul b2).add (a2.mul b1)).add (a4.mul b3)).sub (a3.mul b4)).congr_deriv ?_
    simp only [Mob.mul, gen, QForm.add]
    linear_combination (M θ).a * e2 + (M θ).b * e1 + (M θ).d * e3 - (M θ).c * e4
  · refine ((((a1.mul b3).sub (a2.mul b4)).add (a3.mul b1)).add (a4.mul b2)).congr_deriv ?_
    simp only [Mob.mul, gen, QForm.add]
    linear_combination (M θ).a * e3 - (M θ).b * e4 + (M θ).c * e1 + (M θ).d * e2
  · refine ((((a1.mul b4).add (a2.mul b3)).add (a4.mul b1)).sub (a3.mul b2)).congr_deriv ?_
    simp only [Mob.mul, gen, QForm.add]
    linear_combination (M θ).a * e4 + (M θ).b * e3 + (M θ).d * e1 - (M θ).c * e2

lemma HD_MM (k : ℕ) (θ : ℝ) :
    HD (fun t => MM (Real.cos t) (Real.sin t) k)
      ((MM (Real.cos θ) (Real.sin θ) k).mul (gen (RF θ k))) θ ∧
    HD (fun t => MM (Real.cos t) (Real.sin t) (k + 1))
      ((MM (Real.cos θ) (Real.sin θ) (k + 1)).mul (gen (RF θ (k + 1)))) θ := by
  induction k with
  | zero => exact ⟨HD_base (5 / 3) (4 / 3) θ (by norm_num), HD_base (13 / 12) (5 / 12) θ (by norm_num)⟩
  | succ k ih =>
    exact ⟨ih.2, HD_mul (M := fun t => MM (Real.cos t) (Real.sin t) k)
      (N := fun t => MM (Real.cos t) (Real.sin t) (k + 1))
      (QWUpper.MM_det (Real.cos_sq_add_sin_sq θ) k).2 ih.1 ih.2⟩

lemma X_hasDeriv (k : ℕ) (θ : ℝ) :
    HasDerivAt (X k) (-QWUpper.mu (MM (Real.cos θ) (Real.sin θ) k) (RF θ k)) θ := by
  refine (HD_MM k θ).1.1.congr_deriv ?_
  simp only [Mob.mul, gen, QWUpper.mu]; ring

theorem hasDeriv (k : ℕ) (θ : ℝ) :
    HasDerivAt (X k) (deriv (X k) θ) θ ∧ HasDerivAt (pt k) (dpt k θ) θ := by
  have h (j : ℕ) : HasDerivAt (X j) (deriv (X j) θ) θ :=
    (X_hasDeriv j θ).differentiableAt.hasDerivAt
  refine ⟨h k, ?_⟩
  cases k with
  | zero => exact (h 1).prodMk ((h 0).prodMk (hasDerivAt_const θ (5 / 4 : ℝ)))
  | succ k => exact (h (k + 2)).prodMk ((h (k + 1)).prodMk (h k))

/-- `R - Q / 2` -/
noncomputable def UF (θ : ℝ) (k : ℕ) : QForm :=
  ⟨(RF θ k).p - (QQ k θ).p / 2, (RF θ k).q - (QQ k θ).q / 2, (RF θ k).r - (QQ k θ).r / 2⟩

lemma UF_succ (θ : ℝ) (k : ℕ) : UF θ (k + 2) =
    (UF θ (k + 1)).add (QWUpper.act (MM (Real.cos θ) (Real.sin θ) (k + 1)) (UF θ k)) := by
  have e1 : RF θ (k + 2) = (RF θ (k + 1)).add
    (QWUpper.act (MM (Real.cos θ) (Real.sin θ) (k + 1)) (RF θ k)) := rfl
  have e2 : QQ (k + 2) θ = (QQ (k + 1) θ).add
    (QWUpper.act (MM (Real.cos θ) (Real.sin θ) (k + 1)) (QQ k θ)) := rfl
  unfold UF; rw [e1, e2]
  simp only [QForm.add, QWUpper.act, QForm.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

lemma half_pos {S : QForm} (h : QWUpper.Pos S) : QWUpper.Pos ⟨S.p / 2, S.q / 2, S.r / 2⟩ ∧
    QWUpper.D ⟨S.p / 2, S.q / 2, S.r / 2⟩ = 1 / 2 * QWUpper.D S := by
  have e : mix (⟨S.p / 2, S.q / 2, S.r / 2⟩ : QForm) ⟨S.p / 2, S.q / 2, S.r / 2⟩ =
      (1 / 2) ^ 2 * mix S S := by simp only [mix]; ring
  refine ⟨⟨_root_.half_pos h.1, ?_⟩, ?_⟩
  · rw [e]; exact mul_pos (by norm_num) h.2
  · unfold QWUpper.D
    rw [e, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

lemma hf_pos {M : Mob} (h : M.det = 1) : QWUpper.Pos
    ⟨(hf M).p - QForm.one.p / 2, (hf M).q - QForm.one.q / 2, (hf M).r - QForm.one.r / 2⟩ := by
  have := (half_pos (QWUpper.pos_act h QWUpper.pos_one)).1
  convert this using 2 <;> simp only [hf, QWUpper.act, QForm.one] <;> ring

lemma UF_pos (θ : ℝ) (k : ℕ) : QWUpper.Pos (UF θ k) ∧ QWUpper.Pos (UF θ (k + 1)) := by
  have hc := Real.cos_sq_add_sin_sq θ
  induction k with
  | zero => exact ⟨hf_pos (QWUpper.T0_det hc), hf_pos (QWUpper.T1_det hc)⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [UF_succ]
    exact QWUpper.pos_add ih.2 (QWUpper.pos_act (QWUpper.MM_det hc k).2 ih.1)

/-- Lower bound for the derivative of a half trace; it holds at every angle where that half trace is less than 1 in modulus. -/
theorem lower (k : ℕ) (θ : ℝ) (h : |X k θ| < 1) :
    1 / 2 * Real.sqrt (1 - X k θ ^ 2) * DD k θ ≤ |deriv (X k) θ| := by
  have hc := Real.cos_sq_add_sin_sq θ
  have dt := (QWUpper.MM_det hc k).1
  have x2 : X k θ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 h
  rw [(X_hasDeriv k θ).deriv, abs_neg]
  have hU := (UF_pos θ k).1
  obtain ⟨hQ, hD⟩ := half_pos (QWUpper.SS_pos hc k).1
  have key (n : QForm) (n1 : 0 < n.p) (n2 : mix n n = 1 - X k θ ^ 2) :
      1 / 2 * Real.sqrt (1 - X k θ ^ 2) * DD k θ ≤ mix (RF θ k) n := by
    have hn : QWUpper.Pos n := ⟨n1, by rw [n2]; linarith⟩
    have a := QWUpper.mix_ge hQ hn
    have b := QWUpper.mix_ge hU hn
    have c := mul_nonneg (QWUpper.D_pos hU).le (QWUpper.D_pos hn).le
    rw [hD] at a
    have e : QWUpper.D n = Real.sqrt (1 - X k θ ^ 2) := by unfold QWUpper.D; rw [n2]
    rw [e] at a
    have f : mix (RF θ k) n = mix ⟨(SS (Real.cos θ) (Real.sin θ) k).p / 2,
        (SS (Real.cos θ) (Real.sin θ) k).q / 2, (SS (Real.cos θ) (Real.sin θ) k).r / 2⟩ n +
        mix (UF θ k) n := by
      simp only [mix, UF, QQ]; ring
    have g : DD k θ = QWUpper.D (SS (Real.cos θ) (Real.sin θ) k) := rfl
    rw [f, g]; linarith
  have xe : X k θ = (MM (Real.cos θ) (Real.sin θ) k).a := rfl
  generalize MM (Real.cos θ) (Real.sin θ) k = M at dt xe ⊢
  have nn : M.b ^ 2 - M.c ^ 2 - M.d ^ 2 = 1 - X k θ ^ 2 := by
    rw [xe]; unfold Mob.det at dt; linarith
  have bn : M.b ≠ 0 := fun h0 => by
    rw [h0] at nn; nlinarith [sq_nonneg M.c, sq_nonneg M.d]
  rcases lt_or_gt_of_ne bn with hb | hb
  · refine (key ⟨-M.b, -M.d, M.c⟩ (by simpa only [neg_pos] using hb)
      (by rw [← nn]; simp only [mix]; ring)).trans ((le_of_eq ?_).trans (neg_le_abs _))
    simp only [mix, QWUpper.mu]; ring
  · refine (key ⟨M.b, M.d, -M.c⟩ hb
      (by rw [← nn]; simp only [mix]; ring)).trans ((le_of_eq ?_).trans (le_abs_self _))
    simp only [mix, QWUpper.mu]; ring

lemma pt_comp (t : ℕ) (θ : ℝ) : HasDerivAt (fun x => (pt t x).1) (dpt t θ).1 θ ∧
    HasDerivAt (fun x => (pt t x).2.1) (dpt t θ).2.1 θ ∧
    HasDerivAt (fun x => (pt t x).2.2) (dpt t θ).2.2 θ := by
  cases t with
  | zero => exact ⟨(hasDeriv 1 θ).1, (hasDeriv 0 θ).1, hasDerivAt_const θ (5 / 4 : ℝ)⟩
  | succ k => exact ⟨(hasDeriv (k + 2) θ).1, (hasDeriv (k + 1) θ).1, (hasDeriv k θ).1⟩

lemma dpt_succ (t : ℕ) (θ : ℝ) : dpt (t + 1) θ = dtm (pt t θ) (dpt t θ) := by
  obtain ⟨h1, h2, h3⟩ := pt_comp t θ
  have g : HasDerivAt (fun x => tm (pt t x)) (dtm (pt t θ) (dpt t θ)) θ := by
    refine ((((h1.const_mul 2).mul h2).sub h3).prodMk (h1.prodMk h2)).congr_deriv ?_
    unfold dtm
    refine Prod.ext ?_ rfl
    change 2 * (dpt t θ).1 * (pt t θ).2.1 + 2 * (pt t θ).1 * (dpt t θ).2.1 - (dpt t θ).2.2 = _
    ring
  have e : (fun x => tm (pt t x)) = pt (t + 1) := funext fun x => O.tm_pt t x
  rw [e] at g
  exact (hasDeriv (t + 1) θ).2.unique g

theorem dpt_add (t m : ℕ) (θ : ℝ) : dpt (t + m) θ = dtmN m (pt t θ) (dpt t θ) := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [show t + (m + 1) = t + 1 + m by ring, ih (t + 1), dpt_succ, ← O.tm_pt]; rfl

theorem dGi_dpt (t : ℕ) (θ : ℝ) :
    dGi (pt t θ) (dpt t θ) = 9 / 8 * Real.sin θ * Real.cos θ := by
  obtain ⟨h1, h2, h3⟩ := pt_comp t θ
  have g : HasDerivAt (fun x => Gi (pt t x)) (dGi (pt t θ) (dpt t θ)) θ := by
    refine (((((h1.mul h1).add (h2.mul h2)).add (h3.mul h3)).sub
      (((h1.const_mul 2).mul h2).mul h3)).sub_const 1).congr_deriv ?_ |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => ?_)
    · simp only [dGi, Pi.mul_apply]; ring
    · simp only [Gi, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; ring
  have e : (fun x => Gi (pt t x)) = Iv := funext fun x => O.Gi_pt t x
  rw [e] at g
  have g2 : HasDerivAt Iv (9 / 8 * Real.sin θ * Real.cos θ) θ := by
    refine (((Real.hasDerivAt_sin θ).pow 2).const_mul (9 / 16)).congr_deriv ?_
    norm_num; ring
  exact g.unique g2

end A6
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2)
open Finset
namespace QX
namespace A7

/-! Two by two matrices with the sum of the moduli of the entries as norm. -/

noncomputable def nn (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖M 0 0‖ + ‖M 0 1‖ + ‖M 1 0‖ + ‖M 1 1‖
noncomputable def NF (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2

lemma nn_nonneg (M : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ nn M := by unfold nn; positivity
lemma NF_nonneg (M : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ NF M := by unfold NF; positivity

lemma nn_entry (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : ‖M i j‖ ≤ nn M := by
  have a := norm_nonneg (M 0 0)
  have b := norm_nonneg (M 0 1)
  have c := norm_nonneg (M 1 0)
  have d := norm_nonneg (M 1 1)
  unfold nn
  revert i j
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma nn_le {M : Matrix (Fin 2) (Fin 2) ℂ} {c : ℝ} (h : ∀ i j, ‖M i j‖ ≤ c) : nn M ≤ 4 * c := by
  unfold nn; linarith [h 0 0, h 0 1, h 1 0, h 1 1]

lemma nn_add (M N : Matrix (Fin 2) (Fin 2) ℂ) : nn (M + N) ≤ nn M + nn N := by
  unfold nn; simp only [Matrix.add_apply]
  linarith [norm_add_le (M 0 0) (N 0 0), norm_add_le (M 0 1) (N 0 1), norm_add_le (M 1 0) (N 1 0),
    norm_add_le (M 1 1) (N 1 1)]

lemma nn_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) : nn (M * N) ≤ nn M * nn N := by
  have h (a b c d : ℂ) : ‖a * b + c * d‖ ≤ ‖a‖ * ‖b‖ + ‖c‖ * ‖d‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
  unfold nn; simp only [Matrix.mul_apply, Fin.sum_univ_two]
  have h1 := h (M 0 0) (N 0 0) (M 0 1) (N 1 0)
  have h2 := h (M 0 0) (N 0 1) (M 0 1) (N 1 1)
  have h3 := h (M 1 0) (N 0 0) (M 1 1) (N 1 0)
  have h4 := h (M 1 0) (N 0 1) (M 1 1) (N 1 1)
  have p1 := mul_nonneg (norm_nonneg (M 0 0)) (norm_nonneg (N 1 0))
  have p2 := mul_nonneg (norm_nonneg (M 0 0)) (norm_nonneg (N 1 1))
  have p3 := mul_nonneg (norm_nonneg (M 0 1)) (norm_nonneg (N 0 0))
  have p4 := mul_nonneg (norm_nonneg (M 0 1)) (norm_nonneg (N 0 1))
  have p5 := mul_nonneg (norm_nonneg (M 1 0)) (norm_nonneg (N 1 0))
  have p6 := mul_nonneg (norm_nonneg (M 1 0)) (norm_nonneg (N 1 1))
  have p7 := mul_nonneg (norm_nonneg (M 1 1)) (norm_nonneg (N 0 0))
  have p8 := mul_nonneg (norm_nonneg (M 1 1)) (norm_nonneg (N 0 1))
  linarith

lemma nn_sq (M : Matrix (Fin 2) (Fin 2) ℂ) : nn M ^ 2 ≤ 4 * NF M := by
  unfold nn NF
  generalize ‖M 0 0‖ = a
  generalize ‖M 0 1‖ = b
  generalize ‖M 1 0‖ = c
  generalize ‖M 1 1‖ = d
  linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

lemma NF_le (M : Matrix (Fin 2) (Fin 2) ℂ) : NF M ≤ nn M ^ 2 := by
  have a := norm_nonneg (M 0 0)
  have b := norm_nonneg (M 0 1)
  have c := norm_nonneg (M 1 0)
  have d := norm_nonneg (M 1 1)
  unfold nn NF
  linarith [mul_nonneg a b, mul_nonneg a c, mul_nonneg a d, mul_nonneg b c, mul_nonneg b d,
    mul_nonneg c d]

lemma inv_two {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.det = 1) :
    M⁻¹ = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]

lemma nn_inv {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.det = 1) : nn M⁻¹ = nn M := by
  rw [inv_two h]; unfold nn
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, norm_neg]
  ring

lemma mul_inv_one {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.det = 1) : M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 := by
  have hu : IsUnit M.det := by rw [h]; exact isUnit_one
  exact ⟨Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

lemma trace_le_nn (M : Matrix (Fin 2) (Fin 2) ℂ) : ‖M.trace‖ ≤ nn M := by
  rw [Matrix.trace_fin_two]; unfold nn
  linarith [norm_add_le (M 0 0) (M 1 1), norm_nonneg (M 0 1), norm_nonneg (M 1 0)]

lemma nn_prod_one (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    1 + nn (A * B - 1) ≤ (1 + nn (A - 1)) * (1 + nn (B - 1)) := by
  have e : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by noncomm_ring
  rw [e]
  linarith [nn_add ((A - 1) + (B - 1)) ((A - 1) * (B - 1)), nn_add (A - 1) (B - 1),
    nn_mul (A - 1) (B - 1)]

lemma N2_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    N2 (M.mulVec v) ≤ nn M ^ 2 * N2 v := by
  have h (a b x y : ℂ) : ‖a * x + b * y‖ ^ 2 ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have h1 : ‖a * x + b * y‖ ≤ ‖a‖ * ‖x‖ + ‖b‖ * ‖y‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    linarith [sq_nonneg (‖a‖ * ‖y‖ - ‖b‖ * ‖x‖)]
  have h0 : N2 (M.mulVec v) ≤ NF M * N2 v := by
    unfold N2 NF; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linarith [h (M 0 0) (M 0 1) (v 0) (v 1), h (M 1 0) (M 1 1) (v 0) (v 1)]
  exact h0.trans (mul_le_mul_of_nonneg_right (NF_le M) (QWDouble.N2_nonneg v))

lemma NF_cols (M : Matrix (Fin 2) (Fin 2) ℂ) :
    NF M = N2 (M.mulVec ![1, 0]) + N2 (M.mulVec ![0, 1]) := by
  unfold NF N2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, add_zero, zero_add]
  ring

/-! The forms as sums over partial products. -/

lemma mat_mul (M N : Mob) : mat (M.mul N) = mat M * mat N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mat, Mob.mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue] <;>
    apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

lemma mat_one : mat Mob.one = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat, Mob.one]

lemma zz_circle (θ : ℝ) : zz 0 θ = ⟨Real.cos θ, Real.sin θ⟩ ∧
    (zz 0 θ)⁻¹ = ⟨Real.cos θ, -Real.sin θ⟩ := by
  have h (x : ℝ) : Complex.exp (⟨0, x⟩ : ℂ) = ⟨Real.cos x, Real.sin x⟩ := by
    apply Complex.ext
    · rw [Complex.exp_re]; simp
    · rw [Complex.exp_im]; simp
  have e : zz 0 θ = Complex.exp (⟨0, θ⟩ : ℂ) := by unfold zz; norm_num
  refine ⟨by rw [e, h], ?_⟩
  rw [e, ← Complex.exp_neg, show -(⟨0, θ⟩ : ℂ) = ⟨0, -θ⟩ by apply Complex.ext <;> simp, h,
    Real.cos_neg, Real.sin_neg]

lemma TZ_mat (θ : ℝ) (y : ℕ) :
    TZ (zz 0 θ) y = mat (QWUpper.TT (Real.cos θ) (Real.sin θ) y) := by
  obtain ⟨e1, e2⟩ := zz_circle θ
  unfold TZ QWUpper.TT
  rw [e1] at e2 ⊢
  rw [e2]
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [mat, QWUpper.T0, QWUpper.T1]

lemma PZ_mat (θ : ℝ) (L x : ℕ) :
    mat (QWUpper.prodM (QWUpper.TT (Real.cos θ) (Real.sin θ)) x L) = PZ (zz 0 θ) x L := by
  induction L generalizing x with
  | zero => exact mat_one
  | succ L ih => rw [QWUpper.prodM, mat_mul, ih, PZ, TZ_mat]

lemma PZ_Mk (θ : ℝ) (k : ℕ) : PZ (zz 0 θ) 0 (Nat.fib (k + 2)) = Mk (k + 1) θ := by
  rw [← PZ_mat, (QWUpper.block_eq _ _ k).1.1]; rfl

lemma mix_one (x z : ℂ) : mix QForm.one (vec x z) = ‖x‖ ^ 2 + ‖z‖ ^ 2 := by
  simp only [mix, vec, QForm.one]; ring

lemma sumS_eq (θ : ℝ) (L x : ℕ) (v : Fin 2 → ℂ) :
    mix (QWUpper.sumS (QWUpper.TT (Real.cos θ) (Real.sin θ)) x L) (vec (v 0) (v 1)) =
      ∑ n ∈ range L, N2 ((PZ (zz 0 θ) x n).mulVec v) := by
  induction L generalizing x v with
  | zero => simp only [QWUpper.sumS, mix, QForm.zero, range_zero, sum_empty]; ring
  | succ L ih =>
    have hm : QWUpper.Maps (QWUpper.TT (Real.cos θ) (Real.sin θ) (x + 1)) (v 0) (v 1)
        ((TZ (zz 0 θ) (x + 1)).mulVec v 0) ((TZ (zz 0 θ) (x + 1)).mulVec v 1) := by
      rw [TZ_mat]
      exact ⟨QWDouble.mv0 _ _ _ _ v, QWDouble.mv1 _ _ _ _ v⟩
    rw [sum_range_succ', QWUpper.sumS, QWUpper.mix_comm, QWUpper.mix_add, QWUpper.mix_comm, mix_one,
      QWUpper.mix_comm, QWUpper.mix_maps hm, ih, add_comm]
    congr 1
    · refine sum_congr rfl fun n _ => ?_
      rw [PZ, Matrix.mulVec_mulVec]
    · rw [PZ, Matrix.one_mulVec]; rfl

lemma qf_sum (k : ℕ) (θ : ℝ) (v : Fin 2 → ℂ) : qf (QQ k θ) v =
    ∑ n ∈ range (Nat.fib (k + 1)), N2 ((PZ (zz 0 θ) 0 n).mulVec v) := by
  rw [← sumS_eq]; unfold qf QQ
  cases k with
  | zero =>
    have : Nat.fib (0 + 1) = 1 := rfl
    rw [this, QWUpper.sumS, QWUpper.sumS, QWUpper.act_zero, QWUpper.add_zero']; rfl
  | succ k => rw [(QWUpper.block_eq _ _ k).1.2]

lemma NF_sum (k : ℕ) (θ : ℝ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ n ∈ range (Nat.fib (k + 1)), NF (PZ (zz 0 θ) 0 n * g) =
      qf (QQ k θ) (g.mulVec ![1, 0]) + qf (QQ k θ) (g.mulVec ![0, 1]) := by
  rw [qf_sum, qf_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [NF_cols, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-! Change of the parameter. -/

noncomputable def Dg (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![u, 0; 0, u⁻¹]

lemma TZ_fac {u : ℂ} (hu : u ≠ 0) (w : ℂ) (y : ℕ) :
    TZ (u ^ 2 * w) y = Dg u * TZ w y * Dg u := by
  have hi := mul_inv_cancel₀ hu
  unfold TZ Dg
  split_ifs <;> rw [Matrix.mul_fin_two, Matrix.mul_fin_two, mul_inv] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · ring
  · linear_combination (-(4 / 3 : ℂ)) * hi
  · linear_combination (-(4 / 3 : ℂ)) * hi
  · ring
  · ring
  · linear_combination (-(5 / 12 : ℂ)) * hi
  · linear_combination (-(5 / 12 : ℂ)) * hi
  · ring

lemma core_abs {u w : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : g.det = 1)
    (n : ℕ) : ∃ H : Matrix (Fin 2) (Fin 2) ℂ, PZ (u ^ 2 * w) 0 n * g = PZ w 0 n * g * H ∧
      1 + nn (H - 1) ≤ Real.exp (∑ j ∈ range n, (4 * nn (Dg u - 1) * NF (PZ w 0 j * g) +
        4 * nn (Dg u - 1) * NF (PZ w 0 (j + 1) * g))) := by
  have Ld (j : ℕ) : (PZ w 0 j * g).det = 1 := by
    rw [Matrix.det_mul, QWDouble.PZ_det hw, hg, one_mul]
  have Ab (j : ℕ) : 1 + nn ((PZ w 0 j * g)⁻¹ * Dg u * (PZ w 0 j * g) - 1) ≤
      Real.exp (4 * nn (Dg u - 1) * NF (PZ w 0 j * g)) := by
    have hd := Ld j
    generalize PZ w 0 j * g = L at hd ⊢
    have e : L⁻¹ * Dg u * L - 1 = L⁻¹ * (Dg u - 1) * L := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, (mul_inv_one hd).2]
    have h1 : nn (L⁻¹ * (Dg u - 1) * L) ≤ nn L * nn (Dg u - 1) * nn L := by
      refine (nn_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (nn_nonneg L))
      have := nn_mul L⁻¹ (Dg u - 1)
      rwa [nn_inv hd] at this
    have h2 := mul_le_mul_of_nonneg_left (nn_sq L) (nn_nonneg (Dg u - 1))
    rw [e]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith
  induction n with
  | zero =>
    refine ⟨1, by rw [PZ, PZ, Matrix.mul_one], ?_⟩
    rw [range_zero, sum_empty, Real.exp_zero, sub_self]
    simp only [nn, Matrix.zero_apply, norm_zero]; norm_num
  | succ n ih =>
    obtain ⟨H, h1, h2⟩ := ih
    have s (z : ℂ) : PZ z 0 (n + 1) = TZ z (n + 1) * PZ z 0 n := by
      rw [QWDouble.PZ_append, QWDouble.PZ_one, zero_add]
    have q1 := (mul_inv_one (Ld n)).1
    have q2 := (mul_inv_one (Ld (n + 1))).1
    refine ⟨((PZ w 0 (n + 1) * g)⁻¹ * Dg u * (PZ w 0 (n + 1) * g)) *
      (((PZ w 0 n * g)⁻¹ * Dg u * (PZ w 0 n * g)) * H), ?_, ?_⟩
    · have r1 : PZ w 0 (n + 1) * g * (((PZ w 0 (n + 1) * g)⁻¹ * Dg u * (PZ w 0 (n + 1) * g)) *
          (((PZ w 0 n * g)⁻¹ * Dg u * (PZ w 0 n * g)) * H)) =
          (PZ w 0 (n + 1) * g * (PZ w 0 (n + 1) * g)⁻¹) * Dg u * (PZ w 0 (n + 1) * g) *
          ((PZ w 0 n * g)⁻¹ * Dg u * (PZ w 0 n * g)) * H := by simp only [Matrix.mul_assoc]
      have r2 : Dg u * (TZ w (n + 1) * PZ w 0 n * g) *
          ((PZ w 0 n * g)⁻¹ * Dg u * (PZ w 0 n * g)) * H =
          Dg u * TZ w (n + 1) * ((PZ w 0 n * g) * (PZ w 0 n * g)⁻¹) * Dg u *
            (PZ w 0 n * g * H) := by simp only [Matrix.mul_assoc]
      rw [r1, q2, Matrix.one_mul, s w, r2, q1, Matrix.mul_one, ← h1, s, TZ_fac hu]
      simp only [Matrix.mul_assoc]
    · rw [sum_range_succ, Real.exp_add, Real.exp_add]
      refine (nn_prod_one _ _).trans ?_
      have a1 := Ab n
      have a2 := Ab (n + 1)
      have b := (nn_prod_one ((PZ w 0 n * g)⁻¹ * Dg u * (PZ w 0 n * g)) H).trans
        (mul_le_mul a1 h2 (by linarith [nn_nonneg (H - 1)]) (Real.exp_pos _).le)
      refine (mul_le_mul a2 b (by linarith [nn_nonneg ((PZ w 0 n * g)⁻¹ * Dg u * (PZ w 0 n * g) *
        H - 1)]) (Real.exp_pos _).le).trans (le_of_eq ?_)
      ring

lemma zz_ne (d θ : ℝ) : zz d θ ≠ 0 := Complex.exp_ne_zero _

lemma zz_shift (d θ θ' : ℝ) : ∃ u : ℂ, u ≠ 0 ∧ zz d θ' = u ^ 2 * zz 0 θ ∧
    (|d| + |θ' - θ| ≤ 1 → nn (Dg u - 1) ≤ 2 * (|d| + |θ' - θ|)) := by
  set x : ℂ := ⟨-d / 4, (θ' - θ) / 2⟩
  refine ⟨Complex.exp x, Complex.exp_ne_zero _, ?_, fun h => ?_⟩
  · unfold zz
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    apply Complex.ext
    · simp only [Complex.add_re, x]; ring
    · simp only [Complex.add_im, x]; ring
  · have hx : ‖x‖ ≤ (|d| + |θ' - θ|) / 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im x).trans ?_
      have e1 : |x.re| = |d| / 4 := by
        simp only [x]; rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have e2 : |x.im| = |θ' - θ| / 2 := by
        simp only [x]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [e1, e2]; linarith [abs_nonneg d]
    have h1 := Complex.norm_exp_sub_one_le (x := x) (by linarith)
    have h2 := Complex.norm_exp_sub_one_le (x := -x) (by rw [norm_neg]; linarith)
    rw [norm_neg, Complex.exp_neg] at h2
    have e : nn (Dg (Complex.exp x) - 1) =
        ‖Complex.exp x - 1‖ + ‖(Complex.exp x)⁻¹ - 1‖ := by
      unfold nn Dg
      simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq, sub_zero, norm_zero,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero]
    rw [e]; linarith

lemma N2_e : N2 ![1, 0] = 1 ∧ N2 ![0, 1] = 1 := by
  constructor <;> simp [N2]

lemma frame_sum {C₀ C θ : ℝ} {k : ℕ} {g : Matrix (Fin 2) (Fin 2) ℂ} (hC : C₀ ≤ C)
    (h : IsFrame C₀ θ k g) :
    ∑ n ∈ range (Nat.fib (k + 2)), NF (PZ (zz 0 θ) 0 n * g) ≤ 2 * C * DD (k + 1) θ := by
  have e := NF_sum (k + 1) θ g
  rw [show k + 1 + 1 = k + 2 by ring] at e
  have a := h.up ![1, 0]
  have b := h.up ![0, 1]
  rw [N2_e.1, mul_one] at a
  rw [N2_e.2, mul_one] at b
  have c := mul_le_mul_of_nonneg_right hC (O.DD_pos (k + 1) θ).le
  rw [e]; linarith

/-- the sum with the last term -/
lemma frame_sum' {C₀ C θ : ℝ} {k : ℕ} {g : Matrix (Fin 2) (Fin 2) ℂ} (hC : C₀ ≤ C)
    (h : IsFrame C₀ θ k g) :
    ∑ n ∈ range (Nat.fib (k + 2) + 1), NF (PZ (zz 0 θ) 0 n * g) ≤
      (1 + 64 * C ^ 2) * (2 * C * DD (k + 1) θ) := by
  have s := frame_sum hC h
  have f0 : 0 < Nat.fib (k + 2) := Nat.fib_pos.2 (by omega)
  have t := single_le_sum (f := fun n => NF (PZ (zz 0 θ) 0 n * g))
    (fun n _ => NF_nonneg _) (mem_range.2 f0)
  have t0 : NF g ≤ 2 * C * DD (k + 1) θ := by
    refine le_trans (le_of_eq ?_) (t.trans s)
    simp only [PZ, Matrix.one_mul]
  have e : Mk (k + 1) θ * g = g * (g⁻¹ * Mk (k + 1) θ * g) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (mul_inv_one h.det).1, Matrix.one_mul]
  have b := nn_le (c := C) fun i j => (h.bd1 i j).trans hC
  have b0 := nn_nonneg (g⁻¹ * Mk (k + 1) θ * g)
  have g0 := nn_nonneg g
  have l : NF (Mk (k + 1) θ * g) ≤ 64 * C ^ 2 * NF g := by
    refine (NF_le _).trans ?_
    have h1 : nn (Mk (k + 1) θ * g) ≤ nn g * (4 * C) := by
      rw [e]; exact (nn_mul _ _).trans (mul_le_mul_of_nonneg_left b g0)
    have h2 := pow_le_pow_left₀ (nn_nonneg _) h1 2
    have h3 := mul_le_mul_of_nonneg_left (nn_sq g) (sq_nonneg (4 * C))
    linarith
  rw [sum_range_succ, PZ_Mk]
  have m := mul_le_mul_of_nonneg_left t0 (show 0 ≤ 64 * C ^ 2 by positivity)
  linarith

lemma exp_sub (K x : ℝ) (hK : 0 ≤ K) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (K * x) - 1 ≤ K * Real.exp K * x := by
  have a := Real.add_one_le_exp (-(K * x))
  have b := Real.exp_pos (K * x)
  have c : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have d : Real.exp (K * x) ≤ Real.exp K := Real.exp_le_exp.2 (by nlinarith)
  have e := mul_le_mul_of_nonneg_right a b.le
  have f := mul_le_mul_of_nonneg_left d (mul_nonneg hK h0)
  rw [c] at e; linarith

/-- `core` with the sum of the moduli. -/
lemma core_nn (C₀ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ θ' d : ℝ) (k : ℕ)
    (g : Matrix (Fin 2) (Fin 2) ℂ), IsFrame C₀ θ k g →
    (|d| + |θ' - θ|) * DD (k + 1) θ ≤ 1 → ∀ n ≤ Nat.fib (k + 2), ∃ H : Matrix (Fin 2) (Fin 2) ℂ,
      PZ (zz d θ') 0 n * g = PZ (zz 0 θ) 0 n * g * H ∧
      nn (H - 1) ≤ C * ((|d| + |θ' - θ|) * DD (k + 1) θ) := by
  set C := max C₀ 1
  have C1 : 1 ≤ C := le_max_right _ _
  set K := 32 * C * (1 + 64 * C ^ 2)
  have K0 : 0 ≤ K := by positivity
  refine ⟨max 1 (K * Real.exp K), le_max_left _ _, fun θ θ' d k g hf hx n hn => ?_⟩
  set δ := |d| + |θ' - θ|
  have δ0 : 0 ≤ δ := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have D1 := O.DD_ge (k + 1) θ
  have δ1 : δ ≤ 1 := (le_mul_of_one_le_right δ0 D1).trans hx
  have x0 : 0 ≤ δ * DD (k + 1) θ := mul_nonneg δ0 (by linarith)
  obtain ⟨u, u0, ez, hu⟩ := zz_shift d θ θ'
  have hu' := hu δ1
  obtain ⟨H, h1, h2⟩ := core_abs u0 (zz_ne 0 θ) hf.det n
  refine ⟨H, by rw [ez]; exact h1, ?_⟩
  have s := frame_sum' (le_max_left C₀ 1) hf
  have q0 := nn_nonneg (Dg u - 1)
  have a1 : ∑ j ∈ range n, NF (PZ (zz 0 θ) 0 j * g) ≤
      ∑ n ∈ range (Nat.fib (k + 2) + 1), NF (PZ (zz 0 θ) 0 n * g) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => NF_nonneg _
  have a2 : ∑ j ∈ range n, NF (PZ (zz 0 θ) 0 (j + 1) * g) ≤
      ∑ n ∈ range (Nat.fib (k + 2) + 1), NF (PZ (zz 0 θ) 0 n * g) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (range_mono (show n + 1 ≤ Nat.fib (k + 2) + 1 by omega)) fun _ _ _ => NF_nonneg _)
    rw [sum_range_succ']
    linarith [NF_nonneg (PZ (zz 0 θ) 0 0 * g)]
  have a3 : ∑ j ∈ range n, (4 * nn (Dg u - 1) * NF (PZ (zz 0 θ) 0 j * g) +
      4 * nn (Dg u - 1) * NF (PZ (zz 0 θ) 0 (j + 1) * g)) ≤ K * (δ * DD (k + 1) θ) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_add]
    have t : 0 ≤ (1 + 64 * C ^ 2) * (2 * C * DD (k + 1) θ) := by
      have := O.DD_pos (k + 1) θ
      positivity
    have a12 : ∑ j ∈ range n, NF (PZ (zz 0 θ) 0 j * g) +
        ∑ j ∈ range n, NF (PZ (zz 0 θ) 0 (j + 1) * g) ≤
        2 * ((1 + 64 * C ^ 2) * (2 * C * DD (k + 1) θ)) := by linarith [a1.trans s, a2.trans s]
    have b := mul_le_mul (show 4 * nn (Dg u - 1) ≤ 8 * δ by linarith)
      a12
      (add_nonneg (sum_nonneg fun _ _ => NF_nonneg _) (sum_nonneg fun _ _ => NF_nonneg _))
      (show 0 ≤ 8 * δ by linarith)
    refine b.trans (le_of_eq ?_)
    simp only [K]; ring
  have a4 := (h2.trans (Real.exp_le_exp.2 a3))
  have a5 := exp_sub K _ K0 x0 hx
  have a6 := mul_le_mul_of_nonneg_right (le_max_right 1 (K * Real.exp K)) x0
  linarith

/-- The partial products at two parameters, compared in a frame. -/
theorem core (R C₀ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ θ' d : ℝ) (k : ℕ)
    (g : Matrix (Fin 2) (Fin 2) ℂ), GoodR R θ (k + 1) → IsFrame C₀ θ k g →
    (|d| + |θ' - θ|) * DD (k + 1) θ ≤ 1 → ∀ n ≤ Nat.fib (k + 2), ∃ H : Matrix (Fin 2) (Fin 2) ℂ,
      PZ (zz d θ') 0 n * g = PZ (zz 0 θ) 0 n * g * H ∧
      ∀ i j, ‖(H - 1) i j‖ ≤ C * ((|d| + |θ' - θ|) * DD (k + 1) θ) := by
  obtain ⟨C, h1, h⟩ := core_nn C₀
  refine ⟨C, h1, fun θ θ' d k g _ hf hx n hn => ?_⟩
  obtain ⟨H, e, b⟩ := h θ θ' d k g hf hx n hn
  exact ⟨H, e, fun i j => (nn_entry _ i j).trans b⟩

end A7
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2)
open Finset
namespace QX
namespace A7

lemma qf_nonneg (k : ℕ) (θ : ℝ) (v : Fin 2 → ℂ) : 0 ≤ qf (QQ k θ) v := by
  rw [qf_sum]; exact sum_nonneg fun _ _ => QWDouble.N2_nonneg _

lemma qf_mono {j k : ℕ} (h : j ≤ k) (θ : ℝ) (v : Fin 2 → ℂ) :
    qf (QQ j θ) v ≤ qf (QQ k θ) v := by
  rw [qf_sum, qf_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.fib_mono (by omega)))
    fun _ _ _ => QWDouble.N2_nonneg _

lemma sum_zero (θ : ℝ) (z : ℂ) (v : Fin 2 → ℂ) :
    ∑ n ∈ range (Nat.fib (0 + 1)), N2 ((PZ z 0 n).mulVec v) = qf (QQ 0 θ) v := by
  have f : Nat.fib (0 + 1) = 1 := rfl
  rw [qf_sum, f, sum_range_one, sum_range_one]; rfl

/-- the lower bound of a frame, for the form of its own level -/
lemma lo' {C θ : ℝ} {k : ℕ} {g : Matrix (Fin 2) (Fin 2) ℂ} (hC : 0 ≤ C)
    (h : IsFrame C θ k g) (v : Fin 2 → ℂ) :
    DD (k + 1) θ * N2 (g⁻¹.mulVec v) ≤ C * qf (QQ (k + 1) θ) v ∧ g.mulVec (g⁻¹.mulVec v) = v := by
  have e : g.mulVec (g⁻¹.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, (mul_inv_one h.det).1, Matrix.one_mulVec]
  refine ⟨?_, e⟩
  have a := h.lo (g⁻¹.mulVec v)
  rw [e] at a
  exact a.trans (mul_le_mul_of_nonneg_left (qf_mono (show k - 1 ≤ k + 1 by omega) θ v) hC)

lemma nn_one : nn 1 = 2 := by
  unfold nn
  rw [Matrix.one_apply_eq, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), norm_one, norm_zero]
  norm_num

lemma nn_H (H : Matrix (Fin 2) (Fin 2) ℂ) : nn H ≤ 2 + nn (H - 1) := by
  have := nn_add 1 (H - 1)
  rwa [nn_one, add_sub_cancel] at this

lemma sum_upper (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ θ' d : ℝ) (k : ℕ), GoodR R θ k →
    (|d| + |θ' - θ|) * DD k θ ≤ 1 → ∀ v : Fin 2 → ℂ,
      ∑ n ∈ range (Nat.fib (k + 1)), N2 ((PZ (zz d θ') 0 n).mulVec v) ≤ C * qf (QQ k θ) v := by
  obtain ⟨C₀, c1, hF⟩ := A5.frame R
  obtain ⟨A, a1, hA⟩ := core_nn C₀
  refine ⟨4 * (2 + A) ^ 2 * (2 * C₀) * C₀, ?_, fun θ θ' d k hg hx v => ?_⟩
  · have h1 : 1 ≤ (2 + A) ^ 2 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ C₀ * C₀ := one_le_mul_of_one_le_of_one_le c1 c1
    have h3 : 1 ≤ (2 + A) ^ 2 * (C₀ * C₀) := one_le_mul_of_one_le_of_one_le h1 h2
    linarith
  cases k with
  | zero =>
    rw [sum_zero θ]
    have q := qf_nonneg 0 θ v
    have h1 : 1 ≤ (2 + A) ^ 2 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ C₀ * C₀ := one_le_mul_of_one_le_of_one_le c1 c1
    have h3 : 1 ≤ (2 + A) ^ 2 * (C₀ * C₀) := one_le_mul_of_one_le_of_one_le h1 h2
    exact le_mul_of_one_le_left q (by linarith)
  | succ k =>
    obtain ⟨g, hf⟩ := hF θ k hg
    obtain ⟨l1, l2⟩ := lo' (by linarith) hf v
    have s := frame_sum le_rfl hf
    set w := g⁻¹.mulVec v
    have w0 := QWDouble.N2_nonneg w
    have t (n : ℕ) (hn : n ∈ range (Nat.fib (k + 2))) : N2 ((PZ (zz d θ') 0 n).mulVec v) ≤
        4 * (2 + A) ^ 2 * N2 w * NF (PZ (zz 0 θ) 0 n * g) := by
      obtain ⟨H, e, b⟩ := hA θ θ' d k g hf hx n (mem_range.1 hn).le
      have e2 : (PZ (zz d θ') 0 n).mulVec v =
          (PZ (zz 0 θ) 0 n * g).mulVec (H.mulVec w) := by
        rw [Matrix.mulVec_mulVec, ← e, ← Matrix.mulVec_mulVec, l2]
      have b2 : nn H ≤ 2 + A := (nn_H H).trans (by nlinarith)
      rw [e2]
      refine (N2_mulVec _ _).trans ?_
      have u1 := (N2_mulVec H w).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nn_nonneg H) b2 2) w0)
      refine (mul_le_mul (nn_sq _) u1 (QWDouble.N2_nonneg _)
        (mul_nonneg (by norm_num) (NF_nonneg _))).trans (le_of_eq (by ring))
    refine (sum_le_sum t).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left s (by positivity)).trans ?_
    have := mul_le_mul_of_nonneg_left l1 (show 0 ≤ 4 * (2 + A) ^ 2 * (2 * C₀) by positivity)
    linarith

/-- The form `Q_k` is bounded by the partial products at a complex parameter near by. -/
theorem sum_lower (R : ℝ) : ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ (θ θ' d : ℝ) (k : ℕ), GoodR R θ k →
    (|d| + |θ' - θ|) * DD k θ ≤ c → ∀ v : Fin 2 → ℂ,
      qf (QQ k θ) v ≤ C * ∑ n ∈ range (Nat.fib (k + 1)), N2 ((PZ (zz d θ') 0 n).mulVec v) := by
  obtain ⟨C₀, c1, hF⟩ := A5.frame R
  obtain ⟨A, a1, hA⟩ := core_nn C₀
  have AC : 1 ≤ A * C₀ := one_le_mul_of_one_le_of_one_le a1 c1
  refine ⟨1 / (8 * (A * C₀)), 4, by positivity, by norm_num, fun θ θ' d k hg hx v => ?_⟩
  cases k with
  | zero =>
    rw [sum_zero θ]
    linarith [qf_nonneg 0 θ v]
  | succ k =>
    obtain ⟨g, hf⟩ := hF θ k hg
    obtain ⟨l1, l2⟩ := lo' (by linarith) hf v
    have s := frame_sum le_rfl hf
    set w := g⁻¹.mulVec v
    have w0 := QWDouble.N2_nonneg w
    set x := (|d| + |θ' - θ|) * DD (k + 1) θ
    have x0 : 0 ≤ x := mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (O.DD_pos _ _).le
    have x2 : A * C₀ * x ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hx (show 0 ≤ A * C₀ by linarith)
      refine this.trans (le_of_eq ?_)
      have : A * C₀ ≠ 0 := by linarith
      field_simp
    have x1 : x ≤ 1 := by nlinarith
    have t (n : ℕ) (hn : n ∈ range (Nat.fib (k + 2))) : N2 ((PZ (zz 0 θ) 0 n).mulVec v) ≤
        2 * N2 ((PZ (zz d θ') 0 n).mulVec v) +
          8 * (A * x) ^ 2 * N2 w * NF (PZ (zz 0 θ) 0 n * g) := by
      obtain ⟨H, e, b⟩ := hA θ θ' d k g hf x1 n (mem_range.1 hn).le
      have e2 : (PZ (zz d θ') 0 n).mulVec v =
          (PZ (zz 0 θ) 0 n * g).mulVec (H.mulVec w) := by
        rw [Matrix.mulVec_mulVec, ← e, ← Matrix.mulVec_mulVec, l2]
      have e3 : (PZ (zz 0 θ) 0 n).mulVec v = (PZ (zz 0 θ) 0 n * g).mulVec w := by
        rw [← Matrix.mulVec_mulVec, l2]
      have e4 : (PZ (zz 0 θ) 0 n).mulVec v = (PZ (zz d θ') 0 n).mulVec v +
          -(PZ (zz 0 θ) 0 n * g).mulVec ((H - 1).mulVec w) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, ← e2, ← e3]; abel
      have u1 := (N2_mulVec (H - 1) w).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nn_nonneg _) b 2) w0)
      have u2 := (N2_mulVec (PZ (zz 0 θ) 0 n * g) ((H - 1).mulVec w)).trans
        (mul_le_mul (nn_sq _) u1 (QWDouble.N2_nonneg _) (mul_nonneg (by norm_num) (NF_nonneg _)))
      have u3 (a b : Fin 2 → ℂ) : N2 (a + -b) ≤ 2 * N2 a + 2 * N2 b := by
        have p := QWDouble.nrm_add (a 0) (-b 0)
        have q := QWDouble.nrm_add (a 1) (-b 1)
        rw [norm_neg] at p q
        unfold N2; simp only [Pi.add_apply, Pi.neg_apply]; linarith
      rw [e4]
      refine (u3 _ _).trans ?_
      linarith
    have q := qf_nonneg (k + 1) θ v
    have r := sum_le_sum t
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← qf_sum (k + 1) θ v] at r
    have r2 := mul_le_mul_of_nonneg_left s (show 0 ≤ 8 * (A * x) ^ 2 * N2 w by positivity)
    have r3 := mul_le_mul_of_nonneg_left l1
      (show 0 ≤ 16 * (A * x) ^ 2 * C₀ by have : 0 ≤ C₀ := by linarith
                                         positivity)
    have r4 : 16 * (A * C₀ * x) ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (show 0 ≤ A * C₀ * x by positivity) x2 2
      linarith
    have r5 := mul_le_mul_of_nonneg_right r4 q
    change qf (QQ (k + 1) θ) v ≤ 4 * ∑ n ∈ range (Nat.fib (k + 2)), _
    linarith

lemma qf_e (S : QForm) : qf S ![1, 0] = S.p ∧ qf S ![0, 1] = S.p := by
  constructor <;> simp [qf, mix, vec]

theorem QZ_le (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ θ' d : ℝ) (k : ℕ), GoodR R θ k →
    (|d| + |θ' - θ|) * DD k θ ≤ 1 → QZ (zz d θ') k ≤ C * TQ k θ := by
  obtain ⟨C, c1, h⟩ := sum_upper R
  refine ⟨C, c1, fun θ θ' d k hg hx => ?_⟩
  have a := h θ θ' d k hg hx ![1, 0]
  have b := h θ θ' d k hg hx ![0, 1]
  rw [(qf_e _).1] at a
  rw [(qf_e _).2] at b
  have e : QZ (zz d θ') k = ∑ n ∈ range (Nat.fib (k + 1)),
      N2 ((PZ (zz d θ') 0 n).mulVec ![1, 0]) + ∑ n ∈ range (Nat.fib (k + 1)),
      N2 ((PZ (zz d θ') 0 n).mulVec ![0, 1]) := by
    rw [← sum_add_distrib]; unfold QZ
    refine sum_congr rfl fun n _ => ?_
    rw [← NF_cols]; unfold NF
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
  rw [e]; unfold TQ; linarith

/-- Comparison of forms gives comparison of determinants. -/
lemma D_le {S T : QForm} {C : ℝ} (hS : QWUpper.Pos S) (hC : 0 ≤ C)
    (h : ∀ v : Fin 2 → ℂ, qf S v ≤ C * qf T v) : QWUpper.D S ≤ C * QWUpper.D T := by
  set U : QForm := ⟨C * T.p - S.p, C * T.q - S.q, C * T.r - S.r⟩
  have hU (x : ℝ) (a b : ℝ) : 0 ≤ U.p * (x ^ 2 + (a ^ 2 + b ^ 2)) + 2 * U.q * (x * a) -
      2 * U.r * (x * b) := by
    have := h ![⟨x, 0⟩, ⟨a, b⟩]
    simp only [qf, mix, vec, QWUpper.nsq, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [U]; linarith
  have p0 : 0 ≤ U.p := by have := hU 1 0 0; linarith
  have m0 : 0 ≤ mix U U := by
    rcases p0.lt_or_eq with p | p
    · have := hU U.p (-U.q) U.r
      have e : U.p * (U.p ^ 2 + ((-U.q) ^ 2 + U.r ^ 2)) + 2 * U.q * (U.p * (-U.q)) -
          2 * U.r * (U.p * U.r) = U.p * mix U U := by simp only [mix]; ring
      rw [e] at this
      exact nonneg_of_mul_nonneg_right this p
    · have := hU 1 (-U.q) U.r
      rw [← p] at this
      have : mix U U = 0 := by
        have q0 : U.q = 0 := by nlinarith [sq_nonneg U.q, sq_nonneg U.r]
        have r0 : U.r = 0 := by nlinarith [sq_nonneg U.q, sq_nonneg U.r]
        simp only [mix, ← p, q0, r0]; ring
      rw [this]
  have k := QWUpper.mix_ge' hS.1.le hS.2.le p0 m0
  have k0 : 0 ≤ mix S U := le_trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) k
  have e : C ^ 2 * mix T T = mix S S + 2 * mix S U + mix U U := by
    simp only [mix, U]; ring
  unfold QWUpper.D
  rw [← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C), e]
  exact Real.sqrt_le_sqrt (by linarith)

theorem Dcmp (R : ℝ) : ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ (θ θ' : ℝ) (k : ℕ), GoodR R θ k →
    |θ' - θ| * DD k θ ≤ c → DD k θ ≤ C * DD k θ' ∧ DD k θ' ≤ C * DD k θ ∧
      TQ k θ ≤ C * TQ k θ' ∧ TQ k θ' ≤ C * TQ k θ := by
  obtain ⟨C, c1, h⟩ := sum_upper R
  obtain ⟨c, C', c0, c1', h'⟩ := sum_lower R
  refine ⟨min c 1, max C C', lt_min c0 one_pos, min_le_right _ _, le_max_of_le_left c1,
    fun θ θ' k hg hx => ?_⟩
  have e : (|(0 : ℝ)| + |θ' - θ|) * DD k θ = |θ' - θ| * DD k θ := by rw [abs_zero, zero_add]
  have u (v : Fin 2 → ℂ) : qf (QQ k θ') v ≤ max C C' * qf (QQ k θ) v := by
    rw [qf_sum k θ']
    exact (h θ θ' 0 k hg (by rw [e]; exact hx.trans (min_le_right _ _)) v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (qf_nonneg _ _ _))
  have l (v : Fin 2 → ℂ) : qf (QQ k θ) v ≤ max C C' * qf (QQ k θ') v := by
    have := h' θ θ' 0 k hg (by rw [e]; exact hx.trans (min_le_left _ _)) v
    rw [← qf_sum k θ'] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (qf_nonneg _ _ _))
  have P (t : ℝ) : QWUpper.Pos (QQ k t) := (QWUpper.SS_pos (Real.cos_sq_add_sin_sq t) k).1
  have m0 : 0 ≤ max C C' := le_max_of_le_left (by linarith)
  refine ⟨D_le (P θ) m0 l, D_le (P θ') m0 u, ?_, ?_⟩
  · have := l ![1, 0]
    rw [(qf_e _).1, (qf_e _).1] at this
    unfold TQ; linarith
  · have := u ![1, 0]
    rw [(qf_e _).1, (qf_e _).1] at this
    unfold TQ; linarith

end A7
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2)
open Finset
namespace QX
namespace A7

lemma Mk_trace (k : ℕ) (θ : ℝ) : (Mk k θ).trace = ((2 * X k θ : ℝ) : ℂ) := by
  unfold Mk mat X
  rw [Matrix.trace_fin_two_of]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re]; ring
  · simp only [Complex.add_im, Complex.ofReal_im]; ring

lemma tr_real (k : ℕ) (θ : ℝ) : tr (zz 0 θ) (k + 1) = ((2 * X (k + 1) θ : ℝ) : ℂ) := by
  unfold tr
  rw [show k + 1 + 1 = k + 2 by ring, PZ_Mk, Mk_trace]

lemma block (z : ℂ) (k : ℕ) (hk : 1 ≤ k) : PZ z 0 (Nat.fib (k + 3)) =
    PZ z 0 (Nat.fib (k + 1)) * PZ z 0 (Nat.fib (k + 2)) := by
  rw [show Nat.fib (k + 3) = Nat.fib (k + 2) + Nat.fib (k + 1) by
    rw [show k + 3 = k + 1 + 2 by ring, Nat.fib_add_two, add_comm], QWDouble.PZ_append]
  congr 1
  refine QWDouble.PZ_shift z _ _ _ fun i hi hL => ?_
  have h2 : 2 ≤ Nat.fib (k + 2) := Nat.fib_mono (show 3 ≤ k + 2 by omega)
  have h3 : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have := QWDouble.word_shift (k := k + 1) (m := i)
    (QWDouble.not_bad _ _ (by omega) (by rw [h3]; push_cast; omega))
    (QWDouble.not_bad _ _ (by omega) (by rw [h3]; push_cast; omega))
  push_cast; rw [zero_add, zero_add, ← this]

lemma near {d θ θ' : ℝ} (h : |d| + |θ' - θ| ≤ 1) :
    ‖zz d θ' - zz 0 θ‖ ≤ 2 * (|d| + |θ' - θ|) ∧
    ‖(zz d θ')⁻¹ - (zz 0 θ)⁻¹‖ ≤ 2 * (|d| + |θ' - θ|) ∧ ‖zz 0 θ‖ = 1 := by
  set y : ℂ := ⟨-d / 2, θ' - θ⟩
  have n0 : ‖zz 0 θ‖ = 1 := by unfold zz; rw [Complex.norm_exp]; norm_num
  have e : zz d θ' = Complex.exp y * zz 0 θ := by
    unfold zz; rw [← Complex.exp_add]; congr 1
    apply Complex.ext
    · simp only [Complex.add_re, y]; ring
    · simp only [Complex.add_im, y]; ring
  have hy : ‖y‖ ≤ |d| + |θ' - θ| := by
    refine (Complex.norm_le_abs_re_add_abs_im y).trans ?_
    have e1 : |y.re| = |d| / 2 := by
      simp only [y]; rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have e2 : |y.im| = |θ' - θ| := rfl
    rw [e1, e2]; linarith [abs_nonneg d]
  have h1 := Complex.norm_exp_sub_one_le (x := y) (by linarith)
  have h2 := Complex.norm_exp_sub_one_le (x := -y) (by rw [norm_neg]; linarith)
  rw [norm_neg, Complex.exp_neg] at h2
  refine ⟨?_, ?_, n0⟩
  · rw [e, show Complex.exp y * zz 0 θ - zz 0 θ = (Complex.exp y - 1) * zz 0 θ by ring, norm_mul,
      n0, mul_one]; linarith
  · rw [e, mul_inv, show (Complex.exp y)⁻¹ * (zz 0 θ)⁻¹ - (zz 0 θ)⁻¹ =
      ((Complex.exp y)⁻¹ - 1) * (zz 0 θ)⁻¹ by ring, norm_mul, norm_inv, n0, inv_one, mul_one]
    linarith

lemma tr_two (z : ℂ) (h : z ≠ 0) : tr z 2 = 65 / 36 * (z ^ 2 + z⁻¹ ^ 2) + 10 / 9 := by
  obtain ⟨-, w1, w2, -, -, -⟩ := QWUpper.fibWord_values
  have t1 : TZ z 1 = !![13 / 12 * z, 5 / 12; 5 / 12, 13 / 12 * z⁻¹] := by
    unfold TZ; rw [if_neg]
    rw [show ((1 : ℕ) : ℤ) = 1 by norm_num, w1]; norm_num
  have t2 : TZ z 2 = !![5 / 3 * z, 4 / 3; 4 / 3, 5 / 3 * z⁻¹] := by
    unfold TZ; rw [if_pos]
    rw [show ((2 : ℕ) : ℤ) = 2 by norm_num, w2]
  have p2 : tr z 2 = (TZ z 2 * TZ z 1).trace := by
    change (1 * TZ z 2 * TZ z 1).trace = _
    rw [Matrix.one_mul]
  rw [p2, t1, t2, Matrix.mul_fin_two, Matrix.trace_fin_two_of]; ring

lemma sq_near {z w : ℂ} {δ : ℝ} (h : ‖z - w‖ ≤ 2 * δ) (hw : ‖w‖ = 1) (h1 : δ ≤ 1) :
    ‖z ^ 2 - w ^ 2‖ ≤ 8 * δ := by
  have e : z ^ 2 - w ^ 2 = (z - w) * ((z - w) + 2 * w) := by ring
  have a : ‖(z - w) + 2 * w‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hw, Complex.norm_ofNat]; linarith
  rw [e, norm_mul]
  have := mul_le_mul h a (norm_nonneg _) ((norm_nonneg _).trans h)
  linarith

lemma conj_trace {g P M H : Matrix (Fin 2) (Fin 2) ℂ} (hg : g.det = 1) (h : P * g = M * g * H) :
    P.trace = (g⁻¹ * M * g * H).trace := by
  have e : g⁻¹ * M * g * H = g⁻¹ * (P * g) := by rw [h]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, (mul_inv_one hg).1, Matrix.mul_one]

/-- The complex half traces of the levels `k`, `k + 1`. -/
theorem trace (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ θ' d : ℝ) (k : ℕ), 1 ≤ k → GoodR R θ k →
    (|d| + |θ' - θ|) * DD k θ ≤ 1 →
    ‖tr (zz d θ') k - ((2 * X k θ : ℝ) : ℂ)‖ ≤ C * ((|d| + |θ' - θ|) * DD k θ) ∧
    ‖tr (zz d θ') (k + 1) - ((2 * X (k + 1) θ : ℝ) : ℂ)‖ ≤ C * ((|d| + |θ' - θ|) * DD k θ) := by
  obtain ⟨C₀, c1, hF⟩ := A5.frame R
  obtain ⟨A, a1, hA⟩ := core_nn C₀
  have AC : 1 ≤ A * C₀ := one_le_mul_of_one_le_of_one_le a1 c1
  have C2 : 1 ≤ C₀ ^ 2 := one_le_pow₀ c1
  have E1 : 0 ≤ C₀ ^ 2 * A * (3 + A) := by positivity
  refine ⟨4 * C₀ * A + 16 * C₀ ^ 2 * A * (3 + A) + 29, by nlinarith,
    fun θ θ' d k hk hg hx => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨g, hf⟩ := hF θ j hg
  set δ := |d| + |θ' - θ|
  have δ0 : 0 ≤ δ := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have D1 := O.DD_ge (j + 1) θ
  have δx : δ ≤ δ * DD (j + 1) θ := le_mul_of_one_le_right δ0 D1
  set x := δ * DD (j + 1) θ
  have x0 : 0 ≤ x := δ0.trans δx
  have AC0 : 0 ≤ C₀ * A * x := by positivity
  have E0 : 0 ≤ C₀ ^ 2 * A * (3 + A) * x := mul_nonneg E1 x0
  obtain ⟨H, h1, h2⟩ := hA θ θ' d j g hf hx _ le_rfl
  rw [PZ_Mk] at h1
  have b1 := nn_le hf.bd1
  have b0 := nn_le hf.bd0
  have t1 : (g⁻¹ * Mk (j + 1) θ * g).trace = ((2 * X (j + 1) θ : ℝ) : ℂ) := by
    have := conj_trace (P := Mk (j + 1) θ) (M := Mk (j + 1) θ) (H := 1) hf.det
      (by rw [Matrix.mul_one])
    rw [Matrix.mul_one, Mk_trace] at this
    exact this.symm
  constructor
  · have e : tr (zz d θ') (j + 1) = (g⁻¹ * Mk (j + 1) θ * g * H).trace := conj_trace hf.det h1
    rw [e, ← t1, ← Matrix.trace_sub]
    have e2 : g⁻¹ * Mk (j + 1) θ * g * H - g⁻¹ * Mk (j + 1) θ * g =
        (g⁻¹ * Mk (j + 1) θ * g) * (H - 1) := by rw [Matrix.mul_sub, Matrix.mul_one]
    rw [e2]
    have := (trace_le_nn _).trans ((nn_mul _ _).trans
      (mul_le_mul b1 h2 (nn_nonneg _) (by linarith)))
    linarith
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain ⟨n1, n2, n0⟩ := near (d := d) (θ := θ) (θ' := θ') (δx.trans hx)
      have hd : δ ≤ 1 := δx.trans hx
      have s1 := sq_near n1 n0 hd
      have s2 := sq_near n2 (by rw [norm_inv, n0, inv_one]) hd
      have r := tr_real 1 θ
      rw [show 1 + 1 = 2 by rfl] at r
      change ‖tr (zz d θ') 2 - ((2 * X 2 θ : ℝ) : ℂ)‖ ≤ _
      rw [← r, tr_two _ (zz_ne _ _), tr_two _ (zz_ne _ _)]
      rw [show 65 / 36 * (zz d θ' ^ 2 + (zz d θ')⁻¹ ^ 2) + 10 / 9 -
        (65 / 36 * (zz 0 θ ^ 2 + (zz 0 θ)⁻¹ ^ 2) + 10 / 9) = ((65 / 36 : ℝ) : ℂ) *
          ((zz d θ' ^ 2 - zz 0 θ ^ 2) + ((zz d θ')⁻¹ ^ 2 - (zz 0 θ)⁻¹ ^ 2)) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      have s3 := norm_add_le (zz d θ' ^ 2 - zz 0 θ ^ 2) ((zz d θ')⁻¹ ^ 2 - (zz 0 θ)⁻¹ ^ 2)
      linarith
    · obtain ⟨H', h3, h4⟩ := hA θ θ' d j g hf hx (Nat.fib (j + 1)) (Nat.fib_mono (by omega))
      have m0 : PZ (zz 0 θ) 0 (Nat.fib (j + 1)) = Mk j θ := by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        exact PZ_Mk θ i
      rw [m0] at h3
      set N0 := g⁻¹ * Mk j θ * g
      set N1 := g⁻¹ * Mk (j + 1) θ * g
      have gi := (mul_inv_one hf.det).1
      have e : tr (zz d θ') (j + 1 + 1) = (N0 * H' * (N1 * H)).trace := by
        have p : PZ (zz d θ') 0 (Nat.fib (j + 3)) * g = Mk j θ * g * (H' * (N1 * H)) := by
          rw [block _ _ hj, Matrix.mul_assoc, h1]
          have q : Mk (j + 1) θ * g * H = g * (N1 * H) := by
            have : g * (N1 * H) = (g * g⁻¹) * (Mk (j + 1) θ * g * H) := by
              simp only [N1, Matrix.mul_assoc]
            rw [this, gi, Matrix.one_mul]
          rw [q, ← Matrix.mul_assoc, h3]; simp only [Matrix.mul_assoc]
        have := conj_trace hf.det p
        rw [← Matrix.mul_assoc] at this
        exact this
      have e' : ((2 * X (j + 1 + 1) θ : ℝ) : ℂ) = (N0 * N1).trace := by
        rw [← Mk_trace]
        have q : Mk (j + 1 + 1) θ = Mk j θ * Mk (j + 1) θ := by
          unfold Mk; rw [← mat_mul]; rfl
        have p : Mk (j + 1 + 1) θ * g = Mk j θ * g * N1 := by
          have : Mk j θ * g * N1 = Mk j θ * (g * g⁻¹) * (Mk (j + 1) θ * g) := by
            simp only [N1, Matrix.mul_assoc]
          rw [this, gi, Matrix.mul_one, q, Matrix.mul_assoc]
        exact conj_trace hf.det p
      have e2 : N0 * H' * (N1 * H) - N0 * N1 =
          N0 * (H' - 1) * (N1 * H) + N0 * (N1 * (H - 1)) := by noncomm_ring
      rw [e, e', ← Matrix.trace_sub, e2]
      have z0 := nn_nonneg N0
      have z1 := nn_nonneg N1
      have hH : nn H ≤ 2 + A := (nn_H H).trans (by nlinarith)
      have k1 : nn (N1 * H) ≤ 4 * C₀ * (2 + A) :=
        (nn_mul _ _).trans (mul_le_mul b1 hH (nn_nonneg _) (by linarith))
      have k2 : nn (N0 * (H' - 1)) ≤ 4 * C₀ * (A * x) :=
        (nn_mul _ _).trans (mul_le_mul b0 h4 (nn_nonneg _) (by linarith))
      have k3 : nn (N1 * (H - 1)) ≤ 4 * C₀ * (A * x) :=
        (nn_mul _ _).trans (mul_le_mul b1 h2 (nn_nonneg _) (by linarith))
      have l1 := (nn_mul (N0 * (H' - 1)) (N1 * H)).trans
        (mul_le_mul k2 k1 (nn_nonneg _) (by positivity))
      have l2 := (nn_mul N0 (N1 * (H - 1))).trans
        (mul_le_mul b0 k3 (nn_nonneg _) (by linarith))
      have l3 := (trace_le_nn _).trans
        (nn_add (N0 * (H' - 1) * (N1 * H)) (N0 * (N1 * (H - 1))))
      linarith

/-- half trace of the level `j`, as an analytic function; for `j = 0` one site of the type 0 -/
noncomputable def Fz (j : ℕ) (z : ℂ) : ℂ := if j = 0 then 5 / 6 * (z + z⁻¹) else tr z j / 2

lemma zz_add (θ : ℝ) : zz 0 θ + (zz 0 θ)⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [(zz_circle θ).2, (zz_circle θ).1]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re]; ring
  · simp only [Complex.add_im, Complex.ofReal_im]; ring

lemma Fz_real (j : ℕ) (θ : ℝ) : Fz j (zz 0 θ) = ((X j θ : ℝ) : ℂ) := by
  unfold Fz
  cases j with
  | zero =>
    have x0 : X 0 θ = 5 / 3 * Real.cos θ := rfl
    rw [if_pos rfl, zz_add, x0]; push_cast; ring
  | succ j =>
    rw [if_neg (Nat.succ_ne_zero j), tr_real]; push_cast; ring

/-- All three coordinates of the orbit at a complex parameter. -/
lemma all (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ θ' d : ℝ) (k j : ℕ), GoodR R θ k →
    j ≤ k + 1 → k ≤ j + 1 → (|d| + |θ' - θ|) * DD k θ ≤ 1 →
    ‖Fz j (zz d θ') - ((X j θ : ℝ) : ℂ)‖ ≤ C * ((|d| + |θ' - θ|) * DD k θ) := by
  obtain ⟨C, c1, h⟩ := trace R
  refine ⟨C + 4, by linarith, fun θ θ' d k j hg h1 h2 hx => ?_⟩
  set δ := |d| + |θ' - θ|
  have δ0 : 0 ≤ δ := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have δx : δ ≤ δ * DD k θ := le_mul_of_one_le_right δ0 (O.DD_ge k θ)
  have x0 : 0 ≤ δ * DD k θ := δ0.trans δx
  have C0 : 0 ≤ C * (δ * DD k θ) := mul_nonneg (by linarith) x0
  obtain ⟨n1, n2, -⟩ := near (d := d) (θ := θ) (θ' := θ') (δx.trans hx)
  have n3 := norm_add_le (zz d θ' - zz 0 θ) ((zz d θ')⁻¹ - (zz 0 θ)⁻¹)
  have half {i : ℕ} (hi : i ≠ 0) {B : ℝ} (hB : 0 ≤ B)
      (hb : ‖tr (zz d θ') i - ((2 * X i θ : ℝ) : ℂ)‖ ≤ B) :
      ‖Fz i (zz d θ') - ((X i θ : ℝ) : ℂ)‖ ≤ B := by
    unfold Fz
    rw [if_neg hi, show tr (zz d θ') i / 2 - ((X i θ : ℝ) : ℂ) =
      (tr (zz d θ') i - ((2 * X i θ : ℝ) : ℂ)) / 2 by push_cast; ring, norm_div,
      Complex.norm_ofNat]
    linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [← Fz_real]
    unfold Fz
    rw [if_pos rfl, if_pos rfl, show 5 / 6 * (zz d θ' + (zz d θ')⁻¹) -
      5 / 6 * (zz 0 θ + (zz 0 θ)⁻¹) = ((5 / 6 : ℝ) : ℂ) * ((zz d θ' - zz 0 θ) +
        ((zz d θ')⁻¹ - (zz 0 θ)⁻¹)) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : j = 1 := by omega
    subst this
    rw [← Fz_real]
    unfold Fz
    rw [if_neg one_ne_zero, if_neg one_ne_zero, QWDouble.tr_one, QWDouble.tr_one,
      show 13 / 12 * (zz d θ' + (zz d θ')⁻¹) / 2 -
      13 / 12 * (zz 0 θ + (zz 0 θ)⁻¹) / 2 = ((13 / 24 : ℝ) : ℂ) * ((zz d θ' - zz 0 θ) +
        ((zz d θ')⁻¹ - (zz 0 θ)⁻¹)) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hjk : j = k ∨ j = k + 1 ∨ k = j + 1 := by omega
  rcases hjk with rfl | rfl | rfl
  · exact (half (by omega) C0 (h θ θ' d j hj hg hx).1).trans (by linarith)
  · exact (half (by omega) C0 (h θ θ' d k hk hg hx).2).trans (by linarith)
  · have m : δ * DD j θ ≤ δ * DD (j + 1) θ := mul_le_mul_of_nonneg_left (O.DD_succ j θ) δ0
    have m2 := mul_le_mul_of_nonneg_left m (show 0 ≤ C by linarith)
    exact (half (by omega) C0 (((h θ θ' d j hj (O.good_mono le_rfl (Nat.le_succ j) hg)
      (m.trans hx)).1).trans m2)).trans (by linarith)

theorem real (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ θ' : ℝ) (k : ℕ), GoodR R θ k →
    |θ' - θ| * DD k θ ≤ 1 → dist (pt k θ') (pt k θ) ≤ C * (|θ' - θ| * DD k θ) := by
  obtain ⟨C, c1, h⟩ := all R
  refine ⟨C, c1, fun θ θ' k hg hx => ?_⟩
  have e : (|(0 : ℝ)| + |θ' - θ|) * DD k θ = |θ' - θ| * DD k θ := by rw [abs_zero, zero_add]
  have t (j : ℕ) (h1 : j ≤ k + 1) (h2 : k ≤ j + 1) :
      dist (X j θ') (X j θ) ≤ C * (|θ' - θ| * DD k θ) := by
    have := h θ θ' 0 k j hg h1 h2 (by rw [e]; exact hx)
    rw [e, Fz_real, ← Complex.ofReal_sub, Complex.norm_real] at this
    exact this
  have z0 : 0 ≤ C * (|θ' - θ| * DD k θ) := dist_nonneg.trans (t k (by omega) (by omega))
  cases k with
  | zero =>
    refine max_le (t 1 (by omega) (by omega)) (max_le (t 0 (by omega) (by omega)) ?_)
    change dist (5 / 4 : ℝ) (5 / 4) ≤ _
    rw [dist_self]; exact z0
  | succ k =>
    exact max_le (t (k + 2) (by omega) (by omega))
      (max_le (t (k + 1) (by omega) (by omega)) (t k (by omega) (by omega)))

end A7
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2)
open Finset
namespace QX
namespace A7

/-- Cauchy's estimate for a real function with an entire extension. -/
lemma cau {f : ℝ → ℝ} {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hf : ∀ x : ℝ, F x = ((f x : ℝ) : ℂ))
    {θ D M : ℝ} (hD : 0 < D) (hb : ∀ ξ : ℂ, (2 * |ξ.im| + |ξ.re - θ|) * D ≤ 1 →
      ‖F ξ - ((f θ : ℝ) : ℂ)‖ ≤ M) (θ' : ℝ) (hx : |θ' - θ| * D ≤ 1 / 2) :
    |deriv f θ'| ≤ 6 * M * D ∧
      |f θ' - f θ - (θ' - θ) * deriv f θ| ≤ 72 * M * (|θ' - θ| * D) ^ 2 ∧
      |deriv f θ' - deriv f θ| ≤ 72 * M * (|θ' - θ| * D ^ 2) := by
  have hF' : Differentiable ℂ (deriv F) :=
    differentiableOn_univ.1 (hF.differentiableOn.deriv isOpen_univ)
  have d1 (x : ℝ) : HasDerivAt f (deriv F x).re x := by
    have h := (hF (x : ℂ)).hasDerivAt.real_of_complex
    have e : (fun y : ℝ => (F y).re) = f := funext fun y => by rw [hf, Complex.ofReal_re]
    rwa [e] at h
  have d2 (x : ℝ) : HasDerivAt (deriv f) (deriv (deriv F) x).re x := by
    have h := (hF' (x : ℂ)).hasDerivAt.real_of_complex
    have e : (fun y : ℝ => (deriv F y).re) = deriv f := funext fun y => (d1 y).deriv.symm
    rwa [e] at h
  have r0 : 0 < 1 / (6 * D) := by positivity
  have hG : Differentiable ℂ fun ξ => F ξ - ((f θ : ℝ) : ℂ) := hF.sub_const _
  have sph (x : ℝ) (h : |x - θ| * D ≤ 1 / 2) (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (x : ℂ) (1 / (6 * D))) :
      ‖F ξ - ((f θ : ℝ) : ℂ)‖ ≤ M := by
    refine hb ξ ?_
    rw [mem_sphere_iff_norm] at hξ
    have h1 := Complex.abs_im_le_norm (ξ - x)
    have h2 := Complex.abs_re_le_norm (ξ - x)
    rw [hξ] at h1 h2
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    have h3 := abs_sub_le ξ.re x θ
    have h4 : 1 / (6 * D) * D = 1 / 6 := by field_simp
    have h5 := mul_le_mul_of_nonneg_right h1 hD.le
    have h6 := mul_le_mul_of_nonneg_right h2 hD.le
    have h7 := mul_le_mul_of_nonneg_right h3 hD.le
    rw [h4] at h5 h6
    linarith
  have b1 (x : ℝ) (h : |x - θ| * D ≤ 1 / 2) : |deriv f x| ≤ 6 * M * D := by
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le r0 hG.diffContOnCl (sph x h)
    rw [deriv_sub_const] at this
    rw [(d1 x).deriv]
    refine (Complex.abs_re_le_norm _).trans (this.trans (le_of_eq ?_))
    field_simp
  have b2 (x : ℝ) (h : |x - θ| * D ≤ 1 / 2) : |(deriv (deriv F) x).re| ≤ 72 * M * D ^ 2 := by
    have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 r0 hG.diffContOnCl
      (sph x h)
    have e : deriv (fun ξ => F ξ - ((f θ : ℝ) : ℂ)) = deriv F :=
      funext fun ξ => deriv_sub_const _
    rw [iteratedDeriv_succ, iteratedDeriv_one, e] at this
    refine (Complex.abs_re_le_norm _).trans (this.trans (le_of_eq ?_))
    rw [Nat.factorial_two, Nat.cast_ofNat]
    field_simp
    ring
  have seg (t : ℝ) (ht : t ∈ Set.uIcc θ θ') : |t - θ| ≤ |θ' - θ| := Set.abs_sub_left_of_mem_uIcc ht
  have seg' (t : ℝ) (ht : t ∈ Set.uIcc θ θ') : |t - θ| * D ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (seg t ht) hD.le).trans hx
  have M0 : 0 ≤ 72 * M * D ^ 2 := (abs_nonneg _).trans (b2 θ' hx)
  have c3 (t : ℝ) (ht : t ∈ Set.uIcc θ θ') :
      |deriv f t - deriv f θ| ≤ 72 * M * D ^ 2 * |t - θ| := by
    have sub : Set.uIcc θ t ⊆ Set.uIcc θ θ' := Set.uIcc_subset_uIcc Set.left_mem_uIcc ht
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.uIcc θ t)
      (fun y _ => (d2 y).hasDerivWithinAt) (fun y hy => b2 y (seg' y (sub hy)))
      (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  refine ⟨b1 θ' hx, ?_, ?_⟩
  · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.uIcc θ θ')
      (f := fun y => f y - y * deriv f θ) (f' := fun y => deriv f y - deriv f θ)
      (C := 72 * M * D ^ 2 * |θ' - θ|)
      (fun y _ => by
        have a := (d1 y).sub ((hasDerivAt_id y).mul_const (deriv f θ))
        rw [one_mul, ← (d1 y).deriv] at a
        exact a.hasDerivWithinAt)
      (fun y hy => (c3 y hy).trans (mul_le_mul_of_nonneg_left (seg y hy) M0))
      (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    have e : f θ' - f θ - (θ' - θ) * deriv f θ =
        f θ' - θ' * deriv f θ - (f θ - θ * deriv f θ) := by ring
    rw [e]
    exact h.trans (le_of_eq (by ring))
  · exact (c3 θ' Set.right_mem_uIcc).trans (le_of_eq (by ring))

lemma Fz_diff (j : ℕ) : Differentiable ℂ fun ξ : ℂ => Fz j (Complex.exp (Complex.I * ξ)) := by
  have h : DifferentiableOn ℂ (Fz j) {0}ᶜ := by
    unfold Fz
    split_ifs
    · exact (differentiableOn_id.add differentiableOn_inv).const_mul _
    · exact (QWDouble.tr_diff j).div_const _
  have e : Differentiable ℂ fun ξ : ℂ => Complex.exp (Complex.I * ξ) :=
    Complex.differentiable_exp.comp (differentiable_id.const_mul _)
  exact differentiableOn_univ.1 (h.comp e.differentiableOn fun ξ _ => Complex.exp_ne_zero _)

lemma exp_zz (ξ : ℂ) : Complex.exp (Complex.I * ξ) = zz (2 * ξ.im) ξ.re := by
  unfold zz; congr 1
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.I_re, Complex.I_im]; ring
  · simp only [Complex.mul_im, Complex.I_re, Complex.I_im]; ring

/-- First and second derivatives, by Cauchy's estimate from `trace`. -/
theorem taylor (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ θ' : ℝ) (k : ℕ), GoodR R θ k →
    |θ' - θ| * DD k θ ≤ 1 / 2 → ‖dpt k θ'‖ ≤ C * DD k θ ∧
      ‖pt k θ' - pt k θ - (θ' - θ) • dpt k θ‖ ≤ C * (|θ' - θ| * DD k θ) ^ 2 ∧
      ‖dpt k θ' - dpt k θ‖ ≤ C * (|θ' - θ| * DD k θ ^ 2) := by
  obtain ⟨C, c1, h⟩ := all R
  refine ⟨72 * C, by linarith, fun θ θ' k hg hx => ?_⟩
  have D0 := O.DD_pos k θ
  have t (j : ℕ) (h1 : j ≤ k + 1) (h2 : k ≤ j + 1) : |deriv (X j) θ'| ≤ 72 * C * DD k θ ∧
      |X j θ' - X j θ - (θ' - θ) * deriv (X j) θ| ≤ 72 * C * (|θ' - θ| * DD k θ) ^ 2 ∧
      |deriv (X j) θ' - deriv (X j) θ| ≤ 72 * C * (|θ' - θ| * DD k θ ^ 2) := by
    have c := cau (f := X j) (M := C) (θ := θ) (Fz_diff j) (fun x => by
        rw [exp_zz, Complex.ofReal_im, Complex.ofReal_re, mul_zero, Fz_real]) D0
      (fun ξ hξ => by
        have e : |2 * ξ.im| = 2 * |ξ.im| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have a := h θ ξ.re (2 * ξ.im) k j hg h1 h2 (by rw [e]; exact hξ)
        rw [e] at a
        rw [exp_zz]
        exact a.trans (mul_le_of_le_one_right (by linarith) hξ)) θ' hx
    refine ⟨c.1.trans ?_, c.2.1, c.2.2⟩
    have := mul_nonneg (show 0 ≤ C by linarith) D0.le
    linarith
  have n3 {v : V3} {B : ℝ} (a : |v.1| ≤ B) (b : |v.2.1| ≤ B) (c : |v.2.2| ≤ B) : ‖v‖ ≤ B :=
    max_le a (max_le b c)
  cases k with
  | zero =>
    obtain ⟨a1, a2, a3⟩ := t 1 (by omega) (by omega)
    obtain ⟨b1, b2, b3⟩ := t 0 (by omega) (by omega)
    refine ⟨n3 a1 b1 ?_, n3 a2 b2 ?_, n3 a3 b3 ?_⟩
    · change |(0 : ℝ)| ≤ _
      rw [abs_zero]; exact (abs_nonneg _).trans a1
    · change |(5 / 4 : ℝ) - 5 / 4 - (θ' - θ) * 0| ≤ _
      rw [sub_self, mul_zero, sub_zero, abs_zero]; exact (abs_nonneg _).trans a2
    · change |(0 : ℝ) - 0| ≤ _
      rw [sub_zero, abs_zero]; exact (abs_nonneg _).trans a3
  | succ k =>
    obtain ⟨a1, a2, a3⟩ := t (k + 2) (by omega) (by omega)
    obtain ⟨b1, b2, b3⟩ := t (k + 1) (by omega) (by omega)
    obtain ⟨e1, e2, e3⟩ := t k (by omega) (by omega)
    exact ⟨n3 a1 b1 e1, n3 a2 b2 e2, n3 a3 b3 e3⟩

end A7
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (N2)
open Finset
noncomputable section
namespace QX
namespace A8

/-- a general Hermitian form in two complex variables -/
def hf (a d u v : ℝ) (x y : ℂ) : ℝ :=
  a * (x.re ^ 2 + x.im ^ 2) + d * (y.re ^ 2 + y.im ^ 2) +
    2 * (u * (x.re * y.re + x.im * y.im) + v * (x.re * y.im - x.im * y.re))

lemma hf_psd {a d u v : ℝ} (h : ∀ x y, 0 ≤ hf a d u v x y) :
    0 ≤ a ∧ 0 ≤ d ∧ u ^ 2 + v ^ 2 ≤ a * d := by
  have ha : 0 ≤ a := by
    have := h ⟨1, 0⟩ ⟨0, 0⟩
    simp only [hf] at this; linarith
  have hd : 0 ≤ d := by
    have := h ⟨0, 0⟩ ⟨1, 0⟩
    simp only [hf] at this; linarith
  refine ⟨ha, hd, ?_⟩
  rcases ha.eq_or_lt with h0 | h0
  · by_contra hc
    rw [not_le, ← h0, zero_mul] at hc
    have := h ⟨-u * ((d + 1) / (2 * (u ^ 2 + v ^ 2))), v * ((d + 1) / (2 * (u ^ 2 + v ^ 2)))⟩ ⟨1, 0⟩
    simp only [hf, ← h0] at this
    have e : (u ^ 2 + v ^ 2) * ((d + 1) / (2 * (u ^ 2 + v ^ 2))) = (d + 1) / 2 := by
      field_simp
    nlinarith
  · have := h ⟨-u, v⟩ ⟨a, 0⟩
    simp only [hf] at this
    have k : 0 ≤ a * (a * d - (u ^ 2 + v ^ 2)) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right k h0]

lemma det_mono {a d u v a' d' u' v' : ℝ} (h : ∀ x y, 0 ≤ hf a d u v x y)
    (h' : ∀ x y, hf a d u v x y ≤ hf a' d' u' v' x y) :
    a * d - u ^ 2 - v ^ 2 ≤ a' * d' - u' ^ 2 - v' ^ 2 := by
  obtain ⟨ha, hd, h1⟩ := hf_psd h
  obtain ⟨hα, hδ, h2⟩ := hf_psd (a := a' - a) (d := d' - d) (u := u' - u) (v := v' - v) (by
    intro x y
    have := h' x y
    simp only [hf] at this ⊢
    linarith)
  have c1 : (u * (u' - u) + v * (v' - v)) ^ 2 ≤
      (u ^ 2 + v ^ 2) * ((u' - u) ^ 2 + (v' - v) ^ 2) := by
    nlinarith [sq_nonneg (u * (v' - v) - v * (u' - u))]
  have c2 : (u ^ 2 + v ^ 2) * ((u' - u) ^ 2 + (v' - v) ^ 2) ≤ (a * d) * ((a' - a) * (d' - d)) :=
    mul_le_mul h1 h2 (by positivity) (mul_nonneg ha hd)
  have c3 : (2 * (u * (u' - u) + v * (v' - v))) ^ 2 ≤ (a * (d' - d) + (a' - a) * d) ^ 2 := by
    nlinarith [sq_nonneg (a * (d' - d) - (a' - a) * d)]
  have c4 := (abs_le_of_sq_le_sq' c3
    (add_nonneg (mul_nonneg ha hδ) (mul_nonneg hα hd))).2
  nlinarith

/-- A form pulled back by a matrix of determinant one. -/
lemma pull (S : QForm) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g.det = 1) : ∃ a d u v : ℝ,
    (∀ w : Fin 2 → ℂ, qf S (g.mulVec w) = hf a d u v (w 0) (w 1)) ∧
      a * d - u ^ 2 - v ^ 2 = mix S S := by
  obtain ⟨p, q, r⟩ := S
  rw [Matrix.det_fin_two] at hg
  have h1 := congrArg Complex.re hg
  have h2 := congrArg Complex.im hg
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im] at h1 h2
  generalize hx0 : (g 0 0).re = x0 at h1 h2
  generalize hx0' : (g 0 0).im = x0' at h1 h2
  generalize hx1 : (g 1 0).re = x1 at h1 h2
  generalize hx1' : (g 1 0).im = x1' at h1 h2
  generalize hy0 : (g 0 1).re = y0 at h1 h2
  generalize hy0' : (g 0 1).im = y0' at h1 h2
  generalize hy1 : (g 1 1).re = y1 at h1 h2
  generalize hy1' : (g 1 1).im = y1' at h1 h2
  refine ⟨p * (x0 ^ 2 + x0' ^ 2 + x1 ^ 2 + x1' ^ 2) + 2 * q * (x0 * x1 + x0' * x1')
      - 2 * r * (x0 * x1' - x0' * x1),
    p * (y0 ^ 2 + y0' ^ 2 + y1 ^ 2 + y1' ^ 2) + 2 * q * (y0 * y1 + y0' * y1')
      - 2 * r * (y0 * y1' - y0' * y1),
    p * (x0 * y0 + x0' * y0' + x1 * y1 + x1' * y1') +
      q * (x0 * y1 + x0' * y1' + x1 * y0 + x1' * y0') -
      r * (x0 * y1' - x0' * y1 - x1 * y0' + x1' * y0),
    -(p * (x0 * y0' - x0' * y0 + x1 * y1' - x1' * y1) +
      q * (x0 * y1' - x0' * y1 + x1 * y0' - x1' * y0)) -
      r * (x0 * y1 + x0' * y1' - x1 * y0 - x1' * y0'), ?_, ?_⟩
  · intro w
    simp only [qf, mix, vec, hf, QWUpper.nsq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, hx0, hx0', hx1, hx1', hy0,
      hy0', hy1, hy1']
    ring
  · simp only [mix]
    have h3 : (x0 * y1 - x0' * y1' - (y0 * x1 - y0' * x1')) ^ 2 +
        (x0 * y1' + x0' * y1 - (y0 * x1' + y0' * x1)) ^ 2 = 1 := by rw [h1, h2]; norm_num
    linear_combination (p * p - q * q - r * r) * h3

/-- the form of a real symmetric matrix at a complex vector -/
def rf (R : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℂ) : ℝ :=
  hf (R 0 0) (R 1 1) (R 0 1) 0 (w 0) (w 1)

lemma rf_step (R R' A : Matrix (Fin 2) (Fin 2) ℝ) (h : R' 0 1 = R' 1 0) (w : Fin 2 → ℂ) :
    rf (R + A.transpose * R' * A) w = rf R w + rf R' ((A.map Complex.ofReal).mulVec w) := by
  simp only [rf, hf, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h]
  ring

lemma sym_step (R R' A : Matrix (Fin 2) (Fin 2) ℝ) (h0 : R 0 1 = R 1 0) (h : R' 0 1 = R' 1 0) :
    (R + A.transpose * R' * A) 0 1 = (R + A.transpose * R' * A) 1 0 := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, h0, h]
  ring

lemma RR_sym (A B : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    (RR A B n).1 0 1 = (RR A B n).1 1 0 ∧ (RR A B n).2.1 0 1 = (RR A B n).2.1 1 0 := by
  induction n with
  | zero => simp [RR]
  | succ n ih => exact ⟨sym_step _ _ _ ih.1 ih.2, ih.1⟩

lemma hf_one (x y : ℂ) : 0 ≤ hf 1 1 0 0 x y := by
  simp only [hf]
  nlinarith [sq_nonneg x.re, sq_nonneg x.im, sq_nonneg y.re, sq_nonneg y.im]

lemma rf_one (w : Fin 2 → ℂ) : rf 1 w = hf 1 1 0 0 (w 0) (w 1) := by
  simp [rf]

lemma RR_ge (A B : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    (∀ w, hf 1 1 0 0 (w 0) (w 1) ≤ rf (RR A B n).1 w) ∧
      ∀ w, hf 1 1 0 0 (w 0) (w 1) ≤ rf (RR A B n).2.1 w := by
  induction n with
  | zero => exact ⟨fun w => (rf_one w).ge, fun w => (rf_one w).ge⟩
  | succ n ih =>
    refine ⟨fun w => ?_, ih.1⟩
    have e := rf_step (RR A B n).1 (RR A B n).2.1 (RR A B n).2.2.1 (RR_sym A B n).2 w
    have e' : rf (RR A B (n + 1)).1 w = rf (RR A B n).1 w +
      rf (RR A B n).2.1 (((RR A B n).2.2.1.map Complex.ofReal).mulVec w) := e
    rw [e']
    linarith [ih.1 w, ih.2 (((RR A B n).2.2.1.map Complex.ofReal).mulVec w), hf_one
      ((((RR A B n).2.2.1.map Complex.ofReal).mulVec w) 0)
      ((((RR A B n).2.2.1.map Complex.ofReal).mulVec w) 1)]

lemma RR_det (A B : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    (RR A B n).1.det = (RR A B n).1 0 0 * (RR A B n).1 1 1 - (RR A B n).1 0 1 ^ 2 - 0 ^ 2 := by
  rw [Matrix.det_fin_two, ← (RR_sym A B n).1]; ring

lemma RR_det_ge (A B : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) : 1 ≤ (RR A B n).1.det := by
  have := det_mono hf_one (a' := (RR A B n).1 0 0) (d' := (RR A B n).1 1 1)
    (u' := (RR A B n).1 0 1) (v' := 0) (fun x y => (RR_ge A B n).1 ![x, y])
  rw [RR_det]; linarith

lemma RR_cont (n : ℕ) : Continuous
    fun q : V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ => RR q.2.1 q.2.2 n := by
  induction n with
  | zero => simp only [RR]; fun_prop
  | succ n ih =>
    have h1 := ih.fst
    have h2 := ih.snd.fst
    have h3 := ih.snd.snd.fst
    have h4 := ih.snd.snd.snd
    exact (h1.add ((h3.matrix_transpose.matrix_mul h2).matrix_mul h3)).prodMk
      (h1.prodMk ((h4.matrix_mul h3).prodMk h3))

lemma RR_conj (S A B : Matrix (Fin 2) (Fin 2) ℝ) (hS : S * S = 1) (hT : S.transpose = S) (n : ℕ) :
    RR (S * A * S) (S * B * S) n = (S * (RR A B n).1 * S, S * (RR A B n).2.1 * S,
      S * (RR A B n).2.2.1 * S, S * (RR A B n).2.2.2 * S) := by
  have key : ∀ M N : Matrix (Fin 2) (Fin 2) ℝ, S * M * S * (S * N * S) = S * (M * N) * S := by
    intro M N
    calc S * M * S * (S * N * S) = S * M * (S * S) * N * S := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have tr : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (S * M * S).transpose = S * M.transpose * S := by
    intro M
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hT, Matrix.mul_assoc]
  induction n with
  | zero => simp only [RR, Matrix.mul_one, hS]
  | succ n ih =>
    simp only [RR, ih, tr, key, Matrix.mul_add, Matrix.add_mul]

lemma RR_det_unique {p : V3} {A B A' B' : Matrix (Fin 2) (Fin 2) ℝ} (h : NP 4 true p A B)
    (h' : NP 4 true p A' B') (n : ℕ) : (RR A' B' n).1.det = (RR A B n).1.det := by
  rcases A5.np_unique 4 true p A B A' B' h h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · have hS : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hT : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).transpose = !![1, 0; 0, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [RR_conj _ _ _ hS hT]
    simp only [Matrix.det_mul]
    have hd : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
      rw [Matrix.det_fin_two_of]; norm_num
    rw [hd]; ring

/-- The determinant of a block is a continuous function on the box, uniformly. -/
theorem block_cont (n : ℕ) (e : ℝ) (he : 0 < e) : ∃ r : ℝ, 0 < r ∧ ∀ (p q : V3)
    (A B A' B' : Matrix (Fin 2) (Fin 2) ℝ), NP 4 true p A B → NP 4 true q A' B' → dist p q ≤ r →
    |Real.log (RR A B n).1.det - Real.log (RR A' B' n).1.det| ≤ e := by
  have hU : Continuous fun q : V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ =>
      Real.log (RR q.2.1 q.2.2 n).1.det :=
    (RR_cont n).fst.matrix_det.log fun q => by
      have := RR_det_ge q.2.1 q.2.2 n
      exact (by linarith : (0 : ℝ) < _).ne'
  set U := fun q : V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ =>
      Real.log (RR q.2.1 q.2.2 n).1.det with hUd
  have hK := A5.np_compact 4 true
  set K := {q : V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ |
      NP 4 true q.1 q.2.1 q.2.2} with hKd
  have hh : Continuous fun z : (V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) ×
      (V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) => |U z.1 - U z.2| :=
    ((hU.comp continuous_fst).sub (hU.comp continuous_snd)).abs
  have hc := (hK.prod hK).inter_right (isClosed_le continuous_const hh : IsClosed {z | e ≤ _})
  have hd : Continuous fun z : (V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) ×
      (V3 × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) => dist z.1.1 z.2.1 :=
    (continuous_fst.comp continuous_fst).dist (continuous_fst.comp continuous_snd)
  rcases (K ×ˢ K ∩ {z | e ≤ |U z.1 - U z.2|}).eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun p q A B A' B' h h' _ => ?_⟩
    by_contra hn
    have : ((p, A, B), (q, A', B')) ∈ K ×ˢ K ∩ {z | e ≤ |U z.1 - U z.2|} :=
      ⟨⟨h, h'⟩, (not_le.1 hn).le⟩
    rw [h0] at this; exact this
  · obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn h0 hd.continuousOn
    have hpos : 0 < dist z.1.1 z.2.1 := by
      refine dist_pos.2 fun heq => ?_
      have h1 : NP 4 true z.1.1 z.1.2.1 z.1.2.2 := hz.1.1
      have h2 : NP 4 true z.2.1 z.2.2.1 z.2.2.2 := hz.1.2
      rw [heq] at h1
      have h3 := RR_det_unique h1 h2 n
      have h4 : e ≤ |U z.1 - U z.2| := hz.2
      simp only [hUd, h3, sub_self, abs_zero] at h4
      linarith
    refine ⟨dist z.1.1 z.2.1 / 2, half_pos hpos, fun p q A B A' B' h h' hpq => ?_⟩
    by_contra hn
    have := hm (show ((p, A, B), (q, A', B')) ∈ K ×ˢ K ∩ {z | e ≤ |U z.1 - U z.2|} from
      ⟨⟨h, h'⟩, (not_le.1 hn).le⟩)
    have h5 : dist z.1.1 z.2.1 ≤ dist p q := this
    linarith

end A8
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (N2)
open Finset
noncomputable section
namespace QX
namespace A8

lemma qf_nonneg (k : ℕ) (θ : ℝ) (v : Fin 2 → ℂ) : 0 ≤ qf (QQ k θ) v := by
  have h := (QWUpper.SS_pos (Real.cos_sq_add_sin_sq θ) k).1
  have h1 : 0 ≤ (vec (v 0) (v 1)).p := by
    show 0 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2
    positivity
  have h2 : 0 ≤ mix (vec (v 0) (v 1)) (vec (v 0) (v 1)) := by
    rw [QWUpper.vec_mix]; positivity
  exact (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
    (QWUpper.mix_ge' h.1.le h.2.le h1 h2)

lemma qf_mono (k : ℕ) (θ : ℝ) (v : Fin 2 → ℂ) : qf (QQ k θ) v ≤ qf (QQ (k + 1) θ) v := by
  cases k with
  | zero => exact le_of_eq rfl
  | succ k =>
    have := A5.qf_succ k θ v
    have h2 := qf_nonneg k θ ((Mk (k + 1) θ).mulVec v)
    show _ ≤ qf (QQ (k + 2) θ) v
    linarith

lemma Mk_succ' (k : ℕ) (θ : ℝ) : Mk (k + 2) θ = Mk k θ * Mk (k + 1) θ := by
  have : ∀ M N : Mob, mat (M.mul N) = mat M * mat N := by
    intro M N
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [mat, Mob.mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring
  unfold Mk; rw [← this]; rfl

lemma N2_hf (w : Fin 2 → ℂ) : N2 w = hf 1 1 0 0 (w 0) (w 1) := by
  simp only [N2, hf, QWUpper.nsq]; ring

lemma lb_lb (i : ℕ) : lb (lb true i) i = true := by
  unfold lb; cases i.bodd <;> rfl

/-- The forms of the walk and of the block stay comparable for ever. -/
lemma block_forms {θ m M : ℝ} {k : ℕ} {g : Matrix (Fin 2) (Fin 2) ℂ}
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Mk (k + 1) θ * g = g * A.map Complex.ofReal) (hB : Mk k θ * g = g * B.map Complex.ofReal)
    (h1 : ∀ w, m * N2 w ≤ qf (QQ k θ) (g.mulVec w))
    (h2 : ∀ w, qf (QQ (k + 1) θ) (g.mulVec w) ≤ M * N2 w) (n : ℕ) :
    (Mk (k + n + 1) θ * g = g * (RR A B n).2.2.1.map Complex.ofReal ∧
      Mk (k + n) θ * g = g * (RR A B n).2.2.2.map Complex.ofReal) ∧
    (∀ w, m * rf (RR A B n).1 w ≤ qf (QQ (k + n + 1) θ) (g.mulVec w) ∧
      qf (QQ (k + n + 1) θ) (g.mulVec w) ≤ M * rf (RR A B n).1 w) ∧
    ∀ w, m * rf (RR A B n).2.1 w ≤ qf (QQ (k + n) θ) (g.mulVec w) ∧
      qf (QQ (k + n) θ) (g.mulVec w) ≤ M * rf (RR A B n).2.1 w := by
  induction n with
  | zero =>
    refine ⟨⟨hA, hB⟩, fun w => ?_, fun w => ?_⟩
    · show m * rf 1 w ≤ qf (QQ (k + 1) θ) (g.mulVec w) ∧
        qf (QQ (k + 1) θ) (g.mulVec w) ≤ M * rf 1 w
      rw [rf_one, ← N2_hf]
      exact ⟨(h1 w).trans (qf_mono _ _ _), h2 w⟩
    · show m * rf 1 w ≤ qf (QQ k θ) (g.mulVec w) ∧ qf (QQ k θ) (g.mulVec w) ≤ M * rf 1 w
      rw [rf_one, ← N2_hf]
      exact ⟨h1 w, (qf_mono _ _ _).trans (h2 w)⟩
  | succ n ih =>
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := ih
    refine ⟨⟨?_, a1⟩, fun w => ?_, b1⟩
    · show Mk (k + n + 2) θ * g = g * ((RR A B n).2.2.2 * (RR A B n).2.2.1).map Complex.ofReal
      have e : ((RR A B n).2.2.2 * (RR A B n).2.2.1).map Complex.ofReal =
          (RR A B n).2.2.2.map Complex.ofReal * (RR A B n).2.2.1.map Complex.ofReal :=
        Matrix.map_mul (f := Complex.ofRealHom)
      rw [e, Mk_succ', Matrix.mul_assoc, a1, ← Matrix.mul_assoc, a2, Matrix.mul_assoc]
    · have e : rf (RR A B (n + 1)).1 w = rf (RR A B n).1 w +
          rf (RR A B n).2.1 (((RR A B n).2.2.1.map Complex.ofReal).mulVec w) :=
        rf_step _ _ _ (RR_sym A B n).2 w
      have q : qf (QQ (k + (n + 1) + 1) θ) (g.mulVec w) = qf (QQ (k + n + 1) θ) (g.mulVec w) +
          qf (QQ (k + n) θ)
            (g.mulVec (((RR A B n).2.2.1.map Complex.ofReal).mulVec w)) := by
        rw [Matrix.mulVec_mulVec, ← a1, ← Matrix.mulVec_mulVec]
        exact A5.qf_succ (k + n) θ _
      rw [e, q]
      have c1 := b1 w
      have c2 := b2 (((RR A B n).2.2.1.map Complex.ofReal).mulVec w)
      constructor <;> nlinarith [c1.1, c1.2, c2.1, c2.2]

lemma hf_smul (m a d u v : ℝ) (x y : ℂ) :
    hf (m * a) (m * d) (m * u) (m * v) x y = m * hf a d u v x y := by
  simp only [hf]; ring

/-- Comparison of the forms gives comparison of the determinants. -/
lemma forms_det {S : QForm} {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : g.det = 1)
    (hS : ∀ v, 0 ≤ qf S v) {R : Matrix (Fin 2) (Fin 2) ℝ} {m M : ℝ} (hm : 0 < m)
    (hR : ∀ w, 0 ≤ rf R w) (h : ∀ w, m * rf R w ≤ qf S (g.mulVec w) ∧
      qf S (g.mulVec w) ≤ M * rf R w) :
    m ^ 2 * (R 0 0 * R 1 1 - R 0 1 ^ 2 - 0 ^ 2) ≤ mix S S ∧
      mix S S ≤ M ^ 2 * (R 0 0 * R 1 1 - R 0 1 ^ 2 - 0 ^ 2) := by
  obtain ⟨a, d, u, v, h1, h2⟩ := pull S g hg
  rw [← h2]
  constructor
  · have := det_mono (a := m * R 0 0) (d := m * R 1 1) (u := m * R 0 1) (v := m * 0)
      (a' := a) (d' := d) (u' := u) (v' := v) (fun x y => by
        rw [hf_smul]; exact mul_nonneg hm.le (hR ![x, y])) (fun x y => by
        rw [hf_smul]
        have k := (h ![x, y]).1
        rw [h1] at k
        exact k)
    linarith
  · have := det_mono (a := a) (d := d) (u := u) (v := v)
      (a' := M * R 0 0) (d' := M * R 1 1) (u' := M * R 0 1) (v' := M * 0) (fun x y => by
        have k := hS (g.mulVec ![x, y])
        rw [h1] at k
        exact k) (fun x y => by
        rw [hf_smul]
        have k := (h ![x, y]).2
        rw [h1] at k
        exact k)
    linarith

/-- The growth of `D` over a block is given by the block, up to one constant. -/
theorem block_D : ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ : ℝ) (t : ℕ), 1 ≤ t → Good θ t →
    ∃ A B, NP 4 true (pt t θ) A B ∧ ∀ n,
      |Real.log (DD (t + n) θ / DD t θ) - 1 / 2 * Real.log (RR A B n).1.det| ≤ C := by
  obtain ⟨C₀, _, hred⟩ := A3.exists_red
  obtain ⟨C, hC, hiso⟩ := A5.iso 4 C₀
  have C0 : 0 < C := by linarith
  refine ⟨Real.log C, Real.log_nonneg hC, fun θ t ht hG => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  obtain ⟨E, b, c, hE, hE1, hE2, _⟩ := hred θ hG.1 (lb true (k + 1))
  obtain ⟨lo, up, _, _⟩ := hiso _ θ E b c k _ hG hE hE1 hE2 rfl
  obtain ⟨hdet, A, B, hNP, hA, hB⟩ := A5.pair hE k (hG.2 (k + 1) le_rfl) _ rfl
  rw [lb_lb] at hNP
  refine ⟨A, B, hNP, fun n => ?_⟩
  generalize E * !![((Real.sqrt (len b k) : ℝ) : ℂ), 0; 0, (((Real.sqrt (len b k))⁻¹ : ℝ) : ℂ)] = g
    at lo up hdet hA hB
  have hD := O.DD_pos (k + 1) θ
  have hDn := O.DD_pos (k + 1 + n) θ
  have low : ∀ w, DD (k + 1) θ / C * N2 w ≤ qf (QQ k θ) (g.mulVec w) := by
    intro w
    have h1 : qf (QQ (k - 1) θ) (g.mulVec w) ≤ qf (QQ k θ) (g.mulVec w) := by
      cases k with
      | zero => exact le_rfl
      | succ k => exact qf_mono k θ _
    rw [div_mul_eq_mul_div, div_le_iff₀ C0]
    nlinarith [lo w]
  have upp : ∀ w, qf (QQ (k + 1) θ) (g.mulVec w) ≤ C * DD (k + 1) θ * N2 w :=
    fun w => (qf_mono _ _ _).trans (up w)
  have F1 := (block_forms hA hB low upp n).2.1
  have hR : ∀ w, 0 ≤ rf (RR A B n).1 w := fun w => (hf_one _ _).trans ((RR_ge A B n).1 w)
  obtain ⟨d1, d2⟩ := forms_det hdet (qf_nonneg (k + n + 1) θ) (div_pos hD C0) hR F1
  have hsq : mix (QQ (k + n + 1) θ) (QQ (k + n + 1) θ) = DD (k + 1 + n) θ ^ 2 := by
    rw [show k + 1 + n = k + n + 1 by ring]
    exact (QWUpper.D_sq (QWUpper.SS_pos (Real.cos_sq_add_sin_sq θ) (k + n + 1)).1).symm
  rw [← RR_det, hsq] at d1 d2
  have hr : 0 < (RR A B n).1.det := by linarith [RR_det_ge A B n]
  generalize (RR A B n).1.det = ρ at d1 d2 hr
  have l1 := Real.log_le_log (by positivity) d1
  have l2 := Real.log_le_log (by positivity) d2
  rw [Real.log_mul (by positivity) hr.ne', Real.log_pow, Real.log_pow,
    Real.log_div hD.ne' C0.ne'] at l1
  rw [Real.log_mul (by positivity) hr.ne', Real.log_pow, Real.log_pow,
    Real.log_mul C0.ne' hD.ne'] at l2
  rw [Real.log_div hDn.ne' hD.ne', abs_le]
  push_cast at l1 l2
  constructor <;> linarith

lemma log_DD_step {C : ℝ} (hC : 1 ≤ C) (h : ∀ (θ : ℝ) (k : ℕ), GoodR 4 θ k →
    DD (k + 1) θ ≤ C * DD k θ ∧ TQ (k + 1) θ ≤ C * TQ k θ) (θ : ℝ) (t j : ℕ)
    (hG : Good θ (t + j)) :
    0 ≤ Real.log (DD (t + j) θ) - Real.log (DD t θ) ∧
      Real.log (DD (t + j) θ) - Real.log (DD t θ) ≤ j * Real.log C := by
  refine ⟨sub_nonneg.2 (Real.log_le_log (O.DD_pos t θ) (O.DD_mono (Nat.le_add_right t j) θ)), ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    have hG' : Good θ (t + j) := O.good_mono le_rfl (by omega) hG
    have h1 := ih hG'
    have h2 := Real.log_le_log (O.DD_pos _ θ) (h θ (t + j) hG').1
    rw [Real.log_mul (by linarith) (O.DD_pos _ θ).ne'] at h2
    push_cast
    rw [← add_assoc]
    linarith

theorem D_compare (κ : ℝ) (hκ : 0 < κ) : ∃ e C : ℝ, 0 < e ∧ 0 ≤ C ∧ ∀ (θ θ' : ℝ) (t t' j : ℕ),
    1 ≤ t → 1 ≤ t' → Good θ (t + j) → Good θ' (t' + j) →
    (∀ i ≤ j, dist (pt (t + i) θ) (pt (t' + i) θ') ≤ e) →
    |Real.log (DD (t + j) θ / DD t θ) - Real.log (DD (t' + j) θ' / DD t' θ')| ≤ κ * j + C := by
  obtain ⟨C₁, hC₁, hb⟩ := block_D
  obtain ⟨C₂, hC₂, hs⟩ := A5.D_step 4
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * C₁ + 1) / κ)
  rw [div_lt_iff₀ hκ] at hn
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hn; linarith
    · exact h
  obtain ⟨r, hr, hc⟩ := block_cont n 1 one_pos
  have L0 := Real.log_nonneg hC₂
  refine ⟨r, n * Real.log C₂, hr, by positivity, ?_⟩
  intro θ θ' t t' j ht ht' hG hG' hd
  rw [Real.log_div (O.DD_pos _ _).ne' (O.DD_pos _ _).ne',
    Real.log_div (O.DD_pos _ _).ne' (O.DD_pos _ _).ne']
  induction j using Nat.strong_induction_on generalizing t t' with
  | _ j ih =>
    rcases lt_or_ge j n with hj | hj
    · have a := log_DD_step hC₂ hs θ t j hG
      have b := log_DD_step hC₂ hs θ' t' j hG'
      have hjn : (j : ℝ) * Real.log C₂ ≤ n * Real.log C₂ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) L0
      have : 0 ≤ κ * j := by positivity
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      have step := ih i (by omega) (t + n) (t' + n) (by omega) (by omega)
        (by rwa [add_assoc]) (by rwa [add_assoc]) (fun a ha => by
          rw [add_assoc, add_assoc]; exact hd (n + a) (by omega))
      obtain ⟨A, B, h1, h2⟩ := hb θ t ht (O.good_mono le_rfl (by omega) hG)
      obtain ⟨A', B', h1', h2'⟩ := hb θ' t' ht' (O.good_mono le_rfl (by omega) hG')
      have h3 := hc _ _ _ _ _ _ h1 h1' (hd 0 (Nat.zero_le _))
      have h4 := h2 n
      have h5 := h2' n
      rw [Real.log_div (O.DD_pos _ _).ne' (O.DD_pos _ _).ne'] at h4 h5
      rw [← add_assoc, ← add_assoc]
      push_cast
      rw [abs_le] at step h3 h4 h5 ⊢
      constructor <;> linarith [step.1, step.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

theorem pf_compare (κ : ℝ) (hκ : 0 < κ) : ∃ e : ℝ, 0 < e ∧ ∀ (b : Bool) (θ θ' : ℝ) (t t' j : ℕ),
    Good θ (t + j) → Good θ' (t' + j) →
    (∀ i ≤ j, dist (pt (t + i) θ) (pt (t' + i) θ') ≤ e) →
    pf b t j θ ≤ Real.exp (κ * j) * pf b t' j θ' := by
  obtain ⟨C, r, hC, hr, h⟩ := A4.ff_lip
  have C0 : 0 < C := by linarith
  refine ⟨min r (κ / C), lt_min hr (div_pos hκ C0), fun b θ θ' t t' j hG hG' hd => ?_⟩
  have e : Real.exp (κ * j) = ∏ _i ∈ range j, Real.exp κ := by
    rw [prod_const, card_range, ← Real.exp_nat_mul, mul_comm]
  unfold pf
  rw [e, ← prod_mul_distrib]
  have hp : ∀ (θ : ℝ) (i : ℕ) (b : Bool), 1 / 10 ≤ Real.sin θ ^ 2 → 0 < ff b (pt i θ) := by
    intro θ i b hs
    refine A4.ff_pos _ _ ?_
    rw [O.Gi_pt]; unfold Iv; linarith
  refine prod_le_prod (fun i _ => (hp _ _ _ hG.1).le) fun i hi => ?_
  have hi' := (mem_range.1 hi).le
  have hdi := hd i hi'
  have h1 := (h (lb b i) (pt (t + i) θ) (pt (t' + i) θ') (hG.2 _ (by omega))
    (hdi.trans (min_le_left _ _))).2
  have h2 : C * dist (pt (t + i) θ) (pt (t' + i) θ') ≤ κ := by
    have := mul_le_mul_of_nonneg_left (hdi.trans (min_le_right _ _)) C0.le
    rwa [mul_div_cancel₀ _ C0.ne'] at this
  have p1 := hp θ (t + i) (lb b i) hG.1
  have p2 := hp θ' (t' + i) (lb b i) hG'.1
  rw [← Real.log_le_log_iff p1 (by positivity), Real.log_mul (Real.exp_pos _).ne' p2.ne',
    Real.log_exp]
  linarith [(abs_le.1 (h1.trans h2)).2]

/-- Comparison of the weights of two close pieces; from `D_compare` and `pf_compare`. -/
theorem lw_compare (β κ : ℝ) (hβ : 0 ≤ β) (hκ : 0 < κ) : ∃ e C : ℝ, 0 < e ∧ 1 ≤ C ∧
    ∀ (b : Bool) (θ θ' : ℝ) (t t' j : ℕ), 1 ≤ t → 1 ≤ t' → Good θ (t + j) → Good θ' (t' + j) →
    (∀ i ≤ j, dist (pt (t + i) θ) (pt (t' + i) θ') ≤ e) →
    lw β b j θ t ≤ C * Real.exp ((1 + β) * κ * j) * lw β b j θ' t' := by
  obtain ⟨e₁, C, he₁, hC, h1⟩ := D_compare κ hκ
  obtain ⟨e₂, he₂, h2⟩ := pf_compare κ hκ
  refine ⟨min e₁ e₂, Real.exp (β * C), lt_min he₁ he₂, Real.one_le_exp (by positivity), ?_⟩
  intro b θ θ' t t' j ht ht' hG hG' hd
  have k1 := h1 θ θ' t t' j ht ht' hG hG' fun i hi => (hd i hi).trans (min_le_left _ _)
  have k2 := h2 b θ θ' t t' j hG hG' fun i hi => (hd i hi).trans (min_le_right _ _)
  have q1 : 0 < DD (t + j) θ / DD t θ := div_pos (O.DD_pos _ _) (O.DD_pos _ _)
  have q2 : 0 < DD (t' + j) θ' / DD t' θ' := div_pos (O.DD_pos _ _) (O.DD_pos _ _)
  have k3 : (DD (t + j) θ / DD t θ) ^ (-β) ≤
      Real.exp (β * (κ * j + C)) * (DD (t' + j) θ' / DD t' θ') ^ (-β) := by
    rw [Real.rpow_def_of_pos q1, Real.rpow_def_of_pos q2, ← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left (abs_le.1 k1).1 hβ
    nlinarith
  have hpf : 0 ≤ pf b t' j θ' := by
    refine (A4.pf_pos b t' j θ' ?_).le
    have := hG'.1
    unfold Iv; linarith
  unfold lw
  have g0 : 0 ≤ Real.goldenRatio ^ (2 * j) := pow_nonneg Real.goldenRatio_pos.le _
  calc Real.goldenRatio ^ (2 * j) * pf b t j θ * (DD (t + j) θ / DD t θ) ^ (-β)
      ≤ Real.goldenRatio ^ (2 * j) * (Real.exp (κ * j) * pf b t' j θ') *
        (Real.exp (β * (κ * j + C)) * (DD (t' + j) θ' / DD t' θ') ^ (-β)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left k2 g0) k3 (Real.rpow_nonneg q1.le _) (by positivity)
    _ = Real.exp (β * C) * Real.exp ((1 + β) * κ * j) * (Real.goldenRatio ^ (2 * j) *
        pf b t' j θ' * (DD (t' + j) θ' / DD t' θ') ^ (-β)) := by
        rw [show Real.exp (β * C) * Real.exp ((1 + β) * κ * j) =
          Real.exp (κ * j) * Real.exp (β * (κ * j + C)) by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
        ring

end A8
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
noncomputable section
namespace QX
namespace H1

lemma nle {p : V3} {R : ℝ} : ‖p‖ ≤ R ↔ |p.1| ≤ R ∧ |p.2.1| ≤ R ∧ |p.2.2| ≤ R := by
  rw [norm_prod_le_iff, norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]

lemma mulb {a b A B : ℝ} (h : |a| ≤ A) (k : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

lemma dtm_le {p v : V3} {R : ℝ} (hp : ‖p‖ ≤ R) : ‖dtm p v‖ ≤ (4 * R + 1) * ‖v‖ := by
  have R0 : 0 ≤ R := (norm_nonneg _).trans hp
  have v0 := norm_nonneg v
  obtain ⟨p1, p2, -⟩ := nle.1 hp
  obtain ⟨v1, v2, v3⟩ := nle.1 (le_refl ‖v‖)
  have a := abs_le.1 (mulb p1 v2)
  have b := abs_le.1 (mulb p2 v1)
  have c := abs_le.1 v3
  have r0 := mul_nonneg R0 v0
  refine nle.2 ⟨?_, ?_, ?_⟩
  · change |2 * (p.1 * v.2.1 + p.2.1 * v.1) - v.2.2| ≤ _
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  · change |v.1| ≤ _; linarith
  · change |v.2.1| ≤ _; linarith

lemma tm_add (p w : V3) : tm (p + w) = tm p + (dtm p w + (2 * w.1 * w.2.1, 0, 0)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change 2 * (p.1 + w.1) * (p.2.1 + w.2.1) - (p.2.2 + w.2.2) = 2 * p.1 * p.2.1 - p.2.2 +
      (2 * (p.1 * w.2.1 + p.2.1 * w.1) - w.2.2 + 2 * w.1 * w.2.1)
    ring
  · change p.1 + w.1 = p.1 + (w.1 + 0); ring
  · change p.2.1 + w.2.1 = p.2.1 + (w.2.1 + 0); ring

lemma sq_le (w : V3) : ‖((2 * w.1 * w.2.1, 0, 0) : V3)‖ ≤ 2 * ‖w‖ ^ 2 := by
  obtain ⟨v1, v2, -⟩ := nle.1 (le_refl ‖w‖)
  have a := mulb v1 v2
  have s := sq_nonneg ‖w‖
  refine nle.2 ⟨?_, ?_, ?_⟩
  · change |2 * w.1 * w.2.1| ≤ _
    rw [mul_assoc, abs_mul, abs_two]; nlinarith
  · change |(0 : ℝ)| ≤ _; rw [abs_zero]; linarith
  · change |(0 : ℝ)| ≤ _; rw [abs_zero]; linarith

lemma tm_le {p : V3} {R : ℝ} (hp : ‖p‖ ≤ R) : ‖tm p‖ ≤ 2 * R ^ 2 + R := by
  obtain ⟨p1, p2, p3⟩ := nle.1 hp
  have R0 : 0 ≤ R := (norm_nonneg _).trans hp
  have a := abs_le.1 (mulb p1 p2)
  have c := abs_le.1 p3
  have s := sq_nonneg R
  refine nle.2 ⟨?_, ?_, ?_⟩
  · change |2 * p.1 * p.2.1 - p.2.2| ≤ _
    rw [abs_le]; constructor <;> nlinarith [a.1, a.2, c.1, c.2]
  · change |p.1| ≤ _; linarith
  · change |p.2.1| ≤ _; linarith

lemma dtmN_add (m : ℕ) : ∀ p v w : V3, dtmN m p (v + w) = dtmN m p v + dtmN m p w := by
  induction m with
  | zero => intro p v w; rfl
  | succ m ih =>
    intro p v w
    have e : dtm p (v + w) = dtm p v + dtm p w := by
      refine Prod.ext ?_ rfl
      change 2 * (p.1 * (v.2.1 + w.2.1) + p.2.1 * (v.1 + w.1)) - (v.2.2 + w.2.2) =
        2 * (p.1 * v.2.1 + p.2.1 * v.1) - v.2.2 + (2 * (p.1 * w.2.1 + p.2.1 * w.1) - w.2.2)
      ring
    change dtmN m (tm p) (dtm p (v + w)) = dtmN m (tm p) (dtm p v) + dtmN m (tm p) (dtm p w)
    rw [e, ih]

lemma dtmN_smul (m : ℕ) : ∀ (c : ℝ) (p v : V3), dtmN m p (c • v) = c • dtmN m p v := by
  induction m with
  | zero => intro c p v; rfl
  | succ m ih =>
    intro c p v
    have e : dtm p (c • v) = c • dtm p v := by
      refine Prod.ext ?_ rfl
      change 2 * (p.1 * (c * v.2.1) + p.2.1 * (c * v.1)) - (c * v.2.2) =
        c * (2 * (p.1 * v.2.1 + p.2.1 * v.1) - v.2.2)
      ring
    change dtmN m (tm p) (dtm p (c • v)) = c • dtmN m (tm p) (dtm p v)
    rw [e, ih]

lemma dtmN_le (m : ℕ) : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 1 ≤ C ∧ ∀ p v : V3, ‖p‖ ≤ R →
    ‖dtmN m p v‖ ≤ C * ‖v‖ := by
  induction m with
  | zero => intro R _; exact ⟨1, le_rfl, fun p v _ => by rw [one_mul]; exact le_rfl⟩
  | succ m ih =>
    intro R hR
    obtain ⟨C, hC, H⟩ := ih (2 * R ^ 2 + R) (by positivity)
    refine ⟨C * (4 * R + 1), by nlinarith, fun p v hp => ?_⟩
    rw [mul_assoc]
    exact (H _ _ (tm_le hp)).trans (mul_le_mul_of_nonneg_left (dtm_le hp) (by linarith))

lemma lip_gen (m : ℕ) : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 1 ≤ C ∧ ∀ p q : V3, ‖p‖ ≤ R → ‖q‖ ≤ R →
    ∀ i ≤ m, dist (tm^[i] p) (tm^[i] q) ≤ C * dist p q := by
  induction m with
  | zero =>
    intro R _
    refine ⟨1, le_rfl, fun p q _ _ i hi => ?_⟩
    rw [Nat.le_zero.1 hi, one_mul]; exact le_rfl
  | succ m ih =>
    intro R hR
    obtain ⟨C, hC, H⟩ := ih (2 * R ^ 2 + R) (by positivity)
    refine ⟨C * (4 * R + 1 + 4 * R), by nlinarith, fun p q hp hq i hi => ?_⟩
    have d0 : 0 ≤ dist p q := dist_nonneg
    cases i with
    | zero =>
      change dist p q ≤ _
      have : 1 ≤ C * (4 * R + 1 + 4 * R) := by nlinarith
      nlinarith
    | succ i =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, mul_assoc]
      refine (H _ _ (tm_le hp) (tm_le hq) i (by omega)).trans
        (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have e : p = q + (p - q) := by abel
      have h := tm_add q (p - q)
      rw [← e] at h
      rw [dist_eq_norm, dist_eq_norm, h, add_sub_cancel_left]
      have h1 := dtm_le (v := p - q) hq
      have h2 := sq_le (p - q)
      have h3 : ‖p - q‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
      have h4 := norm_nonneg (p - q)
      refine (norm_add_le _ _).trans ?_
      nlinarith

theorem lip (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ p q : V3, ‖q‖ ≤ 4 → dist p q ≤ 1 → ∀ i ≤ m,
    dist (tm^[i] p) (tm^[i] q) ≤ C * dist p q := by
  obtain ⟨C, hC, H⟩ := lip_gen m 5 (by norm_num)
  refine ⟨C, hC, fun p q hq hd => H p q ?_ (by linarith)⟩
  have e : p = q + (p - q) := by abel
  rw [dist_eq_norm] at hd
  rw [e]; exact (norm_add_le _ _).trans (by linarith)

lemma taylor_gen (m : ℕ) : ∀ R S : ℝ, 0 ≤ R → 0 ≤ S → ∃ C : ℝ, 1 ≤ C ∧ ∀ p w : V3, ‖p‖ ≤ R →
    ‖w‖ ≤ S → ‖tm^[m] (p + w) - tm^[m] p - dtmN m p w‖ ≤ C * ‖w‖ ^ 2 := by
  induction m with
  | zero =>
    intro R S _ _
    refine ⟨1, le_rfl, fun p w _ _ => ?_⟩
    change ‖p + w - p - w‖ ≤ _
    rw [add_sub_cancel_left, sub_self, norm_zero]; positivity
  | succ m ih =>
    intro R S hR hS
    obtain ⟨N, hN, HN⟩ := dtmN_le m (2 * R ^ 2 + R) (by positivity)
    obtain ⟨C, hC, H⟩ := ih (2 * R ^ 2 + R) ((4 * R + 1 + 2 * S) * S) (by positivity)
      (by positivity)
    refine ⟨C * (4 * R + 1 + 2 * S) ^ 2 + 2 * N, by nlinarith [sq_nonneg (4 * R + 1 + 2 * S)],
      fun p w hp hw => ?_⟩
    have w0 := norm_nonneg w
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, tm_add]
    change ‖_ - _ - dtmN m (tm p) (dtm p w)‖ ≤ _
    have q1 := sq_le w
    have d1 := dtm_le (v := w) hp
    generalize ((2 * w.1 * w.2.1, 0, 0) : V3) = q at *
    have w1 : ‖dtm p w + q‖ ≤ (4 * R + 1 + 2 * S) * ‖w‖ := by
      refine (norm_add_le _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right hw w0]
    have k0 : 0 ≤ 4 * R + 1 + 2 * S := by linarith
    have h1 := H (tm p) (dtm p w + q) (tm_le hp) (w1.trans (mul_le_mul_of_nonneg_left hw k0))
    have h2 := HN (tm p) q (tm_le hp)
    have e : tm^[m] (tm p + (dtm p w + q)) - tm^[m] (tm p) - dtmN m (tm p) (dtm p w) =
        (tm^[m] (tm p + (dtm p w + q)) - tm^[m] (tm p) - dtmN m (tm p) (dtm p w + q)) +
          dtmN m (tm p) q := by
      rw [dtmN_add]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h3 : ‖dtm p w + q‖ ^ 2 ≤ ((4 * R + 1 + 2 * S) * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) w1 2
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C by linarith)
    have h5 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ N by linarith)
    calc _ ≤ C * ((4 * R + 1 + 2 * S) * ‖w‖) ^ 2 + N * (2 * ‖w‖ ^ 2) := by linarith
      _ = _ := by ring

theorem taylor_tm (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ p w : V3, ‖p‖ ≤ 5 → ‖w‖ ≤ 1 →
    ‖tm^[m] (p + w) - tm^[m] p - dtmN m p w‖ ≤ C * ‖w‖ ^ 2 :=
  taylor_gen m 5 1 (by norm_num) (by norm_num)

theorem taylor_G : ∃ C : ℝ, 1 ≤ C ∧ ∀ p w : V3, ‖p‖ ≤ 5 → ‖w‖ ≤ 1 →
    |Gi (p + w) - Gi p - dGi p w| ≤ C * ‖w‖ ^ 2 ∧ |Gi (p + w) - Gi p| ≤ C * ‖w‖ := by
  refine ⟨215, by norm_num, fun p w hp hw => ?_⟩
  have w0 := norm_nonneg w
  obtain ⟨p1, p2, p3⟩ := nle.1 hp
  obtain ⟨v1, v2, v3⟩ := nle.1 (le_refl ‖w‖)
  set n := ‖w‖
  have s1 := abs_le.1 (mulb v1 v1)
  have s2 := abs_le.1 (mulb v2 v2)
  have s3 := abs_le.1 (mulb v3 v3)
  have m1 := mulb v2 v3
  have m2 := mulb v1 v3
  have m3 := mulb v1 v2
  have t1 := abs_le.1 (mulb p1 m1)
  have t2 := abs_le.1 (mulb p2 m2)
  have t3 := abs_le.1 (mulb p3 m3)
  have t4 := abs_le.1 (mulb v1 m1)
  have nn : n * (n * n) ≤ n * n := by nlinarith [mul_nonneg w0 w0]
  have e : Gi (p + w) - Gi p - dGi p w = w.1 * w.1 + w.2.1 * w.2.1 + w.2.2 * w.2.2 -
      2 * (p.1 * (w.2.1 * w.2.2) + p.2.1 * (w.1 * w.2.2) + p.2.2 * (w.1 * w.2.1)) -
      2 * (w.1 * (w.2.1 * w.2.2)) := by
    simp only [Gi, dGi, Prod.fst_add, Prod.snd_add]; ring
  have a1 : |Gi (p + w) - Gi p - dGi p w| ≤ 35 * (n * n) := by
    rw [e, abs_le]
    constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, t1.1, t1.2, t2.1, t2.2, t3.1,
      t3.2, t4.1, t4.2]
  have g1 := abs_le.1 (mulb p1 v1)
  have g2 := abs_le.1 (mulb p2 v2)
  have g3 := abs_le.1 (mulb p3 v3)
  have k1 := abs_le.1 (mulb (mulb p2 p3) v1)
  have k2 := abs_le.1 (mulb (mulb p1 p3) v2)
  have k3 := abs_le.1 (mulb (mulb p1 p2) v3)
  have a2 : |dGi p w| ≤ 180 * n := by
    unfold dGi
    rw [abs_le]
    constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2, k1.1, k1.2, k2.1, k2.2, k3.1,
      k3.2]
  have nn2 : n * n ≤ n := by nlinarith
  refine ⟨a1.trans (by nlinarith [mul_nonneg w0 w0]), ?_⟩
  have b1 := abs_le.1 a1
  have b2 := abs_le.1 a2
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

end H1
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
noncomputable section
namespace QX
namespace H1

/-- the cross product -/
def Cr (a b : V3) : V3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)
/-- half the gradient of `Gi` -/
def hg (p : V3) : V3 := (p.1 - p.2.1 * p.2.2, p.2.1 - p.1 * p.2.2, p.2.2 - p.1 * p.2.1)
/-- the cofactor matrix of `dtm p` -/
def Kf (p c : V3) : V3 := (c.2.2, -(2 * p.2.1 * c.2.2) - c.1, -(2 * p.1 * c.2.2) - c.2.1)
def KfN : ℕ → V3 → V3 → V3
  | 0, _, c => c
  | m + 1, p, c => KfN m (tm p) (Kf p c)

lemma Cr_dtm (p a b : V3) : Cr (dtm p a) (dtm p b) = Kf p (Cr a b) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Cr, dtm, Kf] <;> ring

lemma Cr_dtmN (m : ℕ) : ∀ p a b : V3, Cr (dtmN m p a) (dtmN m p b) = KfN m p (Cr a b) := by
  induction m with
  | zero => intro p a b; rfl
  | succ m ih =>
    intro p a b
    change Cr (dtmN m (tm p) (dtm p a)) (dtmN m (tm p) (dtm p b)) = KfN m (tm p) (Kf p (Cr a b))
    rw [ih, Cr_dtm]

lemma Kf_lin (p a b : V3) (c : ℝ) : Kf p (c • a + b) = c • Kf p a + Kf p b := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Kf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma KfN_lin (m : ℕ) : ∀ (p a b : V3) (c : ℝ),
    KfN m p (c • a + b) = c • KfN m p a + KfN m p b := by
  induction m with
  | zero => intro p a b c; rfl
  | succ m ih =>
    intro p a b c
    change KfN m (tm p) (Kf p (c • a + b)) = _
    rw [Kf_lin, ih]; rfl

lemma Kf_hg (p : V3) : Kf p (hg p) = (-1 : ℝ) • hg (tm p) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Kf, hg, tm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma KfN_smul (m : ℕ) (p a : V3) (c : ℝ) : KfN m p (c • a) = c • KfN m p a := by
  have h0 := KfN_lin m p 0 0 1
  have h := KfN_lin m p a 0 c
  rw [one_smul, one_smul, add_zero] at h0
  have z : KfN m p 0 = 0 := by simpa only [left_eq_add] using h0
  rwa [add_zero, z, add_zero] at h

lemma KfN_hg (m : ℕ) : ∀ p : V3, ∃ c : ℝ, |c| = 1 ∧ KfN m p (hg p) = c • hg (tm^[m] p) := by
  induction m with
  | zero => intro p; exact ⟨1, abs_one, (one_smul _ _).symm⟩
  | succ m ih =>
    intro p
    obtain ⟨c, hc, h⟩ := ih (tm p)
    refine ⟨-1 * c, by rw [abs_mul, hc, abs_neg, abs_one, one_mul], ?_⟩
    change KfN m (tm p) (Kf p (hg p)) = _
    rw [Kf_hg, KfN_smul, h, smul_smul, Function.iterate_succ_apply]

lemma Kf_le {p c : V3} {R : ℝ} (hp : ‖p‖ ≤ R) : ‖Kf p c‖ ≤ (2 * R + 1) * ‖c‖ := by
  have R0 : 0 ≤ R := (norm_nonneg _).trans hp
  have v0 := norm_nonneg c
  obtain ⟨p1, p2, -⟩ := nle.1 hp
  obtain ⟨v1, v2, v3⟩ := nle.1 (le_refl ‖c‖)
  have a := abs_le.1 (mulb p1 v3)
  have b := abs_le.1 (mulb p2 v3)
  have r0 := mul_nonneg R0 v0
  have c1 := abs_le.1 v1
  have c2 := abs_le.1 v2
  refine nle.2 ⟨?_, ?_, ?_⟩
  · change |c.2.2| ≤ _; linarith
  · change |-(2 * p.2.1 * c.2.2) - c.1| ≤ _
    rw [abs_le]; constructor <;> linarith [b.1, b.2, c1.1, c1.2]
  · change |-(2 * p.1 * c.2.2) - c.2.1| ≤ _
    rw [abs_le]; constructor <;> linarith [a.1, a.2, c2.1, c2.2]

lemma KfN_le (m : ℕ) : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 1 ≤ C ∧ ∀ p v : V3, ‖p‖ ≤ R →
    ‖KfN m p v‖ ≤ C * ‖v‖ := by
  induction m with
  | zero => intro R _; exact ⟨1, le_rfl, fun p v _ => by rw [one_mul]; exact le_rfl⟩
  | succ m ih =>
    intro R hR
    obtain ⟨C, hC, H⟩ := ih (2 * R ^ 2 + R) (by positivity)
    refine ⟨C * (2 * R + 1), by nlinarith, fun p v hp => ?_⟩
    rw [mul_assoc]
    exact (H _ _ (tm_le hp)).trans (mul_le_mul_of_nonneg_left (Kf_le hp) (by linarith))

/-- squared length of `hg` -/
def hh (p : V3) : ℝ := (hg p).1 ^ 2 + (hg p).2.1 ^ 2 + (hg p).2.2 ^ 2

lemma hh_pos {p : V3} (h : 9 / 160 ≤ Gi p) : 0 < hh p := by
  by_contra hc
  have a := sq_nonneg (hg p).1
  have b := sq_nonneg (hg p).2.1
  have c := sq_nonneg (hg p).2.2
  unfold hh at hc
  have a1 : (hg p).1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have b1 : (hg p).2.1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have c1 : (hg p).2.2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  obtain ⟨x, y, z⟩ := p
  simp only [hg] at a1 b1 c1
  simp only [Gi] at h
  have x2 : x ^ 2 = x * y * z := by linear_combination x * a1
  have y2 : y ^ 2 = x * y * z := by linear_combination y * b1
  have z2 : z ^ 2 = x * y * z := by linear_combination z * c1
  have u3 : (x * y * z) ^ 2 * (x * y * z - 1) = 0 := by
    have : (x * y * z) ^ 2 = (x * y * z) * (x * y * z) * (x * y * z) := by
      calc (x * y * z) ^ 2 = x ^ 2 * y ^ 2 * z ^ 2 := by ring
        _ = _ := by rw [x2, y2, z2]
    linear_combination -this
  rcases mul_eq_zero.1 u3 with q | q
  · have q := pow_eq_zero_iff two_ne_zero |>.1 q
    linarith
  · linarith

lemma hh_low : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ Box 4, c ≤ hh p := by
  have cG : Continuous Gi := by unfold Gi; fun_prop
  have ch : Continuous hh := by unfold hh hg; fun_prop
  have cl : IsClosed (Box 4) := by
    have e : Box 4 = {p : V3 | |p.1| ≤ 4} ∩ ({p | |p.2.1| ≤ 4} ∩ ({p | |p.2.2| ≤ 4} ∩
        ({p | 9 / 160 ≤ Gi p} ∩ {p | Gi p ≤ 9 / 16}))) := rfl
    rw [e]
    refine IsClosed.inter (isClosed_le (by fun_prop) continuous_const) (IsClosed.inter
      (isClosed_le (by fun_prop) continuous_const) (IsClosed.inter
      (isClosed_le (by fun_prop) continuous_const) (IsClosed.inter
      (isClosed_le continuous_const cG) (isClosed_le cG continuous_const))))
  have cp : IsCompact (Box 4) :=
    (isCompact_closedBall (0 : V3) 4).of_isClosed_subset cl fun p hp =>
      mem_closedBall_zero_iff.2 (nle.2 ⟨hp.1, hp.2.1, hp.2.2.1⟩)
  rcases (Box 4).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun p hp => by rw [h] at hp; exact hp.elim⟩
  · obtain ⟨q, hq, hm⟩ := cp.exists_isMinOn h ch.continuousOn
    exact ⟨hh q, hh_pos hq.2.2.2.1, fun p hp => hm hp⟩

lemma hg_le {p : V3} (hp : ‖p‖ ≤ 4) : ‖hg p‖ ≤ 20 := by
  obtain ⟨p1, p2, p3⟩ := nle.1 hp
  have a1 := abs_le.1 p1
  have a2 := abs_le.1 p2
  have a3 := abs_le.1 p3
  have b1 := abs_le.1 (mulb p2 p3)
  have b2 := abs_le.1 (mulb p1 p3)
  have b3 := abs_le.1 (mulb p1 p2)
  refine nle.2 ⟨?_, ?_, ?_⟩ <;> simp only [hg] <;> rw [abs_le] <;> constructor <;>
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

lemma sub_le {a b A B : ℝ} (h : |a| ≤ A) (k : |b| ≤ B) : |a - b| ≤ A + B := by
  have h1 := abs_le.1 h
  have k1 := abs_le.1 k
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, k1.1, k1.2]

lemma Cr_le (a b : V3) : ‖Cr a b‖ ≤ 2 * (‖a‖ * ‖b‖) := by
  obtain ⟨a1, a2, a3⟩ := nle.1 (le_refl ‖a‖)
  obtain ⟨b1, b2, b3⟩ := nle.1 (le_refl ‖b‖)
  rw [two_mul]
  exact nle.2 ⟨sub_le (mulb a2 b3) (mulb a3 b2), sub_le (mulb a3 b1) (mulb a1 b3),
    sub_le (mulb a1 b2) (mulb a2 b1)⟩

/-- Decomposition of a cross product along a normal vector. -/
lemma split {c : ℝ} (hc : 0 < c) {p a b : V3} (hp : ‖p‖ ≤ 4) (h : c ≤ hh p) :
    ∃ (k : ℝ) (r : V3), Cr a b = k • hg p + r ∧ |k| ≤ 120 / c * (‖a‖ * ‖b‖) ∧
      ‖r‖ ≤ 20 / c * (‖b‖ * |dGi p a| + ‖a‖ * |dGi p b|) := by
  have hp0 : 0 < hh p := hc.trans_le h
  have hn := hg_le hp
  have n0 := norm_nonneg (hg p)
  set v : V3 := (dGi p a / 2) • b - (dGi p b / 2) • a with hv
  have ga : dGi p a / 2 = (hg p).1 * a.1 + (hg p).2.1 * a.2.1 + (hg p).2.2 * a.2.2 := by
    simp only [dGi, hg]; ring
  have gb : dGi p b / 2 = (hg p).1 * b.1 + (hg p).2.1 * b.2.1 + (hg p).2.2 * b.2.2 := by
    simp only [dGi, hg]; ring
  obtain ⟨n1, n2, n3⟩ := nle.1 hn
  obtain ⟨c1, c2, c3⟩ := nle.1 (Cr_le a b)
  set S := (Cr a b).1 * (hg p).1 + (Cr a b).2.1 * (hg p).2.1 + (Cr a b).2.2 * (hg p).2.2 with hS
  have ab0 : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  have hS1 : |S| ≤ 120 * (‖a‖ * ‖b‖) := by
    have t1 := abs_le.1 (mulb c1 n1)
    have t2 := abs_le.1 (mulb c2 n2)
    have t3 := abs_le.1 (mulb c3 n3)
    rw [abs_le]; constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]
  refine ⟨S / hh p, (hh p)⁻¹ • Cr (hg p) v, ?_, ?_, ?_⟩
  · have key : hh p • Cr a b = S • hg p + Cr (hg p) v := by
      rw [hS, hv, ga, gb]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [Cr, hh, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul] <;> ring
    rw [div_eq_inv_mul, mul_smul, ← smul_add, ← key, smul_smul, inv_mul_cancel₀ hp0.ne', one_smul]
  · rw [abs_div, abs_of_pos hp0, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) hS1 hc h
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp0)]
    have h1 := Cr_le (hg p) v
    have h2 : ‖v‖ ≤ (‖b‖ * |dGi p a| + ‖a‖ * |dGi p b|) / 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_two]
      apply le_of_eq; ring
    have h3 := mul_le_mul hn h2 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 20)
    have h4 : (hh p)⁻¹ ≤ c⁻¹ := inv_anti₀ hc h
    calc (hh p)⁻¹ * ‖Cr (hg p) v‖ ≤ c⁻¹ * (20 * (‖b‖ * |dGi p a| + ‖a‖ * |dGi p b|)) :=
          mul_le_mul h4 (by linarith) (norm_nonneg _) (inv_pos.2 hc).le
      _ = _ := by ring

/-- The algebra behind the contraction estimate, as a statement on vectors.
`C₁` depends only on `K`, not on `m`. -/
theorem cross (K : ℝ) (hK : 1 ≤ K) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ m : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (p w u E : V3) (s L e γ g ρ : ℝ), (∀ i ≤ m, tm^[i] p ∈ Box 4) → ‖w‖ ≤ e → |dGi p w| ≤ γ →
    ‖u‖ ≤ K → |dGi p u| ≤ g → 1 ≤ L → ‖dtmN m p u‖ ≤ K * L → L ≤ K * |(dtmN m p u).2.1| →
    E.2.1 = 0 → ‖E - (dtmN m p w - s • dtmN m p u)‖ ≤ ρ →
    ‖E‖ ≤ C₁ * (e / L) + C * ((γ + e * g) / L) + C₁ * ρ := by
  obtain ⟨c, hc, Hc⟩ := hh_low
  have K0 : 0 < K := by linarith
  refine ⟨2400 / c * K ^ 2 + 2 * K ^ 2, ?_, fun m => ?_⟩
  · have : 0 ≤ 2400 / c * K ^ 2 := by positivity
    nlinarith
  obtain ⟨N, hN, HN⟩ := KfN_le m 4 (by norm_num)
  have N0 : 0 < N := by linarith
  refine ⟨N * (20 / c) * K ^ 2 + 1, by have : 0 ≤ N * (20 / c) * K ^ 2 := by positivity
                                       linarith, ?_⟩
  intro p w u E s L e γ g ρ hB hw hγ hu hg' hL hU hM hE hρ
  have e0 : 0 ≤ e := (norm_nonneg _).trans hw
  have γ0 : 0 ≤ γ := (abs_nonneg _).trans hγ
  have g0 : 0 ≤ g := (abs_nonneg _).trans hg'
  have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ
  have L0 : 0 < L := by linarith
  have bn : ∀ q ∈ Box 4, ‖q‖ ≤ 4 := fun q hq => nle.2 ⟨hq.1, hq.2.1, hq.2.2.1⟩
  have pB : p ∈ Box 4 := hB 0 (Nat.zero_le m)
  have PB := hB m le_rfl
  obtain ⟨k, r, h1, h2, h3⟩ := split hc (a := w) (b := u) (bn p pB) (Hc p pB)
  obtain ⟨σ, hσ, h4⟩ := KfN_hg m p
  have h5 : Cr (dtmN m p w) (dtmN m p u) = (k * σ) • hg (tm^[m] p) + KfN m p r := by
    rw [Cr_dtmN, h1, KfN_lin, h4, smul_smul]
  have b1 : ‖Cr (dtmN m p w) (dtmN m p u)‖ ≤
      2400 / c * (e * K) + N * (20 / c * (K * γ + e * g)) := by
    rw [h5]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ, mul_one]
      have i1 : ‖w‖ * ‖u‖ ≤ e * K := mul_le_mul hw hu (norm_nonneg _) e0
      have i2 : |k| ≤ 120 / c * (e * K) :=
        h2.trans (mul_le_mul_of_nonneg_left i1 (by positivity))
      calc |k| * ‖hg (tm^[m] p)‖ ≤ 120 / c * (e * K) * 20 :=
            mul_le_mul i2 (hg_le (bn _ PB)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · refine (HN p r (bn p pB)).trans (mul_le_mul_of_nonneg_left (h3.trans
        (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))) N0.le)
      · exact mul_le_mul hu hγ (abs_nonneg _) K0.le
      · exact mul_le_mul hw hg' (abs_nonneg _) e0
  set U := dtmN m p u
  set W := dtmN m p w
  set q := E - (W - s • U) with hq
  have e1 : Cr E U = Cr W U + Cr q U := by
    rw [hq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Cr, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> ring
  have b2 : ‖Cr q U‖ ≤ 2 * (ρ * (K * L)) :=
    (Cr_le q U).trans (mul_le_mul_of_nonneg_left (mul_le_mul hρ hU (norm_nonneg _) ρ0) two_pos.le)
  set B := 2400 / c * (e * K) + N * (20 / c * (K * γ + e * g)) + 2 * (ρ * (K * L)) with hB'
  have b3 : ‖Cr E U‖ ≤ B := by
    rw [e1]; exact (norm_add_le _ _).trans (add_le_add b1 b2)
  have B0 : 0 ≤ B := (norm_nonneg _).trans b3
  obtain ⟨c1, -, c3⟩ := nle.1 b3
  have fin : ∀ x : ℝ, |x * U.2.1| ≤ B → |x| ≤ K / L * B := by
    intro x hx
    rw [abs_mul] at hx
    have x0 := abs_nonneg x
    have i1 := mul_le_mul_of_nonneg_left hM x0
    rw [div_mul_eq_mul_div, le_div_iff₀ L0]
    nlinarith
  have hf : ‖E‖ ≤ K / L * B := by
    refine nle.2 ⟨fin _ ?_, ?_, fin _ ?_⟩
    · have e2 : (Cr E U).2.2 = E.1 * U.2.1 := by simp only [Cr, hE]; ring
      rwa [e2] at c3
    · rw [hE, abs_zero]; positivity
    · have e2 : (Cr E U).1 = -(E.2.2 * U.2.1) := by simp only [Cr, hE]; ring
      rwa [e2, abs_neg] at c1
  refine hf.trans ?_
  have e3 : K / L * B = 2400 / c * K ^ 2 * (e / L) +
      N * (20 / c) * K * ((K * γ + e * g) / L) + 2 * K ^ 2 * ρ := by
    rw [hB']; field_simp
  rw [e3]
  have f1 : (K * γ + e * g) / L ≤ K * ((γ + e * g) / L) := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ L0.le
    nlinarith [mul_nonneg e0 g0]
  have f2 := mul_le_mul_of_nonneg_left f1 (show 0 ≤ N * (20 / c) * K by positivity)
  have f3 : 0 ≤ 2 * K ^ 2 * (e / L) := by positivity
  have f4 : 0 ≤ 2400 / c * K ^ 2 * ρ := by positivity
  have f5 : 0 ≤ (γ + e * g) / L := by positivity
  linarith

end H1
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
noncomputable section
namespace QX
namespace H2

lemma box_norm {R : ℝ} {p : V3} (h : p ∈ Box R) : ‖p‖ ≤ R := by
  rw [norm_prod_le_iff, norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨h.1, h.2.1, h.2.2.1⟩

lemma norm_abs {R : ℝ} {p : V3} (h : ‖p‖ ≤ R) : |p.1| ≤ R ∧ |p.2.1| ≤ R ∧ |p.2.2| ≤ R := by
  rw [norm_prod_le_iff, norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

lemma mid_pt (k : ℕ) (θ : ℝ) : (pt k θ).2.1 = X k θ := by cases k <;> rfl

lemma mid_dpt (k : ℕ) (θ : ℝ) : (dpt k θ).2.1 = deriv (X k) θ := by cases k <;> rfl

lemma near_box {θ : ℝ} (hs : 1 / 10 ≤ Real.sin θ ^ 2) {k : ℕ} {y : V3} (hy : y ∈ Box 3)
    (h : dist (pt k θ) y ≤ 1) : pt k θ ∈ Box 4 := by
  rw [dist_eq_norm] at h
  have h1 : ‖pt k θ‖ ≤ 4 := by
    have e : pt k θ = y + (pt k θ - y) := by abel
    rw [e]; exact (norm_add_le _ _).trans (by linarith [box_norm hy])
  obtain ⟨a, b, c⟩ := norm_abs h1
  refine ⟨a, b, c, ?_, ?_⟩ <;> rw [O.Gi_pt] <;> unfold Iv
  · linarith
  · linarith [Real.sin_sq_le_one θ]

/-- the first orbit stays near `y` -/
lemma follow (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ : ℝ) (t : ℕ) (y : V3) (e : ℝ),
    25 / 169 ≤ Real.sin θ ^ 2 → Good θ t → (∀ i ≤ m, tm^[i] y ∈ Box 3) → dist (pt t θ) y ≤ e →
    C * e ≤ 1 → Good θ (t + m) ∧ ∀ i ≤ m, dist (pt (t + i) θ) (tm^[i] y) ≤ C * e := by
  obtain ⟨C, hC, H⟩ := H1.lip m
  refine ⟨C, hC, fun θ t y e hs hg hy hd he => ?_⟩
  have e0 : 0 ≤ e := dist_nonneg.trans hd
  have h1 : ∀ i ≤ m, dist (pt (t + i) θ) (tm^[i] y) ≤ C * e := by
    intro i hi
    have := H (pt t θ) y ((box_norm (hy 0 (Nat.zero_le m))).trans (by norm_num)) (by nlinarith) i hi
    rw [O.iter_pt] at this
    exact this.trans (mul_le_mul_of_nonneg_left hd (by linarith))
  refine ⟨⟨by linarith, fun i hi => ?_⟩, h1⟩
  rcases le_total i t with h | h
  · exact hg.2 i h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact near_box (by linarith) (hy j (by omega)) ((h1 j (by omega)).trans he)

/-- lower bound for the derivative where `X` is below `1 - c₀ / 2` -/
lemma low (c₀ : ℝ) (h0 : 0 < c₀) (h1 : c₀ < 1) : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ (k : ℕ) (θ : ℝ),
    |X k θ| ≤ 1 - c₀ / 2 → a * DD k θ ≤ |deriv (X k) θ| := by
  have p : 0 < 1 - (1 - c₀ / 2) ^ 2 := by nlinarith
  refine ⟨1 / 2 * Real.sqrt (1 - (1 - c₀ / 2) ^ 2), by positivity, ?_, fun k θ h => ?_⟩
  · have : Real.sqrt (1 - (1 - c₀ / 2) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (1 - c₀ / 2)])
    linarith
  · refine le_trans ?_ (A6.lower k θ (by linarith))
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
      (by norm_num)) (O.DD_pos k θ).le
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at this
    linarith

/-- intermediate values from a second order estimate -/
lemma ivt {f : ℝ → ℝ} (hf : Continuous f) {x b C D a τ T : ℝ} (hD : 0 < D) (hτ : 0 ≤ τ)
    (hb : a * D ≤ |b|) (h2 : 2 * C * τ ≤ a)
    (hT : ∀ y, |y - x| * D ≤ τ → |f y - f x - (y - x) * b| ≤ C * (|y - x| * D) ^ 2)
    (h : |T - f x| ≤ a * τ / 2) : ∃ y, f y = T ∧ |y - x| * D ≤ τ := by
  have d0 : 0 ≤ τ / D := by positivity
  have eD : τ / D * D = τ := div_mul_cancel₀ _ hD.ne'
  have a1 : |x + τ / D - x| * D = τ := by rw [add_sub_cancel_left, abs_of_nonneg d0, eD]
  have a2 : |x - τ / D - x| * D = τ := by
    rw [show x - τ / D - x = -(τ / D) by ring, abs_neg, abs_of_nonneg d0, eD]
  have h3 := hT _ a1.le
  have h4 := hT _ a2.le
  rw [a1] at h3
  rw [a2] at h4
  rw [show x + τ / D - x = τ / D by ring] at h3
  rw [show x - τ / D - x = -(τ / D) by ring] at h4
  have h5 : a * τ ≤ τ / D * |b| := by
    calc a * τ = τ / D * (a * D) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb d0
  have h6 : C * τ ^ 2 ≤ a * τ / 2 := by nlinarith
  have u3 := abs_le.1 h3
  have u4 := abs_le.1 h4
  have u := abs_le.1 h
  have mem : T ∈ Set.uIcc (f (x - τ / D)) (f (x + τ / D)) := by
    rw [Set.mem_uIcc]
    rcases abs_cases b with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q] at h5
    · left; constructor <;> linarith [u3.1, u3.2, u4.1, u4.2, u.1, u.2]
    · right; constructor <;> linarith [u3.1, u3.2, u4.1, u4.2, u.1, u.2]
  obtain ⟨y, hy, e⟩ := intermediate_value_uIcc hf.continuousOn mem
  refine ⟨y, e, ?_⟩
  rw [Set.uIcc_of_le (by linarith)] at hy
  have : |y - x| ≤ τ / D := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  calc |y - x| * D ≤ τ / D * D := mul_le_mul_of_nonneg_right this hD.le
    _ = τ := eD

lemma cont (k : ℕ) : Continuous (X k) :=
  continuous_iff_continuousAt.2 fun θ => (A6.hasDeriv k θ).1.continuousAt

/-- goodness of the new parameter -/
lemma good_new {C θ θ' : ℝ} {t m : ℕ} {y : V3} (hC : 1 ≤ C)
    (P : ∀ (θ θ' : ℝ) (k : ℕ), GoodR 4 θ k → |θ' - θ| * DD k θ ≤ 1 →
      dist (pt k θ') (pt k θ) ≤ C * (|θ' - θ| * DD k θ))
    (hm : 1 ≤ m) (hs : 25 / 169 ≤ Real.sin θ ^ 2) (hg : Good θ (t + m))
    (hy : ∀ i ≤ m, tm^[i] y ∈ Box 3) (hd : |θ' - θ| * DD (t + m) θ ≤ 1 / (50 * C))
    (hn : ∀ i ≤ m, dist (pt (t + i) θ') (tm^[i] y) ≤ 1) : Good θ' (t + m) := by
  have C0 : 0 < C := by linarith
  have hC1 : 1 / (50 * C) ≤ 1 / 50 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hC2 : C * (1 / (50 * C)) = 1 / 50 := by field_simp
  have a0 := abs_nonneg (θ' - θ)
  have a1 : |θ' - θ| ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left (O.DD_ge (t + m) θ) a0
    linarith
  have s' : 1 / 10 ≤ Real.sin θ' ^ 2 := by
    have h := abs_le.1 (O.dist_Iv θ' θ)
    unfold Iv at h
    linarith [h.1]
  refine ⟨s', fun i hi => ?_⟩
  rcases le_or_gt t i with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact near_box s' (hy j (by omega)) (hn j (by omega))
  have b1 : |θ' - θ| * DD i θ ≤ 1 / (50 * C) :=
    (mul_le_mul_of_nonneg_left (O.DD_mono hi θ) a0).trans hd
  have b2 := P θ θ' i (O.good_mono le_rfl hi hg) (by linarith)
  have b3 : ‖pt i θ' - pt i θ‖ ≤ 1 := by
    rw [← dist_eq_norm]
    have := mul_le_mul_of_nonneg_left b1 C0.le
    linarith
  have b4 : ‖pt i θ‖ ≤ 3 := by
    rw [norm_prod_le_iff, norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    cases i with
    | zero =>
      refine ⟨A1.good_three hg 1 (by omega), A1.good_three hg 0 (by omega), ?_⟩
      change |(5 / 4 : ℝ)| ≤ 3
      rw [abs_of_pos] <;> norm_num
    | succ i =>
      exact ⟨A1.good_three hg (i + 2) (by omega), A1.good_three hg (i + 1) (by omega),
        A1.good_three hg i (by omega)⟩
  have b5 : ‖pt i θ'‖ ≤ 4 := by
    have e : pt i θ' = pt i θ + (pt i θ' - pt i θ) := by abel
    rw [e]; exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨a, b, c⟩ := norm_abs b5
  refine ⟨a, b, c, ?_, ?_⟩ <;> rw [O.Gi_pt] <;> unfold Iv
  · linarith
  · linarith [Real.sin_sq_le_one θ']

/-- Matching the middle coordinate by moving the angle. -/
theorem exist (c₀ : ℝ) (h0 : 0 < c₀) (h1 : c₀ < 1) (m : ℕ) (hm : 1 ≤ m) : ∃ K e₀ : ℝ, 1 ≤ K ∧
    0 < e₀ ∧ ∀ (θ : ℝ) (t : ℕ) (y : V3) (e : ℝ), 25 / 169 ≤ Real.sin θ ^ 2 → Good θ t →
    (∀ i ≤ m, tm^[i] y ∈ Box 3) → |(tm^[m] y).2.1| ≤ 1 - c₀ → dist (pt t θ) y ≤ e → e ≤ e₀ →
    ∃ θ' : ℝ, (pt (t + m) θ').2.1 = (tm^[m] y).2.1 ∧ |θ' - θ| * DD (t + m) θ ≤ K * e ∧
      Good θ' (t + m) ∧ ∀ i ≤ m, dist (pt (t + i) θ') (tm^[i] y) ≤ K * e := by
  obtain ⟨A, hA, F⟩ := follow m
  obtain ⟨a, ha, ha1, Lo⟩ := low c₀ h0 h1
  obtain ⟨B, hB, Ta⟩ := A7.taylor 4
  obtain ⟨C, hC, P⟩ := A7.real 4
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have C0 : 0 < C := by linarith
  set M := 2 * A / a with hM
  have M0 : 0 < M := by positivity
  have aM : a * M = 2 * A := by rw [hM]; field_simp
  have MA : A ≤ M := by nlinarith
  have hK : 0 < C * M + A := by positivity
  have MK : M ≤ C * M + A := by nlinarith
  refine ⟨C * M + A, min (min (c₀ / (2 * A)) (a / (2 * B * M))) (min (1 / (50 * C * M))
    (1 / (C * M + A))), by nlinarith [mul_pos C0 M0], by positivity, ?_⟩
  intro θ t y e hs hg hy hmid hd he
  have e0 : 0 ≤ e := dist_nonneg.trans hd
  have q1 : A * e ≤ c₀ / 2 := by
    have := (le_div_iff₀ (by positivity)).1 (he.trans ((min_le_left _ _).trans (min_le_left _ _)))
    linarith
  have q2 : 2 * B * (M * e) ≤ a := by
    have := (le_div_iff₀ (by positivity)).1 (he.trans ((min_le_left _ _).trans (min_le_right _ _)))
    linarith
  have q3 : M * e ≤ 1 / (50 * C) := by
    have := (le_div_iff₀ (by positivity)).1 (he.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)]; linarith
  have q4 : (C * M + A) * e ≤ 1 := by
    have := (le_div_iff₀ hK).1 (he.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have q5 : 1 / (50 * C) ≤ 1 / 50 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨g, near⟩ := F θ t y e hs hg hy hd (by linarith)
  have nm := near m le_rfl
  rw [dist_eq_norm] at nm
  have nm2 : |X (t + m) θ - (tm^[m] y).2.1| ≤ A * e := by
    rw [← mid_pt]; exact (norm_abs nm).2.1
  have xs : |X (t + m) θ| ≤ 1 - c₀ / 2 := by
    have e1 : X (t + m) θ = (tm^[m] y).2.1 + (X (t + m) θ - (tm^[m] y).2.1) := by ring
    rw [e1]; exact (abs_add_le _ _).trans (by linarith)
  have D0 := O.DD_pos (t + m) θ
  obtain ⟨θ', f1, f2⟩ := ivt (cont (t + m)) (x := θ) (b := deriv (X (t + m)) θ) (C := B)
    (D := DD (t + m) θ) (a := a) (τ := M * e) (T := (tm^[m] y).2.1) D0 (by positivity)
    (Lo _ _ xs) q2 (fun z hz => by
      have h := (norm_abs (Ta θ z (t + m) g (by linarith)).2.1).2.1
      change |(pt (t + m) z).2.1 - (pt (t + m) θ).2.1 - (z - θ) * (dpt (t + m) θ).2.1| ≤ _ at h
      rwa [mid_pt, mid_pt, mid_dpt] at h) (by
      rw [abs_sub_comm, ← mul_assoc, aM]; linarith)
  have cl : ∀ i ≤ m, dist (pt (t + i) θ') (tm^[i] y) ≤ (C * M + A) * e := by
    intro i hi
    have b1 : |θ' - θ| * DD (t + i) θ ≤ M * e :=
      (mul_le_mul_of_nonneg_left (O.DD_mono (by omega) θ) (abs_nonneg _)).trans f2
    have b2 := P θ θ' (t + i) (O.good_mono le_rfl (by omega) g) (by linarith)
    have b3 := mul_le_mul_of_nonneg_left b1 C0.le
    refine (dist_triangle _ (pt (t + i) θ) _).trans ?_
    linarith [near i hi]
  exact ⟨θ', by rw [mid_pt, f1], f2.trans (mul_le_mul_of_nonneg_right MK e0),
    good_new hC P hm hs g hy (f2.trans q3) (fun i hi => (cl i hi).trans q4), cl⟩

lemma smul_dtmN (m : ℕ) : ∀ (c : ℝ) (p v : V3), dtmN m p (c • v) = c • dtmN m p v := by
  induction m with
  | zero => intro c p v; rfl
  | succ m ih =>
    intro c p v
    have e : dtm p (c • v) = c • dtm p v := by
      refine Prod.ext ?_ rfl
      change 2 * (p.1 * (c * v.2.1) + p.2.1 * (c * v.1)) - (c * v.2.2) =
        c * (2 * (p.1 * v.2.1 + p.2.1 * v.1) - v.2.2)
      ring
    change dtmN m (tm p) (dtm p (c • v)) = c • dtmN m (tm p) (dtm p v)
    rw [e, ih]

lemma dG_small (t : ℕ) (θ : ℝ) :
    |dGi (pt t θ) ((DD t θ)⁻¹ • dpt t θ)| ≤ 9 / 8 / DD t θ := by
  have di : 0 < (DD t θ)⁻¹ := inv_pos.2 (O.DD_pos t θ)
  have e1 : dGi (pt t θ) ((DD t θ)⁻¹ • dpt t θ) = (DD t θ)⁻¹ * dGi (pt t θ) (dpt t θ) := by
    simp only [dGi, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have e3 : |Real.sin θ| * |Real.cos θ| ≤ 1 :=
    mul_le_one₀ (Real.abs_sin_le_one θ) (abs_nonneg _) (Real.abs_cos_le_one θ)
  have e2 : |9 / 8 * Real.sin θ * Real.cos θ| ≤ 9 / 8 := by
    rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
    linarith
  rw [e1, A6.dGi_dpt, abs_mul, abs_of_pos di, div_eq_mul_inv _ (DD t θ),
    mul_comm _ (DD t θ)⁻¹]
  exact mul_le_mul_of_nonneg_left e2 di.le

/-- sizes of the two tangent vectors after division by `d` -/
lemma vecs {a B d D : ℝ} {v V : V3} (ha : 0 < a) (hB : 1 ≤ B) (d0 : 0 < d)
    (D0 : 0 < D) (t1 : ‖v‖ ≤ B * d) (t2 : ‖V‖ ≤ B * D) (lo : a * D ≤ |V.2.1|) :
    ‖d⁻¹ • v‖ ≤ B + 1 / a ∧ ‖d⁻¹ • V‖ ≤ (B + 1 / a) * (D / d) ∧
      D / d ≤ (B + 1 / a) * |(d⁻¹ • V).2.1| := by
  have di : 0 < d⁻¹ := inv_pos.2 d0
  have i1 : 0 ≤ 1 / a * d := by positivity
  have i2 : 0 ≤ 1 / a * D := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos di, inv_mul_le_iff₀ d0]
    linarith
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos di]
    calc d⁻¹ * ‖V‖ ≤ d⁻¹ * ((B + 1 / a) * D) := mul_le_mul_of_nonneg_left (by linarith) di.le
      _ = _ := by ring
  · change _ ≤ _ * |d⁻¹ * V.2.1|
    rw [abs_mul, abs_of_pos di]
    have e1 : D ≤ 1 / a * |V.2.1| := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ha]; linarith
    have e2 : 0 ≤ B * |V.2.1| := mul_nonneg (by linarith) (abs_nonneg _)
    calc D / d = d⁻¹ * D := div_eq_inv_mul _ _
      _ ≤ d⁻¹ * ((B + 1 / a) * |V.2.1|) := mul_le_mul_of_nonneg_left (by linarith) di.le
      _ = _ := by ring

/-- the last step: constants -/
lemma finish {C₁ C G T B K₀ d D e γ : ℝ} {m : ℕ} (d0 : 0 < d) (k6 : 1 ≤ D / d) (e0 : 0 ≤ e)
    (γ0 : 0 ≤ γ) (C₁0 : 0 < C₁) (C0 : 0 < C) (G0 : 0 < G) (T0 : 0 < T) (B0 : 0 < B)
    (h : Real.sqrt 2 ^ m * d ≤ Real.sqrt 2 * D) :
    C₁ * (e / (D / d)) + C * ((γ + G * e ^ 2 + e * (9 / 8 / d)) / (D / d)) +
      C₁ * (T * e ^ 2 + B * (K₀ * e) ^ 2) ≤
    C₁ * Real.sqrt 2 * e * (Real.sqrt 2)⁻¹ ^ m +
      (C * (G + 2) + C₁ * (T + B * K₀ ^ 2)) * (γ + e ^ 2 + e / d) := by
  have L0 : 0 < D / d := by linarith
  have ed : 0 ≤ e / d := by positivity
  have es := sq_nonneg e
  have m1 : e / (D / d) ≤ Real.sqrt 2 * e * (Real.sqrt 2)⁻¹ ^ m := by
    have sm : 0 < Real.sqrt 2 ^ m := by positivity
    have h' : Real.sqrt 2 ^ m ≤ Real.sqrt 2 * (D / d) := by
      rw [mul_div_assoc', le_div_iff₀ d0]; exact h
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ L0 sm]
    calc e * Real.sqrt 2 ^ m ≤ e * (Real.sqrt 2 * (D / d)) := mul_le_mul_of_nonneg_left h' e0
      _ = _ := by ring
  have m2 : (γ + G * e ^ 2 + e * (9 / 8 / d)) / (D / d) ≤ (G + 2) * (γ + e ^ 2 + e / d) := by
    have e1 : e * (9 / 8 / d) = 9 / 8 * (e / d) := by ring
    rw [e1]
    refine (div_le_self (by positivity) k6).trans ?_
    have i1 := mul_nonneg G0.le γ0
    have i2 := mul_nonneg G0.le ed
    linarith
  have m3 : T * e ^ 2 + B * (K₀ * e) ^ 2 ≤ (T + B * K₀ ^ 2) * (γ + e ^ 2 + e / d) := by
    have e1 : 0 ≤ (T + B * K₀ ^ 2) * (γ + e / d) := by positivity
    linarith
  have n1 := mul_le_mul_of_nonneg_left m1 C₁0.le
  have n2 := mul_le_mul_of_nonneg_left m2 C0.le
  have n3 := mul_le_mul_of_nonneg_left m3 C₁0.le
  linarith

/-- The contraction estimate. `C₁` depends only on `c₀`. -/
theorem bound (c₀ : ℝ) (h0 : 0 < c₀) (h1 : c₀ < 1) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ m : ℕ, 1 ≤ m →
    ∀ K₀ : ℝ, 1 ≤ K₀ → ∃ K e₀ : ℝ, 1 ≤ K ∧ 0 < e₀ ∧ ∀ (θ θ' : ℝ) (t : ℕ) (y : V3) (e γ : ℝ),
    25 / 169 ≤ Real.sin θ ^ 2 → Good θ t →
    (∀ i ≤ m, tm^[i] y ∈ Box 3) → |(tm^[m] y).2.1| ≤ 1 - c₀ → dist (pt t θ) y ≤ e → e ≤ e₀ →
    |Gi y - Iv θ| ≤ γ → (pt (t + m) θ').2.1 = (tm^[m] y).2.1 → |θ' - θ| * DD (t + m) θ ≤ K₀ * e →
    dist (pt (t + m) θ') (tm^[m] y) ≤
      C₁ * e * (Real.sqrt 2)⁻¹ ^ m + K * (γ + e ^ 2 + e / DD t θ) := by
  obtain ⟨a, ha, ha1, Lo⟩ := low c₀ h0 h1
  obtain ⟨B, hB, Ta⟩ := A7.taylor 4
  have B0 : 0 < B := by linarith
  have ia : 1 ≤ 1 / a := (one_le_div ha).2 ha1
  obtain ⟨C₁, hC₁, Cx⟩ := H1.cross (B + 1 / a) (by linarith)
  have C₁0 : 0 < C₁ := by linarith
  have s2 : 0 < Real.sqrt 2 := by positivity
  have s1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  refine ⟨C₁ * Real.sqrt 2, by nlinarith, fun m hm K₀ hK₀ => ?_⟩
  obtain ⟨C, hC, Cx⟩ := Cx m
  obtain ⟨A, hA, F⟩ := follow m
  obtain ⟨T, hT, Tt⟩ := H1.taylor_tm m
  obtain ⟨G, hG, Tg⟩ := H1.taylor_G
  have A0 : 0 < A := by linarith
  have C0 : 0 < C := by linarith
  have T0 : 0 < T := by linarith
  have G0 : 0 < G := by linarith
  have K0 : 0 < K₀ := by linarith
  refine ⟨C * (G + 2) + C₁ * (T + B * K₀ ^ 2), min (c₀ / (2 * A)) (1 / (2 * K₀)), ?_,
    by positivity, ?_⟩
  · have : 0 < C₁ * (T + B * K₀ ^ 2) := by positivity
    nlinarith
  intro θ θ' t y e γ hs hg hy hmid hd he hγ hX hθ
  have e0 : 0 ≤ e := dist_nonneg.trans hd
  have γ0 : 0 ≤ γ := (abs_nonneg _).trans hγ
  have q1 : A * e ≤ c₀ / 2 := by
    have := (le_div_iff₀ (by positivity)).1 (he.trans (min_le_left _ _))
    linarith
  have q2 : K₀ * e ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity)).1 (he.trans (min_le_right _ _))
    linarith
  have q3 : e ≤ 1 := by nlinarith
  obtain ⟨g, near⟩ := F θ t y e hs hg hy hd (by linarith)
  have nm := near m le_rfl
  rw [dist_eq_norm] at nm
  have nm2 : |X (t + m) θ - (tm^[m] y).2.1| ≤ A * e := by
    rw [← mid_pt]; exact (norm_abs nm).2.1
  have xs : |X (t + m) θ| ≤ 1 - c₀ / 2 := by
    have e1 : X (t + m) θ = (tm^[m] y).2.1 + (X (t + m) θ - (tm^[m] y).2.1) := by ring
    rw [e1]; exact (abs_add_le _ _).trans (by linarith)
  have D0 := O.DD_pos (t + m) θ
  have d0 := O.DD_pos t θ
  have lo := Lo _ _ xs
  have t1 := (Ta θ θ t hg (by rw [sub_self, abs_zero, zero_mul]; norm_num)).1
  have t2 := (Ta θ θ (t + m) g (by rw [sub_self, abs_zero, zero_mul]; norm_num)).1
  have t3 := (Ta θ θ' (t + m) g (hθ.trans q2)).2.1
  set p := pt t θ with hp
  set w := y - p with hw
  set d := DD t θ
  set D := DD (t + m) θ
  have yw : y = p + w := by rw [hw]; abel
  have wn : ‖w‖ ≤ e := by rw [hw, ← dist_eq_norm, dist_comm]; exact hd
  have pn : ‖p‖ ≤ 5 := (box_norm (hg.2 t le_rfl)).trans (by norm_num)
  have wq : ‖w‖ ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (norm_nonneg _) wn 2
  have k1 := Tt p w pn (wn.trans q3)
  have k2 := (Tg p w pn (wn.trans q3)).1
  rw [← yw] at k1 k2
  rw [O.iter_pt] at k1
  have k3 : |dGi p w| ≤ γ + G * e ^ 2 := by
    have e1 : dGi p w = (Gi y - Iv θ) - (Gi y - Gi p - dGi p w) := by
      rw [hp, O.Gi_pt]; ring
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add hγ (k2.trans (mul_le_mul_of_nonneg_left wq G0.le)))
  have di : 0 < d⁻¹ := inv_pos.2 d0
  have hu : dtmN m p (d⁻¹ • dpt t θ) = d⁻¹ • dpt (t + m) θ := by
    rw [A6.dpt_add]; exact smul_dtmN m d⁻¹ p (dpt t θ)
  have dD : d ≤ D := O.DD_mono (by omega) θ
  have k6 : 1 ≤ D / d := (one_le_div d0).2 dD
  obtain ⟨k4, k7, k8⟩ := vecs ha hB d0 D0 t1 t2 (by rw [mid_dpt]; exact lo)
  rw [← hu] at k7 k8
  have k5 : |dGi p (d⁻¹ • dpt t θ)| ≤ 9 / 8 / d := dG_small t θ
  have k9 : (tm^[m] y - pt (t + m) θ').2.1 = 0 := by
    change (tm^[m] y).2.1 - (pt (t + m) θ').2.1 = 0
    rw [hX, sub_self]
  have k10 : ‖tm^[m] y - pt (t + m) θ' - (dtmN m p w - ((θ' - θ) * d) •
      dtmN m p (d⁻¹ • dpt t θ))‖ ≤ T * e ^ 2 + B * (K₀ * e) ^ 2 := by
    have e1 : ((θ' - θ) * d) • dtmN m p (d⁻¹ • dpt t θ) = (θ' - θ) • dpt (t + m) θ := by
      rw [hu, smul_smul, mul_assoc, mul_inv_cancel₀ d0.ne', mul_one]
    have e2 : tm^[m] y - pt (t + m) θ' - (dtmN m p w - (θ' - θ) • dpt (t + m) θ) =
        (tm^[m] y - pt (t + m) θ - dtmN m p w) -
          (pt (t + m) θ' - pt (t + m) θ - (θ' - θ) • dpt (t + m) θ) := by abel
    rw [e1, e2]
    refine (norm_sub_le _ _).trans (add_le_add
      (k1.trans (mul_le_mul_of_nonneg_left wq T0.le)) (t3.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hθ 2) B0.le)))
  have fin := Cx p w (d⁻¹ • dpt t θ) (tm^[m] y - pt (t + m) θ') ((θ' - θ) * d) (D / d) e
    (γ + G * e ^ 2) (9 / 8 / d) (T * e ^ 2 + B * (K₀ * e) ^ 2)
    (fun i hi => by rw [hp, O.iter_pt]; exact g.2 _ (by omega)) wn k3 k4 k5 k6 k7 k8 k9 k10
  rw [dist_comm, dist_eq_norm]
  exact fin.trans (finish d0 k6 e0 γ0 C₁0 C0 G0 T0 B0 (by
    have := O.DD_pow t m θ
    linarith))

end H2
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace H2

theorem contraction (c₀ : ℝ) (h0 : 0 < c₀) (h1 : c₀ < 1) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ m : ℕ, 1 ≤ m →
    ∃ K e₀ : ℝ, 1 ≤ K ∧ 0 < e₀ ∧ ∀ (θ : ℝ) (t : ℕ) (y : V3) (e γ : ℝ),
    25 / 169 ≤ Real.sin θ ^ 2 → Good θ t →
    (∀ i ≤ m, tm^[i] y ∈ Box 3) → |(tm^[m] y).2.1| ≤ 1 - c₀ → dist (pt t θ) y ≤ e → e ≤ e₀ →
    |Gi y - Iv θ| ≤ γ → ∃ θ' : ℝ, |θ' - θ| * DD (t + m) θ ≤ K * e ∧ Good θ' (t + m) ∧
      (∀ i ≤ m, dist (pt (t + i) θ') (tm^[i] y) ≤ K * e) ∧
      dist (pt (t + m) θ') (tm^[m] y) ≤
        C₁ * e * (Real.sqrt 2)⁻¹ ^ m + K * (γ + e ^ 2 + e / DD t θ) := by
  obtain ⟨C₁, hC, B⟩ := bound c₀ h0 h1
  refine ⟨C₁, hC, fun m hm => ?_⟩
  obtain ⟨K₀, e₁, hK₀, he₁, A⟩ := exist c₀ h0 h1 m hm
  obtain ⟨K, e₂, hK, he₂, B⟩ := B m hm K₀ hK₀
  refine ⟨max K₀ K, min e₁ e₂, le_max_of_le_left hK₀, lt_min he₁ he₂, ?_⟩
  intro θ t y e γ a1 a2 a3 a4 a5 a6 a7
  have e0 : 0 ≤ e := dist_nonneg.trans a5
  have g0 : 0 ≤ γ := (abs_nonneg _).trans a7
  obtain ⟨θ', b1, b2, b3, b4⟩ := A θ t y e a1 a2 a3 a4 a5 (a6.trans (min_le_left _ _))
  have b5 := B θ θ' t y e γ a1 a2 a3 a4 a5 (a6.trans (min_le_right _ _)) a7 b1 b2
  have m1 : K₀ * e ≤ max K₀ K * e := mul_le_mul_of_nonneg_right (le_max_left _ _) e0
  have d := O.DD_pos t θ
  have m2 : K * (γ + e ^ 2 + e / DD t θ) ≤ max K₀ K * (γ + e ^ 2 + e / DD t θ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  exact ⟨θ', b2.trans m1, b3, fun i hi => (b4 i hi).trans m1, b5.trans (by linarith)⟩

end H2
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open Finset
namespace QX

namespace K0

/-- One more term of the geometric series. -/
lemma geo_step {C' K D v w d e u : ℝ} (hD : 0 < D) (hC : 1 ≤ C') (hK : 0 ≤ K) (hu : 0 ≤ u)
    (hd : 0 ≤ d) (hstep : d * e ≤ K) (hvD : D ≤ C' * v) (hve : v ≤ Real.sqrt 2 * e * u)
    (hw : w * D ≤ 5 * C' * K * (1 - u)) :
    (d + w) * D ≤ 5 * C' * K * (1 - u * (Real.sqrt 2)⁻¹) := by
  have s := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have s0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have si : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    rw [inv_eq_one_div, div_eq_div_iff s0.ne' (by norm_num)]; linarith
  have s2 : Real.sqrt 2 ≤ 1.42 := by nlinarith
  have C0 : 0 ≤ C' := by linarith
  have h1 : d * D ≤ C' * (Real.sqrt 2 * u) * K := by
    calc d * D ≤ d * (C' * (Real.sqrt 2 * e * u)) :=
          mul_le_mul_of_nonneg_left (hvD.trans (mul_le_mul_of_nonneg_left hve C0)) hd
      _ = C' * (Real.sqrt 2 * u) * (d * e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hstep (by positivity)
  have h2 : 0 ≤ C' * K * u := by positivity
  have h3 : Real.sqrt 2 ≤ 5 * (1 - Real.sqrt 2 / 2) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 h2
  rw [si]
  nlinarith

theorem geo (C' K c : ℝ) (hC : 1 ≤ C') (hK : 0 ≤ K) (hs : 8 * C' * K ≤ c) (q : ℕ) (x : ℕ → ℝ)
    (T : ℕ → ℕ) (Δ : ℕ → ℝ → ℝ) (hT : ∀ l < q, T l < T (l + 1)) (hpos : ∀ n y, 0 < Δ n y)
    (hdbl : ∀ n j y, Δ n y * Real.sqrt 2 ^ j ≤ Real.sqrt 2 * Δ (n + j) y)
    (hstab : ∀ l ≤ q, ∀ y, |y - x l| * Δ (T l) (x l) ≤ c → Δ (T l) (x l) ≤ C' * Δ (T l) y)
    (hstep : ∀ l < q, |x (l + 1) - x l| * Δ (T l) (x l) ≤ K) :
    ∀ l i, l ≤ i → i ≤ q → |x i - x l| * Δ (T l) (x l) ≤ 8 * C' * K := by
  have s := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have s0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have s1 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have C0 : 0 ≤ C' := by linarith
  have CK : 0 ≤ C' * K := mul_nonneg C0 hK
  have hTn : ∀ l n, l + n ≤ q → T l + n ≤ T (l + n) := by
    intro l n
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hT (l + n) (by omega)
      have e : l + (n + 1) = l + n + 1 := rfl
      rw [e]; omega
  have weak : ∀ n : ℕ, 5 * C' * K * (1 - (Real.sqrt 2)⁻¹ ^ n) ≤ 8 * C' * K := by
    intro n
    have : 0 ≤ (Real.sqrt 2)⁻¹ ^ n := by positivity
    nlinarith [mul_nonneg CK this]
  have key : ∀ l n, l + n ≤ q →
      |x (l + n) - x l| * Δ (T l) (x l) ≤ 5 * C' * K * (1 - (Real.sqrt 2)⁻¹ ^ n) := by
    intro l n
    induction n with
    | zero =>
      intro _
      rw [add_zero, sub_self, abs_zero, zero_mul, pow_zero, sub_self, mul_zero]
    | succ n ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hstab l (by omega) (x (l + n)) ((h1.trans (weak n)).trans hs)
      have h3 := hstep (l + n) (by omega)
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hTn l n (by omega))
      have h4 := hdbl (T l) (n + j) (x (l + n))
      rw [← add_assoc, ← hj] at h4
      have p1 := hpos (T l) (x (l + n))
      have h5 : Δ (T l) (x (l + n)) ≤
          Real.sqrt 2 * Δ (T (l + n)) (x (l + n)) * (Real.sqrt 2)⁻¹ ^ n := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos s0 n)]
        refine le_trans ?_ h4
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s1 (Nat.le_add_right n j)) p1.le
      have h6 := geo_step (hpos (T l) (x l)) hC hK
        (by positivity : 0 ≤ (Real.sqrt 2)⁻¹ ^ n) (abs_nonneg _) h3 h2 h5 h1
      rw [pow_succ]
      refine le_trans ?_ h6
      refine mul_le_mul_of_nonneg_right ?_ (hpos _ _).le
      exact abs_sub_le (x (l + (n + 1))) (x (l + n)) (x l)
  intro l i hl hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
  exact (key l n hi).trans (weak n)

end K0

namespace H3

/-- The checkpoints up to a given good index. -/
lemma chain (P : ℕ → Prop) (m₀ m j : ℕ) (hP : ∀ a, a + m₀ ≤ j → ∃ i < m₀, P (a + i)) :
    ∀ i, m ≤ i → i ≤ j → P i → ∃ (n : ℕ) (c : ℕ → ℕ), 1 ≤ n ∧ c 0 = 0 ∧ c n = i ∧
      ∀ l < n, c l + m ≤ c (l + 1) ∧ c (l + 1) ≤ c l + (2 * m + m₀) ∧ P (c (l + 1)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hm hj hi
    by_cases h : i ≤ 2 * m + m₀
    · refine ⟨1, fun l => if l = 0 then 0 else i, le_rfl, rfl, rfl, fun l hl => ?_⟩
      obtain rfl : l = 0 := by omega
      simp only [zero_add, one_ne_zero, if_true, if_false]
      exact ⟨hm, h, hi⟩
    · obtain ⟨k, hk, hPk⟩ := hP (i - m - m₀) (by omega)
      obtain ⟨n, c, hn, hc0, hcn, hc⟩ := ih (i - m - m₀ + k) (by omega) (by omega) (by omega) hPk
      refine ⟨n + 1, fun l => if l ≤ n then c l else i, by omega, ?_, ?_, fun l hl => ?_⟩
      · simp only [Nat.zero_le, if_true]; exact hc0
      · simp only [Nat.not_succ_le_self, if_false]
      · by_cases hln : l = n
        · subst hln
          simp only [le_refl, if_true, Nat.not_succ_le_self, if_false]
          rw [hcn]; exact ⟨by omega, by omega, hi⟩
        · have a1 : l ≤ n := by omega
          have a2 : l + 1 ≤ n := by omega
          simp only [a1, a2, if_true]
          exact hc l (by omega)

theorem checkpoints (P : ℕ → Prop) (m₀ m j : ℕ) (h1 : 1 ≤ m₀) (hj : m + m₀ ≤ j)
    (hP : ∀ a, a + m₀ ≤ j → ∃ i < m₀, P (a + i)) : ∃ (n : ℕ) (c : ℕ → ℕ), 1 ≤ n ∧ c 0 = 0 ∧
      (∀ l < n, c l + m ≤ c (l + 1) ∧ c (l + 1) ≤ c l + (2 * m + m₀) ∧ P (c (l + 1))) ∧
      c n < j ∧ j ≤ c n + m₀ := by
  obtain ⟨k, hk, hPk⟩ := hP (j - m₀) (by omega)
  obtain ⟨n, c, hn, hc0, hcn, hc⟩ := chain P m₀ m j hP (j - m₀ + k) (by omega) (by omega) hPk
  exact ⟨n, c, hn, hc0, hc, by omega, by omega⟩

end H3
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace K0

theorem drift : ∃ C₂ e₀ : ℝ, 1 ≤ C₂ ∧ 0 < e₀ ∧ ∀ (q : ℕ) (x : ℕ → ℝ) (T : ℕ → ℕ) (e : ℝ),
    0 ≤ e → e ≤ e₀ → (∀ l < q, T l < T (l + 1)) → (∀ l ≤ q, Good (x l) (T l)) →
    (∀ l < q, |x (l + 1) - x l| * DD (T l) (x l) ≤ e) → ∀ l i, l ≤ i → i ≤ q →
      |x i - x l| * DD (T l) (x l) ≤ C₂ * e ∧
      ∀ n ≤ T l, dist (pt n (x i)) (pt n (x l)) ≤ C₂ * e * (DD n (x l) / DD (T l) (x l)) := by
  obtain ⟨c, C', hc, hc1, hC', D⟩ := A7.Dcmp 4
  obtain ⟨C, hC, P⟩ := A7.real 4
  have h8 : 0 < 8 * C' := by linarith
  refine ⟨C * (8 * C'), c / (8 * C'), by nlinarith, div_pos hc h8, ?_⟩
  intro q x T e e0 e1 hT hg hst l i hl hi
  have hs : 8 * C' * e ≤ c := by
    have := (le_div_iff₀ h8).1 e1
    linarith
  have G := geo C' e c hC' e0 hs q x T DD hT O.DD_pos O.DD_pow
    (fun l hl y hy => (D (x l) y (T l) (hg l hl) hy).1) hst l i hl hi
  have p8 : 0 ≤ 8 * C' * e := by positivity
  refine ⟨by nlinarith, fun n hn => ?_⟩
  have dn := O.DD_pos n (x l)
  have dT := O.DD_pos (T l) (x l)
  have a0 := abs_nonneg (x i - x l)
  have m1 : |x i - x l| * DD n (x l) ≤ |x i - x l| * DD (T l) (x l) :=
    mul_le_mul_of_nonneg_left (O.DD_mono hn _) a0
  have h1 := P (x l) (x i) n (O.good_mono le_rfl hn (hg l (hl.trans hi))) (by linarith)
  refine h1.trans ?_
  have h2 : |x i - x l| * DD n (x l) ≤ 8 * C' * e * (DD n (x l) / DD (T l) (x l)) := by
    rw [mul_div_assoc', le_div_iff₀ dT]
    nlinarith
  calc C * (|x i - x l| * DD n (x l)) ≤ C * (8 * C' * e * (DD n (x l) / DD (T l) (x l))) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = _ := by ring

end K0
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open Finset
namespace QX

namespace H3

lemma fin_max (f : ℕ → ℝ) (n : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ r ≤ n, f r ≤ M := by
  induction n with
  | zero =>
    refine ⟨max 1 (f 0), le_max_left _ _, fun r hr => ?_⟩
    obtain rfl : r = 0 := by omega
    exact le_max_right _ _
  | succ n ih =>
    obtain ⟨M, h1, h2⟩ := ih
    refine ⟨max M (f (n + 1)), le_max_of_le_left h1, fun r hr => ?_⟩
    rcases Nat.lt_or_ge n r with h | h
    · obtain rfl : r = n + 1 := by omega
      exact le_max_right _ _
    · exact le_max_of_le_left (h2 r h)

lemma fin_min (f : ℕ → ℝ) (hf : ∀ r, 0 < f r) (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ r ≤ n, δ ≤ f r := by
  obtain ⟨M, h1, h2⟩ := fin_max (fun r => (f r)⁻¹) n
  exact ⟨M⁻¹, by positivity, fun r hr => inv_le_of_inv_le₀ (hf r) (h2 r hr)⟩

lemma le_F (t : ℕ) : (t : ℝ) ≤ F t := by
  unfold F
  have := Nat.le_fib_add_one (t + 1)
  exact_mod_cast (by omega : t ≤ Nat.fib (t + 1))

/-- `contraction` with the constants of all lengths up to `N`. -/
lemma contr_unif (c₀ : ℝ) (h0 : 0 < c₀) (h1 : c₀ < 1) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ N : ℕ,
    ∃ K e₀ : ℝ, 1 ≤ K ∧ 0 < e₀ ∧ ∀ m : ℕ, 1 ≤ m → m ≤ N → ∀ (θ : ℝ) (t : ℕ) (y : V3) (e γ : ℝ),
    25 / 169 ≤ Real.sin θ ^ 2 → Good θ t →
    (∀ i ≤ m, tm^[i] y ∈ Box 3) → |(tm^[m] y).2.1| ≤ 1 - c₀ → dist (pt t θ) y ≤ e → e ≤ e₀ →
    |Gi y - Iv θ| ≤ γ → ∃ θ' : ℝ, |θ' - θ| * DD (t + m) θ ≤ K * e ∧ Good θ' (t + m) ∧
      (∀ i ≤ m, dist (pt (t + i) θ') (tm^[i] y) ≤ K * e) ∧
      dist (pt (t + m) θ') (tm^[m] y) ≤
        C₁ * e * (Real.sqrt 2)⁻¹ ^ m + K * (γ + e ^ 2 + e / DD t θ) := by
  obtain ⟨C₁, hC, H⟩ := H2.contraction c₀ h0 h1
  refine ⟨C₁, hC, fun N => ?_⟩
  choose K e₀ hK he H using fun m : ℕ => H (m + 1) (Nat.le_add_left 1 m)
  obtain ⟨M, hM1, hM⟩ := fin_max K N
  obtain ⟨δ, hδ, hδ'⟩ := fin_min e₀ he N
  refine ⟨M, δ, hM1, hδ, fun m hm hmN θ t y e γ a1 a2 a3 a4 a5 a6 a7 => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e0 : 0 ≤ e := dist_nonneg.trans a5
  have g0 : 0 ≤ γ := (abs_nonneg _).trans a7
  obtain ⟨θ', b1, b2, b3, b4⟩ := H k θ t y e γ a1 a2 a3 a4 a5 (a6.trans (hδ' k (by omega))) a7
  have k1 := hM k (by omega)
  have m1 : K k * e ≤ M * e := mul_le_mul_of_nonneg_right k1 e0
  have d := O.DD_pos t θ
  have m2 : K k * (γ + e ^ 2 + e / DD t θ) ≤ M * (γ + e ^ 2 + e / DD t θ) :=
    mul_le_mul_of_nonneg_right k1 (by positivity)
  exact ⟨θ', b1.trans m1, b2, fun i hi => (b3 i hi).trans m1, b4.trans (by linarith)⟩

/-- The four error terms. -/
lemma four {C₁ C' K e₁ g D q : ℝ} (hC : 1 ≤ C') (hK : 1 ≤ K) (he : 0 < e₁)
    (hq : C₁ * (5 / 4) * q ≤ 1 / (16 * C')) (h1 : e₁ ≤ 1 / (25 * C' * K))
    (hg : g ≤ e₁ / (16 * C' * K)) (hD : 20 * K * C' ≤ D) :
    C₁ * (5 / 4 * e₁) * q + K * (g + (5 / 4 * e₁) ^ 2 + 5 / 4 * e₁ / D) ≤ e₁ / (4 * C') := by
  have c0 : 0 < C' := by linarith
  have k0 : 0 < K := by linarith
  have d0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have t1 : C₁ * (5 / 4 * e₁) * q ≤ e₁ / (16 * C') := by
    have := mul_le_mul_of_nonneg_left hq he.le
    calc C₁ * (5 / 4 * e₁) * q = e₁ * (C₁ * (5 / 4) * q) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have t2 : K * g ≤ e₁ / (16 * C') := by
    have := mul_le_mul_of_nonneg_left hg k0.le
    refine this.trans (le_of_eq ?_)
    field_simp
  have t3 : K * (5 / 4 * e₁) ^ 2 ≤ e₁ / (16 * C') := by
    rw [le_div_iff₀ (by positivity)] at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 he.le]
  have t4 : K * (5 / 4 * e₁ / D) ≤ e₁ / (16 * C') := by
    rw [mul_div_assoc', div_le_div_iff₀ d0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hD he.le]
  have e : e₁ / (4 * C') = 4 * (e₁ / (16 * C')) := by field_simp; norm_num
  rw [e, mul_add, mul_add]; linarith

theorem step (c₀ C' : ℝ) (m₀ : ℕ) (h0 : 0 < c₀) (h1 : c₀ < 1) (hC : 1 ≤ C') :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ K es : ℝ, 1 ≤ K ∧ 0 < es ∧ ∀ e₁ : ℝ, 0 < e₁ → e₁ ≤ es →
    ∃ g₁ : ℝ, 0 < g₁ ∧ ∃ t₀ : ℕ, ∀ (r : ℕ), m ≤ r → r ≤ 2 * m + m₀ → ∀ (θ : ℝ) (t : ℕ) (y : V3),
    t₀ ≤ t → Good θ t → (∀ i ≤ r, tm^[i] y ∈ Box 3) → |(tm^[r] y).2.1| ≤ 1 - c₀ →
    dist (pt t θ) y ≤ 5 / 4 * e₁ → |Gi y - Iv θ| ≤ g₁ →
    ∃ θ' : ℝ, |θ' - θ| * DD (t + r) θ ≤ K * e₁ ∧ Good θ' (t + r) ∧
      (∀ i ≤ r, dist (pt (t + i) θ') (tm^[i] y) ≤ K * e₁) ∧
      dist (pt (t + r) θ') (tm^[r] y) ≤ e₁ / (4 * C') := by
  obtain ⟨C₁, hC₁, H⟩ := contr_unif c₀ h0 h1
  obtain ⟨ks, hks⟩ := A1.kstar
  have c0 : 0 < C' := by linarith
  have c1 : 0 < C₁ := by linarith
  have s := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have s0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have s1 : (1 : ℝ) < Real.sqrt 2 := by nlinarith
  have q0 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  have q1 : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ s1
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
    (show 0 < 1 / (16 * C') / (C₁ * (5 / 4)) by positivity) q1
  have hq : ∀ r, m + 1 ≤ r → C₁ * (5 / 4) * (Real.sqrt 2)⁻¹ ^ r ≤ 1 / (16 * C') := by
    intro r hr
    have h2 : (Real.sqrt 2)⁻¹ ^ r ≤ (Real.sqrt 2)⁻¹ ^ m := pow_le_pow_of_le_one q0 q1.le (by omega)
    have h3 := (lt_div_iff₀ (by positivity)).1 (lt_of_le_of_lt h2 hm)
    linarith
  obtain ⟨K, e₀, hK, he₀, H⟩ := H (2 * (m + 1) + m₀)
  have k0 : 0 < K := by linarith
  refine ⟨m + 1, by omega, 5 / 4 * K, min (4 / 5 * e₀) (1 / (25 * C' * K)), by linarith,
    lt_min (by positivity) (by positivity), fun e₁ he₁ hes => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (20 * K * C')
  refine ⟨e₁ / (16 * C' * K), by positivity, max ks n, ?_⟩
  intro r hr hr' θ t y ht hg hb hx hd hG
  have a1 := hks θ t ((le_max_left _ _).trans ht) hg
  have a2 := hes.trans (min_le_left _ _)
  obtain ⟨θ', b1, b2, b3, b4⟩ := H r (by omega) hr' θ t y (5 / 4 * e₁) (e₁ / (16 * C' * K))
    a1 hg hb hx hd (by linarith) hG
  have eK : K * (5 / 4 * e₁) = 5 / 4 * K * e₁ := by ring
  rw [eK] at b1 b3
  refine ⟨θ', b1, b2, b3, b4.trans ?_⟩
  refine four hC hK he₁ (hq r hr) (hes.trans (min_le_right _ _)) le_rfl ?_
  have : (n : ℝ) ≤ t := by exact_mod_cast (le_max_right ks n).trans ht
  linarith [le_F t, O.F_le_DD t θ]

end H3
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open Finset
namespace QX

namespace H3

/-- What `run` claims about the step `l`. -/
def RunStep (C' K e₁ : ℝ) (t : ℕ) (y : V3) (c : ℕ → ℕ) (u v : ℝ) (l : ℕ) : Prop :=
  |v - u| * DD (t + c l) u ≤ K * e₁ ∧ Good v (t + c (l + 1)) ∧
    (∀ i, c l ≤ i → i ≤ c (l + 1) → dist (pt (t + i) v) (tm^[i] y) ≤ K * e₁) ∧
    dist (pt (t + c (l + 1)) v) (tm^[c (l + 1)] y) ≤ e₁ / (4 * C')

lemma run_mono {c : ℕ → ℕ} {n m : ℕ} (h : ∀ l < n, c l + m ≤ c (l + 1)) :
    ∀ k ≤ n, ∀ l ≤ k, c l ≤ c k := by
  intro k
  induction k with
  | zero => intro _ l hl; obtain rfl : l = 0 := by omega
            exact le_rfl
  | succ k ih =>
    intro hk l hl
    have h1 := h k (by omega)
    by_cases e : l = k + 1
    · rw [e]
    · have h2 := ih (by omega) l (by omega)
      omega

lemma run_natF (t : ℕ) : (t : ℝ) ≤ F t := by
  unfold F
  have := Nat.le_fib_add_one (t + 1)
  exact_mod_cast (by omega : t ≤ Nat.fib (t + 1))

/-- The invariant moves little: from a drift bound at the first level. -/
lemma run_Iv {θ θ' B g : ℝ} {t : ℕ} (hB : |θ' - θ| * DD t θ ≤ B) (hg : 0 < g)
    (ht : 9 / 8 * B / g ≤ t) : |Iv θ - Iv θ'| ≤ g := by
  have h1 := O.dist_Iv θ θ'
  rw [abs_sub_comm θ θ'] at h1
  rw [div_le_iff₀ hg] at ht
  have h2 := (run_natF t).trans (O.F_le_DD t θ)
  have d := O.DD_pos t θ
  have a := abs_nonneg (θ' - θ)
  have h3 : 9 / 8 * |θ' - θ| * DD t θ ≤ g * DD t θ := by
    have := mul_le_mul_of_nonneg_right h2 hg.le
    linarith
  exact h1.trans (le_of_mul_le_mul_right h3 d)

theorem run (c₀ C' : ℝ) (m₀ : ℕ) (h0 : 0 < c₀) (h1 : c₀ < 1) (hC : 1 ≤ C') :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ K es : ℝ, 1 ≤ K ∧ 0 < es ∧ ∀ e₁ : ℝ, 0 < e₁ → e₁ ≤ es →
    ∃ g₁ : ℝ, 0 < g₁ ∧ ∃ t₀ : ℕ, ∀ (θ : ℝ) (t : ℕ) (y : V3) (n : ℕ) (c : ℕ → ℕ),
    t₀ ≤ t → Good θ t → c 0 = 0 →
    (∀ l < n, c l + m ≤ c (l + 1) ∧ c (l + 1) ≤ c l + (2 * m + m₀) ∧
      |(tm^[c (l + 1)] y).2.1| ≤ 1 - c₀) →
    (∀ i ≤ c n, tm^[i] y ∈ Box 3) → dist (pt t θ) y ≤ 5 / 4 * e₁ → |Gi y - Iv θ| ≤ g₁ →
    ∃ x : ℕ → ℝ, x 0 = θ ∧ ∀ l < n, |x (l + 1) - x l| * DD (t + c l) (x l) ≤ K * e₁ ∧
      Good (x (l + 1)) (t + c (l + 1)) ∧
      (∀ i, c l ≤ i → i ≤ c (l + 1) → dist (pt (t + i) (x (l + 1))) (tm^[i] y) ≤ K * e₁) ∧
      dist (pt (t + c (l + 1)) (x (l + 1))) (tm^[c (l + 1)] y) ≤ e₁ / (4 * C') := by
  obtain ⟨m, hm, K, es, hK, hes, S⟩ := step c₀ C' m₀ h0 h1 hC
  obtain ⟨C₂, ed, hC₂, hed, Dr⟩ := K0.drift
  have k0 : 0 < K := by linarith
  have c0 : 0 < C' := by linarith
  refine ⟨m, hm, K, min es (ed / K), hK, lt_min hes (by positivity), fun e₁ he₁ hle => ?_⟩
  obtain ⟨g, hg, ts, S⟩ := S e₁ he₁ (hle.trans (min_le_left _ _))
  have hKe : K * e₁ ≤ ed := by
    have := hle.trans (min_le_right _ _)
    rw [le_div_iff₀ k0] at this; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (9 / 8 * (C₂ * (K * e₁)) / (g / 2))
  refine ⟨g / 2, by positivity, max ts N, ?_⟩
  intro θ t y n c ht hgood hc0 hc hb hd hG
  have cm := run_mono (fun l hl => (hc l hl).1)
  suffices H : ∀ k ≤ n, ∃ x : ℕ → ℝ, x 0 = θ ∧
      ∀ l < k, RunStep C' K e₁ t y c (x l) (x (l + 1)) l from H n le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun _ => θ, rfl, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
  | succ k ih =>
    intro hk
    obtain ⟨x, hx0, hx⟩ := ih (by omega)
    have gd : ∀ l ≤ k, Good (x l) (t + c l) := by
      intro l hl
      cases l with
      | zero => rw [hx0, hc0]; exact hgood
      | succ l => exact (hx l (by omega)).2.1
    have cl : dist (pt (t + c k) (x k)) (tm^[c k] y) ≤ 5 / 4 * e₁ := by
      cases k with
      | zero => rw [hx0, hc0]; exact hd
      | succ k =>
        refine (hx k (by omega)).2.2.2.trans ?_
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hC he₁.le]
    have dr := (Dr k x (fun i => t + c i) (K * e₁) (by positivity) hKe
      (fun l hl => by have := (hc l (by omega)).1; show t + c l < t + c (l + 1); omega)
      gd (fun l hl => (hx l hl).1) 0 k (Nat.zero_le k) le_rfl).1
    simp only [hx0, hc0, add_zero] at dr
    have iv := run_Iv dr (by positivity : 0 < g / 2)
      (hN.trans (by exact_mod_cast (le_max_right ts N).trans ht))
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show c k ≤ c (k + 1) by
      have := (hc k (by omega)).1; omega)
    have hck := hc k (by omega)
    have it : ∀ i, tm^[i] (tm^[c k] y) = tm^[c k + i] y := fun i => by
      rw [← Function.iterate_add_apply, add_comm]
    obtain ⟨θ', b1, b2, b3, b4⟩ := S r (by omega) (by omega) (x k) (t + c k) (tm^[c k] y)
      (by have := (le_max_left ts N).trans ht; omega) (gd k le_rfl)
      (fun i hi => by rw [it]; exact hb _ (by have := cm n le_rfl (k + 1) hk; omega))
      (by rw [it, ← hr]; exact hck.2.2) cl
      (by
        rw [O.Gi_iter]
        have := abs_sub_le (Gi y) (Iv θ) (Iv (x k))
        linarith)
    refine ⟨Function.update x (k + 1) θ', ?_, fun l hl => ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact hx0
    · by_cases e : l = k
      · subst e
        rw [Function.update_self, Function.update_of_ne (by omega)]
        refine ⟨?_, ?_, fun i h1 h2 => ?_, ?_⟩
        · refine le_trans (mul_le_mul_of_nonneg_left (O.DD_mono ?_ _) (abs_nonneg _)) b1
          exact Nat.le_add_right _ _
        · rw [hr, ← add_assoc]; exact b2
        · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
          have := b3 a (by omega)
          rw [it, add_assoc] at this; exact this
        · rw [it, ← hr, add_assoc, ← hr] at b4; exact b4
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hx l (by omega)

end H3
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open Finset
namespace QX

namespace H3

lemma between (c : ℕ → ℕ) (hc0 : c 0 = 0) (n i : ℕ) (hn : 1 ≤ n) (hi : i ≤ c n) :
    ∃ l < n, c l ≤ i ∧ i ≤ c (l + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : c n ≤ i
    · exact ⟨n, by omega, h, hi⟩
    · by_cases hn0 : n = 0
      · subst hn0; omega
      · obtain ⟨l, h1, h2⟩ := ih (by omega) (by omega)
        exact ⟨l, by omega, h2⟩

lemma norm_box {R : ℝ} {p : V3} (h : p ∈ Box R) : ‖p‖ ≤ R := by
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact max_le h.1 (max_le h.2.1 h.2.2.1)

/-- A point of the orbit within 1 of `Box 3` is in `Box 4`. -/
lemma near_box {k : ℕ} {θ : ℝ} {q : V3} (hq : q ∈ Box 3) (hd : dist (pt k θ) q ≤ 1)
    (h0 : pt 0 θ ∈ Box 4) : pt k θ ∈ Box 4 := by
  have h1 : ‖pt k θ‖ ≤ 4 := by
    have h2 := norm_box hq
    rw [dist_eq_norm] at hd
    have h3 := norm_add_le (pt k θ - q) q
    rw [sub_add_cancel] at h3; linarith
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at h1
  refine ⟨h1.1, h1.2.1, h1.2.2, ?_⟩
  have h4 := h0.2.2.2
  rw [O.Gi_pt] at h4 ⊢
  exact h4

lemma Gi_near {C : ℝ} (H : ∀ p w : V3, ‖p‖ ≤ 5 → ‖w‖ ≤ 1 →
    |Gi (p + w) - Gi p - dGi p w| ≤ C * ‖w‖ ^ 2 ∧ |Gi (p + w) - Gi p| ≤ C * ‖w‖)
    {a y : V3} (hy : y ∈ Box 3) (hd : dist y a ≤ 1) : |Gi y - Gi a| ≤ C * dist y a := by
  rw [dist_eq_norm] at hd ⊢
  have h1 : ‖a‖ ≤ 5 := by
    have h2 := norm_box hy
    have h3 := norm_sub_le y (y - a)
    rw [sub_sub_cancel] at h3; linarith
  have := (H a (y - a) h1 hd).2
  rwa [add_sub_cancel] at this

theorem gluing (C₃ : ℝ) (h3 : 0 ≤ C₃) : ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ ε : ℝ, 0 < ε →
    ∃ e₁ : ℝ, 0 < e₁ ∧ C₂ * e₁ ≤ ε ∧ ∃ η : ℝ, 0 < η ∧ η ≤ e₁ ∧ ∃ j₀ t₀ : ℕ,
    ∀ (a : V3) (θ : ℝ) (t : ℕ) (y : V3) (j : ℕ), t₀ ≤ t → j₀ ≤ j → Good θ t →
    dist (pt t θ) a ≤ e₁ → |Iv θ - Gi a| ≤ C₃ * η → (∀ i ≤ j, tm^[i] y ∈ Box 3) →
    dist y a ≤ η → dist (tm^[j] y) a ≤ η →
    ∃ θ' : ℝ, |θ' - θ| * DD t θ ≤ C₂ * e₁ ∧ Good θ' (t + j) ∧
      (∀ i ≤ j, dist (pt (t + i) θ') (tm^[i] y) ≤ ε) ∧ dist (pt (t + j) θ') a ≤ e₁ := by
  obtain ⟨m₀, hm₀, c₀, h0, h1, GI⟩ := A2.good_index
  obtain ⟨C', hC', Lp⟩ := H1.lip m₀
  obtain ⟨m, hm, K, es, hK, hes, R⟩ := run c₀ C' m₀ h0 h1 hC'
  obtain ⟨Cd, ed, hCd, hed, Dr⟩ := K0.drift
  obtain ⟨CG, hCG, TG⟩ := H1.taylor_G
  have k0 : 0 < K := by linarith
  have c0 : 0 < C' := by linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = (Cd + 1) * K := ⟨_, rfl⟩
  have C21 : 1 ≤ C₂ := by rw [hC₂]; nlinarith
  have C20 : 0 < C₂ := by linarith
  refine ⟨C₂, C21, fun ε hε => ?_⟩
  obtain ⟨e₁, he⟩ : ∃ e₁, e₁ = min (min es (ed / K)) (min ε 1 / C₂) := ⟨_, rfl⟩
  have e0 : 0 < e₁ := by
    rw [he]; exact lt_min (lt_min hes (by positivity)) (div_pos (lt_min hε one_pos) C20)
  have e1 : e₁ ≤ es := by rw [he]; exact (min_le_left _ _).trans (min_le_left _ _)
  have e2 : K * e₁ ≤ ed := by
    have : e₁ ≤ ed / K := by rw [he]; exact (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ k0] at this; linarith
  have e3 : C₂ * e₁ ≤ min ε 1 := by
    have : e₁ ≤ min ε 1 / C₂ := by rw [he]; exact min_le_right _ _
    rw [le_div_iff₀ C20] at this; linarith
  have e4 : e₁ ≤ 1 := by nlinarith [e3.trans (min_le_right ε 1)]
  obtain ⟨g₁, hg₁, t₀, R⟩ := R e₁ e0 e1
  obtain ⟨η, hη⟩ : ∃ η, η = min (e₁ / 4) (g₁ / (CG + C₃)) := ⟨_, rfl⟩
  have cg : 0 < CG + C₃ := by linarith
  have n0 : 0 < η := by rw [hη]; exact lt_min (by positivity) (by positivity)
  have n1 : η ≤ e₁ / 4 := by rw [hη]; exact min_le_left _ _
  have n2 : (CG + C₃) * η ≤ g₁ := by
    have : η ≤ g₁ / (CG + C₃) := by rw [hη]; exact min_le_right _ _
    rw [le_div_iff₀ cg] at this; linarith
  refine ⟨e₁, e0, e3.trans (min_le_left _ _), η, n0, by linarith, m + m₀, t₀, ?_⟩
  intro a θ t y j ht hj hgood hd hI hb hya hja
  obtain ⟨n, c, hn, hc0, hc, hcj, hjc⟩ := checkpoints (fun i => |(tm^[i] y).2.1| ≤ 1 - c₀)
    m₀ m j hm₀ hj (fun b hbj => by
      obtain ⟨i, hi, hx⟩ := GI (tm^[b] y) (fun i hi => by
        rw [← Function.iterate_add_apply]
        exact O.box_mono (by norm_num) (hb _ (by omega)))
      refine ⟨i, hi, ?_⟩
      rw [← Function.iterate_add_apply, add_comm] at hx; exact hx)
  have s1 : dist (pt t θ) y ≤ 5 / 4 * e₁ := by
    have := dist_triangle_right (pt t θ) y a
    linarith
  have hy0 : y ∈ Box 3 := hb 0 (Nat.zero_le j)
  have s2 : |Gi y - Iv θ| ≤ g₁ := by
    have b1 := Gi_near TG hy0 (by linarith : dist y a ≤ 1)
    have b2 := mul_le_mul_of_nonneg_left hya (by linarith : (0 : ℝ) ≤ CG)
    have b3 := abs_sub_le (Gi y) (Gi a) (Iv θ)
    rw [abs_sub_comm (Gi a) (Iv θ)] at b3
    linarith
  obtain ⟨x, hx0, hx⟩ := R θ t y n c ht hgood hc0 hc (fun i hi => hb i (by omega)) s1 s2
  have gd : ∀ l ≤ n, Good (x l) (t + c l) := by
    intro l hl
    cases l with
    | zero => rw [hx0, hc0]; exact hgood
    | succ l => exact (hx l (by omega)).2.1
  have dr := Dr n x (fun i => t + c i) (K * e₁) (by positivity) e2
    (fun l hl => by have := (hc l hl).1; show t + c l < t + c (l + 1); omega)
    gd (fun l hl => (hx l hl).1)
  have hKe : 0 < K * e₁ := by positivity
  have hsplit : C₂ * e₁ = Cd * (K * e₁) + K * e₁ := by rw [hC₂]; ring
  -- the points up to the last checkpoint
  have near1 : ∀ i ≤ c n, dist (pt (t + i) (x n)) (tm^[i] y) ≤ C₂ * e₁ := by
    intro i hi
    obtain ⟨l, hl, l1, l2⟩ := between c hc0 n i hn hi
    have b1 := (hx l hl).2.2.1 i l1 l2
    have b2 := (dr (l + 1) n hl le_rfl).2 (t + i) (by show t + i ≤ t + c (l + 1); omega)
    have b3 : DD (t + i) (x (l + 1)) / DD (t + c (l + 1)) (x (l + 1)) ≤ 1 :=
      (div_le_one (O.DD_pos _ _)).2 (O.DD_mono (by omega) _)
    have b4 := mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ Cd * (K * e₁))
    rw [mul_one] at b4
    have b5 := dist_triangle (pt (t + i) (x n)) (pt (t + i) (x (l + 1))) (tm^[i] y)
    have b6 := b2.trans b4
    linarith
  -- the last steps
  have near2 : ∀ i, c n ≤ i → i ≤ j → dist (pt (t + i) (x n)) (tm^[i] y) ≤ e₁ / 4 := by
    intro i hi hij
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hi
    have b1 : dist (pt (t + c n) (x n)) (tm^[c n] y) ≤ e₁ / (4 * C') := by
      obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
      exact (hx l (by omega)).2.2.2
    have b2 : e₁ / (4 * C') ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have b3 := Lp (pt (t + c n) (x n)) (tm^[c n] y)
      ((norm_box (hb _ (by omega))).trans (by norm_num)) (b1.trans b2) b (by omega)
    rw [O.iter_pt, ← Function.iterate_add_apply, add_comm b, add_assoc] at b3
    refine b3.trans ((mul_le_mul_of_nonneg_left b1 c0.le).trans (le_of_eq ?_))
    field_simp
  have near : ∀ i ≤ j, dist (pt (t + i) (x n)) (tm^[i] y) ≤ min ε 1 := by
    intro i hi
    rcases le_total i (c n) with h | h
    · exact (near1 i h).trans e3
    · refine (near2 i h hi).trans (le_trans ?_ e3)
      nlinarith
  refine ⟨x n, ?_, ⟨(gd n le_rfl).1, fun i hi => ?_⟩,
    fun i hi => (near i hi).trans (min_le_left _ _), ?_⟩
  · have := (dr 0 n (Nat.zero_le n) le_rfl).1
    simp only [hx0, hc0, add_zero] at this
    linarith
  · by_cases h : i ≤ t
    · exact (gd n le_rfl).2 i (by omega)
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 h).le
      exact near_box (hb b (by omega)) ((near b (by omega)).trans (min_le_right _ _))
        ((gd n le_rfl).2 0 (Nat.zero_le _))
  · have b1 := near2 j hcj.le le_rfl
    have b2 := dist_triangle (pt (t + j) (x n)) (tm^[j] y) a
    linarith

end H3
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open Finset
namespace QX

namespace S1

lemma pt_mid (k : ℕ) (θ : ℝ) : (pt k θ).2.1 = X k θ := by cases k <;> rfl
lemma dpt_mid (k : ℕ) (θ : ℝ) : (dpt k θ).2.1 = deriv (X k) θ := by cases k <;> rfl

lemma mid_le (p : V3) : |p.2.1| ≤ ‖p‖ := by
  have h1 : ‖p.2.1‖ ≤ ‖p.2‖ := norm_fst_le p.2
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  rw [← Real.norm_eq_abs]; exact h1.trans h2

/-- `D` grows at most by the factor `C` in one step. -/
lemma D_le_pow {C : ℝ} (hC : 1 ≤ C) {θ : ℝ} {k : ℕ} (hg : Good θ k)
    (H : ∀ (θ : ℝ) (k : ℕ), GoodR 4 θ k → DD (k + 1) θ ≤ C * DD k θ ∧ TQ (k + 1) θ ≤ C * TQ k θ)
    (i n : ℕ) (h : i + n ≤ k) : DD (i + n) θ ≤ C ^ n * DD i θ := by
  induction n with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ n ih =>
    have h1 := (H θ (i + n) (O.good_mono le_rfl (by omega) hg)).1
    have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ C)
    calc DD (i + (n + 1)) θ ≤ C * DD (i + n) θ := h1
      _ ≤ C * (C ^ n * DD i θ) := h2
      _ = _ := by ring

/-- Lower bound for the difference of two half traces, from the derivative. -/
lemma diff_low {C c₀ a b f D δ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < 1) (hD : 0 < D)
    (ha : |a| ≤ 1 - c₀) (hf : 1 / 2 * Real.sqrt (1 - a ^ 2) * D ≤ |f|)
    (ht : |b - a - δ * f| ≤ C * (|δ| * D) ^ 2) (hv : C * (|δ| * D) ≤ Real.sqrt c₀ / 4) :
    Real.sqrt c₀ / 4 * (|δ| * D) ≤ |b - a| := by
  have h2 : c₀ ≤ 1 - a ^ 2 := by
    have := abs_le.1 ha
    nlinarith
  have h3 := Real.sqrt_le_sqrt h2
  have d0 := abs_nonneg δ
  have v0 : 0 ≤ |δ| * D := by positivity
  have h4 : 1 / 2 * Real.sqrt c₀ * (|δ| * D) ≤ |δ * f| := by
    rw [abs_mul]
    have h5 : 1 / 2 * Real.sqrt c₀ * D ≤ |f| := by nlinarith
    have := mul_le_mul_of_nonneg_left h5 d0
    linarith
  have h6 : |δ * f| ≤ |b - a| + |b - a - δ * f| := by
    have := abs_sub_abs_le_abs_sub (δ * f) (b - a)
    rw [abs_sub_comm (δ * f) (b - a)] at this
    linarith
  have h7 : C * (|δ| * D) ^ 2 ≤ Real.sqrt c₀ / 4 * (|δ| * D) := by
    have := mul_le_mul_of_nonneg_right hv v0
    linarith
  linarith

theorem sep (e₃ : ℝ) (h : 0 < e₃) : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ t₀ : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (θ₁ θ₂ : ℝ) (k : ℕ), t₀ ≤ k → Good θ₁ k → Good θ₂ k → |θ₁ - θ₂| ≤ ρ →
    (∀ i, t₀ ≤ i → i ≤ k → dist (pt i θ₁) (pt i θ₂) ≤ s) → |θ₁ - θ₂| * DD k θ₁ ≤ e₃ := by
  obtain ⟨m₀, hm₀, c₀, h0, h1, G⟩ := A2.good_index
  obtain ⟨C, hC, Ty⟩ := A7.taylor 4
  obtain ⟨CD, hCD, S⟩ := A5.D_step 4
  have C0 : 0 < C := by linarith
  have CD0 : 0 < CD := by linarith
  have r0 : 0 < Real.sqrt c₀ := Real.sqrt_pos.2 h0
  obtain ⟨e', he'⟩ : ∃ e', e' = min (min e₃ (1 / 2)) (Real.sqrt c₀ / 4 / C) := ⟨_, rfl⟩
  have e0 : 0 < e' := by
    rw [he']; exact lt_min (lt_min h (by norm_num)) (by positivity)
  have e1 : e' ≤ e₃ := by rw [he']; exact (min_le_left _ _).trans (min_le_left _ _)
  have e2 : e' ≤ 1 / 2 := by rw [he']; exact (min_le_left _ _).trans (min_le_right _ _)
  have e3 : C * e' ≤ Real.sqrt c₀ / 4 := by
    have : e' ≤ Real.sqrt c₀ / 4 / C := by rw [he']; exact min_le_right _ _
    rw [le_div_iff₀ C0] at this; linarith
  refine ⟨min (Real.sqrt c₀ / 4 * (e' / CD ^ m₀)) 1, lt_min (by positivity) one_pos,
    min_le_right _ _, fun t₀ => ⟨e' / CD ^ (t₀ + m₀), by positivity, ?_⟩⟩
  intro θ₁ θ₂ k hk g₁ g₂ hρ hs
  by_contra hc
  have hc := not_le.1 hc
  classical
  have ex : ∃ n, e' < |θ₁ - θ₂| * DD n θ₁ := ⟨k, e1.trans_lt hc⟩
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.find ex := ⟨_, rfl⟩
  have j1 : e' < |θ₁ - θ₂| * DD j θ₁ := by rw [hj]; exact Nat.find_spec ex
  have j2 : j ≤ k := by rw [hj]; exact Nat.find_min' ex (e1.trans_lt hc)
  have j3 : ∀ i < j, |θ₁ - θ₂| * DD i θ₁ ≤ e' := by
    intro i hi; rw [hj] at hi; exact not_lt.1 (Nat.find_min ex hi)
  have d0 := abs_nonneg (θ₁ - θ₂)
  have j4 : t₀ + m₀ + 1 ≤ j := by
    by_contra hlt
    have a1 := D_le_pow hCD g₁ S 0 j (by omega)
    rw [zero_add, O.DD_zero, mul_one] at a1
    have a2 : CD ^ j ≤ CD ^ (t₀ + m₀) := pow_le_pow_right₀ hCD (by omega)
    have a3 := mul_le_mul hρ (a1.trans a2) (O.DD_pos _ _).le (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at a3
    linarith
  obtain ⟨i, hi, hx⟩ := G (pt (j - m₀) θ₁) (fun i hi => by
    rw [O.iter_pt]; exact g₁.2 _ (by omega))
  rw [O.iter_pt, pt_mid] at hx
  obtain ⟨a, ha⟩ : ∃ a, a = j - m₀ + i := ⟨_, rfl⟩
  rw [← ha] at hx
  have v1 := j3 a (by omega)
  have ga : Good θ₁ a := O.good_mono le_rfl (by omega) g₁
  have v2 : e' / CD ^ m₀ < |θ₁ - θ₂| * DD a θ₁ := by
    rw [div_lt_iff₀ (by positivity)]
    have b1 := D_le_pow hCD g₁ S a (j - a) (by omega)
    rw [show a + (j - a) = j by omega] at b1
    have b2 : CD ^ (j - a) ≤ CD ^ m₀ := pow_le_pow_right₀ hCD (by omega)
    have b3 := b1.trans (mul_le_mul_of_nonneg_right b2 (O.DD_pos a θ₁).le)
    have b4 := mul_le_mul_of_nonneg_left b3 d0
    linarith
  have T1 := (Ty θ₁ θ₂ a ga (by rw [abs_sub_comm]; exact v1.trans e2)).2.1
  have T2 := (mid_le _).trans T1
  have T3 : (pt a θ₂ - pt a θ₁ - (θ₂ - θ₁) • dpt a θ₁).2.1 =
      X a θ₂ - X a θ₁ - (θ₂ - θ₁) * deriv (X a) θ₁ := by
    rw [← pt_mid, ← pt_mid, ← dpt_mid]; rfl
  rw [T3] at T2
  have L := A6.lower a θ₁ (by linarith)
  have v3 : C * (|θ₂ - θ₁| * DD a θ₁) ≤ Real.sqrt c₀ / 4 := by
    rw [abs_sub_comm]; exact (mul_le_mul_of_nonneg_left v1 C0.le).trans e3
  have M := diff_low h0 h1 (O.DD_pos a θ₁) hx L T2 v3
  have N1 := (hs a (by omega) (by omega)).trans (min_le_left _ _)
  have N2' := mid_le (pt a θ₁ - pt a θ₂)
  rw [← dist_eq_norm, show (pt a θ₁ - pt a θ₂).2.1 = X a θ₁ - X a θ₂ by
    rw [← pt_mid, ← pt_mid]; rfl, abs_sub_comm] at N2'
  rw [abs_sub_comm θ₂ θ₁] at M
  have N3 := mul_lt_mul_of_pos_left v2 (by positivity : 0 < Real.sqrt c₀ / 4)
  linarith

end S1
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace S1

theorem apart : ∃ c : ℝ, 0 < c ∧ ∀ (s θ₁ θ₂ : ℝ) (j : ℕ), Good θ₁ j → s ≤ 1 →
    s ≤ dist (pt j θ₁) (pt j θ₂) → c * s ≤ |θ₁ - θ₂| * DD j θ₁ := by
  obtain ⟨C, hC, P⟩ := A7.real 4
  have C0 : 0 < C := by linarith
  refine ⟨1 / C, by positivity, fun s θ₁ θ₂ j g s1 hs => ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ C0]
  rcases le_total (|θ₁ - θ₂| * DD j θ₁) 1 with h | h
  · have := P θ₁ θ₂ j g (by rwa [abs_sub_comm])
    rw [dist_comm, abs_sub_comm] at this
    linarith
  · nlinarith

end S1
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
noncomputable section
namespace QX
namespace U1

/-- the exact flux balance of a hyperbolic step -/
lemma site_gen {z : ℂ} (h0 : z ≠ 0) (p q : ℝ) (hp : p ^ 2 = 1 + q ^ 2) (a b x y : ℂ)
    (hx : x = (p : ℂ) * z * a + (q : ℂ) * b) (hy : y = (q : ℂ) * a + (p : ℂ) * z⁻¹ * b) :
    ‖x‖ ^ 2 + ‖b‖ ^ 2 = ‖z‖ ^ 2 * (‖a‖ ^ 2 + ‖y‖ ^ 2) := by
  obtain ⟨w, hw⟩ : ∃ w, w = z⁻¹ * b := ⟨_, rfl⟩
  have eb : b = z * w := by rw [hw]; field_simp
  have ex : x = z * ((p : ℂ) * a + (q : ℂ) * w) := by rw [hx, eb]; ring
  have ey : y = (q : ℂ) * a + (p : ℂ) * w := by rw [hy, hw]; ring
  have k : ‖(p : ℂ) * a + (q : ℂ) * w‖ ^ 2 + ‖w‖ ^ 2 =
      ‖a‖ ^ 2 + ‖(q : ℂ) * a + (p : ℂ) * w‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (a.re ^ 2 + a.im ^ 2 - w.re ^ 2 - w.im ^ 2) * hp
  rw [ex, ey, eb, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, k]

lemma site_eq {z : ℂ} (h0 : z ≠ 0) (y : ℕ) (v : Fin 2 → ℂ) :
    ‖((TZ z y).mulVec v) 0‖ ^ 2 + ‖v 1‖ ^ 2 =
      ‖z‖ ^ 2 * (‖v 0‖ ^ 2 + ‖((TZ z y).mulVec v) 1‖ ^ 2) := by
  unfold QWDouble.TZ
  split_ifs
  · refine site_gen h0 (5 / 3) (4 / 3) (by norm_num) _ _ _ _ ?_ ?_
    · rw [QWDouble.mv0]; push_cast; ring
    · rw [QWDouble.mv1]; push_cast; ring
  · refine site_gen h0 (13 / 12) (5 / 12) (by norm_num) _ _ _ _ ?_ ?_
    · rw [QWDouble.mv0]; push_cast; ring
    · rw [QWDouble.mv1]; push_cast; ring

/-- Loss of flux along a solution of finite mass. -/
theorem flux {z : ℂ} {Φ : ℕ → Fin 2 → ℂ} (h : QWDouble.Sol z Φ) :
    0 ≤ ‖Φ 0 0‖ ^ 2 - ‖Φ 0 1‖ ^ 2 ∧
    (1 - ‖z‖ ^ 2) * Tl Φ 0 ≤ 2 * (‖Φ 0 0‖ ^ 2 - ‖Φ 0 1‖ ^ 2) := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → ℝ, ∀ i, J i = ‖Φ i 0‖ ^ 2 - ‖Φ i 1‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have K : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [h.hi, norm_nonneg z]
  have st (i : ℕ) : J i - J (i + 1) = (1 - ‖z‖ ^ 2) * (‖Φ i 0‖ ^ 2 + ‖Φ (i + 1) 1‖ ^ 2) := by
    have := site_eq h.ne (i + 1) (Φ i)
    rw [← h.eq i] at this
    rw [hJ, hJ]; linear_combination -this
  have an : Antitone J := antitone_nat_of_succ_le fun i => by
    have := mul_nonneg K.le (by positivity : 0 ≤ ‖Φ i 0‖ ^ 2 + ‖Φ (i + 1) 1‖ ^ 2)
    linarith [st i]
  have J0 (i : ℕ) : 0 ≤ J i := by
    have t : Filter.Tendsto (fun k => -N2 (Φ k)) Filter.atTop (nhds 0) := by
      have := h.sm.tendsto_atTop_zero.neg
      rwa [neg_zero] at this
    refine le_of_tendsto t ?_
    filter_upwards [Filter.eventually_ge_atTop i] with k hk
    refine le_trans ?_ (an hk)
    rw [hJ, QWDouble.N2]; linarith [sq_nonneg ‖Φ k 0‖]
  have b0 : (1 - ‖z‖ ^ 2) * ‖Φ 0 1‖ ^ 2 ≤ J 0 := by
    have a1 := J0 0
    have a2 := st 0
    have a3 := J0 1
    have a4 : ‖Φ 0 1‖ ^ 2 ≤ ‖Φ 0 0‖ ^ 2 := by rw [hJ] at a1; linarith
    have a5 := mul_le_mul_of_nonneg_left a4 K.le
    have a6 := mul_nonneg K.le (sq_nonneg ‖Φ (0 + 1) 1‖)
    rw [zero_add] at a2 a6
    linarith
  have su (n : ℕ) : (1 - ‖z‖ ^ 2) * ∑ i ∈ range n, N2 (Φ i) =
      J 0 - J n + (1 - ‖z‖ ^ 2) * (‖Φ 0 1‖ ^ 2 - ‖Φ n 1‖ ^ 2) := by
    induction n with
    | zero => rw [sum_range_zero]; ring
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, QWDouble.N2]
      linear_combination -(st n)
  refine ⟨by rw [← hJ]; exact J0 0, ?_⟩
  rw [← hJ, mul_comm, ← le_div_iff₀ K]
  refine Summable.tsum_le_of_sum_range_le (f := fun i => N2 (Φ (i + 0))) h.sm fun n => ?_
  rw [le_div_iff₀ K, mul_comm]
  have a := su n
  have b := J0 n
  have c := mul_nonneg K.le (sq_nonneg ‖Φ n 1‖)
  change (1 - ‖z‖ ^ 2) * ∑ i ∈ range n, N2 (Φ i) ≤ _
  linarith

lemma coin_real (x : ℤ) : ∃ u v : ℝ, coinU x = u ∧ coinV x = v ∧ 3 / 5 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧
    v ≤ 4 / 5 := by
  rcases QWDouble.coin_cases x with ⟨a, b, -⟩ | ⟨a, b, -⟩
  · exact ⟨3 / 5, 4 / 5, by rw [a]; push_cast; rfl, by rw [b]; push_cast; rfl, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12 / 13, 5 / 13, by rw [a]; push_cast; rfl, by rw [b]; push_cast; rfl, by norm_num,
      by norm_num, by norm_num, by norm_num⟩

/-- The two fluxes are fed by the source only. -/
theorem balance : ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, 9 / 10 ≤ ‖z‖ → ‖z‖ < 1 →
    (‖PR z 0 0‖ ^ 2 - ‖PR z 0 1‖ ^ 2) + (‖PL z 0 0‖ ^ 2 - ‖PL z 0 1‖ ^ 2) ≤
      C * (1 + Real.sqrt (N2 (PL z 0))) := by
  refine ⟨15, by norm_num, fun z h9 hz => ?_⟩
  have e1 : PR z 0 0 = gP z 1 := rfl
  have e2 : PR z 0 1 = gM z 0 := rfl
  have e3 : PL z 0 0 = gM z (-2) := rfl
  have e4 : PL z 0 1 = -gP z (-1) := rfl
  have z2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
  have s1 := QWDouble.gP_step hz 1 one_ne_zero
  have s2 := QWDouble.gM_step hz (-1)
  have s3 := QWDouble.gP_zero hz
  have s4 := QWDouble.gM_step hz (-2)
  rw [show (1 : ℤ) - 1 = 0 by norm_num] at s1
  rw [show (-1 : ℤ) + 1 = 0 by norm_num] at s2
  rw [show (-2 : ℤ) + 1 = -1 by norm_num] at s4
  have c1 := QWDouble.coin_norm 0 (gP z 0) (gM z 0)
  have c2 := QWDouble.coin_norm (-1) (gP z (-1)) (gM z (-1))
  simp only [Complex.normSq_eq_norm_sq] at c1 c2
  have t1 : ‖gP z 1‖ ^ 2 + ‖gM z (-1)‖ ^ 2 = ‖z‖ ^ 2 * (‖gP z 0‖ ^ 2 + ‖gM z 0‖ ^ 2) := by
    rw [s1, s2, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, c1]
  have t2 : ‖gP z 0 - 1‖ ^ 2 + ‖gM z (-2)‖ ^ 2 =
      ‖z‖ ^ 2 * (‖gP z (-1)‖ ^ 2 + ‖gM z (-1)‖ ^ 2) := by
    rw [show gP z 0 - 1 = z * (coinU (-1) * gP z (-1) + coinV (-1) * gM z (-1)) by
      rw [s3]; ring, s4, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, c2]
  have t3 := mul_le_mul_of_nonneg_right z2
    (by positivity : 0 ≤ ‖gP z 0‖ ^ 2 + ‖gM z 0‖ ^ 2)
  have t4 := mul_le_mul_of_nonneg_right z2
    (by positivity : 0 ≤ ‖gP z (-1)‖ ^ 2 + ‖gM z (-1)‖ ^ 2)
  have t5 : ‖gP z 0‖ ^ 2 - ‖gP z 0 - 1‖ ^ 2 ≤ 2 * ‖gP z 0‖ := by
    have a := norm_sub_norm_le (gP z 0) (gP z 0 - 1)
    rw [sub_sub_cancel, norm_one] at a
    by_cases hc : ‖gP z 0‖ ≤ 1
    · nlinarith [norm_nonneg (gP z 0), sq_nonneg ‖gP z 0 - 1‖]
    · have : (‖gP z 0‖ - 1) ^ 2 ≤ ‖gP z 0 - 1‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith
  -- the size of the data at the source
  obtain ⟨u, v, hu, hv, u1, u2, v1, v2⟩ := coin_real (-1)
  have g : ‖gM z (-1)‖ ≤ 2 * ‖gM z (-2)‖ + 2 * ‖gP z (-1)‖ := by
    have e : z * ((u : ℂ) * gM z (-1)) = gM z (-2) + z * ((v : ℂ) * gP z (-1)) := by
      rw [s4, hu, hv]; ring
    have a := norm_add_le (gM z (-2)) (z * ((v : ℂ) * gP z (-1)))
    rw [← e] at a
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg v1,
      abs_of_nonneg (by linarith : 0 ≤ u)] at a
    have b1 : 1 / 2 * ‖gM z (-1)‖ ≤ ‖z‖ * (u * ‖gM z (-1)‖) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
    have b2 : ‖z‖ * (v * ‖gP z (-1)‖) ≤ 1 * ‖gP z (-1)‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
    linarith
  have g0 : ‖gP z 0‖ ≤ 1 + (‖gP z (-1)‖ + ‖gM z (-1)‖) := by
    rw [s3, hu, hv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul]
    have a := norm_add_le ((u : ℂ) * gP z (-1)) ((v : ℂ) * gM z (-1))
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg v1,
      abs_of_nonneg (by linarith : 0 ≤ u)] at a
    have b1 := mul_le_mul_of_nonneg_right u2 (norm_nonneg (gP z (-1)))
    have b2 := mul_le_mul_of_nonneg_right (by linarith : v ≤ 1) (norm_nonneg (gM z (-1)))
    have b3 := mul_le_mul_of_nonneg_right hz.le
      (norm_nonneg ((u : ℂ) * gP z (-1) + (v : ℂ) * gM z (-1)))
    linarith
  have q1 : ‖gM z (-2)‖ ≤ Real.sqrt (N2 (PL z 0)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [QWDouble.N2, e3]; linarith [sq_nonneg ‖PL z 0 1‖]
  have q2 : ‖gP z (-1)‖ ≤ Real.sqrt (N2 (PL z 0)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [QWDouble.N2, e4, norm_neg]; linarith [sq_nonneg ‖PL z 0 0‖]
  have q3 := Real.sqrt_nonneg (N2 (PL z 0))
  rw [e1, e2, e3, e4, norm_neg]
  linarith

end U1
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
noncomputable section
namespace QX
namespace U1

lemma sol_PZ {z : ℂ} {Φ : ℕ → Fin 2 → ℂ} (h : QWDouble.Sol z Φ) (n : ℕ) :
    ∀ x, Φ (x + n) = (PZ z x n).mulVec (Φ x) := by
  induction n with
  | zero => intro x; rw [QWDouble.PZ, Matrix.one_mulVec, add_zero]
  | succ n ih =>
    intro x
    rw [QWDouble.PZ, ← Matrix.mulVec_mulVec, ← h.eq x, ← ih (x + 1)]
    congr 1; ring

lemma sol_sum {z : ℂ} {Φ : ℕ → Fin 2 → ℂ} (h : QWDouble.Sol z Φ) (L : ℕ) :
    ∑ n ∈ range L, N2 ((PZ z 0 n).mulVec (Φ 0)) ≤ Tl Φ 0 := by
  refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) (QWDouble.Tl_part h 0 L)
  rw [← sol_PZ h n 0, zero_add, add_zero]

lemma DD_le_TQ (k : ℕ) (θ : ℝ) : 2 * DD k θ ≤ TQ k θ := by
  have hp := (QWUpper.SS_pos (Real.cos_sq_add_sin_sq θ) k).1
  have h : DD k θ ^ 2 = mix (QQ k θ) (QQ k θ) := QWUpper.D_sq hp
  have p0 : 0 < (QQ k θ).p := hp.1
  have : DD k θ ≤ (QQ k θ).p := by
    refine le_of_sq_le_sq ?_ p0.le
    rw [h, QWUpper.mix]
    linarith [mul_self_nonneg (QQ k θ).q, mul_self_nonneg (QQ k θ).r]
  unfold TQ; linarith

/-- the arithmetic of case A -/
lemma caseA_arith {e d D t T s J A C₁ : ℝ} (e0 : 0 < e) (D0 : 0 < D) (A0 : 0 ≤ A) (C0 : 0 ≤ C₁)
    (T0 : 0 ≤ T) (h1 : d * T ≤ J) (h2 : J ≤ A * (1 + s)) (h3 : e ≤ d * D)
    (h4 : D ^ 2 * s ^ 2 ≤ t * (C₁ * T)) (h5 : 2 * D ≤ t) :
    T ≤ (A / e + A ^ 2 * C₁ / e ^ 2) * t := by
  have t0 : 0 ≤ t := by linarith
  have a1 : e * T ≤ A * D + A * (D * s) := by
    have b1 := mul_le_mul_of_nonneg_right h3 T0
    have b2 := mul_le_mul_of_nonneg_left (h1.trans h2) D0.le
    linarith
  obtain ⟨R, hR⟩ : ∃ R, R = A ^ 2 * C₁ * t / e := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; positivity
  have P0 : 0 ≤ e * T := mul_nonneg e0.le T0
  have a2 : (A * (D * s)) ^ 2 ≤ (e * T) * R := by
    have b := mul_le_mul_of_nonneg_left h4 (sq_nonneg A)
    have c : (e * T) * R = A ^ 2 * (t * (C₁ * T)) := by rw [hR]; field_simp
    rw [c]; linarith
  have a3 : 2 * (A * (D * s)) ≤ e * T + R := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg (e * T - R)]
  have a4 := mul_le_mul_of_nonneg_left h5 A0
  have a5 : e * T ≤ A * t + R := by linarith
  have a6 : (A / e + A ^ 2 * C₁ / e ^ 2) * t = (A * t + R) / e := by rw [hR]; field_simp
  rw [a6, le_div_iff₀ e0]; linarith

/-- Case A, the mass. -/
theorem caseA_mass : ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (θ θ' d : ℝ) (k : ℕ), 0 < d → d ≤ 1 / 10 → Good θ k → e ≤ d * DD k θ → d * DD k θ ≤ e₀ →
    |θ' - θ| * DD k θ ≤ e₀ → mass (zz d θ') ≤ C * TQ k θ := by
  obtain ⟨c, C₁, c0, C1, hs⟩ := A7.sum_lower 4
  obtain ⟨B, B1, hb⟩ := balance
  refine ⟨c / 2, by linarith, fun e e0 => ?_⟩
  have A0 : 0 ≤ 3 * B := by linarith
  have K0 : 0 ≤ 3 * B / e + (3 * B) ^ 2 * C₁ / e ^ 2 := by positivity
  refine ⟨8 * (3 * B / e + (3 * B) ^ 2 * C₁ / e ^ 2) + 1, by linarith,
    fun θ θ' d k d0 d1 hg h3 h4 h5 => ?_⟩
  have nz : ‖zz d θ'‖ = Real.exp (-d / 2) := by rw [zz, Complex.norm_exp]
  have hz : ‖zz d θ'‖ < 1 := by rw [nz, Real.exp_lt_one_iff]; linarith
  have h9 : 9 / 10 ≤ ‖zz d θ'‖ := by
    rw [nz]; linarith [Real.add_one_le_exp (-d / 2)]
  have K : 2 / 3 * d ≤ 1 - ‖zz d θ'‖ ^ 2 := by
    have ex : ‖zz d θ'‖ ^ 2 = Real.exp (-d) := by
      rw [nz, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [ex, Real.exp_neg]
    have q : (Real.exp d)⁻¹ ≤ (d + 1)⁻¹ := inv_anti₀ (by linarith) (Real.add_one_le_exp d)
    have r : (d + 1)⁻¹ ≤ 1 - 2 / 3 * d := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  have sR := QWDouble.sol_R hz h9
  have sL := QWDouble.sol_L hz h9
  have D0 := O.DD_pos k θ
  have near : (|d| + |θ' - θ|) * DD k θ ≤ c := by rw [abs_of_pos d0]; linarith
  have qL := (hs θ θ' d k hg near (PL (zz d θ') 0)).trans
    (mul_le_mul_of_nonneg_left (sol_sum sL _) (by linarith))
  obtain ⟨-, fR⟩ := flux sR
  obtain ⟨-, fL⟩ := flux sL
  have bl := hb _ h9 hz
  have ei := N2_le_qf k θ (PL (zz d θ') 0)
  have mh := QWDouble.mass_half hz h9
  have TR0 := QWDouble.Tl_nonneg (Φ := PR (zz d θ')) 0
  have TL0 := QWDouble.Tl_nonneg (Φ := PL (zz d θ')) 0
  have t2 := DD_le_TQ k θ
  have t0 : 0 ≤ TQ k θ := by linarith
  have sq := Real.sq_sqrt (QWDouble.N2_nonneg (PL (zz d θ') 0))
  have T0 : 0 ≤ Tl (PR (zz d θ')) 0 + Tl (PL (zz d θ')) 0 := add_nonneg TR0 TL0
  have main := caseA_arith (e := e) (d := d) (D := DD k θ) (t := TQ k θ)
    (T := Tl (PR (zz d θ')) 0 + Tl (PL (zz d θ')) 0) (s := Real.sqrt (N2 (PL (zz d θ') 0)))
    (J := d * (Tl (PR (zz d θ')) 0 + Tl (PL (zz d θ')) 0)) (A := 3 * B) (C₁ := C₁)
    e0 D0 A0 (by linarith) T0 le_rfl (by
      have a := mul_le_mul_of_nonneg_right K T0
      linarith) h3 (by
      rw [sq]
      refine ei.trans (mul_le_mul_of_nonneg_left (qL.trans ?_) t0)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)) t2
  have : mass (zz d θ') ≤ 8 * (Tl (PR (zz d θ')) 0 + Tl (PL (zz d θ')) 0) := mh
  linarith

end U1
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
noncomputable section
namespace QX
namespace U1

section
open Filter Topology
open QWUpper (Maps sumS TT TT_det TT_shift shift_eq block_eq maps_site flux_loss block_contract)

/-- Weighted bound on a half-line for a damped stationary solution, with the block of a level
whose form is large. The proof is that of `QWUpper.half_bound`. -/
lemma half_level {c s ρ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (h0 : 0 < ρ) (h1 : ρ < 1) (a b : ℕ → ℂ)
    (ha : ∀ i : ℕ, a (i + 2) = (ρ : ℂ) ^ 2 * ⟨c, s⟩ *
      (coinU (i + 1 : ℕ) * a (i + 1) + coinV (i + 1 : ℕ) * b (i + 1)))
    (hb : ∀ i : ℕ, b i = (ρ : ℂ) ^ 2 * ⟨c, s⟩ *
      (-coinV (i + 1 : ℕ) * a (i + 1) + coinU (i + 1 : ℕ) * b (i + 1)))
    (hdec : Tendsto (fun i => ‖b i‖ ^ 2) atTop (𝓝 0))
    (hdeca : Tendsto (fun i => ‖a (i + 1)‖ ^ 2) atTop (𝓝 0)) (j : ℕ)
    (hD : 64 ≤ (1 - ρ ^ 2) * QWUpper.D (SS c s (j + 3))) (M : ℝ)
    (hM : ∀ Z, ∑ i ∈ range Z, (‖a (i + 1)‖ ^ 2 + ‖b (i + 1)‖ ^ 2) ≤ M) (Y : ℕ) :
    ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 * (‖a (i + 1)‖ ^ 2 + ‖b (i + 1)‖ ^ 2) ≤
      9 * (Nat.fib (j + 5) : ℝ) ^ 2 * M := by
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
  -- positions of the blocks
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ i, N i = Nat.fib (j + 5 + i) := ⟨_, fun _ => rfl⟩
  have Nmono (i : ℕ) : N i ≤ N (i + 1) := by rw [hN, hN]; exact Nat.fib_mono (by omega)
  have con (i : ℕ) : J (N (i + 1)) ≤ J (N i) / 8 := by
    have hN' : N i = Nat.fib (j + i + 5) := by rw [hN]; congr 1; ring
    have f1 : Nat.fib (j + 4) ≤ Nat.fib (j + i + 4) :=
      Nat.fib_mono (by omega)
    have f2 : N i + Nat.fib (j + 4) ≤ N (i + 1) := by
      have : N (i + 1) = Nat.fib (j + i + 4) + Nat.fib (j + i + 5) := by
        rw [hN, show j + 5 + (i + 1) = j + i + 4 + 2 by ring, Nat.fib_add_two]
      omega
    refine (an f2).trans ?_
    have e : sumS (TT c s) (N i) (Nat.fib (j + 4)) = SS c s (j + 3) := by
      rw [← (block_eq c s (j + 2)).1.2]
      refine (shift_eq (TT c s) _ _ 0 fun k hk hL => ?_).2
      rw [zero_add, hN']
      exact TT_shift c s _ k hk (hL.trans f1)
    have := block_contract (TT_det hcs) h0 h1.le a b (Nat.fib (j + 4)) (N i)
      (fun k _ _ => maps_site hcs h0 a b ha hb k) (by rw [← hJ]; exact J0 _) (by
        rw [e]
        exact hD)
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
        rw [hN, hN, show j + 5 + (i + 1) = j + 4 + i + 2 by ring,
          Nat.fib_add_two, show j + 5 + i = j + 4 + i + 1 by ring]
        have := Nat.fib_mono (show j + 4 + i ≤ j + 4 + i + 1 by omega)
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
  have e2 (Z : ℕ) : (1 - ρ ^ 4) * ∑ i ∈ range Z, (‖a (i + 1)‖ ^ 2 + ‖b (i + 1)‖ ^ 2) =
      J 0 - J Z := by
    rw [mul_sum, ← sum_range_sub' J]; exact sum_congr rfl fun k _ => (fl k).symm
  have e4 : N 0 = Nat.fib (j + 5) := by rw [hN, add_zero]
  have e5 : J 0 ≤ (1 - ρ ^ 4) * M := by
    have t : Filter.Tendsto (fun Z => (1 - ρ ^ 4) * M + ‖a (Z + 1)‖ ^ 2) Filter.atTop
        (nhds ((1 - ρ ^ 4) * M)) := by
      simpa only [add_zero] using hdeca.const_add ((1 - ρ ^ 4) * M)
    refine ge_of_tendsto' t fun Z => ?_
    have q := mul_le_mul_of_nonneg_left (hM Z) κ
    have r : J Z ≤ ‖a (Z + 1)‖ ^ 2 := by rw [hJ]; linarith [sq_nonneg ‖b Z‖]
    linarith [e2 Z]
  have κ' : 0 < 1 - ρ ^ 4 := by linarith [pow_lt_one₀ h0.le h1 (by norm_num : (4 : ℕ) ≠ 0)]
  refine le_of_mul_le_mul_left ?_ κ'
  rw [e1, ← e4]
  calc _ ≤ ∑ k ∈ range (N i), ((k : ℝ) + 1) ^ 2 * (J k - J (k + 1)) :=
        sum_le_sum_of_subset_of_nonneg (range_mono hi) fun k _ _ =>
          mul_nonneg (by positivity) (sub_nonneg.2 (an (Nat.le_succ k)))
    _ ≤ _ := main i
    _ ≤ 9 * ((N 0 : ℝ) ^ 2 * J 0) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (mul_nonneg (by positivity) (J0 0))
    _ ≤ 9 * ((N 0 : ℝ) ^ 2 * ((1 - ρ ^ 4) * M)) := by
        have := mul_le_mul_of_nonneg_left e5 (by positivity : 0 ≤ (N 0 : ℝ) ^ 2)
        linarith
    _ = _ := by ring

/-- both half-lines -/
lemma sides {c s ρ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (h0 : 0 < ρ) (h1 : ρ < 1) {z : ℂ}
    (ez : z = (ρ : ℂ) ^ 2 * ⟨c, s⟩) (hz : ‖z‖ < 1) (j : ℕ)
    (hD : 64 ≤ (1 - ρ ^ 2) * QWUpper.D (SS c s (j + 3))) (Y : ℕ) :
    ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 * den z ((i : ℤ) + 1) ≤
      9 * (Nat.fib (j + 5) : ℝ) ^ 2 * mass z ∧
    ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 * den z (-2 - (i : ℤ)) ≤
      9 * (Nat.fib (j + 5) : ℝ) ^ 2 * mass z := by
  have sm := QWDouble.den_summable hz
  have part (f : ℕ → ℤ) (hf : Function.Injective f) (Z : ℕ) :
      ∑ i ∈ range Z, den z (f i) ≤ mass z := by
    have := sm.sum_le_tsum ((range Z).map ⟨f, hf⟩) fun x _ => QWDouble.den_nonneg z x
    rw [sum_map] at this; exact this
  have to0 (f : ℕ → ℤ) (hf : ∀ i, i ≤ (f i).natAbs) :
      Tendsto (fun i => ‖gP z (f i)‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun i => ‖gM z (f i)‖ ^ 2) atTop (𝓝 0) := by
    have t : Tendsto (fun i : ℕ => (‖z‖ ^ i * (1 - ‖z‖)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hz).mul_const
        (1 - ‖z‖)⁻¹).pow 2
    have k (i : ℕ) : ‖z‖ ^ (f i).natAbs * (1 - ‖z‖)⁻¹ ≤ ‖z‖ ^ i * (1 - ‖z‖)⁻¹ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) hz.le (hf i))
        (inv_nonneg.2 (by linarith))
    exact ⟨squeeze_zero (fun _ => sq_nonneg _) (fun i => pow_le_pow_left₀ (norm_nonneg _)
        ((QWDouble.gen_decay hz (f i)).1.trans (k i)) 2) t,
      squeeze_zero (fun _ => sq_nonneg _) (fun i => pow_le_pow_left₀ (norm_nonneg _)
        ((QWDouble.gen_decay hz (f i)).2.trans (k i)) 2) t⟩
  constructor
  · have h := half_level hcs h0 h1 (fun i => gP z (i : ℤ)) (fun i => gM z (i : ℤ))
      (fun i => by
        have := QWDouble.gP_step hz ((i : ℤ) + 2) (by omega)
        rw [show (i : ℤ) + 2 - 1 = i + 1 by ring] at this
        rw [← ez]; push_cast; exact this)
      (fun i => by have := QWDouble.gM_step hz (i : ℤ); rw [← ez]; push_cast; exact this)
      (to0 (fun i => (i : ℤ)) fun i => by simp only [Int.natAbs_natCast]; exact le_rfl).2
      (to0 (fun i => ((i + 1 : ℕ) : ℤ)) fun i => by
        simp only [Int.natAbs_natCast]; exact Nat.le_succ i).1 j hD (mass z)
      (fun Z => part (fun i => ((i + 1 : ℕ) : ℤ)) (fun a b h => by
        simp only [Nat.cast_inj] at h; omega) Z) Y
    push_cast at h
    exact h
  · have h := half_level hcs h0 h1 (fun i => gM z (-1 - (i : ℤ))) (fun i => -gP z (-1 - (i : ℤ)))
      (fun i => by
        have := QWDouble.gM_step hz (-1 - ((i : ℤ) + 2))
        obtain ⟨c1, c2⟩ := QWDouble.coin_neg ((i : ℤ) + 1) (by omega)
        rw [show -1 - ((i : ℤ) + 2) + 1 = -1 - ((i : ℤ) + 1) by ring, c1, c2] at this
        rw [← ez]; push_cast
        rw [this]; ring)
      (fun i => by
        have := QWDouble.gP_step hz (-1 - (i : ℤ)) (by omega)
        obtain ⟨c1, c2⟩ := QWDouble.coin_neg ((i : ℤ) + 1) (by omega)
        rw [show -1 - (i : ℤ) - 1 = -1 - ((i : ℤ) + 1) by ring, c1, c2] at this
        rw [← ez]; push_cast
        rw [this]; ring)
      (by
        simp only [norm_neg]
        exact (to0 (fun i => -1 - (i : ℤ)) fun i => by omega).1)
      (to0 (fun i => -1 - ((i + 1 : ℕ) : ℤ)) fun i => by omega).2 j hD (mass z)
      (fun Z => by
        refine le_trans (le_of_eq ?_) (part (fun i => -1 - ((i + 1 : ℕ) : ℤ))
          (fun a b h => by simp only at h; omega) Z)
        refine sum_congr rfl fun i _ => ?_
        rw [norm_neg, QWDouble.den]; ring) Y
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
    rw [norm_neg, QWDouble.den, show -1 - ((i + 1 : ℕ) : ℤ) = -2 - (i : ℤ) by push_cast; ring]
    ring

end

lemma VV_of_sides {z : ℂ} (hz : ‖z‖ < 1) (K : ℝ)
    (h1 : ∀ Y, ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 * den z ((i : ℤ) + 1) ≤ K * mass z)
    (h2 : ∀ Y, ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 * den z (-2 - (i : ℤ)) ≤ K * mass z) :
    VV z ≤ (5 + 5 * K) * mass z := by
  have sm := QWDouble.den_summable hz
  have part (f : ℕ → ℤ) (hf : Function.Injective f) (Z : ℕ) :
      ∑ i ∈ range Z, den z (f i) ≤ mass z := by
    have := sm.sum_le_tsum ((range Z).map ⟨f, hf⟩) fun x _ => QWDouble.den_nonneg z x
    rw [sum_map] at this; exact this
  have one (x : ℤ) : den z x ≤ mass z := sm.le_tsum x fun y _ => QWDouble.den_nonneg z y
  obtain ⟨a1, a2, a3⟩ := QWDouble.int_sum0 (QWDouble.VV_summable hz)
  have r : ∑' i : ℕ, (1 + (((i : ℤ) + 1 : ℤ) : ℝ) ^ 2) * den z ((i : ℤ) + 1) ≤
      (1 + K) * mass z := by
    refine a1.summable.tsum_le_of_sum_range_le fun Y => ?_
    have e : ∑ i ∈ range Y, (1 + (((i : ℤ) + 1 : ℤ) : ℝ) ^ 2) * den z ((i : ℤ) + 1) =
        ∑ i ∈ range Y, den z ((i : ℤ) + 1) +
          ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 * den z ((i : ℤ) + 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      push_cast; ring
    rw [e]
    have := part (fun i => (i : ℤ) + 1) (fun a b h => by simp only at h; omega) Y
    linarith [h1 Y]
  have l : ∑' i : ℕ, (1 + ((-1 - (i : ℤ) : ℤ) : ℝ) ^ 2) * den z (-1 - (i : ℤ)) ≤
      (3 + 4 * K) * mass z := by
    refine a2.summable.tsum_le_of_sum_range_le fun Y => ?_
    have nn (i : ℕ) : 0 ≤ (1 + ((-1 - (i : ℤ) : ℤ) : ℝ) ^ 2) * den z (-1 - (i : ℤ)) :=
      mul_nonneg (by positivity) (QWDouble.den_nonneg _ _)
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ Y)) fun i _ _ => nn i).trans ?_
    rw [sum_range_succ']
    have e : ∑ i ∈ range Y, (1 + ((-1 - ((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2) *
        den z (-1 - ((i + 1 : ℕ) : ℤ)) ≤ ∑ i ∈ range Y, den z (-2 - (i : ℤ)) +
          4 * ∑ i ∈ range Y, ((i : ℝ) + 1) ^ 2 * den z (-2 - (i : ℤ)) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [show -1 - ((i + 1 : ℕ) : ℤ) = -2 - (i : ℤ) by push_cast; ring]
      have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have w : 1 + ((-2 - (i : ℤ) : ℤ) : ℝ) ^ 2 ≤ 1 + 4 * ((i : ℝ) + 1) ^ 2 := by
        push_cast; nlinarith
      have := mul_le_mul_of_nonneg_right w (QWDouble.den_nonneg z (-2 - (i : ℤ)))
      linarith
    have f : (1 + ((-1 - ((0 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2) * den z (-1 - ((0 : ℕ) : ℤ)) =
        2 * den z (-1) := by
      rw [show -1 - ((0 : ℕ) : ℤ) = -1 by norm_num]; push_cast; ring
    rw [f]
    have := part (fun i => -2 - (i : ℤ)) (fun a b h => by simp only at h; omega) Y
    linarith [h2 Y, one (-1)]
  have o : (1 + ((0 : ℤ) : ℝ) ^ 2) * den z 0 ≤ mass z := by
    have := one 0
    push_cast; linarith
  rw [QWDouble.VV, a3]
  linarith

lemma zz_polar (d θ : ℝ) : zz d θ = ((Real.exp (-d / 4) : ℝ) : ℂ) ^ 2 *
    (⟨Real.cos θ, Real.sin θ⟩ : ℂ) := by
  have e : Real.exp (-d / 2) = Real.exp (-d / 4) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [← Complex.ofReal_pow, ← e, zz]
  apply Complex.ext
  · rw [Complex.exp_re, Complex.re_ofReal_mul]
  · rw [Complex.exp_im, Complex.im_ofReal_mul]

lemma zz_nrm (d θ : ℝ) : ‖zz d θ‖ = Real.exp (-d / 2) := by
  rw [zz, Complex.norm_exp]

/-- Case A, the moments; from `block_contract` and the proof of `half_bound`. -/
theorem moment_flux (e : ℝ) (he : 0 < e) : ∃ C d₀ : ℝ, 1 ≤ C ∧ 0 < d₀ ∧ ∀ (θ' d : ℝ) (k : ℕ),
    0 < d → d ≤ d₀ → e ≤ d * DD k θ' → VV (zz d θ') ≤ C * F k ^ 2 * mass (zz d θ') := by
  have s2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have s1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (200 * Real.sqrt 2 / e) s1
  rw [div_lt_iff₀ he] at hn
  have two : (1 : ℝ) ≤ (2 ^ (n + 4)) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
  refine ⟨50 * (2 ^ (n + 4)) ^ 2, 1 / 10, by linarith, by norm_num, fun θ' d k d0 d1 hd => ?_⟩
  have hz : ‖zz d θ'‖ < 1 := by
    rw [zz_nrm, Real.exp_lt_one_iff]; linarith
  have big : 200 ≤ d * DD (k + n + 3) θ' := by
    have a := O.DD_pow k n θ'
    have b := O.DD_mono (show k + n ≤ k + n + 3 by omega) θ'
    have c := mul_le_mul_of_nonneg_left a d0.le
    have f := mul_le_mul_of_nonneg_right hd (pow_pos s2 n).le
    have g := mul_le_mul_of_nonneg_left b d0.le
    have : Real.sqrt 2 * 200 ≤ Real.sqrt 2 * (d * DD (k + n) θ') := by linarith
    exact (le_of_mul_le_mul_left this s2).trans g
  have hD : 64 ≤ (1 - Real.exp (-d / 4) ^ 2) * QWUpper.D (SS (Real.cos θ') (Real.sin θ')
      (k + n + 3)) := by
    have ex : Real.exp (-d / 4) ^ 2 = Real.exp (-(d / 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have b : 32 / 100 * d ≤ 1 - Real.exp (-d / 4) ^ 2 := by
      rw [ex, Real.exp_neg]
      have p := Real.add_one_le_exp (d / 2)
      have q : (Real.exp (d / 2))⁻¹ ≤ (d / 2 + 1)⁻¹ := inv_anti₀ (by linarith) p
      have r : (d / 2 + 1)⁻¹ ≤ 1 - 32 / 100 * d := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      linarith
    have D0 := (O.DD_pos (k + n + 3) θ').le
    have := mul_le_mul_of_nonneg_right b D0
    change 64 ≤ (1 - Real.exp (-d / 4) ^ 2) * DD (k + n + 3) θ'
    linarith
  have sd := sides (Real.cos_sq_add_sin_sq θ') (Real.exp_pos (-d / 4))
    (Real.exp_lt_one_iff.2 (by linarith)) (zz_polar d θ') hz (k + n) hD
  have v := VV_of_sides hz _ (fun Y => (sd Y).1) fun Y => (sd Y).2
  have m0 : 0 ≤ mass (zz d θ') := tsum_nonneg (QWDouble.den_nonneg _)
  have f1 : (1 : ℝ) ≤ Nat.fib (k + n + 5) := by
    exact_mod_cast Nat.fib_pos.2 (by omega)
  have f2 : (Nat.fib (k + n + 5) : ℝ) ≤ 2 ^ (n + 4) * F k := by
    have := QWDouble.fib_double (k + 1) (n + 4) (by omega)
    rw [show k + 1 + (n + 4) = k + n + 5 by ring] at this
    unfold F; exact_mod_cast this
  have f3 := pow_le_pow_left₀ (by linarith) f2 2
  rw [mul_pow] at f3
  have f4 : (1 : ℝ) ≤ (Nat.fib (k + n + 5) : ℝ) ^ 2 := one_le_pow₀ f1
  refine v.trans (mul_le_mul_of_nonneg_right ?_ m0)
  linarith

end U1
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
noncomputable section
namespace QX
namespace U2

/-- the site matrix at an integer is one at a natural number -/
lemma TI_nat (z : ℂ) (x : ℤ) : ∃ y : ℕ, TI z x = TZ z y := by
  obtain ⟨v0, v1, -⟩ := QWDouble.fibWord_values
  rcases QWDouble.fibWord_cases x with h | h
  · refine ⟨0, ?_⟩
    unfold TI TZ
    rw [if_pos h, if_pos (by exact_mod_cast v0)]
  · refine ⟨1, ?_⟩
    unfold TI TZ
    rw [if_neg (by rw [h]; exact one_ne_zero), if_neg (by push_cast; rw [v1]; exact one_ne_zero)]

lemma TI_congr (z : ℂ) {x y : ℤ} (h : fibWord x = fibWord y) : TI z x = TI z y := by
  unfold TI; rw [h]

lemma TI_det {z : ℂ} (hz : z ≠ 0) (x : ℤ) : (TI z x).det = 1 := by
  obtain ⟨y, h⟩ := TI_nat z x
  rw [h, QWDouble.TZ_det hz]

lemma PI_append (z : ℂ) (L K : ℕ) (x : ℤ) : PI z x (L + K) = PI z (x + L) K * PI z x L := by
  induction L generalizing x with
  | zero => simp [PI]
  | succ L ih =>
    rw [show L + 1 + K = (L + K) + 1 by ring, PI, ih, PI, Matrix.mul_assoc,
      show x + 1 + (L : ℤ) = x + ((L + 1 : ℕ) : ℤ) by push_cast; ring]

lemma PI_one (z : ℂ) (x : ℤ) : PI z x 1 = TI z (x + 1) := by
  rw [PI, PI, Matrix.one_mul]

lemma PI_snoc (z : ℂ) (L : ℕ) (x : ℤ) : PI z x (L + 1) = TI z (x + L + 1) * PI z x L := by
  rw [PI_append, PI_one]

lemma PI_det {z : ℂ} (hz : z ≠ 0) (L : ℕ) (x : ℤ) : (PI z x L).det = 1 := by
  induction L generalizing x with
  | zero => rw [PI, Matrix.det_one]
  | succ L ih => rw [PI, Matrix.det_mul, ih, TI_det hz, one_mul]

lemma PI_shift (z : ℂ) (L : ℕ) (x y : ℤ)
    (h : ∀ i : ℤ, 1 ≤ i → i ≤ L → fibWord (x + i) = fibWord (y + i)) :
    PI z x L = PI z y L := by
  induction L generalizing x y with
  | zero => rfl
  | succ L ih =>
    have h1 := ih (x + 1) (y + 1) fun i hi hL => by
      have := h (i + 1) (by omega) (by push_cast; omega)
      rwa [show x + 1 + i = x + (i + 1) by ring, show y + 1 + i = y + (i + 1) by ring]
    rw [PI, PI, h1, TI_congr z (h 1 le_rfl (by push_cast; omega))]

lemma PI_PZ (z : ℂ) (L x : ℕ) : PI z (x : ℤ) L = PZ z x L := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih =>
    have := ih (x + 1)
    push_cast at this
    rw [PI, PZ, this]
    unfold TI TZ
    push_cast
    rfl

/-- the trace does not change if the window slides over a repeated letter -/
lemma slide {z : ℂ} (hz : z ≠ 0) (x : ℤ) (L : ℕ)
    (h : fibWord (x + L + 1) = fibWord (x + 1)) :
    (PI z (x + 1) L).trace = (PI z x L).trace := by
  have e1 : PI z x (L + 1) = TI z (x + 1) * PI z x L := by rw [PI_snoc, TI_congr z h]
  rw [PI] at e1
  have hu : IsUnit (TI z (x + 1)).det := by rw [TI_det hz]; exact isUnit_one
  have e3 : PI z (x + 1) L = TI z (x + 1) * PI z x L * (TI z (x + 1))⁻¹ := by
    rw [← e1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [e3, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

theorem bad_left (f : ℕ) (hf : 1 ≤ f) (N : ℤ) : ∃ m : ℤ, m < N ∧ Bad f m := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = N.natAbs + 5 := ⟨_, rfl⟩
  have a0 := QWDouble.alpha_pos
  have a1 : alpha < 1 := by linarith [QWDouble.alpha_bounds.2]
  have g : f + 2 * n + 1 ≤ Nat.fib (f + 2 * n + 1) := Nat.le_fib_self (by omega)
  refine ⟨-(Nat.fib (f + 2 * n + 1) : ℤ), by omega, ?_⟩
  have e1 := QWDouble.fib_alpha f
  have e2 := QWDouble.fib_alpha (f + 2 * n)
  have s : (-1 : ℝ) ^ (f + 2 * n) = (-1) ^ f := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [s] at e2
  have p0 : 0 < alpha ^ (f + 2 * n + 1) := pow_pos a0 _
  have p1 : alpha ^ (f + 2 * n + 1) < alpha ^ (f + 1) :=
    pow_lt_pow_right_of_lt_one₀ a0 a1 (by omega)
  have p2 : alpha ^ (f + 1) < 1 := pow_lt_one₀ a0.le a1 (by omega)
  unfold Bad
  set P := alpha ^ (f + 2 * n + 1)
  set Q := alpha ^ (f + 1)
  rcases Nat.even_or_odd f with ev | od
  · rw [ev.neg_one_pow, one_mul] at e1 e2
    have h1 : Int.floor (((-(Nat.fib (f + 2 * n + 1) : ℤ) : ℤ) : ℝ) * alpha) =
        -(Nat.fib (f + 2 * n) : ℤ) - 1 := by
      rw [Int.floor_eq_iff]; push_cast
      constructor <;> linarith
    have h2 : (Nat.fib f : ℤ) - Nat.fib (f + 2 * n) ≤
        Int.floor (((Nat.fib (f + 1) + -(Nat.fib (f + 2 * n + 1) : ℤ) : ℤ) : ℝ) * alpha) := by
      rw [Int.le_floor]; push_cast
      linarith
    rw [h1]
    omega
  · rw [od.neg_one_pow, neg_one_mul] at e1 e2
    have h1 : Int.floor (((-(Nat.fib (f + 2 * n + 1) : ℤ) : ℤ) : ℝ) * alpha) =
        -(Nat.fib (f + 2 * n) : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast
      constructor <;> linarith
    have h2 : Int.floor (((Nat.fib (f + 1) + -(Nat.fib (f + 2 * n + 1) : ℤ) : ℤ) : ℝ) * alpha) <
        (Nat.fib f : ℤ) - Nat.fib (f + 2 * n) := by
      rw [Int.floor_lt]; push_cast
      linarith
    rw [h1]
    omega

/-- Transfer matrices and window traces on the integers. -/
theorem window {z : ℂ} (hz : z ≠ 0) {f : ℕ} (hf : 1 ≤ f) {m : ℤ} (h : ¬ Bad f m) :
    (PI z (m - 1) (Nat.fib (f + 1))).trace = tr z f := by
  obtain ⟨a, ha, ba⟩ := bad_left f hf m
  have restart {b : ℤ} (hb : Bad f b) : (PI z b (Nat.fib (f + 1))).trace = tr z f := by
    have e : PI z b (Nat.fib (f + 1)) = PI z ((0 : ℕ) : ℤ) (Nat.fib (f + 1)) :=
      PI_shift z _ _ _ fun i h1 h2 => by
        rw [QWDouble.bad_restart hf hb i h1 h2, Nat.cast_zero, zero_add]
    rw [e, PI_PZ]; rfl
  have key (n : ℕ) : Bad f (a + n + 1) ∨ (PI z (a + n) (Nat.fib (f + 1))).trace = tr z f := by
    induction n with
    | zero => right; rw [Nat.cast_zero, add_zero]; exact restart ba
    | succ n ih =>
      by_cases b2 : Bad f (a + (n + 1 : ℕ) + 1)
      · exact Or.inl b2
      right
      push_cast at b2 ⊢
      rw [← add_assoc] at b2 ⊢
      by_cases b1 : Bad f (a + n + 1)
      · exact restart b1
      · rw [← ih.resolve_left b1]
        refine slide hz _ _ ?_
        rw [← QWDouble.word_shift b1 b2]; congr 1; ring
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - 1 - a by omega)
  have := key n
  rw [← hn, show a + (m - 1 - a) = m - 1 by ring, sub_add_cancel] at this
  exact this.resolve_left h

/-- a solution is carried by the products -/
lemma carry {z : ℂ} (Φ : ℤ → Fin 2 → ℂ) (hΦ : ∀ x, Φ x = (TI z x).mulVec (Φ (x - 1)))
    (L : ℕ) (x : ℤ) : Φ (x + L) = (PI z x L).mulVec (Φ x) := by
  induction L generalizing x with
  | zero => rw [PI, Matrix.one_mulVec, Nat.cast_zero, add_zero]
  | succ L ih =>
    have := ih (x + 1)
    rw [hΦ (x + 1), add_sub_cancel_right, Matrix.mulVec_mulVec] at this
    rw [PI, ← this]; congr 1; push_cast; ring

/-- The three-term relation away from the source. -/
theorem three {z : ℂ} (hz : z ≠ 0) {f : ℕ} (hf : 1 ≤ f) {c : ℤ} (h : Cov f c)
    (Φ : ℤ → Fin 2 → ℂ) (hΦ : ∀ x, Φ x = (TI z x).mulVec (Φ (x - 1))) :
    Φ (c + Nat.fib (f + 1)) + Φ (c - Nat.fib (f + 1)) = tr z f • Φ c := by
  have fp := QWDouble.fib_pos' f
  have e1 : PI z c (Nat.fib (f + 1)) = PI z (c - Nat.fib (f + 1)) (Nat.fib (f + 1)) := by
    refine PI_shift z _ _ _ fun i hi hL => ?_
    rw [← QWDouble.word_shift (h (c - Nat.fib (f + 1) + i) (by omega) (by omega))
      (h (c - Nat.fib (f + 1) + i + 1) (by omega) (by omega))]
    congr 1; ring
  have e2 := window hz hf (h (c - Nat.fib (f + 1) + 1) le_rfl (by omega))
  rw [add_sub_cancel_right] at e2
  have a := carry Φ hΦ (Nat.fib (f + 1)) c
  have b := carry Φ hΦ (Nat.fib (f + 1)) (c - Nat.fib (f + 1))
  rw [sub_add_cancel] at b
  have d := PI_det hz (Nat.fib (f + 1)) (c - Nat.fib (f + 1))
  rw [a, e1, b, ← e2]
  generalize PI z (c - Nat.fib (f + 1)) (Nat.fib (f + 1)) = M at d ⊢
  generalize Φ (c - Nat.fib (f + 1)) = v
  rw [Matrix.det_fin_two] at d
  funext i
  fin_cases i
  · simp only [Matrix.trace_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
    linear_combination (-(v 0)) * d
  · simp only [Matrix.trace_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
    linear_combination (-(v 1)) * d

theorem Phih_sol {z : ℂ} (hz : z ≠ 0) (x : ℤ) :
    Phih z x = (TI z x).mulVec (Phih z (x - 1)) := by
  by_cases hx : 0 ≤ x
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    unfold Phih
    rw [if_pos (by omega), if_pos (by omega), show ((n : ℤ) + 1).toNat = n + 1 by omega,
      show ((n : ℤ) - 1 + 1).toNat = n by omega, PI_snoc, ← Matrix.mulVec_mulVec,
      show (-1 : ℤ) + n + 1 = n by ring]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1 - x by omega)
    have e : Phih z x = (PI z x n)⁻¹.mulVec ![1, 0] := by
      unfold Phih
      split_ifs with h
      · obtain rfl : x = -1 := by omega
        obtain rfl : n = 0 := by omega
        rw [show ((-1 : ℤ) + 1).toNat = 0 by omega, PI, inv_one]
      · rw [show (-1 - x).toNat = n by omega]
    have hu : IsUnit (TI z x).det := by rw [TI_det hz]; exact isUnit_one
    rw [e]
    unfold Phih
    rw [if_neg (by omega), show (-1 - (x - 1)).toNat = n + 1 by omega, PI, sub_add_cancel,
      Matrix.mul_inv_rev, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mul]

end U2
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
noncomputable section
namespace QX
namespace U2

/-- the walk equation at an integer site in transfer form -/
lemma transfer {z : ℂ} (hz : z ≠ 0) (x : ℤ) {a a' b b' : ℂ}
    (h1 : a' = z * (coinU x * a + coinV x * b'))
    (h2 : b = z * (-coinV x * a + coinU x * b')) :
    (![a', b'] : Fin 2 → ℂ) = (TI z x).mulVec ![a, b] := by
  rcases QWDouble.coin_cases x with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · rw [c1, c2] at h1 h2
    rw [TI, if_pos c3]
    funext i; fin_cases i
    · change a' = (Matrix.mulVec _ _) 0
      rw [QWDouble.mv0, h1, h2]
      change _ = 5 / 3 * z * a + 4 / 3 * (z * (-(4 / 5) * a + 3 / 5 * b'))
      ring
    · change b' = (Matrix.mulVec _ _) 1
      rw [QWDouble.mv1, h2]
      change _ = 4 / 3 * a + 5 / 3 * z⁻¹ * (z * (-(4 / 5) * a + 3 / 5 * b'))
      field_simp; ring
  · rw [c1, c2] at h1 h2
    rw [TI, if_neg (by rw [c3]; exact one_ne_zero)]
    funext i; fin_cases i
    · change a' = (Matrix.mulVec _ _) 0
      rw [QWDouble.mv0, h1, h2]
      change _ = 13 / 12 * z * a + 5 / 12 * (z * (-(5 / 13) * a + 12 / 13 * b'))
      ring
    · change b' = (Matrix.mulVec _ _) 1
      rw [QWDouble.mv1, h2]
      change _ = 5 / 12 * a + 13 / 12 * z⁻¹ * (z * (-(5 / 13) * a + 12 / 13 * b'))
      field_simp; ring

theorem Psi_sol {z : ℂ} (hz : z ≠ 0) (h1 : ‖z‖ < 1) (x : ℤ) :
    Psi z x = (TI z x).mulVec (Psi z (x - 1)) + if x = -1 then ![1, 0] else 0 := by
  have m := QWDouble.gM_step h1 (x - 1)
  rw [sub_add_cancel] at m
  unfold Psi
  rw [sub_add_cancel]
  split_ifs with hx
  · subst hx
    rw [← transfer hz (-1) (a' := z * (coinU (-1) * gP z (-1) + coinV (-1) * gM z (-1))) rfl m,
      show (-1 : ℤ) + 1 = 0 by norm_num, QWDouble.gP_zero h1]
    funext i; fin_cases i
    · exact add_comm _ _
    · change _ = _ + (0 : ℂ)
      rw [add_zero]; rfl
  · have p := QWDouble.gP_step h1 (x + 1) (by omega)
    rw [add_sub_cancel_right] at p
    rw [add_zero]
    exact transfer hz x p m

/-- the homogeneous solution that equals `Psi` at the sites below `-1` -/
def Lft (z : ℂ) (x : ℤ) : Fin 2 → ℂ := Psi z x - if -1 ≤ x then Phih z x else 0

lemma Phih_src (z : ℂ) : Phih z (-1) = ![1, 0] := by
  unfold Phih
  rw [if_pos le_rfl, show ((-1 : ℤ) + 1).toNat = 0 by omega, PI, Matrix.one_mulVec]

lemma Lft_sol {z : ℂ} (hz : z ≠ 0) (h1 : ‖z‖ < 1) (x : ℤ) :
    Lft z x = (TI z x).mulVec (Lft z (x - 1)) := by
  unfold Lft
  rw [Matrix.mulVec_sub, Psi_sol hz h1 x]
  rcases lt_trichotomy x (-1) with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Matrix.mulVec_zero, add_zero]
  · subst h
    rw [if_pos rfl, if_pos le_rfl, if_neg (by omega), Matrix.mulVec_zero, Phih_src]
    abel
  · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), ← Phih_sol hz x, add_zero]

/-- The three-term relation with the source. -/
theorem three_src {z : ℂ} (hz : z ≠ 0) (h1 : ‖z‖ < 1) {f : ℕ} (hf : 1 ≤ f) {c : ℤ}
    (h : Cov f c) : Psi z (c + Nat.fib (f + 1)) + Psi z (c - Nat.fib (f + 1)) =
      tr z f • Psi z c + err z c (Nat.fib (f + 1)) := by
  have a := three hz hf h (Lft z) (Lft_sol hz h1)
  have b := three hz hf h (Phih z) (Phih_sol hz)
  have fp := QWDouble.fib_pos' f
  unfold Lft at a
  unfold err
  generalize (Nat.fib (f + 1) : ℤ) = F at *
  by_cases h1 : -1 ≤ c - F
  · rw [if_pos (by omega), if_pos h1, if_pos (by omega), smul_sub, ← b] at a
    rw [if_neg (by omega), if_neg (by omega), add_zero]
    linear_combination (exp := 1) a
  by_cases h2 : -1 ≤ c
  · rw [if_pos (by omega), if_neg h1, if_pos h2, smul_sub, ← b] at a
    rw [if_pos ⟨by omega, h2⟩]
    linear_combination (exp := 1) a
  by_cases h3 : -1 ≤ c + F
  · rw [if_pos h3, if_neg h1, if_neg h2] at a
    rw [if_neg (by omega), if_pos ⟨by omega, h3⟩]
    rw [sub_zero, sub_zero] at a
    linear_combination (exp := 1) a
  · rw [if_neg h3, if_neg h1, if_neg h2, sub_zero, sub_zero, sub_zero] at a
    rw [if_neg (by omega), if_neg (by omega), add_zero]
    exact a

lemma sq_add_le (a b : ℂ) (t : ℝ) (ht : 0 < t) :
    ‖a + b‖ ^ 2 ≤ (1 + t) * ‖a‖ ^ 2 + (1 + 1 / t) * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have e : (1 + t) * ‖a‖ ^ 2 + (1 + 1 / t) * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2 =
      (t * ‖a‖ - ‖b‖) ^ 2 / t := by field_simp; ring
  have : 0 ≤ (t * ‖a‖ - ‖b‖) ^ 2 / t := by positivity
  linarith

lemma N2_add (v w : Fin 2 → ℂ) : N2 (v + w) ≤ 101 / 100 * N2 v + 101 * N2 w := by
  have a := sq_add_le (v 0) (w 0) (1 / 100) (by norm_num)
  have b := sq_add_le (v 1) (w 1) (1 / 100) (by norm_num)
  unfold N2
  simp only [Pi.add_apply]
  norm_num at a b
  linarith

lemma N2_add2 (v w : Fin 2 → ℂ) : N2 (v + w) ≤ 2 * (N2 v + N2 w) := by
  have a := QWDouble.nrm_add (v 0) (w 0)
  have b := QWDouble.nrm_add (v 1) (w 1)
  unfold N2
  simp only [Pi.add_apply]
  linarith

lemma N2_neg (v : Fin 2 → ℂ) : N2 (-v) = N2 v := by
  unfold N2; simp only [Pi.neg_apply, norm_neg]

lemma N2_zero : N2 0 = 0 := by
  unfold N2; simp only [Pi.zero_apply, norm_zero]; norm_num

lemma N2_smul (t : ℂ) (v : Fin 2 → ℂ) : N2 (t • v) = ‖t‖ ^ 2 * N2 v := by
  unfold N2; simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; ring

lemma one_step {z : ℂ} (h1 : 9 / 10 ≤ ‖z‖) (h2 : ‖z‖ < 1) (x : ℤ) (v : Fin 2 → ℂ) :
    N2 ((TI z x).mulVec v) ≤ 11 * N2 v := by
  obtain ⟨y, h⟩ := TI_nat z x
  rw [h]; exact QWDouble.N2_step h1 h2.le y v

/-- the homogeneous solution in the window, cut off outside -/
def cut (z : ℂ) (W x : ℤ) : ℝ := if x ∈ Icc (-W) W then N2 (Phih z x) else 0

lemma cut_nonneg (z : ℂ) (W x : ℤ) : 0 ≤ cut z W x := by
  unfold cut; split_ifs
  · exact QWDouble.N2_nonneg _
  · exact le_rfl

lemma cut_sum (z : ℂ) (W : ℤ) : HasSum (cut z W) (∑ x ∈ Icc (-W) W, N2 (Phih z x)) := by
  have h : HasSum (cut z W) (∑ x ∈ Icc (-W) W, cut z W x) :=
    hasSum_sum_of_ne_finset_zero fun x hx => by unfold cut; rw [if_neg hx]
  rwa [sum_congr rfl fun x hx => show cut z W x = N2 (Phih z x) by unfold cut; rw [if_pos hx]]
    at h

/-- from `y - s` to `y`, at most two steps -/
lemma few_steps {z : ℂ} (h1 : 9 / 10 ≤ ‖z‖) (h2 : ‖z‖ < 1) {W : ℤ} (hW : 1 ≤ W) (y s : ℤ)
    (s0 : 0 ≤ s) (s2 : s ≤ 2) :
    N2 (Psi z y) ≤ 12221 / 100 * N2 (Psi z (y - s)) + 101 * cut z W y := by
  have hz : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have two (Φ : ℤ → Fin 2 → ℂ) (h : ∀ x, y - s < x → x ≤ y → Φ x = (TI z x).mulVec (Φ (x - 1))) :
      N2 (Φ y) ≤ 121 * N2 (Φ (y - s)) := by
    have p := QWDouble.N2_nonneg (Φ (y - s))
    obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    · rw [sub_zero] at p ⊢; linarith
    · have a := one_step h1 h2 y (Φ (y - 1))
      rw [← h y (by omega) le_rfl] at a; linarith
    · have a := one_step h1 h2 y (Φ (y - 1))
      have b := one_step h1 h2 (y - 1) (Φ (y - 1 - 1))
      rw [← h y (by omega) le_rfl] at a
      rw [← h (y - 1) (by omega) (by omega), sub_sub, show (1 : ℤ) + 1 = 2 by norm_num] at b
      linarith
  have c0 := cut_nonneg z W y
  have p := QWDouble.N2_nonneg (Psi z (y - s))
  by_cases hs : y - s < -1 ∧ -1 ≤ y
  · have a := two (Lft z) fun x _ _ => Lft_sol hz h2 x
    have e : Lft z (y - s) = Psi z (y - s) := by unfold Lft; rw [if_neg (by omega), sub_zero]
    have e' : Psi z y = Lft z y + Phih z y := by
      unfold Lft; rw [if_pos hs.2, sub_add_cancel]
    have c : cut z W y = N2 (Phih z y) := by
      unfold cut; rw [if_pos (mem_Icc.2 ⟨by omega, by omega⟩)]
    rw [e] at a
    rw [e', c]
    have := N2_add (Lft z y) (Phih z y)
    linarith
  · have a := two (Psi z) fun x hx hy => by
      rw [Psi_sol hz h2 x, if_neg fun h => hs ⟨by omega, by omega⟩, add_zero]
    linarith

lemma err_le (z : ℂ) (c W : ℤ) (F : ℕ) (hF : 1 ≤ F) (hW : (F : ℤ) + 1 ≤ W) :
    N2 (err z c F) ≤ cut z W (c + F) + cut z W (c - F) := by
  have a := cut_nonneg z W (c + F)
  have b := cut_nonneg z W (c - F)
  unfold err
  split_ifs with h1 h2
  · have : cut z W (c - F) = N2 (Phih z (c - F)) := by
      unfold cut; rw [if_pos (mem_Icc.2 ⟨by omega, by omega⟩)]
    rw [N2_neg]; linarith
  · have : cut z W (c + F) = N2 (Phih z (c + F)) := by
      unfold cut; rw [if_pos (mem_Icc.2 ⟨by omega, by omega⟩)]
    linarith
  · rw [N2_zero]; linarith

/-- mass at a covered centre with a large trace -/
lemma centre {z : ℂ} (h1 : 9 / 10 ≤ ‖z‖) (h2 : ‖z‖ < 1) {f : ℕ} (hf : 1 ≤ f) {c W : ℤ}
    (h : Cov f c) (ht : 220 ≤ ‖tr z f‖) (hW : (Nat.fib (f + 1) : ℤ) + 1 ≤ W) :
    48400 * N2 (Psi z c) ≤
      202 / 100 * (N2 (Psi z (c + Nat.fib (f + 1))) + N2 (Psi z (c - Nat.fib (f + 1)))) +
      101 * (cut z W (c + Nat.fib (f + 1)) + cut z W (c - Nat.fib (f + 1))) := by
  have hz : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have e := three_src hz h2 hf h
  have e' : tr z f • Psi z c = (Psi z (c + Nat.fib (f + 1)) + Psi z (c - Nat.fib (f + 1))) +
      -err z c (Nat.fib (f + 1)) := by rw [e, add_neg_cancel_right]
  have a := N2_add (Psi z (c + Nat.fib (f + 1)) + Psi z (c - Nat.fib (f + 1)))
    (-err z c (Nat.fib (f + 1)))
  rw [← e', N2_smul, N2_neg] at a
  have b := N2_add2 (Psi z (c + Nat.fib (f + 1))) (Psi z (c - Nat.fib (f + 1)))
  have d := err_le z c W (Nat.fib (f + 1)) (Nat.fib_pos.2 (by omega)) hW
  have t2 : (48400 : ℝ) ≤ ‖tr z f‖ ^ 2 := by nlinarith
  have t3 := mul_le_mul_of_nonneg_right t2 (QWDouble.N2_nonneg (Psi z c))
  linarith

lemma mass_sum {z : ℂ} (h : ‖z‖ < 1) : HasSum (fun x => N2 (Psi z x)) (mass z) := by
  have a := (QWDouble.P_summable0 h).hasSum
  have b := (QWDouble.M_summable0 h).hasSum
  have a' : HasSum (fun x : ℤ => ‖gP z (x + 1)‖ ^ 2) (∑' x, ‖gP z x‖ ^ 2) :=
    (Equiv.addRight (1 : ℤ)).hasSum_iff.2 a
  have e : mass z = (∑' x, ‖gP z x‖ ^ 2) + ∑' x, ‖gM z x‖ ^ 2 :=
    (QWDouble.P_summable0 h).tsum_add (QWDouble.M_summable0 h)
  rw [e]
  exact a'.add b

/-- the part of a neighbour in the bound of the mass at one site -/
def nb (z : ℂ) (W x : ℤ) : ℝ := 6 / 1000 * N2 (Psi z x) + 3 / 10 * cut z W x

lemma nb_nonneg (z : ℂ) (W x : ℤ) : 0 ≤ nb z W x := by
  have a := QWDouble.N2_nonneg (Psi z x)
  have b := cut_nonneg z W x
  unfold nb; linarith

/-- the mass at one site against the twelve neighbours -/
lemma site {z : ℂ} (h1 : 9 / 10 ≤ ‖z‖) (h2 : ‖z‖ < 1) {l : ℕ} (hl : 4 ≤ l)
    (t1 : 220 ≤ ‖tr z l‖) (t2 : 220 ≤ ‖tr z (l + 1)‖) (y : ℤ) :
    N2 (Psi z y) ≤ ∑ s ∈ range 3, ∑ j ∈ range 2,
      (nb z (Nat.fib (l + 2) + 1) (y + (-(s : ℤ) + Nat.fib (l + j + 1))) +
        nb z (Nat.fib (l + 2) + 1) (y + (-(s : ℤ) - Nat.fib (l + j + 1)))) +
      101 * cut z (Nat.fib (l + 2) + 1) y := by
  have fm : Nat.fib (l + 1) ≤ Nat.fib (l + 2) := Nat.fib_mono (by omega)
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = Nat.fib (l + 2) + 1 := ⟨_, rfl⟩
  rw [← hW]
  have one (s j : ℕ) (hs : s < 3) (hj : j < 2) (hc : Cov (l + j) (y - s))
      (ht : 220 ≤ ‖tr z (l + j)‖) (hf : (Nat.fib (l + j + 1) : ℤ) + 1 ≤ W) :
      N2 (Psi z y) ≤ ∑ s ∈ range 3, ∑ j ∈ range 2,
        (nb z W (y + (-(s : ℤ) + Nat.fib (l + j + 1))) +
          nb z W (y + (-(s : ℤ) - Nat.fib (l + j + 1)))) + 101 * cut z W y := by
    have a := few_steps h1 h2 (W := W) (by omega) y s (by omega) (by omega)
    have b := centre h1 h2 (by omega) hc ht hf
    have q1 := single_le_sum (f := fun j : ℕ => nb z W (y + (-(s : ℤ) + Nat.fib (l + j + 1))) +
      nb z W (y + (-(s : ℤ) - Nat.fib (l + j + 1))))
      (fun _ _ => add_nonneg (nb_nonneg _ _ _) (nb_nonneg _ _ _)) (mem_range.2 hj)
    have q2 := q1.trans (single_le_sum (f := fun s : ℕ => ∑ j ∈ range 2,
      (nb z W (y + (-(s : ℤ) + Nat.fib (l + j + 1))) +
        nb z W (y + (-(s : ℤ) - Nat.fib (l + j + 1)))))
      (fun _ _ => sum_nonneg fun _ _ => add_nonneg (nb_nonneg _ _ _) (nb_nonneg _ _ _))
      (mem_range.2 hs))
    refine le_trans ?_ (add_le_add_left q2 _)
    beta_reduce
    rw [show y + (-(s : ℤ) + Nat.fib (l + j + 1)) = y - s + Nat.fib (l + j + 1) by ring,
      show y + (-(s : ℤ) - Nat.fib (l + j + 1)) = y - s - Nat.fib (l + j + 1) by ring]
    unfold nb
    have p1 := QWDouble.N2_nonneg (Psi z (y - s + Nat.fib (l + j + 1)))
    have p2 := QWDouble.N2_nonneg (Psi z (y - s - Nat.fib (l + j + 1)))
    have p3 := cut_nonneg z W (y - s + Nat.fib (l + j + 1))
    have p4 := cut_nonneg z W (y - s - Nat.fib (l + j + 1))
    linarith
  obtain ⟨s, s0, s2, hc⟩ := QWDouble.cover hl y
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le s0
  rcases hc with hc | hc
  · exact one s 0 (by omega) (by omega) hc t1 (by rw [add_zero]; omega)
  · exact one s 1 (by omega) (by omega) hc t2 (by rw [hW])

/-- The mass bound from two large traces. -/
theorem mass_src : ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : ℂ) (l : ℕ), 4 ≤ l → 9 / 10 ≤ ‖z‖ → ‖z‖ < 1 →
    220 ≤ ‖tr z l‖ → 220 ≤ ‖tr z (l + 1)‖ →
    mass z ≤ C * ∑ x ∈ Finset.Icc (-((Nat.fib (l + 2) : ℤ) + 1)) ((Nat.fib (l + 2) : ℤ) + 1),
      N2 (Phih z x) := by
  refine ⟨200, by norm_num, fun z l hl h1 h2 t1 t2 => ?_⟩
  have M := mass_sum h2
  have S := cut_sum z (Nat.fib (l + 2) + 1)
  have S0 : 0 ≤ ∑ x ∈ Finset.Icc (-((Nat.fib (l + 2) : ℤ) + 1)) ((Nat.fib (l + 2) : ℤ) + 1),
    N2 (Phih z x) := sum_nonneg fun _ _ => QWDouble.N2_nonneg _
  set T := ∑ x ∈ Finset.Icc (-((Nat.fib (l + 2) : ℤ) + 1)) ((Nat.fib (l + 2) : ℤ) + 1),
    N2 (Phih z x)
  have N : HasSum (nb z (Nat.fib (l + 2) + 1)) (6 / 1000 * mass z + 3 / 10 * T) :=
    (M.mul_left _).add (S.mul_left _)
  have sh (d : ℤ) : HasSum (fun y => nb z (Nat.fib (l + 2) + 1) (y + d))
      (6 / 1000 * mass z + 3 / 10 * T) := (Equiv.addRight d).hasSum_iff.2 N
  have R := (hasSum_sum (s := range 3) fun (s : ℕ) _ => hasSum_sum (s := range 2)
    fun (j : ℕ) _ => (sh (-(s : ℤ) + Nat.fib (l + j + 1))).add
      (sh (-(s : ℤ) - Nat.fib (l + j + 1)))).add (S.mul_left 101)
  have m := hasSum_le (site h1 h2 hl t1 t2) M R
  rw [sum_const, sum_const, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul] at m
  push_cast at m
  linarith

end U2

namespace L1

theorem jump {z : ℂ} (hz : z ≠ 0) (h1 : ‖z‖ < 1) : Psi z 0 - PsL z = bv z := by
  have a := U2.Psi_sol hz h1 0
  have b := U2.Psi_sol hz h1 (-1)
  rw [if_neg (by omega), add_zero, show (0 : ℤ) - 1 = -1 by norm_num] at a
  rw [if_pos rfl, show (-1 : ℤ) - 1 = -2 by norm_num] at b
  unfold PsL
  rw [a, b, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_sub_cancel_left, TI,
    if_pos QWDouble.fibWord_values.1]
  unfold bv
  funext i; fin_cases i
  · change (Matrix.mulVec _ _) 0 = 5 / 3 * z
    rw [QWDouble.mv0]
    change 5 / 3 * z * 1 + 4 / 3 * 0 = 5 / 3 * z
    ring
  · change (Matrix.mulVec _ _) 1 = 4 / 3
    rw [QWDouble.mv1]
    change 4 / 3 * 1 + 5 / 3 * z⁻¹ * 0 = (4 / 3 : ℂ)
    ring

end L1
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
noncomputable section
namespace QX
namespace U3

/-- sum of the squared entries -/
def HS (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ 2

lemma HS_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    HS M = ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + (‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) := by
  unfold HS; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

lemma HS_nonneg (M : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ HS M := by
  rw [HS_eq]; positivity

lemma cs (a b x y : ℂ) :
    ‖a * x + b * y‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a * x) (b * y)) 2
  rw [norm_mul, norm_mul] at h
  nlinarith [sq_nonneg (‖a‖ * ‖y‖ - ‖b‖ * ‖x‖)]

lemma mvz (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    (M.mulVec v) 0 = M 0 0 * v 0 + M 0 1 * v 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma mvo (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    (M.mulVec v) 1 = M 1 0 * v 0 + M 1 1 * v 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma N2_mv (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : N2 (M.mulVec v) ≤ HS M * N2 v := by
  have a := cs (M 0 0) (M 0 1) (v 0) (v 1)
  have b := cs (M 1 0) (M 1 1) (v 0) (v 1)
  rw [HS_eq]
  unfold N2
  rw [mvz, mvo]
  linarith

lemma QZ_HS (z : ℂ) (k : ℕ) : QZ z k = ∑ n ∈ range (Nat.fib (k + 1)), HS (PZ z 0 n) := rfl

/-- a symmetric window as two half-lines and the site `-1` -/
lemma split_window (f : ℤ → ℝ) (N : ℕ) :
    ∑ x ∈ Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), f x =
      ∑ n ∈ range (N + 2), f n + f (-1) + ∑ i ∈ range N, f (-2 - i) := by
  induction N with
  | zero =>
    have e : Icc (-(((0 : ℕ) : ℤ) + 1)) (((0 : ℕ) : ℤ) + 1) = {-1, 0, 1} := by
      ext x; simp only [mem_Icc, mem_insert, mem_singleton]; push_cast; omega
    rw [e, sum_insert (by decide), sum_insert (by decide), sum_singleton, sum_range_succ,
      sum_range_succ, range_zero, sum_empty, sum_empty]
    push_cast
    rw [zero_add]; ring
  | succ N ih =>
    have e : Icc (-(((N + 1 : ℕ) : ℤ) + 1)) (((N + 1 : ℕ) : ℤ) + 1) =
        insert (-2 - (N : ℤ)) (insert ((N : ℤ) + 2) (Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1))) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ (fun n : ℕ => f n) (N + 2),
      sum_range_succ (fun i : ℕ => f (-2 - i)) N]
    push_cast; ring

/-- the homogeneous solution on the right -/
lemma Phih_right (z : ℂ) (n : ℕ) :
    Phih z n = (PZ z 0 n).mulVec ((TI z 0).mulVec ![1, 0]) := by
  have h := U2.PI_PZ z n 0
  rw [Nat.cast_zero] at h
  unfold Phih
  rw [if_pos (by omega), show ((n : ℤ) + 1).toNat = n + 1 by omega, PI,
    show (-1 : ℤ) + 1 = 0 by norm_num, h, Matrix.mulVec_mulVec]

/-- the reflected left half -/
def Lf (z : ℂ) (i : ℕ) : Fin 2 → ℂ := ![Phih z (-1 - i) 1, -Phih z (-1 - i) 0]

lemma Lf_N2 (z : ℂ) (i : ℕ) : N2 (Lf z i) = N2 (Phih z (-1 - i)) := by
  unfold N2 Lf
  change ‖Phih z (-1 - i) 1‖ ^ 2 + ‖-Phih z (-1 - i) 0‖ ^ 2 = _
  rw [norm_neg, add_comm]

lemma back {z : ℂ} (hz : z ≠ 0) (y : ℕ) (u w : Fin 2 → ℂ) (h : u = (TZ z y).mulVec w) :
    (![w 1, -w 0] : Fin 2 → ℂ) = (TZ z y).mulVec ![u 1, -u 0] := by
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have h0 : u 0 = TZ z y 0 0 * w 0 + TZ z y 0 1 * w 1 := by rw [h, mvz]
  have h1 : u 1 = TZ z y 1 0 * w 0 + TZ z y 1 1 * w 1 := by rw [h, mvo]
  have key (p q : ℂ) (hpq : p ^ 2 - q ^ 2 = 1) (hT : TZ z y = !![p * z, q; q, p * z⁻¹]) :
      (![w 1, -w 0] : Fin 2 → ℂ) = (TZ z y).mulVec ![u 1, -u 0] := by
    rw [hT] at h0 h1 ⊢
    replace h0 : u 0 = p * z * w 0 + q * w 1 := h0
    replace h1 : u 1 = q * w 0 + p * z⁻¹ * w 1 := h1
    funext i; fin_cases i
    · change w 1 = (Matrix.mulVec _ _) 0
      rw [mvz]
      change w 1 = p * z * u 1 + q * (-u 0)
      rw [h0, h1]
      linear_combination (-(w 1)) * hpq - p ^ 2 * w 1 * hzz
    · change -w 0 = (Matrix.mulVec _ _) 1
      rw [mvo]
      change -w 0 = q * u 1 + p * z⁻¹ * (-u 0)
      rw [h0, h1]
      linear_combination w 0 * hpq + p ^ 2 * w 0 * hzz
  by_cases hf : fibWord (y : ℤ) = 0
  · exact key (5 / 3) (4 / 3) (by norm_num) (by unfold TZ; rw [if_pos hf])
  · exact key (13 / 12) (5 / 12) (by norm_num) (by unfold TZ; rw [if_neg hf])

lemma Lf_step {z : ℂ} (hz : z ≠ 0) (i : ℕ) : Lf z (i + 2) = (TZ z (i + 1)).mulVec (Lf z (i + 1)) := by
  have h := U2.Phih_sol hz (-1 - ((i + 1 : ℕ) : ℤ))
  have w := QWDouble.fibWord_neg ((i : ℤ) + 1) (by omega)
  have e : TI z (-1 - ((i + 1 : ℕ) : ℤ)) = TZ z (i + 1) := by
    push_cast
    unfold TI TZ
    rw [w]; push_cast; rfl
  rw [e, show (-1 - ((i + 1 : ℕ) : ℤ)) - 1 = -1 - ((i + 2 : ℕ) : ℤ) by push_cast; ring] at h
  exact back hz _ _ _ h

lemma Lf_prod {z : ℂ} (hz : z ≠ 0) (i : ℕ) : Lf z (i + 1) = (PZ z 0 i).mulVec (Lf z 1) := by
  induction i with
  | zero => rw [PZ, Matrix.one_mulVec]
  | succ i ih =>
    rw [Lf_step hz, ih, QWDouble.PZ_append, QWDouble.PZ_one, Matrix.mulVec_mulVec, zero_add]

lemma Lf_one {z : ℂ} (h1 : 9 / 10 ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) : N2 (Lf z 1) ≤ 11 := by
  have hz : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h := U2.Phih_sol hz (-1)
  obtain ⟨y, hy⟩ := U2.TI_nat z (-1)
  rw [hy, U2.Phih_src] at h
  have b := back hz y _ _ h
  have e : Lf z 1 = (TZ z y).mulVec ![(![1, 0] : Fin 2 → ℂ) 1, -(![1, 0] : Fin 2 → ℂ) 0] := by
    rw [← b]; unfold Lf
    rw [show (-1 : ℤ) - ((1 : ℕ) : ℤ) = -1 - 1 by norm_num]
  rw [e]
  refine (QWDouble.N2_step h1 h2 y _).trans ?_
  have : N2 ![(![1, 0] : Fin 2 → ℂ) 1, -(![1, 0] : Fin 2 → ℂ) 0] = 1 := by
    unfold N2
    change ‖(0 : ℂ)‖ ^ 2 + ‖-(1 : ℂ)‖ ^ 2 = 1
    rw [norm_neg, norm_zero, norm_one]; norm_num
  rw [this]; norm_num

lemma src_N2 : N2 (![1, 0] : Fin 2 → ℂ) = 1 := by
  unfold N2
  change ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1
  rw [norm_zero, norm_one]; norm_num

theorem Phih_sum : ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : ℂ) (l : ℕ), 9 / 10 ≤ ‖z‖ → ‖z‖ ≤ 1 →
    ∑ x ∈ Finset.Icc (-((Nat.fib (l + 2) : ℤ) + 1)) ((Nat.fib (l + 2) : ℤ) + 1), N2 (Phih z x) ≤
      C * QZ z (l + 1) := by
  refine ⟨1475, by norm_num, fun z l h1 h2 => ?_⟩
  have hz : z ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨N, hN⟩ : ∃ N, Nat.fib (l + 2) = N + 1 :=
    ⟨Nat.fib (l + 2) - 1, by have := Nat.fib_pos.2 (show 0 < l + 2 by omega); omega⟩
  obtain ⟨y, hy⟩ := U2.TI_nat z 0
  have s0 : N2 ((TI z 0).mulVec ![1, 0]) ≤ 11 := by
    have := QWDouble.N2_step h1 h2 y ![1, 0]
    rw [src_N2] at this; rw [hy]; linarith
  have r (n : ℕ) : N2 (Phih z n) ≤ 11 * HS (PZ z 0 n) := by
    rw [Phih_right]
    have a := N2_mv (PZ z 0 n) ((TI z 0).mulVec ![1, 0])
    have b := mul_le_mul_of_nonneg_left s0 (HS_nonneg (PZ z 0 n))
    linarith
  have l1 (i : ℕ) : N2 (Phih z (-2 - i)) ≤ 11 * HS (PZ z 0 i) := by
    have e := Lf_N2 z (i + 1)
    rw [show -1 - ((i + 1 : ℕ) : ℤ) = -2 - i by push_cast; ring] at e
    rw [← e, Lf_prod hz]
    have a := N2_mv (PZ z 0 i) (Lf z 1)
    have b := mul_le_mul_of_nonneg_left (Lf_one h1 h2) (HS_nonneg (PZ z 0 i))
    linarith
  have st (n : ℕ) : N2 (Phih z ((n + 1 : ℕ) : ℤ)) ≤ 11 * N2 (Phih z n) := by
    obtain ⟨y, hy⟩ := U2.TI_nat z ((n + 1 : ℕ) : ℤ)
    rw [U2.Phih_sol hz, hy, show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring]
    exact QWDouble.N2_step h1 h2 y _
  have q : QZ z (l + 1) = ∑ n ∈ range (N + 1), HS (PZ z 0 n) := by rw [QZ_HS, hN]
  have q1 : HS (PZ z 0 N) ≤ QZ z (l + 1) := by
    rw [q]; exact single_le_sum (fun _ _ => HS_nonneg _) (self_mem_range_succ N)
  have q0 : 2 ≤ QZ z (l + 1) := by
    have : HS (PZ z 0 0) = 2 := by
      rw [HS_eq, PZ]
      simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
        one_ne_zero, norm_one, norm_zero]
      norm_num
    rw [q, ← this]
    exact single_le_sum (f := fun n => HS (PZ z 0 n)) (fun _ _ => HS_nonneg _)
      (mem_range.2 (Nat.succ_pos N))
  have a := sum_le_sum fun n (_ : n ∈ range (N + 1)) => r n
  have b := sum_le_sum fun n (_ : n ∈ range (N + 1)) => l1 n
  rw [← mul_sum, ← q] at a b
  have c1 := st N
  have c2 := st (N + 1)
  have c0 := r N
  have m : N2 (Phih z (-1)) = 1 := by rw [U2.Phih_src, src_N2]
  rw [split_window (fun x => N2 (Phih z x)), hN, show N + 1 + 2 = (N + 1) + 1 + 1 by ring,
    sum_range_succ, sum_range_succ, m]
  linarith

theorem moment_tr : ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : ℂ) (l : ℕ), 4 ≤ l → 9 / 10 ≤ ‖z‖ → ‖z‖ < 1 →
    220 ≤ ‖tr z l‖ → 220 ≤ ‖tr z (l + 1)‖ → VV z ≤ C * F l ^ 2 * mass z := by
  refine ⟨130, by norm_num, fun z l hl h1 h2 t1 t2 => ?_⟩
  have sR := QWDouble.sol_R h2 h1
  have sL := QWDouble.sol_L h2 h1
  obtain ⟨-, -, -, v⟩ := QWDouble.VV_split h2
  obtain ⟨-, -, m⟩ := QWDouble.mass_split h2
  have pw (Φ : ℕ → Fin 2 → ℂ) (i : ℕ) : 0 ≤ ((i : ℝ) + 1) ^ 2 * N2 (Φ i) :=
    mul_nonneg (sq_nonneg _) (QWDouble.N2_nonneg _)
  have a := Real.tsum_le_of_sum_range_le (pw (PR z)) (QWDouble.moment_le sR l hl t1 t2)
  have b := Real.tsum_le_of_sum_range_le (pw (PL z)) (QWDouble.moment_le sL l hl t1 t2)
  have r0 := QWDouble.Tl_nonneg (Φ := PR z) 0
  have l0 := QWDouble.Tl_nonneg (Φ := PL z) 0
  have F1 : 1 ≤ F l := by
    unfold F; exact_mod_cast Nat.fib_pos.2 (Nat.succ_pos l)
  have F2 : (Nat.fib (l + 2) : ℝ) + 2 ≤ 4 * F l := by
    have : (Nat.fib (l + 2) : ℝ) ≤ 2 * F l := by
      unfold F
      rw [Nat.fib_add_two]; push_cast
      have : (Nat.fib l : ℝ) ≤ Nat.fib (l + 1) := by exact_mod_cast Nat.fib_le_fib_succ
      linarith
    linarith
  have F3 : ((Nat.fib (l + 2) : ℝ) + 2) ^ 2 ≤ 16 * F l ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) F2 2
    linarith [this]
  have F4 : 1 ≤ F l ^ 2 := one_le_pow₀ F1
  change mass z = _ at m
  change VV z ≤ 2 * mass z + _ + _ at v
  have p1 := sq_nonneg ‖gP z 0‖
  have p2 := sq_nonneg ‖gM z (-1)‖
  have c1 := mul_le_mul_of_nonneg_right F3 r0
  have c2 := mul_le_mul_of_nonneg_right F3 l0
  have m0 : 0 ≤ mass z := by rw [m]; positivity
  have c3 : F l ^ 2 * (Tl (PR z) 0 + Tl (PL z) 0) ≤ F l ^ 2 * mass z :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have c4 := mul_le_mul_of_nonneg_right F4 m0
  have c5 : 0 ≤ F l ^ 2 * Tl (PR z) 0 := by positivity
  linarith

end U3
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
noncomputable section
namespace QX
namespace U3

/-- all points of the orbit up to the level `k + 8`, if the half traces up to the index `k + 9` are at most `R₂` -/
lemma good_after {R₂ θ : ℝ} {k : ℕ} (hR : 4 ≤ R₂) (hs : 25 / 169 ≤ Real.sin θ ^ 2)
    (h : ∀ j ≤ k + 9, |X j θ| ≤ R₂) : GoodR R₂ θ (k + 8) := by
  have G (i : ℕ) : 9 / 160 ≤ Gi (pt i θ) ∧ Gi (pt i θ) ≤ 9 / 16 := by
    rw [O.Gi_pt]; unfold Iv
    have := Real.sin_sq_le_one θ
    constructor <;> linarith
  refine ⟨by linarith, fun i hi => ?_⟩
  cases i with
  | zero =>
    refine ⟨h 1 (by omega), h 0 (by omega), ?_, G 0⟩
    change |(5 / 4 : ℝ)| ≤ R₂
    rw [abs_of_pos (by norm_num)]; linarith
  | succ i => exact ⟨h (i + 2) (by omega), h (i + 1) (by omega), h i (by omega), G (i + 1)⟩

lemma steps {C : ℝ} (hC : 1 ≤ C) (f : ℕ → ℝ) (k n : ℕ)
    (h : ∀ j < n, f (k + j + 1) ≤ C * f (k + j)) : f (k + n) ≤ C ^ n * f k := by
  induction n with
  | zero => rw [pow_zero, one_mul, add_zero]
  | succ n ih =>
    have a := h n (Nat.lt_succ_self n)
    have b := mul_le_mul_of_nonneg_left (ih fun j hj => h j (by omega)) (by linarith : 0 ≤ C)
    rw [pow_succ']
    rw [← add_assoc]
    linarith

lemma F_six (k : ℕ) : F (k + 6) ≤ 64 * F k := by
  have h (k : ℕ) : F (k + 1) ≤ 2 * F k := by
    unfold F
    rw [show k + 1 + 1 = k + 2 by ring, Nat.fib_add_two]; push_cast
    have : (Nat.fib k : ℝ) ≤ Nat.fib (k + 1) := by exact_mod_cast Nat.fib_le_fib_succ
    linarith
  have := steps (by norm_num) F k 6 fun j _ => h (k + j)
  norm_num at this; exact this

lemma zz_near {d θ : ℝ} (h0 : 0 < d) (h1 : d ≤ 1 / 10) :
    9 / 10 ≤ ‖zz d θ‖ ∧ ‖zz d θ‖ < 1 := by
  have e : ‖zz d θ‖ = Real.exp (-d / 2) := by unfold zz; rw [Complex.norm_exp]
  rw [e]
  exact ⟨by linarith [Real.add_one_le_exp (-d / 2)], Real.exp_lt_one_iff.2 (by linarith)⟩

lemma big_trace {z : ℂ} {x a : ℝ} (h : ‖z - ((2 * x : ℝ) : ℂ)‖ ≤ a) (ha : a ≤ 10)
    (hx : 115 ≤ |x|) : 220 ≤ ‖z‖ := by
  have n : ‖((2 * x : ℝ) : ℂ)‖ = 2 * |x| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := norm_sub_norm_le ((2 * x : ℝ) : ℂ) z
  rw [norm_sub_rev, n] at this
  linarith

/-- Case B. From `A1.first_exceed`, `A5.D_step` and `A7.trace`, `A7.QZ_le` for the box `R₂`,
`U2.mass_src`, `Phih_sum`, `moment_tr`, at the level `l = k + 6`. -/
theorem caseB : ∃ e₀ C : ℝ, 0 < e₀ ∧ 1 ≤ C ∧ ∀ (θ θ' d : ℝ) (k : ℕ),
    25 / 169 ≤ Real.sin θ ^ 2 → (∀ i ≤ k, pt i θ ∈ Box 3) → pt (k + 1) θ ∉ Box 3 → 0 < d →
    d * DD k θ ≤ e₀ → |θ' - θ| * DD k θ ≤ e₀ → VV (zz d θ') ≤ C * F k ^ 2 * TQ k θ := by
  obtain ⟨R₂, hR, H⟩ := A1.first_exceed
  obtain ⟨Cd, hCd, S⟩ := A5.D_step R₂
  obtain ⟨Ct, hCt, T⟩ := A7.trace R₂
  obtain ⟨Cq, hCq, Q⟩ := A7.QZ_le R₂
  obtain ⟨Cm, hCm, M⟩ := moment_tr
  obtain ⟨Cs, hCs, MS⟩ := U2.mass_src
  obtain ⟨Cp, hCp, P⟩ := Phih_sum
  have hK : 1 ≤ Cd ^ 7 := one_le_pow₀ hCd
  obtain ⟨K, eK⟩ : ∃ K, K = Cd ^ 7 := ⟨_, rfl⟩
  rw [← eK] at hK
  have hCtK : 1 ≤ Ct * K := one_le_mul_of_one_le_of_one_le hCt hK
  refine ⟨1 / (20 * (Ct * K)), 4096 * (Cm * (Cs * (Cp * (Cq * K)))), by positivity, ?_, ?_⟩
  · have : 1 ≤ Cm * (Cs * (Cp * (Cq * K))) :=
      one_le_mul_of_one_le_of_one_le hCm (one_le_mul_of_one_le_of_one_le hCs
        (one_le_mul_of_one_le_of_one_le hCp (one_le_mul_of_one_le_of_one_le hCq hK)))
    linarith
  intro θ θ' d k hs hk hn d0 h1 h2
  -- the first value above 3 has the index `k + 2`
  have x1 : |X (k + 1) θ| ≤ 3 := by
    have := (hk k le_rfl).1
    cases k with
    | zero => exact this
    | succ k => exact this
  have xl (i : ℕ) (hi : i < k + 2) : |X i θ| ≤ 3 := by
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · have := (hk i (by omega)).2.1
      cases i with
      | zero => exact this
      | succ i => exact this
    · rw [show i = k + 1 by omega]; exact x1
  have x2 : 3 < |X (k + 2) θ| := by
    by_contra hc
    refine hn ⟨not_lt.1 hc, x1, xl k (by omega), ?_⟩
    rw [O.Gi_pt, ← O.Gi_pt 0]; exact (hk 0 (Nat.zero_le k)).2.2.2
  obtain ⟨-, -, big, bdd⟩ := H θ (k + 2) xl x2
  have G : GoodR R₂ θ (k + 8) := good_after hR hs fun j hj => by
    rcases Nat.lt_or_ge j (k + 2) with h | h
    · linarith [xl j h]
    · have := bdd (j - (k + 2)) (by omega)
      rwa [show k + 2 + (j - (k + 2)) = j by omega] at this
  have D7 := steps hCd (fun j => DD j θ) k 7 fun j hj =>
    (S θ (k + j) (O.good_mono le_rfl (by omega) G)).1
  have T7 := steps hCd (fun j => TQ j θ) k 7 fun j hj =>
    (S θ (k + j) (O.good_mono le_rfl (by omega) G)).2
  beta_reduce at D7 T7
  rw [← eK] at D7 T7
  have D0 := O.DD_ge k θ
  have D6 := O.DD_pos (k + 6) θ
  have Dm := O.DD_succ (k + 6) θ
  rw [show k + 6 + 1 = k + 7 by ring] at Dm
  -- the parameter is near
  have a0 := abs_nonneg (θ' - θ)
  have K0 : 0 < K := by linarith
  have near7 : (|d| + |θ' - θ|) * DD (k + 7) θ ≤ 1 / (10 * Ct) := by
    rw [abs_of_pos d0]
    calc (d + |θ' - θ|) * DD (k + 7) θ ≤ (d + |θ' - θ|) * (K * DD k θ) :=
          mul_le_mul_of_nonneg_left D7 (by linarith)
      _ = K * (d * DD k θ + |θ' - θ| * DD k θ) := by ring
      _ ≤ K * (1 / (20 * (Ct * K)) + 1 / (20 * (Ct * K))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) K0.le
      _ = 1 / (10 * Ct) := by field_simp; norm_num
  have near6 : (|d| + |θ' - θ|) * DD (k + 6) θ ≤ 1 / (10 * Ct) :=
    (mul_le_mul_of_nonneg_left Dm (by positivity)).trans near7
  have small : 1 / (10 * Ct) ≤ 1 / 10 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have Cts : Ct * (1 / (10 * Ct)) = 1 / 10 := by field_simp
  have d1 : d ≤ 1 / 10 := by
    have e1 : 1 / (20 * (Ct * K)) ≤ 1 / 10 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    have := mul_le_mul_of_nonneg_left D0 d0.le
    linarith
  obtain ⟨n1, n2⟩ := zz_near (θ := θ') d0 d1
  obtain ⟨t1, t2⟩ := T θ θ' d (k + 6) (by omega) (O.good_mono le_rfl (by omega) G)
    (near6.trans (by linarith))
  have s1 : Ct * ((|d| + |θ' - θ|) * DD (k + 6) θ) ≤ 10 := by
    have := mul_le_mul_of_nonneg_left near6 (by linarith : 0 ≤ Ct)
    linarith
  have b1 := big_trace t1 s1 (big 4 le_rfl)
  have b2 := big_trace t2 s1 (big 5 (by norm_num))
  have r1 := M _ (k + 6) (by omega) n1 n2 b1 b2
  have r2 := MS _ (k + 6) (by omega) n1 n2 b1 b2
  have r3 := P (zz d θ') (k + 6) n1 n2.le
  have r4 := Q θ θ' d (k + 7) (O.good_mono le_rfl (by omega) G) (near7.trans (by linarith))
  have q0 : 0 ≤ TQ k θ := by
    have := (QWUpper.SS_pos (Real.cos_sq_add_sin_sq θ) k).1.1
    unfold TQ QQ; linarith
  have m1 : mass (zz d θ') ≤ Cs * (Cp * (Cq * (K * TQ k θ))) :=
    r2.trans (mul_le_mul_of_nonneg_left (r3.trans (mul_le_mul_of_nonneg_left
      (r4.trans (mul_le_mul_of_nonneg_left T7 (by linarith))) (by linarith))) (by linarith))
  have f1 : F (k + 6) ^ 2 ≤ 4096 * F k ^ 2 := by
    have := pow_le_pow_left₀ (O.F_pos (k + 6)).le (F_six k) 2
    linarith [this]
  have B0 : 0 ≤ Cs * (Cp * (Cq * (K * TQ k θ))) := by positivity
  calc VV (zz d θ') ≤ Cm * F (k + 6) ^ 2 * mass (zz d θ') := r1
    _ ≤ Cm * F (k + 6) ^ 2 * (Cs * (Cp * (Cq * (K * TQ k θ)))) :=
      mul_le_mul_of_nonneg_left m1 (by positivity)
    _ = F (k + 6) ^ 2 * (Cm * (Cs * (Cp * (Cq * (K * TQ k θ))))) := by ring
    _ ≤ 4096 * F k ^ 2 * (Cm * (Cs * (Cp * (Cq * (K * TQ k θ))))) :=
      mul_le_mul_of_nonneg_right f1 (by positivity)
    _ = _ := by ring

end U3
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
namespace QX
namespace U3

lemma tr_start {z w : ℂ} (hw : z⁻¹ = w) (h : z * w = 1) :
    tr z 1 = 13 / 12 * (z + w) ∧ tr z 2 = 65 / 36 * (z ^ 2 + w ^ 2) + 10 / 9 ∧
    tr z 3 = tr z 2 * tr z 1 - 5 / 3 * (z + w) := by
  obtain ⟨-, w1, w2, w3, -, -⟩ := QWUpper.fibWord_values
  have t1 : TZ z 1 = !![13 / 12 * z, 5 / 12; 5 / 12, 13 / 12 * w] := by
    rw [← hw]; unfold TZ; rw [if_neg]
    rw [show ((1 : ℕ) : ℤ) = 1 by norm_num, w1]; norm_num
  have t2 : TZ z 2 = !![5 / 3 * z, 4 / 3; 4 / 3, 5 / 3 * w] := by
    rw [← hw]; unfold TZ; rw [if_pos]
    rw [show ((2 : ℕ) : ℤ) = 2 by norm_num, w2]
  have t3 : TZ z 3 = !![13 / 12 * z, 5 / 12; 5 / 12, 13 / 12 * w] := by
    rw [← hw]; unfold TZ; rw [if_neg]
    rw [show ((3 : ℕ) : ℤ) = 3 by norm_num, w3]; norm_num
  have e1 : tr z 1 = 13 / 12 * (z + w) := by rw [QWDouble.tr_one, hw]
  have p2 : tr z 2 = (TZ z 2 * TZ z 1).trace := by
    change (1 * TZ z 2 * TZ z 1).trace = _
    rw [Matrix.one_mul]
  have p3 : tr z 3 = (TZ z 3 * TZ z 2 * TZ z 1).trace := by
    change (1 * TZ z 3 * TZ z 2 * TZ z 1).trace = _
    rw [Matrix.one_mul]
  have e2 : tr z 2 = 65 / 36 * (z ^ 2 + w ^ 2) + 10 / 9 := by
    rw [p2, t1, t2, Matrix.mul_fin_two, Matrix.trace_fin_two_of]; ring
  refine ⟨e1, e2, ?_⟩
  rw [e1, e2, p3, t1, t2, t3, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  linear_combination (-(169 / 144) * (5 / 3) * (z + w)) * h

lemma zz_zero (θ : ℝ) : zz 0 θ ≠ 0 ∧ zz 0 θ + (zz 0 θ)⁻¹ = 2 * (Real.cos θ : ℂ) := by
  have e : zz 0 θ = Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold zz; congr 1; apply Complex.ext <;> simp
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [e, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos, neg_mul]; ring

/-- On the unit circle the trace of a block is `2 X k θ`, for `k ≥ 1`. -/
lemma tr_circle (θ : ℝ) (k : ℕ) : tr (zz 0 θ) (k + 1) = ((2 * X (k + 1) θ : ℝ) : ℂ) ∧
    tr (zz 0 θ) (k + 2) = ((2 * X (k + 2) θ : ℝ) : ℂ) ∧
    tr (zz 0 θ) (k + 3) = ((2 * X (k + 3) θ : ℝ) : ℂ) := by
  obtain ⟨z0, zc⟩ := zz_zero θ
  induction k with
  | zero =>
    have hzw := mul_inv_cancel₀ z0
    obtain ⟨e1, e2, e3⟩ := tr_start (z := zz 0 θ) rfl hzw
    have x0 : X 0 θ = 5 / 3 * Real.cos θ := by simp only [X, MM, QWUpper.T0]
    have x1 : X 1 θ = 13 / 12 * Real.cos θ := by simp only [X, MM, QWUpper.T1]
    have x2 := O.X_two θ
    have x3 : X 3 θ = 2 * X 2 θ * X 1 θ - X 0 θ := O.X_rec 0 θ
    have f1 : tr (zz 0 θ) 1 = ((2 * X 1 θ : ℝ) : ℂ) := by
      rw [e1, zc, x1]; push_cast; ring
    have f2 : tr (zz 0 θ) 2 = ((2 * X 2 θ : ℝ) : ℂ) := by
      rw [e2, x2, x1, x0]
      generalize Real.cos θ = c at zc ⊢
      push_cast
      linear_combination (65 / 36 : ℂ) * (zz 0 θ + (zz 0 θ)⁻¹ + 2 * (c : ℂ)) * zc -
        (65 / 18 : ℂ) * hzw
    refine ⟨f1, f2, ?_⟩
    change tr (zz 0 θ) 3 = ((2 * X 3 θ : ℝ) : ℂ)
    rw [e3, f1, f2, zc, x3, x0]; push_cast; ring
  | succ k ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    change tr (zz 0 θ) (k + 1 + 3) = ((2 * X (k + 1 + 3) θ : ℝ) : ℂ)
    rw [QWDouble.tr_rec z0 (Nat.le_add_left 1 k), O.X_rec]
    change tr (zz 0 θ) (k + 3) * tr (zz 0 θ) (k + 2) - tr (zz 0 θ) (k + 1) =
      ((2 * (2 * X (k + 3) θ * X (k + 2) θ - X (k + 1) θ) : ℝ) : ℂ)
    rw [ih.1, ih.2.1, ih.2.2]; push_cast; ring

/-- the closed annulus `9/10 ≤ |z| ≤ 1` -/
def Ann : Set ℂ := {z | 9 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

lemma Ann_compact : IsCompact Ann := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
  rw [mem_closedBall_zero_iff]; exact hz.2

lemma Ann_sub : Ann ⊆ {0}ᶜ := fun z hz h => by
  have h0 : z = 0 := h
  have := hz.1
  rw [h0, norm_zero] at this; norm_num at this

lemma QZ_cont (k : ℕ) : ContinuousOn (fun z => QZ z k) Ann := by
  unfold QZ
  exact continuousOn_finsetSum _ fun n _ => continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ =>
      (((QWDouble.PZ_diff n 0 i j).continuousOn.mono Ann_sub).norm).pow 2

lemma tr_near (k : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Ann, ∀ w ∈ Ann, dist z w < δ →
    dist (tr z k) (tr w k) < 10 := by
  have h := Ann_compact.uniformContinuousOn_of_continuous
    ((QWDouble.tr_diff k).continuousOn.mono Ann_sub)
  exact Metric.uniformContinuousOn_iff.1 h 10 (by norm_num)

lemma zz_norm (d θ : ℝ) : ‖zz d θ‖ = Real.exp (-d / 2) := by
  unfold zz; rw [Complex.norm_exp]

lemma zz_dist (d θ : ℝ) (hd : 0 < d) : dist (zz d θ) (zz 0 θ) ≤ d / 2 := by
  have e : zz d θ = (Real.exp (-d / 2) : ℂ) * zz 0 θ := by
    unfold zz; rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; apply Complex.ext <;> simp
  have n0 : ‖zz 0 θ‖ = 1 := by rw [zz_norm]; norm_num
  have h1 : Real.exp (-d / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.add_one_le_exp (-d / 2)
  rw [dist_eq_norm, show zz d θ - zz 0 θ = ((Real.exp (-d / 2) - 1 : ℝ) : ℂ) * zz 0 θ by
    rw [e]; push_cast; ring, norm_mul, n0, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith)]
  linarith

/-- Upper bound at angles with small sine. -/
theorem gap : ∃ C d₀ : ℝ, 1 ≤ C ∧ 0 < d₀ ∧ ∀ θ' d : ℝ, 0 < d → d ≤ d₀ →
    Real.sin θ' ^ 2 < 25 / 169 → VV (zz d θ') ≤ C := by
  obtain ⟨a₁, ha, hX⟩ := A1.big_cos
  obtain ⟨δ₁, h1, D1⟩ := tr_near a₁
  obtain ⟨δ₂, h2, D2⟩ := tr_near (a₁ + 1)
  obtain ⟨Cm, hCm, M⟩ := moment_tr
  obtain ⟨Cs, hCs, S⟩ := U2.mass_src
  obtain ⟨Cp, hCp, P⟩ := Phih_sum
  obtain ⟨B, hB⟩ := (Ann_compact.image_of_continuousOn (QZ_cont (a₁ + 1))).bddAbove
  have F0 : 0 ≤ Cm * F a₁ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  refine ⟨max 1 (Cm * F a₁ ^ 2 * (Cs * (Cp * B))), min (1 / 5) (min δ₁ δ₂), le_max_left _ _,
    lt_min (by norm_num) (lt_min h1 h2), fun θ d d0 d1 hs => ?_⟩
  have d2 : d ≤ 1 / 5 := d1.trans (min_le_left _ _)
  have d3 : d ≤ δ₁ := d1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : d ≤ δ₂ := d1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have n1 : 9 / 10 ≤ ‖zz d θ‖ := by
    rw [zz_norm]; linarith [Real.add_one_le_exp (-d / 2)]
  have n2 : ‖zz d θ‖ < 1 := by rw [zz_norm]; exact Real.exp_lt_one_iff.2 (by linarith)
  have n0 : ‖zz 0 θ‖ = 1 := by rw [zz_norm]; norm_num
  have m1 : zz d θ ∈ Ann := ⟨n1, n2.le⟩
  have m0 : zz 0 θ ∈ Ann := ⟨by rw [n0]; norm_num, n0.le⟩
  have dz := zz_dist d θ d0
  have key (k : ℕ) (hk : a₁ ≤ k) (h : dist (tr (zz d θ) k) (tr (zz 0 θ) k) < 10) :
      220 ≤ ‖tr (zz d θ) k‖ := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h3 := hX θ hs (j + 1) hk
    have h4 : ‖tr (zz 0 θ) (j + 1)‖ = 2 * |X (j + 1) θ| := by
      rw [(tr_circle θ j).1, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h5 := norm_sub_norm_le (tr (zz 0 θ) (j + 1)) (tr (zz d θ) (j + 1))
    rw [← dist_eq_norm, dist_comm] at h5
    linarith
  have t1 := key a₁ le_rfl (D1 _ m1 _ m0 (by linarith))
  have t2 := key (a₁ + 1) (Nat.le_succ _) (D2 _ m1 _ m0 (by linarith))
  have q : QZ (zz d θ) (a₁ + 1) ≤ B := hB ⟨_, m1, rfl⟩
  have r1 := M _ a₁ ha n1 n2 t1 t2
  have r2 := S _ a₁ ha n1 n2 t1 t2
  have r3 := P (zz d θ) a₁ n1 n2.le
  have r4 : mass (zz d θ) ≤ Cs * (Cp * B) := r2.trans (mul_le_mul_of_nonneg_left
    (r3.trans (mul_le_mul_of_nonneg_left q (by linarith))) (by linarith))
  exact (r1.trans (mul_le_mul_of_nonneg_left r4 F0)).trans (le_max_right _ _)

end U3
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace U3

theorem upper : ∃ e₀ C d₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 1 ∧ 1 ≤ C ∧ 0 < d₀ ∧ ∀ (θ θ' d : ℝ) (k : ℕ),
    0 < d → d ≤ d₀ → 25 / 169 ≤ Real.sin θ ^ 2 → KS e₀ d θ k → |θ' - θ| * DD k θ ≤ e₀ →
    VV (zz d θ') ≤ C * F k ^ 2 * TQ k θ := by
  obtain ⟨eA, heA, hA⟩ := U1.caseA_mass
  obtain ⟨eB, CB, heB, hCB, hB⟩ := caseB
  obtain ⟨c, C', hc, hc1, hC', D⟩ := A7.Dcmp 4
  obtain ⟨Cs, hCs, S⟩ := A5.D_step 4
  set e₀ := min (min eA eB) c with he₀
  have e0 : 0 < e₀ := lt_min (lt_min heA heB) hc
  have eA' : e₀ ≤ eA := (min_le_left _ _).trans (min_le_left _ _)
  have eB' : e₀ ≤ eB := (min_le_left _ _).trans (min_le_right _ _)
  have ec' : e₀ ≤ c := min_le_right _ _
  have s0 : 0 < Cs := by linarith
  have c0 : 0 < C' := by linarith
  obtain ⟨CA, hCA, hA⟩ := hA (e₀ / Cs) (div_pos e0 s0)
  obtain ⟨CM, dM, hCM, hdM, hM⟩ := U1.moment_flux (e₀ / Cs / C') (div_pos (div_pos e0 s0) c0)
  refine ⟨e₀, max CB (CM * CA), min dM (1 / 10), e0, ec'.trans hc1, le_max_of_le_left hCB,
    lt_min hdM (by norm_num), ?_⟩
  intro θ θ' d k d0 d1 hs hk hθ
  have g : Good θ k := O.good_box3 hk.1
  have T0 : 0 ≤ TQ k θ := by
    have := (QWUpper.SS_pos (Real.cos_sq_add_sin_sq θ) k).1.1
    unfold TQ QQ; linarith
  have F0 := sq_nonneg (F k)
  by_cases hb : pt (k + 1) θ ∈ Box 3
  · have h1 : e₀ < d * DD (k + 1) θ := by
      by_contra hc; exact hk.2.2 ⟨hb, not_lt.1 hc⟩
    have h2 : e₀ / Cs ≤ d * DD k θ := by
      rw [div_le_iff₀ s0]
      nlinarith [mul_le_mul_of_nonneg_left (S θ k g).1 d0.le]
    have h3 := hA θ θ' d k d0 (d1.trans (min_le_right _ _)) g h2 (hk.2.1.trans eA') (hθ.trans eA')
    have h4 : e₀ / Cs / C' ≤ d * DD k θ' := by
      rw [div_le_iff₀ c0]
      nlinarith [mul_le_mul_of_nonneg_left (D θ θ' k g (hθ.trans ec')).1 d0.le]
    have h5 := hM θ' d k d0 (d1.trans (min_le_left _ _)) h4
    calc VV (zz d θ') ≤ CM * F k ^ 2 * mass (zz d θ') := h5
      _ ≤ CM * F k ^ 2 * (CA * TQ k θ) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = CM * CA * (F k ^ 2 * TQ k θ) := by ring
      _ ≤ max CB (CM * CA) * (F k ^ 2 * TQ k θ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg F0 T0)
      _ = _ := by ring
  · have h1 := hB θ θ' d k hs hk.1 hb d0 (hk.2.1.trans eB') (hθ.trans eB')
    calc VV (zz d θ') ≤ CB * F k ^ 2 * TQ k θ := h1
      _ = CB * (F k ^ 2 * TQ k θ) := by ring
      _ ≤ max CB (CM * CA) * (F k ^ 2 * TQ k θ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg F0 T0)
      _ = _ := by ring

end U3
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace U3

theorem exists_KS {e d θ : ℝ} (d0 : 0 < d) (h : d ≤ e) (hs : 25 / 169 ≤ Real.sin θ ^ 2) :
    ∃ k, KS e d θ k := by
  by_contra hc
  push Not at hc
  have H : ∀ k, (∀ i ≤ k, pt i θ ∈ Box 3) ∧ d * DD k θ ≤ e := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i hi => ?_, by rw [O.DD_zero]; linarith⟩
      rw [Nat.le_zero.1 hi]; exact (A1.pt_start hs).1
    | succ k ih =>
      have h2 : pt (k + 1) θ ∈ Box 3 ∧ d * DD (k + 1) θ ≤ e := by
        by_contra hn; exact hc k ⟨ih.1, ih.2, hn⟩
      refine ⟨fun i hi => ?_, h2.2⟩
      rcases Nat.lt_or_ge i (k + 1) with h3 | h3
      · exact ih.1 i (by omega)
      · rw [le_antisymm hi h3]; exact h2.1
  obtain ⟨n, hn⟩ := exists_nat_gt (e / d)
  have h1 := (H (n + 5)).2
  have h2 := O.F_le_DD (n + 5) θ
  have h3 : (n : ℝ) ≤ F (n + 5) := by
    unfold F
    exact_mod_cast (show n ≤ Nat.fib (n + 5 + 1) from
      (by omega : n ≤ n + 6).trans (Nat.le_fib_self (by omega)))
  rw [div_lt_iff₀ d0] at hn
  nlinarith

end U3
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec act Maps TT prodM sumS)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
noncomputable section
namespace QX
namespace L1

/-! ### Matrices -/

lemma HS_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : U3.HS (A * B) ≤ U3.HS A * U3.HS B := by
  have e (i j : Fin 2) : (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have a := U3.cs (A 0 0) (A 0 1) (B 0 0) (B 1 0)
  have b := U3.cs (A 0 0) (A 0 1) (B 0 1) (B 1 1)
  have c := U3.cs (A 1 0) (A 1 1) (B 0 0) (B 1 0)
  have d := U3.cs (A 1 0) (A 1 1) (B 0 1) (B 1 1)
  rw [U3.HS_eq, U3.HS_eq, U3.HS_eq, e, e, e, e]
  linarith

lemma HS_bd {A : Matrix (Fin 2) (Fin 2) ℂ} {C : ℝ} (h : ∀ i j, ‖A i j‖ ≤ C) :
    U3.HS A ≤ 4 * C ^ 2 := by
  have s (i j : Fin 2) : ‖A i j‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
  rw [U3.HS_eq]
  linarith [s 0 0, s 0 1, s 1 0, s 1 1]

lemma HS_inv {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.det = 1) : U3.HS A⁻¹ = U3.HS A := by
  have e : A⁻¹ = !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
    rw [Matrix.inv_def, h, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  rw [e, U3.HS_eq, U3.HS_eq]
  change ‖A 1 1‖ ^ 2 + ‖-A 0 1‖ ^ 2 + (‖-A 1 0‖ ^ 2 + ‖A 0 0‖ ^ 2) = _
  rw [norm_neg, norm_neg]; ring

lemma HS_col (A : Matrix (Fin 2) (Fin 2) ℂ) :
    U3.HS A = N2 (A.mulVec ![1, 0]) + N2 (A.mulVec ![0, 1]) := by
  rw [U3.HS_eq]
  unfold N2
  rw [U3.mvz, U3.mvo, U3.mvz, U3.mvo]
  change _ = ‖A 0 0 * 1 + A 0 1 * 0‖ ^ 2 + ‖A 1 0 * 1 + A 1 1 * 0‖ ^ 2 +
    (‖A 0 0 * 0 + A 0 1 * 1‖ ^ 2 + ‖A 1 0 * 0 + A 1 1 * 1‖ ^ 2)
  rw [mul_one, mul_zero, mul_one, mul_zero, mul_zero, mul_one, mul_zero, mul_one,
    add_zero, add_zero, zero_add, zero_add]
  ring

lemma e2_N2 : N2 (![0, 1] : Fin 2 → ℂ) = 1 := by
  unfold N2
  change ‖(0 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = 1
  rw [norm_zero, norm_one]; norm_num

/-! ### The parameter -/

lemma zz0 (θ : ℝ) : zz 0 θ = ⟨Real.cos θ, Real.sin θ⟩ := by
  unfold zz
  apply Complex.ext
  · rw [Complex.exp_re]
    change Real.exp (-0 / 2) * Real.cos θ = Real.cos θ
    rw [neg_zero, zero_div, Real.exp_zero, one_mul]
  · rw [Complex.exp_im]
    change Real.exp (-0 / 2) * Real.sin θ = Real.sin θ
    rw [neg_zero, zero_div, Real.exp_zero, one_mul]

lemma zz0_inv (θ : ℝ) : (zz 0 θ)⁻¹ = ⟨Real.cos θ, -Real.sin θ⟩ := by
  rw [zz0]
  refine inv_eq_of_mul_eq_one_right ?_
  have h := Real.cos_sq_add_sin_sq θ
  apply Complex.ext
  · rw [Complex.mul_re, Complex.one_re]
    change Real.cos θ * Real.cos θ - Real.sin θ * -Real.sin θ = 1
    linarith
  · rw [Complex.mul_im, Complex.one_im]
    change Real.cos θ * -Real.sin θ + Real.sin θ * Real.cos θ = 0
    ring

lemma zz_ne (d θ : ℝ) : zz d θ ≠ 0 := Complex.exp_ne_zero _

lemma zz_lt {d : ℝ} (θ : ℝ) (h : 0 < d) : ‖zz d θ‖ < 1 := by
  unfold zz; rw [Complex.norm_exp]
  exact Real.exp_lt_one_iff.2 (show -d / 2 < 0 by linarith)

lemma zz_sub (d θ θ' : ℝ) (h : 0 < d) : ‖zz d θ' - zz 0 θ‖ ≤ d + |θ' - θ| := by
  have e : zz d θ' = (Real.exp (-d / 2) : ℂ) * zz 0 θ' := by
    unfold zz; rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; apply Complex.ext
    · rw [Complex.add_re, Complex.ofReal_re]; change -d / 2 = -d / 2 + -0 / 2; ring
    · rw [Complex.add_im, Complex.ofReal_im]; change θ' = 0 + θ'; ring
  have n0 : ‖zz 0 θ'‖ = 1 := by
    unfold zz; rw [Complex.norm_exp]; change Real.exp (-0 / 2) = 1
    rw [neg_zero, zero_div, Real.exp_zero]
  have h1 : Real.exp (-d / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.add_one_le_exp (-d / 2)
  have a : ‖zz d θ' - zz 0 θ'‖ ≤ d / 2 := by
    rw [show zz d θ' - zz 0 θ' = ((Real.exp (-d / 2) - 1 : ℝ) : ℂ) * zz 0 θ' by
      rw [e]; push_cast; ring, norm_mul, n0, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    linarith
  have b : ‖zz 0 θ' - zz 0 θ‖ ≤ |θ' - θ| := by
    have f (t : ℝ) : zz 0 t = Complex.exp (Complex.I * t) := by
      unfold zz; congr 1; apply Complex.ext
      · rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
        change -0 / 2 = _; ring
      · rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
        change t = _; ring
    have g : zz 0 θ' = zz 0 θ * Complex.exp (Complex.I * ((θ' - θ : ℝ) : ℂ)) := by
      rw [f, f, ← Complex.exp_add]; congr 1; push_cast; ring
    have n1 : ‖zz 0 θ‖ = 1 := by
      unfold zz; rw [Complex.norm_exp]; change Real.exp (-0 / 2) = 1
      rw [neg_zero, zero_div, Real.exp_zero]
    rw [g, show zz 0 θ * Complex.exp (Complex.I * ((θ' - θ : ℝ) : ℂ)) - zz 0 θ =
      zz 0 θ * (Complex.exp (Complex.I * ((θ' - θ : ℝ) : ℂ)) - 1) by ring, norm_mul, n1, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  calc ‖zz d θ' - zz 0 θ‖ = ‖(zz d θ' - zz 0 θ') + (zz 0 θ' - zz 0 θ)‖ := by congr 1; ring
    _ ≤ d / 2 + |θ' - θ| := (norm_add_le _ _).trans (add_le_add a b)
    _ ≤ _ := by linarith

/-! ### The forms as sums over the sites -/

lemma mat_TT (θ : ℝ) (y : ℕ) : mat (TT (Real.cos θ) (Real.sin θ) y) = TZ (zz 0 θ) y := by
  unfold TT TZ
  rw [zz0_inv, zz0]
  split_ifs
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat, QWUpper.T0]
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat, QWUpper.T1]

lemma mat_mul (M N : Mob) : mat (M.mul N) = mat M * mat N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mat, Mob.mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue] <;>
    apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

lemma prod_mat (θ : ℝ) (L x : ℕ) :
    mat (prodM (TT (Real.cos θ) (Real.sin θ)) x L) = PZ (zz 0 θ) x L := by
  induction L generalizing x with
  | zero =>
    rw [prodM, PZ]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat, Mob.one]
  | succ L ih => rw [prodM, PZ, mat_mul, ih, mat_TT]

lemma qf_act (M : Mob) (S : QForm) (v : Fin 2 → ℂ) :
    qf (act M S) v = qf S ((mat M).mulVec v) := by
  unfold qf
  refine QWUpper.mix_maps ⟨?_, ?_⟩ S
  · rw [U3.mvz]; rfl
  · rw [U3.mvo]; rfl

lemma qf_one (v : Fin 2 → ℂ) : qf QForm.one v = N2 v := by
  unfold qf mix vec QForm.one N2
  ring

lemma qf_add (S T : QForm) (v : Fin 2 → ℂ) : qf (S.add T) v = qf S v + qf T v := by
  unfold qf mix QForm.add
  ring

lemma sum_qf (θ : ℝ) (L x : ℕ) (v : Fin 2 → ℂ) :
    qf (sumS (TT (Real.cos θ) (Real.sin θ)) x L) v =
      ∑ n ∈ range L, N2 ((PZ (zz 0 θ) x n).mulVec v) := by
  induction L generalizing x v with
  | zero =>
    rw [sumS, range_zero, sum_empty]
    unfold qf mix QForm.zero
    ring
  | succ L ih =>
    rw [sumS, qf_add, qf_one, qf_act, ih, mat_TT, sum_range_succ', PZ, Matrix.one_mulVec, add_comm]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [PZ, Matrix.mulVec_mulVec]

lemma level (θ : ℝ) (j : ℕ) (hj : 1 ≤ j) : Mk j θ = PZ (zz 0 θ) 0 (Nat.fib (j + 1)) ∧
    ∀ v, qf (QQ j θ) v = ∑ n ∈ range (Nat.fib (j + 1)), N2 ((PZ (zz 0 θ) 0 n).mulVec v) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨⟨a, b⟩, -⟩ := QWUpper.block_eq (Real.cos θ) (Real.sin θ) i
  refine ⟨?_, fun v => ?_⟩
  · rw [← prod_mat, a]; rfl
  · rw [← sum_qf, b]; rfl

lemma qf_mono (θ : ℝ) {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) (v : Fin 2 → ℂ) :
    qf (QQ i θ) v ≤ qf (QQ j θ) v := by
  rw [(level θ i hi).2, (level θ j (hi.trans h)).2]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.fib_mono (by omega)))
    fun _ _ _ => QWDouble.N2_nonneg _

/-! ### One block at the complex parameter, in the frame -/

theorem block (C₀ : ℝ) : ∃ K e₄ B : ℝ, 1 ≤ K ∧ 0 < e₄ ∧ 1 ≤ B ∧ ∀ (θ θ' d : ℝ) (k : ℕ)
    (g : Matrix (Fin 2) (Fin 2) ℂ), 5 ≤ k → Good θ (k + 1) → IsFrame C₀ θ k g → 0 < d →
    (d + |θ' - θ|) * DD (k + 1) θ ≤ e₄ →
    (∀ j, k ≤ j → j ≤ k + 1 → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      PZ (zz d θ') 0 (Nat.fib (j + 1)) * g = g * A ∧ A.det = 1 ∧ U3.HS A ≤ B) ∧
    ∀ j, k - 1 ≤ j → j ≤ k + 1 → ∀ w, DD (k + 1) θ * N2 w ≤
      4 * K * ∑ n ∈ range (Nat.fib (j + 1)), N2 ((PZ (zz d θ') 0 n).mulVec (g.mulVec w)) := by
  obtain ⟨C, hC, core⟩ := A7.core 4 C₀
  obtain ⟨K, hK⟩ : ∃ K, K = |C₀| + 1 := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by rw [hK]; linarith [abs_nonneg C₀]
  have KC : C₀ ≤ K := by rw [hK]; linarith [le_abs_self C₀]
  have KC1 : 1 ≤ K * C := one_le_mul_of_one_le_of_one_le K1 hC
  have e1 : 1 / (8 * (K * C)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have B1 : 1 ≤ K ^ 2 * (C + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ K1) (one_le_pow₀ (by linarith))
  refine ⟨K, 1 / (8 * (K * C)), 4 * K ^ 2 * (4 * (C + 1) ^ 2), K1, by positivity,
    by linarith, ?_⟩
  intro θ θ' d k g hk G fr d0 hη
  have D0 := O.DD_pos (k + 1) θ
  have H := core θ θ' d k g G fr (by rw [abs_of_pos d0]; linarith)
  rw [abs_of_pos d0] at H
  have small : C * ((d + |θ' - θ|) * DD (k + 1) θ) ≤ 1 / (8 * K) := by
    calc C * ((d + |θ' - θ|) * DD (k + 1) θ) ≤ C * (1 / (8 * (K * C))) :=
          mul_le_mul_of_nonneg_left hη (by linarith)
      _ = 1 / (8 * K) := by field_simp
  have small1 : C * ((d + |θ' - θ|) * DD (k + 1) θ) ≤ C := by
    have := mul_le_mul_of_nonneg_left (hη.trans e1) (by linarith : 0 ≤ C)
    linarith
  have gu : IsUnit g.det := by rw [fr.det]; exact isUnit_one
  constructor
  · intro j h1 h2
    obtain ⟨H', e, b⟩ := H (Nat.fib (j + 1)) (Nat.fib_mono (by omega))
    have bN : ∀ i i', ‖(g⁻¹ * Mk j θ * g) i i'‖ ≤ K := by
      intro i i'
      rcases Nat.lt_or_ge k j with h | h
      · rw [show j = k + 1 by omega]; exact (fr.bd1 i i').trans KC
      · rw [show j = k by omega]; exact (fr.bd0 i i').trans KC
    have eq : PZ (zz d θ') 0 (Nat.fib (j + 1)) * g = g * (g⁻¹ * Mk j θ * g * H') := by
      rw [e, ← (level θ j (by omega)).1, Matrix.mul_assoc g⁻¹, Matrix.mul_assoc g⁻¹,
        ← Matrix.mul_assoc g, Matrix.mul_nonsing_inv _ gu, Matrix.one_mul]
    refine ⟨_, eq, ?_, ?_⟩
    · have := congrArg Matrix.det eq
      rw [Matrix.det_mul, Matrix.det_mul, QWDouble.PZ_det (zz_ne d θ'), fr.det, one_mul,
        one_mul] at this
      exact this.symm
    · have hH : ∀ i i', ‖H' i i'‖ ≤ C + 1 := by
        intro i i'
        have h3 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i i'‖ ≤ 1 := by
          rw [Matrix.one_apply]; split_ifs
          · rw [norm_one]
          · rw [norm_zero]; norm_num
        have h4 : H' i i' = (H' - 1) i i' + (1 : Matrix (Fin 2) (Fin 2) ℂ) i i' := by
          rw [Matrix.sub_apply, sub_add_cancel]
        rw [h4]
        exact (norm_add_le _ _).trans (add_le_add ((b i i').trans small1) h3)
      exact (HS_mul _ _).trans (mul_le_mul (HS_bd bN) (HS_bd hH) (U3.HS_nonneg _) (by positivity))
  · intro j h1 h2 w
    have j1 : 1 ≤ j := by omega
    set T := ∑ n ∈ range (Nat.fib (j + 1)), N2 ((PZ (zz d θ') 0 n).mulVec (g.mulVec w)) with hT
    have w0 := QWDouble.N2_nonneg w
    -- the form at the real parameter
    have q0 (v) : 0 ≤ qf (QQ (k - 1) θ) v := by
      rw [(level θ (k - 1) (by omega)).2]; exact sum_nonneg fun _ _ => QWDouble.N2_nonneg _
    have lo : DD (k + 1) θ * N2 w ≤ K * qf (QQ j θ) (g.mulVec w) :=
      (fr.lo w).trans ((mul_le_mul_of_nonneg_right KC (q0 _)).trans
        (mul_le_mul_of_nonneg_left (qf_mono θ (by omega) h1 _) (by linarith)))
    have up (v) (hv : N2 v = 1) : qf (QQ j θ) (g.mulVec v) ≤ K * DD (k + 1) θ := by
      have a := (qf_mono θ j1 h2 (g.mulVec v)).trans (fr.up v)
      rw [hv, mul_one] at a
      exact a.trans (mul_le_mul_of_nonneg_right KC D0.le)
    have col : ∑ n ∈ range (Nat.fib (j + 1)), U3.HS (PZ (zz 0 θ) 0 n * g) ≤
        2 * (K * DD (k + 1) θ) := by
      have a := up _ U3.src_N2
      have b := up _ e2_N2
      rw [(level θ j j1).2] at a b
      calc _ = ∑ n ∈ range (Nat.fib (j + 1)), (N2 ((PZ (zz 0 θ) 0 n).mulVec (g.mulVec ![1, 0])) +
            N2 ((PZ (zz 0 θ) 0 n).mulVec (g.mulVec ![0, 1]))) :=
            sum_congr rfl fun n _ => by
              rw [HS_col, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ ≤ _ := by rw [sum_add_distrib]; linarith
    have one (n : ℕ) (hn : n ∈ range (Nat.fib (j + 1))) :
        N2 ((PZ (zz 0 θ) 0 n).mulVec (g.mulVec w)) ≤
          2 * N2 ((PZ (zz d θ') 0 n).mulVec (g.mulVec w)) +
          U3.HS (PZ (zz 0 θ) 0 n * g) * (8 * (1 / (8 * K)) ^ 2 * N2 w) := by
      have hn' := mem_range.1 hn
      obtain ⟨H', e, b⟩ := H n (hn'.le.trans (Nat.fib_mono (by omega)))
      have s : (PZ (zz 0 θ) 0 n).mulVec (g.mulVec w) =
          (PZ (zz d θ') 0 n).mulVec (g.mulVec w) +
            -((PZ (zz 0 θ) 0 n * g).mulVec ((H' - 1).mulVec w)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e, Matrix.mul_sub,
          Matrix.mul_one, Matrix.sub_mulVec, neg_sub, add_sub_cancel]
      have a := U2.N2_add2 ((PZ (zz d θ') 0 n).mulVec (g.mulVec w))
        (-((PZ (zz 0 θ) 0 n * g).mulVec ((H' - 1).mulVec w)))
      rw [← s, U2.N2_neg] at a
      have c := U3.N2_mv (PZ (zz 0 θ) 0 n * g) ((H' - 1).mulVec w)
      have f := (U3.N2_mv (H' - 1) w).trans (mul_le_mul_of_nonneg_right
        (HS_bd fun i i' => (b i i').trans small) w0)
      have h := mul_le_mul_of_nonneg_left f (U3.HS_nonneg (PZ (zz 0 θ) 0 n * g))
      linarith
    have S := sum_le_sum one
    rw [← (level θ j j1).2, sum_add_distrib, ← mul_sum, ← sum_mul, ← hT] at S
    have E := mul_le_mul_of_nonneg_right col
      (by positivity : 0 ≤ 8 * (1 / (8 * K)) ^ 2 * N2 w)
    have E' : 2 * (K * DD (k + 1) θ) * (8 * (1 / (8 * K)) ^ 2 * N2 w) =
        DD (k + 1) θ * N2 w / (4 * K) := by field_simp; ring
    rw [E'] at E
    have S' : qf (QQ j θ) (g.mulVec w) ≤ 2 * T + DD (k + 1) θ * N2 w / (4 * K) := S.trans
      (by linarith)
    have S2 := lo.trans (mul_le_mul_of_nonneg_left S' (by linarith : 0 ≤ K))
    have E2 : K * (2 * T + DD (k + 1) θ * N2 w / (4 * K)) =
        2 * K * T + DD (k + 1) θ * N2 w / 4 := by field_simp
    rw [E2] at S2
    have T0 : 0 ≤ K * T := mul_nonneg (by linarith)
      (sum_nonneg fun _ _ => QWDouble.N2_nonneg _)
    linarith

end L1
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
noncomputable section
namespace QX
namespace L1

/-- mass on a run of sites, against the second moment -/
lemma weigh {z : ℂ} (hz : ‖z‖ < 1) (a : ℤ) (N : ℕ) {W : ℝ}
    (h : ∀ n < N, W ≤ (((a + n : ℤ)) : ℝ) ^ 2 ∧ W ≤ (((a + n + 1 : ℤ)) : ℝ) ^ 2) :
    W * ∑ n ∈ range N, N2 (Psi z (a + n)) ≤ VV z := by
  have sP := QWDouble.P_summable hz
  have sM := QWDouble.M_summable hz
  have eV : VV z = (∑' x : ℤ, (1 + (x : ℝ) ^ 2) * ‖gP z x‖ ^ 2) +
      ∑' x : ℤ, (1 + (x : ℝ) ^ 2) * ‖gM z x‖ ^ 2 := by
    rw [← sP.tsum_add sM]
    unfold VV den
    exact tsum_congr fun x => by ring
  have i1 : Function.Injective fun n : ℕ => a + (n : ℤ) + 1 := fun m n e => by
    have e' : a + (m : ℤ) + 1 = a + (n : ℤ) + 1 := e
    omega
  have i2 : Function.Injective fun n : ℕ => a + (n : ℤ) := fun m n e => by
    have e' : a + (m : ℤ) = a + (n : ℤ) := e
    omega
  have p := sP.sum_le_tsum ((range N).image fun n : ℕ => a + (n : ℤ) + 1)
    (fun x _ => by positivity)
  have m := sM.sum_le_tsum ((range N).image fun n : ℕ => a + (n : ℤ)) (fun x _ => by positivity)
  rw [sum_image fun x _ y _ e => i1 e] at p
  rw [sum_image fun x _ y _ e => i2 e] at m
  rw [eV]
  refine le_trans ?_ (add_le_add p m)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨h1, h2⟩ := h n (mem_range.1 hn)
  have e : N2 (Psi z (a + n)) = ‖gP z (a + n + 1)‖ ^ 2 + ‖gM z (a + n)‖ ^ 2 := rfl
  rw [e]
  have a1 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖gP z (a + n + 1)‖)
  have a2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖gM z (a + n)‖)
  have b1 := sq_nonneg ‖gP z (a + n + 1)‖
  have b2 := sq_nonneg ‖gM z (a + n)‖
  linarith

/-- away from the source the walk is carried by the products -/
lemma run {z : ℂ} (hz : z ≠ 0) (h1 : ‖z‖ < 1) (x : ℤ) (L : ℕ)
    (h : ∀ y : ℤ, x < y → y ≤ x + L → y ≠ -1) :
    Psi z (x + L) = (PI z x L).mulVec (Psi z x) := by
  induction L with
  | zero => rw [PI, Matrix.one_mulVec, Nat.cast_zero, add_zero]
  | succ L ih =>
    have a := ih fun y h1 h2 => h y h1 (by push_cast; omega)
    have b := U2.Psi_sol hz h1 (x + ((L + 1 : ℕ) : ℤ))
    rw [if_neg (h _ (by push_cast; omega) le_rfl), add_zero,
      show x + ((L + 1 : ℕ) : ℤ) - 1 = x + L by push_cast; ring, a, Matrix.mulVec_mulVec] at b
    rw [b, U2.PI_snoc, show x + ((L + 1 : ℕ) : ℤ) = x + L + 1 by push_cast; ring]

lemma PI_zero (z : ℂ) (L : ℕ) : PI z 0 L = PZ z 0 L := by
  have := U2.PI_PZ z L 0
  rwa [Nat.cast_zero] at this

lemma unframe {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : g.det = 1) (v : Fin 2 → ℂ) :
    g.mulVec (g⁻¹.mulVec v) = v ∧ g⁻¹.mulVec (g.mulVec v) = v := by
  have gu : IsUnit g.det := by rw [hg]; exact isUnit_one
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ gu,
    Matrix.nonsing_inv_mul _ gu, Matrix.one_mulVec]
  exact ⟨rfl, rfl⟩

lemma fib_two (m : ℕ) : (Nat.fib (m + 1) : ℝ) ≤ 2 * Nat.fib m + if m = 0 then 1 else 0 := by
  cases m with
  | zero => rw [if_pos rfl]; norm_num
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m), Nat.fib_add_two]; push_cast
    have : (Nat.fib m : ℝ) ≤ Nat.fib (m + 1) := by exact_mod_cast Nat.fib_le_fib_succ
    linarith

/-- the last step, common to both sides -/
lemma finish {G D u w S V W B K a : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) (ha : 0 < a) (hD : 0 ≤ D)
    (hW : 0 ≤ W) (h1 : G ≤ a * W) (h2 : u ≤ B * w) (h3 : D * w ≤ 4 * K * S) (h4 : W * S ≤ V)
    (u0 : 0 ≤ u) : 1 / (a * (4 * K * B)) * G * (D * u) ≤ V := by
  have p : 0 < a * (4 * K * B) := by positivity
  have s1 : D * u ≤ B * (4 * K * S) := by
    have := mul_le_mul_of_nonneg_left h2 hD
    have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ B)
    linarith
  have s2 : G * (D * u) ≤ a * W * (B * (4 * K * S)) :=
    (mul_le_mul_of_nonneg_right h1 (mul_nonneg hD u0)).trans
      (mul_le_mul_of_nonneg_left s1 (by positivity))
  have s3 := mul_le_mul_of_nonneg_left h4 p.le
  rw [mul_assoc, one_div, ← div_eq_inv_mul, div_le_iff₀ p]
  linarith

/-- The block on the right. -/
theorem right (C₀ : ℝ) : ∃ e₄ c : ℝ, 0 < e₄ ∧ 0 < c ∧ ∀ (θ θ' d : ℝ) (k : ℕ)
    (g : Matrix (Fin 2) (Fin 2) ℂ), 5 ≤ k → Good θ (k + 1) → IsFrame C₀ θ k g → 0 < d →
    (d + |θ' - θ|) * DD (k + 1) θ ≤ e₄ →
    c * F (k + 1) ^ 2 * (DD (k + 1) θ * N2 (g⁻¹.mulVec (Psi (zz d θ') 0))) ≤ VV (zz d θ') := by
  obtain ⟨K, e₄, B, hK, he, hB, H⟩ := block C₀
  refine ⟨e₄, 1 / (4 * (4 * K * B)), he, by positivity, ?_⟩
  intro θ θ' d k g hk G fr d0 hη
  obtain ⟨H1, H2⟩ := H θ θ' d k g hk G fr d0 hη
  obtain ⟨A, eA, dA, bA⟩ := H1 k le_rfl (Nat.le_succ k)
  have z0 := zz_ne d θ'
  have z1 := zz_lt θ' d0
  set z := zz d θ'
  set u := g⁻¹.mulVec (Psi z 0) with hu
  have p0 : Psi z 0 = g.mulVec u := (unframe fr.det _).1.symm
  -- the value at the start of the block
  have pF : Psi z (Nat.fib (k + 1)) = g.mulVec (A.mulVec u) := by
    have := run z0 z1 0 (Nat.fib (k + 1)) fun y h _ => by omega
    rw [zero_add, PI_zero, p0, Matrix.mulVec_mulVec, eA, ← Matrix.mulVec_mulVec] at this
    exact this
  have uA : N2 u ≤ B * N2 (A.mulVec u) := by
    have e := (unframe dA u).2
    have a := U3.N2_mv A⁻¹ (A.mulVec u)
    rw [e, HS_inv dA] at a
    exact a.trans (mul_le_mul_of_nonneg_right bA (QWDouble.N2_nonneg _))
  -- the sites of the block
  have site (n : ℕ) (hn : n ∈ range (Nat.fib k)) : N2 (Psi z ((Nat.fib (k + 1) : ℤ) + n)) =
      N2 ((PZ z 0 n).mulVec (g.mulVec (A.mulVec u))) := by
    have hn' := mem_range.1 hn
    have f3 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have fp : 0 < Nat.fib (k + 1) := Nat.fib_pos.2 (by omega)
    rw [run z0 z1 _ n fun y h _ => by omega, pF, ← PI_zero,
      U2.PI_shift z n (Nat.fib (k + 1)) 0 fun i h1 h2 => by
        rw [zero_add]
        exact QWDouble.word_shift (QWDouble.not_bad k i h1 (by omega))
          (QWDouble.not_bad k (i + 1) (by omega) (by omega))]
  have B2 := H2 (k - 1) le_rfl (by omega) (A.mulVec u)
  rw [show k - 1 + 1 = k by omega, ← sum_congr rfl site] at B2
  have W := weigh z1 (Nat.fib (k + 1)) (Nat.fib k) (W := (Nat.fib (k + 1) : ℝ) ^ 2) fun n _ => by
    have a : (0 : ℝ) ≤ Nat.fib (k + 1) := Nat.cast_nonneg _
    have b : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    push_cast
    exact ⟨pow_le_pow_left₀ a (by linarith) 2, pow_le_pow_left₀ a (by linarith) 2⟩
  have f : F (k + 1) ^ 2 ≤ 4 * (Nat.fib (k + 1) : ℝ) ^ 2 := by
    have := fib_two (k + 1)
    rw [if_neg (Nat.succ_ne_zero k), add_zero] at this
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
    unfold F; linarith
  exact finish hK hB (by norm_num) (O.DD_pos _ _).le (sq_nonneg _) f uA B2 W
    (QWDouble.N2_nonneg _)

/-- an irregular point far to the left, for an even level -/
lemma bad_even {K : ℕ} (hK : Even K) : Bad K (-(Nat.fib (K + 1) : ℤ)) := by
  have e := QWDouble.fib_alpha K
  rw [hK.neg_one_pow, one_mul] at e
  have p0 : 0 < alpha ^ (K + 1) := pow_pos QWDouble.alpha_pos _
  have p1 : alpha ^ (K + 1) < 1 :=
    pow_lt_one₀ QWDouble.alpha_pos.le (by linarith [QWDouble.alpha_bounds.2]) (Nat.succ_ne_zero K)
  have h1 : Int.floor (((-(Nat.fib (K + 1) : ℤ) : ℤ) : ℝ) * alpha) = -(Nat.fib K : ℤ) - 1 := by
    rw [Int.floor_eq_iff]; push_cast
    constructor <;> linarith
  unfold Bad
  rw [h1, add_neg_cancel, Int.cast_zero, zero_mul, Int.floor_zero]
  omega

/-- The block on the left. -/
theorem left (C₀ : ℝ) : ∃ e₄ c : ℝ, 0 < e₄ ∧ 0 < c ∧ ∀ (θ θ' d : ℝ) (k : ℕ)
    (g : Matrix (Fin 2) (Fin 2) ℂ), 5 ≤ k → Good θ (k + 1) → IsFrame C₀ θ k g → 0 < d →
    (d + |θ' - θ|) * DD (k + 1) θ ≤ e₄ →
    c * F (k + 1) ^ 2 * (DD (k + 1) θ * N2 (g⁻¹.mulVec (PsL (zz d θ')))) ≤ VV (zz d θ') := by
  obtain ⟨K, e₄, B, hK, he, hB, H⟩ := block C₀
  refine ⟨e₄, 1 / (64 * (4 * K * B)), he, by positivity, ?_⟩
  intro θ θ' d k g hk G fr d0 hη
  obtain ⟨H1, H2⟩ := H θ θ' d k g hk G fr d0 hη
  -- the even one of the two levels
  obtain ⟨m, ev, k1, k2⟩ : ∃ m, Even (m + 2) ∧ k ≤ m + 2 ∧ m + 2 ≤ k + 1 := by
    rcases Nat.even_or_odd k with h | h
    · exact ⟨k - 2, by rwa [show k - 2 + 2 = k by omega], by omega, by omega⟩
    · exact ⟨k - 1, by rw [show k - 1 + 2 = k + 1 by omega]; exact h.add_one, by omega, by omega⟩
  obtain ⟨A, eA, dA, bA⟩ := H1 (m + 2) k1 k2
  have z0 := zz_ne d θ'
  have z1 := zz_lt θ' d0
  set z := zz d θ'
  have f1 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have fp : 0 < Nat.fib (m + 1) := Nat.fib_pos.2 (by omega)
  have fq : 0 < Nat.fib (m + 2) := Nat.fib_pos.2 (by omega)
  have eA' : PZ z 0 (Nat.fib (m + 3)) * g = g * A := eA
  have sh (n : ℕ) (hn : n ≤ Nat.fib (m + 3)) :
      PI z (-(Nat.fib (m + 3) : ℤ)) n = PZ z 0 n := by
    rw [← PI_zero]
    refine U2.PI_shift z n _ _ fun i h1 h2 => ?_
    rw [zero_add]
    exact QWDouble.bad_restart (k := m + 2) (by omega) (bad_even ev) i h1
      (h2.trans (by exact_mod_cast hn))
  set v := Psi z (-(Nat.fib (m + 3) : ℤ)) with hv
  set w := g⁻¹.mulVec v with hw
  have p0 : v = g.mulVec w := (unframe fr.det _).1.symm
  -- the vector at the source, from the left
  have pL : PsL z = (PZ z 0 (Nat.fib (m + 3))).mulVec v := by
    obtain ⟨L, hL⟩ : ∃ L, Nat.fib (m + 3) = L + 2 := ⟨Nat.fib (m + 3) - 2, by omega⟩
    have r := run z0 z1 (-(Nat.fib (m + 3) : ℤ)) L fun y _ h => by omega
    rw [show -(Nat.fib (m + 3) : ℤ) + L = -2 by omega] at r
    unfold PsL
    rw [r, Matrix.mulVec_mulVec, ← sh _ le_rfl]
    congr 1
    have e : PI z (-(Nat.fib (m + 3) : ℤ)) (L + 1 + 1) =
        TI z 0 * TI z (-1) * PI z (-(Nat.fib (m + 3) : ℤ)) L := by
      rw [U2.PI_snoc, U2.PI_snoc, ← Matrix.mul_assoc,
        show -(Nat.fib (m + 3) : ℤ) + ((L + 1 : ℕ) : ℤ) + 1 = 0 by push_cast; omega,
        show -(Nat.fib (m + 3) : ℤ) + (L : ℤ) + 1 = -1 by omega]
    rw [← e, show L + 1 + 1 = Nat.fib (m + 3) by omega]
  have uA : N2 (g⁻¹.mulVec (PsL z)) ≤ B * N2 w := by
    have e : (PZ z 0 (Nat.fib (m + 3))).mulVec v = g.mulVec (A.mulVec w) := by
      rw [p0, Matrix.mulVec_mulVec, eA', ← Matrix.mulVec_mulVec]
    rw [pL, e, (unframe fr.det _).2]
    exact (U3.N2_mv A w).trans (mul_le_mul_of_nonneg_right bA (QWDouble.N2_nonneg _))
  have site (n : ℕ) (hn : n ∈ range (Nat.fib (m + 2))) :
      N2 (Psi z (-(Nat.fib (m + 3) : ℤ) + n)) = N2 ((PZ z 0 n).mulVec (g.mulVec w)) := by
    have hn' := mem_range.1 hn
    rw [run z0 z1 _ n fun y _ h => by omega, sh n (by omega), ← hv, p0]
  have B2 := H2 (m + 1) (by omega) (by omega) w
  rw [show m + 1 + 1 = m + 2 by ring, ← sum_congr rfl site] at B2
  have W := weigh z1 (-(Nat.fib (m + 3) : ℤ)) (Nat.fib (m + 2)) (W := (Nat.fib (m + 1) : ℝ) ^ 2)
    fun n hn => by
      have a : (0 : ℝ) ≤ Nat.fib (m + 1) := Nat.cast_nonneg _
      have b : (n : ℝ) + 1 ≤ Nat.fib (m + 2) := by exact_mod_cast hn
      have c : (Nat.fib (m + 3) : ℝ) = Nat.fib (m + 1) + Nat.fib (m + 2) := by exact_mod_cast f1
      push_cast
      rw [c]
      constructor <;> nlinarith
  have f : F (k + 1) ^ 2 ≤ 64 * (Nat.fib (m + 1) : ℝ) ^ 2 := by
    have a1 := fib_two (m + 1)
    have a2 := fib_two (m + 2)
    have a3 := fib_two (m + 3)
    rw [if_neg (by omega), add_zero] at a1 a2 a3
    have a4 : F (k + 1) ≤ Nat.fib (m + 4) := by
      unfold F; exact_mod_cast Nat.fib_mono (show k + 1 + 1 ≤ m + 4 by omega)
    have a5 : F (k + 1) ≤ 8 * Nat.fib (m + 1) := by linarith
    have := pow_le_pow_left₀ (O.F_pos (k + 1)).le a5 2
    linarith
  exact finish hK hB (by norm_num) (O.DD_pos _ _).le (sq_nonneg _) f uA B2 W
    (QWDouble.N2_nonneg _)

/-- The source in the frame at the complex parameter. -/
theorem source (C₀ : ℝ) : ∃ e₄ c : ℝ, 0 < e₄ ∧ 0 < c ∧ ∀ (θ θ' d : ℝ) (k : ℕ)
    (g : Matrix (Fin 2) (Fin 2) ℂ), IsFrame C₀ θ k g → 0 < d → d + |θ' - θ| ≤ e₄ →
    c * TQ (k + 1) θ ≤ DD (k + 1) θ * N2 (g⁻¹.mulVec (bv (zz d θ'))) := by
  obtain ⟨K, hK⟩ : ∃ K, K = |C₀| + 1 := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by rw [hK]; linarith [abs_nonneg C₀]
  have KC : C₀ ≤ K := by rw [hK]; linarith [le_abs_self C₀]
  refine ⟨1 / (8 * K), 1 / (4 * K), by positivity, by positivity, ?_⟩
  intro θ θ' d k g fr d0 hη
  have D0 := O.DD_pos (k + 1) θ
  have T0 : 0 ≤ TQ (k + 1) θ := by
    have := (QWUpper.SS_pos (Real.cos_sq_add_sin_sq θ) (k + 1)).1.1
    unfold TQ QQ; linarith
  set D := DD (k + 1) θ
  set T := TQ (k + 1) θ
  set y := N2 (g⁻¹.mulVec (bv (zz d θ')))
  have hs : U3.HS g * D ≤ 4 * (K * T) := by
    have s (i j : Fin 2) : ‖g i j‖ ^ 2 * D ≤ K * T :=
      (fr.size i j).trans (mul_le_mul_of_nonneg_right KC T0)
    rw [U3.HS_eq]
    linarith [s 0 0, s 0 1, s 1 0, s 1 1]
  have sr : T ≤ K * (D * N2 (g⁻¹.mulVec (bv (zz 0 θ)))) := by
    have a := fr.src
    have b := mul_le_mul_of_nonneg_right KC
      (mul_nonneg D0.le (QWDouble.N2_nonneg (g⁻¹.mulVec (bv (zz 0 θ)))))
    linarith
  have e : bv (zz 0 θ) = bv (zz d θ') + -(![5 / 3 * (zz d θ' - zz 0 θ), 0]) := by
    funext i; fin_cases i
    · change 5 / 3 * zz 0 θ = 5 / 3 * zz d θ' + -(5 / 3 * (zz d θ' - zz 0 θ)); ring
    · change (4 / 3 : ℂ) = 4 / 3 + -0; ring
  have dl : N2 (![5 / 3 * (zz d θ' - zz 0 θ), 0] : Fin 2 → ℂ) ≤ 25 / 9 * (1 / (8 * K)) ^ 2 := by
    have a := pow_le_pow_left₀ (norm_nonneg _) ((zz_sub d θ θ' d0).trans hη) 2
    unfold N2
    change ‖5 / 3 * (zz d θ' - zz 0 θ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 ≤ _
    have n : ‖(5 / 3 : ℂ)‖ = 5 / 3 := by
      rw [show (5 / 3 : ℂ) = ((5 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [norm_mul, n, norm_zero, mul_pow]
    linarith
  have a := U2.N2_add2 (g⁻¹.mulVec (bv (zz d θ')))
    (g⁻¹.mulVec (-(![5 / 3 * (zz d θ' - zz 0 θ), 0])))
  rw [← Matrix.mulVec_add, ← e] at a
  have b := U3.N2_mv g⁻¹ (-(![5 / 3 * (zz d θ' - zz 0 θ), 0]))
  rw [HS_inv fr.det, U2.N2_neg] at b
  have c := b.trans (mul_le_mul_of_nonneg_left dl (U3.HS_nonneg g))
  have a' := a.trans (mul_le_mul_of_nonneg_left (add_le_add_right c _) (by norm_num))
  have f := mul_le_mul_of_nonneg_left a' D0.le
  have hs' := mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ 2 * (25 / 9 * (1 / (8 * K)) ^ 2))
  have E : 4 * (K * T) * (2 * (25 / 9 * (1 / (8 * K)) ^ 2)) = 25 / 72 * (T / K) := by
    field_simp; ring
  rw [E] at hs'
  have q : D * N2 (g⁻¹.mulVec (bv (zz 0 θ))) ≤ 2 * (D * y) + 25 / 72 * (T / K) := by
    linarith
  have r := sr.trans (mul_le_mul_of_nonneg_left q (by linarith : 0 ≤ K))
  have E2 : K * (2 * (D * y) + 25 / 72 * (T / K)) = 2 * K * (D * y) + 25 / 72 * T := by
    field_simp
  rw [E2] at r
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  linarith

end L1
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace L1

theorem lower : ∃ e₄ d₁ c : ℝ, 0 < e₄ ∧ 0 < d₁ ∧ 0 < c ∧ ∀ (θ θ' d : ℝ) (k : ℕ), 6 ≤ k →
    Good θ k → 0 < d → d ≤ d₁ → d * DD k θ ≤ e₄ → |θ' - θ| ≤ d →
    c * F k ^ 2 * TQ k θ ≤ VV (zz d θ') := by
  obtain ⟨C₀, hC₀, Fr⟩ := A5.frame 4
  obtain ⟨e1, c1, he1, hc1, R⟩ := right C₀
  obtain ⟨e2, c2, he2, hc2, L⟩ := left C₀
  obtain ⟨e3, c3, he3, hc3, S⟩ := source C₀
  refine ⟨min e1 e2 / 2, e3 / 2, min c1 c2 * c3 / 4, by positivity, by positivity,
    by positivity, ?_⟩
  intro θ θ' d k hk hg d0 d1 hD hθ
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨g, fg⟩ := Fr θ n hg
  have D0 := O.DD_pos (n + 1) θ
  have hs : (d + |θ' - θ|) * DD (n + 1) θ ≤ min e1 e2 := by nlinarith
  have r := R θ θ' d n g (by omega) hg fg d0 (hs.trans (min_le_left _ _))
  have l := L θ θ' d n g (by omega) hg fg d0 (hs.trans (min_le_right _ _))
  have s := S θ θ' d n g fg d0 (by linarith)
  have z0 : zz d θ' ≠ 0 := Complex.exp_ne_zero _
  have z1 : ‖zz d θ'‖ < 1 := by
    unfold zz; rw [Complex.norm_exp, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (show -d / 2 < 0 by linarith)
  have j := jump z0 z1
  set v := Psi (zz d θ') 0
  set w := PsL (zz d θ')
  have n2 : N2 (g⁻¹.mulVec (bv (zz d θ'))) ≤ 2 * N2 (g⁻¹.mulVec v) + 2 * N2 (g⁻¹.mulVec w) := by
    rw [← j, Matrix.mulVec_sub]
    have (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      have h1 := norm_sub_le a b
      have h2 := norm_nonneg (a - b)
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    unfold N2
    have h0 := this ((g⁻¹.mulVec v) 0) ((g⁻¹.mulVec w) 0)
    have h1 := this ((g⁻¹.mulVec v) 1) ((g⁻¹.mulVec w) 1)
    simp only [Pi.sub_apply]
    linarith
  have a0 : 0 ≤ DD (n + 1) θ * N2 (g⁻¹.mulVec v) := by unfold N2; positivity
  have b0 : 0 ≤ DD (n + 1) θ * N2 (g⁻¹.mulVec w) := by unfold N2; positivity
  have F0 : 0 ≤ F (n + 1) ^ 2 := sq_nonneg _
  have m0 : 0 < min c1 c2 := lt_min hc1 hc2
  have r' : min c1 c2 * (F (n + 1) ^ 2 * (DD (n + 1) θ * N2 (g⁻¹.mulVec v))) ≤ VV (zz d θ') :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg F0 a0)).trans
      (by rw [← mul_assoc]; exact r)
  have l' : min c1 c2 * (F (n + 1) ^ 2 * (DD (n + 1) θ * N2 (g⁻¹.mulVec w))) ≤ VV (zz d θ') :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg F0 b0)).trans
      (by rw [← mul_assoc]; exact l)
  have s' : c3 * TQ (n + 1) θ ≤ 2 * (DD (n + 1) θ * N2 (g⁻¹.mulVec v)) +
      2 * (DD (n + 1) θ * N2 (g⁻¹.mulVec w)) := by
    have := mul_le_mul_of_nonneg_left n2 D0.le
    linarith
  have t := mul_le_mul_of_nonneg_left s' (mul_nonneg m0.le F0)
  have e : min c1 c2 * c3 / 4 * F (n + 1) ^ 2 * TQ (n + 1) θ =
      min c1 c2 * F (n + 1) ^ 2 * (c3 * TQ (n + 1) θ) / 4 := by ring
  rw [e]
  linarith

end L1
end QX
end

section
open QWDouble (VV ah om)
open Finset
noncomputable section
namespace QX
namespace V1

theorem exp_lt1 {x : ℝ} (h : x < 0) : Real.exp x < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 h

theorem ah_one (t : ℕ) : 1 ≤ ah t := by
  rw [QWDouble.ah_eq]
  exact le_add_of_nonneg_right (QWDouble.a2_nonneg t)

theorem sq_exp_pow (d : ℝ) (t : ℕ) : (Real.exp (-d / 2) ^ 2) ^ t = Real.exp (-(d * t)) := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem half_lt_one {d : ℝ} (hd : 0 < d) : Real.exp (-d / 2) < 1 :=
  exp_lt1 (by linarith)

theorem BB_sum {d : ℝ} (hd : 0 < d) : Summable fun t : ℕ => Real.exp (-(d * t)) * ah t :=
  (QWDouble.ah_summable (Real.exp_pos (-d / 2)) (half_lt_one hd)).congr
    fun t => by rw [sq_exp_pow]

theorem BB_ge_one {d : ℝ} (hd : 0 < d) : 1 / d ≤ BB d := by
  have q0 := Real.exp_pos (-d)
  have q1 : Real.exp (-d) < 1 := exp_lt1 (by linarith)
  have hs := hasSum_geometric_of_lt_one q0.le q1
  have h1 : (1 - Real.exp (-d))⁻¹ ≤ BB d := by
    refine hasSum_le (fun t => ?_) hs (BB_sum hd).hasSum
    have e : Real.exp (-d) ^ t = Real.exp (-(d * t)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (ah_one t)
  refine le_trans ?_ h1
  rw [one_div]
  have := Real.add_one_le_exp (-d)
  exact inv_anti₀ (by linarith) (by linarith)

theorem BB_ge : ∃ c : ℝ, 0 < c ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → c / d ≤ BB d :=
  ⟨1, one_pos, fun _ hd _ => BB_ge_one hd⟩

theorem BB_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → BB d ≤ C / d ^ 3 := by
  refine ⟨16, by norm_num, fun d hd d1 => ?_⟩
  have q0 := Real.exp_pos (-d)
  have q1 : Real.exp (-d) < 1 := exp_lt1 (by linarith)
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one 2
    (show ‖Real.exp (-d)‖ < 1 by rwa [Real.norm_of_nonneg q0.le])).mul_left 2
  have h1 : BB d ≤ 2 * (1 / (1 - Real.exp (-d)) ^ (2 + 1)) := by
    refine hasSum_le (fun t => ?_) (BB_sum hd).hasSum hs
    have e : Real.exp (-d) ^ t = Real.exp (-(d * t)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have c : (((t + 2).choose 2 : ℕ) : ℝ) = (t + 2) * (t + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [e, c]
    have h2 : ah t ≤ (t + 2) * (t + 1) := by
      have := QWDouble.ah_le t
      have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      nlinarith
    calc Real.exp (-(d * t)) * ah t ≤ Real.exp (-(d * t)) * ((t + 2) * (t + 1)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = _ := by ring
  have h3 : d / 2 ≤ 1 - Real.exp (-d) := by
    have h4 := Real.add_one_le_exp d
    have h5 : Real.exp (-d) * Real.exp d = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  have h6 : (d / 2) ^ 3 ≤ (1 - Real.exp (-d)) ^ 3 := pow_le_pow_left₀ (by linarith) h3 3
  refine h1.trans ?_
  have h7 : 1 / (1 - Real.exp (-d)) ^ 3 ≤ 1 / (d / 2) ^ 3 :=
    one_div_le_one_div_of_le (pow_pos (by linarith) 3) h6
  calc 2 * (1 / (1 - Real.exp (-d)) ^ (2 + 1)) ≤ 2 * (1 / (d / 2) ^ 3) :=
        mul_le_mul_of_nonneg_left h7 (by norm_num)
    _ = 16 / d ^ 3 := by field_simp; norm_num

theorem zz_om (d s : ℝ) :
    zz d (2 * Real.pi * s) = ((Real.exp (-d / 2) : ℝ) : ℂ) * om (s : AddCircle (1 : ℝ)) := by
  have e : (⟨-d / 2, 2 * Real.pi * s⟩ : ℂ) =
      ((-d / 2 : ℝ) : ℂ) + 2 * Real.pi * Complex.I * s := by
    apply Complex.ext <;> simp
  rw [zz, e, Complex.exp_add, om, fourier_coe_apply, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

open MeasureTheory in
theorem scale_int (f : ℝ → ENNReal) (a : ℝ) :
    ∫⁻ x in Set.Ioc a (a + 2 * Real.pi), f x = ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ s in Set.Ioc (a / (2 * Real.pi)) (a / (2 * Real.pi) + 1), f (2 * Real.pi * s) := by
  have p : 0 < 2 * Real.pi := by positivity
  have hp : (2 * Real.pi) ≠ 0 := p.ne'
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  conv_lhs => rw [← Real.smul_map_volume_mul_left hp]
  rw [lintegral_smul_measure, abs_of_pos p, smul_eq_mul]
  congr 1
  have h := lintegral_map_equiv (μ := (volume : Measure ℝ))
    ((Set.Ioc a (a + 2 * Real.pi)).indicator f) (Homeomorph.mulLeft₀ (2 * Real.pi) hp).toMeasurableEquiv
  refine Eq.trans h (lintegral_congr fun s => ?_)
  have e : (2 * Real.pi * s ∈ Set.Ioc a (a + 2 * Real.pi)) ↔
      s ∈ Set.Ioc (a / (2 * Real.pi)) (a / (2 * Real.pi) + 1) := by
    have e1 : a / (2 * Real.pi) + 1 = (a + 2 * Real.pi) / (2 * Real.pi) := by field_simp
    rw [Set.mem_Ioc, Set.mem_Ioc, e1, div_lt_iff₀ p, le_div_iff₀ p, mul_comm s]
  change (Set.Ioc a (a + 2 * Real.pi)).indicator f (2 * Real.pi * s) = _
  by_cases hs : s ∈ Set.Ioc (a / (2 * Real.pi)) (a / (2 * Real.pi) + 1)
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (e.2 hs)]
  · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun h => hs (e.1 h))]

open MeasureTheory in
theorem circle {d : ℝ} (hd : 0 < d) (a : ℝ) :
    ∫⁻ x in Set.Ioc a (a + 2 * Real.pi), ENNReal.ofReal (VV (zz d x)) =
      ENNReal.ofReal (2 * Real.pi * BB d) := by
  rw [scale_int, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  congr 1
  simp only [zz_om]
  have h1 := AddCircle.lintegral_preimage (1 : ℝ) (a / (2 * Real.pi))
    (fun s => ENNReal.ofReal (VV (((Real.exp (-d / 2) : ℝ) : ℂ) * om s)))
  refine h1.trans ?_
  rw [AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure, ENNReal.ofReal_one, one_smul,
    QWDouble.VV_avg (Real.exp_pos _) (half_lt_one hd)]
  congr 1
  exact tsum_congr fun t => by rw [sq_exp_pow]

theorem BB_nonneg (d : ℝ) : 0 ≤ BB d :=
  tsum_nonneg fun t => mul_nonneg (Real.exp_pos _).le (QWDouble.ah_nonneg t)

open MeasureTheory in
/-- Upper bound for the mean by a finite cover. -/
theorem avg_cover {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (E : Finset ℝ) (r V : ℝ → ℝ)
    (h0 : ∀ x ∈ E, 0 ≤ r x ∧ 0 ≤ V x)
    (h : ∀ θ' ∈ Set.Icc 0 (2 * Real.pi), VV (zz d θ') ≤ C ∨
      ∃ x ∈ E, |θ' - x| ≤ r x ∧ VV (zz d θ') ≤ V x) :
    BB d ≤ C + ∑ x ∈ E, r x * V x := by
  have S0 : 0 ≤ ∑ x ∈ E, r x * V x := sum_nonneg fun x hx => mul_nonneg (h0 x hx).1 (h0 x hx).2
  have p0 : 0 ≤ 2 * Real.pi := by positivity
  let g : ℝ → ℝ → ENNReal := fun x =>
    (Metric.closedBall x (r x)).indicator fun _ => ENNReal.ofReal (V x)
  have gm (x : ℝ) : Measurable (g x) := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have key : ENNReal.ofReal (2 * Real.pi * BB d) ≤
      ENNReal.ofReal (C * (2 * Real.pi) + ∑ x ∈ E, V x * (2 * r x)) := by
    rw [← circle hd 0]
    calc ∫⁻ x in Set.Ioc 0 (0 + 2 * Real.pi), ENNReal.ofReal (VV (zz d x))
        ≤ ∫⁻ y in Set.Ioc 0 (0 + 2 * Real.pi), (ENNReal.ofReal C + ∑ x ∈ E, g x y) := by
          refine setLIntegral_mono' measurableSet_Ioc fun y hy => ?_
          rw [zero_add] at hy
          rcases h y ⟨hy.1.le, hy.2⟩ with h1 | ⟨x, hx, h1, h2⟩
          · exact (ENNReal.ofReal_le_ofReal h1).trans le_self_add
          · refine le_trans ?_ le_add_self
            refine le_trans ?_ (single_le_sum (f := fun x => g x y) (fun _ _ => bot_le) hx)
            have hm : y ∈ Metric.closedBall x (r x) := by
              rw [Metric.mem_closedBall, Real.dist_eq]; exact h1
            change _ ≤ (Metric.closedBall x (r x)).indicator (fun _ => ENNReal.ofReal (V x)) y
            rw [Set.indicator_of_mem hm]
            exact ENNReal.ofReal_le_ofReal h2
      _ = ENNReal.ofReal C * ENNReal.ofReal (2 * Real.pi) +
            ∑ x ∈ E, ∫⁻ y in Set.Ioc 0 (0 + 2 * Real.pi), g x y := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc,
            lintegral_finsetSum _ fun x _ => gm x, zero_add, sub_zero]
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (2 * Real.pi) +
            ∑ x ∈ E, ENNReal.ofReal (V x * (2 * r x)) := by
          refine add_le_add le_rfl (sum_le_sum fun x hx => ?_)
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet,
            Real.volume_closedBall, ENNReal.ofReal_mul (h0 x hx).2]
      _ = _ := by
          rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_sum_of_nonneg fun x hx =>
            mul_nonneg (h0 x hx).2 (mul_nonneg zero_le_two (h0 x hx).1),
            ← ENNReal.ofReal_add (mul_nonneg hC p0) (sum_nonneg fun x hx =>
            mul_nonneg (h0 x hx).2 (mul_nonneg zero_le_two (h0 x hx).1))]
  have e : ∑ x ∈ E, V x * (2 * r x) = 2 * ∑ x ∈ E, r x * V x := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [e, ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  have := Real.pi_gt_three
  have h2 : 2 * Real.pi * BB d ≤ 2 * Real.pi * (C + ∑ x ∈ E, r x * V x) := by nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

open MeasureTheory in
/-- Lower bound for the mean by disjoint arcs. -/
theorem avg_lower {ι : Type} {d r x₀ : ℝ} (hd : 0 < d) (r0 : 0 ≤ r) (r1 : r ≤ 1) (E : Finset ι)
    (x m : ι → ℝ) (hx : ∀ u ∈ E, |x u - x₀| ≤ 1) (hm : ∀ u ∈ E, 0 ≤ m u)
    (hs : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → 2 * r < |x u - x v|)
    (h : ∀ u ∈ E, ∀ θ', |θ' - x u| ≤ r → m u ≤ VV (zz d θ')) :
    ∑ u ∈ E, r * m u ≤ Real.pi * BB d := by
  have p3 := Real.pi_gt_three
  have dis : Set.PairwiseDisjoint (↑E : Set ι) fun u => Metric.closedBall (x u) r := by
    intro u hu v hv huv
    refine Metric.closedBall_disjoint_closedBall ?_
    rw [Real.dist_eq]
    linarith [hs u hu v hv huv]
  have key : ENNReal.ofReal (∑ u ∈ E, m u * (2 * r)) ≤ ENNReal.ofReal (2 * Real.pi * BB d) := by
    rw [← circle hd (x₀ - Real.pi), ENNReal.ofReal_sum_of_nonneg fun u hu =>
      mul_nonneg (hm u hu) (mul_nonneg zero_le_two r0)]
    calc ∑ u ∈ E, ENNReal.ofReal (m u * (2 * r))
        ≤ ∑ u ∈ E, ∫⁻ y in Metric.closedBall (x u) r, ENNReal.ofReal (VV (zz d y)) := by
          refine sum_le_sum fun u hu => ?_
          rw [ENNReal.ofReal_mul (hm u hu), ← Real.volume_closedBall (x u) r, ← setLIntegral_const]
          refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun y hy => ?_
          rw [Metric.mem_closedBall, Real.dist_eq] at hy
          exact ENNReal.ofReal_le_ofReal (h u hu y hy)
      _ = ∫⁻ y in ⋃ u ∈ E, Metric.closedBall (x u) r, ENNReal.ofReal (VV (zz d y)) :=
          (lintegral_biUnion_finset dis
            (fun u _ => Metric.isClosed_closedBall.measurableSet) _).symm
      _ ≤ _ := by
          refine lintegral_mono_set (Set.iUnion₂_subset fun u hu y hy => ?_)
          rw [Metric.mem_closedBall, Real.dist_eq] at hy
          have h1 := abs_le.1 hy
          have h2 := abs_le.1 (hx u hu)
          exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have e : ∑ u ∈ E, m u * (2 * r) = 2 * ∑ u ∈ E, r * m u := by
    rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
  have B0 := BB_nonneg d
  rw [e, ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  linarith

end V1
end QX
end
end

section
open QWDouble (VV)
open Finset
noncomputable section
namespace QX
namespace V1

/-- Finitely many disjoint arcs whose enlargements cover a compact set. -/
theorem pick_arcs {K : Set ℝ} (hK : IsCompact K) (ρ : ℝ → ℝ) (h : ∀ x ∈ K, 0 < ρ x) :
    ∃ E : Finset ℝ, (∀ x ∈ E, x ∈ K) ∧ (∀ x ∈ E, ∀ y ∈ E, x ≠ y → ρ x < |x - y|) ∧
      ∀ y ∈ K, ∃ x ∈ E, |y - x| ≤ 5 * ρ x := by
  classical
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (ρ x))
    fun x hx => Metric.ball_mem_nhds x (h x hx)
  obtain ⟨u, hut, hdis, hen⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (↑t : Set ℝ) (fun x => x) ρ (∑ x ∈ t, ρ x)
    (fun a ha => single_le_sum (fun i hi => (h i (htK i hi)).le) (mem_coe.1 ha)) 5 (by norm_num)
  have hf : u.Finite := t.finite_toSet.subset hut
  refine ⟨hf.toFinset, fun x hx => htK x (hut (hf.mem_toFinset.1 hx)), ?_, ?_⟩
  · intro x hx y hy hxy
    have hxu := hf.mem_toFinset.1 hx
    have hyu := hf.mem_toFinset.1 hy
    by_contra hc
    rw [not_lt] at hc
    have hd : Disjoint (Metric.closedBall x (ρ x)) (Metric.closedBall y (ρ y)) := hdis hxu hyu hxy
    have h1 : y ∈ Metric.closedBall x (ρ x) := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]; exact hc
    exact Set.disjoint_left.1 hd h1 (Metric.mem_closedBall_self (h y (htK y (hut hyu))).le)
  · intro y hy
    obtain ⟨a, ha, hya⟩ := Set.mem_iUnion₂.1 (hcov hy)
    obtain ⟨b, hb, hab⟩ := hen a ha
    have h1 := hab (Metric.ball_subset_closedBall hya)
    rw [Metric.mem_closedBall, Real.dist_eq] at h1
    exact ⟨b, hf.mem_toFinset.2 hb, h1⟩

theorem compact_sin : IsCompact {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧
    25 / 169 ≤ Real.sin θ ^ 2} :=
  isCompact_Icc.inter_right (isClosed_le continuous_const (Real.continuous_sin.pow 2))

/-- Discretization: finitely many separated angles suffice for the upper bound. -/
theorem discretize : ∃ e₀ e₃ C d₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 1 ∧ 0 < e₃ ∧ 1 ≤ C ∧ 0 < d₀ ∧ ∀ d : ℝ,
    0 < d → d ≤ d₀ → ∃ (E : Finset ℝ) (kk : ℝ → ℕ),
    (∀ θ ∈ E, θ ∈ Set.Icc 0 (2 * Real.pi) ∧ 25 / 169 ≤ Real.sin θ ^ 2 ∧ KS e₀ d θ (kk θ)) ∧
    (∀ θ ∈ E, ∀ θ' ∈ E, θ ≠ θ' → e₃ < |θ - θ'| * DD (kk θ) θ) ∧
    BB d ≤ C + C * ∑ θ ∈ E, F (kk θ) ^ 2 * TQ (kk θ) θ / DD (kk θ) θ := by
  classical
  obtain ⟨e₀, C, d₁, e0, e1, hC, hd₁, up⟩ := U3.upper
  obtain ⟨C', d₂, hC', hd₂, gp⟩ := U3.gap
  refine ⟨e₀, e₀ / 5, max C C', min (min d₁ d₂) e₀, e0, e1, by positivity, le_max_of_le_left hC,
    lt_min (lt_min hd₁ hd₂) e0, fun d d0 hd => ?_⟩
  have dA : d ≤ d₁ := hd.trans ((min_le_left _ _).trans (min_le_left _ _))
  have dB : d ≤ d₂ := hd.trans ((min_le_left _ _).trans (min_le_right _ _))
  have dC : d ≤ e₀ := hd.trans (min_le_right _ _)
  have ex (θ : ℝ) : ∃ k, 25 / 169 ≤ Real.sin θ ^ 2 → KS e₀ d θ k := by
    by_cases hs : 25 / 169 ≤ Real.sin θ ^ 2
    · obtain ⟨k, hk⟩ := U3.exists_KS d0 dC hs
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose kk hkk using ex
  have D0 (θ : ℝ) : 0 < DD (kk θ) θ := O.DD_pos _ _
  have T0 (θ : ℝ) : 0 ≤ TQ (kk θ) θ := by
    have := (QWUpper.SS_pos (Real.cos_sq_add_sin_sq θ) (kk θ)).1.1
    unfold TQ QQ; linarith
  obtain ⟨E, hE, hsep, hcov⟩ := pick_arcs compact_sin (fun θ => e₀ / 5 / DD (kk θ) θ)
    fun θ _ => div_pos (by positivity) (D0 θ)
  have C0 : 0 ≤ C := by linarith
  refine ⟨E, kk, fun θ h => ⟨(hE θ h).1, (hE θ h).2, hkk θ (hE θ h).2⟩, fun θ h θ' h' hn => ?_, ?_⟩
  · exact (div_lt_iff₀ (D0 θ)).1 (hsep θ h θ' h' hn)
  have key := avg_cover d0 (by linarith : 0 ≤ C') E (fun θ => e₀ / DD (kk θ) θ)
    (fun θ => C * F (kk θ) ^ 2 * TQ (kk θ) θ)
    (fun θ _ => ⟨(div_pos e0 (D0 θ)).le, mul_nonneg (mul_nonneg C0 (sq_nonneg _)) (T0 θ)⟩)
    (fun θ' h' => by
      by_cases hs : 25 / 169 ≤ Real.sin θ' ^ 2
      · obtain ⟨θ, hθ, h1⟩ := hcov θ' ⟨h', hs⟩
        have h2 : |θ' - θ| ≤ e₀ / DD (kk θ) θ := h1.trans (le_of_eq (by ring))
        refine Or.inr ⟨θ, hθ, h2, ?_⟩
        exact up θ θ' d (kk θ) d0 dA (hE θ hθ).2 (hkk θ (hE θ hθ).2) ((le_div_iff₀ (D0 θ)).1 h2)
      · exact Or.inl (gp θ' d d0 dB (not_le.1 hs)))
  have S0 : 0 ≤ ∑ θ ∈ E, F (kk θ) ^ 2 * TQ (kk θ) θ / DD (kk θ) θ :=
    sum_nonneg fun θ _ => div_nonneg (mul_nonneg (sq_nonneg _) (T0 θ)) (D0 θ).le
  refine key.trans (add_le_add (le_max_right _ _) ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C C') S0)
  rw [mul_sum]
  refine sum_le_sum fun θ _ => ?_
  have h3 : 0 ≤ C * (F (kk θ) ^ 2 * TQ (kk θ) θ / DD (kk θ) θ) :=
    mul_nonneg C0 (div_nonneg (mul_nonneg (sq_nonneg _) (T0 θ)) (D0 θ).le)
  calc e₀ / DD (kk θ) θ * (C * F (kk θ) ^ 2 * TQ (kk θ) θ)
      = e₀ * (C * (F (kk θ) ^ 2 * TQ (kk θ) θ / DD (kk θ) θ)) := by ring
    _ ≤ 1 * (C * (F (kk θ) ^ 2 * TQ (kk θ) θ / DD (kk θ) θ)) :=
        mul_le_mul_of_nonneg_right e1 h3
    _ = _ := one_mul _

end V1
end QX
end
end

section
open Finset
namespace QX
namespace K1

theorem loops_aux {S : Type} (st : ℕ → S) (e : ℕ) : ∀ (n : ℕ) (U : Finset S), U.card = n →
    ∀ a ≤ e, (∀ i, a ≤ i → i < e → st i ∈ U) →
    ∃ L : List (S × ℕ), L.length ≤ n ∧ Follows st a L e := by
  classical
  intro n
  induction n with
  | zero =>
    intro U hU a ha h
    rcases ha.eq_or_lt with h0 | h0
    · exact ⟨[], le_refl _, h0⟩
    · have := h a le_rfl h0
      rw [Finset.card_eq_zero.mp hU] at this
      exact absurd this (Finset.notMem_empty _)
  | succ n ih =>
    intro U hU a ha h
    rcases ha.eq_or_lt with h0 | h0
    · exact ⟨[], Nat.zero_le _, h0⟩
    · have ae : a ≤ e - 1 := by omega
      have t1 : st (Nat.findGreatest (fun i => st i = st a) (e - 1)) = st a :=
        Nat.findGreatest_spec (P := fun i => st i = st a) ae rfl
      have t2 : a ≤ Nat.findGreatest (fun i => st i = st a) (e - 1) :=
        Nat.le_findGreatest (P := fun i => st i = st a) ae rfl
      have t3 : Nat.findGreatest (fun i => st i = st a) (e - 1) ≤ e - 1 := Nat.findGreatest_le _
      have t4 : ∀ i, Nat.findGreatest (fun i => st i = st a) (e - 1) < i → i ≤ e - 1 →
          ¬ st i = st a := fun i h1 h2 =>
        Nat.findGreatest_is_greatest (P := fun i => st i = st a) h1 h2
      generalize Nat.findGreatest (fun i => st i = st a) (e - 1) = t at t1 t2 t3 t4
      have hm := h a le_rfl h0
      obtain ⟨L, h1, h2⟩ := ih (U.erase (st a)) (by rw [Finset.card_erase_of_mem hm, hU]; rfl)
        (t + 1) (by omega) (fun i h1 h2 => Finset.mem_erase.mpr
          ⟨t4 i (by omega) (by omega), h i (by omega) h2⟩)
      refine ⟨(st a, t - a) :: L, by rw [List.length_cons]; omega, rfl, ?_, ?_⟩
      · rw [Nat.add_sub_cancel' t2]; exact t1
      · rw [Nat.add_sub_cancel' t2]; exact h2

/-- Every path decomposes into at most `card S` loops at different states. -/
theorem loops {S : Type} [Fintype S] (st : ℕ → S) (a e : ℕ) (h : a ≤ e) :
    ∃ L : List (S × ℕ), L.length ≤ Fintype.card S ∧ Follows st a L e :=
  loops_aux st e _ Finset.univ rfl a h fun _ _ _ => Finset.mem_univ _

/-- all lists of representatives for a pattern -/
def repSet {S ρ : Type} [DecidableEq ρ] (T : S → ℕ → Finset ρ) : List (S × ℕ) → Finset (List ρ)
  | [] => {[]}
  | p :: P => (T p.1 p.2 ×ˢ repSet T P).image (fun q => q.1 :: q.2)

theorem mem_repSet {S ρ : Type} [DecidableEq ρ] (T : S → ℕ → Finset ρ) {P : List (S × ℕ)}
    {R : List ρ} (h : List.Forall₂ (fun p r => r ∈ T p.1 p.2) P R) : R ∈ repSet T P := by
  induction h with
  | nil => exact Finset.mem_singleton_self _
  | cons h1 _ ih => exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨h1, ih⟩, rfl⟩

theorem zip_nonneg {S ρ : Type} (w : S → ℕ → ρ → ℝ) (hw : ∀ c l r, 0 ≤ w c l r)
    (P : List (S × ℕ)) : ∀ R : List ρ, 0 ≤ (List.zipWith (fun p r => w p.1 p.2 r) P R).prod := by
  induction P with
  | nil => intro R; rw [List.zipWith_nil_left, List.prod_nil]; exact zero_le_one
  | cons p P ih =>
    intro R
    cases R with
    | nil => rw [List.zipWith_nil_right, List.prod_nil]; exact zero_le_one
    | cons r R => rw [List.zipWith_cons_cons, List.prod_cons]; exact mul_nonneg (hw _ _ _) (ih R)

theorem repSet_sum {S ρ : Type} [DecidableEq ρ] (N : ℕ) (T : S → ℕ → Finset ρ)
    (w : S → ℕ → ρ → ℝ) (B x : ℝ) (hB : 1 ≤ B) (hx : 1 ≤ x) (hw : ∀ c l r, 0 ≤ w c l r)
    (hT : ∀ c, ∀ l ≤ N, ∑ r ∈ T c l, w c l r ≤ B * x ^ l) (P : List (S × ℕ))
    (hP : (P.map Prod.snd).sum ≤ N) :
    ∑ R ∈ repSet T P, (List.zipWith (fun p r => w p.1 p.2 r) P R).prod ≤
      B ^ P.length * x ^ (P.map Prod.snd).sum := by
  induction P with
  | nil =>
    rw [repSet, Finset.sum_singleton, List.zipWith_nil_left, List.prod_nil, List.map_nil,
      List.sum_nil, List.length_nil, pow_zero, pow_zero, mul_one]
  | cons p P ih =>
    rw [List.map_cons, List.sum_cons] at hP ⊢
    have ih := ih (by omega)
    have inj : Set.InjOn (fun q : ρ × List ρ => q.1 :: q.2)
        ((T p.1 p.2 ×ˢ repSet T P : Finset (ρ × List ρ)) : Set (ρ × List ρ)) := by
      rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      injection h with h1 h2
      exact Prod.ext h1 h2
    rw [repSet, Finset.sum_image inj, Finset.sum_product]
    have e : ∀ r ∈ T p.1 p.2, ∑ R ∈ repSet T P,
        (List.zipWith (fun p r => w p.1 p.2 r) (p :: P) (r :: R)).prod =
        w p.1 p.2 r * ∑ R ∈ repSet T P, (List.zipWith (fun p r => w p.1 p.2 r) P R).prod := by
      intro r _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun R _ => by rw [List.zipWith_cons_cons, List.prod_cons]
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, List.length_cons, pow_succ, pow_add]
    calc _ ≤ (B * x ^ p.2) * (B ^ P.length * x ^ (P.map Prod.snd).sum) :=
          mul_le_mul (hT _ _ (by omega)) ih (Finset.sum_nonneg fun R _ => zip_nonneg w hw P R)
            (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
      _ = _ := by ring

theorem snd_le {S : Type} {P : List (S × ℕ)} {p : S × ℕ} (h : p ∈ P) :
    p.2 ≤ (P.map Prod.snd).sum := by
  induction P with
  | nil => exact absurd h List.not_mem_nil
  | cons q P ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [h]; omega
    · have := ih h; omega

theorem pat_count {S : Type} [Fintype S] [DecidableEq S] (M N : ℕ) (Q : Finset (List (S × ℕ)))
    (h : ∀ P ∈ Q, P.length ≤ M ∧ (P.map Prod.snd).sum ≤ N) :
    Q.card ≤ (Fintype.card S * (N + 1) + 1) ^ M := by
  have c : Fintype.card (Fin M → Option (S × Fin (N + 1))) =
      (Fintype.card S * (N + 1) + 1) ^ M := by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  rw [← c, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun P k => (P[(k : ℕ)]?).map fun p => (p.1, Fin.ofNat (N + 1) p.2))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  intro P hP P' hP' he
  have a1 := h P hP
  have a2 := h P' hP'
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < M
  · have hh := congrFun he ⟨k, hk⟩
    dsimp only at hh
    rcases h1 : P[k]? with _ | p <;> rcases h2 : P'[k]? with _ | p'
    · rfl
    · rw [h1, h2] at hh; exact absurd hh (by rintro ⟨⟩)
    · rw [h1, h2] at hh; exact absurd hh (by rintro ⟨⟩)
    · rw [h1, h2, Option.map_some, Option.map_some] at hh
      have hh := Option.some.inj hh
      have b1 := (snd_le (List.mem_of_getElem? h1)).trans a1.2
      have b2 := (snd_le (List.mem_of_getElem? h2)).trans a2.2
      have e1 : p.1 = p'.1 := (Prod.ext_iff.mp hh).1
      have e2 : p.2 % (N + 1) = p'.2 % (N + 1) := congrArg Fin.val (Prod.ext_iff.mp hh).2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
      exact congrArg some (Prod.ext e1 e2)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The sum over all points with a given code. `pat i` is the pattern of `i`, `rep i` the list
of its representatives. -/
theorem code_sum {ι S ρ : Type} [Fintype S] [DecidableEq S] [DecidableEq ρ] (M N : ℕ)
    (T : S → ℕ → Finset ρ) (w : S → ℕ → ρ → ℝ) (A B x : ℝ) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hx : 1 ≤ x) (hw : ∀ c l r, 0 ≤ w c l r) (hT : ∀ c, ∀ l ≤ N, ∑ r ∈ T c l, w c l r ≤ B * x ^ l)
    (E : Finset ι) (V : ι → ℝ) (pat : ι → List (S × ℕ)) (rep : ι → List ρ)
    (h1 : ∀ i ∈ E, (pat i).length ≤ M ∧ ((pat i).map Prod.snd).sum ≤ N)
    (h2 : ∀ i ∈ E, List.Forall₂ (fun p r => r ∈ T p.1 p.2) (pat i) (rep i))
    (h3 : ∀ i ∈ E, V i ≤ A * (List.zipWith (fun p r => w p.1 p.2 r) (pat i) (rep i)).prod)
    (h4 : ∀ i ∈ E, ∀ j ∈ E, pat i = pat j → rep i = rep j → i = j) :
    ∑ i ∈ E, V i ≤ A * ((Fintype.card S * (N + 1) + 1 : ℕ) : ℝ) ^ M * B ^ M * x ^ N := by
  have B0 : 0 ≤ B := by linarith
  have x0 : 0 ≤ x := by linarith
  have k0 : 0 ≤ A * (B ^ M * x ^ N) := mul_nonneg hA (mul_nonneg (pow_nonneg B0 _) (pow_nonneg x0 _))
  have hf : ∀ P ∈ E.image pat, ∑ i ∈ E with pat i = P, V i ≤ A * (B ^ M * x ^ N) := by
    intro P hP
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hP
    have j1 := h1 j hj
    calc ∑ i ∈ E with pat i = pat j, V i
        ≤ ∑ i ∈ E with pat i = pat j,
          A * (List.zipWith (fun p r => w p.1 p.2 r) (pat j) (rep i)).prod := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨i1, i2⟩ := Finset.mem_filter.mp hi
          have := h3 i i1
          rwa [i2] at this
      _ = ∑ R ∈ (E.filter fun i => pat i = pat j).image rep,
          A * (List.zipWith (fun p r => w p.1 p.2 r) (pat j) R).prod := by
          rw [Finset.sum_image]
          intro i hi i' hi' he
          obtain ⟨i1, i2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
          obtain ⟨i3, i4⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi')
          exact h4 i i1 i' i3 (i2.trans i4.symm) he
      _ ≤ ∑ R ∈ repSet T (pat j),
          A * (List.zipWith (fun p r => w p.1 p.2 r) (pat j) R).prod := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun R _ _ => mul_nonneg hA (zip_nonneg w hw _ _)
          intro R hR
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hR
          obtain ⟨i1, i2⟩ := Finset.mem_filter.mp hi
          rw [← i2]
          exact mem_repSet T (h2 i i1)
      _ ≤ A * (B ^ M * x ^ N) := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ((repSet_sum N T w B x hB hx hw hT _ j1.2).trans ?_) hA
          exact mul_le_mul (pow_le_pow_right₀ hB j1.1) (pow_le_pow_right₀ hx j1.2)
            (pow_nonneg x0 _) (pow_nonneg B0 _)
  have hc : ((E.image pat).card : ℝ) ≤ ((Fintype.card S * (N + 1) + 1 : ℕ) : ℝ) ^ M := by
    have := pat_count M N (E.image pat) (fun P hP => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hP
      exact h1 j hj)
    exact_mod_cast this
  calc ∑ i ∈ E, V i = ∑ P ∈ E.image pat, ∑ i ∈ E with pat i = P, V i :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi) _).symm
    _ ≤ ∑ _P ∈ E.image pat, A * (B ^ M * x ^ N) := Finset.sum_le_sum hf
    _ = ((E.image pat).card : ℝ) * (A * (B ^ M * x ^ N)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Fintype.card S * (N + 1) + 1 : ℕ) : ℝ) ^ M * (A * (B ^ M * x ^ N)) :=
        mul_le_mul_of_nonneg_right hc k0
    _ = _ := by ring

end K1

namespace K3

theorem cut_aux {ρ : Type} [DecidableEq ρ] (R : Finset ρ) (W : List ρ → ℝ) (stop : List ρ → Prop)
    (N : ℕ) (hs : ∀ w, (∀ y ∈ w, y ∈ R) → ¬ stop w → W w ≤ ∑ y ∈ R, W (w ++ [y]))
    (hN : ∀ w, (∀ y ∈ w, y ∈ R) → N ≤ w.length → stop w) (n : ℕ) :
    ∀ u : List ρ, (∀ y ∈ u, y ∈ R) → N ≤ u.length + n → (∀ v, v <+: u → v ≠ u → ¬ stop v) →
    ∃ Cut : Finset (List ρ), (∀ w ∈ Cut, u <+: w ∧ (∀ y ∈ w, y ∈ R) ∧ stop w ∧
      ∀ v, v <+: w → v ≠ w → ¬ stop v) ∧ W u ≤ ∑ w ∈ Cut, W w := by
  classical
  have base : ∀ u : List ρ, (∀ y ∈ u, y ∈ R) → stop u → (∀ v, v <+: u → v ≠ u → ¬ stop v) →
      ∃ Cut : Finset (List ρ), (∀ w ∈ Cut, u <+: w ∧ (∀ y ∈ w, y ∈ R) ∧ stop w ∧
      ∀ v, v <+: w → v ≠ w → ¬ stop v) ∧ W u ≤ ∑ w ∈ Cut, W w := by
    intro u hu hst hv
    refine ⟨{u}, fun w hw => ?_, (Finset.sum_singleton _ _).ge⟩
    rw [Finset.mem_singleton.mp hw]
    exact ⟨List.prefix_refl u, hu, hst, hv⟩
  induction n with
  | zero => exact fun u hu hl hv => base u hu (hN u hu hl) hv
  | succ n ih =>
    intro u hu hl hv
    by_cases hst : stop u
    · exact base u hu hst hv
    have hy : ∀ y ∈ R, ∃ Cut : Finset (List ρ), (∀ w ∈ Cut, u ++ [y] <+: w ∧ (∀ y ∈ w, y ∈ R) ∧
        stop w ∧ ∀ v, v <+: w → v ≠ w → ¬ stop v) ∧ W (u ++ [y]) ≤ ∑ w ∈ Cut, W w := by
      intro y hy
      refine ih (u ++ [y]) (fun z hz => ?_) (by rw [List.length_append, List.length_singleton]; omega)
        (fun v h1 h2 => ?_)
      · rcases List.mem_append.mp hz with hz | hz
        · exact hu z hz
        · rw [List.mem_singleton.mp hz]; exact hy
      · rcases List.prefix_concat_iff.mp h1 with h | h
        · exact absurd h h2
        · by_cases e : v = u
          · rw [e]; exact hst
          · exact hv v h e
    choose! Cut h1 h2 using hy
    refine ⟨R.biUnion Cut, fun w hw => ?_, ?_⟩
    · obtain ⟨y, hy, hw⟩ := Finset.mem_biUnion.mp hw
      have := h1 y hy w hw
      exact ⟨(List.prefix_append u [y]).trans this.1, this.2⟩
    · rw [Finset.sum_biUnion]
      · exact (hs u hu hst).trans (Finset.sum_le_sum h2)
      · intro y hy z hz hyz
        refine Finset.disjoint_left.mpr fun w hw hw' => hyz ?_
        have p1 := (h1 y hy w hw).1
        have p2 := (h1 z hz w hw').1
        have p3 := List.prefix_of_prefix_length_le p1 p2
          (by rw [List.length_append, List.length_append]; rfl)
        have p4 := p3.eq_of_length (by rw [List.length_append, List.length_append]; rfl)
        exact List.singleton_injective (List.append_cancel_left p4)

theorem cut {ρ : Type} [DecidableEq ρ] (R : Finset ρ) (W : List ρ → ℝ) (stop : List ρ → Prop)
    (N : ℕ) (hs : ∀ w, (∀ y ∈ w, y ∈ R) → ¬ stop w → W w ≤ ∑ y ∈ R, W (w ++ [y]))
    (hN : ∀ w, (∀ y ∈ w, y ∈ R) → N ≤ w.length → stop w) :
    ∃ Cut : Finset (List ρ), (∀ w ∈ Cut, (∀ y ∈ w, y ∈ R) ∧ stop w ∧
      ∀ v, v <+: w → v ≠ w → ¬ stop v) ∧ W [] ≤ ∑ w ∈ Cut, W w := by
  obtain ⟨Cut, h1, h2⟩ := cut_aux R W stop N hs hN N [] (fun y hy => absurd hy List.not_mem_nil)
    (Nat.le_add_left _ _) (fun v h h' => absurd (List.prefix_nil.mp h) h')
  exact ⟨Cut, fun w hw => (h1 w hw).2, h2⟩

/-- Two different stopped words part at a first letter. -/
theorem split {ρ : Type} (stop : List ρ → Prop) (u v : List ρ) (h : u ≠ v) (hu : stop u)
    (hv : stop v) (hu' : ∀ w, w <+: u → w ≠ u → ¬ stop w) (hv' : ∀ w, w <+: v → w ≠ v → ¬ stop w) :
    ∃ (w : List ρ) (x y : ρ), x ≠ y ∧ w ++ [x] <+: u ∧ w ++ [y] <+: v := by
  induction u generalizing v stop with
  | nil => exact absurd hu (hv' [] List.nil_prefix h)
  | cons a u ih =>
    cases v with
    | nil => exact absurd hv (hu' [] List.nil_prefix (Ne.symm h))
    | cons b v =>
      by_cases e : a = b
      · subst e
        obtain ⟨w, x, y, h1, h2, h3⟩ := ih (fun w => stop (a :: w)) v
          (fun h' => h (congrArg _ h')) hu hv
          (fun w p q => hu' (a :: w) (List.cons_prefix_cons.mpr ⟨rfl, p⟩)
            fun h' => q (List.cons.inj h').2)
          (fun w p q => hv' (a :: w) (List.cons_prefix_cons.mpr ⟨rfl, p⟩)
            fun h' => q (List.cons.inj h').2)
        exact ⟨a :: w, x, y, h1, List.cons_prefix_cons.mpr ⟨rfl, h2⟩,
          List.cons_prefix_cons.mpr ⟨rfl, h3⟩⟩
      · exact ⟨[], a, b, e, List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩,
          List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩⟩

end K3
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace K1

theorem follows_len {S : Type} (st : ℕ → S) (a : ℕ) (L : List (S × ℕ)) (e : ℕ)
    (h : Follows st a L e) : a + (L.map Prod.snd).sum + L.length = e := by
  induction L generalizing a with
  | nil => simpa [Follows] using h
  | cons p L ih =>
    obtain ⟨c, l⟩ := p
    have := ih _ h.2.2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

end K1
end QX
end

section
open Finset
namespace QX
namespace K2

theorem lb_add (b : Bool) (i j : ℕ) : lb (lb b i) j = lb b (i + j) := by
  unfold lb; rw [Nat.bodd_add, Bool.xor_assoc]

theorem lb_zero (b : Bool) : lb b 0 = b := by
  unfold lb; rw [Nat.bodd_zero, Bool.xor_false]

theorem lb_even (b : Bool) {i : ℕ} (h : Even i) : lb b i = b := by
  obtain ⟨m, rfl⟩ := h
  unfold lb; rw [Nat.bodd_add, Bool.xor_self, Bool.xor_false]

theorem pf_add (b : Bool) (a l m : ℕ) (θ : ℝ) :
    pf b a (l + m) θ = pf b a l θ * pf (lb b l) (a + l) m θ := by
  unfold pf
  rw [Finset.prod_range_add]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rw [lb_add, add_assoc]

theorem F_le_gold (k : ℕ) : F k ≤ Real.goldenRatio ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [F]
    | 1 => simp only [F, pow_one]; norm_num; exact Real.one_lt_goldenRatio.le
    | k + 2 =>
      have a := ih k (by omega)
      have b := ih (k + 1) (by omega)
      have e : F (k + 2) = F k + F (k + 1) := by
        unfold F; rw [show k + 2 + 1 = k + 1 + 2 by ring, Nat.fib_add_two]; push_cast; rfl
      have g : Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
        rw [pow_add, Real.goldenRatio_sq]; ring
      rw [e, g]; linarith

/-- the weight with a power of the golden ratio in the place of the Fibonacci number -/
noncomputable def Gw (β : ℝ) (b : Bool) (θ : ℝ) (a : ℕ) : ℝ :=
  Real.goldenRatio ^ (2 * a) * pf b 0 a θ * DD a θ ^ (-β)

theorem Gw_pos (β : ℝ) (b : Bool) (θ : ℝ) (a : ℕ) (h : 0 < Iv θ) : 0 < Gw β b θ a :=
  mul_pos (mul_pos (pow_pos Real.goldenRatio_pos _) (A4.pf_pos _ _ _ _ h))
    (Real.rpow_pos_of_pos (O.DD_pos _ _) _)

theorem lw_pos (β : ℝ) (b : Bool) (l : ℕ) (θ : ℝ) (a : ℕ) (h : 0 < Iv θ) : 0 < lw β b l θ a :=
  mul_pos (mul_pos (pow_pos Real.goldenRatio_pos _) (A4.pf_pos _ _ _ _ h))
    (Real.rpow_pos_of_pos (div_pos (O.DD_pos _ _) (O.DD_pos _ _)) _)

theorem Gw_add (β : ℝ) (b : Bool) (θ : ℝ) (a l : ℕ) :
    Gw β b θ (a + l) = Gw β b θ a * lw β (lb b a) l θ a := by
  have d0 := O.DD_pos a θ
  have d1 := O.DD_pos (a + l) θ
  have e : DD (a + l) θ ^ (-β) = DD a θ ^ (-β) * (DD (a + l) θ / DD a θ) ^ (-β) := by
    rw [← Real.mul_rpow d0.le (div_pos d1 d0).le, mul_div_cancel₀ _ d0.ne']
  unfold Gw lw
  rw [e, pf_add, zero_add, mul_add 2 a l, pow_add]; ring

theorem Gw_succ {β K : ℝ} (hβ : 0 ≤ β)
    (hK : ∀ (b : Bool) (p : V3), p ∈ Box 3 → ff b p ≤ K) (b : Bool) (θ : ℝ) (a : ℕ)
    (h : 0 < Iv θ) (ha : pt a θ ∈ Box 3) :
    Gw β b θ (a + 1) ≤ Real.goldenRatio ^ 2 * K * Gw β b θ a := by
  have d0 := O.DD_pos a θ
  have q : DD (a + 1) θ ^ (-β) ≤ DD a θ ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos d0 (O.DD_succ a θ) (by linarith)
  have p0 := A4.pf_pos b 0 a θ h
  have f0 : 0 < ff (lb b a) (pt a θ) := A4.ff_pos _ _ (by rw [O.Gi_pt]; exact h)
  have g0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have r0 := Real.rpow_pos_of_pos d0 (-β)
  have e : pf b 0 (a + 1) θ = pf b 0 a θ * ff (lb b a) (pt a θ) := by
    unfold pf; rw [Finset.prod_range_succ, zero_add]
  unfold Gw
  rw [e]
  calc _ ≤ Real.goldenRatio ^ (2 * (a + 1)) * (pf b 0 a θ * ff (lb b a) (pt a θ)) *
        DD a θ ^ (-β) := mul_le_mul_of_nonneg_left q (by positivity)
    _ ≤ Real.goldenRatio ^ (2 * (a + 1)) * (pf b 0 a θ * K) * DD a θ ^ (-β) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hK _ _ ha) p0.le) (by positivity)) r0.le
    _ = _ := by rw [mul_add, pow_add]; ring

theorem prodL_pos {S : Type} (w : ℕ → S → ℕ → ℝ) (hw : ∀ a c l, 0 < w a c l) (a : ℕ)
    (L : List (S × ℕ)) : 0 < prodL w a L := by
  induction L generalizing a with
  | nil => exact one_pos
  | cons p L ih => exact mul_pos (hw _ _ _) (ih _)

theorem Gw_follow {β K : ℝ} (hβ : 0 ≤ β) (hK1 : 1 ≤ K)
    (hK : ∀ (b : Bool) (p : V3), p ∈ Box 3 → ff b p ≤ K) {S : Type} (st : ℕ → S) (θ : ℝ)
    (k : ℕ) (b : Bool) (hb : ∀ i ≤ k, pt i θ ∈ Box 3) (h : 0 < Iv θ) (L : List (S × ℕ)) :
    ∀ a, a ≤ k → Follows st a L (k + 1) → Gw β b θ k ≤ Gw β b θ a *
      (Real.goldenRatio ^ 2 * K) ^ L.length * prodL (fun a _ l => lw β (lb b a) l θ a) a L := by
  have g1 : 1 ≤ Real.goldenRatio ^ 2 := one_le_pow₀ Real.one_lt_goldenRatio.le
  have C1 : 1 ≤ Real.goldenRatio ^ 2 * K := one_le_mul_of_one_le_of_one_le g1 hK1
  have C0 : 0 < Real.goldenRatio ^ 2 * K := by linarith
  set C := Real.goldenRatio ^ 2 * K with hC
  induction L with
  | nil => intro a ha hf; simp only [Follows] at hf; omega
  | cons p L ih =>
    obtain ⟨c, l⟩ := p
    intro a ha hf
    have hf2 := hf.2.2
    have G0 := Gw_pos β b θ a h
    have W0 := lw_pos β (lb b a) l θ a h
    have P0 := prodL_pos (fun a (_ : S) l => lw β (lb b a) l θ a)
      (fun a _ l => lw_pos β (lb b a) l θ a h) (a + l + 1) L
    by_cases hL : a + l + 1 ≤ k
    · have i1 := ih _ hL hf2
      have i2 := Gw_succ hβ hK b θ (a + l) h (hb _ (by omega))
      rw [← hC, Gw_add β b θ a l] at i2
      simp only [prodL, List.length_cons]
      calc _ ≤ _ := i1
        _ ≤ (C * (Gw β b θ a * lw β (lb b a) l θ a)) * C ^ L.length * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right i2 (by positivity)) P0.le
        _ = _ := by rw [pow_succ]; ring
    · have hle := K1.follows_len _ _ _ _ hf2
      have ek : a + l = k := by omega
      have hn : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hn
      simp only [prodL, List.length_cons, List.length_nil, zero_add, pow_one, mul_one]
      rw [← ek, Gw_add]
      calc _ = 1 * (Gw β b θ a * lw β (lb b a) l θ a) := (one_mul _).symm
        _ ≤ C * (Gw β b θ a * lw β (lb b a) l θ a) :=
            mul_le_mul_of_nonneg_right C1 (mul_pos G0 W0).le
        _ = _ := by ring

theorem Wt_le_Gw (β : ℝ) (b : Bool) (k : ℕ) (θ : ℝ) (h : 0 < Iv θ) :
    Wt β b k θ ≤ Gw β b θ k := by
  unfold Wt Gw
  have f : F k ^ 2 ≤ Real.goldenRatio ^ (2 * k) := by
    rw [mul_comm 2 k, pow_mul]; exact pow_le_pow_left₀ (O.F_pos k).le (F_le_gold k) 2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f (A4.pf_pos _ _ _ _ h).le)
    (Real.rpow_pos_of_pos (O.DD_pos _ _) _).le

theorem iv_pos {θ : ℝ} {k : ℕ} (h : ∀ i ≤ k, pt i θ ∈ Box 3) : 0 < Iv θ := by
  have := (O.good_box3 h).1; unfold Iv; linarith

theorem pf_le {K : ℝ} (hK : ∀ (b : Bool) (p : V3), p ∈ Box 3 → ff b p ≤ K) (b : Bool)
    (a l : ℕ) (θ : ℝ) (h : ∀ i < a + l, pt i θ ∈ Box 3) (h0 : 0 < Iv θ) :
    pf b a l θ ≤ K ^ l := by
  unfold pf
  calc _ ≤ ∏ _i ∈ range l, K := Finset.prod_le_prod
        (fun i _ => (A4.ff_pos _ _ (by rw [O.Gi_pt]; exact h0)).le)
        (fun i hi => hK _ _ (h _ (by have := Finset.mem_range.mp hi; omega)))
    _ = K ^ l := by rw [Finset.prod_const, Finset.card_range]

/-- The weight of an orbit is at most the product of the weights of its loops. -/
theorem wt_follow (β : ℝ) (hβ : 0 ≤ β) (t₀ : ℕ) : ∃ A C : ℝ, 1 ≤ A ∧ 1 ≤ C ∧
    ∀ {S : Type} (st : ℕ → S) (θ : ℝ) (k : ℕ) (b : Bool) (L : List (S × ℕ)),
    (∀ i ≤ k, pt i θ ∈ Box 3) → t₀ ≤ k → Follows st t₀ L (k + 1) →
    Wt β b k θ ≤ A * C ^ L.length * prodL (fun a _ l => lw β (lb b a) l θ a) t₀ L := by
  obtain ⟨K, hK1, hK⟩ := A4.ff_bound 3
  have hK' : ∀ (b : Bool) (p : V3), p ∈ Box 3 → ff b p ≤ K := fun b p hp => (hK b p hp).2.1
  have g1 : 1 ≤ Real.goldenRatio := Real.one_lt_goldenRatio.le
  refine ⟨Real.goldenRatio ^ (2 * t₀) * K ^ t₀, Real.goldenRatio ^ 2 * K,
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ g1) (one_le_pow₀ hK1),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ g1) hK1, ?_⟩
  intro S st θ k b L hb hk hf
  have h := iv_pos hb
  have G := Gw_follow hβ hK1 hK' st θ k b hb h L t₀ hk hf
  have P0 := prodL_pos (fun a (_ : S) l => lw β (lb b a) l θ a)
      (fun a _ l => lw_pos β (lb b a) l θ a h) t₀ L
  have q1 : DD t₀ θ ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (O.DD_ge _ _) (by linarith)
  have p1 := pf_le hK' b 0 t₀ θ (fun i hi => hb i (by omega)) h
  have p0 := A4.pf_pos b 0 t₀ θ h
  have g0 : 0 < Real.goldenRatio ^ (2 * t₀) := pow_pos Real.goldenRatio_pos _
  have GA : Gw β b θ t₀ ≤ Real.goldenRatio ^ (2 * t₀) * K ^ t₀ := by
    unfold Gw
    calc _ ≤ Real.goldenRatio ^ (2 * t₀) * pf b 0 t₀ θ * 1 :=
          mul_le_mul_of_nonneg_left q1 (mul_pos g0 p0).le
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left p1 g0.le
  have C0 : 0 < (Real.goldenRatio ^ 2 * K) ^ L.length :=
    pow_pos (mul_pos (pow_pos Real.goldenRatio_pos _) (by linarith)) _
  exact (Wt_le_Gw β b k θ h).trans (G.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right GA C0.le) P0.le))

end K2
end QX
end

section
open Finset
namespace QX
namespace K2

theorem tm_cont : Continuous tm := by
  unfold tm
  fun_prop

theorem iter_cont (i : ℕ) : Continuous (tm^[i]) := tm_cont.iterate i

theorem box_ball {p : V3} (h : p ∈ Box 3) : p ∈ Metric.closedBall (0 : V3) 3 := by
  obtain ⟨h1, h2, h3, _⟩ := h
  rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
  exact max_le h1 (max_le h2 h3)

/-- a finite net for the pieces of length `l` that start in the box -/
theorem net (s : ℝ) (hs : 0 < s) (l : ℕ) : ∃ (n : ℕ) (cl : V3 → Fin n), ∀ p q : V3, p ∈ Box 3 →
    q ∈ Box 3 → cl p = cl q → ∀ i ≤ l, dist (tm^[i] p) (tm^[i] q) ≤ s := by
  classical
  have hc : Continuous fun (p : V3) (i : Fin (l + 1)) => tm^[(i : ℕ)] p :=
    continuous_pi fun i => iter_cont i
  have hK := ((isCompact_closedBall (0 : V3) 3).image hc).totallyBounded
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp hK (s / 2) (by linarith)
  have hex : ∀ p : V3, ∃ y : Option t, p ∈ Box 3 → ∃ z : t, y = some z ∧
      dist (fun i : Fin (l + 1) => tm^[(i : ℕ)] p) z.1 < s / 2 := by
    intro p
    by_cases hp : p ∈ Box 3
    · have := hcov (Set.mem_image_of_mem _ (box_ball hp))
      obtain ⟨z, hz, hd⟩ := Set.mem_iUnion₂.mp this
      exact ⟨some ⟨z, hz⟩, fun _ => ⟨⟨z, hz⟩, rfl, hd⟩⟩
    · exact ⟨none, fun h => absurd h hp⟩
  choose f hf using hex
  have : Fintype t := ht.fintype
  refine ⟨Fintype.card (Option t), fun p => Fintype.equivFin (Option t) (f p), ?_⟩
  intro p q hp hq he i hi
  have he := (Fintype.equivFin (Option t)).injective he
  obtain ⟨z, h1, h2⟩ := hf p hp
  obtain ⟨z', h3, h4⟩ := hf q hq
  rw [h1, h3] at he
  rw [← Option.some.inj he] at h4
  have a := dist_le_pi_dist (fun i : Fin (l + 1) => tm^[(i : ℕ)] p)
    (fun i : Fin (l + 1) => tm^[(i : ℕ)] q) ⟨i, Nat.lt_succ_of_le hi⟩
  have b := dist_triangle_right (fun i : Fin (l + 1) => tm^[(i : ℕ)] p)
    (fun i : Fin (l + 1) => tm^[(i : ℕ)] q) z.1
  dsimp only at a
  linarith

theorem finite_sep (s : ℝ) (hs : 0 < s) (t₀ l : ℕ) : ∃ N : ℕ, ∀ R : Finset (ℝ × ℕ),
    (∀ r ∈ R, IsPiece t₀ l r) → Sep s l R → R.card ≤ N := by
  obtain ⟨n, cl, h⟩ := net s hs l
  refine ⟨n, fun R hR hS => ?_⟩
  have hb : ∀ r ∈ R, pt r.2 r.1 ∈ Box 3 := fun r hr => (hR r hr).2.2 _ (Nat.le_add_right _ _)
  have := Finset.card_le_card_of_injOn (s := R) (t := (Finset.univ : Finset (Fin n)))
    (fun r => cl (pt r.2 r.1)) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
      intro r hr r' hr' he
      by_contra hne
      obtain ⟨i, hi, hd⟩ := hS r hr r' hr' hne
      have := h _ _ (hb r hr) (hb r' hr') he i hi
      rw [O.iter_pt, O.iter_pt] at this
      linarith)
  rwa [Finset.card_univ, Fintype.card_fin] at this

/-- A maximal separated family inside a set of pieces. -/
theorem max_sep (s : ℝ) (hs : 0 < s) (t₀ l : ℕ) (Q : ℝ × ℕ → Prop)
    (hQ : ∀ r, Q r → IsPiece t₀ l r) : ∃ R : Finset (ℝ × ℕ), (∀ r ∈ R, Q r) ∧ Sep s l R ∧
      ∀ r, Q r → ∃ r' ∈ R, ∀ i ≤ l, dist (pt (r.2 + i) r.1) (pt (r'.2 + i) r'.1) ≤ s := by
  classical
  obtain ⟨N, hN⟩ := finite_sep s hs t₀ l
  let P : ℕ → Prop := fun n => ∃ R : Finset (ℝ × ℕ), (∀ r ∈ R, Q r) ∧ Sep s l R ∧ R.card = n
  have P0 : P 0 := ⟨∅, fun r hr => absurd hr (Finset.notMem_empty r),
    fun r hr => absurd hr (Finset.notMem_empty r), Finset.card_empty⟩
  obtain ⟨R, h1, h2, h3⟩ : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le N) P0
  refine ⟨R, h1, h2, fun r hr => ?_⟩
  by_contra hc
  push Not at hc
  have hn : r ∉ R := by
    intro hr'
    obtain ⟨i, _, hi⟩ := hc r hr'
    rw [dist_self] at hi
    linarith
  have hQ' : ∀ x ∈ insert r R, Q x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hr
    · exact h1 x hx
  have hS : Sep s l (insert r R) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hx | hx <;> rcases Finset.mem_insert.mp hy with hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · rw [hx]; exact hc y hy
    · obtain ⟨i, hi, hd⟩ := hc x hx
      rw [hy]
      exact ⟨i, hi, by rwa [dist_comm]⟩
    · exact h2 x hx y hy hxy
  have hcard := Finset.card_insert_of_notMem hn
  have hle := hN _ (fun x hx => hQ x (hQ' x hx)) hS
  have := Nat.le_findGreatest (P := P) hle ⟨_, hQ', hS, rfl⟩
  omega

theorem lw_bound (β : ℝ) (hβ : 0 ≤ β) (l : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Bool) (r : ℝ × ℕ),
    IsPiece 0 l r → 0 < lw β b l r.1 r.2 ∧ lw β b l r.1 r.2 ≤ C := by
  obtain ⟨C, hC, h⟩ := A4.ff_bound 3
  have g1 : 1 ≤ Real.goldenRatio ^ (2 * l) := one_le_pow₀ Real.one_lt_goldenRatio.le
  have g2 : 1 ≤ C ^ l := one_le_pow₀ hC
  refine ⟨Real.goldenRatio ^ (2 * l) * C ^ l, one_le_mul_of_one_le_of_one_le g1 g2,
    fun b r hr => ?_⟩
  obtain ⟨_, hs, hb⟩ := hr
  have hI : 0 < Iv r.1 := by unfold Iv; linarith
  have p0 := A4.pf_pos b r.2 l r.1 hI
  have p1 : pf b r.2 l r.1 ≤ C ^ l := by
    unfold pf
    calc _ ≤ ∏ _i ∈ range l, C := Finset.prod_le_prod
          (fun i _ => (A4.ff_pos _ _ (by rw [O.Gi_pt]; exact hI)).le)
          (fun i hi => (h _ _ (hb _ (by have := Finset.mem_range.mp hi; omega))).2.1)
      _ = C ^ l := by rw [Finset.prod_const, Finset.card_range]
  have d0 := O.DD_pos r.2 r.1
  have d1 : 1 ≤ DD (r.2 + l) r.1 / DD r.2 r.1 :=
    (one_le_div d0).mpr (O.DD_mono (Nat.le_add_right _ _) _)
  have q0 : 0 < (DD (r.2 + l) r.1 / DD r.2 r.1) ^ (-β) :=
    Real.rpow_pos_of_pos (by linarith) _
  have q1 : (DD (r.2 + l) r.1 / DD r.2 r.1) ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos d1 (by linarith)
  have g0 : 0 < Real.goldenRatio ^ (2 * l) := by linarith
  unfold lw
  refine ⟨mul_pos (mul_pos g0 p0) q0, ?_⟩
  calc _ ≤ Real.goldenRatio ^ (2 * l) * pf b r.2 l r.1 * 1 :=
        mul_le_mul_of_nonneg_left q1 (mul_pos g0 p0).le
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left p1 g0.le

theorem cells (η : ℝ) (h : 0 < η) : ∃ (n : ℕ) (cl : V3 → Fin n), ∀ p q : V3, p ∈ Box 3 →
    q ∈ Box 3 → cl p = cl q → dist p q ≤ η := by
  obtain ⟨n, cl, hc⟩ := net η h 0
  exact ⟨n, cl, fun p q hp hq he => hc p q hp hq he 0 le_rfl⟩

/-- A power of `log (1/d)` loses against a power of `1/d`. -/
theorem arith (c A δ C₅ x : ℝ) (q : ℕ) (hc : 0 < c) (hA : 0 ≤ A) (hδ : 0 < δ) (h5 : 1 ≤ C₅)
    (hx : 0 ≤ x) (h : x * C₅ ≤ δ / 2) : ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d ≤ d₀ → ∀ N : ℕ,
    (N : ℝ) ≤ C₅ * Real.log (1 / d) →
    A * ((N : ℝ) + 1) ^ q * Real.exp (x * N) < c * d ^ (-δ) := by
  have C0 : 0 < C₅ := by linarith
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = δ / (2 * C₅) := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; positivity
  have bC : b * C₅ = δ / 2 := by rw [hb]; field_simp
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = c * Real.exp (-b) * b ^ q / (A + 1) := ⟨_, rfl⟩
  have A1 : 0 < A + 1 := by linarith
  have ε0 : 0 < ε := by
    rw [hε]; exact div_pos (mul_pos (mul_pos hc (Real.exp_pos _)) (pow_pos b0 _)) A1
  have ev := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero q).eventually (gt_mem_nhds ε0)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ev
  refine ⟨Real.exp (-(|T| / (b * C₅))), Real.exp_pos _, fun d d0 hd N hN => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (1 / d) := ⟨_, rfl⟩
  have hL' : Real.log d = -L := by rw [hL, one_div, Real.log_inv, neg_neg]
  have L1 : |T| / (b * C₅) ≤ L := by
    have := (Real.log_le_iff_le_exp d0).mpr hd
    linarith
  have L2 : |T| ≤ b * C₅ * L := by
    rw [div_le_iff₀ (mul_pos b0 C0)] at L1; linarith
  have L0 : 0 ≤ L := (div_nonneg (abs_nonneg _) (mul_pos b0 C0).le).trans L1
  rw [← hL] at hN
  have u0 : 0 < C₅ * L + 1 := by linarith [mul_nonneg C0.le L0]
  have k := hT (b * (C₅ * L + 1)) (by linarith [le_abs_self T])
  -- the main inequality
  have m : A * (C₅ * L + 1) ^ q < c * Real.exp (δ / 2 * L) := by
    rw [mul_pow, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), hε] at k
    have e1 : Real.exp (b * (C₅ * L + 1)) = Real.exp (δ / 2 * L) * Real.exp b := by
      rw [← Real.exp_add, ← bC]; congr 1; ring
    have e2 : Real.exp (-b) * Real.exp b = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have e3 : c * Real.exp (-b) * b ^ q / (A + 1) * Real.exp (b * (C₅ * L + 1)) =
        b ^ q * (c * Real.exp (δ / 2 * L) / (A + 1)) := by
      rw [e1]
      calc _ = b ^ q * (c * Real.exp (δ / 2 * L) / (A + 1)) * (Real.exp (-b) * Real.exp b) := by ring
        _ = _ := by rw [e2, mul_one]
    rw [e3] at k
    have k := lt_of_mul_lt_mul_left k (pow_pos b0 q).le
    rw [lt_div_iff₀ A1] at k
    linarith [pow_pos u0 q]
  have r : d ^ (-δ) = Real.exp (δ / 2 * L) * Real.exp (δ / 2 * L) := by
    rw [Real.rpow_def_of_pos d0, hL', ← Real.exp_add]; congr 1; ring
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have v1 : ((N : ℝ) + 1) ^ q ≤ (C₅ * L + 1) ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
  have v2 : Real.exp (x * N) ≤ Real.exp (δ / 2 * L) := by
    refine Real.exp_le_exp.mpr ?_
    calc x * N ≤ x * (C₅ * L) := mul_le_mul_of_nonneg_left hN hx
      _ = x * C₅ * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h L0
  calc A * ((N : ℝ) + 1) ^ q * Real.exp (x * N)
      ≤ A * (C₅ * L + 1) ^ q * Real.exp (δ / 2 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left v1 hA) v2 (Real.exp_pos _).le
          (mul_nonneg hA (pow_pos u0 q).le)
    _ < c * Real.exp (δ / 2 * L) * Real.exp (δ / 2 * L) :=
        mul_lt_mul_of_pos_right m (Real.exp_pos _)
    _ = c * d ^ (-δ) := by rw [r]; ring

end K2
end QX
end

section
open Finset
namespace QX
namespace K2

/-- points of `[0, 2π]` in the same arc of length `r` -/
theorem arc_close {r x y : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ⌊x / r⌋₊ = ⌊y / r⌋₊) :
    |x - y| < r := by
  have a1 := Nat.floor_le (div_nonneg hx hr.le)
  have a2 := Nat.lt_floor_add_one (x / r)
  have b1 := Nat.floor_le (div_nonneg hy hr.le)
  have b2 := Nat.lt_floor_add_one (y / r)
  rw [h] at a1 a2
  have e : x - y = (x / r - y / r) * r := by field_simp
  have k : |x / r - y / r| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [e, abs_mul, abs_of_pos hr]
  calc _ < 1 * r := mul_lt_mul_of_pos_right k hr
    _ = r := one_mul r

theorem arc_mem {r x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    ⌊x / r⌋₊ ∈ range (⌊2 * Real.pi / r⌋₊ + 1) :=
  Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor
    (div_le_div_of_nonneg_right hx.2 hr.le)))

theorem arc_card {r : ℝ} (hr : 0 < r) (E : Finset ℝ)
    (h : ∀ x ∈ E, x ∈ Set.Icc 0 (2 * Real.pi)) (hs : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → r ≤ |x - y|) :
    E.card ≤ ⌊2 * Real.pi / r⌋₊ + 1 := by
  rw [← Finset.card_range (⌊2 * Real.pi / r⌋₊ + 1)]
  refine Finset.card_le_card_of_injOn (fun x => ⌊x / r⌋₊) (fun x hx => ?_) (fun x hx y hy e => ?_)
  · exact Finset.mem_coe.mpr (arc_mem hr (h x (Finset.mem_coe.mp hx)))
  · have hx := Finset.mem_coe.mp hx
    have hy := Finset.mem_coe.mp hy
    by_contra hne
    exact absurd (arc_close hr (h x hx).1 (h y hy).1 e) (not_lt.mpr (hs x hx y hy hne))

theorem arc_pigeon {ρ : ℝ} (hρ : 0 < ρ) (E : Finset ℝ)
    (h : ∀ x ∈ E, x ∈ Set.Icc 0 (2 * Real.pi)) (W : Bool → ℝ → ℝ) :
    ∃ (b : Bool) (E' : Finset ℝ), E' ⊆ E ∧ (∀ x ∈ E', ∀ y ∈ E', |x - y| ≤ ρ) ∧
      ∑ x ∈ E, (W true x + W false x) ≤
        ((⌊2 * Real.pi / ρ⌋₊ + 1 : ℕ) : ℝ) * 2 * ∑ x ∈ E', W b x := by
  classical
  set M := ⌊2 * Real.pi / ρ⌋₊ + 1 with hM
  have one : ∀ b : Bool, ∃ j ∈ range M,
      ∑ x ∈ E, W b x ≤ (M : ℝ) * ∑ x ∈ E.filter (fun x => ⌊x / ρ⌋₊ = j), W b x := by
    intro b
    obtain ⟨j, hj, hm⟩ := Finset.exists_max_image (range M)
      (fun j => ∑ x ∈ E.filter (fun x => ⌊x / ρ⌋₊ = j), W b x)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    refine ⟨j, hj, ?_⟩
    rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => arc_mem hρ (h x hx)) (W b)]
    have := Finset.sum_le_card_nsmul (range M) _ _ hm
    rwa [Finset.card_range, nsmul_eq_mul] at this
  have cl : ∀ j, ∀ x ∈ E.filter (fun x => ⌊x / ρ⌋₊ = j), ∀ y ∈ E.filter (fun x => ⌊x / ρ⌋₊ = j),
      |x - y| ≤ ρ := by
    intro j x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact (arc_close hρ (h x hx.1).1 (h y hy.1).1 (hx.2.trans hy.2.symm)).le
  obtain ⟨j1, -, h1⟩ := one true
  obtain ⟨j2, -, h2⟩ := one false
  rw [Finset.sum_add_distrib]
  rcases le_total (∑ x ∈ E.filter (fun x => ⌊x / ρ⌋₊ = j1), W true x)
    (∑ x ∈ E.filter (fun x => ⌊x / ρ⌋₊ = j2), W false x) with h3 | h3
  · refine ⟨false, _, Finset.filter_subset _ _, cl j2, ?_⟩
    have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) M)
    linarith
  · refine ⟨true, _, Finset.filter_subset _ _, cl j1, ?_⟩
    have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) M)
    linarith

/-- the level is at most logarithmic -/
theorem level_log {d θ : ℝ} {k : ℕ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) (h : d * DD k θ ≤ 1) :
    (k : ℝ) ≤ 5 * Real.log (1 / d) := by
  have p := O.DD_pow 0 k θ
  rw [O.DD_zero, one_mul, zero_add] at p
  have s0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have D : DD k θ ≤ 1 / d := by rw [le_div_iff₀ hd, mul_comm]; exact h
  have q : Real.sqrt 2 ^ k ≤ Real.sqrt 2 * (1 / d) := p.trans (mul_le_mul_of_nonneg_left D s0.le)
  have i0 : 0 < 1 / d := one_div_pos.mpr hd
  have l := Real.log_le_log (pow_pos s0 k) q
  rw [Real.log_pow, Real.log_mul s0.ne' i0.ne', Real.log_sqrt two_pos.le] at l
  have l2 : Real.log 2 ≤ Real.log (1 / d) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hd]; linarith)
  have n := Real.log_two_gt_d9
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left n.le k0]

/-- the term of a point of a large level, by the two weights -/
theorem long_term {C₂ : ℝ} (hC : 0 ≤ C₂) {β d θ : ℝ} {k : ℕ} (hβ : 0 ≤ β) (hd : 0 < d)
    (h : d * DD k θ ≤ 1) (hT : TQ k θ ≤ C₂ * DD k θ * (pf true 0 k θ + pf false 0 k θ))
    (i0 : 0 < Iv θ) :
    F k ^ 2 * TQ k θ / DD k θ ≤ C₂ * d ^ (-β) * (Wt β true k θ + Wt β false k θ) := by
  have D0 := O.DD_pos k θ
  have p1 := A4.pf_pos true 0 k θ i0
  have p2 := A4.pf_pos false 0 k θ i0
  have r0 := Real.rpow_pos_of_pos D0 (-β)
  have F0 : 0 ≤ F k ^ 2 := sq_nonneg _
  have key : 1 ≤ d ^ (-β) * DD k θ ^ (-β) := by
    rw [← Real.mul_rpow hd.le D0.le]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos hd D0) h (by linarith)
  have a : F k ^ 2 * TQ k θ / DD k θ ≤ C₂ * (F k ^ 2 * (pf true 0 k θ + pf false 0 k θ)) := by
    rw [div_le_iff₀ D0]
    calc _ ≤ F k ^ 2 * (C₂ * DD k θ * (pf true 0 k θ + pf false 0 k θ)) :=
          mul_le_mul_of_nonneg_left hT F0
      _ = _ := by ring
  have n : 0 ≤ C₂ * (F k ^ 2 * (pf true 0 k θ + pf false 0 k θ)) :=
    mul_nonneg hC (mul_nonneg F0 (add_pos p1 p2).le)
  calc _ ≤ _ := a
    _ = C₂ * (F k ^ 2 * (pf true 0 k θ + pf false 0 k θ)) * 1 := (mul_one _).symm
    _ ≤ C₂ * (F k ^ 2 * (pf true 0 k θ + pf false 0 k θ)) * (d ^ (-β) * DD k θ ^ (-β)) :=
        mul_le_mul_of_nonneg_left key n
    _ = _ := by unfold Wt; ring

/-- the term of a point of a small level is bounded -/
theorem short_term {C₂ K : ℝ} (hC : 0 ≤ C₂) (hK1 : 1 ≤ K)
    (hK : ∀ (b : Bool) (p : V3), p ∈ Box 3 → ff b p ≤ K) {θ : ℝ} {k t₀ : ℕ} (hk : k ≤ t₀)
    (hT : TQ k θ ≤ C₂ * DD k θ * (pf true 0 k θ + pf false 0 k θ))
    (hb : ∀ i ≤ k, pt i θ ∈ Box 3) :
    F k ^ 2 * TQ k θ / DD k θ ≤ C₂ * (Real.goldenRatio ^ (2 * t₀) * (2 * K ^ t₀)) := by
  have i0 := iv_pos hb
  have D0 := O.DD_pos k θ
  have g1 : 1 ≤ Real.goldenRatio := Real.one_lt_goldenRatio.le
  have f : F k ^ 2 ≤ Real.goldenRatio ^ (2 * t₀) := by
    calc _ ≤ (Real.goldenRatio ^ k) ^ 2 := pow_le_pow_left₀ (O.F_pos k).le (F_le_gold k) 2
      _ = Real.goldenRatio ^ (k * 2) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ g1 (by omega)
  have p : ∀ b, pf b 0 k θ ≤ K ^ t₀ := fun b =>
    (pf_le hK b 0 k θ (fun i hi => hb i (by omega)) i0).trans (pow_le_pow_right₀ hK1 hk)
  have p1 := A4.pf_pos true 0 k θ i0
  have p2 := A4.pf_pos false 0 k θ i0
  rw [div_le_iff₀ D0]
  calc _ ≤ F k ^ 2 * (C₂ * DD k θ * (pf true 0 k θ + pf false 0 k θ)) :=
        mul_le_mul_of_nonneg_left hT (sq_nonneg _)
    _ = C₂ * DD k θ * (F k ^ 2 * (pf true 0 k θ + pf false 0 k θ)) := by ring
    _ ≤ C₂ * DD k θ * (Real.goldenRatio ^ (2 * t₀) * (2 * K ^ t₀)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC D0.le)
        exact mul_le_mul f (by linarith [p true, p false]) (add_pos p1 p2).le
          (pow_pos Real.goldenRatio_pos _).le
    _ = _ := by ring

theorem DD_le_pow {R C : ℝ} (hC : 1 ≤ C) (h : ∀ (θ : ℝ) (k : ℕ), GoodR R θ k →
    DD (k + 1) θ ≤ C * DD k θ) (θ : ℝ) (k l : ℕ) (g : GoodR R θ (k + l)) :
    DD (k + l) θ ≤ C ^ l * DD k θ := by
  induction l with
  | zero => rw [pow_zero, one_mul, add_zero]
  | succ l ih =>
    have g' : GoodR R θ (k + l) := O.good_mono le_rfl (by omega) g
    calc DD (k + (l + 1)) θ ≤ C * DD (k + l) θ := h θ (k + l) g'
      _ ≤ C * (C ^ l * DD k θ) := mul_le_mul_of_nonneg_left (ih g') (by linarith)
      _ = _ := by rw [pow_succ]; ring

/-- the last step of the count of `rich` -/
theorem rich_final {C₁ C₂ M K₁ β β' d B S S' : ℝ} (h1 : 0 < C₁) (h2 : 0 < C₂) (hM : 0 < M)
    (hd : 0 < d) (hB : d ^ (-β') ≤ B) (hK : 2 * K₁ ≤ d ^ (-β'))
    (hS : B ≤ K₁ + C₁ * (C₂ * d ^ (-β) * S)) (hS' : S ≤ M * 2 * S') :
    1 / (4 * C₁ * C₂ * M) * d ^ (-(β' - β)) ≤ S' := by
  have p := Real.rpow_pos_of_pos hd (-β)
  have e : d ^ (-β') = d ^ (-β) * d ^ (-(β' - β)) := by
    rw [← Real.rpow_add hd]; congr 1; ring
  have a : d ^ (-β') ≤ 2 * (C₁ * (C₂ * d ^ (-β) * S)) := by linarith
  have b : C₁ * (C₂ * d ^ (-β) * S) ≤ C₁ * (C₂ * d ^ (-β) * (M * 2 * S')) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS' (mul_pos h2 p).le) h1.le
  have c : d ^ (-β) * d ^ (-(β' - β)) ≤ d ^ (-β) * (4 * C₁ * C₂ * M * S') := by
    rw [← e]; calc _ ≤ _ := a
      _ ≤ 2 * (C₁ * (C₂ * d ^ (-β) * (M * 2 * S'))) := by linarith
      _ = _ := by ring
  have c' := le_of_mul_le_mul_left c p
  have q : 0 < 4 * C₁ * C₂ * M := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ q]
  linarith

/-- A good scale gives a separated set of long orbits with large weight; from
`V1.discretize`, `A5.TQ_prod`. -/
theorem rich : ∃ e₃ C₅ : ℝ, 0 < e₃ ∧ 1 ≤ C₅ ∧ ∀ β β' : ℝ, 0 ≤ β → β < β' → ∀ (t₀ : ℕ) (ρ : ℝ),
    0 < ρ → ∃ c d₀ : ℝ, 0 < c ∧ 0 < d₀ ∧ d₀ ≤ 1 / 2 ∧ ∀ d : ℝ, 0 < d → d ≤ d₀ →
    d ^ (-β') ≤ BB d → ∃ (E : Finset ℝ) (kk : ℝ → ℕ) (b : Bool),
    (∀ θ ∈ E, 25 / 169 ≤ Real.sin θ ^ 2 ∧ t₀ ≤ kk θ ∧ (kk θ : ℝ) ≤ C₅ * Real.log (1 / d) ∧
      ∀ i ≤ kk θ, pt i θ ∈ Box 3) ∧
    (∀ θ ∈ E, ∀ θ' ∈ E, θ ≠ θ' → |θ - θ'| ≤ ρ ∧ e₃ < |θ - θ'| * DD (kk θ) θ) ∧
    c * d ^ (-(β' - β)) ≤ ∑ θ ∈ E, Wt β b (kk θ) θ := by
  classical
  obtain ⟨e₀, e₃, C₁, d₁, -, e1, he₃, hC₁, hd₁, Di⟩ := V1.discretize
  obtain ⟨C₂, hC₂, P⟩ := A5.TQ_prod 3
  obtain ⟨K, hK1, hK⟩ := A4.ff_bound 3
  obtain ⟨Cs, hCs, St⟩ := A5.D_step 3
  have hK' : ∀ (b : Bool) (p : V3), p ∈ Box 3 → ff b p ≤ K := fun b p hp => (hK b p hp).2.1
  refine ⟨e₃, 5, he₃, by norm_num, fun β β' hβ hb t₀ ρ hρ => ?_⟩
  have β0 : 0 < β' := by linarith
  have c1 : 0 < C₁ := by linarith
  have c2 : 0 < C₂ := by linarith
  have cs : 0 < Cs := by linarith
  have k0 : 0 < K := by linarith
  set r := e₃ / Cs ^ t₀ with hr
  have r0 : 0 < r := div_pos he₃ (pow_pos cs _)
  set S₀ := C₂ * (Real.goldenRatio ^ (2 * t₀) * (2 * K ^ t₀)) with hS₀
  have S0 : 0 ≤ S₀ := mul_nonneg c2.le (mul_nonneg (pow_pos Real.goldenRatio_pos _).le
    (mul_nonneg two_pos.le (pow_pos k0 _).le))
  set M₀ : ℝ := ((⌊2 * Real.pi / r⌋₊ + 1 : ℕ) : ℝ) with hM₀
  have M0 : 0 ≤ M₀ := Nat.cast_nonneg _
  set K₁ := C₁ + C₁ * (M₀ * S₀) with hK₁
  have K0 : 0 < 2 * K₁ := by
    have := mul_nonneg c1.le (mul_nonneg M0 S0); linarith
  set M : ℝ := ((⌊2 * Real.pi / ρ⌋₊ + 1 : ℕ) : ℝ) with hM
  have Mp : 0 < M := Nat.cast_pos.mpr (Nat.succ_pos _)
  have x0 : 0 < (2 * K₁) ^ (-(1 / β')) := Real.rpow_pos_of_pos K0 _
  refine ⟨1 / (4 * C₁ * C₂ * M), min (1 / 2) (min d₁ ((2 * K₁) ^ (-(1 / β')))),
    by positivity, lt_min (by norm_num) (lt_min hd₁ x0), min_le_left _ _,
    fun d d0 dl hB => ?_⟩
  have dl1 : d ≤ 1 / 2 := dl.trans (min_le_left _ _)
  have dl2 : d ≤ d₁ := (dl.trans (min_le_right _ _)).trans (min_le_left _ _)
  have dl3 : d ≤ (2 * K₁) ^ (-(1 / β')) := (dl.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hK2 : 2 * K₁ ≤ d ^ (-β') := by
    have := Real.rpow_le_rpow_of_nonpos d0 dl3 (show -β' ≤ 0 by linarith)
    rwa [← Real.rpow_mul K0.le, show -(1 / β') * -β' = 1 by field_simp, Real.rpow_one] at this
  obtain ⟨E, kk, h1, h2, h3⟩ := Di d d0 dl2
  have box : ∀ θ ∈ E, ∀ i ≤ kk θ, pt i θ ∈ Box 3 := fun θ hθ => (h1 θ hθ).2.2.1
  have dD : ∀ θ ∈ E, d * DD (kk θ) θ ≤ 1 := fun θ hθ => (h1 θ hθ).2.2.2.1.trans e1
  have tq := fun θ (hθ : θ ∈ E) => (P θ (kk θ) (O.good_of_box (box θ hθ))).1
  set Es := E.filter (fun θ => kk θ < t₀) with hEs
  set El := E.filter (fun θ => ¬ kk θ < t₀) with hEl
  have ms : ∀ θ ∈ Es, θ ∈ E ∧ kk θ < t₀ := fun θ hθ => Finset.mem_filter.mp hθ
  have ml : ∀ θ ∈ El, θ ∈ E ∧ ¬ kk θ < t₀ := fun θ hθ => Finset.mem_filter.mp hθ
  have card : (Es.card : ℝ) ≤ M₀ := by
    refine Nat.cast_le.mpr (arc_card r0 Es (fun θ hθ => (h1 θ (ms θ hθ).1).1) ?_)
    intro x hx y hy hxy
    have a := h2 x (ms x hx).1 y (ms y hy).1 hxy
    have b := DD_le_pow hCs (fun θ k g => (St θ k g).1) x 0 (kk x)
      (by rw [zero_add]; exact O.good_of_box (box x (ms x hx).1))
    rw [zero_add, O.DD_zero, mul_one] at b
    have b' := b.trans (pow_le_pow_right₀ hCs (ms x hx).2.le)
    rw [hr, div_le_iff₀ (pow_pos cs _)]
    exact a.le.trans (mul_le_mul_of_nonneg_left b' (abs_nonneg _))
  have sh : ∑ θ ∈ Es, F (kk θ) ^ 2 * TQ (kk θ) θ / DD (kk θ) θ ≤ M₀ * S₀ := by
    have := Finset.sum_le_card_nsmul Es _ S₀ fun θ hθ =>
      short_term c2.le hK1 hK' (ms θ hθ).2.le (tq θ (ms θ hθ).1) (box θ (ms θ hθ).1)
    rw [nsmul_eq_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right card S0)
  have lo : ∑ θ ∈ El, F (kk θ) ^ 2 * TQ (kk θ) θ / DD (kk θ) θ ≤
      C₂ * d ^ (-β) * ∑ θ ∈ El, (Wt β true (kk θ) θ + Wt β false (kk θ) θ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun θ hθ => long_term c2.le hβ d0 (dD θ (ml θ hθ).1)
      (tq θ (ml θ hθ).1) (iv_pos (box θ (ml θ hθ).1))
  have tot : BB d ≤ K₁ + C₁ * (C₂ * d ^ (-β) *
      ∑ θ ∈ El, (Wt β true (kk θ) θ + Wt β false (kk θ) θ)) := by
    refine h3.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not E (fun θ => kk θ < t₀), hK₁]
    have := mul_le_mul_of_nonneg_left (add_le_add sh lo) c1.le
    rw [mul_add C₁ (M₀ * S₀)] at this
    linarith
  obtain ⟨b, E', hE', hcl, hsum⟩ := arc_pigeon hρ El (fun θ hθ => (h1 θ (ml θ hθ).1).1)
    (fun b θ => Wt β b (kk θ) θ)
  refine ⟨E', kk, b, fun θ hθ => ?_, fun θ hθ θ' hθ' hne => ⟨hcl θ hθ θ' hθ',
    h2 θ (ml θ (hE' hθ)).1 θ' (ml θ' (hE' hθ')).1 hne⟩,
    rich_final c1 c2 Mp d0 hB hK2 tot hsum⟩
  have hm := ml θ (hE' hθ)
  exact ⟨(h1 θ hm.1).2.1, not_lt.mp hm.2, level_log d0 dl1 (dD θ hm.1), box θ hm.1⟩

end K2
end QX
end

section
open Finset
namespace QX
namespace K2

theorem forall_rep {S ρ : Type} (st : ℕ → S) (T : S → ℕ → Finset ρ) (r : ℕ → S → ℕ → ρ)
    (a₀ e : ℕ) (h : ∀ a c l, a₀ ≤ a → a + l < e → st a = c → st (a + l) = c → r a c l ∈ T c l)
    (L : List (S × ℕ)) : ∀ a, a₀ ≤ a → Follows st a L e →
    List.Forall₂ (fun p r => r ∈ T p.1 p.2) L (repL r a L) := by
  induction L with
  | nil => exact fun a _ _ => List.Forall₂.nil
  | cons p L ih =>
    obtain ⟨c, l⟩ := p
    intro a ha hf
    have := K1.follows_len _ _ _ _ hf.2.2
    exact List.Forall₂.cons (h a c l ha (by omega) hf.1 hf.2.1) (ih _ (by omega) hf.2.2)

theorem prod_rep {S ρ : Type} (st : ℕ → S) (w : S → ℕ → ρ → ℝ) (hw : ∀ c l r, 0 ≤ w c l r)
    (v : ℕ → S → ℕ → ℝ) (hv : ∀ a c l, 0 ≤ v a c l) (r : ℕ → S → ℕ → ρ) (a₀ e : ℕ)
    (h : ∀ a c l, a₀ ≤ a → a + l < e → st a = c → st (a + l) = c → v a c l ≤ w c l (r a c l))
    (L : List (S × ℕ)) : ∀ a, a₀ ≤ a → Follows st a L e → 0 ≤ prodL v a L ∧
    prodL v a L ≤ (List.zipWith (fun p r => w p.1 p.2 r) L (repL r a L)).prod := by
  induction L with
  | nil => intro a _ _; simp only [prodL, repL, List.zipWith_nil_left, List.prod_nil]
           exact ⟨zero_le_one, le_rfl⟩
  | cons p L ih =>
    obtain ⟨c, l⟩ := p
    intro a ha hf
    have := K1.follows_len _ _ _ _ hf.2.2
    obtain ⟨i1, i2⟩ := ih _ (show a₀ ≤ a + l + 1 by omega) hf.2.2
    simp only [prodL, repL, List.zipWith_cons_cons, List.prod_cons]
    exact ⟨mul_nonneg (hv _ _ _) i1,
      mul_le_mul (h a c l ha (by omega) hf.1 hf.2.1) i2 i1 (hw _ _ _)⟩

theorem same_rep {S ρ : Type} (st st' : ℕ → S) (r r' : ℕ → S → ℕ → ρ) (a₀ e : ℕ) (P : ℕ → Prop)
    (h : ∀ a c l, a₀ ≤ a → a + l < e → st a = c → st (a + l) = c → st' a = c → st' (a + l) = c →
      r a c l = r' a c l → ∀ i ≤ l, P (a + i))
    (L : List (S × ℕ)) : ∀ a, a₀ ≤ a → Follows st a L e → Follows st' a L e →
    repL r a L = repL r' a L → ∀ i, a ≤ i → i < e → P i := by
  induction L with
  | nil => intro a _ hf _ _ i h1 h2; simp only [Follows] at hf; omega
  | cons p L ih =>
    obtain ⟨c, l⟩ := p
    intro a ha hf hf' hr i h1 h2
    have := K1.follows_len _ _ _ _ hf.2.2
    simp only [repL, List.cons.injEq] at hr
    by_cases hi : i ≤ a + l
    · have := h a c l ha (by omega) hf.1 hf.2.1 hf'.1 hf'.2.1 hr.1 (i - a) (by omega)
      rwa [show a + (i - a) = i by omega] at this
    · exact ih _ (by omega) hf.2.2 hf'.2.2 hr.2 i (by omega) h2

theorem even_of_lb {b : Bool} {a l : ℕ} (h : lb b (a + l) = lb b a) : Even l := by
  unfold lb at h
  rw [Nat.bodd_add] at h
  rw [Nat.even_iff, Nat.mod_two_of_bodd]
  revert h
  cases b <;> cases a.bodd <;> cases l.bodd <;> decide

theorem lw_nonneg (β : ℝ) (b : Bool) (l : ℕ) (θ : ℝ) (a : ℕ) : 0 ≤ lw β b l θ a :=
  mul_nonneg (mul_nonneg (pow_pos Real.goldenRatio_pos _).le
    (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
    (Real.rpow_nonneg (div_nonneg (O.DD_pos _ _).le (O.DD_pos _ _).le) _)

/-- the loops of length `l` at the cell `c` -/
def LoopAt {n : ℕ} (cl : V3 → Fin n) (t₀ : ℕ) (c : Fin n) (l : ℕ) (r : ℝ × ℕ) : Prop :=
  IsPiece t₀ l r ∧ cl (pt r.2 r.1) = c ∧ cl (pt (r.2 + l) r.1) = c

/-- separated families of representatives, for loops of even length -/
theorem family (s : ℝ) (hs : 0 < s) (t₀ : ℕ) {n : ℕ} (cl : V3 → Fin n) :
    ∃ (T : Fin n → ℕ → Finset (ℝ × ℕ)) (g : Fin n → ℕ → ℝ × ℕ → ℝ × ℕ),
      (∀ c l, ∀ r ∈ T c l, Even l ∧ LoopAt cl t₀ c l r) ∧ (∀ c l, Sep s l (T c l)) ∧
      ∀ c l r, Even l → LoopAt cl t₀ c l r → g c l r ∈ T c l ∧
        ∀ i ≤ l, dist (pt (r.2 + i) r.1) (pt ((g c l r).2 + i) (g c l r).1) ≤ s := by
  classical
  have m : ∀ (c : Fin n) (l : ℕ), ∃ R : Finset (ℝ × ℕ), (∀ r ∈ R, Even l ∧ LoopAt cl t₀ c l r) ∧
      Sep s l R ∧ ∀ r, (Even l ∧ LoopAt cl t₀ c l r) →
        ∃ r' ∈ R, ∀ i ≤ l, dist (pt (r.2 + i) r.1) (pt (r'.2 + i) r'.1) ≤ s :=
    fun c l => max_sep s hs t₀ l (fun r => Even l ∧ LoopAt cl t₀ c l r) fun r hr => hr.2.1
  choose T h1 h2 h3 using m
  have k : ∀ (c : Fin n) (l : ℕ) (r : ℝ × ℕ), ∃ r' : ℝ × ℕ, (Even l ∧ LoopAt cl t₀ c l r) →
      r' ∈ T c l ∧ ∀ i ≤ l, dist (pt (r.2 + i) r.1) (pt (r'.2 + i) r'.1) ≤ s := by
    intro c l r
    by_cases h : Even l ∧ LoopAt cl t₀ c l r
    · obtain ⟨r', a, b⟩ := h3 c l r h
      exact ⟨r', fun _ => ⟨a, b⟩⟩
    · exact ⟨r, fun h' => absurd h' h⟩
  choose g hg using k
  exact ⟨T, g, h1, h2, fun c l r e h => hg c l r ⟨e, h⟩⟩

/-- all families are small, also those of short loops -/
theorem all_small {β κ s : ℝ} (hβ : 0 ≤ β) (hκ : 0 < κ) (hs : 0 < s) (t₀ : ℕ) {n : ℕ}
    (cl : V3 → Fin n) (j₀ : ℕ) (B₀ : ℝ) (hB : 0 ≤ B₀)
    (H : ∀ (c : Fin n) (b : Bool) (l : ℕ) (R : Finset (ℝ × ℕ)), j₀ ≤ l → Even l →
      (∀ r ∈ R, LoopAt cl t₀ c l r) → Sep s l R →
      ∑ r ∈ R, lw β b l r.1 r.2 ≤ B₀ * Real.exp (4 * (1 + β) * κ * l)) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ (c : Fin n) (b : Bool) (l : ℕ) (R : Finset (ℝ × ℕ)), Even l →
      (∀ r ∈ R, LoopAt cl t₀ c l r) → Sep s l R →
      ∑ r ∈ R, lw β b l r.1 r.2 ≤ B₁ * Real.exp (4 * (1 + β) * κ * l) := by
  choose Nf hN using fun l => finite_sep s hs t₀ l
  choose Cl hC1 hC using fun l => lw_bound β hβ l
  have t0 : ∀ l, 0 ≤ (Nf l : ℝ) * Cl l := fun l =>
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hC1 l))
  have s0 : 0 ≤ ∑ l ∈ range j₀, (Nf l : ℝ) * Cl l := Finset.sum_nonneg fun l _ => t0 l
  refine ⟨B₀ + ∑ l ∈ range j₀, (Nf l : ℝ) * Cl l, add_nonneg hB s0, fun c b l R he hR hS => ?_⟩
  have ex : 1 ≤ Real.exp (4 * (1 + β) * κ * l) := Real.one_le_exp (by positivity)
  by_cases hl : j₀ ≤ l
  · refine (H c b l R hl he hR hS).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    linarith
  · have a : ∑ r ∈ R, lw β b l r.1 r.2 ≤ (Nf l : ℝ) * Cl l := by
      have := Finset.sum_le_card_nsmul R (fun r => lw β b l r.1 r.2) (Cl l) fun r hr =>
        (hC l b r ⟨Nat.zero_le _, (hR r hr).1.2⟩).2
      rw [nsmul_eq_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hN l R (fun r hr => (hR r hr).1) hS)) (zero_le_one.trans (hC1 l)))
    have b' : (Nf l : ℝ) * Cl l ≤ ∑ l ∈ range j₀, (Nf l : ℝ) * Cl l :=
      Finset.single_le_sum (f := fun l => (Nf l : ℝ) * Cl l) (fun l _ => t0 l)
        (Finset.mem_range.mpr (not_le.mp hl))
    calc _ ≤ (B₀ + ∑ l ∈ range j₀, (Nf l : ℝ) * Cl l) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left ex (add_nonneg hB s0)

/-- the families with the factor from the comparison of close pieces -/
theorem fam_sum {β κ s Cw B₁ : ℝ} (hCw : 0 ≤ Cw) (hB : 0 ≤ B₁) {t₀ n : ℕ} {cl : V3 → Fin n}
    {T : Fin n → ℕ → Finset (ℝ × ℕ)} (h1 : ∀ c l, ∀ r ∈ T c l, Even l ∧ LoopAt cl t₀ c l r)
    (h2 : ∀ c l, Sep s l (T c l))
    (H : ∀ (c : Fin n) (b : Bool) (l : ℕ) (R : Finset (ℝ × ℕ)), Even l →
      (∀ r ∈ R, LoopAt cl t₀ c l r) → Sep s l R →
      ∑ r ∈ R, lw β b l r.1 r.2 ≤ B₁ * Real.exp (4 * (1 + β) * κ * l))
    (c : Fin n) (b : Bool) (l : ℕ) :
    ∑ r ∈ T c l, Cw * Real.exp ((1 + β) * κ * l) * lw β b l r.1 r.2 ≤
      (1 + Cw * B₁) * Real.exp (5 * (1 + β) * κ) ^ l := by
  have x0 : 0 < Real.exp (5 * (1 + β) * κ) ^ l := pow_pos (Real.exp_pos _) _
  by_cases he : Even l
  · rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (H c b l (T c l) he (fun r hr => (h1 c l r hr).2) (h2 c l))
      (mul_nonneg hCw (Real.exp_pos ((1 + β) * κ * l)).le)
    have e : Real.exp ((1 + β) * κ * l) * Real.exp (4 * (1 + β) * κ * l) =
        Real.exp (5 * (1 + β) * κ) ^ l := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
    calc _ ≤ _ := this
      _ = Cw * B₁ * (Real.exp ((1 + β) * κ * l) * Real.exp (4 * (1 + β) * κ * l)) := by ring
      _ = Cw * B₁ * Real.exp (5 * (1 + β) * κ) ^ l := by rw [e]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) x0.le
  · have : T c l = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => he (h1 c l r hr).1
    rw [this, Finset.sum_empty]
    exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg hCw hB)) x0.le

theorem code_const {A C B x : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B) (hx : 0 ≤ x) (m N : ℕ) :
    A * C ^ m * ((m * (N + 1) + 1 : ℕ) : ℝ) ^ m * B ^ m * x ^ N ≤
      A * C ^ m * ((m : ℝ) + 1) ^ m * B ^ m * ((N : ℝ) + 1) ^ m * x ^ N := by
  have h : ((m * (N + 1) + 1 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) * ((N : ℝ) + 1) := by
    push_cast
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have h' := pow_le_pow_left₀ (Nat.cast_nonneg _) h m
  rw [mul_pow] at h'
  have p : 0 ≤ A * C ^ m := mul_nonneg hA (pow_nonneg hC _)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx _)
  calc _ ≤ A * C ^ m * (((m : ℝ) + 1) ^ m * ((N : ℝ) + 1) ^ m) * B ^ m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' p) (pow_nonneg hB _)
    _ = _ := by ring

/-- the state at time `i` -/
noncomputable def sta {n : ℕ} (cl : V3 → Fin n) (b : Bool) (θ : ℝ) (i : ℕ) : Fin n × Bool :=
  (cl (pt i θ), lb b i)

/-- a return of the state gives a loop of even length -/
theorem sta_loop {n : ℕ} {cl : V3 → Fin n} {b : Bool} {θ : ℝ} {k t₀ a l : ℕ} {c : Fin n × Bool}
    (hs : 25 / 169 ≤ Real.sin θ ^ 2) (hb : ∀ i ≤ k, pt i θ ∈ Box 3) (ha : t₀ ≤ a)
    (hl : a + l < k + 1) (h1 : sta cl b θ a = c) (h2 : sta cl b θ (a + l) = c) :
    Even l ∧ LoopAt cl t₀ c.1 l (θ, a) ∧ lb b a = c.2 := by
  refine ⟨even_of_lb (congrArg Prod.snd (h2.trans h1.symm)),
    ⟨⟨ha, hs, fun i hi => hb i ?_⟩, congrArg Prod.fst h1, congrArg Prod.fst h2⟩,
    congrArg Prod.snd h1⟩
  have : i ≤ a + l := hi
  omega

/-- the representatives of the loops of an orbit -/
noncomputable def reps {n : ℕ} (g : Fin n → ℕ → ℝ × ℕ → ℝ × ℕ) (θ : ℝ) (t₀ : ℕ)
    (L : List ((Fin n × Bool) × ℕ)) : List (ℝ × ℕ) :=
  repL (fun a (c : Fin n × Bool) l => g c.1 l (θ, a)) t₀ L

/-- the weight of a representative with the factor from the comparison of close pieces -/
noncomputable def repW {n : ℕ} (β κ Cw : ℝ) (c : Fin n × Bool) (l : ℕ) (r : ℝ × ℕ) : ℝ :=
  Cw * Real.exp ((1 + β) * κ * l) * lw β c.2 l r.1 r.2

theorem repW_nonneg {n : ℕ} {β κ Cw : ℝ} (hC : 0 ≤ Cw) (c : Fin n × Bool) (l : ℕ) (r : ℝ × ℕ) :
    0 ≤ repW β κ Cw c l r :=
  mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (lw_nonneg _ _ _ _ _)

/-- what is asked of the choice of representatives -/
def Chosen {n : ℕ} (s : ℝ) (t₀ : ℕ) (cl : V3 → Fin n) (T : Fin n → ℕ → Finset (ℝ × ℕ))
    (g : Fin n → ℕ → ℝ × ℕ → ℝ × ℕ) : Prop :=
  ∀ c l r, Even l → LoopAt cl t₀ c l r → g c l r ∈ T c l ∧
    ∀ i ≤ l, dist (pt (r.2 + i) r.1) (pt ((g c l r).2 + i) (g c l r).1) ≤ s

theorem reps_mem {n : ℕ} {s : ℝ} {t₀ : ℕ} {cl : V3 → Fin n} {T : Fin n → ℕ → Finset (ℝ × ℕ)}
    {g : Fin n → ℕ → ℝ × ℕ → ℝ × ℕ} (T3 : Chosen s t₀ cl T g) {b : Bool} {θ : ℝ} {k : ℕ}
    (hs : 25 / 169 ≤ Real.sin θ ^ 2) (hb : ∀ i ≤ k, pt i θ ∈ Box 3)
    {L : List ((Fin n × Bool) × ℕ)} (hL : Follows (sta cl b θ) t₀ L (k + 1)) :
    List.Forall₂ (fun p r => r ∈ T p.1.1 p.2) L (reps g θ t₀ L) :=
  forall_rep (sta cl b θ) (fun c l => T c.1 l) (fun a c l => g c.1 l (θ, a)) t₀ (k + 1)
    (fun a c l h1 h2 h3 h4 => by
      obtain ⟨q1, q2, -⟩ := sta_loop hs hb h1 h2 h3 h4
      exact (T3 c.1 l (θ, a) q1 q2).1) L t₀ le_rfl hL

theorem reps_weight {n : ℕ} {β κ s e Cw : ℝ} {t₀ : ℕ} {cl : V3 → Fin n} (ht : 1 ≤ t₀)
    (hC : 0 ≤ Cw) (se : s ≤ e)
    (Cmp : ∀ (b : Bool) (θ θ' : ℝ) (t t' j : ℕ), 1 ≤ t → 1 ≤ t' → Good θ (t + j) →
      Good θ' (t' + j) → (∀ i ≤ j, dist (pt (t + i) θ) (pt (t' + i) θ') ≤ e) →
      lw β b j θ t ≤ Cw * Real.exp ((1 + β) * κ * j) * lw β b j θ' t')
    {T : Fin n → ℕ → Finset (ℝ × ℕ)} (T1 : ∀ c l, ∀ r ∈ T c l, Even l ∧ LoopAt cl t₀ c l r)
    {g : Fin n → ℕ → ℝ × ℕ → ℝ × ℕ} (T3 : Chosen s t₀ cl T g) {b : Bool} {θ : ℝ} {k : ℕ}
    (hs : 25 / 169 ≤ Real.sin θ ^ 2) (hb : ∀ i ≤ k, pt i θ ∈ Box 3)
    {L : List ((Fin n × Bool) × ℕ)} (hL : Follows (sta cl b θ) t₀ L (k + 1)) :
    0 ≤ prodL (fun a _ l => lw β (lb b a) l θ a) t₀ L ∧
    prodL (fun a _ l => lw β (lb b a) l θ a) t₀ L ≤
      (List.zipWith (fun p r => repW β κ Cw p.1 p.2 r) L (reps g θ t₀ L)).prod := by
  refine prod_rep (sta cl b θ) (repW β κ Cw) (repW_nonneg hC) (fun a _ l => lw β (lb b a) l θ a)
    (fun a _ l => lw_nonneg _ _ _ _ _) (fun a c l => g c.1 l (θ, a)) t₀ (k + 1)
    (fun a c l h1 h2 h3 h4 => ?_) L t₀ le_rfl hL
  obtain ⟨q1, q2, q3⟩ := sta_loop hs hb h1 h2 h3 h4
  obtain ⟨r1, r2⟩ := T3 c.1 l (θ, a) q1 q2
  have r3 := (T1 c.1 l _ r1).2.1
  unfold repW
  rw [← q3]
  exact Cmp (lb b a) θ (g c.1 l (θ, a)).1 a (g c.1 l (θ, a)).2 l (ht.trans h1)
    (ht.trans r3.1) (O.good_box3 q2.1.2.2) (O.good_box3 r3.2.2) (fun i hi => (r2 i hi).trans se)

theorem reps_close {n : ℕ} {s : ℝ} {t₀ : ℕ} {cl : V3 → Fin n} {T : Fin n → ℕ → Finset (ℝ × ℕ)}
    {g : Fin n → ℕ → ℝ × ℕ → ℝ × ℕ} (T3 : Chosen s t₀ cl T g) {b : Bool} {θ θ' : ℝ} {k : ℕ}
    (hs : 25 / 169 ≤ Real.sin θ ^ 2) (hb : ∀ i ≤ k, pt i θ ∈ Box 3)
    (hs' : 25 / 169 ≤ Real.sin θ' ^ 2) (hb' : ∀ i ≤ k, pt i θ' ∈ Box 3)
    {L : List ((Fin n × Bool) × ℕ)} (hL : Follows (sta cl b θ) t₀ L (k + 1))
    (hL' : Follows (sta cl b θ') t₀ L (k + 1)) (hr : reps g θ t₀ L = reps g θ' t₀ L) :
    ∀ i, t₀ ≤ i → i < k + 1 → dist (pt i θ) (pt i θ') ≤ s + s := by
  refine same_rep (sta cl b θ) (sta cl b θ') (fun a c l => g c.1 l (θ, a))
    (fun a c l => g c.1 l (θ', a)) t₀ (k + 1) (fun i => dist (pt i θ) (pt i θ') ≤ s + s)
    (fun a c l h1 h2 h3 h4 h5 h6 h7 i hi => ?_) L t₀ le_rfl hL hL' hr
  obtain ⟨q1, q2, -⟩ := sta_loop hs hb h1 h2 h3 h4
  obtain ⟨-, q2', -⟩ := sta_loop hs' hb' h1 h2 h5 h6
  have r1 := (T3 c.1 l (θ, a) q1 q2).2 i hi
  have r2 := (T3 c.1 l (θ', a) q1 q2').2 i hi
  have h7' : g c.1 l (θ, a) = g c.1 l (θ', a) := h7
  rw [← h7', dist_comm] at r2
  exact (dist_triangle _ _ _).trans (add_le_add r1 r2)

theorem pick {n : ℕ} (cl : V3 → Fin n) (b : Bool) (t₀ : ℕ) (kk : ℝ → ℕ) (E : Finset ℝ)
    (h : ∀ θ ∈ E, t₀ ≤ kk θ) : ∃ pat : ℝ → List ((Fin n × Bool) × ℕ), ∀ θ ∈ E,
      (pat θ).length ≤ Fintype.card (Fin n × Bool) ∧
      Follows (sta cl b θ) t₀ (pat θ) (kk θ + 1) := by
  have ex : ∀ θ, ∃ L : List ((Fin n × Bool) × ℕ), θ ∈ E → L.length ≤ Fintype.card (Fin n × Bool) ∧
      Follows (sta cl b θ) t₀ L (kk θ + 1) := by
    intro θ
    by_cases hθ : θ ∈ E
    · obtain ⟨L, a, b⟩ := K1.loops (sta cl b θ) t₀ (kk θ + 1) ((h θ hθ).trans (Nat.le_succ _))
      exact ⟨L, fun _ => ⟨a, b⟩⟩
    · exact ⟨[], fun h => absurd h hθ⟩
  choose pat hpat using ex
  exact ⟨pat, hpat⟩

/-- If all families of loops are small, the sum over long orbits is small. From
`K1.loops`, `K1.code_sum`, `wt_follow`, `A8.lw_compare`, `S1.sep`, `max_sep`. -/
theorem loops_upper (β κ e₃ : ℝ) (hβ : 0 ≤ β) (hκ : 0 < κ) (h3 : 0 < e₃) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ (n : ℕ) (cl : V3 → Fin n) (t₀ : ℕ), 1 ≤ t₀ → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (j₀ : ℕ) (B₀ : ℝ), 0 ≤ B₀ →
    (∀ (c : Fin n) (b : Bool) (l : ℕ) (R : Finset (ℝ × ℕ)), j₀ ≤ l → Even l →
      (∀ r ∈ R, IsPiece t₀ l r ∧ cl (pt r.2 r.1) = c ∧ cl (pt (r.2 + l) r.1) = c) → Sep s l R →
      ∑ r ∈ R, lw β b l r.1 r.2 ≤ B₀ * Real.exp (4 * (1 + β) * κ * l)) →
    ∃ (A : ℝ) (q : ℕ), 0 ≤ A ∧ ∀ (E : Finset ℝ) (kk : ℝ → ℕ) (b : Bool) (N : ℕ),
    (∀ θ ∈ E, 25 / 169 ≤ Real.sin θ ^ 2 ∧ t₀ ≤ kk θ ∧ kk θ ≤ N ∧ ∀ i ≤ kk θ, pt i θ ∈ Box 3) →
    (∀ θ ∈ E, ∀ θ' ∈ E, θ ≠ θ' → |θ - θ'| ≤ ρ ∧ e₃ < |θ - θ'| * DD (kk θ) θ) →
    ∑ θ ∈ E, Wt β b (kk θ) θ ≤ A * ((N : ℝ) + 1) ^ q * Real.exp (5 * (1 + β) * κ * N) := by
  classical
  obtain ⟨s₁, hs₁, hs₁', Se⟩ := S1.sep e₃ h3
  obtain ⟨e, Cw, he, hCw, Cmp⟩ := A8.lw_compare β κ hβ hκ
  have hs : 0 < min (s₁ / 2) e := lt_min (by linarith) he
  refine ⟨min (s₁ / 2) e, hs, (min_le_left _ _).trans (by linarith), fun n cl t₀ ht => ?_⟩
  set s := min (s₁ / 2) e with hsd
  have sl : s ≤ s₁ / 2 := min_le_left _ _
  have se : s ≤ e := min_le_right _ _
  obtain ⟨ρ, hρ, Se⟩ := Se t₀
  refine ⟨ρ, hρ, fun j₀ B₀ hB H => ?_⟩
  obtain ⟨B₁, hB₁, H1⟩ := all_small hβ hκ hs t₀ cl j₀ B₀ hB H
  obtain ⟨T, g, T1, T2, T3⟩ := family s hs t₀ cl
  obtain ⟨A, C, hA, hC, Wf⟩ := wt_follow β hβ t₀
  have A0 : 0 ≤ A := by linarith
  have C0 : 0 ≤ C := by linarith
  have w0 : 0 ≤ Cw := by linarith
  have B2 : 1 ≤ 1 + Cw * B₁ := by linarith [mul_nonneg w0 hB₁]
  set m := Fintype.card (Fin n × Bool) with hm
  have x1 : 1 ≤ Real.exp (5 * (1 + β) * κ) := Real.one_le_exp (by positivity)
  refine ⟨A * C ^ m * ((m : ℝ) + 1) ^ m * (1 + Cw * B₁) ^ m, m, by positivity,
    fun E kk b N hE hsep => ?_⟩
  obtain ⟨pat, hpat⟩ := pick cl b t₀ kk E fun θ hθ => (hE θ hθ).2.1
  have AC : 0 ≤ A * C ^ m := mul_nonneg A0 (pow_nonneg C0 _)
  have k1 : ∀ θ ∈ E, (pat θ).length ≤ m ∧ ((pat θ).map Prod.snd).sum ≤ N := by
    intro θ hθ
    refine ⟨(hpat θ hθ).1, ?_⟩
    have := K1.follows_len _ _ _ _ (hpat θ hθ).2
    have := (hE θ hθ).2.2.1
    omega
  have k3 : ∀ θ ∈ E, Wt β b (kk θ) θ ≤ A * C ^ m *
      (List.zipWith (fun p r => repW β κ Cw p.1 p.2 r) (pat θ) (reps g θ t₀ (pat θ))).prod := by
    intro θ hθ
    obtain ⟨p0, p1⟩ := reps_weight ht w0 se Cmp T1 T3 (hE θ hθ).1 (hE θ hθ).2.2.2 (hpat θ hθ).2
    calc _ ≤ _ := Wf (sta cl b θ) θ (kk θ) b (pat θ) (hE θ hθ).2.2.2 (hE θ hθ).2.1 (hpat θ hθ).2
      _ ≤ A * C ^ m * _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hC (hpat θ hθ).1) A0) p0
      _ ≤ _ := mul_le_mul_of_nonneg_left p1 AC
  have k4 : ∀ θ ∈ E, ∀ θ' ∈ E, pat θ = pat θ' →
      reps g θ t₀ (pat θ) = reps g θ' t₀ (pat θ') → θ = θ' := by
    intro θ hθ θ' hθ' ep er
    have f1 := (hpat θ hθ).2
    have f2 := (hpat θ' hθ').2
    rw [← ep] at f2 er
    have ek : kk θ' = kk θ := by
      have := K1.follows_len _ _ _ _ f1
      have := K1.follows_len _ _ _ _ f2
      omega
    have b2 := (hE θ' hθ').2.2.2
    rw [ek] at f2 b2
    have cl2 := reps_close T3 (hE θ hθ).1 (hE θ hθ).2.2.2 (hE θ' hθ').1 b2 f1 f2 er
    by_contra hne
    obtain ⟨z1, z2⟩ := hsep θ hθ θ' hθ' hne
    have := Se θ θ' (kk θ) (hE θ hθ).2.1 (O.good_box3 (hE θ hθ).2.2.2) (O.good_box3 b2) z1
      (fun i h1 h2 => (cl2 i h1 (Nat.lt_succ_of_le h2)).trans (by linarith))
    linarith
  have key := K1.code_sum m N (fun (c : Fin n × Bool) l => T c.1 l) (repW β κ Cw) (A * C ^ m)
    (1 + Cw * B₁) (Real.exp (5 * (1 + β) * κ)) AC B2 x1 (repW_nonneg w0)
    (fun c l _ => fam_sum w0 hB₁ T1 T2 H1 c.1 c.2 l) E (fun θ => Wt β b (kk θ) θ) pat
    (fun θ => reps g θ t₀ (pat θ)) k1
    (fun θ hθ => reps_mem T3 (hE θ hθ).1 (hE θ hθ).2.2.2 (hpat θ hθ).2) k3 k4
  refine key.trans ((code_const A0 C0 (by linarith) (Real.exp_pos _).le m N).trans (le_of_eq ?_))
  rw [← Real.exp_nat_mul, show (N : ℝ) * (5 * (1 + β) * κ) = 5 * (1 + β) * κ * N by ring]

end K2
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace K2

theorem loops (β β' : ℝ) (hβ : 0 ≤ β) (hb : β < β')
    (H : ∀ d₁ : ℝ, 0 < d₁ → ∃ d : ℝ, 0 < d ∧ d ≤ d₁ ∧ d ^ (-β') ≤ BB d) :
    ∃ κ s : ℝ, 0 < κ ∧ 0 < s ∧ s ≤ 1 ∧ ∀ (n : ℕ) (cl : V3 → Fin n) (t₀ j₀ : ℕ) (B₀ : ℝ), 0 ≤ B₀ →
    ∃ (c : Fin n) (b : Bool) (l : ℕ) (R : Finset (ℝ × ℕ)), j₀ ≤ l ∧ Even l ∧
      (∀ r ∈ R, IsPiece t₀ l r ∧ cl (pt r.2 r.1) = c ∧ cl (pt (r.2 + l) r.1) = c) ∧ Sep s l R ∧
      B₀ * Real.exp (4 * (1 + β) * κ * l) < ∑ r ∈ R, lw β b l r.1 r.2 := by
  obtain ⟨e₃, C₅, he₃, hC₅, Ri⟩ := rich
  have b1 : 0 < 1 + β := by linarith
  have C0 : 0 < C₅ := by linarith
  have δ0 : 0 < β' - β := by linarith
  set κ := (β' - β) / (16 * (1 + β) * C₅) with hκ
  have κ0 : 0 < κ := by positivity
  obtain ⟨s, s0, s1, U⟩ := loops_upper β κ e₃ hβ κ0 he₃
  refine ⟨κ, s, κ0, s0, s1, fun n cl t₀ j₀ B₀ hB => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨ρ, ρ0, U⟩ := U n cl (max t₀ 1) (le_max_right _ _)
  obtain ⟨A, q, hA, U⟩ := U j₀ B₀ hB fun c b l R h1 h2 h3 h4 =>
    hc c b l R h1 h2 (fun r hr => ⟨⟨(le_max_left _ _).trans (h3 r hr).1.1, (h3 r hr).1.2⟩,
      (h3 r hr).2⟩) h4
  obtain ⟨c, d₀, c0, hd₀, hd2, Ri⟩ := Ri β β' hβ hb (max t₀ 1) ρ ρ0
  have hx : 5 * (1 + β) * κ * C₅ ≤ (β' - β) / 2 := by
    have : 5 * (1 + β) * κ * C₅ = 5 / 16 * (β' - β) := by rw [hκ]; field_simp
    rw [this]; linarith
  obtain ⟨d₁, hd₁, Ar⟩ := arith c A (β' - β) C₅ (5 * (1 + β) * κ) q c0 hA δ0 hC₅
    (by positivity) hx
  obtain ⟨d, d0, dl, hd⟩ := H (min d₀ d₁) (lt_min hd₀ hd₁)
  obtain ⟨E, kk, b, h1, h2, h3⟩ := Ri d d0 (dl.trans (min_le_left _ _)) hd
  have dle : d ≤ 1 / 2 := (dl.trans (min_le_left _ _)).trans hd2
  have lg : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [le_div_iff₀ d0]; linarith)
  have hN := Nat.floor_le (mul_nonneg C0.le lg)
  have u := U E kk b ⌊C₅ * Real.log (1 / d)⌋₊
    (fun θ hθ => ⟨(h1 θ hθ).1, (h1 θ hθ).2.1, Nat.le_floor (h1 θ hθ).2.2.1, (h1 θ hθ).2.2.2⟩) h2
  have v := Ar d d0 (dl.trans (min_le_right _ _)) _ hN
  linarith

end K2
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open Finset
namespace QX

namespace K4

/-- The conclusion of the gluing lemma for the piece `r` at the time `t`. -/
def Glue (B e₁ ε : ℝ) (a : V3) (l t : ℕ) (θ : ℝ) (r : ℝ × ℕ) (θ' : ℝ) : Prop :=
  |θ' - θ| * DD t θ ≤ B ∧ Good θ' (t + l) ∧
    (∀ i ≤ l, dist (pt (t + i) θ') (pt (r.2 + i) r.1) ≤ ε) ∧ dist (pt (t + l) θ') a ≤ e₁

lemma tree_natF (t : ℕ) : (t : ℝ) ≤ F t := by
  unfold F
  have := Nat.le_fib_add_one (t + 1)
  exact_mod_cast (by omega : t ≤ Nat.fib (t + 1))

lemma tree_Iv {θ θ' B g : ℝ} {t : ℕ} (hB : |θ' - θ| * DD t θ ≤ B) (hg : 0 < g)
    (ht : 9 / 8 * B / g ≤ t) : |Iv θ' - Iv θ| ≤ g := by
  have h1 := O.dist_Iv θ' θ
  rw [div_le_iff₀ hg] at ht
  have h2 := (tree_natF t).trans (O.F_le_DD t θ)
  have d := O.DD_pos t θ
  have h3 : 9 / 8 * |θ' - θ| * DD t θ ≤ g * DD t θ := by
    have := mul_le_mul_of_nonneg_right h2 hg.le
    linarith
  exact h1.trans (le_of_mul_le_mul_right h3 d)

/-- A function on words whose values extend by a chosen step. -/
lemma words {ρ : Type} (Q : ℕ → ℝ → ρ → ℝ → Prop) (θ₀ : ℝ) : ∃ Θ : List ρ → ℝ, Θ [] = θ₀ ∧
    ∀ w r, (∃ θ', Q w.length (Θ w) r θ') → Q w.length (Θ w) r (Θ (w ++ [r])) := by
  classical
  have : ∀ (n : ℕ) (θ : ℝ) (r : ρ), ∃ θ', (∃ θ'', Q n θ r θ'') → Q n θ r θ' := by
    intro n θ r
    by_cases h : ∃ θ'', Q n θ r θ''
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose G hG using this
  let f : ℝ × ℕ → ρ → ℝ × ℕ := fun s r => (G s.2 s.1 r, s.2 + 1)
  have len : ∀ w : List ρ, (w.foldl f (θ₀, 0)).2 = w.length := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w r ih =>
      rw [List.foldl_append, List.length_append, ← ih]; rfl
  refine ⟨fun w => (w.foldl f (θ₀, 0)).1, rfl, fun w r h => ?_⟩
  have e : ((w ++ [r]).foldl f (θ₀, 0)).1 = G w.length (w.foldl f (θ₀, 0)).1 r := by
    rw [List.foldl_append, ← len w]; rfl
  show Q w.length (w.foldl f (θ₀, 0)).1 r ((w ++ [r]).foldl f (θ₀, 0)).1
  rw [e]
  exact hG _ _ _ h

theorem tree (ε : ℝ) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∃ j₀ t₀ : ℕ, 1 ≤ j₀ ∧ ∀ (θ₀ : ℝ) (a₀ l : ℕ)
    (R : Finset (ℝ × ℕ)), t₀ ≤ a₀ → j₀ ≤ l → (∀ i ≤ a₀, pt i θ₀ ∈ Box 3) →
    (∀ r ∈ R, IsPiece 0 l r ∧ dist (pt r.2 r.1) (pt a₀ θ₀) ≤ η ∧
      dist (pt (r.2 + l) r.1) (pt a₀ θ₀) ≤ η) →
    ∃ Θ : List (ℝ × ℕ) → ℝ, Θ [] = θ₀ ∧ ∀ w : List (ℝ × ℕ), (∀ r ∈ w, r ∈ R) →
      Good (Θ w) (a₀ + w.length * l) ∧
      (∀ v, v <+: w → |Θ w - Θ v| * DD (a₀ + v.length * l) (Θ v) ≤ ε ∧
        ∀ n ≤ a₀ + v.length * l, dist (pt n (Θ w)) (pt n (Θ v)) ≤
          ε * (DD n (Θ v) / DD (a₀ + v.length * l) (Θ v))) ∧
      ∀ r ∈ R, ∀ i ≤ l,
        dist (pt (a₀ + w.length * l + i) (Θ (w ++ [r]))) (pt (r.2 + i) r.1) ≤ ε := by
  obtain ⟨C₂, hC₂, Hgl⟩ := H3.gluing 1 zero_le_one
  obtain ⟨Cd, ed, hCd, hed, Dr⟩ := K0.drift
  have cd0 : 0 < Cd := by linarith
  have c20 : 0 < C₂ := by linarith
  obtain ⟨e₁, he₁, hle, η, hη, hηe, j₀, t₀, Hgl⟩ := Hgl (min (ε / Cd) ed)
    (lt_min (by positivity) hed)
  obtain ⟨B, hB⟩ : ∃ B, B = C₂ * e₁ := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  rw [← hB] at hle
  have B1 : Cd * B ≤ ε := by
    have := hle.trans (min_le_left _ _)
    rw [le_div_iff₀ cd0] at this; linarith
  have B2 : B ≤ ed := hle.trans (min_le_right _ _)
  have E1 : min (ε / Cd) ed ≤ ε := (min_le_left _ _).trans (div_le_self hε.le hCd)
  obtain ⟨N, hN⟩ := exists_nat_ge (9 / 8 * (Cd * B) / η)
  refine ⟨η, hη, max j₀ 1, max t₀ N, le_max_right _ _, ?_⟩
  intro θ₀ a₀ l R ha hl hb hR
  have l1 : 1 ≤ l := (le_max_right _ _).trans hl
  obtain ⟨Θ, Θ0, hΘ⟩ := words
    (fun n θ (r : ℝ × ℕ) θ' => Glue B e₁ ε (pt a₀ θ₀) l (a₀ + n * l) θ r θ') θ₀
  -- the drift along the prefixes of a word
  have DR : ∀ w : List (ℝ × ℕ),
      (∀ i ≤ w.length, Good (Θ (w.take i)) (a₀ + i * l)) →
      (∀ i < w.length, |Θ (w.take (i + 1)) - Θ (w.take i)| *
        DD (a₀ + i * l) (Θ (w.take i)) ≤ B) →
      ∀ i ≤ w.length, |Θ w - Θ (w.take i)| * DD (a₀ + i * l) (Θ (w.take i)) ≤ Cd * B ∧
        ∀ n ≤ a₀ + i * l, dist (pt n (Θ w)) (pt n (Θ (w.take i))) ≤
          Cd * B * (DD n (Θ (w.take i)) / DD (a₀ + i * l) (Θ (w.take i))) := by
    intro w h1 h2 i hi
    have := Dr w.length (fun i => Θ (w.take i)) (fun i => a₀ + i * l) B B0 B2
      (fun i _ => by show a₀ + i * l < a₀ + (i + 1) * l; rw [Nat.add_mul]; omega)
      h1 h2 i w.length hi le_rfl
    simp only [List.take_length] at this
    exact this
  have J : ∀ n : ℕ, ∀ w : List (ℝ × ℕ), w.length = n → (∀ r ∈ w, r ∈ R) →
      (Good (Θ w) (a₀ + w.length * l) ∧ dist (pt (a₀ + w.length * l) (Θ w)) (pt a₀ θ₀) ≤ e₁) ∧
      (∀ i < w.length, |Θ (w.take (i + 1)) - Θ (w.take i)| *
        DD (a₀ + i * l) (Θ (w.take i)) ≤ B) ∧
      ∀ r ∈ R, Glue B e₁ ε (pt a₀ θ₀) l (a₀ + w.length * l) (Θ w) r (Θ (w ++ [r])) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hw hwR
      have pre : ∀ i < w.length, Good (Θ (w.take i)) (a₀ + i * l) ∧
          ∀ r ∈ R, Glue B e₁ ε (pt a₀ θ₀) l (a₀ + i * l) (Θ (w.take i)) r (Θ (w.take i ++ [r])) := by
        intro i hi
        have e : (w.take i).length = i := List.length_take_of_le hi.le
        have := ih i (by omega) (w.take i) e (fun r hr => hwR r (List.mem_of_mem_take hr))
        rw [e] at this
        exact ⟨this.1.1, this.2.2⟩
      have stp : ∀ i < w.length, ∃ r, Glue B e₁ ε (pt a₀ θ₀) l (a₀ + i * l) (Θ (w.take i)) r
          (Θ (w.take (i + 1))) := by
        intro i hi
        refine ⟨w[i], ?_⟩
        rw [List.take_succ_eq_append_getElem hi]
        exact (pre i hi).2 _ (hwR _ (List.getElem_mem hi))
      have st : ∀ i < w.length, |Θ (w.take (i + 1)) - Θ (w.take i)| *
          DD (a₀ + i * l) (Θ (w.take i)) ≤ B := fun i hi => by
        obtain ⟨r, hr⟩ := stp i hi; exact hr.1
      have top : Good (Θ w) (a₀ + w.length * l) ∧
          dist (pt (a₀ + w.length * l) (Θ w)) (pt a₀ θ₀) ≤ e₁ := by
        rcases Nat.eq_zero_or_pos w.length with h | h
        · obtain rfl := List.length_eq_zero_iff.1 h
          rw [Θ0, h, zero_mul, add_zero, dist_self]
          exact ⟨O.good_box3 hb, he₁.le⟩
        · obtain ⟨k, hk⟩ : ∃ k, w.length = k + 1 := ⟨w.length - 1, by omega⟩
          obtain ⟨r, hr⟩ := stp k (by omega)
          rw [← hk, List.take_length] at hr
          rw [hk, Nat.add_mul, one_mul, ← add_assoc]
          exact ⟨hr.2.1, hr.2.2.2⟩
      have gd : ∀ i ≤ w.length, Good (Θ (w.take i)) (a₀ + i * l) := by
        intro i hi
        rcases Nat.lt_or_ge i w.length with h | h
        · exact (pre i h).1
        · obtain rfl : i = w.length := le_antisymm hi h
          rw [List.take_length]; exact top.1
      have d0 := (DR w gd st 0 (Nat.zero_le _)).1
      rw [List.take_zero, Θ0, zero_mul, add_zero] at d0
      have iv := tree_Iv d0 hη
        (hN.trans (by exact_mod_cast (le_max_right t₀ N).trans ha))
      refine ⟨top, st, fun r hr => hΘ w r ?_⟩
      obtain ⟨p1, p2, p3⟩ := hR r hr
      obtain ⟨θ', q1, q2, q3, q4⟩ := Hgl (pt a₀ θ₀) (Θ w) (a₀ + w.length * l) (pt r.2 r.1) l
        (((le_max_left _ _).trans ha).trans (Nat.le_add_right _ _)) ((le_max_left _ _).trans hl)
        top.1 top.2 (by rw [O.Gi_pt, one_mul]; exact iv)
        (fun i hi => by rw [O.iter_pt]; exact p1.2.2 _ (by omega)) p2
        (by rw [O.iter_pt]; exact p3)
      refine ⟨θ', by rw [hB]; exact q1, q2, fun i hi => ?_, q4⟩
      have := q3 i hi
      rw [O.iter_pt] at this
      exact this.trans E1
  refine ⟨Θ, Θ0, fun w hw => ?_⟩
  obtain ⟨j1, j2, j3⟩ := J _ w rfl hw
  have gd : ∀ i ≤ w.length, Good (Θ (w.take i)) (a₀ + i * l) := by
    intro i hi
    have e : (w.take i).length = i := List.length_take_of_le hi
    have := (J _ (w.take i) rfl (fun r hr => hw r (List.mem_of_mem_take hr))).1.1
    rwa [e] at this
  refine ⟨j1.1, fun v hv => ?_, fun r hr i hi => (j3 r hr).2.2.1 i hi⟩
  have ev : w.take v.length = v := (List.prefix_iff_eq_take.1 hv).symm
  have dr := DR w gd j2 v.length hv.length_le
  rw [ev] at dr
  refine ⟨dr.1.trans B1, fun n hn => (dr.2 n hn).trans ?_⟩
  exact mul_le_mul_of_nonneg_right B1 (div_pos (O.DD_pos _ _) (O.DD_pos _ _)).le

end K4
end QX
end

section
open Finset
noncomputable section
namespace QX
namespace K4

lemma sum_DD_le (θ : ℝ) (t : ℕ) : ∑ i ∈ range t, DD i θ ≤ 3 * DD t θ := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    match t with
    | 0 => rw [range_zero, sum_empty]; linarith [O.DD_pos 0 θ]
    | 1 => rw [sum_range_one]; linarith [O.DD_succ 0 θ, O.DD_pos 0 θ, O.DD_pos 1 θ]
    | t + 2 =>
      rw [sum_range_succ, sum_range_succ]
      linarith [ih t (by omega), O.DD_grow t θ, O.DD_succ t θ, O.DD_pos t θ]

lemma F_grow (t l : ℕ) :
    Real.goldenRatio ^ l * F t ≤ Real.goldenRatio * F (t + l) := by
  have g1 := Real.one_lt_goldenRatio
  have g2 := Real.goldenRatio_sq
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l with
    | 0 => rw [pow_zero, add_zero]; nlinarith [O.F_pos t]
    | 1 =>
      rw [pow_one]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      unfold F
      exact_mod_cast Nat.fib_mono (by omega)
    | l + 2 =>
      have a := ih l (by omega)
      have b := ih (l + 1) (by omega)
      have e : F (t + (l + 2)) = F (t + l) + F (t + (l + 1)) := by
        unfold F
        rw [show t + (l + 2) + 1 = t + l + 1 + 2 by ring, Nat.fib_add_two]
        push_cast; rfl
      have e2 : Real.goldenRatio ^ (l + 2) =
          Real.goldenRatio ^ l + Real.goldenRatio ^ (l + 1) := by
        rw [pow_add, g2, pow_succ]; ring
      rw [e, e2]; linarith

lemma pf_add (b : Bool) (t l : ℕ) (θ : ℝ) :
    pf b 0 (t + l) θ = pf b 0 t θ * pf (lb b t) t l θ := by
  unfold pf
  rw [prod_range_add]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have : lb b (t + i) = lb (lb b t) i := by
    unfold lb; rw [Nat.bodd_add]
    cases b <;> cases t.bodd <;> cases i.bodd <;> rfl
  rw [this, zero_add]

lemma pf_near {C r ε : ℝ} (hC : 1 ≤ C) (hr : ε ≤ r) (hε : 0 ≤ ε)
    (h : ∀ (b : Bool) (p q : V3), p ∈ Box 4 → dist p q ≤ r →
      0 < ff b q ∧ |Real.log (ff b p) - Real.log (ff b q)| ≤ C * dist p q)
    (b : Bool) (θ θ' : ℝ) (t : ℕ) (hG : Good θ t)
    (hd : ∀ n ≤ t, dist (pt n θ') (pt n θ) ≤ ε * (DD n θ / DD t θ)) :
    pf b 0 t θ ≤ Real.exp (C * ε * 3) * pf b 0 t θ' := by
  have D0 := O.DD_pos t θ
  have hf : ∀ i ∈ range t, ff (lb b i) (pt (0 + i) θ) ≤
      Real.exp (C * ε / DD t θ * DD i θ) * ff (lb b i) (pt (0 + i) θ') := by
    intro i hi
    have hi' := (mem_range.1 hi).le
    rw [zero_add]
    have hdi := hd i hi'
    rw [dist_comm] at hdi
    have hr1 : dist (pt i θ) (pt i θ') ≤ r := by
      refine (hdi.trans ?_).trans hr
      exact mul_le_of_le_one_right hε ((div_le_one D0).2 (O.DD_mono hi' θ))
    obtain ⟨p2, h1⟩ := h (lb b i) _ _ (hG.2 i hi') hr1
    have p1 : 0 < ff (lb b i) (pt i θ) := by
      refine A4.ff_pos _ _ ?_
      have := (hG.2 i hi').2.2.2.1
      linarith
    rw [← Real.log_le_log_iff p1 (by positivity), Real.log_mul (Real.exp_pos _).ne' p2.ne',
      Real.log_exp]
    have h2 : C * dist (pt i θ) (pt i θ') ≤ C * ε / DD t θ * DD i θ := by
      have := mul_le_mul_of_nonneg_left hdi (by linarith : 0 ≤ C)
      calc _ ≤ _ := this
        _ = _ := by ring
    linarith [(abs_le.1 (h1.trans h2)).2]
  have p0 : ∀ i ∈ range t, 0 ≤ ff (lb b i) (pt (0 + i) θ) := fun i _ => by
    unfold ff; exact Real.sqrt_nonneg _
  have key := prod_le_prod p0 hf
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum] at key
  refine key.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (prod_nonneg fun i _ => Real.sqrt_nonneg _))
  have h0 : 0 ≤ C * ε / DD t θ := by positivity
  calc _ ≤ C * ε / DD t θ * (3 * DD t θ) := mul_le_mul_of_nonneg_left (sum_DD_le θ t) h0
    _ = _ := by field_simp

/-- The junction inequality. From `A8.lw_compare`, `A4.ff_lip`, `A7.Dcmp`. -/
theorem junction (β κ : ℝ) (hβ : 0 ≤ β) (hκ : 0 < κ) : ∃ ε c₄ : ℝ, 0 < ε ∧ 0 < c₄ ∧
    ∀ (b : Bool) (θ θ' x : ℝ) (t a l : ℕ), 1 ≤ t → 1 ≤ a → Good θ t → Good θ' (t + l) →
    Good x (a + l) → |θ' - θ| * DD t θ ≤ ε →
    (∀ n ≤ t, dist (pt n θ') (pt n θ) ≤ ε * (DD n θ / DD t θ)) →
    (∀ i ≤ l, dist (pt (t + i) θ') (pt (a + i) x) ≤ ε) →
    c₄ * Real.exp (-(4 * (1 + β) * κ * l)) * (Wt β b t θ * lw β (lb b t) l x a) ≤
      Wt β b (t + l) θ' := by
  obtain ⟨e₁, C₁, he₁, hC₁, h1⟩ := A8.lw_compare β κ hβ hκ
  obtain ⟨C₂, r, hC₂, hr, h2⟩ := A4.ff_lip
  obtain ⟨c, C₃, hc, _, hC₃, h3⟩ := A7.Dcmp 4
  obtain ⟨ε, hε, hεe, hεr, hεc⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ e₁ ∧ ε ≤ r ∧ ε ≤ c :=
    ⟨min e₁ (min r c), lt_min he₁ (lt_min hr hc), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have g0 := Real.goldenRatio_pos
  have C₃0 : 0 < C₃ := by linarith
  have C₁0 : 0 < C₁ := by linarith
  refine ⟨ε, (Real.goldenRatio ^ 2 * Real.exp (C₂ * ε * 3) * C₃ ^ β * C₁)⁻¹, hε, by positivity, ?_⟩
  intro b θ θ' x t a l ht ha hG hG' hx hθ hn hi
  have hGt : Good θ' t := O.good_mono le_rfl (by omega) hG'
  have k1 := h1 (lb b t) x θ' a t l ha ht hx hG' fun i hil => by
    rw [dist_comm]; exact (hi i hil).trans hεe
  have k2 := pf_near hC₂ hεr hε.le h2 b θ θ' t hG hn
  have Dp := O.DD_pos t θ
  have Dp' := O.DD_pos t θ'
  have Dl := O.DD_pos (t + l) θ'
  have k3 : DD t θ ^ (-β) ≤ C₃ ^ β * DD t θ' ^ (-β) := by
    have h := (h3 θ θ' t hG (hθ.trans hεc)).2.1
    have h' := Real.rpow_le_rpow Dp'.le h hβ
    rw [Real.mul_rpow C₃0.le Dp.le] at h'
    rw [Real.rpow_neg Dp.le, Real.rpow_neg Dp'.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos Dp' β), inv_mul_le_iff₀ (Real.rpow_pos_of_pos Dp β)]
    linarith
  have k4 : (Real.goldenRatio ^ l * F t) ^ 2 ≤ (Real.goldenRatio * F (t + l)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (pow_nonneg g0.le _) (O.F_pos t).le) (F_grow t l) 2
  have I0 : ∀ {θ : ℝ} {k : ℕ}, Good θ k → 0 < Iv θ := by
    intro θ k h
    have := h.1
    unfold Iv; linarith
  have P1 := A4.pf_pos b 0 t θ (I0 hG)
  have P2 := A4.pf_pos b 0 t θ' (I0 hG')
  have P3 := A4.pf_pos (lb b t) t l θ' (I0 hG')
  have P4 := A4.pf_pos (lb b t) a l x (I0 hx)
  have k5 : Real.exp (-(4 * (1 + β) * κ * l)) * Real.exp ((1 + β) * κ * l) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have : 0 ≤ (1 + β) * κ * l := by positivity
    linarith
  have dv : (DD (t + l) θ' / DD t θ') ^ (-β) * DD t θ' ^ (-β) = DD (t + l) θ' ^ (-β) := by
    rw [← Real.mul_rpow (div_pos Dl Dp').le Dp'.le, div_mul_cancel₀ _ Dp'.ne']
  -- the first factor
  have m1 : Wt β b t θ ≤ F t ^ 2 * (Real.exp (C₂ * ε * 3) * pf b 0 t θ') *
      (C₃ ^ β * DD t θ' ^ (-β)) := by
    unfold Wt
    exact mul_le_mul (mul_le_mul_of_nonneg_left k2 (sq_nonneg _)) k3
      (Real.rpow_nonneg Dp.le _) (by positivity)
  have w0 : 0 ≤ lw β (lb b t) l x a := by
    unfold lw
    exact mul_nonneg (mul_nonneg (pow_nonneg g0.le _) P4.le)
      (Real.rpow_nonneg (div_pos (O.DD_pos _ _) (O.DD_pos _ _)).le _)
  have m2 := mul_le_mul m1 k1 w0 (by positivity)
  set E := Real.exp (-(4 * (1 + β) * κ * l)) with hE
  set E' := Real.exp ((1 + β) * κ * l) with hE'
  set e₃ := Real.exp (C₂ * ε * 3) with he₃
  set Q := pf b 0 t θ' * pf (lb b t) t l θ' * DD (t + l) θ' ^ (-β) with hQ
  have Q0 : 0 < Q := by positivity
  have m3 : Wt β b t θ * lw β (lb b t) l x a ≤
      e₃ * C₃ ^ β * C₁ * E' * ((Real.goldenRatio ^ l * F t) ^ 2 * Q) := by
    refine m2.trans (le_of_eq ?_)
    rw [hQ, ← dv]
    unfold lw
    ring
  have m4 : Wt β b (t + l) θ' = F (t + l) ^ 2 * Q := by
    unfold Wt; rw [pf_add, hQ]; ring
  rw [m4, mul_assoc, inv_mul_le_iff₀ (by positivity)]
  have E0 : 0 < E := Real.exp_pos _
  calc E * (Wt β b t θ * lw β (lb b t) l x a)
      ≤ E * (e₃ * C₃ ^ β * C₁ * E' * ((Real.goldenRatio ^ l * F t) ^ 2 * Q)) :=
        mul_le_mul_of_nonneg_left m3 E0.le
    _ = E * E' * (e₃ * C₃ ^ β * C₁ * ((Real.goldenRatio ^ l * F t) ^ 2 * Q)) := by ring
    _ ≤ 1 * (e₃ * C₃ ^ β * C₁ * ((Real.goldenRatio ^ l * F t) ^ 2 * Q)) :=
        mul_le_mul_of_nonneg_right k5 (by positivity)
    _ ≤ 1 * (e₃ * C₃ ^ β * C₁ * ((Real.goldenRatio * F (t + l)) ^ 2 * Q)) := by gcongr
    _ = _ := by ring

end K4
end QX
end
end

section
open Finset
namespace QX
namespace K5

theorem lb_sum (b : Bool) (i j : ℕ) : lb (lb b i) j = lb b (i + j) := by
  unfold lb; rw [Nat.bodd_add, Bool.xor_assoc]

/-- the label at `a₀` of the root is transported back to the time `0` -/
theorem lb_root (b : Bool) (a₀ m l : ℕ) (hl : Even l) : lb (lb b a₀) (a₀ + m * l) = b := by
  obtain ⟨c, hc⟩ := hl.mul_left m
  rw [lb_sum, hc, show a₀ + (a₀ + (c + c)) = (a₀ + c) + (a₀ + c) by ring]
  unfold lb
  rw [Nat.bodd_add, Bool.xor_self, Bool.xor_false]

theorem le_DD (k : ℕ) (θ : ℝ) : (k : ℝ) ≤ DD k θ := by
  refine le_trans ?_ (O.F_le_DD k θ)
  unfold F
  have : k + 1 ≤ Nat.fib (k + 1) + 1 := Nat.le_fib_add_one (k + 1)
  exact Nat.cast_le.mpr (by omega)

theorem DD_iter {R C : ℝ} (hC : 1 ≤ C) (h : ∀ (θ : ℝ) (k : ℕ), GoodR R θ k →
    DD (k + 1) θ ≤ C * DD k θ) (θ : ℝ) (k l : ℕ) (g : GoodR R θ (k + l)) :
    DD (k + l) θ ≤ C ^ l * DD k θ := by
  induction l with
  | zero => rw [pow_zero, one_mul, add_zero]
  | succ l ih =>
    have g' : GoodR R θ (k + l) := O.good_mono le_rfl (by omega) g
    calc DD (k + (l + 1)) θ ≤ C * DD (k + l) θ := h θ (k + l) g'
      _ ≤ C * (C ^ l * DD k θ) := mul_le_mul_of_nonneg_left (ih g') (by linarith)
      _ = _ := by rw [pow_succ]; ring

/-- one step of the tree does not lose weight -/
theorem step_sum {ι : Type} (R : Finset ι) (w V : ι → ℝ) {c₄ W X : ℝ} (hc : 0 < c₄) (hW : 0 ≤ W)
    (hs : 1 / c₄ * Real.exp X < ∑ r ∈ R, w r)
    (hj : ∀ r ∈ R, c₄ * Real.exp (-X) * (W * w r) ≤ V r) : W ≤ ∑ r ∈ R, V r := by
  have e0 := Real.exp_pos (-X)
  have a := Finset.sum_le_sum hj
  rw [← Finset.mul_sum, ← Finset.mul_sum] at a
  have p : 0 ≤ c₄ * Real.exp (-X) * W := mul_nonneg (mul_pos hc e0).le hW
  have b := mul_le_mul_of_nonneg_left hs.le p
  have e : c₄ * Real.exp (-X) * W * (1 / c₄ * Real.exp X) = W := by
    have : Real.exp (-X) * Real.exp X = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc _ = (c₄ * (1 / c₄)) * (Real.exp (-X) * Real.exp X) * W := by ring
      _ = W := by rw [this, mul_one_div_cancel hc.ne', one_mul, one_mul]
  rw [e] at b
  linarith

/-- four errors do not close the gap of the two pieces -/
theorem gap_left {P : Type} [PseudoMetricSpace P] {u v u' v' x y : P} {s ε : ℝ} (hε : ε ≤ s / 8)
    (h1 : dist u u' ≤ ε) (h2 : dist u' x ≤ ε) (h3 : dist v v' ≤ ε) (h4 : dist v' y ≤ ε)
    (h : s < dist x y) : s / 2 ≤ dist u v := by
  have a := dist_triangle x u y
  have b := dist_triangle u v y
  have c := dist_triangle x u' u
  have d := dist_triangle v v' y
  rw [dist_comm x u', dist_comm u' u] at c
  linarith

theorem Wt_nonneg (β : ℝ) (b : Bool) (k : ℕ) (θ : ℝ) : 0 ≤ Wt β b k θ :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
    (Real.rpow_nonneg (O.DD_pos _ _).le _)

theorem Wt_pos (β : ℝ) (b : Bool) {k : ℕ} {θ : ℝ} (h : Good θ k) : 0 < Wt β b k θ := by
  have i0 : 0 < Iv θ := by have := h.1; unfold Iv; linarith
  exact mul_pos (mul_pos (pow_pos (O.F_pos k) 2) (A4.pf_pos _ _ _ _ i0))
    (Real.rpow_pos_of_pos (O.DD_pos _ _) _)

/-- a proper extension of a word that is not stopped: the last letter -/
theorem last_letter {ρ : Type} {u : List ρ} (h : u ≠ []) : ∃ v y, u = v ++ [y] ∧ v <+: u ∧ v ≠ u := by
  refine ⟨u.dropLast, u.getLast h, (List.dropLast_append_getLast h).symm, List.dropLast_prefix u, ?_⟩
  intro e
  have := congrArg List.length e
  rw [List.length_dropLast] at this
  have := List.length_pos_iff.mpr h
  omega

/-- the ratio of the determinants is at most `1` -/
theorem ratio_le {ε : ℝ} (hε : 0 ≤ ε) {n k : ℕ} (h : n ≤ k) (θ : ℝ) :
    ε * (DD n θ / DD k θ) ≤ ε := by
  have := (div_le_one (O.DD_pos k θ)).mpr (O.DD_mono h θ)
  calc _ ≤ ε * 1 := mul_le_mul_of_nonneg_left this hε
    _ = ε := mul_one ε

/-- The properties of the tree that are used, with the bound at the last step. -/
structure Tree (ε β κ c₄ : ℝ) (b' : Bool) (a₀ l : ℕ) (R : Finset (ℝ × ℕ)) (θ₀ : ℝ)
    (Θ : List (ℝ × ℕ) → ℝ) : Prop where
  root : Θ [] = θ₀
  good : ∀ w, (∀ r ∈ w, r ∈ R) → Good (Θ w) (a₀ + w.length * l)
  par : ∀ w, (∀ r ∈ w, r ∈ R) → ∀ v, v <+: w →
    |Θ w - Θ v| * DD (a₀ + v.length * l) (Θ v) ≤ ε
  near : ∀ w, (∀ r ∈ w, r ∈ R) → ∀ v, v <+: w → ∀ n ≤ a₀ + v.length * l,
    dist (pt n (Θ w)) (pt n (Θ v)) ≤ ε
  piece : ∀ w, (∀ r ∈ w, r ∈ R) → ∀ r ∈ R, ∀ i ≤ l,
    dist (pt (a₀ + w.length * l + i) (Θ (w ++ [r]))) (pt (r.2 + i) r.1) ≤ ε
  sum : ∀ w, (∀ r ∈ w, r ∈ R) → Wt β b' (a₀ + w.length * l) (Θ w) ≤
    ∑ r ∈ R, Wt β b' (a₀ + (w ++ [r]).length * l) (Θ (w ++ [r]))

theorem mem_app {ρ : Type} {R : Finset ρ} {w : List ρ} {r : ρ} (h : ∀ y ∈ w, y ∈ R) (hr : r ∈ R) :
    ∀ y ∈ w ++ [r], y ∈ R := by
  intro y hy
  rcases List.mem_append.mp hy with h' | h'
  · exact h y h'
  · rw [List.mem_singleton.mp h']; exact hr

theorem len_app {ρ : Type} (a₀ l : ℕ) (w : List ρ) (r : ρ) :
    a₀ + (w ++ [r]).length * l = a₀ + w.length * l + l := by
  rw [List.length_append, List.length_singleton]; ring

/-- the constants of the tree, before the family is chosen -/
theorem build (β κ ε₁ : ℝ) (hβ : 0 ≤ β) (hκ : 0 < κ) (hε : 0 < ε₁) :
    ∃ ε η c₄ : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ 0 < η ∧ 0 < c₄ ∧ ∃ j₀ t₀ : ℕ, 1 ≤ j₀ ∧ 6 ≤ t₀ ∧
    ∀ (b : Bool) (l : ℕ) (R : Finset (ℝ × ℕ)), j₀ ≤ l → Even l → (∀ r ∈ R, IsPiece t₀ l r) →
    (∀ r ∈ R, ∀ r' ∈ R, dist (pt r.2 r.1) (pt r'.2 r'.1) ≤ η ∧
      dist (pt (r.2 + l) r.1) (pt r'.2 r'.1) ≤ η) →
    1 / c₄ * Real.exp (4 * (1 + β) * κ * l) < ∑ r ∈ R, lw β b l r.1 r.2 →
    ∀ r₀ ∈ R, ∃ Θ, Tree ε β κ c₄ (lb b r₀.2) r₀.2 l R r₀.1 Θ := by
  obtain ⟨εj, c₄, hεj, hc₄, J⟩ := K4.junction β κ hβ hκ
  have he : 0 < min εj ε₁ := lt_min hεj hε
  obtain ⟨η, hη, j₀, t₀, hj₀, Tr⟩ := K4.tree (min εj ε₁) he
  refine ⟨min εj ε₁, η, c₄, he, min_le_right _ _, hη, hc₄, j₀, max t₀ 6, hj₀, le_max_right _ _,
    fun b l R hl hev hP hd hs r₀ hr₀ => ?_⟩
  have p₀ := hP r₀ hr₀
  have a6 : 6 ≤ r₀.2 := (le_max_right _ _).trans p₀.1
  obtain ⟨Θ, h0, H⟩ := Tr r₀.1 r₀.2 l R ((le_max_left _ _).trans p₀.1) hl
    (fun i hi => p₀.2.2 i (by omega))
    (fun r hr => ⟨⟨Nat.zero_le _, (hP r hr).2⟩, hd r hr r₀ hr₀⟩)
  refine ⟨Θ, h0, fun w hw => (H w hw).1, fun w hw v hv => ((H w hw).2.1 v hv).1,
    fun w hw v hv n hn => (((H w hw).2.1 v hv).2 n hn).trans (ratio_le he.le hn _),
    fun w hw => (H w hw).2.2, fun w hw => ?_⟩
  refine step_sum R (fun r => lw β b l r.1 r.2) _ hc₄ (Wt_nonneg _ _ _ _) hs fun r hr => ?_
  have hw' := mem_app hw hr
  have pr := (H (w ++ [r]) hw').2.1 w (List.prefix_append _ _)
  have g' := (H (w ++ [r]) hw').1
  rw [len_app] at g'
  have pc := hP r hr
  have t6 : 6 ≤ r.2 := (le_max_right _ _).trans pc.1
  have := J (lb b r₀.2) (Θ w) (Θ (w ++ [r])) r.1 (r₀.2 + w.length * l) r.2 l (by omega) (by omega)
    (H w hw).1 g' (O.good_box3 pc.2.2) (pr.1.trans (min_le_left _ _))
    (fun n hn => (pr.2 n hn).trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (div_nonneg (O.DD_pos _ _).le (O.DD_pos _ _).le)))
    (fun i hi => ((H w hw).2.2 r hr i hi).trans (min_le_left _ _))
  rw [lb_root b r₀.2 w.length l hev] at this
  rw [len_app]
  exact this

/-- separation of two words that part at a letter -/
theorem words_apart {ε β κ c₄ s cp : ℝ} {b' : Bool} {a₀ l : ℕ} {R : Finset (ℝ × ℕ)} {θ₀ : ℝ}
    {Θ : List (ℝ × ℕ) → ℝ} (Tr : Tree ε β κ c₄ b' a₀ l R θ₀ Θ) (hs1 : s ≤ 1)
    (hε : ε ≤ s / 8)
    (Ap : ∀ (s θ₁ θ₂ : ℝ) (j : ℕ), Good θ₁ j → s ≤ 1 →
      s ≤ dist (pt j θ₁) (pt j θ₂) → cp * s ≤ |θ₁ - θ₂| * DD j θ₁) (hS : Sep s l R)
    {u v w : List (ℝ × ℕ)} {x y : ℝ × ℕ} (hu : ∀ r ∈ u, r ∈ R) (hv : ∀ r ∈ v, r ∈ R)
    (hxy : x ≠ y) (h1 : w ++ [x] <+: u) (h2 : w ++ [y] <+: v) :
    cp * (s / 2) ≤ |Θ u - Θ v| * DD (a₀ + u.length * l) (Θ u) := by
  have hx : ∀ r ∈ w ++ [x], r ∈ R := fun r hr => hu r (h1.subset hr)
  have hy : ∀ r ∈ w ++ [y], r ∈ R := fun r hr => hv r (h2.subset hr)
  have hw : ∀ r ∈ w, r ∈ R := fun r hr => hx r (List.mem_append_left _ hr)
  have xR := hx x (List.mem_append_right _ (List.mem_singleton_self x))
  have yR := hy y (List.mem_append_right _ (List.mem_singleton_self y))
  obtain ⟨i, hi, hd⟩ := hS x xR y yR hxy
  have jl : a₀ + w.length * l + i ≤ a₀ + (w ++ [x]).length * l := by rw [len_app]; omega
  have jl' : a₀ + w.length * l + i ≤ a₀ + (w ++ [y]).length * l := by rw [len_app]; omega
  have ju : a₀ + w.length * l + i ≤ a₀ + u.length * l :=
    jl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right l h1.length_le) a₀)
  have far := gap_left hε (Tr.near u hu _ h1 _ jl) (Tr.piece w hw x xR i hi)
    (Tr.near v hv _ h2 _ jl') (Tr.piece w hw y yR i hi) hd
  have := Ap (s / 2) (Θ u) (Θ v) _ (O.good_mono le_rfl ju (Tr.good u hu)) (by linarith) far
  exact this.trans (mul_le_mul_of_nonneg_left (O.DD_mono ju _) (abs_nonneg _))

/-- the growth over the last piece of a word -/
theorem last_growth {ε β κ c₄ Cs CD cD : ℝ} {b' : Bool} {a₀ l : ℕ} {R : Finset (ℝ × ℕ)} {θ₀ : ℝ}
    {Θ : List (ℝ × ℕ) → ℝ} (Tr : Tree ε β κ c₄ b' a₀ l R θ₀ Θ) (hCs : 1 ≤ Cs) (hε : ε ≤ cD)
    (St : ∀ (θ : ℝ) (k : ℕ), Good θ k → DD (k + 1) θ ≤ Cs * DD k θ)
    (Dc : ∀ (θ θ' : ℝ) (k : ℕ), Good θ k → |θ' - θ| * DD k θ ≤ cD → DD k θ' ≤ CD * DD k θ)
    {v : List (ℝ × ℕ)} {y : ℝ × ℕ} (hu : ∀ r ∈ v ++ [y], r ∈ R) :
    DD (a₀ + (v ++ [y]).length * l) (Θ (v ++ [y])) ≤
      Cs ^ l * CD * DD (a₀ + v.length * l) (Θ v) := by
  have hv : ∀ r ∈ v, r ∈ R := fun r hr => hu r (List.mem_append_left _ hr)
  have g := Tr.good _ hu
  rw [len_app] at g ⊢
  have a := DD_iter hCs St (Θ (v ++ [y])) (a₀ + v.length * l) l g
  have b := Dc (Θ v) (Θ (v ++ [y])) _ (Tr.good v hv)
    ((Tr.par _ hu v (List.prefix_append _ _)).trans hε)
  calc _ ≤ _ := a
    _ ≤ Cs ^ l * (CD * DD (a₀ + v.length * l) (Θ v)) :=
        mul_le_mul_of_nonneg_left b (pow_nonneg (by linarith) _)
    _ = _ := by ring

/-- The stopped words. From `K4.tree`, `K4.junction`, `K3.cut`, `K3.split`, `S1.apart`,
`A5.D_step`. The constants `c`, `d₂` may depend on `R` and `l`. -/
theorem stopped (β κ s : ℝ) (hβ : 0 ≤ β) (hκ : 0 < κ) (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ η B₀ : ℝ, 0 < η ∧ 0 < B₀ ∧ ∃ j₀ t₀ : ℕ, ∀ (b : Bool) (l : ℕ) (R : Finset (ℝ × ℕ)), j₀ ≤ l →
    Even l → (∀ r ∈ R, IsPiece t₀ l r) →
    (∀ r ∈ R, ∀ r' ∈ R, dist (pt r.2 r.1) (pt r'.2 r'.1) ≤ η ∧
      dist (pt (r.2 + l) r.1) (pt r'.2 r'.1) ≤ η) → Sep s l R →
    B₀ * Real.exp (4 * (1 + β) * κ * l) < ∑ r ∈ R, lw β b l r.1 r.2 →
    ∀ e₄ : ℝ, 0 < e₄ → ∃ c d₂ : ℝ, 0 < c ∧ 0 < d₂ ∧ ∀ d : ℝ, 0 < d → d ≤ d₂ →
    ∃ (Cut : Finset (List (ℝ × ℕ))) (x : List (ℝ × ℕ) → ℝ) (T : List (ℝ × ℕ) → ℕ) (b' : Bool)
      (x₀ : ℝ), (∀ u ∈ Cut, |x u - x₀| ≤ 1 ∧ 6 ≤ T u ∧ Good (x u) (T u) ∧
        d * DD (T u) (x u) ≤ e₄ ∧ c ≤ d * DD (T u) (x u)) ∧
      (∀ u ∈ Cut, ∀ v ∈ Cut, u ≠ v → c * d ≤ |x u - x v|) ∧
      c ≤ ∑ u ∈ Cut, Wt β b' (T u) (x u) := by
  classical
  obtain ⟨cD, CD, hcD, hcD1, hCD, Dc⟩ := A7.Dcmp 4
  obtain ⟨Cs, hCs, St⟩ := A5.D_step 4
  obtain ⟨cp, hcp, Ap⟩ := S1.apart
  obtain ⟨ε, η, c₄, hε, hε1, hη, hc₄, j₀, t₀, hj₀, ht₀, Bu⟩ :=
    build β κ (min cD (s / 8)) hβ hκ (lt_min hcD (by linarith))
  have ε1 : ε ≤ cD := hε1.trans (min_le_left _ _)
  have ε2 : ε ≤ s / 8 := hε1.trans (min_le_right _ _)
  refine ⟨η, 1 / c₄, hη, one_div_pos.mpr hc₄, j₀, t₀,
    fun b l R hl hev hP hd hS hsum e₄ he₄ => ?_⟩
  have ne : R.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    exact absurd hsum (not_lt.mpr (mul_pos (one_div_pos.mpr hc₄) (Real.exp_pos _)).le)
  obtain ⟨r₀, hr₀⟩ := ne
  obtain ⟨Θ, Tr⟩ := Bu b l R hl hev hP hd hsum r₀ hr₀
  set b' := lb b r₀.2
  set a₀ := r₀.2 with ha₀
  have a6 : 6 ≤ a₀ := ht₀.trans (hP r₀ hr₀).1
  have nil : ∀ r ∈ ([] : List (ℝ × ℕ)), r ∈ R := fun r hr => absurd hr List.not_mem_nil
  have CL : 0 < Cs ^ l * CD := mul_pos (pow_pos (by linarith) _) (by linarith)
  set e₅ := e₄ / (Cs ^ l * CD) with he₅
  have e50 : 0 < e₅ := div_pos he₄ CL
  have D0 := O.DD_pos a₀ (Θ [])
  have W0 : 0 < Wt β b' (a₀ + ([] : List (ℝ × ℕ)).length * l) (Θ []) := Wt_pos β b' (Tr.good [] nil)
  set W₀ := Wt β b' (a₀ + ([] : List (ℝ × ℕ)).length * l) (Θ []) with hW₀
  have ap0 : 0 < cp * (s / 2) / e₄ := div_pos (mul_pos hcp (by linarith)) he₄
  refine ⟨min e₅ (min (cp * (s / 2) / e₄) W₀), e₅ / (2 * DD a₀ (Θ [])),
    lt_min e50 (lt_min ap0 W0), div_pos e50 (by linarith), fun d d0 dl => ?_⟩
  have c1 : min e₅ (min (cp * (s / 2) / e₄) W₀) ≤ e₅ := min_le_left _ _
  have c2 : min e₅ (min (cp * (s / 2) / e₄) W₀) ≤ cp * (s / 2) / e₄ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have c3 : min e₅ (min (cp * (s / 2) / e₄) W₀) ≤ W₀ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Cut, hC, hCs'⟩ := K3.cut R (fun w => Wt β b' (a₀ + w.length * l) (Θ w))
    (fun w => e₅ ≤ d * DD (a₀ + w.length * l) (Θ w)) ⌈e₅ / d⌉₊
    (fun w hw _ => Tr.sum w hw) (fun w _ hN => by
      have h1 : w.length ≤ a₀ + w.length * l :=
        (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_left _ _)
      have h2 : e₅ / d ≤ DD (a₀ + w.length * l) (Θ w) :=
        (Nat.le_ceil _).trans ((Nat.cast_le.mpr (hN.trans h1)).trans (le_DD _ _))
      rw [div_le_iff₀ d0] at h2
      linarith)
  have notnil : ∀ u ∈ Cut, u ≠ [] := by
    intro u hu e
    have h1 := (hC u hu).2.1
    rw [e, List.length_nil, Nat.zero_mul, Nat.add_zero] at h1
    have h2 := mul_le_mul_of_nonneg_right dl D0.le
    have h3 : e₅ / (2 * DD a₀ (Θ [])) * DD a₀ (Θ []) = e₅ / 2 := by field_simp
    linarith
  have up : ∀ u ∈ Cut, d * DD (a₀ + u.length * l) (Θ u) ≤ e₄ := by
    intro u hu
    obtain ⟨v, y, e, h1, h2⟩ := last_letter (notnil u hu)
    have ns := not_le.mp ((hC u hu).2.2 v h1 h2)
    have hm := (hC u hu).1
    rw [e] at hm ⊢
    have g := last_growth Tr hCs ε1 (fun θ k g => (St θ k g).1)
      (fun θ θ' k g h => (Dc θ θ' k g h).2.1) hm
    calc _ ≤ d * (Cs ^ l * CD * DD (a₀ + v.length * l) (Θ v)) := mul_le_mul_of_nonneg_left g d0.le
      _ = Cs ^ l * CD * (d * DD (a₀ + v.length * l) (Θ v)) := by ring
      _ ≤ Cs ^ l * CD * e₅ := mul_le_mul_of_nonneg_left ns.le CL.le
      _ = e₄ := by rw [he₅]; exact mul_div_cancel₀ _ CL.ne'
  refine ⟨Cut, Θ, fun w => a₀ + w.length * l, b', Θ [], fun u hu => ⟨?_, a6.trans (Nat.le_add_right _ _),
    Tr.good u (hC u hu).1, up u hu, c1.trans (hC u hu).2.1⟩, fun u hu v hv huv => ?_, c3.trans hCs'⟩
  · have h1 := Tr.par u (hC u hu).1 [] List.nil_prefix
    have h2 := O.DD_ge (a₀ + ([] : List (ℝ × ℕ)).length * l) (Θ [])
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (Θ u - Θ []))
    linarith
  · obtain ⟨w, x, y, hxy, h1, h2⟩ := K3.split (fun w => e₅ ≤ d * DD (a₀ + w.length * l) (Θ w)) u v
      huv (hC u hu).2.1 (hC v hv).2.1 (hC u hu).2.2 (hC v hv).2.2
    have a := words_apart Tr hs1 ε2 Ap hS (hC u hu).1 (hC v hv).1 hxy h1 h2
    have b1 := mul_le_mul_of_nonneg_left (up u hu) (abs_nonneg (Θ u - Θ v))
    have b2 := mul_le_mul_of_nonneg_right a d0.le
    have b3 : cp * (s / 2) / e₄ * d ≤ |Θ u - Θ v| := by
      rw [div_mul_eq_mul_div, div_le_iff₀ he₄]; linarith
    exact (mul_le_mul_of_nonneg_right c2 d0.le).trans b3

end K5
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace K5

theorem copy (β κ s : ℝ) (hβ : 0 ≤ β) (hκ : 0 < κ) (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ η B₀ : ℝ, 0 < η ∧ 0 < B₀ ∧ ∃ j₀ t₀ : ℕ, ∀ (b : Bool) (l : ℕ) (R : Finset (ℝ × ℕ)), j₀ ≤ l →
    Even l → (∀ r ∈ R, IsPiece t₀ l r) →
    (∀ r ∈ R, ∀ r' ∈ R, dist (pt r.2 r.1) (pt r'.2 r'.1) ≤ η ∧
      dist (pt (r.2 + l) r.1) (pt r'.2 r'.1) ≤ η) → Sep s l R →
    B₀ * Real.exp (4 * (1 + β) * κ * l) < ∑ r ∈ R, lw β b l r.1 r.2 →
    ∃ c d₂ : ℝ, 0 < c ∧ 0 < d₂ ∧ ∀ d : ℝ, 0 < d → d ≤ d₂ → c * d ^ (-β) ≤ BB d := by
  obtain ⟨η, B₀, η0, hB, j₀, t₀, H⟩ := stopped β κ s hβ hκ hs hs1
  refine ⟨η, B₀, η0, hB, j₀, t₀, fun b l R h1 h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨e₄, d₁, cL, he₄, hd₁, hcL, Lo⟩ := L1.lower
  obtain ⟨C, hC, P⟩ := A5.TQ_prod 4
  obtain ⟨c, d₂, c0, hd₂, H⟩ := H b l R h1 h2 h3 h4 h5 h6 e₄ he₄
  have C0 : 0 < C := by linarith
  set r₀ := min 1 (c / 3) with hr₀
  have r00 : 0 < r₀ := lt_min one_pos (by positivity)
  refine ⟨r₀ * (cL / C * c ^ (1 + β)) * c / Real.pi, min d₂ (min d₁ 1), by positivity,
    lt_min hd₂ (lt_min hd₁ one_pos), fun d d0 dl => ?_⟩
  have dl1 : d ≤ d₁ := (dl.trans (min_le_right _ _)).trans (min_le_left _ _)
  have dl2 : d ≤ 1 := (dl.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨Cut, x, T, b', x₀, g1, g2, g3⟩ := H d d0 (dl.trans (min_le_left _ _))
  have key := V1.avg_lower (x₀ := x₀) d0 (r := r₀ * d) (by positivity)
    (by nlinarith [min_le_left 1 (c / 3)]) Cut x
    (fun u => cL / C * c ^ (1 + β) * d ^ (-(1 + β)) * Wt β b' (T u) (x u))
    (fun u hu => (g1 u hu).1) (fun u hu => ?_) (fun u hu v hv huv => ?_) (fun u hu θ' hθ' => ?_)
  · rw [← Finset.mul_sum, ← Finset.mul_sum] at key
    have e1 : d * d ^ (-(1 + β)) = d ^ (-β) := by
      nth_rewrite 1 [← Real.rpow_one d]
      rw [← Real.rpow_add d0]; congr 1; ring
    have dp : 0 < d ^ (-β) := Real.rpow_pos_of_pos d0 _
    have q0 : 0 < r₀ * (cL / C * c ^ (1 + β)) * d ^ (-β) := by positivity
    have := mul_le_mul_of_nonneg_left g3 q0.le
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    have e2 : r₀ * d * (cL / C * c ^ (1 + β) * d ^ (-(1 + β)) * ∑ u ∈ Cut, Wt β b' (T u) (x u)) =
        r₀ * (cL / C * c ^ (1 + β)) * d ^ (-β) * ∑ u ∈ Cut, Wt β b' (T u) (x u) := by
      rw [← e1]; ring
    rw [e2] at key
    linarith
  · have i0 : 0 < Iv (x u) := by have := (g1 u hu).2.2.1.1; unfold Iv; linarith
    have := A4.pf_pos b' 0 (T u) (x u) i0
    have := O.DD_pos (T u) (x u)
    unfold Wt; positivity
  · have := g2 u hu v hv huv
    have h7 : r₀ ≤ c / 3 := min_le_right _ _
    have : r₀ * d ≤ c / 3 * d := mul_le_mul_of_nonneg_right h7 d0.le
    nlinarith [mul_pos c0 d0]
  · obtain ⟨-, k6, gd, u1, u2⟩ := g1 u hu
    have D0 := O.DD_pos (T u) (x u)
    have L := Lo (x u) θ' d (T u) k6 gd d0 dl1 u1
      (hθ'.trans (by nlinarith [min_le_left 1 (c / 3)]))
    refine le_trans ?_ L
    have i0 : 0 < Iv (x u) := by have := gd.1; unfold Iv; linarith
    have p0 := A4.pf_pos b' 0 (T u) (x u) i0
    have P1 := (P (x u) (T u) gd).2 b'
    have w1 : c ^ (1 + β) * d ^ (-(1 + β)) ≤ DD (T u) (x u) ^ (1 + β) := by
      rw [Real.rpow_neg d0.le, ← div_eq_mul_inv, ← Real.div_rpow c0.le d0.le]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      rw [div_le_iff₀ d0]; linarith
    have w2 : DD (T u) (x u) ^ (1 + β) * DD (T u) (x u) ^ (-β) = DD (T u) (x u) := by
      rw [← Real.rpow_add D0, show 1 + β + -β = 1 by ring, Real.rpow_one]
    have n1 : 0 ≤ cL / C * Wt β b' (T u) (x u) := by unfold Wt; positivity
    calc cL / C * c ^ (1 + β) * d ^ (-(1 + β)) * Wt β b' (T u) (x u)
        = cL / C * Wt β b' (T u) (x u) * (c ^ (1 + β) * d ^ (-(1 + β))) := by ring
      _ ≤ cL / C * Wt β b' (T u) (x u) * DD (T u) (x u) ^ (1 + β) :=
          mul_le_mul_of_nonneg_left w1 n1
      _ = cL / C * F (T u) ^ 2 * (DD (T u) (x u) * pf b' 0 (T u) (x u)) := by
          unfold Wt
          linear_combination (cL / C * F (T u) ^ 2 * pf b' 0 (T u) (x u)) * w2
      _ ≤ cL / C * F (T u) ^ 2 * (C * TQ (T u) (x u)) :=
          mul_le_mul_of_nonneg_left P1 (by positivity)
      _ = cL * F (T u) ^ 2 * TQ (T u) (x u) := by field_simp

end K5
end QX
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

namespace QX
namespace K5

theorem target (β β' : ℝ) (hβ : 0 ≤ β) (hb : β < β')
    (H : ∀ d₁ : ℝ, 0 < d₁ → ∃ d : ℝ, 0 < d ∧ d ≤ d₁ ∧ d ^ (-β') ≤ BB d) :
    ∃ c d₂ : ℝ, 0 < c ∧ 0 < d₂ ∧ ∀ d : ℝ, 0 < d → d ≤ d₂ → c * d ^ (-β) ≤ BB d := by
  obtain ⟨κ, s, κ0, s0, s1, Lp⟩ := K2.loops β β' hβ hb H
  obtain ⟨η, B₀, η0, hB, j₀, t₀, Cp⟩ := copy β κ s hβ κ0 s0 s1
  obtain ⟨n, cl, hcl⟩ := K2.cells η η0
  obtain ⟨c, b, l, R, h1, h2, h3, h4, h5⟩ := Lp n cl t₀ j₀ B₀ hB.le
  refine Cp b l R h1 h2 (fun r hr => (h3 r hr).1) (fun r hr r' hr' => ?_) h4 h5
  have q1 := (h3 r hr).1.2.2 r.2 (by omega)
  have q2 := (h3 r hr).1.2.2 (r.2 + l) le_rfl
  have q3 := (h3 r' hr').1.2.2 r'.2 (by omega)
  exact ⟨hcl _ _ q1 q3 ((h3 r hr).2.1.trans (h3 r' hr').2.1.symm),
    hcl _ _ q2 q3 ((h3 r hr).2.2.trans (h3 r' hr').2.1.symm)⟩

end K5
end QX
end

section
open QWDouble (ah SW AW a2)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
noncomputable section
namespace QX
namespace R0

theorem moment2_eq (T : ℕ) : moment2 T = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (ah t - 1) := by
  unfold moment2
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [QWDouble.ah_eq, add_sub_cancel_left]

/-- `b` is a lower exponent of `BB` along some sequence -/
def LowExp (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ d₁ : ℝ, 0 < d₁ → ∃ d : ℝ, 0 < d ∧ d ≤ d₁ ∧ d ^ (-b) ≤ BB d

theorem low_one : LowExp 1 := by
  refine ⟨zero_le_one, fun d₁ h => ⟨d₁, h, le_rfl, ?_⟩⟩
  rw [Real.rpow_neg_one, ← one_div]
  exact V1.BB_ge_one h

theorem low_le {b : ℝ} (h : LowExp b) : b ≤ 4 := by
  by_contra hb
  rw [not_le] at hb
  obtain ⟨C, hC, H⟩ := V1.BB_le
  have C0 : 0 < C := by linarith
  obtain ⟨d, d0, d1, h1⟩ := h.2 (1 / (2 * C)) (by positivity)
  have dC : d * (2 * C) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at d1
  have d2 : d ≤ 1 := by nlinarith
  have h2 : d ^ (-(4 : ℝ)) ≤ d ^ (-b) :=
    Real.rpow_le_rpow_of_exponent_ge d0 d2 (by linarith)
  have h3 : d ^ (-(4 : ℝ)) = 1 / d ^ 4 := by
    rw [Real.rpow_neg d0.le, one_div]
    congr 1
    exact_mod_cast Real.rpow_natCast d 4
  have h4 := (h3.symm.le.trans h2).trans (h1.trans (H d d0 d2))
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h4
  have h5 : 0 < d ^ 3 := by positivity
  have h6 : d ^ 3 * (d * (2 * C)) ≤ d ^ 3 * 1 := mul_le_mul_of_nonneg_left dC h5.le
  nlinarith

/-- The exponent of `BB` is a limit. `α` is the upper limit. -/
theorem log_limit (H : ∀ β β' : ℝ, 0 ≤ β → β < β' →
      (∀ d₁ : ℝ, 0 < d₁ → ∃ d : ℝ, 0 < d ∧ d ≤ d₁ ∧ d ^ (-β') ≤ BB d) →
      ∃ c d₂ : ℝ, 0 < c ∧ 0 < d₂ ∧ ∀ d : ℝ, 0 < d → d ≤ d₂ → c * d ^ (-β) ≤ BB d) :
    ∃ α : ℝ, 1 ≤ α ∧ ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d ≤ d₀ →
      d ^ (-(α - ε)) ≤ BB d ∧ BB d ≤ d ^ (-(α + ε)) := by
  have bdd : BddAbove {b | LowExp b} := ⟨4, fun b hb => low_le hb⟩
  obtain ⟨α, hα⟩ : ∃ α, α = sSup {b | LowExp b} := ⟨_, rfl⟩
  have a1 : 1 ≤ α := by rw [hα]; exact le_csSup bdd low_one
  refine ⟨α, a1, fun ε e0 => ?_⟩
  have up : ∃ d₁ : ℝ, 0 < d₁ ∧ ∀ d : ℝ, 0 < d → d ≤ d₁ → BB d ≤ d ^ (-(α + ε)) := by
    by_contra hc
    have hl : LowExp (α + ε) := by
      refine ⟨by linarith, fun d₁ h1 => ?_⟩
      by_contra hn
      refine hc ⟨d₁, h1, fun d d0 d1 => ?_⟩
      by_contra hd
      exact hn ⟨d, d0, d1, (not_le.1 hd).le⟩
    have : α + ε ≤ α := by
      conv_rhs => rw [hα]
      exact le_csSup bdd hl
    linarith
  obtain ⟨d₁, h1, up⟩ := up
  obtain ⟨b', hb', hlt⟩ := exists_lt_of_lt_csSup ⟨1, low_one⟩
    (show max 0 (α - ε / 2) < sSup {b | LowExp b} by
      rw [← hα]; exact max_lt (by linarith) (by linarith))
  obtain ⟨c, d₂, c0, h2, low⟩ := H (max 0 (α - ε / 2)) b' (le_max_left _ _) hlt hb'.2
  refine ⟨min (min d₁ d₂) (min 1 (c ^ (2 / ε))),
    lt_min (lt_min h1 h2) (lt_min one_pos (Real.rpow_pos_of_pos c0 _)), fun d d0 hd => ?_⟩
  have hA := hd.trans (min_le_left _ _)
  have hB := hd.trans (min_le_right _ _)
  have d1 : d ≤ 1 := hB.trans (min_le_left _ _)
  refine ⟨?_, up d d0 (hA.trans (min_le_left _ _))⟩
  refine le_trans ?_ (low d d0 (hA.trans (min_le_right _ _)))
  have h3 : d ^ (ε / 2) ≤ c := by
    have h4 := Real.rpow_le_rpow d0.le (hB.trans (min_le_right _ _)) (by linarith : 0 ≤ ε / 2)
    rwa [← Real.rpow_mul c0.le, show 2 / ε * (ε / 2) = 1 by field_simp, Real.rpow_one] at h4
  have h5 : d ^ (-(α - ε)) ≤ d ^ (ε / 2 + -max 0 (α - ε / 2)) := by
    refine Real.rpow_le_rpow_of_exponent_ge d0 d1 ?_
    linarith [le_max_right 0 (α - ε / 2)]
  rw [Real.rpow_add d0] at h5
  exact h5.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos d0 _).le)

theorem SW_up (T : ℕ) (hT : 0 < T) : SW T ≤ Real.exp 1 * BB (1 / T) := by
  have T0 : (0 : ℝ) < T := by exact_mod_cast hT
  have s := V1.BB_sum (d := 1 / T) (by positivity)
  have h1 := s.sum_le_tsum (range (T + 1))
    fun t _ => mul_nonneg (Real.exp_pos _).le (QWDouble.ah_nonneg t)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le)
  rw [mul_sum, SW]
  refine sum_le_sum fun t ht => ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine le_mul_of_one_le_left (QWDouble.ah_nonneg t) (Real.one_le_exp ?_)
  have ht' : (t : ℝ) ≤ T := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 ht)
  have : 1 / (T : ℝ) * t ≤ 1 := by rw [one_div_mul_eq_div, div_le_one T0]; exact ht'
  linarith

theorem SW_low (T : ℕ) (hT : 1000 ≤ T) : BB (400 / T) ≤ 2 * SW T := by
  have T0 : (1000 : ℝ) ≤ T := by exact_mod_cast hT
  refine le_trans ?_ (QWDouble.AW_le T hT)
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 100 / T := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 / 10 := by rw [he, div_le_iff₀ (by linarith)]; linarith
  have ed : (400 : ℝ) / T = 4 * e := by rw [he]; ring
  rw [ed, ← he]
  have d0 : 0 < 4 * e := by linarith
  refine (V1.BB_sum d0).tsum_le_tsum (fun t => ?_)
    (QWDouble.ah_summable (r := 1 - e) (by linarith) (by linarith))
  refine mul_le_mul_of_nonneg_right ?_ (QWDouble.ah_nonneg t)
  rw [← V1.sq_exp_pow]
  have h1 : Real.exp (-(4 * e) / 2) ≤ 1 - e := by
    have h2 := Real.add_one_le_exp (2 * e)
    have h3 : Real.exp (-(4 * e) / 2) * Real.exp (2 * e) = 1 := by
      rw [← Real.exp_add, show -(4 * e) / 2 + 2 * e = 0 by ring, Real.exp_zero]
    have h4 := Real.exp_pos (-(4 * e) / 2)
    have h5 : Real.exp (-(4 * e) / 2) * (2 * e + 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h2 h4.le).trans h3.le
    by_contra hc
    rw [not_le] at hc
    have h6 : (1 - e) * (2 * e + 1) < Real.exp (-(4 * e) / 2) * (2 * e + 1) :=
      mul_lt_mul_of_pos_right hc (by linarith)
    nlinarith
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le h1 2) t

/-- Two-sided bound for the logarithm of the averaged moment. -/
theorem log_two (T : ℕ) (hT : 1000 ≤ T) (α ε : ℝ)
    (h1 : BB (1 / T) ≤ (1 / (T : ℝ)) ^ (-(α + ε)))
    (h2 : (400 / (T : ℝ)) ^ (-(α - ε)) ≤ BB (400 / T)) :
    Real.log (moment2 T) ≤ 1 + (α + ε - 1) * Real.log T ∧
    (α - ε) * (Real.log T - Real.log 400) - Real.log 10 ≤
      Real.log T + Real.log (moment2 T) := by
  have T1 : (1000 : ℝ) ≤ T := by exact_mod_cast hT
  have T0 : (0 : ℝ) < T := by linarith
  have m0 := QWDouble.moment_low T (by omega)
  have mp : 0 < moment2 T := by linarith
  have e := QWDouble.SW_eq T (by omega)
  have up := SW_up T (by omega)
  have lo := SW_low T hT
  have tm : 0 < (T : ℝ) * moment2 T := mul_pos T0 mp
  have tl : (T : ℝ) * (1 / 2) ≤ T * moment2 T := mul_le_mul_of_nonneg_left m0 T0.le
  constructor
  · have a1 : (T : ℝ) * moment2 T ≤ Real.exp 1 * (1 / (T : ℝ)) ^ (-(α + ε)) :=
      (by linarith : (T : ℝ) * moment2 T ≤ SW T).trans
        (up.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le))
    have p : 0 < (1 / (T : ℝ)) ^ (-(α + ε)) := Real.rpow_pos_of_pos (by positivity) _
    have a2 := Real.log_le_log tm a1
    rw [Real.log_mul T0.ne' mp.ne', Real.log_mul (Real.exp_pos 1).ne' p.ne', Real.log_exp,
      Real.log_rpow (by positivity), one_div, Real.log_inv] at a2
    linarith
  · have p : 0 < (400 / (T : ℝ)) ^ (-(α - ε)) := Real.rpow_pos_of_pos (by positivity) _
    have a1 : (400 / (T : ℝ)) ^ (-(α - ε)) ≤ 10 * (T * moment2 T) := by linarith
    have a2 := Real.log_le_log p a1
    rw [Real.log_mul (by norm_num) tm.ne', Real.log_mul T0.ne' mp.ne',
      Real.log_rpow (by positivity), Real.log_div (by norm_num) T0.ne'] at a2
    linarith

theorem tauber (α : ℝ) (hα : 1 ≤ α) (H : ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d →
      d ≤ d₀ → d ^ (-(α - ε)) ≤ BB d ∧ BB d ≤ d ^ (-(α + ε))) :
    Filter.Tendsto (fun T : ℕ => Real.log (moment2 T) / (2 * Real.log (T : ℝ)))
      Filter.atTop (nhds ((α - 1) / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε e0
  obtain ⟨d₀, hd, H⟩ := H ε e0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + |α - ε| * Real.log 400 + Real.log 10 := ⟨_, rfl⟩
  have l4 : 0 < Real.log 400 := Real.log_pos (by norm_num)
  have l10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hL : Filter.Tendsto (fun T : ℕ => Real.log (T : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1000, hL.eventually_gt_atTop (K / ε),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (400 / d₀)] with T hT hTL hTd
  have T1 : (1000 : ℝ) ≤ T := by exact_mod_cast hT
  have T0 : (0 : ℝ) < T := by linarith
  have L0 : 0 < Real.log T := Real.log_pos (by linarith)
  rw [div_lt_iff₀ e0] at hTL
  rw [div_le_iff₀ hd] at hTd
  have b4 : 400 / (T : ℝ) ≤ d₀ := by rw [div_le_iff₀ T0]; linarith
  have b1 : 1 / (T : ℝ) ≤ d₀ := by rw [div_le_iff₀ T0]; linarith
  obtain ⟨u, l⟩ := log_two T hT α ε (H _ (by positivity) b1).2 (H _ (by positivity) b4).1
  have k1 : (α - ε) * Real.log 400 ≤ |α - ε| * Real.log 400 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) l4.le
  have k2 : 0 ≤ |α - ε| * Real.log 400 := mul_nonneg (abs_nonneg _) l4.le
  have e : Real.log (moment2 T) / (2 * Real.log T) - (α - 1) / 2 =
      (Real.log (moment2 T) - (α - 1) * Real.log T) / (2 * Real.log T) := by
    field_simp
  rw [Real.dist_eq, e, abs_lt, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

end R0
end QX
end
end

section
open QWUpper (Mob QForm MM SS mix vec)
open QWDouble (TZ PZ tr N2 Tl PR PL den VV gP gM ah Bad Cov)
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset
namespace QX

/-! # Z. The final theorem -/
namespace Z

theorem main : MainStatement := by
  obtain ⟨α, h1, h⟩ := R0.log_limit K5.target
  exact ⟨(α - 1) / 2, R0.tauber α h1 h⟩

end Z
end QX
end

theorem OMA.solution : OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1.H1 := QX.Z.main
