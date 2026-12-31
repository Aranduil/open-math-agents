import OMAReductions.R_mo_507228_c2_R1_H1_R2
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- S. Patterson (@scottypotty62-sketch) with OpenAI Codex
-- https://github.com/scottypotty62-sketch/sun-consecutive-lcm/tree/5cb1ddcb2c376a087857f9a6ac4c162d8a0596f4
-- Selected and adapted from our December 29 modules under Apache-2.0.
-- SunReduction uses the short-prime and LCM lemmas of @yxchen-leo (PR 303083)
-- and factorial-cap and difference arguments of @para1lel (PR 318012).
-- The loss bound in SunDefects follows @yxchen-leo, note 2736946.

-- largereview/LongCore.lean
section
namespace SunLong


set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
structure Scale (k l : ℕ) : Prop where
  big : 12 ≤ l
  lo : 2^l ≤ k
  hi : k < 2^(l+1)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def costExponent (k : ℕ) := 2*((k-1)/4)
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def maxExponent (k : ℕ) := (7*k+19)/20
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def radix (l : ℕ) := 2^(l-4)
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def nd (k l : ℕ) := (maxExponent k+11+(l+1)+(l-4)-1)/(l-4)
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def timeExponent (k l : ℕ) := (l-4)*nd k l
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def period (k l : ℕ) := radix l ^ nd k l
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def reserve (k : ℕ) := (13*k+49)/50
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def edge (k : ℕ) := 49*k/100
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def delay (l : ℕ) := 2^(4*l-3)
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def precision (l : ℕ) := 2^(4*(l+1))
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def cutoff (l : ℕ) := 2^(42*l)
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def common (k : ℕ) := ((k-1)/2).factorial
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def index (k l : ℕ) := k/2-1-2^(l+1)/32

variable {k l : ℕ}

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem find_scale (h : 4096 ≤ k) : ∃ l, Scale k l := by
  let l := Nat.log 2 k
  have a : 2^l ≤ k := Nat.pow_log_le_self _ (by omega)
  have b : k < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have c : 12 ≤ l := by
    by_contra hc
    have e : 2^(l+1) ≤ 2^12 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨l,c,a,b⟩

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.hk (h : Scale k l) : 4096 ≤ k :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) h.big).trans h.lo

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.room (h : Scale k l) : 300*l+400 ≤ k := by
  refine le_trans ?_ h.lo
  have big := h.big
  clear h
  induction l,big using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.index_bounds (h : Scale k l) :
    (k-1)/4 ≤ index k l ∧ index k l ≤ (k-1)/2 := by
  have a := h.lo
  unfold index
  rw [pow_succ]
  have := h.hk
  omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.saving (h : Scale k l) :
    maxExponent k + 42*l + 14 ≤ costExponent k ∧ 2*costExponent k ≤ k := by
  have := h.room
  unfold costExponent maxExponent
  omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.radix_size (h : Scale k l) :
    2 ≤ radix l ∧ 2 * radix l ≤ (k-1)/4/2 + 1 ∧ radix l < k := by
  have b := h.big
  have c : 2 ≤ radix l :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ l-4 by omega)
  have e : 16 * radix l ≤ k := by
    calc
      _ = 2^(4+(l-4)) := (pow_add 2 4 (l-4)).symm
      _ = 2^l := by rw [Nat.add_sub_cancel' (by omega : 4 ≤ l)]
      _ ≤ _ := h.lo
  omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.time_bounds (h : Scale k l) :
    maxExponent k + 11+(l+1) ≤ timeExponent k l ∧
    100 * timeExponent k l ≤ 36*k := by
  have b := h.big
  have r := h.room
  have pos : 0 < l-4 := by omega
  have eq := Nat.div_add_mod (maxExponent k+11+(l+1)+(l-4)-1) (l-4)
  have md := Nat.mod_lt (maxExponent k+11+(l+1)+(l-4)-1) pos
  have e : maxExponent k+11+(l+1) ≤ timeExponent k l ∧
      timeExponent k l ≤ maxExponent k+11+(l+1)+(l-4)-1 := by
    unfold timeExponent nd
    omega
  unfold maxExponent at e ⊢
  omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.count (h : Scale k l) :
    0 < nd k l ∧ 200*nd k l ≤ 9*k ∧ timeExponent k l ≤ (k-1)/4 + (k-1)/4/2 := by
  obtain ⟨a,b⟩ := h.time_bounds
  have c := h.big
  have d := h.hk
  have e : 8*nd k l ≤ timeExponent k l :=
    Nat.mul_le_mul_right _ (by omega : 8 ≤ l-4)
  have pos : 0 < nd k l := by
    by_contra hn
    have z : nd k l = 0 := by omega
    unfold timeExponent at a
    rw [z,Nat.mul_zero] at a
    omega
  omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.free (h : Scale k l) (f : ℕ) (hf : 25*f ≤ 4*k) :
    2*(f + nd k l + 1) + 1 < k/2 ∧
    f + nd k l + 1 + k/42 + reserve k ≤ edge k := by
  have a := h.count.2.1
  have c := h.hk
  unfold reserve edge
  omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.period_pow (_h : Scale k l) : period k l = 2^timeExponent k l := by
  unfold period radix timeExponent
  rw [pow_mul]

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.time_lower (h : Scale k l) {V : ℕ} (hv : V ≤ 2^maxExponent k) :
    2000*k*V ≤ period k l := by
  calc
    _ ≤ (2^11 * 2^(l+1)) * 2^maxExponent k :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) h.hi.le) hv
    _ = 2^(maxExponent k+11+(l+1)) := by rw [← pow_add,← pow_add]; congr 1; omega
    _ ≤ _ := by rw [h.period_pow]; exact Nat.pow_le_pow_right (by decide) h.time_bounds.1

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.shrink (h : Scale k l) : 128 * delay l = precision l ∧ 127000 ≤ precision l := by
  have a := h.big
  constructor
  · change 2^7 * 2^(4*l-3) = 2^(4*(l+1))
    rw [← pow_add]
    congr 1
    omega
  · exact (show 127000 ≤ 2^17 by decide).trans
      (Nat.pow_le_pow_right (by decide) (show 17 ≤ 4*(l+1) by omega))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.exhaust (h : Scale k l) :
    l*(k-1) < costExponent k - 14 + (4*l-3) * reserve k := by
  have a := h.big
  have b := h.hk
  have c : k ≤ 4*reserve k := by unfold reserve; omega
  have d := Nat.mul_le_mul_right (4*reserve k-k) a
  have e : l*(4*reserve k-k) = 4*l*reserve k - l*k := by
    rw [Nat.mul_sub, Nat.mul_left_comm, ← Nat.mul_assoc]
  rw [e] at d
  have f := Nat.mul_le_mul_left l c
  rw [Nat.mul_left_comm l 4, ← Nat.mul_assoc] at f
  rw [Nat.sub_mul]
  have g := Nat.mul_le_mul_left l (Nat.sub_le k 1)
  have j : 12*(4*reserve k-k) + 3*reserve k + 14 < costExponent k + 12*(4*reserve k-k)*2 := by
    unfold reserve costExponent
    omega
  omega

end SunLong
end

-- largereview/LongFactor.lean
section
namespace SunLong
open Finset

variable {k l : ℕ}

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem even_factorial (n : ℕ) : 2^n * n.factorial ∣ (2*n).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    have a := ih.trans (Nat.factorial_dvd_factorial (Nat.le_succ _))
    rw [pow_succ,Nat.factorial_succ,
      show 2^n*2*((n+1)*n.factorial) = (2*n+2)*(2^n*n.factorial) by ring,
      Nat.mul_succ, Nat.factorial_succ (2*n+1)]
    exact Nat.mul_dvd_mul_left _ a

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem two_layers (w : ℕ) :
    2^(w+w/2)*(w/2).factorial ∣ (2*w).factorial := by
  have h := (even_factorial (w/2)).trans
    (Nat.factorial_dvd_factorial (by omega : 2*(w/2) ≤ w))
  rw [pow_add,Nat.mul_assoc]
  exact (Nat.mul_dvd_mul_left _ h).trans (even_factorial w)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.digit (h : Scale k l) {j a : ℕ} (hj : j ≤ nd k l)
    (ha : 0 < a) (ha' : a < 2*radix l) : a*(radix l)^j ∣ common k := by
  let w := (k-1)/4
  have ar := h.radix_size.2.1
  have one : a ∣ (w/2).factorial := Nat.dvd_factorial ha (by unfold w; omega)
  have up : radix l ^ j ∣ 2^(w+w/2) := by
    unfold radix
    rw [← pow_mul]
    exact pow_dvd_pow _ ((Nat.mul_le_mul_left _ hj).trans h.count.2.2)
  rw [Nat.mul_comm]
  exact (Nat.mul_dvd_mul up one).trans ((two_layers w).trans
    (Nat.factorial_dvd_factorial (by unfold w; omega : 2*w ≤ (k-1)/2)))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem factorial_tail (n m x : ℕ) (h : x ≤ n+1) : x^m ≤ (n+m).factorial := by
  induction m with
  | zero => rw [Nat.add_zero,pow_zero]; exact Nat.factorial_pos n
  | succ m ih =>
    rw [pow_succ', ← Nat.add_assoc, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.mass_low (h : Scale k l) : 2^(4*k) ≤ (k-1).factorial := by
  have a := h.hk
  let n := k-1-k/2
  calc
    _ ≤ 2^(10*(k/2)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^10)^(k/2) := pow_mul _ _ _
    _ ≤ (n+k/2).factorial := factorial_tail _ _ _ (by unfold n; omega)
    _ = _ := by rw [show n+k/2=k-1 by unfold n; omega]

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem square_pair (i j x : ℕ) (h : i+j ≤ 2*x) : i*j ≤ x*x := by
  have t := Nat.pow_le_pow_left h 2
  have ord (a b : ℕ) (ab : a ≤ b) : 4*(a*b) ≤ (a+b)^2 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ab
    rw [show (a+(a+d))^2 = 4*(a*(a+d))+d^2 by ring]
    exact Nat.le_add_right .. 
  have h₁ : 4*(i*j) ≤ (i+j)^2 := by
    rcases le_total i j with e|e
    · exact ord _ _ e
    · rw [Nat.mul_comm i j, Nat.add_comm]
      exact ord _ _ e
  rw [show (2*x)^2 = 4*(x*x) by ring] at t
  exact Nat.le_of_mul_le_mul_left (h₁.trans t) (by decide)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.mass_high (h : Scale k l) : (k-1).factorial ≤ 2^(l*(k-1)) := by
  have hi := h.hi
  rw [pow_succ] at hi
  let n := k-1
  let f := fun i : ℕ => i+1
  have r : (∏ i ∈ range n, f i) = n.factorial :=
    (Nat.factorial_eq_prod_range_add_one _).symm
  have s : (∏ i ∈ range n, f (n-1-i)) = n.factorial :=
    (prod_range_reflect f n).trans r
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  change n.factorial^2 ≤ (2^(l*n))^2
  rw [pow_two,← r]
  conv_lhs => rhs; rw [r, ← s]
  rw [← prod_mul_distrib]
  calc
    _ ≤ ∏ _i ∈ range n, (2^l)*(2^l) := by
      apply prod_le_prod'
      intro i hi'
      have t := mem_range.mp hi'
      apply square_pair
      unfold f
      unfold n at *
      omega
    _ = _ := by rw [prod_const,card_range,mul_pow, ← pow_mul,pow_two]

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem four_choose (d n : ℕ) (h : 4*d ≤ n) : 4^d ≤ n.choose d := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
      rw [← Nat.add_one_mul_choose_eq, pow_succ,
          show 4^d*4*(d+1) = (4*(d+1))*4^d by ring]
      exact Nat.mul_le_mul h (ih n (by omega))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem choose_toward {d n e : ℕ} (a : d ≤ e) (b : e ≤ n/2) :
    n.choose d ≤ n.choose e := by
  induction e, a using Nat.le_induction with
  | base => exact le_rfl
  | succ e _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def charge (k l : ℕ) :=
  let M := (k-1).factorial
  let j := index k l
  max (j.factorial*(k-1-j).factorial) (M/2^(M.factorization 2))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.charge_bound (h : Scale k l) : charge k l * 2^costExponent k ≤ (k-1).factorial := by
  let d := (k-1)/4
  let M := (k-1).factorial
  let j := index k l
  obtain ⟨left,right⟩ := h.index_bounds
  have hc : 2^costExponent k ≤ (k-1).choose j := by
    change 2^(2*d) ≤ _
    rw [pow_mul]
    exact (four_choose d (k-1) (by unfold d; omega)).trans (choose_toward left right)
  have f : 2^costExponent k ∣ M := by
    have b := even_factorial (costExponent k)
    exact (Nat.dvd_mul_right ..).trans (b.trans (Nat.factorial_dvd_factorial
      (by unfold costExponent; omega : 2*costExponent k ≤ k-1)))
  have r : costExponent k ≤ M.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp f
  change max (j.factorial*(k-1-j).factorial) (M/2^(M.factorization 2))*2^costExponent k ≤ M
  rw [Nat.mul_comm]
  rcases le_total (M/2^(M.factorization 2)) (j.factorial*(k-1-j).factorial) with t|t
  · rw [max_eq_left t]
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← Nat.mul_assoc,Nat.choose_mul_factorial_mul_factorial
      (show j ≤ k-1 by unfold j; omega)]
  · rw [max_eq_right t]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) r)).trans ?_
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _

end SunLong
end

-- lean/DivisorNets.lean
section
namespace SunNets

def Cover (X V W D : ℕ) : Prop :=
  ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ W*q →
    ∃ d : ℕ, 0 < d ∧ d ∣ D ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)

variable {X V W D : ℕ}

theorem one (X : ℕ) : Cover X 1 (X+1) 1 := by
  intro n q hq lo hi
  exact ⟨1, Nat.zero_lt_one, dvd_refl _, lo, by simpa using hi⟩

theorem stretch {u v : ℕ} (hx : 0 < X) (hu : 0 < u) (hv : 0 < v)
    (net : Cover X V W D) (join : X*(V*u) ≤ W*v) :
    Cover X (V*v) (W*u) (D*(u*v)) := by
  intro n q hq lo hi
  by_cases small : X*n ≤ W*(v*q)
  · rw [Nat.mul_assoc] at lo
    obtain ⟨d, hd, hdv, hlo, hhi⟩ := net n (v*q) (Nat.mul_pos hv hq) lo small
    refine ⟨d*v, Nat.mul_pos hd hv, Nat.mul_dvd_mul hdv (Nat.dvd_mul_left _ _), ?_, ?_⟩
    · rw [Nat.mul_assoc]; exact hlo
    · rw [Nat.mul_assoc d v q]; exact hhi
  · have lower : V*(u*q) ≤ n := by
      apply Nat.le_of_mul_le_mul_left _ hx
      calc
        X*(V*(u*q)) = X*(V*u)*q := by ac_rfl
        _ ≤ W*v*q := Nat.mul_le_mul_right q join
        _ = W*(v*q) := by ac_rfl
        _ ≤ X*n := by omega
    rw [Nat.mul_assoc W] at hi
    obtain ⟨d, hd, hdv, hlo, hhi⟩ := net n (u*q) (Nat.mul_pos hu hq) lower hi
    refine ⟨d*u, Nat.mul_pos hd hu, Nat.mul_dvd_mul hdv (Nat.dvd_mul_right _ _), ?_, ?_⟩
    · rw [Nat.mul_assoc]; exact hlo
    · rw [Nat.mul_assoc d u q]; exact hhi

def Chain (X : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Prop
  | [], U, V => U = 1 ∧ V = 1
  | (u,v)::ps, U, V =>
      ∃ a b, Chain X ps a b ∧ 0 < v ∧ v ≤ u ∧ X*(b*u) ≤ ((X+1)*a)*v ∧
        U = a*u ∧ V = b*v

theorem pairs {ps : List (ℕ × ℕ)} {U : ℕ} (hx : 0 < X) (c : Chain X ps U V) :
    Cover X V ((X+1)*U) (U*V) := by
  induction ps generalizing U V with
  | nil =>
    obtain ⟨rfl,rfl⟩ := c
    simpa using one X
  | cons d ps ih =>
    obtain ⟨u,v⟩ := d
    obtain ⟨a,b,cert,hv,hvu,join,rfl,rfl⟩ := c
    have h := stretch hx (Nat.lt_of_lt_of_le hv hvu) hv (ih cert) join
    rw [show (a*b)*(u*v) = a*u*(b*v) by ac_rfl, Nat.mul_assoc (X+1)] at h
    exact h

theorem factor {p : ℕ} (hx : 0 < X) (net : Cover X V W D)
    (hp : 0 < p) (join : X*(V*p) ≤ W) :
    Cover X V (W*p) (D*p) := by
  simpa only [Nat.mul_one] using
    stretch hx hp Nat.zero_lt_one net (by simpa only [Nat.mul_one] using join)

theorem powers (hx : 0 < X) (net : Cover X V W D) (join : X*(V*2) ≤ W)
    (t : ℕ) : Cover X V (W*2^t) (D*2^t) := by
  induction t with
  | zero => simpa using net
  | succ t ih =>
    have h1 : W ≤ W*2^t := Nat.le_mul_of_pos_right W (Nat.pow_pos (by decide))
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact factor hx ih (by decide) (join.trans h1)

theorem extend {m : ℕ} (hx : 0 < X) (net : Cover X V W D) (hm : 0 < m)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ m → X*(V*p) ≤ W) :
    Cover X V (W*m) (D*m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases eq : m = 1
    · simpa [eq] using net
    obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd eq
    have cap := smooth p hp dvd
    obtain ⟨r,rfl⟩ := dvd
    have hr : 0 < r := Nat.pos_of_ne_zero (by intro z; rw [z,Nat.mul_zero] at hm; omega)
    have lt : r < p*r := by
      simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hr
    have small := ih r lt hr (fun g hg hd => smooth g hg (hd.trans (Nat.dvd_mul_left _ _)))
    have wide : W ≤ W*r := Nat.le_mul_of_pos_right _ hr
    have h := factor hx small hp.pos (cap.trans wide)
    rw [show W*(p*r) = W*r*p by ac_rfl, show D*(p*r) = D*r*p by ac_rfl]
    exact h

theorem ratio {ps : List (ℕ × ℕ)} {U m t : ℕ}
    (hx : 0 < X) (chain : Chain X ps U V) (wide : X*(V*2) ≤ (X+1)*U)
    (hm : 0 < m) (smooth : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) :
    Cover X V ((X+1)*U*2^t*m) (U*V*2^t*m) := by
  apply extend hx (powers hx (pairs hx chain) wide t) hm
  intro p hp hd
  have v : X*V ≤ (X+1)*U := (Nat.mul_le_mul_left X
    (Nat.le_mul_of_pos_right V (by decide : 0 < 2))).trans wide
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul v (smooth p hp hd)

theorem addPoint {d : ℕ} (net : Cover X V W D) (hx : 0 < X)
    (hd : 0 < d) (dvd : d ∣ D) (join : X*d ≤ W) :
    Cover X V ((X+1)*d) D := by
  intro n q hq lo hi
  by_cases ok : X*n ≤ W*q
  · exact net _ _ hq lo ok
  refine ⟨d,hd,dvd,?_,by rwa [← Nat.mul_assoc]⟩
  apply Nat.le_of_mul_le_mul_left _ hx
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right q join).trans (by omega)

theorem start {d : ℕ} (X : ℕ) (hd : 0 < d) (dvd : d ∣ D) (low : d ≤ V) :
    Cover X V ((X+1)*d) D := by
  intro n q hq lo hi
  exact ⟨d,hd,dvd,(Nat.mul_le_mul_right q low).trans lo,by rwa [← Nat.mul_assoc]⟩

theorem cyclic {m t : ℕ} (hx : 0 < X) (net : Cover X V W D)
    (join : X*(V*2) ≤ W) (hm : 0 < m)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) :
    Cover X V (W*2^t*m) (D*2^t*m) := by
  apply extend hx (powers hx net join t) hm
  intro p hp hd
  have v : X*V ≤ W := (Nat.mul_le_mul_left X
    (Nat.le_mul_of_pos_right V (by decide : 0 < 2))).trans join
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul v (smooth p hp hd)

theorem reciprocal {n q : ℕ} (net : Cover X V W D)
    (hx : 0 < X) (hD : 0 < D) (hn : 0 < n)
    (lo : (X+1)*D*q ≤ W*n) (hi : V*(X*n) ≤ (X+1)*D*q) :
    ∃ a : ℕ, 0 < a ∧ a ∣ D ∧ a*q ≤ n ∧ X*n ≤ (X+1)*(a*q) := by
  have top : X*((X+1)*D*q) ≤ W*(X*n) := by
    rw [show W*(X*n) = X*(W*n) by ac_rfl]
    exact Nat.mul_le_mul_left _ lo
  obtain ⟨d,hd,dvd,h₁,h₂⟩ := net _ _ (Nat.mul_pos hx hn) hi top
  obtain ⟨a,rfl⟩ := dvd
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at hD; omega)
  refine ⟨a,ha,Nat.dvd_mul_left _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hx (Nat.mul_pos (Nat.succ_pos X) hd))
    exact (show X*((X+1)*d)*(a*q) = X*((X+1)*(d*a)*q) by ac_rfl).le.trans
      (h₂.trans (show (X+1)*(d*(X*n)) = X*((X+1)*d)*n by ac_rfl).le)
  · apply Nat.le_of_mul_le_mul_left _ hd
    exact h₁.trans (show (X+1)*(d*a)*q = d*((X+1)*(a*q)) by ac_rfl).le

end SunNets
end

-- lean/UnboundedNets.lean
section
namespace SunLadder
open SunNets

theorem gap (z : ℤ) :
    (z^2-5^2)*(z^2-14^2)*(z^2-23^2)*(z^2-24^2) =
    (z^2-2^2)*(z^2-16^2)*(z^2-21^2)*(z^2-25^2) + 1210809600 := by
  ring

def Band (p u v : ℕ) : Prop :=
  0 < v ∧ ∃ d, u = v+d ∧ p*d ≤ v ∧ v ≤ 2*p*d

private lemma join {p u v X V W : ℕ} (hp : 0 < p) (g : Band p u v)
    (ready : (p+1)*(X*V) ≤ p*W) : X*(V*u) ≤ W*v := by
  obtain ⟨hv,d,rfl,lo,hi⟩ := g
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    p*(X*(V*(v+d))) = (p*v+p*d)*(X*V) := by ring
    _ ≤ (p*v+v)*(X*V) := Nat.mul_le_mul_right _ (Nat.add_le_add_left lo _)
    _ = v*((p+1)*(X*V)) := by ring
    _ ≤ v*(p*W) := Nat.mul_le_mul_left _ ready
    _ = p*(W*v) := by ac_rfl

private lemma twice {p u v X V W : ℕ} (g : Band p u v)
    (ready : (p+1)*(X*V) ≤ p*W) :
    (p+2)*(X*(V*v*v)) ≤ p*(W*u*u) := by
  obtain ⟨hv,d,rfl,lo,hi⟩ := g
  have gain : (p+1)*(v*v) ≤ p*((v+d)*(v+d)) := by
    calc
      (p+1)*(v*v) = p*(v*v)+v*v := by ring
      _ ≤ p*(v*v)+(2*p*d)*v := Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
      _ ≤ p*(v*v)+(2*p*d)*v+p*(d*d) := Nat.le_add_right _ _
      _ = p*((v+d)*(v+d)) := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p+1 by omega)
  calc
    (p+1)*((p+2)*(X*(V*v*v))) = ((p+1)*(X*V))*((p+2)*(v*v)) := by ac_rfl
    _ ≤ (p*W)*((p+2)*(v*v)) := Nat.mul_le_mul_right _ ready
    _ = W*((p*(p+2))*(v*v)) := by ac_rfl
    _ ≤ W*((p*(p+2)+1)*(v*v)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    _ = (W*(p+1))*((p+1)*(v*v)) := by ring
    _ ≤ (W*(p+1))*(p*((v+d)*(v+d))) := Nat.mul_le_mul_left _ gain
    _ = (p+1)*(p*(W*(v+d)*(v+d))) := by ac_rfl

def prod (w : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | s, n+1 => prod w (s+1) n * w (s+1) * w (s+1)

def ladder (u v : ℕ → ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | s, n+1 => (u (s+1),v (s+1)) :: (u (s+1),v (s+1)) :: ladder u v (s+1) n

theorem build {e : ℕ} {u v : ℕ → ℕ}
    (bands : ∀ i, 0 < i → i ≤ e → Band (2^i) (u i) (v i))
    (s n : ℕ) (total : s+n=e) :
    Chain (2^e) (ladder u v s n) (prod u s n) (prod v s n) ∧
      (2^s+1)*(2^e*prod v s n) ≤ 2^s*((2^e+1)*prod u s n) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.add_zero] at total
    subst s
    exact ⟨⟨rfl,rfl⟩,by simp only [prod, Nat.mul_one]; exact le_of_eq (Nat.mul_comm _ _)⟩
  | succ n ih =>
    obtain ⟨hchain,ready⟩ := ih (s+1) (by omega)
    have g := bands (s+1) (by omega) (by omega)
    have first := join (Nat.pow_pos (by decide)) g ready
    have le : v (s+1) ≤ u (s+1) := by
      obtain ⟨_,d,eq,_⟩ := g
      exact eq ▸ Nat.le_add_right _ _
    have second : 2^e*(prod v (s+1) n*v (s+1)*u (s+1)) ≤
        ((2^e+1)*(prod u (s+1) n*u (s+1)))*v (s+1) := by
      calc
        _ = 2^e*(prod v (s+1) n*u (s+1))*v (s+1) := by ac_rfl
        _ ≤ ((2^e+1)*prod u (s+1) n*v (s+1))*u (s+1) := Nat.mul_le_mul first le
        _ = _ := by ac_rfl
    refine ⟨⟨_,_,⟨_,_,hchain,g.1,le,first,rfl,rfl⟩,g.1,le,second,rfl,rfl⟩,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    have gain := twice g ready
    rw [Nat.pow_succ] at gain
    simp only [prod]
    convert gain using 1 <;> ring

theorem universal {e t m : ℕ} {u v : ℕ → ℕ}
    (bands : ∀ i, 0 < i → i ≤ e → Band (2^i) (u i) (v i))
    (pos : 0 < m) (small : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) :
    let U := prod u 0 e
    let V := prod v 0 e
    Cover (2^e) V ((2^e+1)*U*2^t*m) (U*V*2^t*m) := by
  obtain ⟨list,wide⟩ := build bands 0 e (Nat.zero_add _)
  refine ratio (Nat.pow_pos (by decide)) list ?_ pos small
  rw [Nat.pow_zero, Nat.one_mul] at wide
  calc
    _ = (1+1)*(2^e*prod v 0 e) := by ring
    _ ≤ _ := wide

end SunLadder
end

-- largereview/TowerBands.lean
section
namespace SunTower


set_option maxHeartbeats 2000000 in
theorem byEight (b : ℕ) (P : ℕ → Prop)
    (init : ∀ n, b ≤ n → n < b+8 → P n)
    (next : ∀ n, b ≤ n → P n → P (n+8)) (n : ℕ) (hn : b ≤ n) : P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn' : n < b+8
    · exact init n hn hn'
    · have h₁ : b ≤ n-8 := by omega
      have h₂ := next (n-8) h₁ (ih (n-8) (by omega) h₁)
      rwa [Nat.sub_add_cancel (by omega : 8 ≤ n)] at h₂

set_option maxHeartbeats 2000000 in
def seat : ℕ → ℕ
  | 0 => 76
  | 1 => 83
  | 2 => 90
  | 3 => 98
  | 4 => 107
  | 5 => 117
  | 6 => 127
  | 7 => 139
  | n+8 => 2 * seat n

set_option maxHeartbeats 2000000 in
def q (s : ℕ) := seat (s-19)

set_option maxHeartbeats 2000000 in
theorem q_double {s : ℕ} (hs : 19 ≤ s) : q (s+8) = 2*q s := by
  unfold q
  rw [show s+8-19 = s-19+8 by omega, seat]

set_option maxHeartbeats 2000000 in
theorem spaced (s : ℕ) (hs : 44 ≤ s) : q s + 51 ≤ q (s+1) := by
  refine byEight 44 (fun n => q n + 51 ≤ q (n+1)) ?_ ?_ s hs
  · have base : ∀ i : Fin 8, q (44+i.val) + 51 ≤ q (44+i.val+1) := by decide +kernel
    intro n h₁ h₂
    have h := base ⟨n-44, by omega⟩
    simpa only [Nat.add_sub_cancel' h₁] using h
  · intro n hn ih
    rw [show n+8+1 = n+1+8 by omega, q_double (s:=n) (by omega),
      q_double (s:=n+1) (by omega)]
    omega

set_option maxHeartbeats 2000000 in
def C : ℕ := 1210809600

set_option maxHeartbeats 2000000 in
def up (z : ℕ) : ℕ := (z^2-5^2)*(z^2-14^2)*(z^2-23^2)*(z^2-24^2)
set_option maxHeartbeats 2000000 in
def dn (z : ℕ) : ℕ := (z^2-2^2)*(z^2-16^2)*(z^2-21^2)*(z^2-25^2)

set_option maxHeartbeats 2000000 in
theorem offset (z : ℕ) (hz : 25 ≤ z) : up z = dn z + C := by
  have e (a : ℕ) (ha : a ≤ 25) : ((z^2-a^2 : ℕ) : ℤ) = (z : ℤ)^2 - (a : ℤ)^2 := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left (le_trans ha hz) _)]
    push_cast
    rfl
  apply Int.ofNat_injective
  change ((up z : ℕ) : ℤ) = ((dn z + C : ℕ) : ℤ)
  unfold up dn C
  simp only [Nat.cast_mul,Nat.cast_add]
  rw [e 5 (by decide), e 14 (by decide), e 23 (by decide), e 24 (by decide),
      e 2 (by decide), e 16 (by decide), e 21 (by decide), e 25 (by decide)]
  exact SunLadder.gap z

set_option maxHeartbeats 2000000 in
theorem up_le (z : ℕ) : up z ≤ z^8 := by
  calc
    up z ≤ z^2*z^2*z^2*z^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le ..)
        (Nat.sub_le ..)) (Nat.sub_le ..)) (Nat.sub_le ..)
    _ = z^8 := by ring

set_option maxHeartbeats 2000000 in
theorem dn_double (z : ℕ) : 256*dn z ≤ dn (2*z) := by
  have e (a : ℕ) : 4*(z^2-a^2) ≤ (2*z)^2-a^2 := by
    rw [mul_pow]
    omega
  calc
    256*dn z = (4*(z^2-2^2))*(4*(z^2-16^2))*(4*(z^2-21^2))*(4*(z^2-25^2)) := by
      unfold dn
      ring
    _ ≤ dn (2*z) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (e 2) (e 16)) (e 21)) (e 25)

set_option maxHeartbeats 2000000 in
theorem seed_bounds (s : ℕ) (hs : 19 ≤ s) :
    25 ≤ q s ∧ 2^s*C ≤ dn (q s) ∧ q s ^ 8 ≤ 2*2^s*C := by
  refine byEight 19 (fun n => 25 ≤ q n ∧ 2^n*C ≤ dn (q n) ∧ q n ^ 8 ≤ 2*2^n*C) ?_ ?_ s hs
  · have base : ∀ i : Fin 8, 25 ≤ q (19+i.val) ∧ 2^(19+i.val)*C ≤ dn (q (19+i.val)) ∧
        q (19+i.val) ^ 8 ≤ 2*2^(19+i.val)*C := by decide +kernel
    intro n h₁ h₂
    have h := base ⟨n-19, by omega⟩
    simpa only [Nat.add_sub_cancel' h₁] using h
  · intro n hn ih
    obtain ⟨a,b,c⟩ := ih
    rw [q_double hn, pow_add, mul_pow]
    refine ⟨by omega, ?_, ?_⟩
    · calc
        _ = 256*(2^n*C) := by ring
        _ ≤ 256*dn (q n) := Nat.mul_le_mul_left _ b
        _ ≤ _ := dn_double _
    · calc
        _ ≤ 2^8*(2*2^n*C) := Nat.mul_le_mul_left _ c
        _ = _ := by ring

set_option maxHeartbeats 2000000 in
def x (s : ℕ) : ℕ :=
  [2,2,3,3,5,6,9,12,17,23,33,46,65,91,129,182,257,363,513].getD s 0

set_option maxHeartbeats 2000000 in
def u (s : ℕ) := if s ≤ 18 then (x s)^2 else up (q s)
set_option maxHeartbeats 2000000 in
def v (s : ℕ) := if s ≤ 18 then (x s)^2 - 1 else dn (q s)

set_option maxHeartbeats 2000000 in
theorem all_bounds (s : ℕ) (hs : 0 < s) :
    SunLadder.Band (2^s) (u s) (v s) ∧ 2^s ≤ v s ∧ v s ≤ u s ∧ u s ≤ 2^(s+33) := by
  have hp : 0 < 2^s := Nat.pow_pos (by decide)
  by_cases h : s ≤ 18
  · have init : ∀ i : Fin 19, 0 < i.val →
        u i.val = v i.val + 1 ∧ 2^i.val ≤ v i.val ∧ v i.val ≤ 2*2^i.val ∧
        u i.val ≤ 2^(i.val+33) := by decide +kernel
    obtain ⟨a,b,c,d⟩ := init ⟨s,by omega⟩ hs
    exact ⟨⟨hp.trans_le b, 1, a, by rw [Nat.mul_one]; exact b,
      by rw [Nat.mul_one]; exact c⟩, b, a ▸ (Nat.le_succ _), d⟩
  · simp only [u,v,if_neg h]
    obtain ⟨ql,b,ub⟩ := seed_bounds s (by omega)
    have a := offset _ ql
    have c := (up_le _).trans ub
    have e : 2^s ≤ dn (q s) := le_trans (by unfold C; omega : 2^s ≤ 2^s*C) b
    have d : dn (q s) ≤ up (q s) := by omega
    refine ⟨⟨hp.trans_le e, C, a, b, d.trans c⟩, e, d, c.trans ?_⟩
    rw [pow_add]
    calc
      _ = 2^s*(2*C) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (by decide)

set_option maxHeartbeats 2000000 in
theorem prod_right (w : ℕ → ℕ) (s n : ℕ) :
    SunLadder.prod w s (n+1) = SunLadder.prod w s n * w (s+n+1) * w (s+n+1) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change SunLadder.prod w (s+1) (n+1) * w (s+1) * w (s+1) =
      SunLadder.prod w (s+1) n * w (s+1) * w (s+1) * w (s+(n+1)+1) * w (s+(n+1)+1)
    rw [ih,show s+1+n+1 = s+(n+1)+1 by omega]
    ac_rfl

set_option maxHeartbeats 2000000 in
def U (e : ℕ) := SunLadder.prod u 0 e
set_option maxHeartbeats 2000000 in
def V (e : ℕ) := SunLadder.prod v 0 e

set_option maxHeartbeats 2000000 in
theorem U_right (e : ℕ) : U (e+1) = U e * u (e+1) * u (e+1) := by
  simp only [U,prod_right,Nat.zero_add]

set_option maxHeartbeats 2000000 in
theorem V_right (e : ℕ) : V (e+1) = V e * v (e+1) * v (e+1) := by
  simp only [V,prod_right,Nat.zero_add]

set_option maxHeartbeats 2000000 in
theorem size (e : ℕ) : 2^e ≤ V e ∧ V e ≤ U e ∧ U e ≤ 2^(e*(e+67)) := by
  induction e with
  | zero => decide +kernel
  | succ e ih =>
    obtain ⟨a,b,c⟩ := ih
    obtain ⟨_,d,f,g⟩ := all_bounds (e+1) (by omega)
    have epos : 1 ≤ V e := le_trans (Nat.pow_pos (by decide : 0 < 2)) a
    have vpos : 1 ≤ v (e+1) := le_trans (Nat.pow_pos (by decide : 0 < 2)) d
    rw [V_right,U_right]
    refine ⟨?_, Nat.mul_le_mul (Nat.mul_le_mul b f) f, ?_⟩
    · have lo := Nat.mul_le_mul (Nat.mul_le_mul epos vpos) d
      simpa only [Nat.one_mul] using lo
    · calc
        _ ≤ 2^(e*(e+67)) * 2^(e+1+33) * 2^(e+1+33) := Nat.mul_le_mul (Nat.mul_le_mul c g) g
        _ = _ := by rw [← pow_add,← pow_add]; congr 1; ring

end SunTower
end

-- largereview/TowerPrefix.lean
section
namespace SunTower


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem start_packed : U 44 * V 44 ∣ Nat.factorial 2570 := by
  apply Nat.dvd_of_mod_eq_zero
  decide +kernel

end SunTower
end

-- largereview/TowerPack.lean
section
namespace SunTower


set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem grow {A n m : ℕ} (h : A ∣ n.factorial) (lt : n < m) :
    A*m ∣ m.factorial := by
  cases m with
  | zero => omega
  | succ b =>
    rw [Nat.factorial_succ, Nat.mul_comm]
    exact Nat.mul_dvd_mul_left _ (h.trans (Nat.factorial_dvd_factorial (by omega)))

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem split_square {z a : ℕ} (h : a ≤ z) : z^2-a^2 = (z-a)*(z+a) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem rearrange (A a b c d e f g h i j k l m n o p : ℕ) :
    A * ((g*j)*(f*k)*(c*n)*(b*o) * ((h*i)*(e*l)*(d*m)*(a*p))) =
    A*a*b*c*d*e*f*g*h*i*j*k*l*m*n*o*p := by ring

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem interval {z n : ℕ} (h : n+26 ≤ z) :
    n.factorial * (up z * dn z) ∣ (z+25).factorial := by
  unfold up dn
  rw [split_square (show 5 ≤ z by omega), split_square (show 14 ≤ z by omega),
    split_square (show 23 ≤ z by omega), split_square (show 24 ≤ z by omega),
    split_square (show 2 ≤ z by omega), split_square (show 16 ≤ z by omega),
    split_square (show 21 ≤ z by omega), split_square (show 25 ≤ z by omega)]
  rw [rearrange]
  refine grow (n:=z+24) ?_ (by omega)
  refine grow (n:=z+23) ?_ (by omega)
  refine grow (n:=z+21) ?_ (by omega)
  refine grow (n:=z+16) ?_ (by omega)
  refine grow (n:=z+14) ?_ (by omega)
  refine grow (n:=z+5) ?_ (by omega)
  refine grow (n:=z+2) ?_ (by omega)
  refine grow (n:=z-2) ?_ (by omega)
  refine grow (n:=z-5) ?_ (by omega)
  refine grow (n:=z-14) ?_ (by omega)
  refine grow (n:=z-16) ?_ (by omega)
  refine grow (n:=z-21) ?_ (by omega)
  refine grow (n:=z-23) ?_ (by omega)
  refine grow (n:=z-24) ?_ (by omega)
  refine grow (n:=z-25) ?_ (by omega)
  refine grow (n:=n) ?_ (by omega)
  exact dvd_refl _

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem step_rearrange {A B c d : ℕ} (a b : ℕ) (h : A*B ∣ c*(d*d)) :
    A*a*a*(B*b*b) ∣ c*(d*(a*b)*(d*(a*b))) := by
  rw [show A*a*a*(B*b*b) = A*B*((a*b)*(a*b)) by ring,
      show c*(d*(a*b)*(d*(a*b))) = c*(d*d)*((a*b)*(a*b)) by ring]
  exact Nat.mul_dvd_mul_right h _

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem packed (e : ℕ) (he : 44 ≤ e) :
    U e * V e ∣ (Nat.factorial 2570) * ((q e + 25).factorial * (q e + 25).factorial) := by
  induction e, he using Nat.le_induction with
  | base => exact start_packed.trans (Nat.dvd_mul_right ..)
  | succ n hn ih =>
    have sep := spaced n hn
    have grow₁ : (q n+25).factorial * (u (n+1)*v (n+1)) ∣ (q (n+1)+25).factorial := by
      simp only [u,v,if_neg (show ¬ n+1 ≤ 18 by omega)]
      exact interval (by omega)
    rw [U_right,V_right]
    refine dvd_trans ?_ (Nat.mul_dvd_mul_left (Nat.factorial 2570) (Nat.mul_dvd_mul grow₁ grow₁))
    exact step_rearrange _ _ ih

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem twos (t : ℕ) : 2^t ∣ (2*t).factorial := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ, Nat.mul_succ]
    have dd : 2 ∣ 2*t+2 := ⟨t+1, by omega⟩
    exact (Nat.mul_dvd_mul_left _ dd).trans (grow ih (by omega))

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem budget (e t : ℕ) (he : 44 ≤ e) :
    U e * V e * 2^t ∣ (2570+((q e+25)+(q e+25))+2*t).factorial := by
  have pair := Nat.factorial_mul_factorial_dvd_factorial_add (q e+25) (q e+25)
  have full := (packed e he).trans ((Nat.mul_dvd_mul_left _ pair).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add ..))
  exact (Nat.mul_dvd_mul full (twos t)).trans (Nat.factorial_mul_factorial_dvd_factorial_add ..)

end SunTower
end

-- largereview/TowerBounds.lean
section
namespace SunTower


set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem q_four {s : ℕ} (h : 44 ≤ s) : q (s+4) ≤ 2 * q s := by
  have a := spaced (s+4) (by omega)
  have b := spaced (s+5) (by omega)
  have c := spaced (s+6) (by omega)
  have d := spaced (s+7) (by omega)
  rw [← q_double (by omega : 19 ≤ s)]
  have move (j : ℕ) (h : q j+51 ≤ q (j+1)) : q j ≤ q (j+1) :=
    (Nat.le_add_right (q j) _).trans h
  exact (move _ a).trans ((move _ b).trans ((move _ c).trans (move _ d)))

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
def cost (l : ℕ) := 2570+((q (4*(l+1))+25)+(q (4*(l+1))+25))+2*(l+1)

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem cost_bound (l : ℕ) (hl : 15 ≤ l) : 2*(cost l+1) ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have h := q_four (s:=4*(n+1)) (by omega)
    rw [pow_succ]
    unfold cost at *
    rw [show 4*(n+1+1) = 4*(n+1)+4 by omega]
    omega

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem exponent_bound (l : ℕ) (hl : 15 ≤ l) :
    4*(l+1)*(4*(l+1)+67)*20 ≤ 7*2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have twice (e : ℕ) (he : 64 ≤ e) : (e+4)*(e+4+67) ≤ e*(e+67)*2 := by
      rw [show (e+4)*(e+4+67) = e*e + 75*e + 284 by ring,
          show e*(e+67)*2 = 2*(e*e) + 134*e by ring]
      omega
    have d := twice (4*(n+1)) (by omega)
    rw [pow_succ, show 4*(n+1+1) = 4*(n+1)+4 by omega]
    refine (Nat.mul_le_mul_right 20 d).trans ?_
    rw [Nat.mul_right_comm _ 2 20, ← Nat.mul_assoc 7]
    exact Nat.mul_le_mul_right _ ih

end SunTower
end

-- lean/DyadicNets.lean
section
namespace SunDyadic
open SunNets


set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def embed : ℕ → List ℕ → Bool
  | _, [] => true
  | k, a :: as => decide (0 < a ∧ a ≤ k) && embed (a-1) as

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def volume : List ℕ → ℕ
  | [] => 1
  | a :: as => a * volume as

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem embeds {ds : List ℕ} {k : ℕ} (h : embed k ds = true) :
    volume ds ∣ k.factorial := by
  induction ds generalizing k with
  | nil => exact one_dvd _
  | cons a ds ih =>
    simp only [embed, Bool.and_eq_true, decide_eq_true_eq] at h
    have hd := Nat.mul_dvd_mul (dvd_refl a) (ih h.2)
    rw [Nat.mul_factorial_pred (Nat.ne_of_gt h.1.1)] at hd
    exact hd.trans (Nat.factorial_dvd_factorial h.1.2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def upper : List ℕ → ℕ
  | [] => 1
  | x :: ds => upper ds * (x*x)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def lower : List ℕ → ℕ
  | [] => 1
  | x :: ds => lower ds * (x*x-1)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def valid (X : ℕ) : List ℕ → Bool
  | [] => true
  | x :: ds => decide (0 < x*x-1 ∧
      X*(lower ds*(x*x)) ≤ ((X+1)*upper ds)*(x*x-1)) && valid X ds

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem chain {ds : List ℕ} {X : ℕ} (h : valid X ds = true) :
    Chain X (ds.map (fun x => (x*x,x*x-1))) (upper ds) (lower ds) := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons x ds ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_,_,ih h.2,h.1.1,Nat.sub_le _ _,h.1.2,rfl,rfl⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def Certified (K t : ℕ) (xs : List ℕ) : Prop :=
  let X := 2^(4*t)
  let U := upper xs
  let V := lower xs
  X ≤ V ∧ V ≤ U ∧ U^20 ≤ 2^(7*K) ∧
    U*V*2^t ∣ ((K-1)/2).factorial ∧
    ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) →
      Cover X V ((X+1)*U*2^t*m) (U*V*2^t*m)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def dataCheck (K t : ℕ) (xs ys : List ℕ) : Bool :=
  let X := 2^(4*t)
  let U := upper xs
  let V := lower xs
  valid X xs && embed ((K-1)/2) ys &&
    decide (X ≤ V ∧ V ≤ U ∧ U^20 ≤ 2^(7*K) ∧ X*(V*2) ≤ (X+1)*U ∧
      volume ys % (U*V*2^t) = 0)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem certify {K t : ℕ} {xs ys : List ℕ} (h : dataCheck K t xs ys = true) :
    Certified K t xs := by
  simp only [dataCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨c,e⟩,a,b,d,w,r⟩ := h
  refine ⟨a,b,d,(Nat.dvd_of_mod_eq_zero r).trans (embeds e),?_⟩
  intro m hm smooth
  exact ratio (Nat.pow_pos (by decide)) (chain c) w hm smooth

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def xs4096 : List ℕ := [
    2, 2, 3, 3, 4, 5, 7, 9, 12, 17, 24, 33, 46, 65, 92, 130, 183, 259, 366, 517, 730, 1035, 1456,
    2059, 2911, 4117, 5823, 8225, 11628, 16435, 23218, 32829, 46435, 65649, 92825, 131236,
    185628, 262449, 371219, 524636, 741855, 1049257, 1483459, 2097971, 2966925, 4195541,
    5933186, 8390625, 11867379, 16778874, 23728537, 33555599, 47455330, 67109824]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def ys4096 : List ℕ := [
    2047, 2046, 2044, 2043, 2041, 2040, 2037, 2035, 2033, 2032, 2030, 2028, 2025, 2024, 2023,
    2022, 2021, 2020, 2019, 2016, 2015, 2013, 2012, 2010, 2009, 2008, 2007, 2006, 2005, 2004,
    2002, 2001, 2000, 1998, 1996, 1995, 1992, 1991, 1990, 1989, 1988, 1986, 1984, 1981, 1980,
    1978, 1976, 1975, 1974, 1972, 1971, 1970, 1969, 1968, 1967, 1965, 1963, 1962, 1960, 1958,
    1957, 1956, 1955, 1953, 1952, 1950, 1947, 1944, 1943, 1941, 1940, 1939, 1938, 1937, 1936,
    1935, 1932, 1929, 1928, 1927, 1925, 1924, 1923, 1922, 1920, 1919, 1918, 1917, 1916, 1914,
    1912, 1911, 1910, 1909, 1905, 1904, 1903, 1902, 1900, 1899, 1898, 1896, 1892, 1891, 1890,
    1888, 1887, 1886, 1885, 1883, 1881, 1880, 1878, 1876, 1875, 1872, 1870, 1869, 1865, 1864,
    1863, 1862, 1860, 1859, 1856, 1853, 1851, 1850, 1849, 1848, 1846, 1845, 1843, 1841, 1840,
    1839, 1837, 1836, 1835, 1834, 1833, 1832, 1830, 1828, 1827, 1826, 1825, 1824, 1820, 1818,
    1817, 1816, 1815, 1813, 1810, 1809, 1806, 1805, 1804, 1800, 1799, 1794, 1793, 1792, 1791,
    1790, 1788, 1786, 1785, 1781, 1779, 1778, 1775, 1773, 1771, 1769, 1768, 1765, 1763, 1761,
    1758, 1757, 1750, 1746, 1745, 1744, 1743, 1742, 1739, 1738, 1736, 1732, 1731, 1730, 1729,
    1720, 1717, 1713, 1704, 1703, 1698, 1692, 1687, 1685, 1681, 1673, 1662, 1659, 1649, 1645,
    1644, 1635, 1633, 1630, 1629, 1625, 1614, 1611, 1603, 1598, 1578, 1577, 1576, 1562, 1557,
    1552, 1551, 1526, 1517, 1507, 1506, 1504, 1501, 1497, 1491, 1468, 1465, 1457, 1455, 1448,
    1446, 1432, 1420, 1417, 1412, 1410, 1396, 1384, 1379, 1374, 1371, 1369, 1363, 1358, 1349,
    1345, 1315, 1308, 1294, 1286, 1267, 1253, 1211, 1205, 1199, 1174, 1172, 1159, 1147, 1145,
    1090, 1074, 1038, 998, 981, 961, 916, 914, 879, 865, 587, 499]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem block4096 : Certified 4096 13 xs4096 :=
  certify (ys := ys4096) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def xs8192 : List ℕ := [
    2, 2, 3, 3, 4, 5, 7, 9, 12, 17, 24, 33, 46, 65, 92, 130, 183, 258, 365, 515, 728, 1029, 1455,
    2056, 2911, 4108, 5809, 8205, 11604, 16409, 23206, 32806, 46413, 65591, 92746, 131165,
    185459, 262255, 370904, 524437, 741614, 1048761, 1483147, 2097489, 2966327, 4194882,
    5932388, 8389535, 11864369, 16778874, 23728537, 33555977, 47455330, 67112735, 94909386,
    134224759, 189815200, 268438849]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def ys8192 : List ℕ := [
    4095, 4092, 4089, 4088, 4087, 4086, 4085, 4082, 4081, 4080, 4076, 4075, 4074, 4072, 4071,
    4070, 4069, 4068, 4067, 4066, 4065, 4064, 4061, 4060, 4059, 4056, 4053, 4050, 4048, 4047,
    4046, 4044, 4043, 4042, 4041, 4040, 4037, 4036, 4035, 4033, 4032, 4031, 4030, 4029, 4028,
    4026, 4025, 4023, 4020, 4018, 4017, 4016, 4015, 4014, 4012, 4011, 4010, 4009, 4008, 4004,
    4002, 4000, 3999, 3996, 3995, 3993, 3992, 3990, 3987, 3984, 3983, 3982, 3980, 3978, 3977,
    3976, 3975, 3973, 3971, 3970, 3969, 3968, 3965, 3963, 3962, 3960, 3959, 3956, 3955, 3953,
    3952, 3950, 3948, 3945, 3942, 3940, 3939, 3938, 3937, 3936, 3934, 3930, 3928, 3927, 3925,
    3924, 3922, 3920, 3918, 3914, 3913, 3912, 3910, 3909, 3906, 3905, 3904, 3901, 3900, 3899,
    3894, 3893, 3890, 3888, 3887, 3885, 3883, 3880, 3879, 3878, 3875, 3872, 3871, 3870, 3868,
    3864, 3861, 3859, 3858, 3855, 3852, 3850, 3849, 3848, 3846, 3843, 3841, 3840, 3839, 3838,
    3836, 3835, 3834, 3831, 3829, 3825, 3822, 3820, 3818, 3817, 3815, 3811, 3810, 3809, 3808,
    3801, 3799, 3792, 3784, 3781, 3776, 3774, 3773, 3772, 3768, 3766, 3765, 3764, 3759, 3757,
    3748, 3744, 3737, 3731, 3730, 3721, 3718, 3717, 3715, 3714, 3711, 3708, 3707, 3706, 3699,
    3698, 3688, 3683, 3682, 3679, 3678, 3668, 3661, 3656, 3653, 3644, 3638, 3636, 3635, 3632,
    3629, 3628, 3606, 3605, 3598, 3597, 3582, 3558, 3545, 3544, 3537, 3524, 3522, 3516, 3502,
    3497, 3490, 3488, 3470, 3459, 3436, 3405, 3399, 3396, 3387, 3383, 3379, 3362, 3357, 3351,
    3349, 3341, 3296, 3292, 3284, 3282, 3270, 3265, 3261, 3247, 3239, 3228, 3223, 3205, 3199,
    3193, 3184, 3178, 3141, 3138, 3113, 3101, 3084, 3065, 3034, 3027, 2985, 2972, 2965, 2935,
    2923, 2908, 2901, 2836, 2830, 2827, 2823, 2792, 2779, 2735, 2723, 2669, 2643, 2642, 2615,
    2570, 2564, 2554, 2547, 2463, 2348, 2329, 2313, 2127, 2056, 2018, 1418]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem block8192 : Certified 8192 14 xs8192 :=
  certify (ys := ys8192) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def xs16384 : List ℕ := [
    2, 2, 3, 3, 4, 5, 7, 9, 12, 17, 24, 33, 46, 65, 92, 130, 183, 258, 364, 514, 726, 1026, 1450,
    2050, 2899, 4101, 5796, 8196, 11591, 16392, 23183, 32781, 46358, 65555, 92714, 131104,
    185416, 262183, 370786, 524364, 741573, 1048711, 1483028, 2097278, 2965988, 4194406,
    5931760, 8388785, 11863450, 16777517, 23726781, 33554768, 47453511, 67109184, 94906614,
    134218157, 189813212, 268436224, 379626559, 536871100, 759250469, 1073742201]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def ys16384 : List ℕ := [
    8190, 8188, 8184, 8183, 8181, 8180, 8178, 8177, 8176, 8175, 8174, 8173, 8172, 8170, 8169,
    8166, 8165, 8164, 8162, 8160, 8159, 8154, 8153, 8151, 8150, 8148, 8144, 8142, 8141, 8140,
    8138, 8137, 8135, 8134, 8132, 8131, 8129, 8128, 8127, 8126, 8125, 8122, 8120, 8119, 8118,
    8113, 8112, 8109, 8107, 8103, 8100, 8099, 8096, 8092, 8091, 8088, 8086, 8085, 8084, 8083,
    8082, 8075, 8073, 8068, 8067, 8064, 8062, 8061, 8060, 8058, 8056, 8055, 8052, 8051, 8050,
    8046, 8041, 8040, 8037, 8036, 8034, 8032, 8030, 8029, 8028, 8024, 8019, 8018, 8016, 8013,
    8012, 8008, 8007, 8004, 8003, 8001, 8000, 7999, 7998, 7997, 7995, 7992, 7990, 7988, 7987,
    7986, 7984, 7982, 7980, 7976, 7975, 7974, 7973, 7968, 7967, 7966, 7959, 7958, 7957, 7956,
    7955, 7954, 7953, 7950, 7947, 7946, 7945, 7943, 7940, 7939, 7938, 7936, 7935, 7930, 7929,
    7925, 7917, 7912, 7911, 7904, 7902, 7900, 7898, 7897, 7896, 7895, 7891, 7890, 7889, 7888,
    7887, 7885, 7884, 7875, 7874, 7872, 7871, 7869, 7866, 7861, 7857, 7852, 7840, 7839, 7836,
    7830, 7828, 7825, 7820, 7819, 7813, 7808, 7807, 7806, 7805, 7803, 7787, 7785, 7782, 7781,
    7780, 7775, 7774, 7772, 7769, 7766, 7751, 7748, 7747, 7742, 7735, 7734, 7731, 7713, 7712,
    7711, 7710, 7701, 7698, 7679, 7675, 7672, 7662, 7648, 7647, 7633, 7627, 7620, 7618, 7612,
    7609, 7601, 7599, 7592, 7582, 7563, 7550, 7544, 7531, 7514, 7513, 7492, 7471, 7465, 7453,
    7450, 7444, 7442, 7439, 7432, 7430, 7409, 7399, 7390, 7389, 7368, 7361, 7359, 7352, 7323,
    7312, 7311, 7301, 7295, 7278, 7268, 7255, 7199, 7184, 7157, 7136, 7132, 7088, 7086, 7064,
    7061, 7048, 7026, 6995, 6835, 6830, 6807, 6749, 6702, 6609, 6582, 6568, 6508, 6487, 6485,
    6445, 6443, 6433, 6415, 6243, 6181, 6147, 6103, 6009, 5941, 5905, 5837, 5836, 5767, 5759,
    5619, 5596, 5485, 5468, 5464, 5349, 5342, 5161, 5156, 4927, 4874, 4781, 4724, 4667, 4589,
    4538, 4406, 4388, 4098, 3746, 3543, 3291, 2437, 2203, 2194, 1873]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem block16384 : Certified 16384 15 xs16384 :=
  certify (ys := ys16384) (by decide +kernel)

end SunDyadic
end

-- largereview/SunTower.lean
section
namespace SunTower

open SunNets

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
def Good (k t A B : ℕ) : Prop :=
  let X := 2^(4*t)
  X ≤ B ∧ B ≤ A ∧ A^20 ≤ 2^(7*k) ∧ A*B*2^t ∣ ((k-1)/2).factorial ∧
    ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) →
      Cover X B ((X+1)*A*2^t*m) (A*B*2^t*m)

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem good_mono {k K t A B : ℕ} (hk : K ≤ k) (h : Good K t A B) : Good k t A B := by
  obtain ⟨a,b,c,d,f⟩ := h
  exact ⟨a,b,c.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    d.trans (Nat.factorial_dvd_factorial (by omega)), f⟩

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem good_large {k l : ℕ} (hl : 15 ≤ l) (hk : 2^l ≤ k) :
    Good k (l+1) (U (4*(l+1))) (V (4*(l+1))) := by
  let e := 4*(l+1)
  obtain ⟨a,b,c⟩ := size e
  refine ⟨a, b, ?_, ?_, ?_⟩
  · refine (Nat.pow_le_pow_left c 20).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      ((exponent_bound l hl).trans (Nat.mul_le_mul_left 7 hk))
  · have le : cost l ≤ (k-1)/2 := by
      have h := cost_bound l hl
      omega
    exact (budget e (l+1) (by unfold e; omega)).trans (Nat.factorial_dvd_factorial le)
  · intro m hm smooth
    exact SunLadder.universal (u:=u) (v:=v) (e:=e) (fun i hi _ =>
      (all_bounds i hi).1) hm smooth

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem good_dyadic {K t : ℕ} {xs : List ℕ} (h : SunDyadic.Certified K t xs) :
    ∃ A B, Good K t A B := ⟨SunDyadic.upper xs, SunDyadic.lower xs, h⟩

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem blocks (l : ℕ) (hl : 12 ≤ l) : ∃ A B, Good (2^l) (l+1) A B := by
  by_cases h : 15 ≤ l
  · exact ⟨_,_,good_large h le_rfl⟩
  · have cases : l = 12 ∨ l = 13 ∨ l = 14 := by omega
    rcases cases with rfl|rfl|rfl
    · exact good_dyadic SunDyadic.block4096
    · exact good_dyadic SunDyadic.block8192
    · exact good_dyadic SunDyadic.block16384

set_option maxHeartbeats 350000 in
set_option maxRecDepth 6000 in
theorem certified {k ell : ℕ} (he : 12 ≤ ell) (hk : 2^ell ≤ k) :
    let t := ell+1
    let X := 2^(4*t)
    ∃ U V : ℕ, X ≤ V ∧ V ≤ U ∧ U^20 ≤ 2^(7*k) ∧ U*V*2^t ∣ ((k-1)/2).factorial ∧
      ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) →
        Cover X V ((X+1)*U*2^t*m) (U*V*2^t*m) := by
  obtain ⟨A,B,h⟩ := blocks ell he
  exact ⟨A,B,good_mono hk h⟩

end SunTower
end

-- largereview/LongSlope.lean
section
namespace SunLong

variable {k l : ℕ}

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def rest (k l : ℕ) := k+3*period k l+k*Nat.sqrt ((k-1).factorial)
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def total (k l : ℕ) := 256*31*(charge k l + rest k l)
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def grid := (31 : ℕ).factorial
set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
def star (k l : ℕ) := grid*(total k l/grid+1)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.sqrt_budget (h : Scale k l) :
    2^(2*k) ≤ Nat.sqrt ((k-1).factorial) := by
  apply Nat.le_sqrt.mpr
  rw [← pow_add,show 2*k+2*k=4*k by omega]
  exact h.mass_low

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem plus_four (n : ℕ) (hn : 4 ≤ n) : n+4 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.rest_budget (h : Scale k l) : rest k l * 2^costExponent k ≤ (k-1).factorial := by
  let Z := Nat.sqrt ((k-1).factorial)
  have a := h.hk
  have b := h.time_bounds.2
  have c := h.saving.2
  have kap : k+4 ≤ 2^k := plus_four k (by omega)
  have kZ : k ≤ Z :=
    (le_trans (Nat.le_add_right k 4) kap).trans
      ((Nat.pow_le_pow_right (by decide) (by omega : k ≤ 2*k)).trans h.sqrt_budget)
  have tZ : period k l ≤ Z := by
    rw [h.period_pow]
    exact (Nat.pow_le_pow_right (by decide) (by omega : timeExponent k l ≤ 2*k)).trans h.sqrt_budget
  have rZ : rest k l ≤ (k+4)*Z := by
    change k+3*period k l+k*Z ≤ (k+4)*Z
    rw [Nat.add_mul]
    omega
  have pZ : (k+4)*2^costExponent k ≤ Z := by
    calc
      _ ≤ 2^k * 2^k := Nat.mul_le_mul kap (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2^(2*k) := by rw [← pow_add, Nat.two_mul]
      _ ≤ Z := h.sqrt_budget
  calc
    _ ≤ (k+4)*Z*2^costExponent k := Nat.mul_le_mul_right _ rZ
    _ = (k+4)*2^costExponent k*Z := by rw [Nat.mul_right_comm]
    _ ≤ Z*Z := Nat.mul_le_mul_right _ pZ
    _ ≤ _ := Nat.sqrt_le _

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.grid_budget (h : Scale k l) : grid * 2^costExponent k ≤ (k-1).factorial := by
  have a := h.hk
  have c := h.saving.2
  calc
    _ ≤ 2^113 * 2^costExponent k := Nat.mul_le_mul_right _ (by decide +kernel : grid ≤ 2^113)
    _ ≤ 2^(4*k) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := h.mass_low

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem round_star (k l : ℕ) :
    total k l < star k l ∧ star k l ≤ total k l + grid ∧ grid ∣ star k l := by
  have pg : 0 < grid := Nat.factorial_pos _
  refine ⟨?_,?_,Nat.dvd_mul_right ..⟩
  · unfold star
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pg).mp (Nat.lt_succ_self _)
  · unfold star
    rw [Nat.mul_succ, Nat.mul_comm grid]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.star_budget (h : Scale k l) :
    star k l * 2^(costExponent k - 14) ≤ (k-1).factorial := by
  let M := (k-1).factorial
  let A := 2^costExponent k
  have large : 14 ≤ costExponent k := by have := h.saving.1; omega
  have q : star k l * A ≤ M * 2^14 := by
    calc
      _ ≤ (total k l + grid)*A := Nat.mul_le_mul_right _ (round_star k l).2.1
      _ = 256*31*(charge k l*A + rest k l*A) + grid*A := by unfold total; ring
      _ ≤ 256*31*(M+M) + M := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add h.charge_bound h.rest_budget)) h.grid_budget
      _ ≤ M*2^14 := by omega
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2^14)
  rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel large]
  exact q

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.star_pos (_h : Scale k l) : 0 < star k l :=
  lt_of_le_of_lt (Nat.zero_le _) (round_star k l).1

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.star_le (h : Scale k l) : star k l ≤ (k-1).factorial := by
  have pos : 1 ≤ 2^(costExponent k-14) := Nat.pow_pos (by decide)
  exact (Nat.mul_one _).symm.le.trans ((Nat.mul_le_mul_left _ pos).trans h.star_budget)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.star_cutoff (h : Scale k l) {U : ℕ} (hu : U ≤ 2^maxExponent k) :
    star k l * U * cutoff l ≤ (k-1).factorial := by
  have a := h.saving.1
  calc
    _ ≤ star k l * 2^maxExponent k * cutoff l :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
    _ ≤ star k l * 2^(costExponent k-14) := by
      unfold cutoff
      rw [Nat.mul_assoc,← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := h.star_budget

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem Scale.start_small (h : Scale k l) : star k l < delay l ^ reserve k := by
  have a := h.star_budget.trans h.mass_high
  have d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr h.exhaust
  have z := lt_of_le_of_lt a d
  rw [pow_add, Nat.mul_comm (2^(costExponent k-14)), pow_mul] at z
  exact Nat.lt_of_mul_lt_mul_right z

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
theorem bound_U {U : ℕ} (h : U^20 ≤ 2^(7*k)) : U ≤ 2^maxExponent k := by
  apply (Nat.pow_le_pow_iff_left (by decide : 20 ≠ 0)).mp
  rw [← pow_mul]
  exact h.trans (Nat.pow_le_pow_right (by decide) (by unfold maxExponent; omega))

end SunLong
end

-- lean/SunReduction.lean
section
namespace SunExact
open Finset
private theorem lcm_full_iff {k W : ℕ} (hk : 0 < k) (hW : 0 < W) (x : Fin k → ℕ)
    (hx : ∀ i, x i ∣ W) :
    univ.lcm x = W ↔ ∀ p : ℕ, p.Prime → ¬ ∀ i, p * x i ∣ W := by
  constructor
  · intro he p hp hall
    have hpw : p ∣ W := (dvd_mul_right p _).trans (hall ⟨0,hk⟩)
    have hd : univ.lcm x ∣ W / p := by
      apply Finset.lcm_dvd
      intro i _
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rw [Nat.mul_div_cancel' hpw]
      exact hall i
    rw [he] at hd
    exact (Nat.not_le_of_gt (Nat.div_lt_self hW hp.one_lt))
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hW hpw) hp.pos) hd)
  · intro h
    have hL : univ.lcm x ∣ W := Finset.lcm_dvd (fun i _ => hx i)
    obtain ⟨d,hd⟩ := hL
    have h1 : d = 1 := by
      by_contra hne
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
      apply h p hp
      intro i
      exact (mul_dvd_mul hpd (dvd_lcm (mem_univ i))).trans (dvd_of_eq ((mul_comm _ _).trans hd.symm))
    rw [h1,mul_one] at hd
    exact hd.symm

private theorem prime_short {p k r : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : ∀ i : Fin k, p ∣ ∏ j ∈ univ.erase i, (r + j.val)) : p ≤ k-1 := by
  obtain ⟨i,_,hi⟩ := hp.prime.exists_mem_finset_dvd (h ⟨0,hk⟩)
  obtain ⟨j,hj,hh⟩ := hp.prime.exists_mem_finset_dvd (h i)
  have hne : j.val ≠ i.val := fun hji => (mem_erase.mp hj).1 (Fin.ext hji)
  rcases lt_or_gt_of_ne hne with ht|ht
  · have hd := Nat.dvd_sub hi hh
    exact (Nat.le_of_dvd (show 0 < r+i.val-(r+j.val) by omega) hd).trans (by omega)
  · have hd := Nat.dvd_sub hh hi
    exact (Nat.le_of_dvd (show 0 < r+j.val-(r+i.val) by omega) hd).trans (by omega)

theorem slotCap_dvd_W {k t : ℕ} (i : Fin k) :
    (i.val.factorial * (k-1-i.val).factorial) ∣ ∏ j ∈ univ.erase i, (t + j.val) := by
  classical
  let s1 : Finset (Fin k) := univ.filter (fun j : Fin k => j.val < i.val)
  let s2 : Finset (Fin k) := univ.filter (fun j : Fin k => i.val < j.val)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; omega
  have hunion : s1 ∪ s2 = univ.erase i := by
    ext j
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h heq
      rcases h with h | h <;> rw [heq] at h <;> omega
    · intro h
      have hne : j.val ≠ i.val := fun hv => h (Fin.ext hv)
      omega
  rw [← hunion, Finset.prod_union hdisj]
  apply mul_dvd_mul
  · have hprod1 : ∏ j ∈ s1, (t + j.val) = t.ascFactorial i.val := by
      rw [Nat.ascFactorial_eq_prod_range]
      symm
      apply Finset.prod_nbij (fun m => if h : m < k then ⟨m, h⟩ else i)
      · intro m hm
        have hmi : m < i.val := Finset.mem_range.mp hm
        have hmk : m < k := hmi.trans i.isLt
        simp only [s1, mem_filter, mem_univ, true_and, dif_pos hmk]
        exact hmi
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < k := (Finset.mem_range.mp hm1).trans i.isLt
        have h2 : m2 < k := (Finset.mem_range.mp hm2).trans i.isLt
        simp only [dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        exact heq
      · intro j hj
        have hji : j.val < i.val := (Finset.mem_filter.mp hj).2
        refine ⟨j.val, Finset.mem_range.mpr hji, ?_⟩
        simp [j.isLt]
      · intro m hm
        have hmk : m < k := (Finset.mem_range.mp hm).trans i.isLt
        simp [hmk]
    rw [hprod1]
    exact t.factorial_dvd_ascFactorial i.val
  · have hprod2 : ∏ j ∈ s2, (t + j.val) = (t + i.val + 1).ascFactorial (k - 1 - i.val) := by
      rw [Nat.ascFactorial_eq_prod_range]
      symm
      apply Finset.prod_nbij (fun m => if h : i.val + 1 + m < k then ⟨i.val + 1 + m, h⟩ else i)
      · intro m hm
        have hmr : m < k - 1 - i.val := Finset.mem_range.mp hm
        have hmk : i.val + 1 + m < k := by omega
        simp only [s2, mem_filter, mem_univ, true_and, dif_pos hmk]
        omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : i.val + 1 + m1 < k := by have := Finset.mem_range.mp hm1; omega
        have h2 : i.val + 1 + m2 < k := by have := Finset.mem_range.mp hm2; omega
        simp only [dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        omega
      · intro j hj
        have hij : i.val < j.val := (Finset.mem_filter.mp hj).2
        refine ⟨j.val - i.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : i.val + 1 + (j.val - i.val - 1) < k := by omega
        simp only [dif_pos hmk]
        ext; dsimp only; omega
      · intro m hm
        have hmk : i.val + 1 + m < k := by have := Finset.mem_range.mp hm; omega
        simp only [dif_pos hmk]
        omega
    rw [hprod2]
    exact (t + i.val + 1).factorial_dvd_ascFactorial (k - 1 - i.val)

private lemma factorization_le_of_sub_dvd {p a b d : ℕ} (hp : p.Prime)
    (hd : d ≠ 0) (hle : a.factorization p ≤ b.factorization p)
    (hsub : a + d = b ∨ b + d = a) : a.factorization p ≤ d.factorization p := by
  rw [← hp.pow_dvd_iff_le_factorization hd]
  have hpa : p ^ a.factorization p ∣ a := Nat.ordProj_dvd a p
  have hpb : p ^ a.factorization p ∣ b :=
    (Nat.pow_dvd_pow p hle).trans (Nat.ordProj_dvd b p)
  rcases hsub with h | h
  · exact (Nat.dvd_add_right hpa).mp (h ▸ hpb)
  · exact (Nat.dvd_add_right hpb).mp (h ▸ hpa)

private lemma factorization_W_le_slotCap {k t p : ℕ} (hp : p.Prime) (ht : 0 < t)
    (j : Fin k) (hmax : ∀ i : Fin k, (t + i.val).factorization p ≤ (t + j.val).factorization p) :
    (∏ i ∈ univ.erase j, (t + i.val)).factorization p ≤ ((j.val.factorial * (k-1-j.val).factorial)).factorization p := by
  classical
  have hnz : ∀ i ∈ univ.erase j, t + i.val ≠ 0 := fun i _ => by omega
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply]
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply]
  let s1 : Finset (Fin k) := univ.filter (fun i : Fin k => i.val < j.val)
  let s2 : Finset (Fin k) := univ.filter (fun i : Fin k => j.val < i.val)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : s1 ∪ s2 = univ.erase j := by
    ext i
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h heq; rcases h with h | h <;> rw [heq] at h <;> omega
    · intro h; have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv); omega
  rw [← hunion, Finset.sum_union hdisj]
  apply Nat.add_le_add
  · have hfac1 : j.val.factorial = ∏ i ∈ s1, (j.val - i.val) := by
      rw [Nat.factorial_eq_prod_range_add_one]
      apply Finset.prod_nbij (fun m => if h : j.val - 1 - m < k then ⟨j.val - 1 - m, h⟩ else j)
      · intro m hm
        have hm' : m < j.val := Finset.mem_range.mp hm
        have hmk : j.val - 1 - m < k := by omega
        simp only [s1, mem_filter, mem_univ, true_and, dif_pos hmk]; omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < j.val := Finset.mem_range.mp hm1
        have h2 : m2 < j.val := Finset.mem_range.mp hm2
        have hk1 : j.val - 1 - m1 < k := by omega
        have hk2 : j.val - 1 - m2 < k := by omega
        simp only [dif_pos hk1, dif_pos hk2, Fin.mk.injEq] at heq; omega
      · intro i hi
        have hij : i.val < j.val := (Finset.mem_filter.mp hi).2
        refine ⟨j.val - 1 - i.val, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : j.val - 1 - (j.val - 1 - i.val) < k := by omega
        simp only [dif_pos hmk]; ext; dsimp only; omega
      · intro m hm
        have hm' : m < j.val := Finset.mem_range.mp hm
        have hmk : j.val - 1 - m < k := by omega
        simp only [dif_pos hmk]; omega
    rw [hfac1, Nat.factorization_prod (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega),
      Finsupp.finsetSum_apply]
    apply Finset.sum_le_sum
    intro i hi
    have hij : i.val < j.val := (Finset.mem_filter.mp hi).2
    exact factorization_le_of_sub_dvd hp (by omega) (hmax i) (Or.inl (by omega))
  · have hfac2 : (k - 1 - j.val).factorial = ∏ i ∈ s2, (i.val - j.val) := by
      rw [Nat.factorial_eq_prod_range_add_one]
      apply Finset.prod_nbij (fun m => if h : j.val + 1 + m < k then ⟨j.val + 1 + m, h⟩ else j)
      · intro m hm
        have hm' : m < k - 1 - j.val := Finset.mem_range.mp hm
        have hmk : j.val + 1 + m < k := by omega
        simp only [s2, mem_filter, mem_univ, true_and, dif_pos hmk]; omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < k - 1 - j.val := Finset.mem_range.mp hm1
        have h2 : m2 < k - 1 - j.val := Finset.mem_range.mp hm2
        have hk1 : j.val + 1 + m1 < k := by omega
        have hk2 : j.val + 1 + m2 < k := by omega
        simp only [dif_pos hk1, dif_pos hk2, Fin.mk.injEq] at heq; omega
      · intro i hi
        have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
        refine ⟨i.val - j.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : j.val + 1 + (i.val - j.val - 1) < k := by omega
        simp only [dif_pos hmk]; ext; dsimp only; omega
      · intro m hm
        have hm' : m < k - 1 - j.val := Finset.mem_range.mp hm
        have hmk : j.val + 1 + m < k := by omega
        simp only [dif_pos hmk]; omega
    rw [hfac2, Nat.factorization_prod (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega),
      Finsupp.finsetSum_apply]
    apply Finset.sum_le_sum
    intro i hi
    have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
    exact factorization_le_of_sub_dvd hp (by omega) (hmax i) (Or.inr (by omega))

theorem lift_coefficients {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (a : Fin k → ℕ)
    (hd : ∀ i, 0 < a i ∧ a i ∣ ∏ j ∈ univ.erase i, (r+j.val))
    (hm : ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) :
    univ.lcm (fun i : Fin k => a i * (r + i.val)) = ∏ j : Fin k, (r + j.val) := by
  have divide (i : Fin k) (w : ℕ) :
      w * (r + i.val) ∣ ∏ j : Fin k, (r + j.val) ↔
        w ∣ ∏ j ∈ univ.erase i, (r + j.val) := by
    rw [← prod_erase_mul _ (fun j : Fin k => r + j.val) (mem_univ i)]
    exact Nat.mul_dvd_mul_iff_right (Nat.add_pos_left hr _)
  have hdv (i : Fin k) : a i * (r + i.val) ∣ ∏ j : Fin k, (r + j.val) :=
    (divide i _).mpr (hd i).2
  have hpos : 0 < ∏ j : Fin k, (r + j.val) := prod_pos (fun _ _ => Nat.add_pos_left hr _)
  refine (lcm_full_iff hk hpos _ hdv).mpr ?_
  intro p hp bad
  have hbad (i : Fin k) : p * a i ∣ ∏ j ∈ univ.erase i, (r + j.val) :=
    (divide i _).mp (by rw [mul_assoc]; exact bad i)
  have hpk := prime_short hp hk fun i => (dvd_mul_right _ _).trans (hbad i)
  obtain ⟨j,hmax,hcap⟩ := hm p hp (by omega)
  have hW_le := factorization_W_le_slotCap hp hr j hmax
  have ha := (hd j).1.ne'
  have hpa := (hp.pow_dvd_iff_le_factorization ha).mp hcap
  have hw : ∏ i ∈ univ.erase j, (r+i.val) ≠ 0 :=
    (prod_pos (fun _ _ => Nat.add_pos_left hr _)).ne'
  have hfac := (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero ha) hw).mpr (hbad j) p
  rw [Nat.factorization_mul hp.ne_zero ha, Finsupp.add_apply, hp.factorization_self] at hfac
  omega

end SunExact
end

-- lean/SunDescent.lean
section
namespace SunDescent
open SunNets

theorem approximate {X V W D : ℕ} {z : ℚ} (net : Cover X V W D)
    (lo : (V : ℚ) ≤ z) (hi : (X : ℚ)*z ≤ W) :
    ∃ d : ℕ, 0 < d ∧ d ∣ D ∧ (d : ℚ) ≤ z ∧ (X : ℚ)*(z-d) ≤ z := by
  have hz : 0 ≤ z := le_trans (Nat.cast_nonneg V) lo
  let n := z.num.toNat
  let q := z.den
  have hq : 0 < q := z.den_pos
  have hqr : 0 < (q : ℚ) := by exact_mod_cast hq
  have h : (n : ℚ)/(q : ℚ) = z := by
    have he : (n : ℤ) = z.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hz)
    rw [← Int.cast_natCast, he]
    exact Rat.num_div_den z
  rw [← h] at lo hi ⊢
  rw [le_div_iff₀ hqr] at lo
  rw [← mul_div_assoc, div_le_iff₀ hqr] at hi
  obtain ⟨d,hd,dvd,low,high⟩ := net n q hq (by exact_mod_cast lo) (by exact_mod_cast hi)
  have dl : (d : ℚ) ≤ (n : ℚ)/q := (le_div_iff₀ hqr).2 (by exact_mod_cast low)
  have du : (X : ℚ)*((n : ℚ)/q) ≤ ((X : ℚ)+1)*d := by
    rw [← mul_div_assoc, div_le_iff₀ hqr, mul_assoc ((X : ℚ)+1)]
    exact_mod_cast high
  exact ⟨d,hd,dvd,dl,by linarith⟩

theorem solve {p q c R B ρ V : ℚ} (order : p < q)
    (lo : (q-p)*V ≤ B-p*R-(c-p)*ρ)
    (hi : (q-p)*V ≤ q*R-B-(q-c)*ρ) :
    ∃ u v : ℚ, V ≤ u ∧ V ≤ v ∧ u + v = R-ρ ∧ p*u + q*v = B-c*ρ := by
  have gap : 0 < q-p := sub_pos.mpr order
  let v := (B-p*R-(c-p)*ρ)/(q-p)
  have hv : (q-p)*v = B-p*R-(c-p)*ρ := by
    unfold v
    rw [mul_div_cancel₀ _ gap.ne']
  refine ⟨R-ρ-v,v,?_,?_,by ring,by linarith⟩
  · apply le_of_mul_le_mul_left _ gap
    linarith
  · apply le_of_mul_le_mul_left _ gap
    linarith

theorem step {X V W₁ W₂ D₁ D₂ R Z : ℕ} {p q c B A f ρ L : ℚ}
    (hx : 0 < X) (ha : 0 ≤ A) (hf : 2 ≤ f)
    (rle : (R : ℚ) ≤ A) (base : 2 ≤ ρ)
    (target : (X : ℚ)*ρ = (f-1)*A)
    (floorlo : (Z : ℚ)*X ≤ f*A) (floorhi : f*A < ((Z : ℚ)+1)*X)
    (order : p < q) (lp : |p-c| ≤ L) (lq : |q-c| ≤ L)
    (lo : (q-p)*(V : ℚ) ≤ B-p*R-(c-p)*ρ)
    (hi : (q-p)*(V : ℚ) ≤ q*R-B-(q-c)*ρ)
    (left : Cover X V W₁ D₁) (right : Cover X V W₂ D₂)
    (wide₁ : (X : ℚ)*A ≤ W₁) (wide₂ : (X : ℚ)*A ≤ W₂) :
    ∃ x y r : ℕ, 0 < x ∧ x ∣ D₁ ∧ 0 < y ∧ y ∣ D₂ ∧
      R + 2 = x + y + r ∧ Z ≤ 2*r ∧ r ≤ Z ∧
      f * |(B-p*((x : ℚ)-1)-q*((y : ℚ)-1))-c*r| ≤ L*(r : ℚ) := by
  have xpos : 0 < (X : ℚ) := by exact_mod_cast hx
  have vpos : 0 ≤ (V : ℚ) := Nat.cast_nonneg _
  obtain ⟨u,v,hu,hv,mass,moment⟩ := solve order lo hi
  obtain ⟨x,px,dx,sx,ex⟩ := approximate (z := 1+u) left (by linarith)
    ((mul_le_mul_of_nonneg_left (by linarith : 1+u ≤ A) xpos.le).trans wide₁)
  obtain ⟨y,py,dy,sy,ey⟩ := approximate (z := 1+v) right (by linarith)
    ((mul_le_mul_of_nonneg_left (by linarith : 1+v ≤ A) xpos.le).trans wide₂)
  let a : ℚ := 1+u-x
  let b : ℚ := 1+v-y
  have pa : 0 ≤ a := sub_nonneg.mpr sx
  have pb : 0 ≤ b := sub_nonneg.mpr sy
  have err : (X : ℚ)*(a+b) ≤ A := by unfold a b; linarith
  have sub : x+y ≤ R+2 := by
    have h : (x : ℚ)+y ≤ (R : ℚ)+2 := by linarith
    exact_mod_cast h
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le sub
  have hrq : (R : ℚ)+2 = (x : ℚ)+y+r := by exact_mod_cast hr
  have re : (r : ℚ) = ρ+a+b := by unfold a b; linarith
  have reX : (X : ℚ)*r = (f-1)*A + (X : ℚ)*(a+b) := by
    rw [re,← target]; ring
  have size : f*(a+b) ≤ (r : ℚ) := by
    have aux := mul_le_mul_of_nonneg_left err (by linarith : 0 ≤ f-1)
    apply le_of_mul_le_mul_left _ xpos
    linarith
  refine ⟨x,y,r,px,dx,py,dy,hr,?_,?_,?_⟩
  · have lower : (Z : ℚ) ≤ 2*r := by
      apply le_of_mul_le_mul_left _ xpos
      have h1 := mul_nonneg (by linarith : 0 ≤ f-2) ha
      have h2 := mul_nonneg xpos.le (add_nonneg pa pb)
      linarith
    exact_mod_cast lower
  · have upper : (r : ℚ) < (Z : ℚ)+1 := by
      apply lt_of_mul_lt_mul_left _ xpos.le
      linarith
    have : r < Z+1 := by exact_mod_cast upper
    omega
  · have iden : (B-p*((x : ℚ)-1)-q*((y : ℚ)-1))-c*r =
        (p-c)*a+(q-c)*b := by
      rw [re]; unfold a b; linarith
    rw [iden]
    have bound : |(p-c)*a+(q-c)*b| ≤ L*(a+b) := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg pa, abs_of_nonneg pb, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right lp pa) (mul_le_mul_of_nonneg_right lq pb)
    calc
      _ ≤ f*(L*(a+b)) := mul_le_mul_of_nonneg_left bound (by linarith)
      _ = L*(f*(a+b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left size ((abs_nonneg _).trans lp)

end SunDescent
end

-- lean/SunDigits.lean
section
namespace SunDigits

abbrev Digit := ℕ × ℕ

def width : List Digit → ℕ
  | [] => 1
  | (b, _) :: ds => b * width ds

def Ready (k G z j : ℕ) : ℕ → List Digit → Prop
  | P, [] => 2 ≤ z ∧ z < k ∧ j + 1 ≤ k ∧
      ∀ a : ℕ, 0 < a → a ≤ z → a * P ∣ G
  | P, (b, i) :: ds => 2 ≤ b ∧ i + 1 ≤ k ∧
      (∀ a : ℕ, 0 < a → a < 2*b → a * P ∣ G) ∧
      Ready k G z j (b*P) ds

def Place (G P b i e v : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ∣ G ∧ y ∣ G ∧
    x + y = (b+1)*P + e ∧ i*x + (i+1)*y = (i*b+(i+1))*P + v

def Reach (G z j : ℕ) : ℕ → List Digit → ℕ → ℕ → Prop
  | P, [], R, V => Place G P z j R V
  | P, (b, i) :: ds, R, V =>
      ∃ a v r w : ℕ, Place G P b i a v ∧ Reach G z j (b*P) ds r w ∧
        R = a + r ∧ V = v + w

private theorem place {G P b e u : ℕ} (i : ℕ) (hP : 0 < P)
    (hu : u < b) (h₁ : (b-u)*P ∣ G) (h₂ : (1+u+e)*P ∣ G) :
    Place G P b i (e*P) (((i+1)*e+u)*P) := by
  refine ⟨(b-u)*P, (1+u+e)*P, Nat.mul_pos (by omega) hP, Nat.mul_pos (by omega) hP,
    h₁, h₂, ?_, ?_⟩
  · conv => rhs; rw [show b = (b-u)+u by omega]
    ring
  · conv => rhs; rw [show b = (b-u)+u by omega]
    ring

private theorem last_lt {G k z j P : ℕ} {ds : List Digit}
    (h : Ready k G z j P ds) : z < k := by
  induction ds generalizing P with
  | nil => exact h.2.1
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    exact ih (P := b*P) h.2.2.2

theorem window {k G z j P R : ℕ} {ds : List Digit} (hP : 0 < P)
    (h : Ready k G z j P ds) (hr : R < width ds) :
    ∃ Y : ℕ, Y ≤ k*R ∧ ∀ u : ℕ, u < width ds * z →
      Reach G z j P ds (R*P) ((Y+u)*P) := by
  induction ds generalizing P R with
  | nil =>
    simp only [width, Nat.one_mul] at hr ⊢
    obtain rfl : R = 0 := by omega
    obtain ⟨_, _, _, hdiv⟩ := h
    refine ⟨0, Nat.zero_le _, ?_⟩
    intro u hu
    simpa only [Reach, Nat.mul_zero, Nat.zero_add, Nat.add_zero] using
      place (G := G) (P := P) (e := 0) j hP hu
        (hdiv _ (by omega) (by omega)) (hdiv _ (by omega) (by omega))
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    obtain ⟨hb, hi, hdiv, htail⟩ := h
    have bp : 0 < b := by omega
    simp only [width] at hr ⊢
    have hr' : R / b < width ds := (Nat.div_lt_iff_lt_mul bp).2 (by
      rw [Nat.mul_comm]; exact hr)
    obtain ⟨Y, hy, fill⟩ := ih (Nat.mul_pos bp hP) htail hr'
    refine ⟨(i+1)*(R%b)+b*Y, ?_, ?_⟩
    · calc
        _ ≤ k*(R%b)+b*(k*(R/b)) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_left _ hy)
        _ = k * (R%b + b*(R/b)) := by ring
        _ = k * R := by rw [Nat.mod_add_div]
    intro u hu
    have hu' : u / b < width ds * z := (Nat.div_lt_iff_lt_mul bp).2 (by
      rw [Nat.mul_comm _ b, ← Nat.mul_assoc]; exact hu)
    have eur := Nat.mod_lt R bp
    have eu := Nat.mod_lt u bp
    have top := place (G := G) (P := P) (e := R % b) i hP eu
      (hdiv _ (by omega) (by omega)) (hdiv _ (by omega) (by omega))
    refine ⟨_, _, _, _, top, fill _ hu', ?_, ?_⟩
    · calc
        R*P = (R%b + b*(R/b))*P := by rw [Nat.mod_add_div]
        _ = _ := by ring
    · calc
        _ = ((i+1)*(R%b)+b*Y+(u%b+b*(u/b)))*P := by rw [Nat.mod_add_div]
        _ = _ := by ring

theorem interval {k G z j R V : ℕ} {ds : List Digit}
    (h : Ready k G z j 1 ds) (hr : R < width ds)
    (lo : k*R ≤ V) (hi : V < width ds * z) :
    Reach G z j 1 ds R V := by
  obtain ⟨Y, hy, fill⟩ := window (by decide : 0 < 1) h hr
  have good := fill (V-Y) (by omega)
  rw [Nat.mul_one, Nat.mul_one, Nat.add_sub_of_le (hy.trans lo)] at good
  exact good

theorem correction {k G z j R B T : ℕ} {ds : List Digit}
    (h : Ready k G z j 1 ds) (ht : T = width ds * z)
    (stop : 2*k*R + 2 ≤ T) (moment : B ≤ k*R) :
    Reach G z j 1 ds R (T/2+B) := by
  rw [Nat.mul_assoc] at stop
  apply interval h
  · by_contra hn
    have lower := Nat.mul_le_mul (Nat.le_of_not_lt hn) (Nat.le_of_lt (last_lt h))
    rw [Nat.mul_comm R k] at lower
    omega
  · omega
  · omega

end SunDigits
end

-- lean/SunSchedule.lean
section
namespace SunSchedule

open SunNets SunDigits

set_option maxHeartbeats 1200000 in
structure Region where
  cap : ℕ
  center : ℚ
  radius : ℚ

set_option maxHeartbeats 1200000 in
structure Pair where
  p : ℕ
  q : ℕ
  X : ℕ
  V : ℕ
  W₁ : ℕ
  W₂ : ℕ
  D₁ : ℕ
  D₂ : ℕ
  f : ℚ
  ρ : ℚ
  L : ℚ
  dest : Region

set_option maxHeartbeats 1200000 in
def Inside (a : Region) (R : ℕ) (B : ℤ) : Prop :=
  a.cap ≤ 2*R ∧ R ≤ a.cap ∧ |(B : ℚ)-a.center*R| ≤ a.radius*R

set_option maxHeartbeats 1200000 in
structure Legal (a : Region) (m : Pair) : Prop where
  xpos : 0 < m.X
  shrink : 2 ≤ m.f
  reserve : 2 ≤ m.ρ
  goal : (m.X : ℚ)*m.ρ = (m.f-1)*a.cap
  capLow : (m.dest.cap : ℚ)*m.X ≤ m.f*a.cap
  capHigh : m.f*a.cap < ((m.dest.cap : ℚ)+1)*m.X
  order : m.p < m.q
  distLow : |(m.p : ℚ)-m.dest.center| ≤ m.L
  distHigh : |(m.q : ℚ)-m.dest.center| ≤ m.L
  fits : m.L ≤ m.f*m.dest.radius
  gapLow : 0 ≤ a.center-a.radius-m.p
  gapHigh : 0 ≤ (m.q : ℚ)-a.center-a.radius
  shareLow : ((m.q : ℚ)-m.p)*m.V ≤
    (a.center-a.radius-m.p)*(a.cap/2:ℚ)-(m.dest.center-m.p)*m.ρ
  shareHigh : ((m.q : ℚ)-m.p)*m.V ≤
    ((m.q : ℚ)-a.center-a.radius)*(a.cap/2:ℚ)-((m.q : ℚ)-m.dest.center)*m.ρ
  netLow : Cover m.X m.V m.W₁ m.D₁
  netHigh : Cover m.X m.V m.W₂ m.D₂
  wideLow : (m.X : ℚ)*a.cap ≤ m.W₁
  wideHigh : (m.X : ℚ)*a.cap ≤ m.W₂

set_option maxHeartbeats 1200000 in
def remainder (B : ℤ) (m : Pair) (x y : ℕ) :=
  B - (m.p : ℤ)*((x : ℤ)-1) - (m.q : ℤ)*((y : ℤ)-1)

set_option maxHeartbeats 1200000 in
theorem advance {a : Region} {m : Pair} {R : ℕ} {B : ℤ}
    (h : Legal a m) (state : Inside a R B) :
    ∃ x y r : ℕ, 0 < x ∧ x ∣ m.D₁ ∧ 0 < y ∧ y ∣ m.D₂ ∧
       R+2=x+y+r ∧ Inside m.dest r (remainder B m x y) := by
  obtain ⟨hR,hA,moment⟩ := state
  have bound : (a.cap : ℚ) ≤ 2*(R : ℚ) := by exact_mod_cast hR
  have half : (a.cap : ℚ)/2 ≤ (R : ℚ) := by linarith
  obtain ⟨below,above⟩ := abs_le.mp moment
  have lo : ((m.q : ℚ)-m.p)*m.V ≤ (B : ℚ)-(m.p : ℚ)*R-(m.dest.center-m.p)*m.ρ := by
    have g := mul_le_mul_of_nonneg_left half h.gapLow
    linarith only [below,g,h.shareLow]
  have hi : ((m.q : ℚ)-m.p)*m.V ≤ (m.q : ℚ)*R-(B : ℚ)-((m.q : ℚ)-m.dest.center)*m.ρ := by
    have g := mul_le_mul_of_nonneg_left half h.gapHigh
    linarith only [above,g,h.shareHigh]
  obtain ⟨x,y,r,px,dx,py,dy,mass,lower,upper,err⟩ :=
    SunDescent.step (R := R) (Z := m.dest.cap) (A := a.cap) h.xpos (Nat.cast_nonneg _)
      h.shrink (by exact_mod_cast hA) h.reserve h.goal h.capLow h.capHigh
      (by exact_mod_cast h.order) h.distLow h.distHigh lo hi h.netLow h.netHigh
      h.wideLow h.wideHigh
  refine ⟨x,y,r,px,dx,py,dy,mass,lower,upper,?_⟩
  have fp : 0 < m.f := by linarith only [h.shrink]
  apply le_of_mul_le_mul_left _ fp
  unfold remainder
  push_cast
  refine err.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.fits (Nat.cast_nonneg _)

set_option maxHeartbeats 1200000 in
def Valid (k T : ℕ) : Region → List Pair → Prop
  | a, [] => 2*k*a.cap+2 ≤ T ∧ 0 ≤ a.center-a.radius ∧ a.center+a.radius ≤ k
  | a, m::ms => Legal a m ∧ Valid k T m.dest ms

set_option maxHeartbeats 1200000 in
def Realizes (G T z j : ℕ) (ds : List Digit) : List Pair → ℕ → ℤ → Prop
  | [], R, B => ∃ b : ℕ, B = (b : ℤ) ∧ Reach G z j 1 ds R (T/2+b)
  | m::ms, R, B => ∃ x y r : ℕ, 0 < x ∧ x ∣ m.D₁ ∧ 0 < y ∧ y ∣ m.D₂ ∧
      R+2=x+y+r ∧ Realizes G T z j ds ms r (remainder B m x y)

set_option maxHeartbeats 1200000 in
theorem realize {k G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B) :
    Realizes G T z j ds ms R B := by
  induction ms generalizing a R B with
  | nil =>
    obtain ⟨small,left,right⟩ := plan
    obtain ⟨_,cap,moment⟩ := initial
    obtain ⟨l,r⟩ := abs_le.mp moment
    have nonneg : (0 : ℚ) ≤ B := by
      linarith only [l,mul_nonneg left (Nat.cast_nonneg R)]
    have high : (B : ℚ) ≤ (k : ℚ)*R := by
      linarith only [r,mul_le_mul_of_nonneg_right right (Nat.cast_nonneg R)]
    have hb : 0 ≤ B := by exact_mod_cast nonneg
    have htop : B ≤ ((k*R : ℕ) : ℤ) := by
      have h' : B ≤ (k : ℤ)*(R : ℤ) := by exact_mod_cast high
      simpa using h'
    have enough : 2*k*R + 2 ≤ T :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left (2*k) cap) 2).trans small
    exact ⟨B.toNat,(Int.toNat_of_nonneg hb).symm,
      SunDigits.correction digits period enough (by omega)⟩
  | cons m ms ih =>
    obtain ⟨h,tail⟩ := plan
    obtain ⟨x,y,r,px,dx,py,dy,mass,next⟩ := advance h initial
    exact ⟨x,y,r,px,dx,py,dy,mass,ih tail next⟩

end SunSchedule
end

-- lean/SunTotals.lean
section
namespace SunTotals

open SunDigits SunSchedule

structure Slot where
  site : ℕ
  modulus : ℕ
  base : ℕ

abbrev Row := ℕ × ℕ

def mass : List Row → ℕ
  | [] => 0
  | (_,x)::xs => x + mass xs

def moment : List Row → ℕ
  | [] => 0
  | (i,x)::xs => i*x + moment xs

def base : List Slot → List Row
  | [] => []
  | s::ss => (s.site,s.base)::base ss

def Accepts : List Slot → List Row → Prop
  | [], [] => True
  | s::ss, (i,x)::xs =>
    i = s.site ∧ 0 < x ∧ x ∣ s.modulus ∧ Accepts ss xs
  | _,_ => False

def digitsAt (G z j : ℕ) : ℕ → List Digit → List Slot
  | P, [] => [⟨j,G,z*P⟩, ⟨j+1,G,P⟩]
  | P, (b,i)::ds => ⟨i,G,b*P⟩ :: ⟨i+1,G,P⟩ :: digitsAt G z j (b*P) ds

def layout (G z j : ℕ) (ds : List Digit) : List Pair → List Slot
  | [] => digitsAt G z j 1 ds
  | m::ms => ⟨m.p,m.D₁,1⟩ :: ⟨m.q,m.D₂,1⟩ :: layout G z j ds ms

theorem reserved {G z j P R V : ℕ} {ds : List Digit}
    (h : Reach G z j P ds R V) :
    let slots := digitsAt G z j P ds
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      moment xs = moment (base slots) + V := by
  induction ds generalizing P R V with
  | nil =>
    obtain ⟨x,y,px,py,dx,dy,a,b⟩ := h
    refine ⟨[(j,x), (j+1,y)], ⟨rfl,px,dx,rfl,py,dy,trivial⟩, ?_, ?_⟩
    · simp only [digitsAt,base,mass,Nat.add_zero]
      rw [a]
      ring
    · simp only [digitsAt,base,moment,Nat.add_zero]
      rw [b]
      ring
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    obtain ⟨a,v,r,w,⟨x,y,px,py,dx,dy,e,f⟩,tail,rfl,rfl⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := ih tail
    refine ⟨(i,x)::(i+1,y)::xs, ⟨rfl,px,dx,rfl,py,dy,fit⟩, ?_, ?_⟩
    · simp only [digitsAt,base,mass]
      rw [← Nat.add_assoc,e,me]
      ring
    · simp only [digitsAt,base,moment]
      rw [← Nat.add_assoc,f,mo]
      ring

theorem assemble {G T z j R : ℕ} {B : ℤ} {ds : List Digit} {ms : List Pair}
    (h : Realizes G T z j ds ms R B) :
    let slots := layout G z j ds ms
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      (moment xs : ℤ) = (moment (base slots) : ℤ) + ((T/2 : ℕ) : ℤ) + B := by
  induction ms generalizing R B with
  | nil =>
    obtain ⟨b,rfl,g⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := reserved g
    refine ⟨xs,fit,me,?_⟩
    rw [mo,layout]
    simp only [Nat.cast_add]
    ring
  | cons m ms ih =>
    obtain ⟨x,y,r,px,dx,py,dy,eqn,g⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := ih g
    refine ⟨(m.p,x)::(m.q,y)::xs,⟨rfl,px,dx,rfl,py,dy,fit⟩,?_,?_⟩
    · simp only [layout,base,mass]
      omega
    · simp only [layout,base,moment]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      rw [mo]
      unfold remainder
      ring

def atStart (s : ℕ) : List Row → ℕ
  | [] => 0
  | (i,x)::xs => (s+i)*x + atStart s xs

theorem split (s : ℕ) (xs : List Row) :
    atStart s xs = mass xs * s + moment xs := by
  induction xs with
  | nil => simp [atStart,mass,moment]
  | cons d xs ih =>
    obtain ⟨i,x⟩ := d
    simp only [atStart,mass,moment,ih]
    ring

theorem totals {k G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B) :
    let slots := layout G z j ds ms
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      (moment xs : ℤ) = (moment (base slots) : ℤ) + ((T/2 : ℕ) : ℤ) + B ∧
      ∀ s : ℕ, (atStart s xs : ℤ) =
        (atStart s (base slots) : ℤ) + R * (s : ℤ) + ((T/2 : ℕ) : ℤ) + B := by
  obtain ⟨xs,fit,me,mo⟩ := assemble (realize digits period plan initial)
  refine ⟨xs,fit,me,mo,?_⟩
  intro s
  rw [split,split,me]
  simp only [Nat.cast_add,Nat.cast_mul]
  rw [mo]
  ring

end SunTotals
end

-- lean/SunLayout.lean
section
namespace SunLayout
open SunTotals SunDigits SunSchedule

private theorem graph {rs : List Row} (nd : (rs.map Prod.fst).Nodup) :
    ∃ f : ℕ → ℕ, ∀ x ∈ rs, f x.1 = x.2 := by
  induction rs with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨g,hg⟩ := ih nd.2
    refine ⟨fun i => if i = x.1 then x.2 else g i, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · simp
    · have ne : y.1 ≠ x.1 := by
        intro e
        exact nd.1 (List.mem_map.mpr ⟨y,h,e⟩)
      simpa only [if_neg ne] using hg y h

private theorem transport {k : ℕ} {rs : List Row}
    (p : (rs.map Prod.fst).Perm (List.range k)) (f : ℕ → ℕ) :
    (∑ i : Fin k, f i.val) = ((rs.map Prod.fst).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range, ← List.toFinset_range, List.sum_toFinset f List.nodup_range]
  exact (p.map f).sum_eq.symm

private theorem recover {rs : List Row} {f : ℕ → ℕ}
    (hg : ∀ x ∈ rs, f x.1 = x.2) :
    ((rs.map Prod.fst).map f).sum = mass rs ∧
    ((rs.map Prod.fst).map (fun i => f i * i)).sum = moment rs := by
  induction rs with
  | nil => simp [mass,moment]
  | cons x xs ih =>
    obtain ⟨i,y⟩ := x
    obtain ⟨a,b⟩ := ih (fun t ht => hg t (List.mem_cons_of_mem _ ht))
    have eq : f i = y := hg (i,y) (by simp)
    simp only [List.map_cons,List.sum_cons,eq,a,b,mass,moment,Nat.mul_comm y i,and_self]

theorem vector {k : ℕ} {rs : List Row}
    (p : (rs.map Prod.fst).Perm (List.range k)) :
    ∃ a : Fin k → ℕ, (∀ i, (i.val, a i) ∈ rs) ∧
      (∀ i x, (Fin.val i, x) ∈ rs → a i = x) ∧
      (∑ i, a i) = mass rs ∧ (∑ i, a i * i.val) = moment rs := by
  obtain ⟨f,hf⟩ := graph (p.nodup_iff.mpr List.nodup_range)
  obtain ⟨m,b⟩ := recover hf
  refine ⟨fun i => f i.val,?_,fun i x hx => hf (i.val,x) hx,
    (transport p f).trans m,(transport p (fun i => f i*i)).trans b⟩
  intro i
  have mem := p.mem_iff.mpr (List.mem_range.mpr i.isLt)
  obtain ⟨⟨u,x⟩,h,e⟩ := List.mem_map.mp mem
  change u = i.val at e
  subst u
  have q : f i.val = x := hf (i.val,x) h
  simpa only [q] using h

private theorem validSites {ss : List Slot} {rs : List Row} (h : Accepts ss rs) :
    rs.map Prod.fst = ss.map Slot.site ∧
    ∀ row ∈ rs, ∃ s ∈ ss, row.1 = s.site ∧ 0 < row.2 ∧ row.2 ∣ s.modulus := by
  induction ss generalizing rs with
  | nil =>
    cases rs with
    | nil => simp
    | cons => contradiction
  | cons s ss ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨i,x⟩ := r
      obtain ⟨e,px,dx,h'⟩ := h
      obtain ⟨left,right⟩ := ih h'
      refine ⟨by simp only [List.map_cons,e,left],?_⟩
      intro row hr
      rcases List.mem_cons.mp hr with rfl | hm
      · exact ⟨s,List.mem_cons_self,e,px,dx⟩
      · obtain ⟨t,ht,g⟩ := right row hm
        exact ⟨t,List.mem_cons_of_mem _ ht,g⟩

private theorem add (xs ys : List Row) :
    mass (xs++ys) = mass xs + mass ys ∧
    moment (xs++ys) = moment xs + moment ys := by
  induction xs with
  | nil => simp [mass,moment]
  | cons x xs ih =>
    obtain ⟨i,t⟩ := x
    simp [mass,moment,ih.1,ih.2,Nat.add_assoc]

theorem fill {k G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (fixed : List Row)
    (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (layout G z j ds ms).map Slot.site).Perm
      (List.range k)) :
    let ss := layout G z j ds ms
    ∃ c : Fin k → ℕ,
      (∀ i x, (Fin.val i,x) ∈ fixed → c i = x) ∧
      (∀ i, (i.val,c i) ∈ fixed ∨
        ∃ s ∈ ss, i.val = s.site ∧ 0 < c i ∧ c i ∣ s.modulus) ∧
      (∑ i, c i) = mass fixed + mass (base ss) + R ∧
      ((∑ i, c i * i.val : ℕ) : ℤ) =
        (moment fixed : ℤ) + (moment (base ss) : ℤ) + ((T/2 : ℕ) : ℤ) + B := by
  obtain ⟨xs,fit,me,mo,_⟩ := totals digits period plan initial
  obtain ⟨sites,spec⟩ := validSites fit
  have p : ((fixed ++ xs).map Prod.fst).Perm (List.range k) := by
    rw [List.map_append,sites]
    exact perm
  obtain ⟨c,m,e,a₀,b₀⟩ := vector p
  refine ⟨c,fun i x hx => e i x (List.mem_append_left _ hx),?_,?_,?_⟩
  · intro i
    exact (List.mem_append.mp (m i)).imp_right (spec _)
  · rw [a₀,(add fixed xs).1,me,Nat.add_assoc]
  · rw [b₀,(add fixed xs).2,Nat.cast_add,mo]
    ring

end SunLayout
end

-- lean/SunBlock.lean
section
namespace SunBlock
open Finset SunDigits SunSchedule SunTotals SunLayout

def available {k : ℕ} (r : ℕ) (i : Fin k) : ℕ :=
  Nat.gcd (k-1).factorial (∏ t ∈ univ.erase i, (r+t.val))

def cap {k : ℕ} (i : Fin k) : ℕ :=
  i.val.factorial * (k-1-i.val).factorial

def Protected (k r : ℕ) (fixed : List Row) : Prop :=
  ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
    (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      ∃ x : ℕ, (j.val,x) ∈ fixed ∧ p ^ (cap j).factorization p ∣ x

def Block (k n G₀ : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ c : Fin k → ℕ,
    (∀ i, 0 < c i ∧ (c i ∣ cap i ∨
      (c i ∣ Nat.lcm G₀ (cap i) ∧
        ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
      (50 ≤ k ∧ c i ∣ available r i))) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (cap j).factorization p ∣ c j) ∧
    (∑ i, c i) ≤ (k-1).factorial ∧
    (∑ i, c i) * r + (∑ i, c i * i.val) = n

theorem build {k n r G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (fixed : List Row) (hk : 50 ≤ k) (hr : 0 < r)
    (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (layout G z j ds ms).map Slot.site).Perm
      (List.range k))
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed →
      0 < x ∧ (x ∣ cap i ∨ x ∣ available r i))
    (flex : ∀ s ∈ layout G z j ds ms, ∀ i : Fin k, i.val = s.site →
      s.modulus ∣ available r i)
    (guarded : Protected k r fixed)
    (small : mass fixed + mass (base (layout G z j ds ms)) + R ≤ (k-1).factorial)
    (target : (n : ℤ) = ↑((mass fixed + mass (base (layout G z j ds ms)) + R) * r) +
      (moment fixed : ℤ) + (moment (base (layout G z j ds ms)) : ℤ) +
      ((T/2 : ℕ) : ℤ) + B) : ∀ G₀, Block k n G₀ := by
  obtain ⟨c,pin,member,me,mo⟩ := fill fixed digits period plan initial perm
  intro G₀
  refine ⟨r,hr,c,?_,?_,me.trans_le small,?_⟩
  · intro i
    rcases member i with h | ⟨s,hs,e,pos,dvd⟩
    · obtain ⟨pos,allowed⟩ := already i (c i) h
      exact ⟨pos,allowed.imp_right (fun d => Or.inr ⟨hk,d⟩)⟩
    · exact ⟨pos,Or.inr (Or.inr ⟨hk,dvd_trans dvd (flex s hs i e)⟩)⟩
  · intro p hp pk
    obtain ⟨i,hmax,x,hx,dvd⟩ := guarded p hp pk
    refine ⟨i,hmax,?_⟩
    rw [pin i x hx]
    exact dvd
  · apply (Nat.cast_injective (R := ℤ))
    rw [Nat.cast_add,mo,me,target]
    ring

end SunBlock
end

-- lean/SunDefects.lean
section
open Finset
namespace SunDefects

theorem truncated {α : Type*} (s : Finset α) (f : α → ℕ) (b : ℕ) :
    (∑ i ∈ s, (f i-b)) ≤ (∑ i ∈ s, f i)-b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    omega

theorem generic {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ} (x : α → ℕ)
    (hm : M ≠ 0) (hx : ∀ i, x i ≠ 0) (hd : M ∣ ∏ i, x i) :
    (∏ i, M / Nat.gcd M (∏ j ∈ univ.erase i, x j)) ∣ M := by
  let W := ∏ i, x i
  let w := fun i => ∏ j ∈ univ.erase i, x j
  let g := fun i => Nat.gcd M (w i)
  let d := fun i => M / g i
  have hw (i) : w i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hx j)
  have hp : W ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hx j)
  have hg (i) : g i ≠ 0 := Nat.gcd_ne_zero_left hm
  have eq (i) : d i * g i = M := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hn (i) : d i ≠ 0 := by
    intro h
    exact hm ((eq i).symm.trans (by rw [h,zero_mul]))
  change (∏ i, d i) ∣ M
  apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)) hm).mp
  intro p
  have low : M.factorization p ≤ W.factorization p :=
    (Nat.factorization_le_iff_dvd hm hp).mpr hd p
  let excess := W.factorization p-M.factorization p
  have each (i) : (d i).factorization p = (x i).factorization p - excess := by
    have e : x i * w i = W := Finset.mul_prod_erase _ x (mem_univ i)
    have e1 := congrArg (fun a : ℕ => a.factorization p) e
    have e2 := congrArg (fun a : ℕ => a.factorization p) (eq i)
    rw [Nat.factorization_mul (hx _) (hw _),Finsupp.add_apply] at e1
    rw [Nat.factorization_mul (hn _) (hg _),Finsupp.add_apply] at e2
    have e3 : (g i).factorization p = min (M.factorization p) ((w i).factorization p) := by
      dsimp only [g]
      rw [Nat.factorization_gcd hm (hw i), Finsupp.inf_apply]
    dsimp only [excess]
    omega
  rw [Nat.factorization_prod_apply (fun i _ => hn i)]
  simp_rw [each]
  refine (truncated univ (fun i => (x i).factorization p) excess).trans ?_
  rw [← Nat.factorization_prod_apply (fun i _ => hx i)]
  change W.factorization p - (W.factorization p - M.factorization p) ≤ M.factorization p
  omega

def loss {k : ℕ} (r : ℕ) (i : Fin k) : ℕ :=
  (k-1).factorial / SunBlock.available r i

theorem product {k r : ℕ} (hr : 0 < r) :
    (∏ i : Fin k, loss r i) ∣ (k-1).factorial := by
  apply generic (fun i : Fin k => r+i.val) (Nat.factorial_ne_zero _)
    (fun i => (Nat.add_pos_left hr _).ne')
  rw [Fin.prod_univ_eq_prod_range (fun i => r + i), ← Nat.ascFactorial_eq_prod_range]
  exact dvd_trans (Nat.factorial_dvd_factorial (Nat.sub_le k 1))
    (r.factorial_dvd_ascFactorial k)

theorem cap_dvd {k r : ℕ} (i : Fin k) : SunBlock.cap i ∣ SunBlock.available r i := by
  refine Nat.dvd_gcd ?_ (SunExact.slotCap_dvd_W i)
  have e : Nat.choose (k-1) i.val * i.val.factorial * (k-1-i.val).factorial = (k-1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [mul_assoc] at e
  exact ⟨Nat.choose (k-1) i.val,by rw [mul_comm]; exact e.symm⟩

end SunDefects
end

-- largereview/LongSites.lean
section
namespace SunLong
open Finset SunNets


variable {k l r i A : ℕ}

set_option maxHeartbeats 600000 in
def available (k r i : ℕ) : ℕ :=
  if hi : i < k then SunBlock.available r ⟨i,hi⟩ else 1

set_option maxHeartbeats 600000 in
theorem avail_eq (r : ℕ) (i : Fin k) :
    available k r i.val = SunBlock.available r i := by
  simp only [available,dif_pos i.isLt]

set_option maxHeartbeats 600000 in
theorem common_dvd (r : ℕ) (i : Fin k) : common k ∣ SunBlock.available r i := by
  refine dvd_trans ?_ (SunDefects.cap_dvd i)
  unfold SunBlock.cap common
  by_cases h : (k-1)/2 ≤ i.val
  · exact (Nat.factorial_dvd_factorial h).trans (Nat.dvd_mul_right ..)
  · exact (Nat.factorial_dvd_factorial (by omega : (k-1)/2 ≤ k-1-i.val)).trans (Nat.dvd_mul_left ..)

set_option maxHeartbeats 600000 in
theorem avail_dvd (r : ℕ) (hi : i < k) : available k r i ∣ (k-1).factorial := by
  rw [avail_eq r ⟨i,hi⟩]
  exact Nat.gcd_dvd_left _ _

set_option maxHeartbeats 600000 in
def loss (k r i : ℕ) := (k-1).factorial / available k r i
set_option maxHeartbeats 600000 in
def expensive (k l r : ℕ) := (range k).filter (fun i => cutoff l < loss k r i)

set_option maxHeartbeats 600000 in
theorem all_losses (k : ℕ) (hr : 0 < r) :
    (∏ i ∈ range k, loss k r i) ∣ (k-1).factorial := by
  rw [← Fin.prod_univ_eq_prod_range]
  have eq (i : Fin k) : loss k r i.val = SunDefects.loss r i := by
    rw [loss,avail_eq]
    rfl
  simp_rw [eq]
  exact SunDefects.product hr

set_option maxHeartbeats 600000 in
theorem Scale.few (h : Scale k l) (hr : 0 < r) :
    (expensive k l r).card ≤ k/42 := by
  let E := expensive k l r
  have dvd := (prod_dvd_prod_of_subset E (range k) (loss k r) (filter_subset ..)).trans
    (all_losses k hr)
  have a : cutoff l ^ E.card ≤ 2^(l*(k-1)) := by
    calc
      _ = ∏ _i ∈ E, cutoff l := by rw [prod_const]
      _ ≤ ∏ i ∈ E, loss k r i := prod_le_prod' (fun i hi => (mem_filter.mp hi).2.le)
      _ ≤ (k-1).factorial := Nat.le_of_dvd (Nat.factorial_pos _) dvd
      _ ≤ _ := h.mass_high
  unfold cutoff at a
  rw [← pow_mul] at a
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
  rw [Nat.mul_comm 42 l, Nat.mul_assoc] at b
  have pos := h.big
  have c := Nat.le_of_mul_le_mul_left b (by omega)
  change E.card ≤ _
  omega

set_option maxHeartbeats 600000 in
structure Net (k l : ℕ) where
  U : ℕ
  V : ℕ
  lower : precision l ≤ V
  order : V ≤ U
  upper : U ≤ 2^maxExponent k
  divide : U*V*2^(l+1) ∣ common k
  covers : ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^(l+1)) →
    Cover (precision l) V ((precision l+1)*U*2^(l+1)*m) (U*V*2^(l+1)*m)

set_option maxHeartbeats 600000 in
theorem Scale.has_net (h : Scale k l) : Nonempty (Net k l) := by
  obtain ⟨U,V,lo,ord,up,dvd,cov⟩ := SunTower.certified h.big h.lo
  exact ⟨⟨U,V,lo,ord,bound_U up,dvd,cov⟩⟩

set_option maxHeartbeats 600000 in
theorem Scale.capacity (h : Scale k l) (g : Net k l) (hi : i < k)
    (cheap : i ∉ expensive k l r) (ha : A ≤ star k l) :
    A*g.U ≤ available k r i := by
  have e : loss k r i ≤ cutoff l :=
    le_of_not_gt (fun t => cheap (mem_filter.mpr ⟨mem_range.mpr hi,t⟩))
  have dv := avail_dvd r hi
  have hp : 0 < loss k r i := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) dv)
    (Nat.pos_of_dvd_of_pos dv (Nat.factorial_pos _))
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ ≤ star k l*g.U*cutoff l := Nat.mul_le_mul (Nat.mul_le_mul_right _ ha) e
    _ ≤ _ := h.star_cutoff g.upper
    _ = _ := (Nat.mul_div_cancel' dv).symm

set_option maxHeartbeats 600000 in
theorem Scale.site (h : Scale k l) (g : Net k l) (hi : i < k)
    (cheap : i ∉ expensive k l r) (ha : A ≤ star k l) :
    ∃ W : ℕ, Cover (precision l) g.V W (available k r i) ∧ precision l*A ≤ W := by
  have full : g.U*g.V*2^(l+1) ∣ available k r i := by
    rw [avail_eq r ⟨i,hi⟩]
    exact g.divide.trans (common_dvd ..)
  obtain ⟨m,hm⟩ := full
  have dv := avail_dvd r hi
  have pos : 0 < m := Nat.pos_of_dvd_of_pos
    ((Nat.dvd_mul_left ..).trans (dvd_of_eq hm.symm)) (Nat.pos_of_dvd_of_pos dv (Nat.factorial_pos _))
  have smooth (p : ℕ) (prime : p.Prime) (div : p ∣ m) : p ≤ 2^(l+1) := by
    have md : m ∣ available k r i := (Nat.dvd_mul_left ..).trans (dvd_of_eq hm.symm)
    exact ((prime.dvd_factorial.mp (div.trans (md.trans dv))).trans (Nat.sub_le _ _)).trans h.hi.le
  have au := h.capacity g hi cheap ha
  have low : A*g.V ≤ g.U*2^(l+1)*m*g.V := by
    calc
      _ ≤ A*g.U := Nat.mul_le_mul_left _ g.order
      _ ≤ _ := au
      _ = _ := by rw [hm]; ring
  have pp : 0 < precision l := Nat.pow_pos (by decide)
  have size := Nat.le_of_mul_le_mul_right low (pp.trans_le g.lower)
  rw [hm]
  refine ⟨_,g.covers m pos smooth,?_⟩
  calc
    _ ≤ (precision l+1)*(g.U*2^(l+1)*m) := Nat.mul_le_mul (Nat.le_succ _) size
    _ = _ := by ring

end SunLong
end

-- largereview/LongAdjacent.lean
section
namespace SunLong

open Finset SunDigits SunTotals

variable {k l : ℕ}

set_option maxHeartbeats 650000 in
def span : List ℕ → List ℕ
  | [] => []
  | i::xs => i::(i+1)::span xs

set_option maxHeartbeats 650000 in
theorem span_length (xs : List ℕ) : (span xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [span,List.length_cons,List.length_cons,List.length_cons,ih]
    omega

set_option maxHeartbeats 650000 in
theorem span_append (xs ys : List ℕ) : span (xs++ys) = span xs ++ span ys := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.cons_append,span,ih]

set_option maxHeartbeats 650000 in
theorem vacant (F : Finset ℕ) (u v : ℕ) (h : 2*F.card+1 < v-u) :
    ∃ i : ℕ, u ≤ i ∧ i+1 < v ∧ i ∉ F ∧ i+1 ∉ F := by
  let P := F.image (fun i => i-1)
  have a : P.card ≤ F.card := card_image_le
  have b := card_union_le F P
  have c : (F ∪ P).card < (Ico u (v-1)).card := by rw [Nat.card_Ico]; omega
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card c
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  refine ⟨i,lo,by omega,fun d => out (mem_union_left _ d),?_⟩
  intro d
  exact out (mem_union_right _ (mem_image.mpr ⟨i+1,d,by simp⟩))

set_option maxHeartbeats 650000 in
theorem disjoint_starts (F : Finset ℕ) (u v m : ℕ) (h : 2*(F.card+2*m)+1 < v-u) :
    ∃ xs : List ℕ, xs.length=m ∧ (span xs).Nodup ∧
      ∀ i ∈ span xs, u ≤ i ∧ i < v ∧ i ∉ F := by
  induction m with
  | zero => exact ⟨[],rfl,List.nodup_nil,by simp [span]⟩
  | succ m ih =>
    obtain ⟨xs,len,ndp,allowed⟩ := ih (by omega)
    have a := List.toFinset_card_le (span xs)
    rw [span_length,len] at a
    have b := card_union_le F (span xs).toFinset
    obtain ⟨i,lo,hi,f,g⟩ := vacant (F ∪ (span xs).toFinset) u v (by omega)
    simp only [mem_union,List.mem_toFinset,not_or] at f g
    refine ⟨i::xs,by simp only [List.length_cons,len],?_,?_⟩
    · rw [span,List.nodup_cons,List.nodup_cons]
      refine ⟨?_,g.2,ndp⟩
      intro d
      rcases List.mem_cons.mp d with a|a
      · omega
      · exact f.2 a
    · intro j hj
      simp only [span,List.mem_cons] at hj
      rcases hj with rfl|rfl|mem
      · exact ⟨lo,by omega,f.1⟩
      · exact ⟨by omega,hi,g.1⟩
      · exact allowed j mem

set_option maxHeartbeats 650000 in
theorem Scale.make_digits (h : Scale k l) (xs : List ℕ) (j : ℕ)
    (pos : 0 < xs.length) (total : j + xs.length = nd k l)
    (hi : ∀ i ∈ span xs, i < k) :
    ∃ ds : List Digit, ∃ z : ℕ,
      Ready k (common k) (radix l) z (radix l ^ j) ds ∧
      width ds * radix l = radix l ^ xs.length ∧
      (digitsAt (common k) (radix l) z (radix l ^ j) ds).map Slot.site = span xs := by
  induction xs generalizing j with
  | nil => simp at pos
  | cons i xs ih =>
    obtain ⟨lo,_,bound⟩ := h.radix_size
    have site := hi (i+1) (by simp [span])
    have div (a : ℕ) (ha : 0 < a) (hb : a < 2*radix l) :
        a * radix l ^ j ∣ common k := h.digit (by omega) ha hb
    by_cases tail : xs = []
    · subst xs
      exact ⟨[],i,⟨lo,bound,site.le,fun a ha hb => div a ha (by omega)⟩,
        by simp [width],rfl⟩
    · have live : 0 < xs.length := by
        by_contra hp
        exact tail (List.length_eq_zero_iff.mp (by omega))
      rw [List.length_cons] at total
      obtain ⟨ds,z,ready,size,sites⟩ := ih (j+1) live (by omega)
        (fun a ha => hi a (by simp only [span,List.mem_cons]; exact Or.inr (Or.inr ha)))
      rw [pow_succ'] at ready sites
      refine ⟨(radix l,i)::ds,z,⟨lo,site.le,div,ready⟩,?_,?_⟩
      · rw [width,List.length_cons,pow_succ',Nat.mul_assoc,size]
      · simp only [digitsAt,List.map_cons,sites,span]

set_option maxHeartbeats 650000 in
def digitSlots (k l z : ℕ) (ds : List Digit) :=
  digitsAt (common k) (radix l) z 1 ds

set_option maxHeartbeats 650000 in
def digitSites (k l z : ℕ) (ds : List Digit) :=
  (digitSlots k l z ds).map Slot.site

set_option maxHeartbeats 650000 in
structure Reserved (k l : ℕ) (F : Finset ℕ) where
  ds : List Digit
  z : ℕ
  ready : Ready k (common k) (radix l) z 1 ds
  size : period k l = width ds * radix l
  unique : (digitSites k l z ds).Nodup
  free : ∀ i ∈ digitSites k l z ds, i < k ∧ i ∉ F
  P : Finset ℕ
  Q : Finset ℕ
  left_count : P.card ≤ nd k l + 1
  right_count : Q.card ≤ nd k l + 1
  left : ∀ i ∈ digitSites k l z ds, i < k/2 → i ∈ P
  right : ∀ i ∈ digitSites k l z ds, k/2 ≤ i → i ∈ Q

set_option maxHeartbeats 650000 in
theorem Scale.has_reserved (h : Scale k l) (F : Finset ℕ) (hf : 25*F.card ≤ 4*k) :
    Nonempty (Reserved k l F) := by
  have a := (h.free F.card hf).1
  obtain ⟨xs,ax,nx,fx⟩ := disjoint_starts F 0 (k/2) ((nd k l+1)/2) (by omega)
  obtain ⟨ys,ay,ny,fy⟩ := disjoint_starts F (k/2) k (nd k l/2) (by omega)
  have len : (xs++ys).length = nd k l := by rw [List.length_append]; omega
  have fs (i) (hi : i ∈ span (xs++ys)) : i < k ∧ i ∉ F := by
    rw [span_append,List.mem_append] at hi
    rcases hi with u|u
    · obtain ⟨_,b,c⟩ := fx i u
      exact ⟨by omega,c⟩
    · exact (fy i u).2
  obtain ⟨ds,z,ready,size,sites⟩ := h.make_digits (xs++ys) 0
    (len.symm ▸ h.count.1) (by omega) (fun i u => (fs i u).1)
  rw [len] at size
  rw [pow_zero] at ready sites
  change digitSites k l z ds = span (xs++ys) at sites
  refine ⟨⟨ds,z,ready,size.symm,?_,sites.symm ▸ fs,(span xs).toFinset,(span ys).toFinset,
    ?_,?_,?_,?_⟩⟩
  · rw [sites,span_append,List.nodup_append]
    refine ⟨nx,ny,?_⟩
    intro x hx y hy
    have l₁ := (fx x hx).2.1
    have l₂ := (fy y hy).1
    omega
  · have e := List.toFinset_card_le (span xs)
    rw [span_length,ax] at e
    omega
  · have e := List.toFinset_card_le (span ys)
    rw [span_length,ay] at e
    omega
  · intro i hi lo
    rw [sites,span_append,List.mem_append] at hi
    exact List.mem_toFinset.mpr (hi.resolve_right (fun e => lo.not_ge (fy i e).1))
  · intro i hi lo
    rw [sites,span_append,List.mem_append] at hi
    exact List.mem_toFinset.mpr (hi.resolve_left (fun e => lo.not_gt (fx i e).2.1))

end SunLong
end

-- largereview/LongEdges.lean
section
namespace SunLong

open Finset

variable {k l r : ℕ} {F P Q : Finset ℕ}

set_option maxHeartbeats 600000 in
def Safe (r : ℕ) (d : Reserved k l F) (i : ℕ) :=
  i < k ∧ i ∉ F ∧ i ∉ digitSites k l d.z d.ds ∧ i ∉ expensive k l r

set_option maxHeartbeats 600000 in
structure Sides (r : ℕ) (d : Reserved k l F) (P Q : Finset ℕ) : Prop where
  low : ∀ i ∈ P, Safe r d i ∧ 100*i ≤ 49*k
  high : ∀ i ∈ Q, Safe r d i ∧ 51*k ≤ 100*i

set_option maxHeartbeats 600000 in
theorem Sides.reduce {d : Reserved k l F} (s : Sides r d P Q) (i j : ℕ) :
    Sides r d (P.erase i) (Q.erase j) :=
  ⟨fun x hx => s.low x (mem_of_mem_erase hx),
   fun y hy => s.high y (mem_of_mem_erase hy)⟩

set_option maxHeartbeats 600000 in
theorem Scale.has_sides (h : Scale k l) (hr : 0 < r) (hf : 25*F.card ≤ 4*k)
    (d : Reserved k l F) :
    ∃ P Q : Finset ℕ, reserve k ≤ P.card ∧ reserve k ≤ Q.card ∧ Sides r d P Q := by
  let B := F ∪ expensive k l r
  let P := range (edge k) \ (B ∪ d.P)
  let Q := Ico (k-edge k) k \ (B ∪ d.Q)
  have n := h.few hr
  have v := (h.free F.card hf).2
  have b : B.card ≤ F.card + k/42 := (card_union_le ..).trans (Nat.add_le_add_left n _)
  have bound {E : Finset ℕ} (e : E.card ≤ nd k l+1) :
      (B ∪ E).card + reserve k ≤ edge k := by
    have w := card_union_le B E
    omega
  have small : edge k ≤ k/2 := by unfold edge; omega
  refine ⟨P,Q,?_,?_,⟨?_,?_⟩⟩
  · refine le_trans ?_ (le_card_sdiff ..)
    rw [card_range]
    have z := bound d.left_count
    omega
  · refine le_trans ?_ (le_card_sdiff ..)
    rw [Nat.card_Ico]
    have z := bound d.right_count
    omega
  · intro i hi
    simp only [P,B,mem_sdiff,mem_range,mem_union,not_or] at hi
    obtain ⟨a,⟨c,e⟩,f⟩ := hi
    have a' : i < k/2 := a.trans_le small
    refine ⟨⟨by omega,c,fun g => f (d.left i g a'),e⟩,?_⟩
    unfold edge at a
    omega
  · intro i hi
    simp only [Q,B,mem_sdiff,mem_Ico,mem_union,not_or] at hi
    obtain ⟨⟨a,t⟩,⟨c,e⟩,f⟩ := hi
    have a' : k/2 ≤ i := by omega
    refine ⟨⟨t,c,fun g => f (d.right i g a'),e⟩,?_⟩
    unfold edge at a
    omega

end SunLong
end

-- largereview/LongGeometry.lean
section
namespace SunLong
open SunSchedule SunNets


set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def region (k A : ℕ) : Region := ⟨A,(k:ℚ)/2,(k:ℚ)/200⟩
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def nextCap (X A : ℕ) := 128*A/X
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def residual (X A : ℕ) : ℚ := 127*(A:ℚ)/X
set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
def pairAt (k A p q X V W₁ W₂ D₁ D₂ : ℕ) : Pair :=
  ⟨p,q,X,V,W₁,W₂,D₁,D₂,128,residual X A,(k:ℚ)/2,region k (nextCap X A)⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem shares {k gap d V A ρ : ℚ} (k0 : 0 ≤ k) (a0 : 0 ≤ A)
    (v0 : 0 ≤ V) (r0 : 0 ≤ ρ) (low : k/100 ≤ gap) (high : gap ≤ k/2)
    (wide : d ≤ k) (rv : 1000*ρ ≤ A) (av : 1000*V ≤ A) :
    d*V ≤ (gap - k/200)*(A/2)-gap*ρ := by
  have a := mul_le_mul_of_nonneg_right low a0
  have b := mul_le_mul_of_nonneg_right high r0
  have c := mul_le_mul_of_nonneg_right wide v0
  have e := mul_le_mul_of_nonneg_left rv k0
  have f := mul_le_mul_of_nonneg_left av k0
  linarith only [a,b,c,e,f,mul_nonneg k0 a0]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem residual_ok {X A V : ℕ} (hx : 127000 ≤ X) (lo : X ≤ V) (am : 1000*V ≤ A) :
    2 ≤ residual X A ∧ (X:ℚ) * residual X A = (128-1)*(A:ℚ) ∧
    1000*residual X A ≤ (A:ℚ) := by
  have xp : 0 < (X:ℚ) := by exact_mod_cast (show 0 < X by omega)
  have res : 2 ≤ residual X A := by
    apply (le_div_iff₀ xp).mpr
    exact_mod_cast (show 2*X ≤ 127*A by omega)
  have eq : (X:ℚ) * residual X A = (128-1)*(A:ℚ) := by
    unfold residual
    field_simp
    ring
  refine ⟨res,eq,?_⟩
  have size : (127000:ℚ) ≤ X := by exact_mod_cast hx
  have d := mul_le_mul_of_nonneg_right size (show 0 ≤ residual X A by linarith only [res])
  linarith only [eq,d]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem legal {k A p q X V W₁ W₂ D₁ D₂ : ℕ}
    (hk : 0 < k) (xp : 127000 ≤ X) (xv : X ≤ V) (av : 1000*V ≤ A)
    (pl : 100*p ≤ 49*k) (qr : 51*k ≤ 100*q) (qk : q < k)
    (net₁ : Cover X V W₁ D₁) (net₂ : Cover X V W₂ D₂)
    (w₁ : X*A ≤ W₁) (w₂ : X*A ≤ W₂) :
    Legal (region k A) (pairAt k A p q X V W₁ W₂ D₁ D₂) := by
  obtain ⟨res,goal,rv⟩ := residual_ok xp xv av
  have a0 : (0:ℚ) ≤ A := Nat.cast_nonneg _
  have k0 : (0:ℚ) ≤ k := Nat.cast_nonneg _
  have v0 : (0:ℚ) ≤ V := Nat.cast_nonneg _
  have p0 : (0:ℚ) ≤ p := Nat.cast_nonneg _
  have p1 : 100*(p:ℚ) ≤ 49*(k:ℚ) := by exact_mod_cast pl
  have q1 : 51*(k:ℚ) ≤ 100*(q:ℚ) := by exact_mod_cast qr
  have q2 : (q:ℚ) ≤ k := by exact_mod_cast qk.le
  have r0 : 0 ≤ residual X A := by linarith only [res]
  have av' : 1000*(V:ℚ) ≤ A := by exact_mod_cast av
  have wide : (q:ℚ)-p ≤ k := by linarith only [q2,p0]
  have xpos : 0 < X := by omega
  have low : nextCap X A * X ≤ 128*A := Nat.div_mul_le_self .. 
  have high : 128*A < (nextCap X A+1)*X := (Nat.div_lt_iff_lt_mul xpos).mp (Nat.lt_succ_self _)
  refine ⟨xpos,by norm_num [pairAt],res,goal,?_,?_,(show p < q by omega),?_,?_,?_,?_,?_,?_,?_,
    net₁,net₂,?_,?_⟩
  · simp only [pairAt,region]
    exact_mod_cast low
  · simp only [pairAt,region]
    exact_mod_cast high
  · simp only [pairAt,region]
    exact abs_le.mpr ⟨by linarith only [p0],by linarith only [p1,k0]⟩
  · simp only [pairAt,region]
    exact abs_le.mpr ⟨by linarith only [q1,k0],by linarith only [q2]⟩
  · simp only [pairAt,region]
    linarith only [k0]
  · simp only [pairAt,region]
    linarith only [k0,p1]
  · simp only [pairAt,region]
    linarith only [k0,q1]
  · simp only [pairAt,region]
    rw [sub_right_comm ((k:ℚ)/2)]
    exact shares k0 a0 v0 r0 (by linarith only [p1]) (by linarith only [p0]) wide rv av'
  · simp only [pairAt,region]
    exact shares k0 a0 v0 r0 (by linarith only [q1]) (by linarith only [q2]) wide rv av'
  · simp only [pairAt,region]
    exact_mod_cast w₁
  · simp only [pairAt,region]
    exact_mod_cast w₂

set_option maxHeartbeats 900000 in
set_option maxRecDepth 5000 in
theorem terminal {k T A : ℕ} (a : 2*k*A+2 ≤ T) : Valid k T (region k A) [] := by
  have k0 : (0:ℚ) ≤ k := Nat.cast_nonneg _
  exact ⟨a,by simp only [region]; linarith only [k0],by simp only [region]; linarith only [k0]⟩

end SunLong
end

-- largereview/LongPlan.lean
section
namespace SunLong
open Finset SunSchedule SunTotals


variable {k l A r : ℕ} {F P Q : Finset ℕ}

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
def ordinary : List Pair → List Slot
  | [] => []
  | b::bs => ⟨b.p,b.D₁,1⟩ :: ⟨b.q,b.D₂,1⟩ :: ordinary bs

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
theorem layout_split (d : Reserved k l F) (ms : List Pair) :
    layout (common k) (radix l) d.z d.ds ms =
      ordinary ms ++ digitSlots k l d.z d.ds := by
  induction ms with
  | nil => rfl
  | cons b bs ih => simp only [layout,ordinary,ih,List.cons_append]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
theorem Scale.nonterminal (h : Scale k l) (g : Net k l)
    (live : ¬2*k*A+2 ≤ period k l) : 1000*g.V ≤ A := by
  have a := h.hk
  have b := h.time_lower (g.order.trans g.upper)
  by_contra small
  have e : A+1 ≤ 1000*g.V := by omega
  have h₁ := Nat.mul_le_mul_left (2*k) e
  rw [Nat.mul_add,Nat.mul_one,show 2*k*(1000*g.V) = 2000*k*g.V by ring] at h₁
  omega

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
theorem Scale.shrunk (h : Scale k l) (A : ℕ) :
    nextCap (precision l) A * delay l ≤ A ∧ nextCap (precision l) A ≤ A := by
  have lo := h.shrink.1
  have e : nextCap (precision l) A * precision l ≤ 128*A := Nat.div_mul_le_self ..
  have reduced : nextCap (precision l) A * delay l ≤ A := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128)
    rw [Nat.mul_left_comm,lo]
    exact e
  have pos : 1 ≤ delay l := Nat.pow_pos (by decide)
  exact ⟨reduced,(Nat.mul_one _).symm.le.trans ((Nat.mul_le_mul_left _ pos).trans reduced)⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
structure Chosen (k l r A : ℕ) (P Q : Finset ℕ) where
  ms : List Pair
  valid : Valid k (period k l) (region k A) ms
  unique : ((ordinary ms).map Slot.site).Nodup
  used : ∀ z ∈ ordinary ms, (z.site ∈ P ∨ z.site ∈ Q) ∧
    z.modulus = available k r z.site

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
theorem Sides.separate {d : Reserved k l F} (s : Sides r d P Q) (hk : 0 < k)
    {p q : ℕ} (hp : p ∈ P) (hq : q ∈ Q) :
    p < q ∧ p ∉ Q ∧ q ∉ P := by
  have a := (s.low p hp).2
  have b := (s.high q hq).2
  exact ⟨by omega,fun h => by have c := (s.high p h).2; omega,
    fun h => by have c := (s.low q h).2; omega⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
theorem Chosen.avoids {p q : ℕ} (m : Chosen k l r A (P.erase p) (Q.erase q))
    (left : p ∉ Q) (right : q ∉ P) (i : ℕ) (hi : i ∈ (ordinary m.ms).map Slot.site) :
    i ≠ p ∧ i ≠ q := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
  rcases (m.used z hz).1 with he|he
  · obtain ⟨a,b⟩ := mem_erase.mp he
    exact ⟨a,fun e => right (e ▸ b)⟩
  · obtain ⟨a,b⟩ := mem_erase.mp he
    exact ⟨fun e => left (e ▸ b),a⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
theorem Scale.run (h : Scale k l) (g : Net k l) {d : Reserved k l F}
    (n : ℕ) (pcount : n ≤ P.card) (qcount : n ≤ Q.card) (s : Sides r d P Q)
    (starMax : A ≤ star k l) (budget : A < delay l ^ n) :
    Nonempty (Chosen k l r A P Q) := by
  have large := h.hk
  have enough := h.shrink.2
  induction n generalizing P Q A with
  | zero =>
    have z : A = 0 := by rw [pow_zero] at budget; omega
    have stop : 2*k*A+2 ≤ period k l := by
      by_contra live
      have av := h.nonterminal g live
      have lo := g.lower
      omega
    exact ⟨⟨[],terminal stop,List.nodup_nil,by simp [ordinary]⟩⟩
  | succ n ih =>
    by_cases stop : 2*k*A+2 ≤ period k l
    · exact ⟨⟨[],terminal stop,List.nodup_nil,by simp [ordinary]⟩⟩
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < P.card)
    obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < Q.card)
    obtain ⟨sep,left,right⟩ := s.separate (by omega) hp hq
    obtain ⟨⟨pk,_,_,cheapP⟩,pl⟩ := s.low p hp
    obtain ⟨⟨qk,_,_,cheapQ⟩,qr⟩ := s.high q hq
    obtain ⟨W₁,net₁,w₁⟩ := h.site g pk cheapP starMax
    obtain ⟨W₂,net₂,w₂⟩ := h.site g qk cheapQ starMax
    let b := pairAt k A p q (precision l) g.V W₁ W₂ (available k r p) (available k r q)
    have step : Legal (region k A) b :=
      legal (by omega) enough g.lower (h.nonterminal g stop) pl qr qk net₁ net₂ w₁ w₂
    obtain ⟨div,small⟩ := h.shrunk A
    rw [pow_succ] at budget
    have smaller := Nat.lt_of_mul_lt_mul_right (div.trans_lt budget)
    obtain ⟨m⟩ := ih (P:=P.erase p) (Q:=Q.erase q)
      (by rw [card_erase_of_mem hp]; omega) (by rw [card_erase_of_mem hq]; omega)
      (s.reduce p q) (small.trans starMax) smaller
    refine ⟨⟨b::m.ms,⟨step,m.valid⟩,?_,?_⟩⟩
    · change (p::q::(ordinary m.ms).map Slot.site).Nodup
      rw [List.nodup_cons,List.nodup_cons]
      have skip := m.avoids left right
      exact ⟨fun e => (List.mem_cons.mp e).elim sep.ne (fun e => (skip _ e).1 rfl),
        fun e => (skip _ e).2 rfl,m.unique⟩
    · intro z hz
      rw [ordinary,List.mem_cons,List.mem_cons] at hz
      rcases hz with rfl|rfl|mem
      · exact ⟨Or.inl hp,rfl⟩
      · exact ⟨Or.inr hq,rfl⟩
      · obtain ⟨u,v⟩ := m.used z mem
        exact ⟨u.imp mem_of_mem_erase mem_of_mem_erase,v⟩

end SunLong
end

-- largereview/LongLayout.lean
section
namespace SunLong

open Finset SunDigits SunSchedule SunTotals

variable {k l A r T G z j P : ℕ} {ds : List Digit}

set_option maxHeartbeats 700000 in
theorem digit_cost (rd : Ready k G z j P ds) :
    mass (base (digitsAt G z j P ds)) + 3*P ≤ 3*(width ds*z*P) := by
  induction ds generalizing P with
  | nil =>
    have lo := Nat.mul_le_mul_right P (show 2 ≤ z from rd.1)
    simp only [digitsAt,base,mass,width,Nat.one_mul]
    omega
  | cons u ds ih =>
    obtain ⟨b,i⟩ := u
    obtain ⟨hb,_,_,tail⟩ := rd
    have lo := Nat.mul_le_mul_right P hb
    have cost := ih tail
    simp only [digitsAt,base,mass,width]
    rw [show b*width ds*z*P = width ds*z*(b*P) by ring]
    omega

set_option maxHeartbeats 700000 in
theorem digits_common (v : Slot) (hv : v ∈ digitsAt G z j P ds) : v.modulus = G := by
  induction ds generalizing P with
  | nil =>
    simp only [digitsAt,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl <;> rfl
  | cons u ds ih =>
    obtain ⟨b,i⟩ := u
    rw [digitsAt,List.mem_cons,List.mem_cons] at hv
    rcases hv with rfl|rfl|a
    · rfl
    · rfl
    · exact ih a

set_option maxHeartbeats 700000 in
theorem layout_cost (rd : Ready k G z j 1 ds) (per : T = width ds*z) (ms : List Pair) :
    mass (base (layout G z j ds ms)) ≤ (layout G z j ds ms).length + 3*T := by
  induction ms with
  | nil =>
    have c := digit_cost rd
    rw [Nat.mul_one,← per] at c
    rw [layout]
    omega
  | cons b bs ih =>
    simp only [layout,base,mass,List.length_cons]
    omega

set_option maxHeartbeats 700000 in
structure ReadyPlan (k l r A : ℕ) (fixed : List Row) where
  z : ℕ
  ds : List Digit
  ms : List Pair
  ready : Ready k (common k) (radix l) z 1 ds
  size : period k l = width ds * radix l
  valid : Valid k (period k l) (region k A) ms
  fresh : (fixed.map Prod.fst ++
    (layout (common k) (radix l) z ds ms).map Slot.site).Nodup
  bound : ∀ i ∈ fixed.map Prod.fst ++ (layout (common k) (radix l) z ds ms).map Slot.site,
    i < k
  flex : ∀ s ∈ layout (common k) (radix l) z ds ms, ∀ i : Fin k, i.val = s.site →
    s.modulus ∣ SunBlock.available r i

set_option maxHeartbeats 700000 in
theorem Scale.plan (h : Scale k l) (hr : 0 < r) (fixed : List Row)
    (unique : (fixed.map Prod.fst).Nodup)
    (bound : ∀ x ∈ fixed, x.1 < k) (size : 25*fixed.length ≤ 4*k) (ha : A ≤ star k l) :
    Nonempty (ReadyPlan k l r A fixed) := by
  let F := (fixed.map Prod.fst).toFinset
  have card : 25*F.card ≤ 4*k := by
    have a := List.toFinset_card_le (fixed.map Prod.fst)
    rw [List.length_map] at a
    exact (Nat.mul_le_mul_left _ a).trans size
  obtain ⟨d⟩ := h.has_reserved F card
  obtain ⟨u,v,uc,vc,sides⟩ := h.has_sides hr card d
  obtain ⟨g⟩ := h.has_net
  obtain ⟨m⟩ := h.run g (reserve k) uc vc sides ha (ha.trans_lt h.start_small)
  have good (i : ℕ) (mem : i ∈ (ordinary m.ms).map Slot.site) : Safe r d i := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    rcases (m.used x hx).1 with a|a
    · exact (sides.low _ a).1
    · exact (sides.high _ a).1
  have usable (i : ℕ) (mem : i ∈ (layout (common k) (radix l) d.z d.ds m.ms).map Slot.site) :
      i < k ∧ i ∉ F := by
    rw [layout_split d,List.map_append,List.mem_append] at mem
    rcases mem with a|a
    · exact ⟨(good i a).1,(good i a).2.1⟩
    · exact d.free _ a
  refine ⟨⟨d.z,d.ds,m.ms,d.ready,d.size,m.valid,?_,?_,?_⟩⟩
  · refine List.nodup_append.mpr ⟨unique,?_,?_⟩
    · rw [layout_split d,List.map_append]
      refine List.nodup_append.mpr ⟨m.unique,d.unique,?_⟩
      intro i hi j hj eq
      subst j
      exact (good _ hi).2.2.1 hj
    · intro i hi j hj eq
      subst j
      exact (usable _ hj).2 (List.mem_toFinset.mpr hi)
  · intro i mem
    rcases List.mem_append.mp mem with a|a
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
      exact bound x hx
    · exact (usable _ a).1
  · intro s hs i eq
    rw [layout_split d,List.mem_append] at hs
    rcases hs with a|a
    · rw [(m.used _ a).2,← eq,avail_eq]
    · rw [digits_common s a]
      exact common_dvd r i

end SunLong
end

-- lean/SunInitial.lean
section
namespace SunInitial

theorem bounds {k n r s T b c : ℕ} (hk : 4096 ≤ k) (small : 256*b ≤ s)
    (t : T ≤ s) (c0 : c ≤ k*b) (lo : (2*r+k-1)*s ≤ 2*n)
    (hi : 2*n ≤ (2*r+k+1)*s) :
    200*(s*r)+200*c+200*(T/2)+100*(k*(s-b)) ≤ 200*n+k*(s-b) ∧
    200*n ≤ 200*(s*r)+200*c+200*(T/2)+101*(k*(s-b)) := by
  have k₁ : 4096*s ≤ k*s := Nat.mul_le_mul_right _ hk
  have k₂ : 256*(k*b) ≤ k*s := by
    rw [← Nat.mul_assoc,Nat.mul_comm 256,Nat.mul_assoc]
    exact Nat.mul_le_mul_left k small
  have k₃ : k*(s-b) = k*s-k*b := Nat.mul_sub k s b
  rw [Nat.sub_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc, Nat.mul_comm r s] at lo
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc, Nat.mul_comm r s] at hi
  omega

theorem inside {k n r s T b c : ℕ} (hk : 4096 ≤ k) (small : 256*b ≤ s)
    (t : T ≤ s) (c0 : c ≤ k*b) (lo : (2*r+k-1)*s ≤ 2*n)
    (hi : 2*n ≤ (2*r+k+1)*s) :
    SunSchedule.Inside ⟨s,(k:ℚ)/2,(k:ℚ)/200⟩ (s-b)
      ((n:ℤ) - ↑(s*r) - ↑c - ↑(T/2 : ℕ)) := by
  obtain ⟨u,v⟩ := bounds hk small t c0 lo hi
  refine ⟨show s ≤ 2*(s-b) by omega, Nat.sub_le _ _, ?_⟩
  have hu : 200*(↑(s*r) : ℚ)+200*c+200*↑(T/2 : ℕ)+100*(k*↑(s-b : ℕ)) ≤
      200*(n:ℚ)+k*↑(s-b : ℕ) := by exact_mod_cast u
  have hv : 200*(n:ℚ) ≤ 200*(↑(s*r) : ℚ)+200*c+200*↑(T/2 : ℕ)+101*(k*↑(s-b : ℕ)) := by
    exact_mod_cast v
  dsimp only
  rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast]
  exact abs_le.mpr ⟨by linarith only [hu],by linarith only [hv]⟩

end SunInitial
end

-- lean/PrimeBound.lean
section
namespace SunPrimeBound
open Nat Finset

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def over (n : ℕ) : ℕ :=
  if n ≤ 60 ∨ n.gcd (Nat.factorial 60) = 1 then 1 else 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
private theorem bound_next (n : ℕ) :
    (n+1).primeCounting ≤ n.primeCounting + over (n+1) := by
  simp only [← primesLE_card_eq_primeCounting, primesLE_succ]
  split
  next hp =>
    rw [Finset.card_insert_of_notMem (Nat.notMem_primesLE n)]
    have h : n+1 ≤ 60 ∨ (n+1).gcd (Nat.factorial 60) = 1 := by
      by_cases hn : n+1 ≤ 60
      · exact Or.inl hn
      · exact Or.inr (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one
    simp only [over, if_pos h, le_refl]
  next => exact Nat.le_add_right _ _

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, b, c => decide (b ≤ c)
  | r+1, a, b, c =>
    let b' := b + over (a+1)
    decide (a+1 < 4096 ∨ 25*b' ≤ 4*(a+1)) && scan r (a+1) b' c

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem scan_ok {r a b c : ℕ} (test : scan r a b c = true)
    (hb : a.primeCounting ≤ b) :
    (a+r).primeCounting ≤ c ∧
      ∀ n, a < n → n ≤ a+r → 4096 ≤ n → 25*n.primeCounting ≤ 4*n := by
  induction r generalizing a b with
  | zero =>
    simp only [scan, decide_eq_true_eq] at test
    exact ⟨hb.trans test,by intros; omega⟩
  | succ r ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at test
    have step := (bound_next a).trans (Nat.add_le_add_right hb (over (a+1)))
    obtain ⟨endpt,rest⟩ := ih test.2 step
    rw [show a+r.succ = a+1+r by omega]
    refine ⟨endpt,?_⟩
    intro n hlo hhi hn
    by_cases he : n = a+1
    · subst n
      omega
    · exact rest n (by omega) hhi hn

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def boxes : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | c :: cs, a, b => scan 256 a b c && boxes cs (a+256) c

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem boxes_ok {cs : List ℕ} {a b : ℕ} (h : boxes cs a b = true)
    (hb : a.primeCounting ≤ b) :
    ∀ n, a < n → n ≤ a+256*cs.length → 4096 ≤ n → 25*n.primeCounting ≤ 4*n := by
  induction cs generalizing a b with
  | nil => simp only [List.length_nil]; intros; omega
  | cons c cs ih =>
    simp only [boxes, Bool.and_eq_true] at h
    obtain ⟨endpt,before⟩ := scan_ok h.1 hb
    intro n hlo hhi hn
    rw [List.length_cons] at hhi
    by_cases le : n ≤ a+256
    · exact before n hlo le hn
    · exact ih h.2 endpt n (by omega) (by omega) hn

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def cs : List ℕ := [97, 140, 178, 215, 250, 285, 321, 352, 385, 418, 452, 482, 511, 545, 576, 609, 640, 671, 701, 738, 764, 798, 835, 865, 902, 930, 967, 996, 1027, 1063, 1096, 1128, 1160, 1193, 1225, 1261, 1297, 1328, 1362, 1395, 1427, 1461, 1495, 1528, 1560, 1589, 1626, 1661, 1696, 1729, 1764, 1797, 1828, 1860, 1896, 1927, 1962, 1996, 2030, 2068, 2100, 2135, 2171, 2203]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem range_check : boxes cs 0 0 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem base {n : ℕ} (lo : 4096 ≤ n) (hi : n ≤ 16384) :
    25*n.primeCounting ≤ 4*n := by
  have h : cs.length = 64 := by decide
  exact boxes_ok range_check (by simp) n (by omega) (by rw [h]; omega) lo

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem upper_half {n : ℕ} (h : 16384 ≤ n) :
    13*(n.primeCounting - ((n+1)/2).primeCounting) ≤ n := by
  let m := (n+1)/2
  let s := primesLE n \ primesLE m
  have hm : m ≤ n := by unfold m; omega
  have lower : (2^13)^s.card ≤ ∏ p ∈ s, p := by
    calc
      _ = ∏ _p ∈ s, (2^13 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ s, p := by
        refine Finset.prod_le_prod (by intros; omega) ?_
        intro p hp
        simp only [s, Finset.mem_sdiff, Nat.mem_primesLE, m] at hp
        by_contra small
        exact hp.2 ⟨by omega,hp.1.2⟩
  have dvd : (∏ p ∈ s, p) ∣ Nat.choose n m := by
    refine Finset.prod_primes_dvd _ (fun _ hp =>
      (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).prime) ?_
    intro p hp
    simp only [s, Finset.mem_sdiff, Nat.mem_primesLE] at hp
    have pgt : m < p := by
      by_contra hn
      exact hp.2 ⟨by omega,hp.1.2⟩
    exact hp.1.2.dvd_choose pgt (by unfold m at *; omega) hp.1.1
  have pow := lower.trans ((Nat.le_of_dvd (Nat.choose_pos hm) dvd).trans
    (Nat.choose_le_two_pow n m))
  have card : s.card = n.primeCounting - m.primeCounting := by
    rw [show s = primesLE n \ primesLE m from rfl, Finset.card_sdiff_of_subset
      (Nat.primesLE_mono hm), primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting]
  rw [← pow_mul, card] at pow
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp pow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem main (n : ℕ) (h : 4096 ≤ n) : 25*n.primeCounting ≤ 4*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 16384
    · exact base h small
    have a := upper_half (n := n) (by omega)
    have b := ih ((n+1)/2) (by omega) (by omega)
    omega

end SunPrimeBound
end

-- lean/SunOwners.lean
section
open Finset
namespace SunStart

def owners {k : ℕ} (J : ℕ → Fin k) : Finset (Fin k) := k.primesBelow.image J

def payment {k : ℕ} (J : ℕ → Fin k) (i : Fin k) : ℕ :=
  ∏ p ∈ k.primesBelow with J p = i, p ^ (SunBlock.cap i).factorization p

theorem cap_pos {k : ℕ} (i : Fin k) : 0 < SunBlock.cap i :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem partial_prod (s : Finset ℕ) {m : ℕ} (h : 0 < m) :
    (∏ p ∈ s, p^m.factorization p) ∣ m := by
  let t := s ∪ m.primeFactors
  have sub : m.primeFactors ⊆ t := subset_union_right
  have hprod : ∏ p ∈ t, p ^ m.factorization p = m := by
    calc
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        apply (Finset.prod_subset sub _).symm
        intro p _ hout
        have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hout
        simp [hz]
      _ = m := (Nat.prod_primeFactors_pow_factorization h.ne').symm
  exact (Finset.prod_dvd_prod_of_subset s t (fun p => p ^ m.factorization p)
    subset_union_left).trans hprod.dvd

theorem pay_cap {k : ℕ} (J : ℕ → Fin k) (i : Fin k) :
    payment J i ∣ SunBlock.cap i := partial_prod _ (cap_pos i)

theorem pay_pos {k : ℕ} (J : ℕ → Fin k) (i : Fin k) : 0 < payment J i := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1).pos _

theorem pay_max {k : ℕ} (J : ℕ → Fin k) {p : ℕ} (hp : p.Prime) (h : p < k) :
    p ^ (SunBlock.cap (J p)).factorization p ∣ payment J (J p) :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨h,hp⟩, rfl⟩)

theorem cap_budget {k : ℕ} (i : Fin k) : SunBlock.cap i ∣ (k-1).factorial :=
  (SunDefects.cap_dvd (r := 1) i).trans (Nat.gcd_dvd_left _ _)

theorem pay_product {k : ℕ} (J : ℕ → Fin k) :
    (∏ i ∈ owners J, payment J i) ∣ (k-1).factorial := by
  let f := fun p : ℕ => p ^ (SunBlock.cap (J p)).factorization p
  have e : (∏ i ∈ owners J, payment J i) = ∏ p ∈ k.primesBelow, f p := by
    rw [← Finset.prod_fiberwise_of_maps_to
      (show ∀ p ∈ k.primesBelow, J p ∈ owners J from fun p hp => mem_image_of_mem J hp) f]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro p hp
    dsimp only [f]
    rw [(mem_filter.mp hp).2]
  rw [e]
  apply dvd_trans _ (partial_prod k.primesBelow (Nat.factorial_pos (k-1)))
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  exact pow_dvd_pow p
    ((Nat.factorization_le_iff_dvd (cap_pos (J p)).ne' (Nat.factorial_ne_zero _)).mpr
      (cap_budget (J p)) p)

theorem pay_odd {k : ℕ} (J : ℕ → Fin k) {i : Fin k} (ne : J 2 ≠ i) :
    ¬2 ∣ payment J i := by
  intro hd
  obtain ⟨p,hp,d⟩ := Nat.prime_two.prime.exists_mem_finset_dvd hd
  obtain ⟨prime,pay⟩ := mem_filter.mp hp
  have e : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow d
  have t := (Nat.dvd_prime (Nat.prime_of_mem_primesBelow prime)).mp e
  rcases t with h|h
  · omega
  · exact ne (by rw [h]; exact pay)

theorem pay_small {k : ℕ} (J : ℕ → Fin k) {i : Fin k} (ne : J 2 ≠ i) :
    payment J i ≤ (k-1).factorial / 2^((k-1).factorial.factorization 2) := by
  apply (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < (2:ℕ)) _)).mpr
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  exact (Nat.prime_two.coprime_pow_of_not_dvd (pay_odd J ne)).mul_dvd_of_dvd_of_dvd
    ((pay_cap J i).trans (cap_budget i)) (Nat.ordProj_dvd _ _)

theorem owner_count {k : ℕ} (J : ℕ → Fin k) : (owners J).card ≤ k.primeCounting := by
  refine Finset.card_image_le.trans ?_
  rw [Nat.primesBelow_card_eq_primeCounting',← Nat.primeCounting_sub_one]
  exact Nat.monotone_primeCounting (Nat.sub_le _ _)

end SunStart
end

-- lean/SunStartAPI.lean
section
namespace SunStart

def Selection (k n : ℕ) : Prop :=
  ∀ ell : ℕ, 2^ell ≤ k → k < 2^(ell+1) → ∀ s : ℕ, 0 < s →
    (31 : ℕ).factorial ∣ s → s ≤ (k-1).factorial →
    ∃ r q : ℕ, ∃ fixed : List SunTotals.Row,
      0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      (fixed.map Prod.fst).Nodup ∧ (∀ x ∈ fixed, x.1 < k) ∧ 25*fixed.length ≤ 4*k ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i) ∧
      SunBlock.Protected k r fixed ∧
      (let h := k/2-1-2^(ell+1)/32
       let M := (k-1).factorial
       SunTotals.mass fixed ≤ max (h.factorial*(k-1-h).factorial)
         (M / 2^(M.factorization 2)) + k*Nat.sqrt M)

end SunStart
end

-- lean/SunCircle.lean
section
namespace SunStart
open Finset

theorem circle (n L : ℕ) (hl : 0 < L) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 31 ∧ ∃ b : ℕ,
      q*n ≤ b*(32*L)+L ∧ b*(32*L) ≤ q*n+L := by
  let D := 32*L
  let v := fun i : ℕ => i*n % D
  let a := fun i : ℕ => i*n / D
  have decomp (i) : v i + a i * D = i*n := by
    rw [Nat.mul_comm (a i) D]
    exact Nat.mod_add_div _ _
  have inside (i j : ℕ) (e : v i / L = v j / L) : v i ≤ v j + L := by
    have a1 := Nat.mod_add_div (v i) L
    have a2 := Nat.mod_add_div (v j) L
    have a3 := Nat.mod_lt (v i) hl
    rw [e] at a1
    omega
  by_contra! no
  let bin := fun i : ℕ => v i / L
  have map : Set.MapsTo bin (↑(Icc (1:ℕ) 31)) (↑(Icc (1:ℕ) 30)) := by
    intro i h
    obtain ⟨ih,iu⟩ := Finset.mem_Icc.mp h
    have l : L < v i := by
      by_contra! e
      have j := no i ih iu (a i)
      have := decomp i
      change (i*n ≤ a i*D+L → i*n+L < a i*D) at j
      omega
    have u : v i < 31 * L := by
      by_contra! e
      have j := no i ih iu (a i + 1)
      have := decomp i
      have sub : v i < D := Nat.mod_lt _ (by dsimp [D]; omega)
      change (i*n ≤ (a i+1)*D+L → i*n+L < (a i+1)*D) at j
      rw [Nat.add_mul, Nat.one_mul] at j
      have hd : D = 32*L := rfl
      omega
    apply Finset.mem_Icc.mpr
    constructor
    · exact (Nat.le_div_iff_mul_le hl).mpr (by omega)
    · have h' := (Nat.div_lt_iff_lt_mul hl).mpr u
      exact Nat.le_of_lt_succ h'
  have clash (i j : ℕ) (hij : j < i) (hu : i ≤ 31) (e : bin i = bin j) : False := by
    have left := inside i j e
    have right := inside j i e.symm
    have e1 := decomp i
    have e2 := decomp j
    have le : a j ≤ a i := Nat.div_le_div_right (Nat.mul_le_mul_right n hij.le)
    have t := no (i-j) (by omega) (by omega) (a i - a j)
    change ((i-j)*n ≤ (a i-a j)*D+L → (i-j)*n+L < (a i-a j)*D) at t
    rw [Nat.sub_mul,Nat.sub_mul] at t
    omega
  obtain ⟨i,hi,j,hj,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show (Icc (1:ℕ) 30).card < (Icc (1:ℕ) 31).card by decide) map
  rcases lt_or_gt_of_ne ne with h|h
  · exact clash j i h (Finset.mem_Icc.mp hj).2 e.symm
  · exact clash i j h (Finset.mem_Icc.mp hi).2 e

end SunStart
end

-- lean/SunPosition.lean
section
namespace SunStart

theorem scale {B s : ℕ} (n : ℕ) (hb : 32 ∣ B) (pb : 0 < B)
    (ps : 0 < s) (div : (31 : ℕ).factorial ∣ s) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ 31 ∧ 0 < s/q ∧ s/q ≤ s ∧
      n ≤ b*B*(s/q)+(B/32)*(s/q) ∧ b*B*(s/q) ≤ n+(B/32)*(s/q) := by
  have fac := Nat.mul_div_cancel' hb
  have pos : 0 < B/32 := by omega
  obtain ⟨q,hl,hu,b,left,right⟩ := circle n ((B/32)*s) (Nat.mul_pos pos ps)
  have qd : q ∣ s := (Nat.dvd_factorial hl hu).trans div
  have qs := Nat.mul_div_cancel' qd
  have h : 0 < s/q := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at qs
    omega
  rw [← Nat.mul_assoc 32, fac] at left right
  refine ⟨q,b,hl,hu,h,Nat.div_le_self _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q*n ≤ b*(B*s)+(B/32)*s := left
      _ = b*(B*(q*(s/q)))+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q * (b*B*(s/q)) = b*(B*(q*(s/q))) := by ring
      _ = b*(B*s) := by rw [qs]
      _ ≤ q*n+(B/32)*s := right
      _ = q*n+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring

theorem round_start {n k S : ℕ} (hs : 0 < S) (hk : 3 ≤ k) (target : k*S ≤ n) :
    ∃ r : ℕ, 0 < r ∧ (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S := by
  let x := 2*n+S-k*S
  let r := x/(2*S)
  have e := Nat.mod_add_div x (2*S)
  have v := Nat.mod_lt x (show 0 < 2*S by omega)
  have u : 3*S ≤ k*S := Nat.mul_le_mul_right _ hk
  have b : 0 < r := (Nat.le_div_iff_mul_le (show 0 < 2*S by omega)).mpr
    (by dsimp [x]; omega)
  have h : x = 2*n+S-k*S := rfl
  change x % (2*S) + 2*S*r = x at e
  rw [show 2*S*r=2*r*S by ring] at e
  refine ⟨r,b,?_,?_⟩
  · rw [Nat.sub_mul,Nat.add_mul,Nat.one_mul]
    omega
  · rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega

def Central {k : ℕ} (r B : ℕ) (h : ℕ) (j : Fin k) : Prop :=
  h ≤ j.val ∧ h ≤ k-1-j.val ∧ B ∣ r+j.val

theorem central {n k S B r b : ℕ} (hs : 0 < S) (hk : 50 ≤ k) (hb : B ≤ 2*k)
    (lo : (2*r+k-1)*S ≤ 2*n) (hi : 2*n ≤ (2*r+k+1)*S)
    (left : n ≤ b*B*S+(B/32)*S) (right : b*B*S ≤ n+(B/32)*S) :
    ∃ j : Fin k, Central r B (k/2-1-B/32) j := by
  have a : 2*r+k-1 ≤ 2*(b*B)+2*(B/32) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2]
    omega
  have c : 2*(b*B) ≤ 2*r+k+1+2*(B/32) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2]
    omega
  refine ⟨⟨b*B-r,by omega⟩,?_,?_,?_⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp
    rw [Nat.add_sub_of_le (show r ≤ b*B by omega)]
    exact dvd_mul_left _ _

theorem position {k n s ell : ℕ} (hk : 50 ≤ k) (hn : k.factorial ≤ n)
    (low : 2^ell ≤ k) (high : k < 2^(ell+1)) (ps : 0 < s)
    (div : (31 : ℕ).factorial ∣ s) (lim : s ≤ (k-1).factorial) :
    ∃ r q : ℕ, 0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      ∃ j : Fin k, Central r (2^(ell+1)) (k/2-1-2^(ell+1)/32) j := by
  have he : 5 ≤ ell+1 := by
    by_contra! f
    have h : 2^(ell+1) ≤ (2:ℕ)^5 := Nat.pow_le_pow_right (by decide) f.le
    omega
  have hb : 32 ∣ (2:ℕ)^(ell+1) := pow_dvd_pow 2 he
  obtain ⟨q,b,ql,qu,h,p,left,right⟩ := scale n hb (pow_pos (by decide) _) ps div
  have hl : k*(s/q) ≤ n := by
    apply (Nat.mul_le_mul_left k (p.trans lim)).trans
    rwa [Nat.mul_factorial_pred (by omega)]
  obtain ⟨r,pr,back,ahead⟩ := round_start h (by omega) hl
  have hu : 2^(ell+1) ≤ 2*k := by rw [pow_succ]; omega
  exact ⟨r,q,pr,ql,qu,⟨back,ahead⟩,central h hk hu back ahead left right⟩

theorem top_two {k ell r h : ℕ} {j : Fin k}
    (hr : 0 < r) (hu : k < 2^(ell+1)) (c : Central r (2^(ell+1)) h j)
    (i : Fin k) (le : (r+j.val).factorization 2 ≤ (r+i.val).factorization 2) : i = j := by
  have d : 2^(ell+1) ∣ r+i.val :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr
    (((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp c.2.2).trans le)
  ext
  by_contra ne
  rcases lt_or_gt_of_ne ne with e|e
  · have := Nat.le_of_dvd (show 0 < r+j.val-(r+i.val) by omega) (Nat.dvd_sub c.2.2 d)
    omega
  · have := Nat.le_of_dvd (show 0 < r+i.val-(r+j.val) by omega) (Nat.dvd_sub d c.2.2)
    omega

end SunStart
end

-- lean/SunCost.lean
section
namespace SunStart
open Finset

theorem sum_budget {α : Type*} {M C : ℕ} (s : Finset α) (f : α → ℕ)
    (hm : 0 < M) (all : (∏ i ∈ s, f i) ∣ M)
    (bound : ∀ i ∈ s, f i ≤ C) :
    ∑ i ∈ s, f i ≤ C + s.card * Nat.sqrt M := by
  classical
  rcases s.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image s f ne
  have each (i) (hi : i ∈ s.erase j) : f i ≤ Nat.sqrt M := by
    obtain ⟨e,mem⟩ := Finset.mem_erase.mp hi
    apply Nat.le_sqrt.mpr
    refine (Nat.mul_le_mul_left (f i) (h i mem)).trans (Nat.le_of_dvd hm ?_)
    have sub : ({i,j} : Finset α) ⊆ s := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact mem
      · exact hj
    have d := (Finset.prod_dvd_prod_of_subset _ _ f sub).trans all
    simpa [Finset.prod_insert,e] using d
  rw [← Finset.add_sum_erase _ f hj]
  apply Nat.add_le_add (bound j hj)
  calc
    _ ≤ ∑ _i ∈ s.erase j, Nat.sqrt M := Finset.sum_le_sum each
    _ = (s.erase j).card * Nat.sqrt M := by simp
    _ ≤ s.card * Nat.sqrt M := Nat.mul_le_mul_right _ (Finset.card_le_card (erase_subset _ _))

theorem opposite_bound {h n i : ℕ} (lo : h ≤ i) (hi : h+i ≤ n) :
    i.factorial*(n-i).factorial ≤ h.factorial*(n-h).factorial := by
  have step (j : ℕ) (hj : j ≤ n/2) (le : h ≤ j) : n.choose h ≤ n.choose j := by
    induction j, le using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have c : n.choose h ≤ n.choose i := by
    rcases le_or_gt i (n/2) with l|l
    · exact step i l lo
    · rw [← Nat.choose_symm (show i ≤ n by omega)]
      exact step _ (by omega) (by omega)
  have e1 := Nat.choose_mul_factorial_mul_factorial (show h ≤ n by omega)
  have e2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ n by omega)
  rw [Nat.mul_assoc] at e1 e2
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show h ≤ n by omega))
  exact (Nat.mul_le_mul_right _ c).trans (e2.trans e1.symm).le

noncomputable def rows {k : ℕ} (J : ℕ → Fin k) : List SunTotals.Row :=
  (owners J).toList.map (fun i => (i.val,payment J i))

theorem rows_mass {k : ℕ} (J : ℕ → Fin k) :
    SunTotals.mass (rows J) = ∑ i ∈ owners J, payment J i := by
  have e (is : List (Fin k)) :
      SunTotals.mass (is.map (fun i => (i.val,payment J i))) = (is.map (payment J)).sum := by
    induction is with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons,SunTotals.mass,List.sum_cons,ih]
  exact (e _).trans (Finset.sum_map_toList _ _)

theorem cost {k h : ℕ} (J : ℕ → Fin k) (lo : h ≤ (J 2).val)
    (hi : h ≤ k-1-(J 2).val) :
    let M := (k-1).factorial
    SunTotals.mass (rows J) ≤ max (h.factorial*(k-1-h).factorial)
      (M/2^(M.factorization 2)) + k*Nat.sqrt M := by
  dsimp only
  rw [rows_mass]
  have count : (owners J).card ≤ k :=
    (Finset.card_le_univ _).trans (Fintype.card_fin k).le
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)
  apply sum_budget _ _ (Nat.factorial_pos _) (pay_product J)
  intro i _
  by_cases e : J 2 = i
  · subst i
    apply le_trans _ (le_max_left _ _)
    apply (Nat.le_of_dvd (cap_pos _) (pay_cap _ _)).trans
    exact opposite_bound lo (by omega)
  · exact (pay_small J e).trans (le_max_right _ _)

end SunStart
end

-- lean/SunSelection.lean
section
namespace SunStart
open Finset

def Maxima {k : ℕ} (r : ℕ) (J : ℕ → Fin k) : Prop :=
  ∀ p : ℕ, ∀ i : Fin k,
    (r+i.val).factorization p ≤ (r+(J p).val).factorization p

theorem choose_max {k : ℕ} (r : ℕ) (hk : 0 < k) : ∃ J : ℕ → Fin k, Maxima r J := by
  have n : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  have ex (p : ℕ) : ∃ j : Fin k, ∀ i : Fin k,
      (r+i.val).factorization p ≤ (r+j.val).factorization p := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i : Fin k => (r+i.val).factorization p) n
    exact ⟨j,fun i => hj i (mem_univ _)⟩
  exact ⟨fun p => (ex p).choose, fun p => (ex p).choose_spec⟩

theorem distinct {k : ℕ} (J : ℕ → Fin k) : ((rows J).map Prod.fst).Nodup := by
  simp only [rows, List.map_map,Function.comp_def]
  exact (owners J).nodup_toList.map Fin.val_injective

theorem all_lt {k : ℕ} (J : ℕ → Fin k) : ∀ x ∈ rows J, x.1 < k := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact i.isLt

theorem fixed_goods {k : ℕ} (J : ℕ → Fin k) (i : Fin k) (x : ℕ)
    (h : (i.val,x) ∈ rows J) : 0 < x ∧ x ∣ SunBlock.cap i := by
  obtain ⟨j,_,e⟩ := List.mem_map.mp h
  obtain ⟨eq,ex⟩ := Prod.mk.inj e
  have ji : j = i := Fin.ext eq
  subst j
  subst x
  exact ⟨pay_pos J i,pay_cap J i⟩

theorem protected_rows {k r : ℕ} {J : ℕ → Fin k} (mx : Maxima r J) :
    SunBlock.Protected k r (rows J) := by
  intro p hp lt
  have mem : J p ∈ owners J := mem_image_of_mem J (Nat.mem_primesBelow.mpr ⟨lt,hp⟩)
  exact ⟨J p,mx p,payment J (J p),List.mem_map.mpr
    ⟨J p,Finset.mem_toList.mpr mem,rfl⟩,pay_max J hp lt⟩

theorem selection {k n : ℕ} (hk : 4096 ≤ k) (hn : k.factorial ≤ n) : Selection k n := by
  intro ell low high s ps div lim
  obtain ⟨r,q,pr,ql,qu,center,j,central⟩ :=
    position (by omega) hn low high ps div lim
  obtain ⟨J,mx⟩ := choose_max (k := k) r (by omega)
  have align : J 2 = j := top_two pr high central (J 2) (mx 2 j)
  have count : 25*(rows J).length ≤ 4*k := by
    rw [rows,List.length_map,Finset.length_toList]
    exact (Nat.mul_le_mul_left 25 (owner_count J)).trans (SunPrimeBound.main k hk)
  refine ⟨r,q,rows J,pr,ql,qu,center,distinct J,all_lt J,count,fixed_goods J,
    protected_rows mx,?_⟩
  dsimp only
  apply cost
  · rw [align]
    exact central.1
  · rw [align]
    exact central.2.1

end SunStart
end

-- lean/SunFill.lean
section
namespace SunFill
open SunTotals

def vacant (k : ℕ) (used : List ℕ) : List ℕ :=
  (List.range k).filter fun i => decide (i ∉ used)

def pad (k : ℕ) (used : List ℕ) : List Row := (vacant k used).map fun i => (i,1)

theorem pad_sites {k : ℕ} {used : List ℕ} :
    (pad k used).map Prod.fst = vacant k used := by
  simp [pad,Function.comp_def]

theorem complete {k : ℕ} {used : List ℕ}
    (fresh : used.Nodup) (bound : ∀ i ∈ used, i < k) :
    (vacant k used ++ used).Perm (List.range k) := by
  have dis : (vacant k used).Disjoint used := by
    apply List.disjoint_left.mpr
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have nd : (vacant k used).Nodup := List.nodup_range.filter _
  apply (List.perm_ext_iff_of_nodup (nd.append fresh dis) List.nodup_range).mpr
  intro a
  constructor
  · intro ha
    rcases List.mem_append.mp ha with l|u
    · exact (List.mem_filter.mp l).1
    · exact List.mem_range.mpr (bound a u)
  · intro ha
    apply List.mem_append.mpr
    by_cases mem : a ∈ used
    · exact Or.inr mem
    · exact Or.inl (List.mem_filter.mpr ⟨ha,decide_eq_true mem⟩)

theorem mass_append (a b : List Row) : mass (a ++ b) = mass a + mass b := by
  induction a with
  | nil => simp [mass]
  | cons j js ih =>
    obtain ⟨i,x⟩ := j
    simp only [List.cons_append,mass,ih,Nat.add_assoc]

theorem mass_pad (k : ℕ) (used : List ℕ) : mass (pad k used) = (pad k used).length := by
  unfold pad
  induction vacant k used with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,mass,List.length_cons,ih,Nat.add_comm]

theorem moment_bound {k : ℕ} (a : List Row) (h : ∀ i ∈ a.map Prod.fst, i < k) :
    moment a ≤ k * mass a := by
  induction a with
  | nil => simp [mass,moment]
  | cons j js ih =>
    obtain ⟨i,x⟩ := j
    have l : i < k := h i (List.mem_cons_self ..)
    have t : ∀ i ∈ js.map Prod.fst, i < k := fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [moment,mass,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right x l.le) (ih t)

theorem base_sites (ss : List Slot) : (base ss).map Prod.fst = ss.map Slot.site := by
  induction ss with
  | nil => rfl
  | cons a ss ih => simp only [base,List.map_cons,ih]

theorem extend {k r : ℕ} {fixed : List Row} {ss : List Slot}
    (fresh : (fixed.map Prod.fst ++ ss.map Slot.site).Nodup)
    (bound : ∀ i ∈ fixed.map Prod.fst ++ ss.map Slot.site, i < k)
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i)
    (protect : SunBlock.Protected k r fixed) :
    ∃ ext : List Row, (ext.map Prod.fst ++ ss.map Slot.site).Perm (List.range k) ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ ext → 0 < x ∧
        (x ∣ SunBlock.cap i ∨ x ∣ SunBlock.available r i)) ∧
      SunBlock.Protected k r ext ∧ mass ext + ss.length ≤ mass fixed + k ∧
      moment ext + moment (base ss) ≤ k * (mass ext + mass (base ss)) := by
  let used := fixed.map Prod.fst ++ ss.map Slot.site
  let e := pad k used ++ fixed
  have perm : (e.map Prod.fst ++ ss.map Slot.site).Perm (List.range k) := by
    dsimp only [e]
    rw [List.map_append,pad_sites,List.append_assoc]
    exact complete fresh bound
  refine ⟨e,perm,?_,?_,?_,?_⟩
  · intro i x hx
    rcases List.mem_append.mp hx with p | f
    · obtain ⟨_,_,h⟩ := List.mem_map.mp p
      have x1 := (Prod.mk.inj h).2
      subst x
      exact ⟨Nat.zero_lt_one,Or.inl (one_dvd _)⟩
    · exact ⟨(already i x f).1,Or.inl (already i x f).2⟩
  · intro p hp lt
    obtain ⟨j,m,x,u,v⟩ := protect p hp lt
    exact ⟨j,m,x,List.mem_append.mpr (Or.inr u),v⟩
  · have h := perm.length_eq
    rw [List.length_append,List.length_map,List.length_map,List.length_range] at h
    dsimp only [e] at h ⊢
    rw [List.length_append] at h
    rw [mass_append,mass_pad]
    omega
  · have cap (i : ℕ) (hi : i ∈ e.map Prod.fst ++ ss.map Slot.site) : i < k :=
      List.mem_range.mp (perm.mem_iff.mp hi)
    rw [Nat.mul_add]
    apply Nat.add_le_add
    · exact moment_bound e (fun i hi => cap i (List.mem_append.mpr (Or.inl hi)))
    · apply moment_bound
      rw [base_sites]
      exact fun i hi => cap i (List.mem_append.mpr (Or.inr hi))

end SunFill
end

-- largereview/SunLong.lean
section
namespace SunLong
open SunSchedule SunTotals

variable {k l n q : ℕ}

set_option maxHeartbeats 850000 in
set_option maxRecDepth 5000 in
theorem allowance (k l : ℕ) (q1 : 1 ≤ q) (q2 : q ≤ 31) :
    256*(charge k l+rest k l) ≤ star k l / q := by
  apply (Nat.le_div_iff_mul_le q1).mpr
  calc
    _ ≤ 256*(charge k l+rest k l)*31 := Nat.mul_le_mul_left _ q2
    _ = total k l := by unfold total; ring
    _ ≤ _ := (round_star k l).1.le

set_option maxHeartbeats 850000 in
set_option maxRecDepth 5000 in
theorem block (hk : 4096 ≤ k) (hn : k.factorial ≤ n) :
    ∀ G₀, SunBlock.Block k n G₀ := by
  obtain ⟨l,h⟩ := find_scale hk
  obtain ⟨r,q,fixed,hr,q1,q2,round,unique,bound,size,already,guarded,cost⟩ :=
    SunStart.selection hk hn l h.lo h.hi (star k l) h.star_pos (round_star k l).2.2 h.star_le
  let s := star k l / q
  have sa : s ≤ star k l := Nat.div_le_self _ _
  obtain ⟨p⟩ := h.plan hr fixed unique bound size sa
  let slots := layout (common k) (radix l) p.z p.ds p.ms
  obtain ⟨ext,perm,allow,guard,extSize,extMoment⟩ :=
    SunFill.extend (k:=k) (r:=r) (fixed:=fixed) (ss:=slots) p.fresh p.bound already guarded
  let b := mass ext + mass (base slots)
  let c := moment ext + moment (base slots)
  have extra : mass (base slots) ≤ slots.length + 3*period k l :=
    layout_cost p.ready p.size p.ms
  change mass fixed ≤ charge k l + k*Nat.sqrt ((k-1).factorial) at cost
  have cap : 256*(charge k l+rest k l) ≤ s := allowance _ _ q1 q2
  unfold rest at cap
  have sb : 256*b ≤ s := by unfold b; omega
  have st : period k l ≤ s := by omega
  have start := SunInitial.inside hk sb st (show c ≤ k*b from extMoment) round.1 round.2
  have bsum : b + (s-b) = s := Nat.add_sub_of_le (by omega)
  refine SunBlock.build ext (by omega) hr p.ready p.size p.valid start perm allow p.flex guard ?_ ?_
  · exact bsum.le.trans (sa.trans h.star_le)
  · change (n:ℤ) = ↑((b+(s-b))*r) + ↑(moment ext) + ↑(moment (base slots)) +
      ↑(period k l/2 : ℕ) + ((n:ℤ) - ↑(s*r) - ↑c - ↑(period k l/2 : ℕ))
    rw [bsum]
    unfold c
    rw [Nat.cast_add]
    ring

end SunLong
end

namespace SunLong
open Finset OMA.S_mo_507228_c2

theorem tail (k n : ℕ) (hk : 4096 ≤ k) (hn : k.factorial ≤ n) : sumWithLcm k n := by
  obtain ⟨r,hr,c,localC,protect,_,target⟩ := block hk hn 1
  refine ⟨r,hr,fun i => c i * (r + i.val),fun i => Nat.mul_pos (localC i).1 (Nat.add_pos_left hr _),?_,
    SunExact.lift_coefficients (by omega) hr c ?_ protect⟩
  · simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact target
  · intro i
    refine ⟨(localC i).1,?_⟩
    rcases (localC i).2 with h|h|h
    · exact h.trans (SunExact.slotCap_dvd_W i)
    · exact h.1.trans (Nat.lcm_dvd (one_dvd _) (SunExact.slotCap_dvd_W i))
    · exact h.2.trans (Nat.gcd_dvd_right _ _)

end SunLong

theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2.H1 := SunLong.tail
