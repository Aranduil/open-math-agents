import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

-- Step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1
-- Credit: @a458312

/- Uniform bounds for five distinct odd primes.

The possible equality case in the threshold argument forces an interval
for the middle prime minus one, and a divisibility constraint. Use three
monotone intervals for the exponents and split them to verify the two
constraints are incompatible with primality. Next use the five power
thresholds and the two largest primes to get a first height bound.
Compare the product on the first three primes to the limiting ratio at
the last two to tighten the bound on the fourth prime. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

/- Five odd primes with arbitrary positive exponents.
Basic identities and cut notation adapted from my earlier regular case.
Source: https://github.com/lefttosolve2/open-math-agents/pull/405777
Credit: @a458312 -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2198914bfb6fcd5b1e4b73d35d832a100822d0db/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H4.R1.lean
-- Credit: @a458312
def moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
def geom (p h : ℕ) := ∑ i ∈ range h, p^i

def scale (p e : ℕ) := (e+1)*p^e

-- The two telescoping identities also underlie LastDivisor.identities.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbad75bd9108519e917624c8a24d87c542f54638/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean
lemma telescoping {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    (p-1)*geom p (e+1) + 1 = p*p^e ∧
    (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e := by
  obtain ⟨q,hq⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
  subst p
  simp only [Nat.add_sub_cancel,geom,moment,scale]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,sum_range_succ (fun i => (q+1)^i*(i+1)),pow_succ]
    constructor
    · linarith only [ih.1]
    · linarith only [ih.2]

lemma scale_pos {p : ℕ} (hp : 3 ≤ p) (e : ℕ) : 0 < scale p e := by
  unfold scale
  positivity

lemma coarse {p e : ℕ} (hp : 3 ≤ p) (he : 0 < e) :
    scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have qa : 0 < moment p (j+1) := by
    unfold moment
    rw [sum_range_succ]
    positivity
  have qb : 0 < geom p (j+1) := by
    unfold geom
    rw [sum_range_succ]
    positivity
  have qb' : geom p (j+1+1) ≤ scale p (j+1) := by
    obtain ⟨b,_⟩ := telescoping hp (j+1)
    have h := Nat.mul_le_mul_right (p^(j+1)) (show p ≤ (p-1)*(j+1+1) by
      have := Nat.mul_le_mul_left (p-1) (show 2 ≤ j+1+1 by omega)
      omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    unfold scale
    linarith only [h,b]
  refine ⟨?_,?_,qb'⟩
  · unfold moment at *
    rw [sum_range_succ,mul_comm _ (j+1+1)]
    exact Nat.lt_add_of_pos_left qa
  · unfold geom at *
    rw [sum_range_succ]
    exact Nat.lt_add_of_pos_left qb

def nearW (p e t : ℕ) :=
  if t ≤ p then e+1
  else if t ≤ p^e then p*((e+1)*(p-1)-1)
  else moment p (e+1)

def nearG (p e t : ℕ) :=
  if t ≤ p then 1
  else if t ≤ p^e then p*(p-1)
  else geom p (e+1)

def fee (p e t : ℕ) :=
  if t ≤ p then e+1
  else if t ≤ p^e then (e+1)*(p-1)^2
  else scale p e

def Exact (s : Finset ℕ) (e : ℕ → ℕ) :=
  (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
    2*(∏ i ∈ s, scale i (e i))

def Level (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) :=
  (∏ i ∈ s, nearW i (e i) t) + (∏ i ∈ s, nearG i (e i) t) =
    2*(∏ i ∈ s, fee i (e i) t)

def Good (s : Finset ℕ) (e : ℕ → ℕ) :=
  ∀ x ∈ s, Nat.Prime x ∧ Odd x ∧ 0 < e x

def Away (s : Finset ℕ) (e : ℕ → ℕ) :=
  ∀ p ∈ s, (∏ i ∈ s.erase p, moment i (e i+1)) ≠
    (p-1)*(∏ i ∈ s.erase p, geom i (e i+1))

lemma size {x : ℕ} (pr : x.Prime) (o : Odd x) :
    3 ≤ x ∧ (x ≠ 3 → 5 ≤ x) := by
  have := pr.two_le
  obtain ⟨k,rfl⟩ := o
  omega

/- Uniform bounds for a prime outside the middle range of a cutoff. -/

structure Outer (x i t : ℕ) : Prop where
  low : 3 ≤ x
  pos : 0 < i
  out : ¬ (x < t ∧ t ≤ x^i)

lemma Outer.early {x i t : ℕ} (d : Outer x i t) (h : x<t) :
    nearW x i t = moment x (i+1) ∧ nearG x i t = geom x (i+1) ∧
    fee x i t = scale x i := by
  have n : ¬ t ≤ x^i := fun u => d.out ⟨h,u⟩
  simp [nearW,nearG,fee,n,h.not_ge]

lemma Outer.basic {x i t : ℕ} (d : Outer x i t) :
    0 < nearG x i t ∧ nearG x i t ≤ nearW x i t ∧
    2*nearW x i t + nearG x i t ≤ 3*fee x i t := by
  rcases le_or_gt t x with h|h
  · simp only [nearG,nearW,fee,if_pos h]
    omega
  obtain ⟨g,f,u⟩ := d.early h
  rw [g,f,u]
  obtain ⟨a,b,c⟩ := coarse d.low d.pos
  have v := (telescoping d.low i).2
  have hx := d.low
  refine ⟨(Nat.zero_le _).trans_lt b,c.trans a.le,?_⟩
  have y := Nat.mul_le_mul_left (x-3) a.le
  rw [Nat.sub_mul,Nat.sub_mul] at y
  rw [Nat.sub_mul] at v
  have h1 := Nat.mul_le_mul_right (scale x i) hx
  have h2 := Nat.mul_le_mul_right (moment x (i+1)) hx
  simp only [one_mul] at v
  omega

lemma Outer.high {x i t w : ℕ} (d : Outer x i t) (h : w ≤ x) :
    (w-1)*nearW x i t ≤ w*fee x i t := by
  rcases le_or_gt t x with m|m
  · simp only [nearW,fee,if_pos m]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have z : (w-1)*x ≤ w*(x-1) := by rw [Nat.sub_mul,Nat.mul_sub];omega
  rw [(d.early m).1,(d.early m).2.2]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by have := d.low; omega)
  have a : (x-1)*moment x (i+1) ≤ x*scale x i :=
    (Nat.le_add_right _ _).trans_eq (telescoping d.low i).2
  linarith only [Nat.mul_le_mul_right (scale x i) z,Nat.mul_le_mul_left (w-1) a]

/- The interval and divisibility test forced by a saturated cut. -/

structure Band (A B Z v : ℕ) : Prop where
  pos : A < 2*Z
  left : A ≤ v*(2*Z-A)
  right : 2*v*(2*Z-A) ≤ 2*A+B
  gap : 2*(2*Z-A) ≤ B
  gcd : v*(2*Z-A) ≤ A.gcd v * B

set_option maxHeartbeats 850000 in
lemma squeeze {v h d A B Z : ℕ} (vp : 0 < v) (hv : v+1 ≤ h)
    (dp : 2 ≤ d) (ap : 0 < A) (price : A*d ≤ v*B)
    (eq : (v+1)*(h*v-1)*A*d + (v+1)*v*B = 2*(h*v^2*Z*d)) :
    Band A B Z v := by
  obtain ⟨C,c⟩ := Nat.exists_eq_add_of_le price
  have vh := Nat.mul_pos (by omega : 0<h) vp
  have t := Nat.sub_add_cancel vh
  have hp : 0 < h*v*d := Nat.mul_pos vh (by omega)
  have id : h*v*d*((v+1)*A) + (v+1)*C = h*v*d*(2*v*Z) := by
    linarith only [eq,congrArg (fun y => (v+1)*y) c,congrArg (fun y => (v+1)*y*A*d) t]
  have low : (v+1)*A ≤ 2*v*Z :=
    Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans_eq id) hp
  have hi : A < 2*Z := by
    apply Nat.lt_of_mul_lt_mul_left (a:=v)
    linarith only [low,ap]
  have dz := Nat.sub_add_cancel hi.le
  let D := 2*Z-A
  have le : A ≤ v*D := by
    unfold D
    linarith only [low,congrArg (fun y => v*y) dz]
  obtain ⟨U,u⟩ := Nat.exists_eq_add_of_le le
  have ec : (v+1)*C = h*v*d*U := by
    have e : (v+1)*A+U = 2*v*Z := by
      unfold D at u
      linarith only [u,congrArg (fun y => v*y) dz]
    linarith only [congrArg (fun y => h*v*d*y) e,id]
  have dv : v ∣ C := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right v C)).mpr
    exact ⟨h*d*U,by linarith only [ec]⟩
  have da : v ∣ A*d := by
    apply (Nat.dvd_add_iff_left dv).mpr
    rw [← c]
    exact dvd_mul_right _ _
  have small : v*d*U ≤ C := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos v)
    linarith only [ec,Nat.mul_le_mul_right (v*d*U) hv]
  have big : d*D ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ vp
    have y : d*U ≤ v*d*U := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ vp
    linarith only [small,c,y,congrArg (fun x => d*x) u]
  have gc : v ≤ A.gcd v * d := by
    have w := Nat.dvd_gcd da (dvd_mul_right v d)
    rw [Nat.gcd_mul_right] at w
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ap) (by omega)) w
  refine ⟨hi,le,?_,(Nat.mul_le_mul_right D dp).trans big,?_⟩
  · have l : 2*U ≤ B := by
      apply Nat.le_of_mul_le_mul_left _ vp
      linarith only [c,small,Nat.mul_le_mul_right (v*U) dp,Nat.zero_le (A*d)]
    change 2*v*D ≤ _
    linarith only [l,u]
  · calc
      _ ≤ A.gcd v * d * D := Nat.mul_le_mul_right D gc
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ big

/- Only the completed triples with bases 3, 5 and 7, 11 or 13 meet the band. -/

lemma Outer.positive {x i t : ℕ} (a : Outer x i t) :
    0 < fee x i t ∧ 0 < nearW x i t := by
  obtain ⟨p,h,g⟩ := a.basic
  omega

lemma compare_two {M N X Y a b : ℕ} (xp : 0 < X) (yp : 0 < Y)
    (l : 4*(X*Y) ≤ 3*(M*N)) (m : (a-1)*M ≤ a*X) (n : (b-1)*N ≤ b*Y) :
    4*((a-1)*(b-1)) ≤ 3*(a*b) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos xp yp)
  linarith only [Nat.mul_le_mul_left ((a-1)*(b-1)) l,Nat.mul_le_mul m n]

set_option maxHeartbeats 670000 in
lemma triple_shape {a b c i j k t v : ℕ}
    (da : Outer a i t) (db : Outer b j t) (dc : Outer c k t)
    (ab : a < b) (bc : b < c) (oa : Odd a) (ob : Odd b) (oc : Odd c)
    (cp : c.Prime)
    (s : Band (nearW a i t*nearW b j t*nearW c k t)
      (nearG a i t*nearG b j t*nearG c k t) (fee a i t*fee b j t*fee c k t) v) :
    a = 3 ∧ b = 5 ∧ (c = 7 ∨ c = 11 ∨ c = 13) ∧ c<t := by
  have sl : 4*(fee b j t*fee c k t) ≤ 3*(nearW b j t*nearW c k t) := by
    apply Nat.le_of_mul_le_mul_left _ da.positive.1
    have r := Nat.mul_le_mul_left (nearG a i t) (Nat.mul_le_mul db.basic.2.1 dc.basic.2.1)
    have z := Nat.mul_le_mul_right (nearW b j t*nearW c k t) da.basic.2.2
    have w := Nat.sub_add_cancel s.pos.le
    linarith only [s.gap,w,r,z]
  have l := da.low
  rw [Nat.odd_iff] at oa ob oc
  have b5 : b=5 := by
    by_contra hb
    have y := compare_two db.positive.1 dc.positive.1 sl (db.high (w:=7) (by omega)) (dc.high (w:=9) (by omega))
    norm_num at y
  have c7 : 7 ≤ c := by omega
  have c16 : c < 17 := by
    by_contra! h
    have y := compare_two db.positive.1 dc.positive.1 sl (db.high b5.ge) (dc.high h)
    norm_num at y
  have choices : c = 7 ∨ c = 11 ∨ c = 13 := by
    interval_cases c <;> first | omega | exact absurd cp (by decide)
  refine ⟨by omega,b5,choices,?_⟩
  by_contra! h
  have last : nearW c k t = fee c k t := by simp [nearW,fee,h]
  rw [last] at sl
  have y := Nat.mul_le_mul_right (fee c k t) (db.high b5.ge)
  have x := Nat.mul_pos db.positive.1 dc.positive.1
  norm_num at y
  linarith only [sl,x,y]

/- Monotonicity in the exponent after dividing by the scale. -/

lemma geom_step {x i : ℕ} (hx : 3 ≤ x) (hi : 0 < i) :
    geom x (i+1+1)*scale x i ≤ geom x (i+1)*scale x (i+1) := by
  have g : geom x (i+1+1) = x*geom x (i+1)+1 := by
    have z := (telescoping hx i).1
    unfold geom at *
    rw [sum_range_succ,pow_succ x i]
    rw [Nat.sub_mul,one_mul] at z
    have := Nat.le_mul_of_pos_left (∑ j ∈ range (i+1), x^j) (show 0 < x by omega)
    rw [mul_comm (x^i)]
    omega
  have u := (coarse hx hi).2.1
  have w : i+1 ≤ x^(i+1) := (show i+1 ≤ x^i from Nat.lt_pow_self (by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  rw [g]
  have z := Nat.mul_le_mul w u.le
  unfold scale
  rw [pow_succ x i] at z ⊢
  linarith only [z]

lemma mono_geom {x i j : ℕ} (hx : 3 ≤ x) (hi : 0 < i) (h : i ≤ j) :
    geom x (j+1)*scale x i ≤ geom x (i+1)*scale x j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    apply Nat.le_of_mul_le_mul_left _ (scale_pos hx j)
    linarith only [Nat.mul_le_mul_right (scale x i) (geom_step hx (hi.trans_le h)),
      Nat.mul_le_mul_right (scale x (j+1)) ih]

lemma mono_moment {x i j : ℕ} (hx : 3 ≤ x) (hi : 0 < i) (h : i ≤ j) :
    moment x (i+1)*scale x j ≤ moment x (j+1)*scale x i := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<x-1 by omega)
  linarith only [mono_geom hx hi h,congrArg (fun y => y*scale x j) (telescoping hx i).2,
    congrArg (fun y => y*scale x i) (telescoping hx j).2]

/- A bounded-size representative for each moment modulo an arbitrary positive denominator. -/

def coeff (x i : ℕ) := ((i+1)*(x-1)-1)*x

lemma moment_formula {x : ℕ} (hx : 3 ≤ x) (i : ℕ) :
    (x-1)^2*moment x (i+1) = coeff x i*x^i+1 := by
  obtain ⟨g,m⟩ := telescoping hx i
  have t := Nat.sub_add_cancel (show 1 ≤ (i+1)*(x-1) from
    Nat.mul_pos (Nat.succ_pos _) (by omega))
  unfold scale at m
  unfold coeff
  linarith only [g,congrArg (fun y => (x-1)*y) m,congrArg (fun y => y*x*x^i) t]

def powmod (x m : ℕ) : ℕ → ℕ → ℕ
  | 0, i => x^i % m
  | n+1, i => if i ≤ 64 then x^i % m
    else (powmod x m n (i/2))^2 * x^(i%2) % m

lemma powmod_ok (x m n i : ℕ) : powmod x m n i ≡ x^i [MOD m] := by
  induction n generalizing i with
  | zero => exact Nat.mod_modEq _ _
  | succ n ih =>
    rw [powmod]
    split
    · exact Nat.mod_modEq _ _
    apply (Nat.mod_modEq _ _).trans
    apply (((ih (i/2)).pow 2).mul_right (x^(i%2))).trans
    rw [← pow_mul,← pow_add,Nat.mul_comm (i/2),Nat.add_comm (2*(i/2)),Nat.mod_add_div]

def piece (x i v : ℕ) :=
  let b := (x-1)^2
  (coeff x i*powmod x (b*v) 22 i+1) % (b*v) / b

lemma piece_ok {x : ℕ} (hx : 3 ≤ x) (i v : ℕ) :
    piece x i v ≡ moment x (i+1) [MOD v] := by
  have eq := ((powmod_ok x ((x-1)^2*v) 22 i).mul_left (coeff x i)).add_right 1
  rw [← moment_formula hx] at eq
  have bp : 0 < (x-1)^2 := Nat.pow_pos (by omega)
  unfold Nat.ModEq at eq ⊢
  unfold piece
  dsimp only
  rw [eq,Nat.mul_mod_mul_left,Nat.mul_div_cancel_left _ bp,Nat.mod_mod]

/- Lower and upper rational envelopes obtained by truncating the geometric series after 80 powers. -/

def truncP (x i : ℕ) := x^(min i 80)
def endBit (i : ℕ) := if i ≤ 80 then 1 else 0
def bot (x i : ℕ) := coeff x i*truncP x i + endBit i
def top (x i : ℕ) := if i=0 then x else coeff x i*truncP x i+1
def gtop (x i : ℕ) := (x*truncP x i-endBit i)*(x-1)
def den (x i : ℕ) := if i=0 then x-1 else (x-1)^2*(i+1)*truncP x i

lemma den_pos {x : ℕ} (hx : 3 ≤ x) (i : ℕ) : 0 < den x i := by
  have v : 0<x-1 := by omega
  unfold den truncP
  split <;> positivity

set_option maxHeartbeats 850000 in
lemma local_env {x i : ℕ} (hx : 3 ≤ x) (hi : 0 < i) :
    bot x i*scale x i ≤ moment x (i+1)*den x i ∧
    moment x (i+1)*den x i ≤ top x i*scale x i ∧
    geom x (i+1)*den x i ≤ gtop x i*scale x i := by
  let r := x^(i-min i 80)
  have rp : 1 ≤ r := Nat.pow_pos (by omega)
  have tr : truncP x i*r = x^i := by
    unfold r truncP
    rw [← pow_add,Nat.add_sub_of_le (min_le_left _ _)]
  have er : endBit i*r ≤ 1 := by
    unfold endBit r
    split
    · rename_i h
      simp [min_eq_left h]
    · simp
  have dz : den x i*r = (x-1)^2*scale x i := by
    unfold den scale
    rw [if_neg hi.ne',mul_assoc _ (truncP x i),tr,mul_assoc]
  have v : bot x i*r ≤ (x-1)^2*moment x (i+1) := by
    unfold bot
    rw [moment_formula hx,add_mul,mul_assoc,tr]
    exact Nat.add_le_add_left er _
  have t : (x-1)^2*moment x (i+1) ≤ top x i*r := by
    unfold top
    rw [if_neg hi.ne',moment_formula hx,add_mul,mul_assoc,tr,one_mul]
    exact Nat.add_le_add_left rp _
  have g : (x-1)^2*geom x (i+1) ≤ gtop x i*r := by
    have h := (telescoping hx i).1
    have w : (x-1)*geom x (i+1) ≤ (x*truncP x i-endBit i)*r := by
      rw [Nat.sub_mul (x*truncP x i),mul_assoc,tr]
      omega
    unfold gtop
    linarith only [Nat.mul_le_mul_left (x-1) w]
  have cancel (A B : ℕ) (u : A*r ≤ (x-1)^2*B) :
      A*scale x i ≤ B*den x i := by
    apply Nat.le_of_mul_le_mul_right _ rp
    linarith only [Nat.mul_le_mul_right (scale x i) u,congrArg (fun y => B*y) dz]
  have cancel' (A B : ℕ) (u : (x-1)^2*B ≤ A*r) :
      B*den x i ≤ A*scale x i := by
    apply Nat.le_of_mul_le_mul_right _ rp
    linarith only [Nat.mul_le_mul_right (scale x i) u,congrArg (fun y => B*y) dz]
  exact ⟨cancel _ _ v,cancel' _ _ t,cancel' _ _ g⟩

/- Uniform enclosures on exponent intervals, with zero denoting an infinite upper endpoint. -/

structure Cover (A B Z L H G S T : ℕ) : Prop where
  z : 0 < Z
  s : 0 < S
  t : 0 < T
  low : L*Z ≤ A*S
  high : A*T ≤ H*Z
  geom : B*S ≤ G*Z

lemma chain {a b c x y z : ℕ} (p : 0 < y)
    (u : a*y ≤ b*x) (v : b*z ≤ c*y) : a*z ≤ c*x := by
  apply Nat.le_of_mul_le_mul_left _ p
  linarith only [Nat.mul_le_mul_right z u,Nat.mul_le_mul_right x v]

lemma join_ineq {a b c d A B C D : ℕ} (x : a*b ≤ c*d) (y : A*B ≤ C*D) :
    a*A*(b*B) ≤ c*C*(d*D) := by
  linarith only [Nat.mul_le_mul x y]

lemma Cover.mul {a b z l h g s t A B Z L H G S T : ℕ}
    (x : Cover a b z l h g s t) (y : Cover A B Z L H G S T) :
    Cover (a*A) (b*B) (z*Z) (l*L) (h*H) (g*G) (s*S) (t*T) :=
  ⟨Nat.mul_pos x.z y.z,Nat.mul_pos x.s y.s,Nat.mul_pos x.t y.t,join_ineq x.low y.low,
    join_ineq x.high y.high,join_ineq x.geom y.geom⟩

def Inside (l i u : ℕ) := 0<l ∧ l ≤ i ∧ (u=0 ∨ i ≤ u)

lemma interval_cover {x i l u : ℕ} (hx : 3 ≤ x) (h : Inside l i u) :
    Cover (moment x (i+1)) (geom x (i+1)) (scale x i)
      (bot x l) (top x u) (gtop x l) (den x l) (den x u) := by
  obtain ⟨lp,li,iu⟩ := h
  have ip := lp.trans_le li
  obtain ⟨a,_,b⟩ := local_env hx lp
  refine ⟨scale_pos hx i,den_pos hx l,den_pos hx u,
    chain (scale_pos hx l) a (mono_moment hx lp li),?_,
    chain (scale_pos hx l) (mono_geom hx lp li) b⟩
  rcases iu with rfl|hi
  · simp only [top,den,if_true]
    rw [mul_comm (moment x (i+1))]
    exact (Nat.le_add_right _ _).trans_eq (telescoping hx i).2
  exact chain (scale_pos hx u) (mono_moment hx ip hi) (local_env hx (ip.trans_le hi)).2.1

lemma screen {A B Z L H G S T v : ℕ} (a : Band A B Z v) (c : Cover A B Z L H G S T) :
    L < 2*S ∧ 4*S*T ≤ 2*H*S+G*T := by
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=Z)
    linarith only [c.low,Nat.mul_lt_mul_of_pos_right a.pos c.s]
  have low : 4*Z ≤ 2*A+B := by have := a.gap; omega
  apply Nat.le_of_mul_le_mul_right _ c.z
  linarith only [Nat.mul_le_mul_right (S*T) low,Nat.mul_le_mul_right S c.high,
    Nat.mul_le_mul_right T c.geom]

/- A narrow interval of possible middle primes for one triple of exponents. -/

set_option maxHeartbeats 850000 in
lemma point {A B Z L H G S v : ℕ} (a : Band A B Z v) (c : Cover A B Z L H G S S)
    (h : H < 2*S) :
    (2*S-1)/(2*S-L) ≤ v ∧ v ≤ (2*H+G)/(2*(2*S-H)) ∧ v*(2*S-H) ≤ A.gcd v*G := by
  have lg := (screen a c).1
  have d := Nat.sub_add_cancel a.pos.le
  have l := Nat.sub_add_cancel lg.le
  have t := Nat.sub_add_cancel h.le
  have low : (2*Z-A)*S ≤ (2*S-L)*Z := by
    linarith only [c.low,congrArg (fun y => y*S) d,congrArg (fun y => y*Z) l]
  have high : (2*S-H)*Z ≤ (2*Z-A)*S := by
    linarith only [c.high,congrArg (fun y => y*S) d,congrArg (fun y => y*Z) t]
  have pos := c.z
  refine ⟨?_,?_,?_⟩
  · have x : L ≤ v*(2*S-L) := by
      apply Nat.le_of_mul_le_mul_right _ pos
      linarith only [c.low,Nat.mul_le_mul_right S a.left,Nat.mul_le_mul_left v low]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul v]
    omega
  · rw [Nat.le_div_iff_mul_le (by omega)]
    apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [c.high,c.geom,Nat.mul_le_mul_right S a.right,
      Nat.mul_le_mul_left (2*v) high]
  · apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [Nat.mul_le_mul_left (A.gcd v) c.geom,Nat.mul_le_mul_right S a.gcd,
      Nat.mul_le_mul_left v high]

/- Balanced scan of an inclusive interval and small composite witnesses. -/

def scan (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, l, u => if u < l then true else (l == u && f l)
  | n+1, l, u =>
    if u < l then true else if l=u then f l else
      scan f n l ((l+u)/2) && scan f n ((l+u)/2+1) u

lemma scan_all {f : ℕ → Bool} {n l u v : ℕ}
    (pass : scan f n l u = true) (lo : l ≤ v) (hi : v ≤ u) : f v = true := by
  induction n generalizing l u with
  | zero =>
    rw [scan,if_neg (by omega),Bool.and_eq_true,beq_iff_eq] at pass
    have eq := pass.1
    rw [show v=l by omega]
    exact pass.2
  | succ n ih =>
    rw [scan,if_neg (by omega)] at pass
    split at pass
    · rwa [show v=l by omega]
    rw [Bool.and_eq_true] at pass
    by_cases h : v ≤ (l+u)/2
    · exact ih pass.1 lo h
    · exact ih pass.2 (by omega) hi

def factor (v d : ℕ) := decide (d < v+1) && ((v+1)%d == 0)

lemma not_factor {v d : ℕ} (p : (v+1).Prime) (h : 2 ≤ d) : factor v d = false := by
  by_cases a : d < v+1
  · have g : (v+1)%d ≠ 0 := by
      intro z
      have := p.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero z)
      omega
    simp [factor,g]
  simp [factor,a]

/- At a singleton, test each possible p minus one by a gcd of three modular moments. -/

def triple (g : ℕ → ℕ → ℕ) (r i j k : ℕ) := g 3 i * g 5 j * g r k

def W (x i : ℕ) := moment x (i+1)
def G (x i : ℕ) := geom x (i+1)

def Three (r i j k v : ℕ) :=
  Band (triple W r i j k) (triple G r i j k) (triple scale r i j k) v

def reject (r i j k F B v : ℕ) :=
  factor v 2 || factor v 3 || factor v 5 || factor v 23 ||
    decide ((piece 3 i v*piece 5 j v*piece r k v).gcd v * B < v*F)

def leaf (r i j k : ℕ) :=
  let Z := triple den r i j k
  let L := triple bot r i j k
  let H := triple top r i j k
  let B := triple gtop r i j k
  let F := 2*Z-H
  decide (H < 2*Z) &&
    scan (reject r i j k F B) 18 ((2*Z-1)/(2*Z-L)) ((2*H+B)/(2*F))

lemma cover3 {r i j k a b c x y z : ℕ} (hr : 3 ≤ r)
    (li : Inside a i x) (lj : Inside b j y) (lk : Inside c k z) :
    Cover (triple W r i j k) (triple G r i j k) (triple scale r i j k)
      (triple bot r a b c) (triple top r x y z) (triple gtop r a b c)
      (triple den r a b c) (triple den r x y z) :=
  ((interval_cover (by decide : 3 ≤ 3) li).mul
    (interval_cover (by decide : 3 ≤ 5) lj)).mul (interval_cover hr lk)

lemma reject_no {r i j k F B v : ℕ} (hr : 3 ≤ r) (pp : (v+1).Prime)
    (g : v*F ≤ (triple W r i j k).gcd v*B) :
    reject r i j k F B v = false := by
  have cmp := (((piece_ok (by decide : 3≤3) i v).mul (piece_ok (by decide : 3≤5) j v)).mul
    (piece_ok hr k v)).gcd_eq
  unfold triple W at g
  simp only [reject,not_factor pp (by decide : 2≤2),not_factor pp (by decide : 2≤3),
    not_factor pp (by decide : 2≤5),not_factor pp (by decide : 2≤23),Bool.false_or,cmp]
  exact decide_eq_false g.not_gt

lemma singleton_no {r i j k v : ℕ} (hr : 3 ≤ r) (pp : (v+1).Prime)
    (ip : 0 < i) (jp : 0 < j) (kp : 0 < k) (b : Three r i j k v)
    (h : leaf r i j k = true) : False := by
  unfold leaf at h
  dsimp only at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  have one {l : ℕ} (p : 0 < l) : Inside l l l := ⟨p,le_rfl,Or.inr le_rfl⟩
  obtain ⟨lo,hi,g⟩ := point b (cover3 hr (one ip) (one jp) (one kp)) h.1
  have y := scan_all h.2 lo hi
  rw [reject_no hr pp g] at y
  contradiction

/- An interval tree covering all positive exponents. The split heuristic affects only the running time. -/

def excluded (r a b c x y z : ℕ) :=
  let S := triple den r a b c
  let T := triple den r x y z
  decide (2*S ≤ triple bot r a b c) ||
  decide (2*triple top r x y z*S+triple gtop r a b c*T < 4*S*T)

def width (r l u : ℕ) :=
  if u=0 then 10^18/((r-1)*(l+1))
  else 10^18*(u-l)/((r-1)*(l+1)*(u+1))

def mid (l u : ℕ) :=
  if u=0 then 2*l+1 else 2*(l+1)*(u+1)/(l+u+2)-1

def pivot (r a b c x y z : ℕ) :=
  let p := width 3 a x
  let q := width 5 b y
  let t := width r c z
  if q ≤ p ∧ t ≤ p then 0 else if t ≤ q then 1 else 2

def boxes (r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | n+1, a,b,c,x,y,z =>
    if excluded r a b c x y z then true else
    if a=x ∧ b=y ∧ c=z then leaf r a b c else
    if pivot r a b c x y z=0 then
      boxes r n a b c (mid a x) y z && boxes r n (mid a x+1) b c x y z
    else if pivot r a b c x y z=1 then
      boxes r n a b c x (mid b y) z && boxes r n a (mid b y+1) c x y z
    else
      boxes r n a b c x y (mid c z) && boxes r n a b (mid c z+1) x y z

lemma Inside.cut {l i u : ℕ} (a : Inside l i u) (k : ℕ) :
    Inside l i k ∨ Inside (k+1) i u := by
  unfold Inside at *
  omega

lemma Inside.one {l i : ℕ} (a : Inside l i l) : l = i := by
  unfold Inside at a
  omega

set_option maxHeartbeats 920000 in
lemma box_no {r n a b c x y z i j k v : ℕ} (hr : 3 ≤ r) (pp : (v+1).Prime)
    (band : Three r i j k v)
    (u : Inside a i x) (w : Inside b j y) (t : Inside c k z)
    (pass : boxes r n a b c x y z = true) : False := by
  induction n generalizing a b c x y z with
  | zero => contradiction
  | succ n ih =>
    rw [boxes] at pass
    split at pass
    · rename_i h
      obtain ⟨hl,hu⟩ := screen band (cover3 hr u w t)
      simp only [excluded,decide_eq_false hl.not_ge,decide_eq_false hu.not_gt,
        Bool.false_or] at h
      contradiction
    split at pass
    · rename_i h
      obtain ⟨rfl,rfl,rfl⟩ := h
      obtain rfl := u.one
      obtain rfl := w.one
      obtain rfl := t.one
      exact singleton_no hr pp u.1 w.1 t.1 band pass
    split at pass
    · rw [Bool.and_eq_true] at pass
      rcases u.cut (mid a x) with l|h
      · exact ih l w t pass.1
      · exact ih h w t pass.2
    split at pass
    · rw [Bool.and_eq_true] at pass
      rcases w.cut (mid b y) with l|h
      · exact ih u l t pass.1
      · exact ih u h t pass.2
    rw [Bool.and_eq_true] at pass
    rcases t.cut (mid c z) with l|h
    · exact ih u w l pass.1
    · exact ih u w h pass.2

/- A compositional certificate for the interval tree. -/

def Clear (r a b c x y z : ℕ) :=
  ∀ {i j k v : ℕ}, (v+1).Prime → Three r i j k v →
    Inside a i x → Inside b j y → Inside c k z → False

lemma certified {r a b c x y z : ℕ} (hr : 3 ≤ r)
    (test : boxes r 72 a b c x y z = true) : Clear r a b c x y z := by
  intro i j k v p m u w t
  exact box_no hr p m u w t test

lemma mergeA {r a b c x y z s : ℕ}
    (l : Clear r a b c s y z) (u : Clear r (s+1) b c x y z) :
    Clear r a b c x y z := by
  intro i j k v p m h g f
  rcases h.cut s with d|d
  · exact l p m d g f
  · exact u p m d g f

lemma mergeB {r a b c x y z s : ℕ}
    (l : Clear r a b c x s z) (u : Clear r a (s+1) c x y z) :
    Clear r a b c x y z := by
  intro i j k v p m h g f
  rcases g.cut s with d|d
  · exact l p m h d f
  · exact u p m h d f

lemma mergeC {r a b c x y z s : ℕ}
    (l : Clear r a b c x y s) (u : Clear r a b (s+1) x y z) :
    Clear r a b c x y z := by
  intro i j k v p m h g f
  rcases f.cut s with d|d
  · exact l p m h g d
  · exact u p m h g d

/- The last outer prime either completes the exact expression, or enforces the three-factor test. -/

lemma no_single {p r A B Z : ℕ} (pp : 3 ≤ p)
    (ne : A ≠ (p-1)*B)
    (sat : p*((r+1)*(p-1)-1)*A + p*(p-1)*B = 2*((r+1)*(p-1)^2*Z))
    (eq : moment p (r+1)*A + geom p (r+1)*B = 2*(scale p r*Z)) : False := by
  apply ne
  have h := moment_formula pp r
  unfold coeff at h
  unfold scale at eq
  linarith only [congrArg (fun y => y*p^r) sat,congrArg (fun y => y*A) h,
    congrArg (fun y => y*(p-1)*B) (telescoping pp r).1,
    congrArg (fun y => (p-1)^2*y) eq]

def Resolved := ∀ r : ℕ, (r=7 ∨ r=11 ∨ r=13) → Clear r 1 1 1 0 0 0

lemma future {a b c i j k t p h d : ℕ} (res : Resolved)
    (da : Outer a i t) (db : Outer b j t) (dc : Outer c k t)
    (ab : a < b) (bc : b < c) (oa : Odd a) (ob : Odd b) (oc : Odd c)
    (cp : c.Prime) (pp : p.Prime) (hv : p ≤ h) (dp : 2 ≤ d)
    (w : nearW a i t*nearW b j t*nearW c k t*d ≤
      (p-1)*(nearG a i t*nearG b j t*nearG c k t))
    (sat : p*(h*(p-1)-1)*(nearW a i t*nearW b j t*nearW c k t*d) +
      p*(p-1)*(nearG a i t*nearG b j t*nearG c k t) =
      2*(h*(p-1)^2*(fee a i t*fee b j t*fee c k t*d))) : False := by
  have p2 := pp.two_le
  have pv := Nat.sub_add_cancel (by omega : 1 ≤ p)
  have ap := Nat.mul_pos (Nat.mul_pos da.positive.2 db.positive.2) dc.positive.2
  have bnd := squeeze (by omega : 0 < p-1) (by omega : p-1+1 ≤ h) dp ap w
    (Z:=fee a i t*fee b j t*fee c k t) (by rw [pv]; simpa only [mul_assoc] using sat)
  obtain ⟨rfl,rfl,cs,ct⟩ := triple_shape da db dc ab bc oa ob oc cp bnd
  obtain ⟨u,v,z⟩ := da.early (by omega)
  obtain ⟨u',v',z'⟩ := db.early (by omega)
  obtain ⟨u'',v'',z''⟩ := dc.early ct
  rw [u,v,z,u',v',z',u'',v'',z''] at bnd
  have one {e : ℕ} (ep : 0 < e) : Inside 1 e 0 := ⟨by decide,ep,Or.inl rfl⟩
  exact res c cs (v:=p-1) (by rw [pv];exact pp) (i:=i) (j:=j) (k:=k) bnd
    (one da.pos) (one db.pos) (one dc.pos)

/- Arrange the four primes outside the unique middle factor in increasing order. -/

lemma row4 {s : Finset ℕ} (h : s.card = 4) :
    ∃ a b c q : ℕ, a < b ∧ b < c ∧ c < q ∧ s = {a,b,c,q} ∧
    ∀ g : ℕ → ℕ, (∏ x ∈ s, g x) = g a*g b*g c*g q := by
  obtain ⟨a,u,ha,rfl,hu,am⟩ := pop (k:=3) h
  obtain ⟨b,v,hb,rfl,hv,bm⟩ := pop (k:=2) hu
  obtain ⟨c,z,hc,rfl,hz,cm⟩ := pop (k:=1) hv
  obtain ⟨q,rfl⟩ := card_eq_one.mp hz
  refine ⟨a,b,c,q,am b (mem_insert_self _ _),bm c (mem_insert_self _ _),
    cm q (mem_singleton_self _),rfl,?_⟩
  intro g
  rw [prod_insert ha,prod_insert hb,prod_insert hc,prod_singleton]
  simp only [mul_assoc]

set_option maxHeartbeats 800000 in
lemma four_outside {s : Finset ℕ} {e : ℕ → ℕ} {p t r : ℕ} (card : s.card = 4)
    (res : Resolved) (primes : ∀ x ∈ s, Nat.Prime x) (pp : p.Prime)
    (out : ∀ x ∈ s, Outer x (e x) t) (odd : ∀ x ∈ s, Odd x)
    (p0 : 3 ≤ p) (pr : p ≤ r+1)
    (away : (∏ i ∈ s, moment i (e i+1)) ≠ (p-1)*(∏ i ∈ s, geom i (e i+1)))
    (w : (∏ i ∈ s, nearW i (e i) t) ≤ (p-1)*(∏ i ∈ s, nearG i (e i) t))
    (sat : p*((r+1)*(p-1)-1)*(∏ i ∈ s, nearW i (e i) t) +
      p*(p-1)*(∏ i ∈ s, nearG i (e i) t) =
      2*((r+1)*(p-1)^2*(∏ i ∈ s, fee i (e i) t)))
    (eq : moment p (r+1)*(∏ i ∈ s, moment i (e i+1)) +
      geom p (r+1)*(∏ i ∈ s, geom i (e i+1)) =
      2*(scale p r*(∏ i ∈ s, scale i (e i)))) : False := by
  obtain ⟨a,b,c,q,ab,bc,cq,full,prod⟩ := row4 card
  have da := out a (by rw [full];simp)
  have db := out b (by rw [full];simp)
  have dc := out c (by rw [full];simp)
  have dq := out q (by rw [full];simp)
  rw [prod,prod,prod] at eq sat
  rw [prod,prod] at w away
  rcases lt_or_ge q t with qt|tq
  · obtain ⟨a1,a2,a3⟩ := da.early (by omega)
    obtain ⟨b1,b2,b3⟩ := db.early (by omega)
    obtain ⟨c1,c2,c3⟩ := dc.early (by omega)
    obtain ⟨q1,q2,q3⟩ := dq.early qt
    rw [a1,a2,a3,b1,b2,b3,c1,c2,c3,q1,q2,q3] at sat
    exact no_single p0 away sat eq
  have u : nearW q (e q) t=e q+1 := if_pos tq
  have v : nearG q (e q) t=1 := if_pos tq
  have z : fee q (e q) t=e q+1 := if_pos tq
  rw [u,v,mul_one] at w
  rw [u,v,mul_one,z] at sat
  exact future res da db dc ab bc (odd a (by rw [full];simp))
    (odd b (by rw [full];simp)) (odd c (by rw [full];simp))
    (primes c (by rw [full];simp)) pp pr (Nat.succ_le_succ dq.pos) w sat

/- Reduction of saturation to the completed triples, without an exponent restriction. -/

set_option maxHeartbeats 850000 in
theorem no_level (res : Resolved) {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hc : s.card = 5) (g : Good s e) (h : Away s e) (eq : Exact s e)
    (ht : ∃ x ∈ s, t ≤ x^e x) (lev : Level s e t) : False := by
  obtain ⟨x,hx,xt⟩ := ht
  have thr (i : ℕ) (hi : i ∈ s) := (size (g i hi).1 (g i hi).2.1).1
  obtain ⟨p,hp,p0,⟨pt,tr⟩,pr,out,w⟩ := exact_cut (s:=s) (e:=e) (t:=t)
    (fun i hi => (g i hi).1.two_le) (fun i hi => (g i hi).1)
    (fun i hi => (g i hi).2.2) ⟨x,hx,thr x hx⟩ ⟨x,hx,xt⟩ eq lev
  have card : (s.erase p).card = 4 := by rw [card_erase_of_mem hp,hc]
  have z (y : ℕ) (hy : y ∈ s.erase p) : Outer y (e y) t := by
    obtain ⟨p',o,a⟩ := g y (mem_erase.mp hy).2
    exact ⟨(size p' o).1,a,(out y hy).2⟩
  have f : ∀ F : ℕ → ℕ, (∏ i ∈ s, F i)=F p*(∏ i ∈ s.erase p, F i) :=
    fun F => (mul_prod_erase s F hp).symm
  unfold Exact at eq
  unfold Level at lev
  rw [f,f,f] at eq lev
  have u : nearW p (e p) t = p*((e p+1)*(p-1)-1) := by simp [nearW,pt.not_ge,tr]
  have v : nearG p (e p) t = p*(p-1) := by simp [nearG,pt.not_ge,tr]
  have k : fee p (e p) t = (e p+1)*(p-1)^2 := by simp [fee,pt.not_ge,tr]
  rw [u,v,k] at lev
  exact four_outside card res (fun y hy => (g y (mem_erase.mp hy).2).1) (g p hp).1
    z (fun y hy => (g y (mem_erase.mp hy).2).2.1) p0 pr (h p hp)
    w lev eq

theorem cutoff_if (res : Resolved) {s : Finset ℕ} {e : ℕ → ℕ}
    (hc : s.card = 5) (g : Good s e) (h : Away s e) (eq : Exact s e)
    (t : ℕ) (ht : ∃ x ∈ s, t ≤ x^e x) :
    t ≤ 15*(∏ i ∈ s, fee i (e i) t) := by
  have z : ¬Level s e t := no_level res hc g h eq ht
  have v := thresholds.2.1 (s:=s) (e:=e) (t:=t) (fun i hi => (g i hi).1.two_le)
    (fun i hi => (g i hi).2.2) eq z
  rw [hc] at v
  exact v

/- Exhaustion of the triple with third prime 7. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear7 : Clear 7 1 1 1 0 0 0 :=
  certified (by decide) (by decide +kernel)

/- Certified exponent intervals for third prime 11. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_1 : Clear 11 1 1 1 3 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_2 : Clear 11 4 1 1 0 3 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_3 : Clear 11 4 4 1 9 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_4 : Clear 11 10 4 1 0 9 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_5 : Clear 11 10 10 1 21 0 3 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_6 : Clear 11 22 10 1 0 0 1 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_7 : Clear 11 22 10 2 0 21 3 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_8 : Clear 11 22 22 2 45 0 3 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_9 : Clear 11 46 22 2 0 45 3 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_10 : Clear 11 46 46 2 0 0 3 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_11 : Clear 11 10 10 4 13 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_12 : Clear 11 14 10 4 21 21 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_13 : Clear 11 14 22 4 21 0 9 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_14 : Clear 11 14 22 10 21 45 0 :=
  certified (by decide) (by decide +kernel)

/- Certified exponent intervals for third prime 11. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_15 : Clear 11 14 46 10 21 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_16 : Clear 11 22 10 4 0 0 0 :=
  certified (by decide) (by decide +kernel)

/- Union of the intervals for third prime 11. -/

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 9000 in
lemma clear11 : Clear 11 1 1 1 0 0 0 :=
  (mergeA (s:=3) clear11_1 (mergeB (s:=3) clear11_2 (mergeA (s:=9) clear11_3 (mergeB (s:=9) clear11_4 (mergeC (s:=3) (mergeA (s:=21) clear11_5 (mergeC (s:=1) clear11_6 (mergeB (s:=21) clear11_7 (mergeA (s:=45) clear11_8 (mergeB (s:=45) clear11_9 clear11_10))))) (mergeA (s:=21) (mergeA (s:=13) clear11_11 (mergeB (s:=21) clear11_12 (mergeC (s:=9) clear11_13 (mergeB (s:=45) clear11_14 clear11_15)))) clear11_16))))))

/- Certified exponent intervals for third prime 13. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_1 : Clear 13 1 1 1 3 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_2 : Clear 13 4 1 1 0 3 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_3 : Clear 13 4 4 1 9 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_4 : Clear 13 10 4 1 0 9 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_5 : Clear 13 10 10 1 21 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_6 : Clear 13 22 10 1 0 0 3 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_7 : Clear 13 22 10 4 45 21 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_8 : Clear 13 46 10 4 0 21 9 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_9 : Clear 13 46 10 10 0 13 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_10 : Clear 13 46 14 10 93 21 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_11 : Clear 13 94 14 10 0 21 21 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_12 : Clear 13 94 14 22 189 16 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_13 : Clear 13 190 14 22 0 16 45 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_14 : Clear 13 190 14 46 381 16 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_15 : Clear 13 382 14 46 0 14 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_16 : Clear 13 382 15 46 0 16 93 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_17 : Clear 13 382 15 94 765 16 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_18 : Clear 13 766 15 94 0 15 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_19 : Clear 13 766 16 94 1533 16 189 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_20 : Clear 13 1534 16 94 3069 16 125 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_21 : Clear 13 3070 16 94 0 16 107 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_22 : Clear 13 3070 16 108 6141 16 125 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_23 : Clear 13 6142 16 108 0 16 115 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_24 : Clear 13 6142 16 116 12285 16 125 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_25 : Clear 13 12286 16 116 24573 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_26 : Clear 13 24574 16 116 0 16 117 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_27 : Clear 13 24574 16 118 49149 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_28 : Clear 13 49150 16 118 0 16 118 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_29 : Clear 13 49150 16 119 98301 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_30 : Clear 13 98302 16 119 0 16 119 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_31 : Clear 13 98302 16 120 196605 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_32 : Clear 13 196606 16 120 393213 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_33 : Clear 13 393214 16 120 786429 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_34 : Clear 13 786430 16 120 1572861 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_35 : Clear 13 1572862 16 120 3145725 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_36 : Clear 13 3145726 16 120 3158061 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_37 : Clear 13 3158062 16 120 3158835 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_38 : Clear 13 3158836 16 120 3159222 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_39 : Clear 13 3159223 16 120 3159416 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_40 : Clear 13 3159417 16 120 3159513 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_41 : Clear 13 3159514 16 120 3159537 16 120 :=
  certified (by decide) (by decide +kernel)

/- Certified exponent intervals for third prime 13. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_42 : Clear 13 3159538 16 120 3159561 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_43 : Clear 13 3159562 16 120 3159610 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_44 : Clear 13 3159611 16 120 3161160 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_45 : Clear 13 3161161 16 120 3164265 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_46 : Clear 13 3164266 16 120 3170494 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_47 : Clear 13 3170495 16 120 3195657 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_48 : Clear 13 3195658 16 120 3247200 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_49 : Clear 13 3247201 16 120 3355440 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_50 : Clear 13 3355441 16 120 3595115 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_51 : Clear 13 3595116 16 120 4194301 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_52 : Clear 13 4194302 16 120 6291453 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_53 : Clear 13 6291454 16 120 0 16 120 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_54 : Clear 13 12286 16 121 0 16 125 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_55 : Clear 13 1534 16 126 0 16 189 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_56 : Clear 13 766 16 190 0 16 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_57 : Clear 13 94 17 22 189 21 0 :=
  certified (by decide) (by decide +kernel)

/- Certified exponent intervals for third prime 13. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_58 : Clear 13 190 17 22 0 21 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_59 : Clear 13 22 22 4 45 0 9 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_60 : Clear 13 22 22 10 29 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_61 : Clear 13 30 22 10 45 45 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_62 : Clear 13 30 46 10 45 0 21 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_63 : Clear 13 30 46 22 45 93 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_64 : Clear 13 30 94 22 36 0 45 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_65 : Clear 13 30 94 46 36 189 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_66 : Clear 13 30 190 46 32 0 93 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_67 : Clear 13 30 190 94 32 381 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_68 : Clear 13 30 382 94 30 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_69 : Clear 13 31 382 94 32 0 189 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_70 : Clear 13 31 382 190 32 765 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_71 : Clear 13 31 766 190 31 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_72 : Clear 13 32 766 190 32 0 381 :=
  certified (by decide) (by decide +kernel)

/- Certified exponent intervals for third prime 13. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_73 : Clear 13 32 766 382 32 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_74 : Clear 13 33 190 46 36 0 93 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_75 : Clear 13 33 190 94 36 381 0 :=
  certified (by decide) (by decide +kernel)

/- Certified exponent intervals for third prime 13. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_76 : Clear 13 33 382 94 34 0 189 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_77 : Clear 13 33 382 190 34 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_78 : Clear 13 35 382 94 36 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_79 : Clear 13 37 94 22 45 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_80 : Clear 13 46 22 4 0 45 9 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_81 : Clear 13 46 46 4 93 0 9 :=
  certified (by decide) (by decide +kernel)

/- Certified exponent intervals for third prime 13. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_82 : Clear 13 94 46 4 0 0 5 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_83 : Clear 13 94 46 6 189 93 9 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_84 : Clear 13 190 46 6 0 93 9 :=
  certified (by decide) (by decide +kernel)

/- Certified exponent intervals for third prime 13. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_85 : Clear 13 94 94 6 0 0 9 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_86 : Clear 13 46 22 10 93 45 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_87 : Clear 13 94 22 10 0 45 0 :=
  certified (by decide) (by decide +kernel)

/- Certified exponent intervals for third prime 13. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_88 : Clear 13 46 46 10 0 0 0 :=
  certified (by decide) (by decide +kernel)

/- Union of the intervals for third prime 13. -/

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 9000 in
lemma clear13 : Clear 13 1 1 1 0 0 0 :=
  (mergeA (s:=3) clear13_1 (mergeB (s:=3) clear13_2 (mergeA (s:=9) clear13_3 (mergeB (s:=9) clear13_4 (mergeA (s:=21) clear13_5 (mergeC (s:=3) clear13_6 (mergeB (s:=21) (mergeA (s:=45) clear13_7 (mergeC (s:=9) clear13_8 (mergeB (s:=13) clear13_9 (mergeA (s:=93) clear13_10 (mergeC (s:=21) clear13_11 (mergeB (s:=16) (mergeA (s:=189) clear13_12 (mergeC (s:=45) clear13_13 (mergeA (s:=381) clear13_14 (mergeB (s:=14) clear13_15 (mergeC (s:=93) clear13_16 (mergeA (s:=765) clear13_17 (mergeB (s:=15) clear13_18 (mergeC (s:=189) (mergeA (s:=1533) clear13_19 (mergeC (s:=125) (mergeA (s:=3069) clear13_20 (mergeC (s:=107) clear13_21 (mergeA (s:=6141) clear13_22 (mergeC (s:=115) clear13_23 (mergeA (s:=12285) clear13_24 (mergeC (s:=120) (mergeA (s:=24573) clear13_25 (mergeC (s:=117) clear13_26 (mergeA (s:=49149) clear13_27 (mergeC (s:=118) clear13_28 (mergeA (s:=98301) clear13_29 (mergeC (s:=119) clear13_30 (mergeA (s:=196605) clear13_31 (mergeA (s:=393213) clear13_32 (mergeA (s:=786429) clear13_33 (mergeA (s:=1572861) clear13_34 (mergeA (s:=3145725) clear13_35 (mergeA (s:=6291453) (mergeA (s:=4194301) (mergeA (s:=3595115) (mergeA (s:=3355440) (mergeA (s:=3247200) (mergeA (s:=3195657) (mergeA (s:=3170494) (mergeA (s:=3158061) clear13_36 (mergeA (s:=3164265) (mergeA (s:=3161160) (mergeA (s:=3159610) (mergeA (s:=3158835) clear13_37 (mergeA (s:=3159222) clear13_38 (mergeA (s:=3159416) clear13_39 (mergeA (s:=3159513) clear13_40 (mergeA (s:=3159561) (mergeA (s:=3159537) clear13_41 clear13_42) clear13_43))))) clear13_44) clear13_45) clear13_46)) clear13_47) clear13_48) clear13_49) clear13_50) clear13_51) clear13_52) clear13_53)))))))))))) clear13_54)))))) clear13_55)) clear13_56)))))))) (mergeA (s:=189) clear13_57 clear13_58))))))) (mergeA (s:=45) (mergeC (s:=9) clear13_59 (mergeA (s:=29) clear13_60 (mergeB (s:=45) clear13_61 (mergeC (s:=21) clear13_62 (mergeB (s:=93) clear13_63 (mergeA (s:=36) (mergeC (s:=45) clear13_64 (mergeB (s:=189) clear13_65 (mergeA (s:=32) (mergeC (s:=93) clear13_66 (mergeB (s:=381) clear13_67 (mergeA (s:=30) clear13_68 (mergeC (s:=189) clear13_69 (mergeB (s:=765) clear13_70 (mergeA (s:=31) clear13_71 (mergeC (s:=381) clear13_72 clear13_73))))))) (mergeC (s:=93) clear13_74 (mergeB (s:=381) clear13_75 (mergeA (s:=34) (mergeC (s:=189) clear13_76 clear13_77) clear13_78)))))) clear13_79)))))) (mergeC (s:=9) (mergeB (s:=45) clear13_80 (mergeA (s:=93) clear13_81 (mergeC (s:=5) clear13_82 (mergeB (s:=93) (mergeA (s:=189) clear13_83 clear13_84) clear13_85)))) (mergeB (s:=45) (mergeA (s:=93) clear13_86 clear13_87) clear13_88))))))))))

/- The interval tests close every saturated case for five odd prime divisors. -/

theorem resolved : Resolved := by
  intro r h
  rcases h with rfl|rfl|rfl
  · exact clear7
  · exact clear11
  exact clear13

theorem cutoff {s : Finset ℕ} {e : ℕ → ℕ}
    (hc : s.card = 5) (g : Good s e) (h : Away s e) (eq : Exact s e)
    (t : ℕ) (ht : ∃ x ∈ s, t ≤ x^e x) :
    t ≤ 15*(∏ i ∈ s, fee i (e i) t) :=
  cutoff_if resolved hc g h eq t ht

/- Apply the weighted product estimate to the order of prime bases and prime powers. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a17356bed20cd1cb20f8b0e5885fc8a59d57638/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.lean
-- Credit: @a458312
lemma upper_denom {p : ℕ} (hp : 3 ≤ p) (e t : ℕ) :
    (if t ≤ p then e+1 else if t ≤ p^e then (e+1)*(p-1)^2 else (e+1)*p^e) ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1)) := by
  have h (z : ℕ) (hz : 1 ≤ z) : 1 ≤ if z < t then z else 1 := by split <;> omega
  have p1 : 1 ≤ p^e := Nat.one_le_pow _ _ (by omega)
  by_cases ht : t ≤ p
  · rw [if_pos ht,if_neg (not_lt.mpr ht),one_mul]
    exact Nat.le_mul_of_pos_right _ (h _ p1)
  rw [if_neg ht,if_pos (lt_of_not_ge ht)]
  split
  · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.sub_le p 1) _).trans
      (Nat.le_mul_of_pos_right _ (h _ p1)))
  · rename_i h'
    rw [if_pos (lt_of_not_ge h')]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))

lemma smaller {p t e : ℕ} (h : 3 ≤ p) :
    (if t ≤ p then e+1 else if t ≤ p^e then (e+1)*(p-1)^2 else (e+1)*p^e) ≤ ((e+1)*(p-1)^2)*(if p^e < t then p^e else 1) := by
  have one : 1 ≤ (p-1)^2 := Nat.one_le_pow _ _ (by omega)
  have he : 1 ≤ if p^e < t then p^e else 1 := by
    split
    · exact Nat.one_le_pow _ _ (by omega)
    exact le_rfl
  split
  · exact (Nat.le_mul_of_pos_right _ one).trans (Nat.le_mul_of_pos_right _ he)
  split
  · exact Nat.le_mul_of_pos_right _ he
  rename_i h'
  rw [if_pos (lt_of_not_ge h')]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ one)

lemma six_events {x y z u p g k : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u)
    (hp : 3 ≤ p) (hg : 1 ≤ g) (hk : 0 < k)
    (bound : ∀ t : ℕ, (t ≤ x ∨ t ≤ y ∨ t ≤ z ∨ t ≤ u ∨ t ≤ p^g) →
      t ≤ k * ((if x < t then x else 1)*(if y < t then y else 1)*
        (if z < t then z else 1)*(if u < t then u else 1)*
        (if p^g < t then p^g else 1)*(if p < t then p^2 else 1))) :
    x*y*z*u*p^g*p^2 ≤ k^95 := by
  let v : ℕ → ℕ
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => u
    | 4 => p^g
    | _ => p
  let w : ℕ → ℕ := fun i => if i=5 then 2 else 1
  have hh (i : ℕ) (hi : i ∈ range 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
    rw [mem_range] at hi
    omega
  have pos (i : ℕ) (hi : i ∈ range 6) : 0 < v i := by
    rcases hh i hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> positivity
  have cut (i : ℕ) (hi : i ∈ range 6) :
      v i ≤ k * ∏ j ∈ (range 6).filter (fun j => v j < v i), v j ^ w j := by
    have le : p ≤ p^g := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < p by omega)
        (show 1 ≤ g by omega)
    have h : v i ≤ x ∨ v i ≤ y ∨ v i ≤ z ∨ v i ≤ u ∨ v i ≤ p^g := by
      rcases hh i hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> omega
    rw [prod_filter]
    simpa [prod_range_succ,v,w] using bound (v i) h
  have sz := sorted_bound (range 6) v w k pos cut
  have left : (∏ i ∈ range 6, v i^w i) = x*y*z*u*p^g*p^2 := by
    simp [prod_range_succ,v,w]
  have right : (∏ i ∈ range 6, (w i+1)) = 96 := by simp [prod_range_succ,w]
  rw [left,right] at sz
  exact Nat.le_of_mul_le_mul_left (by rw [← pow_succ']; exact sz) hk

lemma seven_events {x y z p i q f k : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hi : 1 ≤ i) (hf : 1 ≤ f) (hk : 0 < k)
    (bound : ∀ t : ℕ, (t ≤ x ∨ t ≤ y ∨ t ≤ z ∨ t ≤ p^i ∨ t ≤ q^f) →
      t ≤ k * ((if x < t then x else 1)*(if y < t then y else 1)*
        (if z < t then z else 1)*(if p^i < t then p^i else 1)*(if q^f < t then q^f else 1)*
        (if p < t then p^2 else 1)*(if q < t then q^2 else 1))) :
    x*y*z*p^i*q^f*p^2*q^2 ≤ k^287 := by
  let v : ℕ → ℕ
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => p^i
    | 4 => q^f
    | 5 => p
    | _ => q
  let w : ℕ → ℕ := fun a => if a<5 then 1 else 2
  have hh (a : ℕ) (ha : a ∈ range 7) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by
    rw [mem_range] at ha
    omega
  have pos (a : ℕ) (ha : a ∈ range 7) : 0 < v a := by
    rcases hh a ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> positivity
  have cut (a : ℕ) (ha : a ∈ range 7) :
      v a ≤ k * ∏ j ∈ (range 7).filter (fun j => v j < v a), v j ^ w j := by
    have le : p ≤ p^i := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < p by omega)
        (show 1 ≤ i by omega)
    have lq : q ≤ q^f := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < q by omega)
        (show 1 ≤ f by omega)
    have h : v a ≤ x ∨ v a ≤ y ∨ v a ≤ z ∨ v a ≤ p^i ∨ v a ≤ q^f := by
      rcases hh a ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> omega
    rw [prod_filter]
    simpa [prod_range_succ,v,w] using bound (v a) h
  have sz := sorted_bound (range 7) v w k pos cut
  have left : (∏ a ∈ range 7, v a^w a) = x*y*z*p^i*q^f*p^2*q^2 := by
    simp [prod_range_succ,v,w]
  have right : (∏ a ∈ range 7, (w a+1)) = 288 := by simp [prod_range_succ,w]
  rw [left,right] at sz
  exact Nat.le_of_mul_le_mul_left (by rw [← pow_succ']; exact sz) hk

lemma pressure {n k q : ℕ} (qp : 0 < q)
    (a : n*q^2 ≤ k^95) (b : n ≤ (k*(q-1)^2)^31) :
    n ≤ k^93 := by
  have c := b.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left k
    (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)) 31)
  rw [mul_pow] at c
  have t := Nat.pow_le_pow_left a 31
  rw [mul_pow] at t
  apply (Nat.pow_le_pow_iff_left (by decide : (32:ℕ) ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (q^2)^31 by positivity)
  calc
    _ = n*(n^31*(q^2)^31) := by rw [← mul_assoc,← pow_succ']
    _ ≤ (k^31*(q^2)^31)*(k^95)^31 := Nat.mul_le_mul c t
    _ = (k^93)^32*(q^2)^31 := by
      rw [mul_right_comm,← pow_mul,← pow_add,← pow_mul k 93 32]

lemma event_bound {n k t : ℕ} (tp : 0 < t)
    (a : n*t ≤ k^287) (b : n ≤ (k*t)^31) :
    n ≤ k^279 := by
  rw [mul_pow] at b
  have u := Nat.pow_le_pow_left a 31
  rw [mul_pow] at u
  apply (Nat.pow_le_pow_iff_left (by decide : (32:ℕ) ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^31 by positivity)
  calc
    _ = n*(n^31*t^31) := by rw [← mul_assoc,← pow_succ']
    _ ≤ (k^31*t^31)*(k^287)^31 := Nat.mul_le_mul b u
    _ = (k^279)^32*t^31 := by
      rw [mul_right_comm,← pow_mul,← pow_add,← pow_mul k 279 32]

/- Only the last one or two primes need additional factors in the product estimate. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a17356bed20cd1cb20f8b0e5885fc8a59d57638/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.lean
-- Credit: @a458312
lemma weighted_seven {x r p q a b j i f : ℕ} (hx : 5 ≤ x) (xr : x < r) (rp : r < p) (pq : p < q)
    (hi : 1 ≤ i) (hf : 1 ≤ f) (h : (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D x b t*(D r j t*(D p i t*D q f t)))))) :
    3^a*x^b*r^j*p^i*q^f*p^2*q^2 ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(2*(x-1)*(r-1))^2))^287 := by
  have x1 : 0 < x-1 := by omega
  have r1 : 0 < r-1 := by omega
  have hr0 : 0 < r := by omega
  apply seven_events (by positivity) (by positivity) (by positivity)
    (by omega) (by omega) hi hf (by  positivity)
  intro t le
  have lim := Nat.mul_le_mul_left 15
    (Nat.mul_le_mul (smaller (e:=a) (t:=t) (by decide : 3 ≤ 3))
      (Nat.mul_le_mul (smaller (e:=b) (t:=t) (by omega : 3 ≤ x))
        (Nat.mul_le_mul (smaller (e:=j) (t:=t) (show 3 ≤ r by omega))
          (Nat.mul_le_mul (upper_denom (by omega : 3 ≤ p) i t)
            (upper_denom (by omega : 3 ≤ q) f t)))))
  norm_num only [Nat.reduceSub] at lim
  exact (h t le).trans (lim.trans_eq (by ring))

lemma weighted_bound {x r p q a b j i f : ℕ} (hx : 5 ≤ x) (xr : x < r) (rp : r < p) (pq : p < q)
    (hf : 1 ≤ f) (h : (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D x b t*(D r j t*(D p i t*D q f t)))))) :
    3^a*x^b*r^j*p^i*q^f*q^2 ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(2*(x-1)*(r-1)*(p-1))^2))^95 := by
  have x1 : 0 < x-1 := by omega
  have r1 : 0 < r-1 := by omega
  have p1 : 0 < p-1 := by omega
  have hr0 : 0 < r := by omega
  have hp0 : 0 < p := by omega
  apply six_events (by positivity) (by positivity) (by positivity) (by positivity)
    (by omega) hf (by positivity)
  intro t le
  have lim := Nat.mul_le_mul_left 15
    (Nat.mul_le_mul (smaller (e:=a) (t:=t) (by decide : 3 ≤ 3))
      (Nat.mul_le_mul (smaller (e:=b) (t:=t) (by omega : 3 ≤ x))
        (Nat.mul_le_mul (smaller (e:=j) (t:=t) (show 3 ≤ r by omega))
          (Nat.mul_le_mul (smaller (e:=i) (t:=t) (show 3 ≤ p by omega))
            (upper_denom (by omega : 3 ≤ q) f t)))))
  norm_num only [Nat.reduceSub] at lim
  exact (h t le).trans (lim.trans_eq (by ring))

/- A weighted estimate for the divisor count, using only the first five odd prime lower bounds. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a17356bed20cd1cb20f8b0e5885fc8a59d57638/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.lean
-- Credit: @a458312
lemma mean_two (x y : ℕ) : 4*(x*y) ≤ (x+y)^2 := by
  zify
  linarith only [sq_nonneg ((x:ℤ)-y)]

lemma mean_four (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have zz := Nat.mul_le_mul (mean_two a b) (mean_two c d)
  rw [← mul_pow] at zz
  have mm := Nat.pow_le_pow_left (mean_two (a+b) (c+d)) 2
  rw [mul_pow,←pow_mul] at mm
  exact le_trans (le_of_eq (by ring))
    ((Nat.mul_le_mul_left _ zz).trans (mm.trans_eq (by ring)))

lemma mean_five {a b c d e u : ℕ} (up : 0 < u)
    (h : a+b+c+d+e ≤ 5*u) : a*b*c*d*e ≤ u^5 := by
  have v := Nat.mul_le_mul (mean_four a b c d) (mean_four e u u u)
  rw [← mul_pow] at v
  have q : (a+b+c+d)*(e+u+u+u) ≤ 16*u^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    exact (mean_two _ _).trans ((Nat.pow_le_pow_left
      (show a+b+c+d+(e+u+u+u) ≤ 8*u by omega) 2).trans_eq (by ring))
  have z := v.trans (Nat.pow_le_pow_left q 4)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 65536*u^3 by positivity)
  exact le_trans (le_of_eq (by ring)) (z.trans_eq (by ring))

lemma counted {x r p q a b j i f L : ℕ} (hx : 5 ≤ x) (hr : 7 ≤ r) (hp : 11 ≤ p) (hq : 13 ≤ q)
    (h : 3^a*x^b*r^j*p^i*q^f < 2^L) :
    15*a+23*b+28*j+34*i+37*f < 10*L := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  have u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2^15 ≤ 3^10) a)
      (Nat.pow_le_pow_left ((by decide : 2^23 ≤ 5^10).trans (Nat.pow_le_pow_left hx 10)) b))
      (Nat.pow_le_pow_left ((by decide : 2^28 ≤ 7^10).trans (Nat.pow_le_pow_left hr 10)) j))
      (Nat.pow_le_pow_left ((by decide : 2^34 ≤ 11^10).trans (Nat.pow_le_pow_left hp 10)) i))
      (Nat.pow_le_pow_left ((by decide : 2^37 ≤ 13^10).trans (Nat.pow_le_pow_left hq 10)) f)
  have t := Nat.pow_lt_pow_left h (show 10 ≠ 0 by decide)
  simp only [← pow_mul,← pow_add] at u
  rw [mul_comm 10 a,mul_comm 10 b,mul_comm 10 j,mul_comm 10 i,mul_comm 10 f] at u
  simp only [pow_mul _ _ 10, ← mul_pow] at u
  rw [mul_comm 10 L,pow_mul 2 L 10]
  exact u.trans_lt t

lemma tau_by_size {x r p q a b j i f L : ℕ} (hx : 5 ≤ x) (hr : 7 ≤ r) (hp : 11 ≤ p) (hq : 13 ≤ q)
    (h : 3^a*x^b*r^j*p^i*q^f < 2^L) :
    ((a+1)*(b+1)*(j+1)*(i+1)*(f+1)) ≤ ((10*L+141)/5)^5/12152280 := by
  have z := counted hx hr hp hq h
  have u := mean_five (a:=15*(a+1)) (b:=23*(b+1)) (c:=28*(j+1)) (d:=34*(i+1)) (e:=37*(f+1))
    (u:=(10*L+141)/5) (by omega) (by omega)
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  exact le_trans (le_of_eq (by ring)) u

/- A direct comparison of the cost bound with a power of two. -/

lemma compare_cost {d c b : ℕ} (h : 10 ≤ b)
    (test : c*(2*d*(b+1)+29)^5 < 2^b*12152280)
    {t : ℕ} (ht : b ≤ t) :
    c*(2*d*(t+1)+29)^5 < 2^t*12152280 := by
  induction t, ht using Nat.le_induction with
  | base => exact test
  | succ i le ih =>
    have u : 10*(2*d*(i+1+1)+29) ≤ 11*(2*d*(i+1)+29) := by
      linarith only [Nat.mul_le_mul_left d (show 10 ≤ i from h.trans le),Nat.zero_le d]
    apply Nat.lt_of_mul_lt_mul_left _ (a:=10^5)
    calc
      _ = c*(10*(2*d*(i+1+1)+29))^5 := by rw [mul_pow,mul_left_comm]
      _ ≤ c*(11*(2*d*(i+1)+29))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)
      _ = 11^5*(c*(2*d*(i+1)+29)^5) := by rw [mul_pow,mul_left_comm]
      _ < 11^5*(2^i*12152280) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ (2*10^5)*(2^i*12152280) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [pow_succ 2 i]; ring

lemma cap {x r p q a b j i f d C B : ℕ}
    (hx : 5 ≤ x) (hr : 7 ≤ r) (hp : 11 ≤ p) (hq : 13 ≤ q)
    (hd : 0 < d) (hb : 10 ≤ B)
    (test : (15*C^2)*(2*d*(B+1)+29)^5 < 2^B*12152280)
    (bound : 3^a*x^b*r^j*p^i*q^f ≤ (15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*C^2)^d) :
    15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*C^2 < 2^B ∧
    3^a*x^b*r^j*p^i*q^f < 2^(B*d) := by
  let K := 15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*C^2
  have sm : K < 2^B := by
    by_contra! h
    let l := Nat.log 2 K
    have le : B ≤ l := Nat.le_log_of_pow_le (by decide) h
    have v : 3^a*x^b*r^j*p^i*q^f < 2^((l+1)*d) := by
      rw [pow_mul]
      exact bound.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) K) hd.ne')
    have t := (Nat.le_div_iff_mul_le (by decide : 0 < 12152280)).mp (tau_by_size hx hr hp hq v)
    have z : ((10*((l+1)*d)+141)/5)^5 ≤ (2*d*(l+1)+29)^5 := by
      apply Nat.pow_le_pow_left
      rw [mul_comm (l+1),mul_assoc 2]
      omega
    have hK : 0 < K := lt_of_lt_of_le (by positivity) h
    apply (compare_cost hb test le).not_ge
    apply le_trans (Nat.mul_le_mul_right 12152280 (Nat.pow_log_le_self 2 hK.ne'))
    apply le_trans _ (Nat.mul_le_mul_left (15*C^2) (t.trans z))
    unfold K
    exact le_of_eq (by ring)
  refine ⟨sm,bound.trans_lt ?_⟩
  rw [pow_mul]
  exact Nat.pow_lt_pow_left sm hd.ne'

/- Consequences of the strict product inequality when 3 and at least one of 5 and 7 occur. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a17356bed20cd1cb20f8b0e5885fc8a59d57638/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.lean
-- Credit: @a458312
lemma gap {x a b : ℕ} (p : x.Prime) (lo : a ≤ x)
    (test : ∀ i : Fin (b-a), ¬Nat.Prime (a+i.val)) : b ≤ x := by
  by_contra! h
  have t := test ⟨x-a,by omega⟩
  simp only [Nat.add_sub_of_le lo] at t
  exact t p

lemma abundance_lower {r p q a b c : ℕ} (h : 16*(r-1)*(p-1)*(q-1)<15*r*p*q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ar : a ≤ r) (bp : b ≤ p) (cq : c ≤ q) :
    (16*(a-1)*(b-1)*(c-1)<15*a*b*c) := by
  have z := Nat.mul_le_mul (Nat.mul_le_mul (ratio_step ha ar) (ratio_step hb bp))
    (ratio_step hc cq)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r*p*q))
  have pos : 0 < a*b*c := by positivity
  linarith only [Nat.mul_lt_mul_of_pos_right h pos,Nat.mul_le_mul_left 16 z]

lemma floor_pair {r p q : ℕ} (h : 16*(r-1)*(p-1)*(q-1)<15*r*p*q) (hr : 11 ≤ r)
    (rp : r < p) (pq : p < q) (r0 : r.Prime) (p0 : p.Prime) (q0 : q.Prime) :
    (r=11 ∨ r=13 ∨ (r=17 ∧ p≤503) ∨ (r=19 ∧ p≤181) ∨ (r=23 ∧ p≤97) ∨
    (r=29 ∧ p≤61) ∨ (r=31 ∧ p≤59) ∨ (r=37 ∧ p≤47) ∨ (r=41 ∧ p≤47)) := by
  have limited {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
      (no : ¬(16*(a-1)*(b-1)*(c-1)<15*a*b*c)) (ar : a ≤ r) (bp : b ≤ p) (cq : c ≤ q) : False :=
    no (abundance_lower h ha hb hc ar bp cq)
  have rb : r < 43 := by
    by_contra! h
    have pb : 47 ≤ p := gap (a:=44) p0 (by omega) (by decide +kernel)
    have qb : 53 ≤ q := gap (a:=48) q0 (by omega) (by decide +kernel)
    exact limited (by decide : 1 ≤ 43) (by decide : 1 ≤ 47) (by decide : 1 ≤ 53)
      (by decide) h pb qb
  have list : r ∈ [11,13,17,19,23,29,31,37,41] := by
    have t : ∀ i : Fin 43, 11 ≤ i.val → i.val.Prime →
        i.val ∈ [11,13,17,19,23,29,31,37,41] := by decide +kernel
    exact t ⟨r,rb⟩ hr r0
  simp at list
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp
  · simp
  · have v : p ≤ 503 := by
      by_contra! z
      have pb : 509 ≤ p := gap (a:=504) p0 (by omega) (by decide +kernel)
      have qb : 521 ≤ q := gap (a:=510) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 17) (by decide : 1 ≤ 509) (by decide : 1 ≤ 521)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 181 := by
      by_contra! z
      have pb : 191 ≤ p := gap (a:=182) p0 (by omega) (by decide +kernel)
      have qb : 193 ≤ q := gap (a:=192) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 19) (by decide : 1 ≤ 191) (by decide : 1 ≤ 193)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 97 := by
      by_contra! z
      have pb : 101 ≤ p := gap (a:=98) p0 (by omega) (by decide +kernel)
      have qb : 103 ≤ q := gap (a:=102) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 23) (by decide : 1 ≤ 101) (by decide : 1 ≤ 103)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 61 := by
      by_contra! z
      have pb : 67 ≤ p := gap (a:=62) p0 (by omega) (by decide +kernel)
      have qb : 71 ≤ q := gap (a:=68) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 29) (by decide : 1 ≤ 67) (by decide : 1 ≤ 71)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 59 := by
      by_contra! z
      have pb : 61 ≤ p := gap (a:=60) p0 (by omega) (by decide +kernel)
      have qb : 67 ≤ q := gap (a:=62) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 31) (by decide : 1 ≤ 61) (by decide : 1 ≤ 67)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 47 := by
      by_contra! z
      have pb : 53 ≤ p := gap (a:=48) p0 (by omega) (by decide +kernel)
      have qb : 59 ≤ q := gap (a:=54) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 37) (by decide : 1 ≤ 53) (by decide : 1 ≤ 59)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 47 := by
      by_contra! z
      have pb : 53 ≤ p := gap (a:=48) p0 (by omega) (by decide +kernel)
      have qb : 59 ≤ q := gap (a:=54) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 41) (by decide : 1 ≤ 53) (by decide : 1 ≤ 59)
        (by decide) le_rfl pb qb
    simp [v]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7f514bb94f4cd77f89835d2b3794e2bb38efb309/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H3.R1.lean
-- Credit: @a458312
lemma abundance_seven {r p q a b c : ℕ} (h : (8*(r-1)*(p-1)*(q-1) < 7*r*p*q))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ar : a ≤ r) (bp : b ≤ p) (cq : c ≤ q) :
    (8*(a-1)*(b-1)*(c-1) < 7*a*b*c) := by
  have z := Nat.mul_le_mul (Nat.mul_le_mul (ratio_step ha ar) (ratio_step hb bp))
    (ratio_step hc cq)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r*p*q))
  have pos : 0 < a*b*c := by positivity
  linarith only [Nat.mul_lt_mul_of_pos_right h pos,Nat.mul_le_mul_left 8 z]

lemma finite_pairs {r p q : ℕ} (h : (8*(r-1)*(p-1)*(q-1) < 7*r*p*q)) (hr : 11 ≤ r)
    (rp : r < p) (pq : p < q) (r0 : r.Prime) (p0 : p.Prime) (q0 : q.Prime)
    : (r=19 ∧ p=23 ∧ q=29) ∨ (
    (((r=11 ∧ p ∈ [29,31,37,41,43,47]) ∨ (r=13 ∧ p ∈ [19,23,29,31]) ∨ (r=17 ∧ p ∈ [19,23])) ∨
      (r=11 ∧ p ∈ [13,17,19]) ∨
      (r=11 ∧ p=23) ∨
      (r=13 ∧ p=17)) ∧ (((r=11 ∧ p≤23) ∨ (r=13 ∧ p≤19)) ∨ q < 320)) := by
  have rb : r < 23 := by
    by_contra! a
    have e := abundance_seven h (by decide) (by decide) (by decide) a
      (show 23 ≤ p by omega) (show 23 ≤ q by omega)
    exact (by decide : ¬ (8*(23-1)*(23-1)*(23-1) < 7*23*23*23)) e
  have pb : p < 53 := by
    by_contra! a
    have e := abundance_seven h (by decide) (by decide) (by decide) hr a
      (show 53 ≤ q by omega)
    exact (by decide : ¬ (8*(11-1)*(53-1)*(53-1) < 7*11*53*53)) e
  have step : p+2 ≤ q := by
    obtain ⟨a,ha⟩ := p0.odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ := q0.odd_of_ne_two (by omega)
    omega
  have pc := abundance_seven h (by omega : 1 ≤ r) (by omega : 1 ≤ p) (by omega) le_rfl le_rfl step
  have aux : ∀ i : Fin 23, 11 ≤ i.val → i.val.Prime →
      ∀ j : Fin 53, i.val < j.val → j.val.Prime →
      (8*(i.val-1)*(j.val-1)*((j.val+2)-1) < 7*i.val*j.val*(j.val+2)) →
      (i.val=19 ∧ j.val=23) ∨
      (((i.val=11 ∧ j.val ∈ [29,31,37,41,43,47]) ∨ (i.val=13 ∧ j.val ∈ [19,23,29,31]) ∨ (i.val=17 ∧ j.val ∈ [19,23])) ∨
      (i.val=11 ∧ j.val ∈ [13,17,19]) ∨
      (i.val=11 ∧ j.val=23) ∨
      (i.val=13 ∧ j.val=17)) ∧ (((i.val=11 ∧ j.val≤23) ∨ (i.val=13 ∧ j.val≤19)) ∨ ¬(8*(i.val-1)*(j.val-1)*(320-1) < 7*i.val*j.val*320)) := by
    decide +kernel
  rcases aux ⟨r,rb⟩ hr r0 ⟨p,pb⟩ rp p0 pc with ⟨u,v⟩|⟨a,b⟩
  · change r=19 at u
    change p=23 at v
    subst r p
    have qb : q < 30 := by
      by_contra! t
      have e := abundance_seven h (by decide) (by decide) (by decide) le_rfl le_rfl t
      exact (by decide : ¬(8*(19-1)*(23-1)*(30-1) < 7*19*23*30)) e
    have e : q=29 := by interval_cases q <;> first | rfl | norm_num at q0
    exact Or.inl ⟨rfl,rfl,e⟩
  right
  refine ⟨a,?_⟩
  rcases b with b|b
  · exact Or.inl b
  right
  by_contra! t
  change ¬(8*(r-1)*(p-1)*(320-1) < 7*r*p*320) at b
  exact b (abundance_seven h (by omega : 1 ≤ r) (by omega : 1 ≤ p) (by decide) le_rfl le_rfl t)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a17356bed20cd1cb20f8b0e5885fc8a59d57638/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.lean
-- Credit: @a458312
lemma split_five {s : Finset ℕ} {x r p q : ℕ} (hx : 5 ≤ x) (xr : x < r) (rp : r < p) (pq : p < q)
    (he : s = {3,x,r,p,q}) (a : ℕ → ℕ) :
    (∏ i ∈ s, a i) = a 3*(a x*(a r*(a p*a q))) := by
  rw [he,prod_insert,prod_insert,prod_insert,prod_insert,prod_singleton] <;> simp <;> omega

/- Identify the second prime, and the finite alternatives for the next pair. -/

lemma ordered_support {s : Finset ℕ} (h : s.card = 5)
    (hs : ∀ i ∈ s, Nat.Prime i ∧ Odd i)
    (h3 : 3 ∈ s) (h57 : 5 ∈ s ∨ 7 ∈ s)
    (hf : 2*(∏ x ∈ s, (x-1)) < (∏ x ∈ s, x)) :
    ∃ x r p q : ℕ, (x=5 ∨ x=7) ∧ x < r ∧ 7 ≤ r ∧ r < p ∧ 11 ≤ p ∧ p < q ∧ 13 ≤ q ∧
      s = {3,x,r,p,q} ∧ 4*(x-1)*(r-1)*(p-1)*(q-1)<3*x*r*p*q := by
  obtain ⟨a,b,r,p,q,ab,br,rp,pq,eq,w,v⟩ := ordered h
  have ap := hs a (by rw [eq];simp)
  have bp := hs b (by rw [eq];simp)
  have rr := hs r (by rw [eq];simp)
  have pr := hs p (by rw [eq];simp)
  have qr := hs q (by rw [eq];simp)
  rw [eq] at h3 h57
  simp only [mem_insert,mem_singleton] at h3 h57
  obtain ⟨x,hx⟩ := ap.2
  obtain ⟨y,hy⟩ := bp.2
  obtain ⟨z,hz⟩ := rr.2
  obtain ⟨u,hu⟩ := pr.2
  obtain ⟨t,ht⟩ := qr.2
  have h0 := ap.1.two_le
  have n9 : p ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ pr.1)
  have aa : a = 3 := by omega
  have bb : b = 5 ∨ b = 7 := by omega
  subst aa
  refine ⟨b,r,p,q,bb,br,by omega,rp,by omega,pq,by omega,eq,?_⟩
  rw [w,v] at hf
  norm_num only [Nat.reduceSub] at hf
  linarith only [hf]

lemma limits {x r p q : ℕ} (hx : x=5 ∨ x=7) (xr : x < r) (hr : 7 ≤ r)
    (rp : r < p) (pq : p < q) (r0 : r.Prime) (p0 : p.Prime) (q0 : q.Prime)
    (h : 4*(x-1)*(r-1)*(p-1)*(q-1)<3*x*r*p*q) :
    (x=5 ∧ (r=7 ∨ r=11 ∨ r=13)) ∨
    (x=5 ∧ 17 ≤ r ∧ r ≤ 41 ∧ (r-1)*(p-1)≤8032 ∧ p≤503) ∨
    (x=7 ∧ 11 ≤ r ∧ r ≤ 19 ∧ p ≤ 47 ∧ (r-1)*(p-1)≤460) := by
  have r1 : r=7 ∨ 11 ≤ r := by
    by_cases h : r=7
    · exact Or.inl h
    exact Or.inr (gap (a:=8) r0 (by omega) (by decide))
  rcases hx with rfl|rfl
  · rcases r1 with u|u
    · exact Or.inl ⟨rfl,Or.inl u⟩
    have e : 16*(r-1)*(p-1)*(q-1)<15*r*p*q := h
    rcases floor_pair e u rp pq r0 p0 q0 with a|a|a|a|a|a|a|a|a
    · exact Or.inl ⟨rfl,Or.inr (Or.inl a)⟩
    · exact Or.inl ⟨rfl,Or.inr (Or.inr a)⟩
    all_goals
      obtain ⟨rfl,v⟩ := a
      right;left
      simp <;> omega
  right;right
  have e : 8*(r-1)*(p-1)*(q-1)<7*r*p*q := by
    norm_num only [Nat.reduceSub] at h
    linarith only [h]
  rcases finite_pairs e (by omega) rp pq r0 p0 q0 with ⟨rfl,rfl,rfl⟩|⟨a,_⟩
  · decide
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with (⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩)|⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩ <;>
    simp <;> omega

/- Explicit bounds with one steep estimate for each class of prime triples. -/

lemma uniform {x r p q a b j i f : ℕ} (hx : 5 ≤ x) (xr : x < r) (rp : r < p) (pq : p < q)
    (hr : 7 ≤ r) (hp : 11 ≤ p) (hq : 13 ≤ q) (hi : 1 ≤ i) (hf : 1 ≤ f)
    (pair : (x=5 ∧ (r=7 ∨ r=11 ∨ r=13)) ∨
      (x=5 ∧ 17 ≤ r ∧ r ≤ 41 ∧ (r-1)*(p-1)≤8032 ∧ p≤503) ∨
      (x=7 ∧ 11 ≤ r ∧ r ≤ 19 ∧ p ≤ 47 ∧ (r-1)*(p-1)≤460))
    (t : (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D x b t*(D r j t*(D p i t*D q f t))))))
    (bnd : 3^a*x^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(2*(x-1)*(r-1)*(p-1))^2)*(q-1)^2)^31) :
    3^a*x^b*r^j*p^i*q^f < 2^19530 ∧
    (r=7 → 3^a*x^b*r^j*p^i*q^f < 2^18972) ∧
    (17 ≤ r → 3^a*x^b*r^j*p^i*q^f < 2^7626) ∧
    (x=7 → 3^a*x^b*r^j*p^i*q^f < 2^6975) := by
  rcases pair with h|h
  · have u := h.1
    have n := weighted_seven hx xr rp pq hi hf t
    rw [mul_assoc] at n
    have d : (15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(2*(x-1)*(r-1)*(p-1))^2)*(q-1)^2 ≤
        (15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(2*(x-1)*(r-1))^2)*(p^2*q^2) := by
      rw [mul_pow (2*(x-1)*(r-1)),← mul_assoc _ ((2*(x-1)*(r-1))^2) ((p-1)^2),← mul_assoc _ (p^2) (q^2)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le p 1) 2))
        (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)
    have z := event_bound (by positivity : 0 < p^2*q^2) n (bnd.trans (Nat.pow_le_pow_left d 31))
    have step {c k : ℕ} (hc : 2*(x-1)*(r-1) ≤ c) (hk : 10 ≤ k)
        (test : (15*c^2)*(2*279*(k+1)+29)^5 < 2^k*12152280) :
        3^a*x^b*r^j*p^i*q^f < 2^(k*279) := by
      exact (cap hx hr hp hq (by decide : 0 < 279) hk test
        (z.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)) _))).2
    have m : 2*(x-1) = 8 := by omega
    rw [m] at step
    have w := step (k:=70) (c:=96) (by omega) (by decide : 10 ≤ 70) (by decide +kernel)
    rw [show (70:ℕ)*279=19530 by decide] at w
    refine ⟨w,?_,?_,?_⟩
    · intro v
      have w' := step (k:=68) (c:=48) (by omega) (by decide : 10 ≤ 68) (by decide +kernel)
      rwa [show (68:ℕ)*279=18972 by decide] at w'
    · intro v; omega
    · intro v; omega
  have n := pressure (by omega : 0 < q) (weighted_bound hx xr rp pq hf t) bnd
  have step {c k : ℕ} (hc : 2*(x-1)*((r-1)*(p-1)) ≤ c) (hk : 10 ≤ k)
      (test : (15*c^2)*(2*93*(k+1)+29)^5 < 2^k*12152280) :
      3^a*x^b*r^j*p^i*q^f < 2^(k*93) := by
    rw [← mul_assoc] at hc
    exact (cap hx hr hp hq (by decide : 0 < 93) hk test
      (n.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)) _))).2
  rcases h with h|h
  · have c : 2*(x-1) = 8 := by omega
    rw [c] at step
    have v := step (c:=64256) (by omega) (by decide : 10 ≤ 82) (by decide +kernel)
    rw [show (82:ℕ)*93=7626 by decide] at v
    refine ⟨v.trans_le (Nat.pow_le_pow_right (by decide) (by decide)),?_,fun _ => v,?_⟩
    · intro z;omega
    · intro z;omega
  have c : 2*(x-1) = 12 := by omega
  rw [c] at step
  have v := step (c:=5520) (by omega) (by decide : 10 ≤ 75) (by decide +kernel)
  rw [show (75:ℕ)*93=6975 by decide] at v
  refine ⟨v.trans_le (Nat.pow_le_pow_right (by decide) (by decide)),?_,?_,fun _ => v⟩
  · intro z;omega
  exact fun _ => v.trans_le (Nat.pow_le_pow_right (by decide) (by decide))

/- Uniform estimates for the underlying equation, without any initial size or square-class assumption. -/

lemma estimates {s : Finset ℕ} {e : ℕ → ℕ} {x r p q : ℕ}
    (hc : s.card = 5) (g : Good s e) (h : Away s e) (eq : Exact s e)
    (hx : x=5 ∨ x=7) (xr : x < r) (hr : 7 ≤ r)
    (rp : r < p) (hp : 11 ≤ p) (pq : p < q) (hq : 13 ≤ q)
    (rw0 : s = {3,x,r,p,q}) (wide : 4*(x-1)*(r-1)*(p-1)*(q-1)<3*x*r*p*q)
    (bd : (∏ i ∈ s, i^e i) ≤ (3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2)^(2^s.card-1)) :
    let n := ∏ i ∈ s, i^e i
    n < 2^19530 ∧ (r=7 → n < 2^18972) ∧ (17 ≤ r → n < 2^7626) ∧ (x=7 → n < 2^6975) := by
  have h3 : 3 ∈ s := by rw [rw0];simp
  have xm : x ∈ s := by rw [rw0];simp
  have x5 : 5 ≤ x := by omega
  have rm : r ∈ s := by rw [rw0];simp
  have pm : p ∈ s := by rw [rw0];simp
  have qm : q ∈ s := by rw [rw0];simp
  have r0 := (g r rm).1
  have p0 := (g p pm).1
  have q0 := (g q qm).1
  have ps := limits hx xr hr rp pq r0 p0 q0 wide
  have aux := split_five x5 xr rp pq rw0
  have th := cutoff hc g h eq
  have height : 3^e 3*x^e x*r^e r*p^e p*q^e q ≤
      (15*((e 3+1)*(e x+1)*(e r+1)*(e p+1)*(e q+1))*(2*(x-1)*(r-1)*(p-1))^2*(q-1)^2)^31 := by
    rw [hc,aux,aux,aux] at bd
    norm_num only [Nat.reducePow,Nat.reduceSub,Nat.reduceMul] at bd
    convert bd using 1
    · ring
    congr 1
    ring
  have threshold : let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^e 3 ∨ t ≤ x^e x ∨ t ≤ r^e r ∨ t ≤ p^e p ∨ t ≤ q^e q) →
        t ≤ 15*(D 3 (e 3) t*(D x (e x) t*(D r (e r) t*(D p (e p) t*D q (e q) t)))) := by
    intro D t le
    have m : ∃ z ∈ s, t ≤ z^e z := by
      rcases le with z|z|z|z|z
      · exact ⟨3,h3,z⟩
      · exact ⟨x,xm,z⟩
      · exact ⟨r,rm,z⟩
      · exact ⟨p,pm,z⟩
      exact ⟨q,qm,z⟩
    have u := th t m
    rw [aux] at u
    exact u
  have cut := uniform x5 xr rp pq hr hp hq (g p pm).2.2 (g q qm).2.2 ps threshold height
  dsimp only
  rw [aux]
  simpa only [mul_assoc] using cut

theorem upper {s : Finset ℕ} {e : ℕ → ℕ} (hc : s.card = 5)
    (h3 : 3 ∈ s) (g : Good s e) (eq : Exact s e) :
    let n := ∏ i ∈ s, i^e i
    n < 2^19530 ∧ (5 ∉ s → n < 2^6975) ∧ (7 ∈ s → n < 2^18972) ∧
    ((∀ z ∈ s, z ≠ 3 → z ≠ 5 → 17 ≤ z) → n < 2^7626) := by
  have p := support_test (s:=s) (e:=e)
    (fun z hz => (size (g z hz).1 (g z hz).2.1).1)
    (fun z hz => (g z hz).1) (fun z hz => (g z hz).2.2) hc.ge h3 eq
  dsimp only at p
  obtain ⟨hf,bd,_,_,hp,off⟩ := p
  obtain ⟨x,r,p,q,hx,xr,hr,rp,hp',pq,hq,w,v⟩ :=
    ordered_support hc (fun z hz => ⟨(g z hz).1,(g z hz).2.1⟩) h3 (hp hc) hf
  have h : Away s e := fun z hz => (off z hz).1
  obtain ⟨a,b,c,d⟩ := estimates hc g h eq hx xr hr rp hp' pq hq w v bd
  refine ⟨a,?_,?_,?_⟩
  · intro hn
    rw [w] at hn
    simp only [mem_insert,mem_singleton] at hn
    exact d (by omega)
  · intro hn
    rw [w] at hn
    simp only [mem_insert,mem_singleton] at hn
    rcases hx with hx|hx
    · exact b (by omega)
    exact (d hx).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  intro z
  exact c (z r (by rw [w]; simp) (by omega) (by omega))

/- Application to the original divisor problem. -/

lemma without_three {a b c d t : ℕ} (ha : 5 ≤ a) (hb : 7 ≤ b)
    (hc : 11 ≤ c) (hd : 13 ≤ d) (ht : 15 ≤ t) :
    (2^5+1)*(a*(b*(c*(d*t)))) < 2*2^5*((a-1)*((b-1)*((c-1)*((d-1)*(t-1))))) := by
  have h := Nat.mul_le_mul (ratio_step (by decide) ha) (Nat.mul_le_mul (ratio_step (by decide) hb)
    (Nat.mul_le_mul (ratio_step (by decide) hc)
      (Nat.mul_le_mul (ratio_step (by decide) hd) (ratio_step (by decide) ht))))
  norm_num only [Nat.reduceSub] at h
  have h0 : 0 < (a-1)*((b-1)*((c-1)*((d-1)*(t-1)))) := by
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega)
      (Nat.mul_pos (by omega) (by omega))))
  linarith only [h,h0]

lemma ratio_bound (s : Finset ℕ) (e : ℕ → ℕ) (hs : s.card = 5)
    (hv : ∀ p ∈ s, 3 ≤ p ∧ 1 ≤ e p)
    (eq : (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))) :
    2*2^5*(∏ p ∈ s, (p-1)) ≤ (2^5+1)*(∏ p ∈ s, p) := by
  have h1 (p : ℕ) (hp : p ∈ s) :
      (p-1)*moment p (e p+1) ≤ p*scale p (e p) :=
    (Nat.le_add_right _ _).trans_eq (telescoping (hv p hp).1 _).2
  have h2 (p : ℕ) (hp : p ∈ s) :
      2*((p-1)*geom p (e p+1)) ≤ p*scale p (e p) := by
    have le : (p-1)*geom p (e p+1) ≤ p*p^e p :=
      (Nat.le_add_right _ _).trans_eq (telescoping (hv p hp).1 _).1
    have z := (hv p hp).2
    exact (Nat.mul_le_mul (show 2 ≤ e p+1 by omega) le).trans_eq (by unfold scale;ring)
  have a := prod_le_prod (s:=s) (fun _ _ => Nat.zero_le _) h1
  have b := prod_le_prod (s:=s) (fun _ _ => Nat.zero_le _) h2
  simp only [prod_mul_distrib,prod_const,hs] at a b
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ p ∈ s, scale p (e p) from
    prod_pos fun p hp => scale_pos (hv p hp).1 _)
  linarith only [a,b,congrArg (fun x => x*(∏ p ∈ s, (p-1))) eq]

theorem three {s : Finset ℕ} {e : ℕ → ℕ} (hs : s.card = 5)
    (hv : ∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < e p) (eq : Exact s e) : 3 ∈ s := by
  by_contra h3
  have h := ratio_bound _ _ hs (fun p hp => ⟨(size (hv p hp).1 (hv p hp).2.1).1,
    (hv p hp).2.2⟩) eq
  obtain ⟨a,b,c,d,t,ab,bc,cd,dt,fac,r,f⟩ := ordered hs
  have aux (p : ℕ) (hp : p ∈ ({a,b,c,d,t} : Finset ℕ)) : p%2=1 ∧ 5 ≤ p ∧ p ≠ 9 := by
    rw [← fac] at hp
    obtain ⟨pr,op,_⟩ := hv p hp
    have ne : p ≠ 3 := fun z => h3 (z ▸ hp)
    exact ⟨Nat.odd_iff.mp op,(size pr op).2 ne,fun z => (by decide : ¬Nat.Prime 9) (z ▸ pr)⟩
  have u := aux a (by simp)
  have v := aux b (by simp)
  have w := aux c (by simp)
  have y := aux d (by simp)
  have z := aux t (by simp)
  rw [r,f] at h
  exact (without_three (b:=b) (c:=c) (d:=d) (t:=t) u.2.1 (by omega) (by omega)
    (by omega) (by omega)).not_ge h

/- Combine lower bounds for the exponents before estimating the distance from the limiting product. -/

lemma product_loss (s : Finset ℕ) (A B P W : ℕ → ℕ) (u : ℕ)
    (le : ∀ i ∈ s, A i ≤ B i)
    (h : ∀ i ∈ s, P i*A i ≤ W i*A i + u*(B i-A i)) :
    (∑ i ∈ s, P i)*(∏ i ∈ s, A i) ≤
      (∑ i ∈ s, W i)*(∏ i ∈ s, A i) + u*((∏ i ∈ s, B i)-(∏ i ∈ s, A i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have i := ih (fun i hi => le i (mem_insert_of_mem hi))
      (fun i hi => h i (mem_insert_of_mem hi))
    have l := le a (mem_insert_self _ _)
    have t : (∏ i ∈ s, A i) ≤ ∏ i ∈ s, B i :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => le i (mem_insert_of_mem hi))
    rw [prod_insert ha,prod_insert ha,sum_insert ha,sum_insert ha]
    have b := h a (mem_insert_self _ _)
    have e : (B a-A a)*(∏ i ∈ s,A i)+A a*((∏ i ∈ s,B i)-(∏ i ∈ s,A i)) ≤
        B a*(∏ i ∈ s,B i)-A a*(∏ i ∈ s,A i) := by
      apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (B a-A a) t) _)
      rw [Nat.sub_mul,Nat.mul_sub]
      have m := Nat.mul_le_mul_right (∏ i ∈ s,B i) l
      have n := Nat.mul_le_mul_left (A a) t
      omega
    linarith only [Nat.mul_le_mul_left (A a) i,Nat.mul_le_mul_right (∏ i ∈ s,A i) b,
      Nat.mul_le_mul_left u e]

lemma tangent {a b d w h p u : ℕ}
    (m : a ≤ d*h*b) (bound : p^2*d ≤ 4*u*w) : p*a ≤ w*h*a + u*b := by
  by_cases z : p ≤ w*h
  · exact (Nat.mul_le_mul_right a z).trans (Nat.le_add_right _ _)
  let r := p-w*h
  have v : p = r+w*h := by unfold r; omega
  have sq : 4*(r*h)*w ≤ p^2 := by
    rw [v]
    linarith only [mean_two r (w*h)]
  have l : r*(d*h) ≤ u := by
    by_cases hw : w=0
    · have := Nat.eq_zero_of_le_zero (show p^2*d ≤ 0 by simpa [hw] using bound)
      have hp : p ≠ 0 := by omega
      have hd : d=0 := (Nat.mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hp)
      rw [hd];simp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*w by omega)
    linarith only [Nat.mul_le_mul_right d sq,bound]
  linarith only [Nat.mul_le_mul_left r m,Nat.mul_le_mul_right b l,
    congrArg (fun z => z*a) v]

/- Convert moment and geometric products into a lower bound for a weighted sum of exponents. -/

lemma full_term {p : ℕ} (e : ℕ) :
    moment p (e+1) ≤ (e+1)*geom p (e+1) := by
  unfold moment geom
  rw [mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm (e+1)]
  exact Nat.mul_le_mul_left _ (mem_range.mp hi)

lemma total_loss (s : Finset ℕ) (e v w : ℕ → ℕ) (u : ℕ)
    (hp : ∀ i ∈ s, 3 ≤ i)
    (pr : ∀ i ∈ s, (v i)^2*(i-1) ≤ 4*u*w i) :
    let a := (∏ i ∈ s, (i-1))*(∏ i ∈ s, moment i (e i+1))
    let z := (∏ i ∈ s, i)*(∏ i ∈ s, scale i (e i))
    (∑ i ∈ s, v i)*a ≤ (∑ i ∈ s, w i*(e i+1))*a+u*(z-a) := by
  let A (i : ℕ) := (i-1)*moment i (e i+1)
  let Z (i : ℕ) := i*scale i (e i)
  have f (i : ℕ) (hi : i ∈ s) : A i+geom i (e i+1)=Z i := (telescoping (hp i hi) _).2
  have t := product_loss s A Z v (fun i => w i*(e i+1)) u
    (fun i hi => (Nat.le_add_right _ _).trans_eq (f i hi))
    (fun i hi => by
      rw [← f i hi,Nat.add_sub_cancel_left]
      exact tangent (show A i ≤ (i-1)*(e i+1)*geom i (e i+1) by
        rw [mul_assoc (i-1)]
        exact Nat.mul_le_mul_left _ (full_term _)) (pr i hi))
  simp only [A,Z,prod_mul_distrib] at t
  exact t

lemma sum_limit {s : Finset ℕ} {e w : ℕ → ℕ} {L : ℕ}
    (we : ∀ i ∈ s, 2^w i ≤ i^100)
    (h : (∏ i ∈ s, i^e i) < 2^L) :
    (∑ i ∈ s, w i*(e i+1)) < 100*L+(∑ i ∈ s, w i) := by
  simp only [mul_add,mul_one,sum_add_distrib]
  apply Nat.add_lt_add_right
  have cmp : (∏ x ∈ s, (2:ℕ)^(w x*e x)) ≤ ∏ x ∈ s, (x^e x)^100 := by
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro x hx
    rw [pow_mul,←pow_mul x,mul_comm (e x),pow_mul]
    exact Nat.pow_le_pow_left (we x hx) _
  rw [prod_pow,Finset.prod_pow_eq_pow_sum] at cmp
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [mul_comm 100,pow_mul]
  exact cmp.trans_lt (Nat.pow_lt_pow_left h (by decide))

lemma must_gap {R F A T S b d W P C u : ℕ} (rs : 0 < R*S) (rf : 2*F < R)
    (sum : A+T=2*F*S) (loss : P*A ≤ W*A+u*(R*S-A))
    (small : b*d*T ≤ 5*(R*S)) (hb : b = d+5) (hd : 1 < d)
    (low : W < C) (high : C*(d-1)+u ≤ P*(d-1)) : R < b*(R-2*F) := by
  by_contra! h
  have le : A ≤ R*S := (Nat.le_add_right A _).trans (sum.trans_le (Nat.mul_le_mul_right _ rf.le))
  have sub : (R-2*F)*S+2*F*S=R*S := by rw [← add_mul,Nat.sub_add_cancel rf.le]
  have z : d*(R*S-A) ≤ R*S := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
    have g : b*((R-2*F)*S) ≤ R*S := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ h
    have a1 : R*S-A=(R-2*F)*S+T := by omega
    rw [a1]
    linarith only [Nat.mul_le_mul_left d g,small,congrArg (fun y => y*(R*S)) hb]
  have q : (d-1)*(R*S-A) ≤ A := by rw [Nat.sub_mul];omega
  have ap : 0 < A := by
    by_contra! h
    rw [show A=0 by omega,Nat.sub_zero] at z
    exact (Nat.not_lt.mpr z) (by simpa using Nat.mul_lt_mul_of_pos_right hd rs)
  have h1 := Nat.mul_lt_mul_of_pos_right low (show 0 < (d-1)*A by
    exact Nat.mul_pos (by omega) ap)
  linarith only [Nat.mul_le_mul_right A high,Nat.mul_le_mul_left u q,
    Nat.mul_le_mul_left (d-1) loss,h1]

/- The geometric product is small compared with the total deficit when the ratio is close to two. -/

lemma first_pair {R F x a c b d : ℕ} (rf : 2*F < R) (large : b*(R-2*F) ≤ R)
    (hx : x ≤ 7) (bd : d ≤ b)
    (h3 : R*(16-(3-1)) ≤ 16*(R-2*F)*3*(a+1))
    (h : R*(16-(x-1)) ≤ 16*(R-2*F)*x*(c+1)) :
    b*d ≤ 5*((a+1)*((c+1)*8)) := by
  have pos : 0 < R-2*F := by omega
  have l : b*14 ≤ 48*(a+1) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    norm_num only [Nat.reduceSub] at h3
    linarith only [Nat.mul_le_mul_right 14 large,h3]
  have r : d*10 ≤ 112*(c+1) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have m := (Nat.mul_le_mul_right (R-2*F) bd).trans large
    have n := Nat.mul_le_mul m (show 10 ≤ 16-(x-1) by omega)
    linarith only [n,h,Nat.mul_le_mul_right (16*(R-2*F)*(c+1)) hx]
  linarith only [Nat.mul_le_mul l r,Nat.zero_le ((a+1)*(c+1))]

lemma upper_tail {s : Finset ℕ} {e : ℕ → ℕ} {x r p q b d : ℕ}
    (hc : s.card = 5) (g : Good s e) (hx : x=5 ∨ x=7)
    (xr : x < r) (rp : r < p) (pq : p < q) (w : s = {3,x,r,p,q}) (db : d ≤ b)
    (rf : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
    (large : b*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) ≤ ∏ i ∈ s, i)
    (off : ∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)),
      (∏ i ∈ s, i)*(c-(p-1)) ≤ c*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1)))*p*(e p+1)) :
    b*d*((∏ i ∈ s, (i-1))*(∏ i ∈ s, geom i (e i+1))) ≤
      5*((∏ i ∈ s, i)*(∏ i ∈ s, scale i (e i))) := by
  have fixed (y : ℕ) (hy : y ∈ s) :
      16 ≤ ∏ i ∈ s.erase y, (e i+1) := by
    have t : ∀ i ∈ s.erase y, 2 ≤ e i+1 :=
      fun i hi => Nat.succ_le_succ (g i (mem_erase.mp hi).2).2.2
    have k := prod_le_prod (s:=s.erase y) (f:=fun _ => 2) (fun _ _ => Nat.zero_le _) t
    rw [prod_const,card_erase_of_mem hy,hc] at k
    exact k
  have m3 : 3 ∈ s := by rw [w];simp
  have mx : x ∈ s := by rw [w];simp
  have h := first_pair (x:=x) rf large (by omega) db (off 3 m3 _ (fixed 3 m3)) (off x mx _ (fixed x mx))
  have dn (y : ℕ) (hy : y ∈ s) (_ne : y ≠ 3) : 2 ≤ e y+1 := Nat.succ_le_succ (g y hy).2.2
  have bd : b*d ≤ 5*(∏ i ∈ s, (e i+1)) := by
    rw [split_five (by omega) xr rp pq w]
    refine h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)))
    exact Nat.mul_le_mul (dn r (by rw [w];simp) (by omega))
      (Nat.mul_le_mul (dn p (by rw [w];simp) (by omega)) (dn q (by rw [w];simp) (by omega)))
  have top : (∏ i ∈ s, (i-1)*geom i (e i+1)) ≤ ∏ i ∈ s, i*i^e i := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    have m := (size (g i hi).1 (g i hi).2.1).1
    exact (Nat.le_add_right _ _).trans_eq (telescoping m _).1
  simp only [prod_mul_distrib] at top
  refine (Nat.mul_le_mul bd top).trans_eq ?_
  simp only [scale,prod_mul_distrib]
  ring

/- A finite list of inequalities on small bases gives a test for how close the limiting ratio can be to two. -/

lemma joint_test {s : Finset ℕ} {e : ℕ → ℕ} {x r p q b d L u : ℕ}
    (hc : s.card = 5) (g : Good s e) (eq : Exact s e) (hx : x=5 ∨ x=7)
    (xr : x < r) (rp : r < p) (pq : p < q) (w : s = {3,x,r,p,q})
    (bd : b=d+5) (hd : 1 < d)
    (sz : (∏ i ∈ s, i^e i) < 2^L)
    (v : ℕ → ℕ) (wt : ℕ → ℕ)
    (pr : ∀ i ∈ s, v i^2*(i-1) ≤ 4*u*wt i)
    (we : ∀ i ∈ s, 2^wt i ≤ i^100)
    (hi : (100*L+(∑ i ∈ s, wt i))*(d-1)+u ≤ (∑ i ∈ s, v i)*(d-1)) :
    (∏ i ∈ s, i) < b*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  have hp (i : ℕ) (hi : i ∈ s) := (size (g i hi).1 (g i hi).2.1).1
  obtain ⟨rf,_,_,off,_,_⟩ := support_test (s:=s) (e:=e) hp
    (fun z hz => (g z hz).1) (fun z hz => (g z hz).2.2) hc.ge (by rw [w]; simp) eq
  have rs := Nat.mul_pos
    (show 0 < ∏ i ∈ s, i from prod_pos fun i hi => (g i hi).1.pos)
    (show 0 < ∏ i ∈ s, scale i (e i) from prod_pos fun i hi => scale_pos (hp i hi) _)
  have st : (∏ i ∈ s,(i-1))*(∏ i ∈ s,moment i (e i+1))+
      (∏ i ∈ s,(i-1))*(∏ i ∈ s,geom i (e i+1)) =
      2*(∏ i ∈ s,(i-1))*(∏ i ∈ s,scale i (e i)) := by
    unfold Exact at eq
    rw [← mul_add,eq]
    ring
  by_contra! h
  have low := sum_limit we sz
  have tail := upper_tail hc g hx xr rp pq w (by omega : d ≤ b) rf h off
  exact h.not_gt (must_gap rs rf st (total_loss s e v wt u hp pr) tail bd hd low hi)

lemma round_up (m a : ℕ) (ha : 0 < a) : m ≤ a*((m+a-1)/a) := by
  have h := Nat.mod_lt (m+a-1) ha
  have l := Nat.div_add_mod (m+a-1) a
  omega

lemma ready_test {s : Finset ℕ} {e : ℕ → ℕ} {x r p q b d L u A B C D : ℕ}
    (hc : s.card = 5) (g : Good s e) (eq : Exact s e) (hx : x=5 ∨ x=7)
    (xr : x < r) (rp : r < p) (pq : p < q) (w : s = {3,x,r,p,q})
    (bd : b=d+5) (hd : 1 < d) (hu : 0 < u)
    (sz : (∏ i ∈ s, i^e i) < 2^L)
    (ta : let i := (A^2*(3-1)+4*u-1)/(4*u)
          2^i ≤ 3^100 ∧ i ≤ 1000)
    (tb : let i := (B^2*(x-1)+4*u-1)/(4*u)
          2^i ≤ x^100 ∧ i ≤ 1000)
    (tc : let i := (C^2*(r-1)+4*u-1)/(4*u)
          2^i ≤ r^100 ∧ i ≤ 1000)
    (td : let i := (D^2*(p-1)+4*u-1)/(4*u)
          2^i ≤ p^100 ∧ i ≤ 1000)
    (hi : (100*L+4000)*(d-1)+u ≤ (A+B+C+D)*(d-1)) :
    (∏ i ∈ s, i) < b*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  let v (i : ℕ) := if i=3 then A else if i=x then B else if i=r then C else if i=p then D else 0
  let wt (i : ℕ) := (v i^2*(i-1)+4*u-1)/(4*u)
  have pr (i : ℕ) (_ : i ∈ s) : v i^2*(i-1) ≤ 4*u*wt i := round_up _ _ (by positivity)
  have h0 : 0 < 4*u := by positivity
  have v3 : v 3 = A := by simp [v]
  have vx : v x = B := by simp [v,show x≠3 by omega]
  have vr : v r = C := by simp [v,show r≠3 by omega,xr.ne']
  have vp : v p = D := by simp [v,show p≠3 by omega,show p≠x by omega,rp.ne']
  have vq : v q = 0 := by
    simp [v,show q≠3 by omega,show q≠x by omega,show q≠r by omega,pq.ne']
  have wq : wt q = 0 := by
    simp only [wt,vq,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,zero_add]
    exact Nat.div_eq_of_lt (by omega)
  have va : 2^wt 3 ≤ 3^100 ∧ wt 3 ≤ 1000 := by unfold wt; rw [v3];exact ta
  have vb : 2^wt x ≤ x^100 ∧ wt x ≤ 1000 := by unfold wt; rw [vx];exact tb
  have vc : 2^wt r ≤ r^100 ∧ wt r ≤ 1000 := by unfold wt; rw [vr];exact tc
  have vd : 2^wt p ≤ p^100 ∧ wt p ≤ 1000 := by unfold wt; rw [vp];exact td
  apply joint_test hc g eq hx xr rp pq w bd hd sz v wt pr
  · intro i h
    rw [w] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact va.1
    · exact vb.1
    · exact vc.1
    · exact vd.1
    rw [wq,pow_zero]
    exact Nat.one_le_pow _ _ (by omega)
  have aux (f : ℕ → ℕ) : (∑ i ∈ s, f i)=f 3+(f x+(f r+(f p+f q))) := by
    rw [w,sum_insert,sum_insert,sum_insert,sum_insert,sum_singleton] <;> simp <;> omega
  rw [aux,aux,v3,vx,vr,vp,vq,wq]
  simp only [add_zero,← add_assoc]
  apply le_trans _ hi
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

/- Small integer comparisons for the five ranges of the third and fourth primes. -/

set_option maxHeartbeats 1300000 in
lemma ratio_5_17 {s : Finset ℕ} {e : ℕ → ℕ} {r p q : ℕ}
    (hc : s.card = 5) (g : Good s e) (eq : Exact s e)
    (xr : 5 < r) (rp : r < p) (pq : p < q) (w : s = {3,5,r,p,q})
    (rr : r ≤ 17) (pp : p ≤ 503)
    (sz : (∏ i ∈ s, i^e i) < 2^7626) :
    (∏ i ∈ s, i) < 1500*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  have tc : ∀ z : Fin 18, 3 ≤ z.val →
      let i := (346079^2*(z.val-1)+4*1174227749-1)/(4*1174227749)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  have td : ∀ z : Fin 504, 3 ≤ z.val →
      let i := (91611^2*(z.val-1)+4*1174227749-1)/(4*1174227749)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  exact ready_test (d:=1495) (u:=1174227749) (x:=5)
    (A:=609143) (B:=521939) (C:=346079) (D:=91611)
    hc g eq (by decide) xr rp pq w (by decide) (by decide) (by decide) sz
    (by decide +kernel) (by decide +kernel) (tc ⟨r,Nat.lt_succ_of_le rr⟩ (by dsimp;omega)) (td ⟨p,Nat.lt_succ_of_le pp⟩ (by dsimp;omega))
    (by decide +kernel)

set_option maxHeartbeats 1300000 in
lemma ratio_5_23 {s : Finset ℕ} {e : ℕ → ℕ} {r p q : ℕ}
    (hc : s.card = 5) (g : Good s e) (eq : Exact s e)
    (xr : 5 < r) (rp : r < p) (pq : p < q) (w : s = {3,5,r,p,q})
    (rr : r ≤ 23) (pp : p ≤ 181)
    (sz : (∏ i ∈ s, i^e i) < 2^7626) :
    (∏ i ∈ s, i) < 1500*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  have tc : ∀ z : Fin 24, 3 ≤ z.val →
      let i := (313170^2*(z.val-1)+4*1193398892-1)/(4*1193398892)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  have td : ∀ z : Fin 182, 3 ≤ z.val →
      let i := (140937^2*(z.val-1)+4*1193398892-1)/(4*1193398892)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  exact ready_test (d:=1495) (u:=1193398892) (x:=5)
    (A:=614096) (B:=526182) (C:=313170) (D:=140937)
    hc g eq (by decide) xr rp pq w (by decide) (by decide) (by decide) sz
    (by decide +kernel) (by decide +kernel) (tc ⟨r,Nat.lt_succ_of_le rr⟩ (by dsimp;omega)) (td ⟨p,Nat.lt_succ_of_le pp⟩ (by dsimp;omega))
    (by decide +kernel)

set_option maxHeartbeats 1300000 in
lemma ratio_5_41 {s : Finset ℕ} {e : ℕ → ℕ} {r p q : ℕ}
    (hc : s.card = 5) (g : Good s e) (eq : Exact s e)
    (xr : 5 < r) (rp : r < p) (pq : p < q) (w : s = {3,5,r,p,q})
    (rr : r ≤ 41) (pp : p ≤ 61)
    (sz : (∏ i ∈ s, i^e i) < 2^7626) :
    (∏ i ∈ s, i) < 1500*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  have tc : ∀ z : Fin 42, 3 ≤ z.val →
      let i := (255179^2*(z.val-1)+4*1217136187-1)/(4*1217136187)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  have td : ∀ z : Fin 62, 3 ≤ z.val →
      let i := (219356^2*(z.val-1)+4*1217136187-1)/(4*1217136187)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  exact ready_test (d:=1495) (u:=1217136187) (x:=5)
    (A:=620173) (B:=531390) (C:=255179) (D:=219356)
    hc g eq (by decide) xr rp pq w (by decide) (by decide) (by decide) sz
    (by decide +kernel) (by decide +kernel) (tc ⟨r,Nat.lt_succ_of_le rr⟩ (by dsimp;omega)) (td ⟨p,Nat.lt_succ_of_le pp⟩ (by dsimp;omega))
    (by decide +kernel)

set_option maxHeartbeats 1300000 in
lemma ratio_7_13 {s : Finset ℕ} {e : ℕ → ℕ} {r p q : ℕ}
    (hc : s.card = 5) (g : Good s e) (eq : Exact s e)
    (xr : 7 < r) (rp : r < p) (pq : p < q) (w : s = {3,7,r,p,q})
    (rr : r ≤ 13) (pp : p ≤ 47)
    (sz : (∏ i ∈ s, i^e i) < 2^6975) :
    (∏ i ∈ s, i) < 1152*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  have tc : ∀ z : Fin 14, 3 ≤ z.val →
      let i := (315763^2*(z.val-1)+4*808429492-1)/(4*808429492)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  have td : ∀ z : Fin 48, 3 ≤ z.val →
      let i := (197523^2*(z.val-1)+4*808429492-1)/(4*808429492)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  exact ready_test (d:=1147) (u:=808429492) (x:=7)
    (A:=505434) (B:=388467) (C:=315763) (D:=197523)
    hc g eq (by decide) xr rp pq w (by decide) (by decide) (by decide) sz
    (by decide +kernel) (by decide +kernel) (tc ⟨r,Nat.lt_succ_of_le rr⟩ (by dsimp;omega)) (td ⟨p,Nat.lt_succ_of_le pp⟩ (by dsimp;omega))
    (by decide +kernel)

set_option maxHeartbeats 1300000 in
lemma ratio_7_19 {s : Finset ℕ} {e : ℕ → ℕ} {r p q : ℕ}
    (hc : s.card = 5) (g : Good s e) (eq : Exact s e)
    (xr : 7 < r) (rp : r < p) (pq : p < q) (w : s = {3,7,r,p,q})
    (rr : r ≤ 19) (pp : p ≤ 23)
    (sz : (∏ i ∈ s, i^e i) < 2^6975) :
    (∏ i ∈ s, i) < 1152*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  have tc : ∀ z : Fin 20, 3 ≤ z.val →
      let i := (280006^2*(z.val-1)+4*832111732-1)/(4*832111732)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  have td : ∀ z : Fin 24, 3 ≤ z.val →
      let i := (261504^2*(z.val-1)+4*832111732-1)/(4*832111732)
      2^i ≤ z.val^100 ∧ i ≤ 1000 := by decide +kernel
  exact ready_test (d:=1147) (u:=832111732) (x:=7)
    (A:=512783) (B:=394116) (C:=280006) (D:=261504)
    hc g eq (by decide) xr rp pq w (by decide) (by decide) (by decide) sz
    (by decide +kernel) (by decide +kernel) (tc ⟨r,Nat.lt_succ_of_le rr⟩ (by dsimp;omega)) (td ⟨p,Nat.lt_succ_of_le pp⟩ (by dsimp;omega))
    (by decide +kernel)

/- Uniform separation of the limiting Euler product from two. -/

lemma small_three {s : Finset ℕ} {r p q : ℕ} (hr : 7 ≤ r) (rp : r < p)
    (pq : p < q) (w : s = {3,5,r,p,q}) (rr : r ≤ 13) :
    (∏ i ∈ s, i) < 65*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
  have aux := split_five (by decide : 5 ≤ 5) (by omega) rp pq w
  rw [aux,aux]
  have x : (p-1)*(q-1) < p*q := by
    exact (Nat.mul_le_mul_left _ (Nat.sub_le q 1)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have m : (r-1)*((p-1)*(q-1)) < (r-1)*(p*q) :=
    Nat.mul_lt_mul_of_pos_left x (by omega)
  have z : 13*((r-1)*((p-1)*(q-1))) < 12*(r*(p*q)) := by
    linarith only [m,Nat.mul_le_mul_right (p*q) (show 13*(r-1) ≤ 12*r by omega)]
  norm_num only [Nat.reduceSub]
  omega

lemma separated {s : Finset ℕ} {e : ℕ → ℕ} {x r p q : ℕ}
    (hc : s.card = 5) (g : Good s e) (eq : Exact s e) (hx : x=5 ∨ x=7)
    (xr : x < r) (hr : 7 ≤ r) (rp : r < p) (pq : p < q)
    (w : s = {3,x,r,p,q}) (wide : 4*(x-1)*(r-1)*(p-1)*(q-1)<3*x*r*p*q)
    (s5 : 17 ≤ r → (∏ i ∈ s, i^e i) < 2^7626)
    (s7 : x=7 → (∏ i ∈ s, i^e i) < 2^6975) :
    let R := ∏ i ∈ s, i
    let F := ∏ i ∈ s, (i-1)
    R < 1500*(R-2*F) ∧ (x=7 → R < 1152*(R-2*F)) := by
  have r0 := (g r (by rw [w]; simp)).1
  have p0 := (g p (by rw [w]; simp)).1
  have q0 := (g q (by rw [w]; simp)).1
  have l := limits hx xr hr rp pq r0 p0 q0 wide
  rcases hx with rfl|rfl
  · refine ⟨?_,fun h => False.elim (by omega)⟩
    by_cases v : r ≤ 13
    · exact (small_three hr rp pq w v).trans_le (Nat.mul_le_mul_right _ (by decide))
    have h : 17 ≤ r := by omega
    have e : 16*(r-1)*(p-1)*(q-1)<15*r*p*q := wide
    have fp := floor_pair e (by omega) rp pq r0 p0 q0
    by_cases rr : r ≤ 17
    · exact ratio_5_17 hc g eq xr rp pq w rr (by omega) (s5 h)
    by_cases rt : r ≤ 23
    · exact ratio_5_23 hc g eq xr rp pq w rt (by omega) (s5 h)
    exact ratio_5_41 hc g eq xr rp pq w (by omega) (by omega) (s5 h)
  have e : 8*(r-1)*(p-1)*(q-1)<7*r*p*q := by
    norm_num only [Nat.reduceSub] at wide
    linarith only [wide]
  have m : (∏ i ∈ s, i) < 1152*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1))) := by
    by_cases h : r ≤ 13
    · exact ratio_7_13 hc g eq xr rp pq w h (by omega) (s7 rfl)
    have fp := finite_pairs e (by omega) rp pq r0 p0 q0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at fp
    exact ratio_7_19 hc g eq xr rp pq w (by omega) (by omega) (s7 rfl)
  exact ⟨m.trans_le (Nat.mul_le_mul_right _ (by decide)),fun _ => m⟩

/- A uniform gap in the totient inequality for odd solutions supported on five primes. -/

lemma support_separation {s : Finset ℕ} {e : ℕ → ℕ}
    (hc : s.card = 5) (g : Good s e) (eq : Exact s e) :
    let R := ∏ i ∈ s, i
    let F := ∏ i ∈ s, (i-1)
    R < 1500*(R-2*F) ∧ (5 ∉ s → R < 1152*(R-2*F)) := by
  have h3 := three hc (e:=e) (fun z hz => ⟨(g z hz).1,(g z hz).2.1,(g z hz).2.2⟩) eq
  have p := support_test (s:=s) (e:=e)
    (fun z hz => (size (g z hz).1 (g z hz).2.1).1)
    (fun z hz => (g z hz).1) (fun z hz => (g z hz).2.2) hc.ge h3 eq
  dsimp only at p
  obtain ⟨hf,bd,_,_,hp,off⟩ := p
  obtain ⟨x,r,p,q,hx,xr,hr,rp,hp',pq,hq,w,v⟩ :=
    ordered_support hc (fun z hz => ⟨(g z hz).1,(g z hz).2.1⟩) h3 (hp hc) hf
  have h : Away s e := fun z hz => (off z hz).1
  obtain ⟨_,_,a,b⟩ := estimates hc g h eq hx xr hr rp hp' pq hq w v bd
  obtain ⟨l,m⟩ := separated hc g eq hx xr hr rp pq w v a b
  refine ⟨l,fun hn => m ?_⟩
  rw [w] at hn
  simp only [mem_insert,mem_singleton] at hn
  omega

/- Sharpen the two lists of support pairs using the proven separation. -/

lemma smaller_triple {r p q x y z h k : ℕ}
    (ineq : h*(r-1)*(p-1)*(q-1)<k*r*p*q)
    (test : ¬ (h*(x-1)*(y-1)*(z-1)<k*x*y*z))
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (xr : x ≤ r) (yp : y ≤ p) (zq : z ≤ q) : False := by
  have v := Nat.mul_le_mul (Nat.mul_le_mul (ratio_step hx xr) (ratio_step hy yp)) (ratio_step hz zq)
  apply test
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r*p*q))
  have pos : 0 < x*y*z := by positivity
  linarith only [Nat.mul_lt_mul_of_pos_right ineq pos,Nat.mul_le_mul_left h v]

lemma ranked_five {r p q : ℕ}
    (h : 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q) (hr : 17 ≤ r)
    (rp : r < p) (pq : p < q) (p0 : p.Prime) (q0 : q.Prime) :
    p≤433 ∧ (19 ≤ r → p≤179) ∧ (23 ≤ r → p≤89) ∧
    (223 ≤ p → q≤11574) ∧ (19 ≤ r → 97 ≤ p → q≤1290) ∧
    (23 ≤ r → 53 ≤ p → q≤586) ∧ (29 ≤ r → 37 ≤ p → q≤368) ∧
    (31 ≤ r → q≤199) ∧ (37 ≤ r → q≤76) ∧ (41 ≤ r → q≤59) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! a
    have pb : 439 ≤ p := gap (a:=434) p0 a (by decide +kernel)
    have qb : 443 ≤ q := gap (a:=440) q0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) hr pb qb
  · intro l
    by_contra! a
    have pb : 181 ≤ p := gap (a:=180) p0 a (by decide +kernel)
    have qb : 191 ≤ q := gap (a:=182) q0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l pb qb
  · intro l
    by_contra! a
    have pb : 97 ≤ p := gap (a:=90) p0 a (by decide +kernel)
    have qb : 101 ≤ q := gap (a:=98) q0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l pb qb
  · intro v
    by_contra! z
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) hr v (show 11575 ≤ q by omega)
  · intro l v
    by_contra! z
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 1291 ≤ q by omega)
  · intro l v
    by_contra! z
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 587 ≤ q by omega)
  · intro l v
    by_contra! z
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 369 ≤ q by omega)
  · intro l
    by_contra! z
    have v : 37 ≤ p := gap (a:=32) p0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 200 ≤ q by omega)
  · intro l
    by_contra! z
    have v : 41 ≤ p := gap (a:=38) p0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 77 ≤ q by omega)
  · intro l
    by_contra! z
    have v : 43 ≤ p := gap (a:=42) p0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 60 ≤ q by omega)

lemma ranked_seven {r p q : ℕ}
    (h : 9216*(r-1)*(p-1)*(q-1)<8057*r*p*q) (hr : 11 ≤ r)
    (rp : r < p) (pq : p < q) (r0 : r.Prime) (p0 : p.Prime) (q0 : q.Prime) :
    r ≤ 17 ∧ (29 ≤ p → q ≤ 250) ∧ (13 ≤ r → 19 ≤ p → q ≤ 3450) ∧
    (13 ≤ r → 23 ≤ p → q ≤ 101) ∧ (17 ≤ r → q ≤ 51) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! a
    have rb : 19 ≤ r := gap (a:=18) r0 a (by decide +kernel)
    have pb : 23 ≤ p := gap (a:=20) p0 (by omega) (by decide +kernel)
    have qb : 29 ≤ q := gap (a:=24) q0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) rb pb qb
  · intro v
    by_contra! z
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) hr v (show 251 ≤ q by omega)
  · intro l v
    by_contra! z
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 3451 ≤ q by omega)
  · intro l v
    by_contra! z
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 102 ≤ q by omega)
  · intro l
    by_contra! z
    have v : 19 ≤ p := gap (a:=18) p0 (by omega) (by decide +kernel)
    exact smaller_triple h (by decide) (by decide) (by decide) (by decide) l v (show 52 ≤ q by omega)

/- The four configurations after imposing the sharp product inequalities. -/

lemma shape {s : Finset ℕ} {x r p q : ℕ}
    (hx : x=5 ∨ x=7) (xr : x < r) (hr : 7 ≤ r) (rp : r < p) (pq : p < q)
    (w : s = {3,x,r,p,q}) (r0 : r.Prime) (p0 : p.Prime) (q0 : q.Prime)
    (wide : 4*(x-1)*(r-1)*(p-1)*(q-1)<3*x*r*p*q)
    (sep : let R := ∏ i ∈ s, i
           let F := ∏ i ∈ s, (i-1)
           R < 1500*(R-2*F) ∧ (x=7 → R < 1152*(R-2*F))) :
    (x=7 ∧ 11 ≤ r ∧ p ≤ 47 ∧ 9216*(r-1)*(p-1)*(q-1)<8057*r*p*q ∧
    r ≤ 17 ∧ (29 ≤ p → q ≤ 250) ∧ (13 ≤ r → 19 ≤ p → q ≤ 3450) ∧
    (13 ≤ r → 23 ≤ p → q ≤ 101) ∧ (17 ≤ r → q ≤ 51)) ∨
    (x=5 ∧ r=7 ∧ 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q) ∨
    (x=5 ∧ (r=11 ∨ r=13) ∧ 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q) ∨
    (x=5 ∧ 17 ≤ r ∧ r≤41 ∧ (r-1)*(p-1)≤8032 ∧
    1600*(r-1)*(p-1)*(q-1)<1499*r*p*q ∧
    p≤433 ∧ (19 ≤ r → p≤179) ∧ (23 ≤ r → p≤89) ∧
    (223 ≤ p → q≤11574) ∧ (19 ≤ r → 97 ≤ p → q≤1290) ∧
    (23 ≤ r → 53 ≤ p → q≤586) ∧ (29 ≤ r → 37 ≤ p → q≤368) ∧
    (31 ≤ r → q≤199) ∧ (37 ≤ r → q≤76) ∧ (41 ≤ r → q≤59)) := by
  have aux := split_five (by omega : 5 ≤ x) xr rp pq w
  have u := limits hx xr hr rp pq r0 p0 q0 wide
  rcases hx with rfl|rfl
  · have t : 3000*(∏ i ∈ s, (i-1)) < 1499*(∏ i ∈ s, i) := by
      have := sep.1
      omega
    rw [aux,aux] at t
    norm_num only [Nat.reduceSub] at t
    have l : 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q := by linarith only [t]
    right
    by_cases h : r=7
    · exact Or.inl ⟨rfl,h,l⟩
    right
    by_cases h' : r=11 ∨ r=13
    · exact Or.inl ⟨rfl,h',l⟩
    have z : 17 ≤ r := by omega
    exact Or.inr ⟨rfl,z,by omega,by omega,l,ranked_five l z rp pq p0 q0⟩
  have t : 2304*(∏ i ∈ s,(i-1)) < 1151*(∏ i ∈ s,i) := by
    have := sep.2 rfl
    omega
  rw [aux,aux] at t
  norm_num only [Nat.reduceSub] at t
  have l : 9216*(r-1)*(p-1)*(q-1)<8057*r*p*q := by linarith only [t]
  have z : 11 ≤ r := by omega
  exact Or.inl ⟨rfl,z,by omega,l,ranked_seven l z rp pq r0 p0 q0⟩

/- A second use of three-factor intervals to bound the fourth prime. -/

structure Close (A B Z P v : ℕ) : Prop where
  z : 0 < Z
  v4 : 4 ≤ v
  avoid : v ≠ 6245
  lo : A*v+B < 2*Z*v
  hi : (2*P-4)*Z*v < P*(A*v+B)

lemma tail_one {p q i : ℕ} (p3 : 3 ≤ p) (pq : p ≤ q) :
    (p-1)*moment q (i+1) ≤ p*scale q i ∧
    (p-1)*geom q (i+1) ≤ p*q^i := by
  obtain ⟨g,m⟩ := telescoping (p3.trans pq) i
  have cmp (X Y : ℕ) (u : (q-1)*X ≤ q*Y) : (p-1)*X ≤ p*Y := by
    have e : (p-1)*q ≤ (q-1)*p := by
      rw [Nat.sub_mul,Nat.sub_mul,mul_comm q p]
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0<q-1 by omega)
    linarith only [Nat.mul_le_mul_right Y e,Nat.mul_le_mul_left (p-1) u]
  exact ⟨cmp _ _ ((Nat.le_add_right _ _).trans_eq m),cmp _ _ ((Nat.le_add_right _ _).trans_eq g)⟩

lemma tail_two {p q i f A B Z : ℕ} (hp : 3 ≤ p) (pq : p < q) (hi : 0 < i)
    (hf : 0 < f) (ap : 0 < A)
    (eq : A*moment p (i+1)*moment q (f+1) + B*geom p (i+1)*geom q (f+1) =
      2*(Z*scale p i*scale q f)) :
    let v := (i+1)*(f+1)
    A*v+B < 2*Z*v ∧ (p-1)^2*(2*Z*v) ≤ p^2*(A*v+B) := by
  intro v
  have qp := hp.trans pq.le
  obtain ⟨m,g,_⟩ := coarse hp hi
  obtain ⟨n,k,_⟩ := coarse qp hf
  have a := Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right m (scale_pos qp f)) ap
  have b := Nat.mul_le_mul_left (A*moment p (i+1)) n.le
  have c := Nat.mul_le_mul_left B (Nat.mul_le_mul g.le k.le)
  obtain ⟨w1,w2⟩ := tail_one (i:=i) hp le_rfl
  obtain ⟨u1,u2⟩ := tail_one (i:=f) hp pq.le
  have prod : 0 < p^i*q^f := by positivity
  unfold scale at eq a b w1 u1
  unfold v
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=p^i*q^f)
    linarith only [a,b,c,eq]
  · apply Nat.le_of_mul_le_mul_right _ prod
    linarith only [Nat.mul_le_mul_left A (Nat.mul_le_mul w1 u1),
      Nat.mul_le_mul_left B (Nat.mul_le_mul w2 u2),congrArg (fun y => (p-1)^2*y) eq]

/- Consequences of the two remaining powers when both bases are large. -/

lemma middle_gap {P p E T : ℕ} (p3 : 3 ≤ P) (pp : P ≤ p)
    (lo : E < T) (hi : (p-1)^2*T ≤ p^2*E) : P*T < P*E+2*T := by
  have sq : (p-1)^2 + 2*p = p^2+1 := by
    obtain ⟨x,rfl⟩ : ∃ x, p=x+1 := ⟨p-1,by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have u : p*T < p*E+2*T := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    linarith only [hi,congrArg (fun y => y*T) sq,Nat.zero_le E,lo]
  linarith only [u,Nat.mul_le_mul_left (p-P) lo.le,
    congrArg (fun y => y*T) (Nat.sub_add_cancel pp),
    congrArg (fun y => y*E) (Nat.sub_add_cancel pp)]

lemma avoid6245 {i f : ℕ} (hi : i < 1000) (hf : f < 1000) : (i+1)*(f+1) ≠ 6245 := by
  intro eq
  have p : Nat.Prime 1249 := by norm_num
  have m : 1249 ∣ (i+1)*(f+1) := by rw [eq];decide
  rcases p.dvd_mul.mp m with a|a
  · have := Nat.le_of_dvd (Nat.succ_pos i) a
    omega
  have := Nat.le_of_dvd (Nat.succ_pos f) a
  omega

lemma close_tail {p q i f A B Z P : ℕ} (P3 : 3 ≤ P) (hp : P ≤ p) (pq : p < q)
    (hi : 0 < i) (hf : 0 < f) (si : i < 1000) (sf : f < 1000)
    (ap : 0 < A) (zp : 0 < Z)
    (eq : A*moment p (i+1)*moment q (f+1) + B*geom p (i+1)*geom q (f+1) =
      2*(Z*scale p i*scale q f)) : Close A B Z P ((i+1)*(f+1)) := by
  obtain ⟨lo,hi'⟩ := tail_two (P3.trans hp) pq hi hf ap eq
  have h := middle_gap P3 hp lo hi'
  refine ⟨zp,Nat.mul_le_mul (by omega : 2 ≤ i+1) (by omega : 2 ≤ f+1),
    avoid6245 si sf,lo,?_⟩
  have t := Nat.sub_add_cancel (by omega : 4 ≤ 2*P)
  linarith only [h,congrArg (fun y => y*Z*((i+1)*(f+1))) t]

/- Finer lower endpoints for a strict division near an integer. -/

def finer (x i : ℕ) := x^(min i 196)
def fineD (x i : ℕ) := (x-1)^2*(i+1)*finer x i
def fineA (x i : ℕ) := coeff x i*finer x i+(if i ≤ 196 then 1 else 0)
def fineB (x i : ℕ) := (x*finer x i-1)*(x-1)

structure Below (A B Z L K S : ℕ) : Prop where
  s : 0 < S
  a : L*Z ≤ A*S
  b : K*Z ≤ B*S

lemma Below.mul {a b z l k s A B Z L K S : ℕ}
    (x : Below a b z l k s) (y : Below A B Z L K S) :
    Below (a*A) (b*B) (z*Z) (l*L) (k*K) (s*S) :=
  ⟨Nat.mul_pos x.s y.s,join_ineq x.a y.a,join_ineq x.b y.b⟩

lemma fine_one {x : ℕ} (hx : 3 ≤ x) (i : ℕ) :
    Below (W x i) (G x i) (scale x i) (fineA x i) (fineB x i) (fineD x i) := by
  let r := x^(i-min i 196)
  have rp : 1 ≤ r := Nat.pow_pos (by omega)
  have tr : finer x i*r = x^i := by
    unfold r finer
    rw [← pow_add,Nat.add_sub_of_le (min_le_left _ _)]
  have er : (if i≤196 then 1 else 0)*r ≤ 1 := by
    unfold r
    split
    · rename_i h
      simp [min_eq_left h]
    · simp
  have dz : fineD x i*r = (x-1)^2*scale x i := by
    unfold fineD scale
    rw [mul_assoc _ (finer x i),tr,mul_assoc]
  have cancel (A B : ℕ) (u : A*r ≤ (x-1)^2*B) :
      A*scale x i ≤ B*fineD x i := by
    apply Nat.le_of_mul_le_mul_right _ rp
    linarith only [Nat.mul_le_mul_right (scale x i) u,congrArg (fun y => B*y) dz]
  refine ⟨?_,cancel _ _ ?_,cancel _ _ ?_⟩
  · have d : 0 < x-1 := by omega
    unfold fineD finer
    positivity
  · unfold W fineA
    rw [moment_formula hx,add_mul,mul_assoc,tr]
    exact Nat.add_le_add_left er _
  · have h := (telescoping hx i).1
    have g : (x*finer x i-1)*r ≤ (x-1)*geom x (i+1) := by
      rw [Nat.sub_mul,mul_assoc,tr,one_mul]
      omega
    unfold fineB G
    linarith only [Nat.mul_le_mul_left (x-1) g]

lemma fine_three {r : ℕ} (hr : 3 ≤ r) (i j k : ℕ) :
    Below (triple W r i j k) (triple G r i j k) (triple scale r i j k)
      (triple fineA r i j k) (triple fineB r i j k) (triple fineD r i j k) :=
  ((fine_one (by decide : 3 ≤ 3) i).mul (fine_one (by decide : 3 ≤ 5) j)).mul (fine_one hr k)

/- Two-prime estimates transferred to the three-factor interval endpoints. -/

def amount (L K S : ℕ) :=
  let v := max 4 (K/(2*S-L)+1)
  if v=6245 then v+1 else v

lemma lower_count {A B Z P v L K S : ℕ} (a : Close A B Z P v)
    (w : Below A B Z L K S) : 0 < amount L K S ∧ amount L K S ≤ v := by
  have cmp : L*v+K < 2*S*v := by
    apply Nat.lt_of_mul_lt_mul_right (a:=Z)
    linarith only [Nat.mul_le_mul_right v w.a,w.b,Nat.mul_lt_mul_of_pos_right a.lo w.s]
  have lt : L < 2*S :=
    Nat.lt_of_mul_lt_mul_right (a:=v) (by linarith only [cmp,Nat.zero_le K])
  have div : K/(2*S-L) < v := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    linarith only [cmp,congrArg (fun y => v*y) (Nat.sub_add_cancel lt.le)]
  have l := a.v4
  have m := a.avoid
  unfold amount
  dsimp only
  split <;> omega

lemma compare_v {A B Z P v L H G S T m : ℕ} (a : Close A B Z P v)
    (c : Cover A B Z L H G S T) (mp : 0 < m) (mv : m ≤ v) :
    (2*P-4)*S*T*m < P*(H*S*m+G*T) := by
  have b : (2*P-4)*Z*m < P*(A*m+B) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=v)
    linarith only [Nat.mul_lt_mul_of_pos_right a.hi mp,Nat.mul_le_mul_right (P*B) mv]
  apply Nat.lt_of_mul_lt_mul_right (a:=Z)
  linarith only [Nat.mul_lt_mul_of_pos_right b (Nat.mul_pos c.s c.t),
    Nat.mul_le_mul_right (P*S*m) c.high,Nat.mul_le_mul_right (P*T) c.geom]

lemma terminal_v {A B Z P v L H G S m : ℕ} (a : Close A B Z P v)
    (c : Cover A B Z L H G S S) (mp : 0 < m) (mv : m ≤ v) :
    (2*P-4)*S*m < P*(H*m+G) := by
  apply Nat.lt_of_mul_lt_mul_right (a:=S)
  linarith only [compare_v a c mp mv]

lemma below_two {A B Z P v L H G S T : ℕ} (a : Close A B Z P v)
    (c : Cover A B Z L H G S T) : L < 2*S := by
  have lt : A < 2*Z := Nat.lt_of_mul_lt_mul_right (a:=v)
    ((Nat.le_add_right _ _).trans_lt a.lo)
  apply Nat.lt_of_mul_lt_mul_right (a:=Z)
  linarith only [c.low,Nat.mul_lt_mul_of_pos_right lt c.s]

/- Certified intervals for the large fourth-prime obstruction. -/

def Large (P r i j k v : ℕ) :=
  Close (triple W r i j k) (triple G r i j k) (triple scale r i j k) P v

def outTail (P r a b c x y z : ℕ) :=
  let S := triple den r a b c
  let T := triple den r x y z
  decide (2*S ≤ triple bot r a b c) ||
  decide (P*(triple top r x y z*S*4+triple gtop r a b c*T) ≤ (2*P-4)*S*T*4)

def leafTail (P r i j k : ℕ) :=
  let m := amount (triple fineA r i j k) (triple fineB r i j k) (triple fineD r i j k)
  decide (P*(triple top r i j k*m+triple gtop r i j k) ≤ (2*P-4)*triple den r i j k*m)

lemma singleton_tail {P r i j k v : ℕ} (hr : 3 ≤ r) (band : Large P r i j k v)
    (u : Inside i i i) (w : Inside j j j) (t : Inside k k k)
    (h : leafTail P r i j k = true) : False := by
  obtain ⟨mp,mv⟩ := lower_count band (fine_three hr i j k)
  exact (terminal_v band (cover3 hr u w t) mp mv).not_ge (of_decide_eq_true h)

def tailBoxes (P r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | n+1, a,b,c,x,y,z =>
    if outTail P r a b c x y z then true else
    if a=x ∧ b=y ∧ c=z then leafTail P r a b c else
    if pivot r a b c x y z=0 then
      tailBoxes P r n a b c (mid a x) y z && tailBoxes P r n (mid a x+1) b c x y z
    else if pivot r a b c x y z=1 then
      tailBoxes P r n a b c x (mid b y) z && tailBoxes P r n a (mid b y+1) c x y z
    else
      tailBoxes P r n a b c x y (mid c z) && tailBoxes P r n a b (mid c z+1) x y z

set_option maxHeartbeats 920000 in
lemma tail_box_no {P r n a b c x y z i j k v : ℕ} (hr : 3 ≤ r)
    (band : Large P r i j k v)
    (u : Inside a i x) (w : Inside b j y) (t : Inside c k z)
    (pass : tailBoxes P r n a b c x y z = true) : False := by
  induction n generalizing a b c x y z with
  | zero => contradiction
  | succ n ih =>
    rw [tailBoxes] at pass
    split at pass
    · rename_i h
      have hl := below_two band (cover3 hr u w t)
      have hu := compare_v band (cover3 hr u w t) (by decide : 0 < 4) (Close.v4 band)
      simp only [outTail,decide_eq_false hl.not_ge,decide_eq_false hu.not_ge,
        Bool.false_or] at h
      contradiction
    split at pass
    · rename_i h
      obtain ⟨rfl,rfl,rfl⟩ := h
      obtain rfl := u.one
      obtain rfl := w.one
      obtain rfl := t.one
      exact singleton_tail hr band u w t pass
    split at pass
    · rw [Bool.and_eq_true] at pass
      rcases u.cut (mid a x) with l|h
      · exact ih l w t pass.1
      · exact ih h w t pass.2
    split at pass
    · rw [Bool.and_eq_true] at pass
      rcases w.cut (mid b y) with l|h
      · exact ih u l t pass.1
      · exact ih u h t pass.2
    rw [Bool.and_eq_true] at pass
    rcases t.cut (mid c z) with l|h
    · exact ih u w l pass.1
    · exact ih u w h pass.2

/- A compositional certificate for the interval tree. -/

def pLimit (r : ℕ) := if r=7 then 2^41 else if r=11 then 2^48 else 2^49

def TailClear (r a b c x y z : ℕ) :=
  ∀ {i j k v : ℕ}, Large (pLimit r) r i j k v →
    Inside a i x → Inside b j y → Inside c k z → False

lemma tCertified {r a b c x y z : ℕ} (hr : 3 ≤ r)
    (test : tailBoxes (pLimit r) r 62 a b c x y z = true) : TailClear r a b c x y z := by
  intro i j k v m u w t
  exact tail_box_no hr m u w t test

lemma tMergeA {r a b c x y z s : ℕ}
    (l : TailClear r a b c s y z) (u : TailClear r (s+1) b c x y z) :
    TailClear r a b c x y z := by
  intro i j k v m h g f
  rcases h.cut s with d|d
  · exact l m d g f
  · exact u m d g f

lemma tMergeB {r a b c x y z s : ℕ}
    (l : TailClear r a b c x s z) (u : TailClear r a (s+1) c x y z) :
    TailClear r a b c x y z := by
  intro i j k v m h g f
  rcases g.cut s with d|d
  · exact l m h d f
  · exact u m h d f

lemma tMergeC {r a b c x y z s : ℕ}
    (l : TailClear r a b c x y s) (u : TailClear r a b (s+1) x y z) :
    TailClear r a b c x y z := by
  intro i j k v m h g f
  rcases f.cut s with d|d
  · exact l m h g d
  · exact u m h g d

/- Turn the size bound into finite exponent intervals and apply the two-prime test. -/

lemma exponent_of {x e L : ℕ} (h : 2^L ≤ x) (t : x^e < 2^19530) : L*e < 19530 := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  exact (Nat.pow_le_pow_left h _).trans_lt t

lemma factors {A B C D E L : ℕ} (a : 0 < A) (b : 0 < B) (c : 0 < C) (d : 0 < D)
    (e : 0 < E) (h : A*B*C*D*E < L) :
    A < L ∧ B < L ∧ C < L ∧ D < L ∧ E < L := by
  have ab := Nat.mul_pos a b
  have abc := Nat.mul_pos ab c
  have abcd := Nat.mul_pos abc d
  have h4 := (Nat.le_mul_of_pos_right _ e).trans_lt h
  have h3 := (Nat.le_mul_of_pos_right _ d).trans_lt h4
  have h2 := (Nat.le_mul_of_pos_right _ c).trans_lt h3
  exact ⟨(Nat.le_mul_of_pos_right _ b).trans_lt h2,
    (Nat.le_mul_of_pos_left _ a).trans_lt h2,(Nat.le_mul_of_pos_left _ ab).trans_lt h3,
    (Nat.le_mul_of_pos_left _ abc).trans_lt h4,(Nat.le_mul_of_pos_left _ abcd).trans_lt h⟩

lemma fourth_limit {r p q a b j i f : ℕ}
    (pass : TailClear r 1 1 1 19530 9765 9765) (hr : 5 < r) (rp : r < p) (pq : p < q)
    (ha : 0 < a) (hb : 0 < b) (hj : 0 < j) (hi : 0 < i) (hf : 0 < f)
    (h : 3^a*5^b*r^j*p^i*q^f < 2^19530)
    (eq : triple W r a b j*moment p (i+1)*moment q (f+1) +
      triple G r a b j*geom p (i+1)*geom q (f+1) =
      2*(triple scale r a b j*scale p i*scale q f)) :
    p < pLimit r := by
  by_contra! hbig
  have ll : 2^20 ≤ pLimit r := by unfold pLimit;split <;> first | decide | split <;> decide
  obtain ⟨a1,b1,j1,i1,f1⟩ := factors
    (Nat.pow_pos (by decide : 0 < 3)) (Nat.pow_pos (by decide : 0 < 5))
    (Nat.pow_pos (by omega : 0 < r)) (Nat.pow_pos (by omega : 0 < p))
    (Nat.pow_pos (by omega : 0 < q)) h
  have aa := exponent_of (by decide : 2^1 ≤ 3) a1
  have bb := exponent_of (by decide : 2^2 ≤ 5) b1
  have jj := exponent_of (by omega : 2^2 ≤ r) j1
  have ii := exponent_of (ll.trans hbig) i1
  have ff := exponent_of ((ll.trans hbig).trans pq.le) f1
  have one (x e : ℕ) (u : 3 ≤ x) (v : 0 < e) : 0 < W x e ∧ 0 < scale x e :=
    ⟨(scale_pos u e).trans (coarse u v).1,scale_pos u e⟩
  have s := one 3 a (by decide) ha
  have t := one 5 b (by decide) hb
  have u := one r j (by omega) hj
  have m := close_tail ((by decide : 3 ≤ 2^20).trans ll) hbig pq hi hf (by omega) (by omega)
    (Nat.mul_pos (Nat.mul_pos s.1 t.1) u.1) (Nat.mul_pos (Nat.mul_pos s.2 t.2) u.2) eq
  apply pass (i:=a) (j:=b) (k:=j) m <;> unfold Inside <;> omega

/- Certified exponent intervals for third prime 7. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear7_1 : TailClear 7 1 1 1 19530 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

/- Union of the intervals for third prime 7. -/

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 9000 in
lemma tClear7 : TailClear 7 1 1 1 19530 9765 9765 :=
  tClear7_1

/- Certified exponent intervals for third prime 11. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_1 : TailClear 11 1 1 1 2 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_2 : TailClear 11 3 1 1 19530 2 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_3 : TailClear 11 3 3 1 6 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_4 : TailClear 11 7 3 1 19530 6 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_5 : TailClear 11 7 7 1 14 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_6 : TailClear 11 15 7 1 19530 9765 2 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_7 : TailClear 11 15 7 3 19530 14 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_8 : TailClear 11 15 15 3 30 9765 6 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_9 : TailClear 11 15 15 7 30 30 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_10 : TailClear 11 15 31 7 20 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_11 : TailClear 11 21 31 7 30 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_12 : TailClear 11 31 15 3 19530 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

/- Union of the intervals for third prime 11. -/

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 9000 in
lemma tClear11 : TailClear 11 1 1 1 19530 9765 9765 :=
  (tMergeA (s:=2) tClear11_1 (tMergeB (s:=2) tClear11_2 (tMergeA (s:=6) tClear11_3 (tMergeB (s:=6) tClear11_4 (tMergeA (s:=14) tClear11_5 (tMergeC (s:=2) tClear11_6 (tMergeB (s:=14) tClear11_7 (tMergeA (s:=30) (tMergeC (s:=6) tClear11_8 (tMergeB (s:=30) tClear11_9 (tMergeA (s:=20) tClear11_10 tClear11_11))) tClear11_12))))))))

/- Certified exponent intervals for third prime 13. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_1 : TailClear 13 1 1 1 2 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_2 : TailClear 13 3 1 1 19530 2 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_3 : TailClear 13 3 3 1 6 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_4 : TailClear 13 7 3 1 19530 6 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_5 : TailClear 13 7 7 1 14 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_6 : TailClear 13 15 7 1 19530 9765 2 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_7 : TailClear 13 15 7 3 19530 14 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_8 : TailClear 13 15 15 3 30 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_9 : TailClear 13 31 15 3 19530 9765 6 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_10 : TailClear 13 31 15 7 62 30 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_11 : TailClear 13 63 15 7 19530 30 14 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_12 : TailClear 13 63 15 15 126 30 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_13 : TailClear 13 127 15 15 19530 20 30 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_14 : TailClear 13 127 15 31 253 20 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_15 : TailClear 13 254 15 31 19530 17 62 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_16 : TailClear 13 254 15 63 502 17 9765 :=
  tCertified (by decide) (by decide +kernel)

/- Certified exponent intervals for third prime 13. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_17 : TailClear 13 503 15 63 19530 17 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_18 : TailClear 13 254 18 31 19530 20 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_19 : TailClear 13 127 21 15 19530 30 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_20 : TailClear 13 31 31 7 62 9765 14 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_21 : TailClear 13 31 31 15 62 62 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_22 : TailClear 13 31 63 15 41 9765 30 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_23 : TailClear 13 31 63 31 41 126 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_24 : TailClear 13 31 127 31 35 9765 62 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_25 : TailClear 13 31 127 63 35 251 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_26 : TailClear 13 31 252 63 32 9765 126 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_27 : TailClear 13 31 252 127 32 492 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_28 : TailClear 13 31 493 127 32 9765 251 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_29 : TailClear 13 31 493 252 32 939 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_30 : TailClear 13 31 940 252 31 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

/- Certified exponent intervals for third prime 13. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_31 : TailClear 13 32 940 252 32 9765 492 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_32 : TailClear 13 32 940 493 32 1715 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_33 : TailClear 13 32 1716 493 32 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_34 : TailClear 13 33 252 63 35 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_35 : TailClear 13 36 127 31 41 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

/- Certified exponent intervals for third prime 13. -/

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_36 : TailClear 13 42 63 15 62 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_37 : TailClear 13 63 31 7 19530 9765 14 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_38 : TailClear 13 63 31 15 19530 9765 9765 :=
  tCertified (by decide) (by decide +kernel)

/- Union of the intervals for third prime 13. -/

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 9000 in
lemma tClear13 : TailClear 13 1 1 1 19530 9765 9765 :=
  (tMergeA (s:=2) tClear13_1 (tMergeB (s:=2) tClear13_2 (tMergeA (s:=6) tClear13_3 (tMergeB (s:=6) tClear13_4 (tMergeA (s:=14) tClear13_5 (tMergeC (s:=2) tClear13_6 (tMergeB (s:=14) tClear13_7 (tMergeA (s:=30) tClear13_8 (tMergeC (s:=6) tClear13_9 (tMergeB (s:=30) (tMergeA (s:=62) tClear13_10 (tMergeC (s:=14) tClear13_11 (tMergeA (s:=126) tClear13_12 (tMergeB (s:=20) (tMergeC (s:=30) tClear13_13 (tMergeA (s:=253) tClear13_14 (tMergeB (s:=17) (tMergeC (s:=62) tClear13_15 (tMergeA (s:=502) tClear13_16 tClear13_17)) tClear13_18))) tClear13_19)))) (tMergeA (s:=62) (tMergeC (s:=14) tClear13_20 (tMergeB (s:=62) tClear13_21 (tMergeA (s:=41) (tMergeC (s:=30) tClear13_22 (tMergeB (s:=126) tClear13_23 (tMergeA (s:=35) (tMergeC (s:=62) tClear13_24 (tMergeB (s:=251) tClear13_25 (tMergeA (s:=32) (tMergeC (s:=126) tClear13_26 (tMergeB (s:=492) tClear13_27 (tMergeC (s:=251) tClear13_28 (tMergeB (s:=939) tClear13_29 (tMergeA (s:=31) tClear13_30 (tMergeC (s:=492) tClear13_31 (tMergeB (s:=1715) tClear13_32 tClear13_33))))))) tClear13_34))) tClear13_35))) tClear13_36))) (tMergeC (s:=14) tClear13_37 tClear13_38))))))))))))

/- Cap the last prime using the completed powers below it. -/

lemma outside_four {x y z u p g k : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u)
    (hp : 3 ≤ p) (hg : 1 ≤ g) (hk : 0 < k)
    (bound : ∀ t : ℕ, (t ≤ x ∨ t ≤ y ∨ t ≤ z ∨ t ≤ u ∨ t ≤ p^g) →
      t ≤ k * ((if x < t then x else 1)*(if y < t then y else 1)*
        (if z < t then z else 1)*(if u < t then u else 1)*
        (if p^g < t then p^g else 1)*(if p < t then p^2 else 1))) :
    p ≤ k^16 := by
  let v : ℕ → ℕ
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => u
    | _ => u
  let s := (range 4).filter (fun j => v j < p)
  have ss : s ⊆ range 4 := filter_subset _ _
  have ps (i : ℕ) (hi : i ∈ s) : 0 < v i := by
    have le := mem_range.mp (ss hi)
    interval_cases i <;> simp only [v] <;> assumption
  have lp : p ≤ p^g := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0<p by omega) hg
  have part (t : ℕ) (ht : t ≤ p) :
      t ≤ k * ∏ j ∈ s.filter (fun j => v j < t), v j ^ (1:ℕ) := by
    have e : s.filter (fun j => v j < t) = (range 4).filter (fun j => v j < t) := by
      ext l
      simp only [s,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans_le ht⟩,h.2⟩⟩
    rw [e,prod_filter]
    simpa [prod_range_succ,v,not_lt.mpr ht,not_lt.mpr (ht.trans lp)] using
      bound t (Or.inr (Or.inr (Or.inr (Or.inr (ht.trans lp)))))
  have f : ∀ i ∈ s, v i ≤ k * ∏ j ∈ s.filter (fun j => v j < v i), v j ^ (1:ℕ) :=
    fun i hi => part _ (mem_filter.mp hi).2.le
  have t := sorted_bound s v (fun _ => 1) k ps f
  have all : s.filter (fun j => v j < p) = s := by
    exact filter_true_of_mem (fun j hj => (mem_filter.mp hj).2)
  have w := part p le_rfl
  rw [all] at w
  refine (w.trans t).trans (Nat.pow_le_pow_right hk ?_)
  rw [prod_const]
  have c := card_le_card ss
  rw [card_range] at c
  exact Nat.pow_le_pow_right (by decide : 0 < 2) c

lemma largest_bound {x r p q a b j i f : ℕ} (hx : 5 ≤ x) (xr : x < r) (rp : r < p) (pq : p < q)
    (hf : 1 ≤ f) (h : (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D x b t*(D r j t*(D p i t*D q f t)))))) :
    q ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(2*(x-1)*(r-1)*(p-1))^2))^16 := by
  have x1 : 0 < x-1 := by omega
  have r1 : 0 < r-1 := by omega
  have p1 : 0 < p-1 := by omega
  have hr0 : 0 < r := by omega
  have hp0 : 0 < p := by omega
  apply outside_four (x:=3^a) (y:=x^b) (z:=r^j) (u:=p^i) (by positivity) (by positivity) (by positivity) (by positivity)
    (by omega) hf (by positivity)
  intro t le
  have lim := Nat.mul_le_mul_left 15
    (Nat.mul_le_mul (smaller (e:=a) (t:=t) (by decide : 3 ≤ 3))
      (Nat.mul_le_mul (smaller (e:=b) (t:=t) (by omega : 3 ≤ x))
        (Nat.mul_le_mul (smaller (e:=j) (t:=t) (show 3 ≤ r by omega))
          (Nat.mul_le_mul (smaller (e:=i) (t:=t) (show 3 ≤ p by omega))
            (upper_denom (by omega : 3 ≤ q) f t)))))
  norm_num only [Nat.reduceSub] at lim
  exact (h t le).trans (lim.trans_eq (by ring))

/- Bounds for both final primes and for the integer, in the five ordered ranges. -/

lemma all_tail {r : ℕ} (h : r=7 ∨ r=11 ∨ r=13) :
    TailClear r 1 1 1 19530 9765 9765 := by
  rcases h with rfl|rfl|rfl
  · exact tClear7
  · exact tClear11
  exact tClear13

def bitCap (x r : ℕ) :=
  if x=7 then 75 else if r=7 then 148 else if r=11 then 164 else if r=13 then 167 else 82

set_option maxHeartbeats 1300000 in
lemma sharp {x r p q a b j i f : ℕ} (hx : 5 ≤ x) (xr : x < r) (rp : r < p) (pq : p < q)
    (hr : 7 ≤ r) (hp : 11 ≤ p) (hq : 13 ≤ q) (hi : 1 ≤ i) (hf : 1 ≤ f)
    (pair : (x=5 ∧ (r=7 ∨ r=11 ∨ r=13)) ∨
      (x=5 ∧ 17 ≤ r ∧ r ≤ 41 ∧ (r-1)*(p-1)≤8032 ∧ p≤503) ∨
      (x=7 ∧ 11 ≤ r ∧ r ≤ 19 ∧ p ≤ 47 ∧ (r-1)*(p-1)≤460))
    (t : (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ x^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D x b t*(D r j t*(D p i t*D q f t))))))
    (bnd : 3^a*x^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(2*(x-1)*(r-1)*(p-1))^2)*(q-1)^2)^31)
    (ha : 0 < a) (hb : 0 < b) (hj : 0 < j)
    (eq : (W 3 a*W x b*W r j)*moment p (i+1)*moment q (f+1) +
      (G 3 a*G x b*G r j)*geom p (i+1)*geom q (f+1) =
      2*((scale 3 a*scale x b*scale r j)*scale p i*scale q f)) :
    p < pLimit r ∧ q < 2^(bitCap x r*16) ∧ 3^a*x^b*r^j*p^i*q^f < 2^(bitCap x r*93) := by
  have n := pressure (by omega : 0 < q) (weighted_bound hx xr rp pq hf t) bnd
  have step {c k : ℕ} (hc : 2*(x-1)*((r-1)*(p-1)) ≤ c) (hk : 10 ≤ k)
      (test : (15*c^2)*(2*93*(k+1)+29)^5 < 2^k*12152280) :
      q < 2^(k*16) ∧ 3^a*x^b*r^j*p^i*q^f < 2^(k*93) := by
    rw [← mul_assoc] at hc
    have le := Nat.mul_le_mul_left (15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1)))
      (Nat.pow_le_pow_left hc 2)
    obtain ⟨small,height⟩ := cap hx hr hp hq (by decide : 0 < 93) hk test
      (n.trans (Nat.pow_le_pow_left le _))
    refine ⟨?_,height⟩
    rw [pow_mul]
    exact (largest_bound hx xr rp pq hf t).trans_lt
      (Nat.pow_lt_pow_left (le.trans_lt small) (by decide))
  have top := (uniform hx xr rp pq hr hp hq hi hf pair t bnd).1
  rcases pair with h|h|h
  · obtain ⟨rfl,z⟩ := h
    have pl := fourth_limit (all_tail z) xr rp pq ha hb hj hi hf top eq
    refine ⟨pl,?_⟩
    have c : 2*(5-1) = (8:ℕ) := by decide
    rw [c] at step
    rcases z with rfl|rfl|rfl
    · norm_num [pLimit] at pl
      exact step (k:=148) (c:=48*2^41) (by omega) (by decide) (by decide +kernel)
    · norm_num [pLimit] at pl
      exact step (k:=164) (c:=80*2^48) (by omega) (by decide) (by decide +kernel)
    norm_num [pLimit] at pl
    exact step (k:=167) (c:=96*2^49) (by omega) (by decide) (by decide +kernel)
  · obtain ⟨rfl,r17,_,pc,ph⟩ := h
    have c : 2*(5-1) = (8:ℕ) := by decide
    rw [c] at step
    simp only [pLimit,bitCap,if_neg (show r≠7 by omega),if_neg (show r≠11 by omega),
      if_neg (show r≠13 by omega),if_neg (show (5:ℕ)≠7 by decide)]
    exact ⟨by omega,step (k:=82) (c:=64256) (by omega) (by decide) (by decide +kernel)⟩
  obtain ⟨rfl,_,_,ph,pc⟩ := h
  have c : 2*(7-1) = (12:ℕ) := by decide
  rw [c] at step
  exact ⟨by unfold pLimit;split_ifs <;> omega,
    step (k:=75) (c:=5520) (by omega) (by decide) (by decide +kernel)⟩

/- Consequences for the original arithmetic function on every odd integer with five distinct prime factors. -/

lemma ranked {s : Finset ℕ} {e : ℕ → ℕ} {x r p q : ℕ}
    (hc : s.card = 5) (g : Good s e) (h : Away s e) (eq : Exact s e)
    (hx : x=5 ∨ x=7) (xr : x < r) (hr : 7 ≤ r)
    (rp : r < p) (hp : 11 ≤ p) (pq : p < q) (hq : 13 ≤ q)
    (rw0 : s = {3,x,r,p,q}) (wide : 4*(x-1)*(r-1)*(p-1)*(q-1)<3*x*r*p*q)
    (bd : (∏ i ∈ s, i^e i) ≤ (3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2)^(2^s.card-1)) :
    let n := ∏ i ∈ s, i^e i
    p < pLimit r ∧ q < 2^(bitCap x r*16) ∧ n < 2^(bitCap x r*93) := by
  have h3 : 3 ∈ s := by rw [rw0];simp
  have xm : x ∈ s := by rw [rw0];simp
  have x5 : 5 ≤ x := by omega
  have rm : r ∈ s := by rw [rw0];simp
  have pm : p ∈ s := by rw [rw0];simp
  have qm : q ∈ s := by rw [rw0];simp
  have r0 := (g r rm).1
  have p0 := (g p pm).1
  have q0 := (g q qm).1
  have ps := limits hx xr hr rp pq r0 p0 q0 wide
  have aux := split_five x5 xr rp pq rw0
  have th := cutoff hc g h eq
  have height : 3^e 3*x^e x*r^e r*p^e p*q^e q ≤
      (15*((e 3+1)*(e x+1)*(e r+1)*(e p+1)*(e q+1))*(2*(x-1)*(r-1)*(p-1))^2*(q-1)^2)^31 := by
    rw [hc,aux,aux,aux] at bd
    norm_num only [Nat.reducePow,Nat.reduceSub,Nat.reduceMul] at bd
    convert bd using 1
    · ring
    congr 1
    ring
  have threshold : let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^e 3 ∨ t ≤ x^e x ∨ t ≤ r^e r ∨ t ≤ p^e p ∨ t ≤ q^e q) →
        t ≤ 15*(D 3 (e 3) t*(D x (e x) t*(D r (e r) t*(D p (e p) t*D q (e q) t)))) := by
    intro D t le
    have m : ∃ z ∈ s, t ≤ z^e z := by
      rcases le with z|z|z|z|z
      · exact ⟨3,h3,z⟩
      · exact ⟨x,xm,z⟩
      · exact ⟨r,rm,z⟩
      · exact ⟨p,pm,z⟩
      exact ⟨q,qm,z⟩
    have u := th t m
    rw [aux] at u
    exact u
  unfold Exact at eq
  rw [aux,aux,aux] at eq
  have t := sharp x5 xr rp pq hr hp hq (g p pm).2.2 (g q qm).2.2 ps threshold height
    (g 3 h3).2.2 (g x xm).2.2 (g r rm).2.2 (by simpa only [W,G,mul_assoc] using eq)
  dsimp only
  rw [aux]
  simpa only [mul_assoc] using t

/- Uniform bound and rank test on the five-prime support, for arbitrary positive exponents. -/

theorem all_ranges : ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  s.card=5 → (∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < e p) →
  (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j*(j+1)) +
    (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j) = 2*(∏ i ∈ s, (e i+1)*i^(e i)) →
  let fee (y k t : ℕ) := if t ≤ y then k+1 else if t ≤ y^k then (k+1)*(y-1)^2 else (k+1)*y^k
  (∀ t, (∃ i ∈ s, t ≤ i^e i) → t ≤ 15*∏ i ∈ s, fee i (e i) t) ∧
  ∃ x r p q : ℕ, s={3,x,r,p,q} ∧ 5≤x ∧ x<r ∧ r<p ∧ p<q ∧
    ((x=7 ∧ 11 ≤ r ∧ p ≤ 47 ∧ 9216*(r-1)*(p-1)*(q-1)<8057*r*p*q ∧
    r ≤ 17 ∧ (29 ≤ p → q ≤ 250) ∧ (13 ≤ r → 19 ≤ p → q ≤ 3450) ∧
    (13 ≤ r → 23 ≤ p → q ≤ 101) ∧ (17 ≤ r → q ≤ 51)) ∨
    (x=5 ∧ r=7 ∧ 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q) ∨
    (x=5 ∧ (r=11 ∨ r=13) ∧ 1600*(r-1)*(p-1)*(q-1)<1499*r*p*q) ∨
    (x=5 ∧ 17 ≤ r ∧ r≤41 ∧ (r-1)*(p-1)≤8032 ∧
    1600*(r-1)*(p-1)*(q-1)<1499*r*p*q ∧
    p≤433 ∧ (19 ≤ r → p≤179) ∧ (23 ≤ r → p≤89) ∧
    (223 ≤ p → q≤11574) ∧ (19 ≤ r → 97 ≤ p → q≤1290) ∧
    (23 ≤ r → 53 ≤ p → q≤586) ∧ (29 ≤ r → 37 ≤ p → q≤368) ∧
    (31 ≤ r → q≤199) ∧ (37 ≤ r → q≤76) ∧ (41 ≤ r → q≤59))) ∧
    let k := if x=7 then 75 else if r=7 then 148 else if r=11 then 164 else if r=13 then 167 else 82
    p < (if r=7 then 2^41 else if r=11 then 2^48 else 2^49) ∧ q < 2^(k*16) ∧
    (∏ i ∈ s, i^e i) < 2^(k*93) := by
  intro s e hc g eq D
  have h3 := three hc (e:=e) g eq
  have t := support_test (s:=s) (e:=e) (fun z hz => (size (g z hz).1 (g z hz).2.1).1)
    (fun z hz => (g z hz).1) (fun z hz => (g z hz).2.2) hc.ge h3 eq
  obtain ⟨x,r,p,q,hx,xr,hr,rp,hp,pq,hq,w,v⟩ :=
    ordered_support hc (fun z hz => ⟨(g z hz).1,(g z hz).2.1⟩) h3 (t.2.2.2.2.1 hc) t.1
  have away : Away s e := fun y hy => (t.2.2.2.2.2 y hy).1
  have z := ranked hc g away eq hx xr hr rp hp pq hq w v t.2.1
  have sep := support_separation hc g eq
  have h7 (h : x=7) : 5 ∉ s := by
    rw [w]
    simp only [mem_insert,mem_singleton]
    omega
  have sh := shape hx xr hr rp pq w (g r (by rw [w];simp)).1 (g p (by rw [w];simp)).1
    (g q (by rw [w];simp)).1 v ⟨sep.1,fun u => sep.2 (h7 u)⟩
  exact ⟨cutoff hc g away eq,x,r,p,q,w,by omega,xr,rp,pq,sh,z⟩

end FiveSingular

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := FiveSingular.all_ranges
