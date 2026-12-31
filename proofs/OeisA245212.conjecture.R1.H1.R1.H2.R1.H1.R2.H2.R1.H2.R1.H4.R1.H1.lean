import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H4_R1

-- Step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H4.R1.H1: hypothesis H1 of reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H4.R1
-- Credit: @a458312

/- A quantitative alternative for odd integers with at least six prime divisors.
This extends the regular argument to the case where a final prime may
occur just once. Charge the exceptional exponent together with the
remaining multiplicity, then bound the completed product and the peak
separately. A strict totient margin restricts the leading triples.
The last prime, if unique, has exponent one. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406545
-- Credit: @a458312
/- Five odd primes with arbitrary positive exponents.
Basic identities and cut notation adapted from my earlier regular case.
Source: https://github.com/lefttosolve2/open-math-agents/pull/405777
Credit: @a458312 -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Uniform bounds for a prime outside the middle range of a cutoff. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- The interval and divisibility test forced by a saturated cut. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Only the completed triples with bases 3, 5 and 7, 11 or 13 meet the band. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Monotonicity in the exponent after dividing by the scale. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- A bounded-size representative for each moment modulo an arbitrary positive denominator. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Lower and upper rational envelopes obtained by truncating the geometric series after 80 powers. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Uniform enclosures on exponent intervals, with zero denoting an infinite upper endpoint. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- A narrow interval of possible middle primes for one triple of exponents. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Balanced scan of an inclusive interval and small composite witnesses. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- At a singleton, test each possible p minus one by a gcd of three modular moments. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- An interval tree covering all positive exponents. The split heuristic affects only the running time. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- A compositional certificate for the interval tree. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- The last outer prime either completes the exact expression, or enforces the three-factor test. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Arrange the four primes outside the unique middle factor in increasing order. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Reduction of saturation to the completed triples, without an exponent restriction. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Exhaustion of the triple with third prime 7. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear7 : Clear 7 1 1 1 0 0 0 :=
  certified (by decide) (by decide +kernel)

end FiveSingular

/- Certified exponent intervals for third prime 11. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Certified exponent intervals for third prime 11. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_15 : Clear 11 14 46 10 21 0 0 :=
  certified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear11_16 : Clear 11 22 10 4 0 0 0 :=
  certified (by decide) (by decide +kernel)

end FiveSingular

/- Union of the intervals for third prime 11. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 9000 in
lemma clear11 : Clear 11 1 1 1 0 0 0 :=
  (mergeA (s:=3) clear11_1 (mergeB (s:=3) clear11_2 (mergeA (s:=9) clear11_3 (mergeB (s:=9) clear11_4 (mergeC (s:=3) (mergeA (s:=21) clear11_5 (mergeC (s:=1) clear11_6 (mergeB (s:=21) clear11_7 (mergeA (s:=45) clear11_8 (mergeB (s:=45) clear11_9 clear11_10))))) (mergeA (s:=21) (mergeA (s:=13) clear11_11 (mergeB (s:=21) clear11_12 (mergeC (s:=9) clear11_13 (mergeB (s:=45) clear11_14 clear11_15)))) clear11_16))))))

end FiveSingular

/- Certified exponent intervals for third prime 13. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Certified exponent intervals for third prime 13. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Certified exponent intervals for third prime 13. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Certified exponent intervals for third prime 13. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Certified exponent intervals for third prime 13. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Certified exponent intervals for third prime 13. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Certified exponent intervals for third prime 13. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Certified exponent intervals for third prime 13. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma clear13_88 : Clear 13 46 46 10 0 0 0 :=
  certified (by decide) (by decide +kernel)

end FiveSingular

/- Union of the intervals for third prime 13. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 9000 in
lemma clear13 : Clear 13 1 1 1 0 0 0 :=
  (mergeA (s:=3) clear13_1 (mergeB (s:=3) clear13_2 (mergeA (s:=9) clear13_3 (mergeB (s:=9) clear13_4 (mergeA (s:=21) clear13_5 (mergeC (s:=3) clear13_6 (mergeB (s:=21) (mergeA (s:=45) clear13_7 (mergeC (s:=9) clear13_8 (mergeB (s:=13) clear13_9 (mergeA (s:=93) clear13_10 (mergeC (s:=21) clear13_11 (mergeB (s:=16) (mergeA (s:=189) clear13_12 (mergeC (s:=45) clear13_13 (mergeA (s:=381) clear13_14 (mergeB (s:=14) clear13_15 (mergeC (s:=93) clear13_16 (mergeA (s:=765) clear13_17 (mergeB (s:=15) clear13_18 (mergeC (s:=189) (mergeA (s:=1533) clear13_19 (mergeC (s:=125) (mergeA (s:=3069) clear13_20 (mergeC (s:=107) clear13_21 (mergeA (s:=6141) clear13_22 (mergeC (s:=115) clear13_23 (mergeA (s:=12285) clear13_24 (mergeC (s:=120) (mergeA (s:=24573) clear13_25 (mergeC (s:=117) clear13_26 (mergeA (s:=49149) clear13_27 (mergeC (s:=118) clear13_28 (mergeA (s:=98301) clear13_29 (mergeC (s:=119) clear13_30 (mergeA (s:=196605) clear13_31 (mergeA (s:=393213) clear13_32 (mergeA (s:=786429) clear13_33 (mergeA (s:=1572861) clear13_34 (mergeA (s:=3145725) clear13_35 (mergeA (s:=6291453) (mergeA (s:=4194301) (mergeA (s:=3595115) (mergeA (s:=3355440) (mergeA (s:=3247200) (mergeA (s:=3195657) (mergeA (s:=3170494) (mergeA (s:=3158061) clear13_36 (mergeA (s:=3164265) (mergeA (s:=3161160) (mergeA (s:=3159610) (mergeA (s:=3158835) clear13_37 (mergeA (s:=3159222) clear13_38 (mergeA (s:=3159416) clear13_39 (mergeA (s:=3159513) clear13_40 (mergeA (s:=3159561) (mergeA (s:=3159537) clear13_41 clear13_42) clear13_43))))) clear13_44) clear13_45) clear13_46)) clear13_47) clear13_48) clear13_49) clear13_50) clear13_51) clear13_52) clear13_53)))))))))))) clear13_54)))))) clear13_55)) clear13_56)))))))) (mergeA (s:=189) clear13_57 clear13_58))))))) (mergeA (s:=45) (mergeC (s:=9) clear13_59 (mergeA (s:=29) clear13_60 (mergeB (s:=45) clear13_61 (mergeC (s:=21) clear13_62 (mergeB (s:=93) clear13_63 (mergeA (s:=36) (mergeC (s:=45) clear13_64 (mergeB (s:=189) clear13_65 (mergeA (s:=32) (mergeC (s:=93) clear13_66 (mergeB (s:=381) clear13_67 (mergeA (s:=30) clear13_68 (mergeC (s:=189) clear13_69 (mergeB (s:=765) clear13_70 (mergeA (s:=31) clear13_71 (mergeC (s:=381) clear13_72 clear13_73))))))) (mergeC (s:=93) clear13_74 (mergeB (s:=381) clear13_75 (mergeA (s:=34) (mergeC (s:=189) clear13_76 clear13_77) clear13_78)))))) clear13_79)))))) (mergeC (s:=9) (mergeB (s:=45) clear13_80 (mergeA (s:=93) clear13_81 (mergeC (s:=5) clear13_82 (mergeB (s:=93) (mergeA (s:=189) clear13_83 clear13_84) clear13_85)))) (mergeB (s:=45) (mergeA (s:=93) clear13_86 clear13_87) clear13_88))))))))))

end FiveSingular

/- The interval tests close every saturated case for five odd prime divisors. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Estimates for completed prime powers, without any restriction on their number. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7bb5de56e0f539a46604d7d38b63d22c638e0b62/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.lean
-- Credit: @a458312
lemma local_ratio {x e : ℕ} (hx : 3 ≤ x) (he : 0 < e) :
    3*(e+1)*geom x (e+1) ≤ 4*moment x (e+1) ∧
    (5 ≤ x → 2 ≤ e → 11*geom x (e+1) ≤ 4*moment x (e+1)) := by
  obtain ⟨g,m⟩ := telescoping hx e
  have v : (x-1)*moment x (e+1) + geom x (e+1) =
      (e+1)*((x-1)*geom x (e+1)+1) := by
    rw [m,g]
    unfold scale
    ring
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by omega)
    have h : 4 ≤ (e+1)*(x-1) := Nat.mul_le_mul (show 2 ≤ e+1 by omega) (show 2 ≤ x-1 by omega)
    linarith only [v,Nat.mul_le_mul_right (geom x (e+1)) h,Nat.zero_le e]
  intro hl h2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by omega)
  have h : 3*(x-1) ≤ (e+1)*(x-1) := Nat.mul_le_mul_right _ (by omega)
  linarith only [v,Nat.mul_le_mul_right (geom x (e+1)) h,Nat.zero_le e,
    Nat.mul_le_mul_right (geom x (e+1)) (show 4 ≤ x-1 by omega)]

def Regular (s : Finset ℕ) (e : ℕ → ℕ) :=
  ∀ x ∈ s, Nat.Prime x ∧ Odd x ∧ 0 < e x ∧ (x≠3 → 2 ≤ e x)

def M (e : ℕ → ℕ) (x : ℕ) := moment x (e x+1)
def G (e : ℕ → ℕ) (x : ℕ) := geom x (e x+1)
def Z (e : ℕ → ℕ) (x : ℕ) := scale x (e x)
def H (e : ℕ → ℕ) (x : ℕ) := e x + 1
def V (e : ℕ → ℕ) (x : ℕ) := x^(e x)

lemma Regular.sub {s u : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e) (h : u ⊆ s) :
    Regular u e := fun x hx => a x (h hx)

lemma Regular.low {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e) {x : ℕ} (h : x ∈ s) :
    3 ≤ x := (FiveSingular.size (a x h).1 (a x h).2.1).1

lemma Regular.base {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e) {x : ℕ} (h : x ∈ s) :
    0 < V e x ∧ V e x < G e x ∧ G e x ≤ Z e x ∧ Z e x < M e x := by
  have l := a.low h
  obtain ⟨m,g,z⟩ := coarse l (a x h).2.2.1
  exact ⟨Nat.pow_pos (by omega),g,z,m⟩

lemma Regular.pos {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e) :
    0 < ∏ x ∈ s, V e x ∧ 0 < ∏ x ∈ s, G e x ∧ 0 < ∏ x ∈ s, Z e x ∧
    0 < ∏ x ∈ s, M e x ∧ 0 < ∏ x ∈ s, H e x := by
  have g (i : ℕ) (hi : i ∈ s) := (a.base hi).1.trans (a.base hi).2.1
  have z (i : ℕ) (hi : i ∈ s) := (g i hi).trans_le (a.base hi).2.2.1
  exact ⟨prod_pos fun i hi => (a.base hi).1,prod_pos g,prod_pos z,
    prod_pos fun i hi => (z i hi).trans (a.base hi).2.2.2, tau_pos s e⟩

lemma Regular.strong {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e) {x : ℕ} (hx : x ∈ s)
    (ne : x≠3) :
    5*H e x*G e x ≤ 6*M e x ∧ 11*G e x ≤ 4*M e x := by
  have l := (FiveSingular.size (a x hx).1 (a x hx).2.1).2 ne
  have h := (a x hx).2.2.2 ne
  refine ⟨?_,(local_ratio (a.low hx) (a x hx).2.2.1).2 l h⟩
  have v : (x-1)*M e x + G e x = H e x*((x-1)*G e x+1) := by
    obtain ⟨g,m⟩ := telescoping (a.low hx) (e x)
    unfold G H M
    rw [m,g]
    unfold scale
    ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by omega)
  have t : 6 ≤ H e x*(x-1) := Nat.mul_le_mul (show 3 ≤ H e x by unfold H;omega)
    (show 2 ≤ x-1 by omega)
  linarith only [v,Nat.mul_le_mul_right (G e x) t,Nat.zero_le (H e x)]

lemma Regular.global_tau {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e) :
    (∏ x ∈ s, H e x) * (∏ x ∈ s, G e x)^2 ≤ (∏ x ∈ s, M e x)^2 := by
  rw [← prod_pow,← prod_pow,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro x hx
  have z : 3*H e x*G e x ≤ 4*M e x := (local_ratio (a.low hx) (a x hx).2.2.1).1
  have k := (a x hx).2.2.1
  have w : 16 ≤ 9 * H e x := by unfold H;omega
  linarith only [Nat.mul_le_mul z z,Nat.mul_le_mul_right (H e x*(G e x)^2) w]

end ManyRegular

/- Exclusion when there is exactly one later prime. The large separation hypothesis will be derived for arbitrary finite supports. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7bb5de56e0f539a46604d7d38b63d22c638e0b62/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.lean
-- Credit: @a458312
def Touch (p r A B Z f : ℕ) :=
  p*((r+1)*(p-1)-1)*A*(f+1) + p*(p-1)*B = 2*((r+1)*(p-1)^2*Z*(f+1))
def Last (M G Z q f : ℕ) :=
  M*moment q (f+1)+G*geom q (f+1)=2*Z*scale q f

lemma short_geom {x i p : ℕ} (low : 3 ≤ x) (hi : x ≤ p) :
    geom x (i+1) ≤ 2*p^i := by
  have a := (telescoping low i).1
  apply Nat.le_trans _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hi i))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by omega)
  linarith only [a,Nat.mul_le_mul_right (x^i) (show x ≤ (x-1)*2 by omega)]

-- Price of the three completed factors compared to the middle prime.

lemma extract_carry {q M G T : ℕ} (q0 : 0 < q) (mp : 0 < M) (_gp : 0 < G)
    (eq : T*q^2 = (2*M+G)*q+(M+G)) :
    ∃ m l : ℕ, 0 < m ∧ m+l = T ∧ m*M+m^2 = l*(M+G) := by
  have v : (2*M+G) < T*q := by
    apply Nat.lt_of_mul_lt_mul_right (a:=q)
    linarith only [eq,mp]
  let m := T*q-(2*M+G)
  have w : m+(2*M+G)=T*q := Nat.sub_add_cancel v.le
  have x : m*q=M+G := by linarith only [eq,congrArg (fun z => z*q) w]
  have z : m ≤ T := by
    apply Nat.le_of_mul_le_mul_right _ q0
    omega
  let l := T-m
  have y : m+l=T := Nat.add_sub_of_le z
  refine ⟨m,l,by unfold m;omega,y,?_⟩
  linarith only [congrArg (fun z => z*(M+G)) y,congrArg (fun z => z*T) x,
    congrArg (fun z => z*m) w]

lemma carry_dvd {m l A B U M G d P : ℕ}
    (wm : d^2*M=P*U+A) (wg : d*G+B=P*B)
    (ab : A ≤ d*B) (eq : m*M+m^2=l*(M+G)) :
    P ∣ (d*m)^2 + (m*A+l*(d*B-A)) := by
  let z := (d*m)^2+(m*A+l*(d*B-A))
  have a : P*(m*U)+z=P*(l*(U+d*B)) := by
    unfold z
    linarith only [congrArg (fun u => u*m) wm,congrArg (fun u => u*l) wm,
      congrArg (fun u => u*l*d) wg,congrArg (fun u => d^2*u) eq,
      congrArg (fun u => u*l) (Nat.sub_add_cancel ab)]
  change P ∣ z
  apply (Nat.dvd_add_iff_right (dvd_mul_right P (m*U))).mpr
  rw [a]
  exact dvd_mul_right P _

lemma no_quadratic {q M G A B U d P T : ℕ} (q0 : 0 < q) (d0 : 0 < d)
    (mp : 0 < M) (gp : 0 < G) (wm : d^2*M=P*U+A) (wg : d*G+B=P*B)
    (size : 3*B^2 < P) (ab : A ≤ d*B) (cap : d*T ≤ B)
    (eq : T*q^2 = (2*M+G)*q+(M+G)) : False := by
  obtain ⟨m,l,m0,rfl,c⟩ := extract_carry q0 mp gp eq
  have dv := carry_dvd wm wg ab c
  have pos : 0 < (d*m)^2+(m*A+l*(d*B-A)) := by positivity
  have low := Nat.le_of_dvd pos dv
  have u : d*m ≤ B := (Nat.mul_le_mul_left d (Nat.le_add_right m l)).trans cap
  linarith only [low,size,Nat.pow_le_pow_left u 2,Nat.mul_le_mul_right B cap,
    Nat.mul_le_mul_left m ab,Nat.mul_le_mul_left l (Nat.sub_le (d*B) A),Nat.zero_le (B^2)]

-- Expansion of a single middle factor at a saturated cutoff.

lemma expand_middle {p : ℕ} (p0 : 3 ≤ p) (r A B : ℕ) :
    (p-1)^2*(A*moment p (r+1)) = (p*p^r)*(A*((r+1)*(p-1)-1))+A ∧
    (p-1)*(B*geom p (r+1))+B = (p*p^r)*B := by
  obtain ⟨g,m⟩ := telescoping p0 r
  have pos : 1 ≤ (r+1)*(p-1) := Nat.mul_pos (Nat.succ_pos _) (by omega)
  unfold scale at m
  constructor
  · linarith only [congrArg (fun y => y*A) g,congrArg (fun y => y*(p-1)*A) m,
      congrArg (fun y => y*(p*p^r)*A) (Nat.sub_add_cancel pos)]
  linarith only [congrArg (fun y => y*B) g]

lemma difference {p r A B Z f T : ℕ} (p0 : 3 ≤ p) (sat : Touch p r A B Z f)
    (eq : (A*moment p (r+1))*(f+1)+B*geom p (r+1)+T = 2*(Z*scale p r)*(f+1)) :
    (p-1)^2*T + (f+1)*A = (p-1)*B := by
  obtain ⟨u,v⟩ := expand_middle p0 r A B
  unfold Touch at sat
  unfold scale at eq
  linarith only [congrArg (fun y => y*(f+1)) u,congrArg (fun y => y*(p-1)) v,
    congrArg (fun y => y*p^r) sat, congrArg (fun y => (p-1)^2*y) eq]

-- The top two coefficients at the last prime, and the divisibility of the constant term.

lemma top_coefficient {M G Z q f : ℕ} (q0 : 3 ≤ q) (mp : 0 < M) (f0 : 2 ≤ f)
    (eq : Last M G Z q f) :
    ∃ T : ℕ, M*(f+1)+G+T=2*Z*(f+1) ∧ T*q^f=M*moment q f+G*geom q f ∧ M+G<T*q := by
  have full : (M*(f+1)+G)*q^f+(M*moment q f+G*geom q f)=2*Z*(f+1)*q^f := by
    unfold Last moment geom scale at eq
    rw [sum_range_succ,sum_range_succ] at eq
    unfold moment geom
    linarith only [eq]
  have h : M*(f+1)+G ≤ 2*Z*(f+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q^f from Nat.pow_pos (by omega))
    exact (Nat.le_add_right _ _).trans_eq full
  obtain ⟨T,ht⟩ := Nat.exists_eq_add_of_le h
  have bot : T*q^f = M*moment q f+G*geom q f := by
    rw [ht,add_mul _ T] at full
    exact (Nat.add_left_cancel full).symm
  refine ⟨T,ht.symm,bot,?_⟩
  obtain ⟨l,rfl⟩ : ∃ l, f=l+1 := ⟨f-1,by omega⟩
  have qp : 0 < q^l := Nat.pow_pos (by omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=q^l)
  have m : q^l*2 ≤ moment q (l+1) := by
    unfold moment
    rw [sum_range_succ]
    exact (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_left _ _)
  have g : q^l ≤ geom q (l+1) := by
    unfold geom
    rw [sum_range_succ]
    exact Nat.le_add_left _ _
  rw [pow_succ] at bot
  linarith only [bot,Nat.mul_le_mul_left M m,Nat.mul_le_mul_left G g,Nat.mul_pos mp qp]

lemma constant_term {M G Z q f : ℕ} (q0 : 3 ≤ q)
    (eq : Last M G Z q f) (h : M < (q-1)*G) :
    q^f < q*G := by
  obtain ⟨u,v⟩ := expand_middle q0 f M G
  let d := q-1
  let y := d*G-M
  have hy : y+M = d*G := Nat.sub_add_cancel h.le
  let R := q*(M*((f+1)*d-1))+q*d*G
  have val : q^f*(2*d^2*Z*(f+1)) + y = q^f*R := by
    unfold R
    unfold Last scale at eq
    change d^2*(M*moment q (f+1)) = (q*q^f)*(M*((f+1)*d-1))+M at u
    change d*(G*geom q (f+1))+G=(q*q^f)*G at v
    linarith only [u,congrArg (fun z => d*z) v,congrArg (fun z => d^2*z) eq,hy]
  have dvd : q^f ∣ y := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right _ (2*d^2*Z*(f+1)))).mpr
    rw [val]
    exact dvd_mul_right _ _
  have g : 0 < G := by by_contra! h0;rw [show G=0 by omega,mul_zero] at h;omega
  exact (Nat.le_of_dvd (show 0 < y from Nat.sub_pos_of_lt h) dvd).trans_lt
    ((Nat.sub_le _ _).trans_lt (Nat.mul_lt_mul_of_pos_right (show d<q by unfold d;omega) g))

-- Exclude the two-prime tail of a saturated cutoff. The quadratic case needs a separate carry.

lemma no_tail {A B Z p q r f : ℕ} (p0 : 36 ≤ p) (q0 : 3 ≤ q)
    (r0 : p ≤ r+1) (f0 : 2 ≤ f) (a0 : 0 < A) (b0 : 0 < B)
    (sep : 3*B^2 < p^r) (sat : Touch p r A B Z f)
    (eq : Last (A*moment p (r+1)) (B*geom p (r+1)) (Z*scale p r) q f) :
    False := by
  let M := A*moment p (r+1)
  let G := B*geom p (r+1)
  have p3 : 3 ≤ p := by omega
  have pr : 0 < p^r := Nat.pow_pos (by omega)
  obtain ⟨mc,gc,_⟩ := coarse p3 (by omega : 0 < r)
  have mp : 0 < M := Nat.mul_pos a0 ((scale_pos p3 r).trans mc)
  have gp : 0 < G := Nat.mul_pos b0 (pr.trans gc)
  obtain ⟨T,eqT,lo,hi⟩ := top_coefficient q0 mp f0 eq
  have value := difference p3 sat eqT
  have pd : 0 < p-1 := by omega
  have cap : (p-1)*T ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ pd
    linarith only [value,Nat.zero_le ((f+1)*A)]
  have t : T ≤ B := (Nat.le_mul_of_pos_left _ pd).trans cap
  by_cases f2 : f=2
  · subst f
    obtain ⟨w,g⟩ := expand_middle p3 r A B
    apply no_quadratic (by omega : 0 < q) pd mp gp w g
      (sep.trans_le (Nat.le_mul_of_pos_left _ (by omega))) (by omega) cap
    change T*q^2 = M*moment q 2+G*geom q 2 at lo
    simp only [moment,geom,sum_range_succ,sum_range_zero,pow_zero,pow_one] at lo
    linarith only [lo]
  have upper : M < (q-1)*G := by
    have low : B ≤ G := Nat.le_mul_of_pos_right _ (pr.trans gc)
    have h := Nat.mul_le_mul_right q (t.trans low)
    have y := congrArg (fun z => z*G) (Nat.sub_add_cancel (show 1 ≤ q by omega))
    change M+G < T*q at hi
    linarith only [y,h,hi]
  have v := constant_term q0 eq upper
  have big : p^r < q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=B)
    linarith only [hi,Nat.mul_le_mul_right q t,Nat.mul_lt_mul_of_pos_left gc b0,mp]
  have price : 2*B ≤ p^r := by
    have l : B ≤ B^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ b0
    omega
  have g : G ≤ q^2 := by
    calc
      _ ≤ B*(2*p^r) := Nat.mul_le_mul_left B (short_geom p3 le_rfl)
      _ = 2*B*p^r := by ring
      _ ≤ q^2 := by rw [pow_two];exact Nat.mul_le_mul (price.trans big.le) big.le
  apply v.not_ge
  exact (Nat.mul_le_mul_left q g).trans ((show q*q^2=q^3 by ring).trans_le
    (Nat.pow_le_pow_right (by omega) (by omega)))

end ManyRegular

/- Two product comparisons for a block of large primes. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma Regular.terms {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e) {x : ℕ} (hx : x ∈ s)
    {p : ℕ} (l : p ≤ x) :
    M e x ≤ H e x * G e x ∧
    p*M e x ≤ p*Z e x + M e x ∧
    p*G e x ≤ p*V e x + G e x ∧
    p*(H e x*G e x) ≤ p*M e x + H e x*G e x := by
  obtain ⟨g,m⟩ := telescoping (a.low hx) (e x)
  change (x-1)*G e x+1=x*V e x at g
  change (x-1)*M e x+G e x=x*Z e x at m
  have t : (x-1)*M e x+G e x=H e x*((x-1)*G e x+1) := by
    rw [m,g]
    unfold H Z V scale
    ring
  have u := a.low hx
  have v := Nat.sub_add_cancel (show 1 ≤ x by omega)
  have w : H e x ≤ G e x := by
    have := sum_le_sum (s:=range (e x+1)) (f:=fun _ => 1) (g:=fun j => x^j)
      (fun i _ => Nat.pow_pos (by omega))
    simpa [geom,G,H] using this
  have b : M e x ≤ H e x * G e x := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by omega)
    linarith only [t,w]
  have sub (A B : ℕ) (ab : B ≤ A) (v : (x-1)*A ≤ x*B) : p*A ≤ p*B+A := by
    linarith only [v,Nat.mul_le_mul (show p ≤ x from l) (show A-B ≤ A-B from le_rfl),
      congrArg (fun z => z*A) (Nat.sub_add_cancel (show 1 ≤ x by omega)),
      congrArg (fun z => z*x) (Nat.sub_add_cancel ab),
      congrArg (fun z => z*p) (Nat.sub_add_cancel ab)]
  refine ⟨b,sub _ _ (a.base hx).2.2.2.le (by omega),sub _ _ (a.base hx).2.1.le (by omega),
    sub _ _ b ?_⟩
  have mz := (a.base hx).2.2.1.trans (a.base hx).2.2.2.le
  linarith only [t,mz,congrArg (fun z => z*M e x) v,Nat.zero_le (H e x)]

lemma Regular.moments {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e) {p : ℕ}
    (l : ∀ i ∈ s, p ≤ i) :
    p*(∏ x ∈ s, M e x) ≤ p*(∏ x ∈ s, Z e x) + s.card*(∏ x ∈ s, M e x) ∧
    p*(∏ x ∈ s, G e x) ≤ p*(∏ x ∈ s, V e x) + s.card*(∏ x ∈ s, G e x) ∧
    p*((∏ x ∈ s, H e x)*(∏ x ∈ s, G e x)) ≤
      p*(∏ x ∈ s, M e x) + s.card*((∏ x ∈ s, H e x)*(∏ x ∈ s, G e x)) := by
  refine ⟨sum_error s (M e) (Z e) (M e) p (fun y hy =>
    ⟨le_rfl,(a.base hy).2.2.2.le,(a.terms hy (l y hy)).2.1⟩),
    sum_error s (G e) (V e) (G e) p (fun y hy =>
    ⟨le_rfl,(a.base hy).2.1.le,(a.terms hy (l y hy)).2.2.1⟩),?_⟩
  rw [← prod_mul_distrib]
  exact sum_error s _ (M e) _ p fun y hy =>
    ⟨le_rfl,(a.terms hy (l y hy)).1,(a.terms hy (l y hy)).2.2.2⟩

lemma Regular.base_pressure {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e)
    (ne : 3 ∉ s) :
    11^s.card * (∏ x ∈ s, G e x) ≤ 4^s.card * (∏ x ∈ s, M e x) := by
  have t := prod_le_prod (s:=s) (fun _ _ => Nat.zero_le _)
    (fun x hx => (a.strong hx (fun z => ne (z ▸ hx))).2)
  simpa only [prod_mul_distrib,prod_const] using t

lemma growing {d : ℕ} (low : 3 ≤ d) :
    (16*(d+1)+25)*(2*4^d) ≤ 9*11^d := by
  induction d,low using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ,pow_succ]
    linarith only [ih,Nat.zero_le (4^n),Nat.zero_le (n*4^n)]

lemma Regular.pressure {s : Finset ℕ} {e : ℕ → ℕ} {p u : ℕ} (a : Regular s e)
    (ht : 3 ∈ s) (hc : 4 ≤ s.card) (hu : 3 ≤ u)
    (w : (∏ x ∈ s, M e x)*u ≤ (p-1)*(∏ x ∈ s, G e x)) :
    16*s.card+25 ≤ p-1 := by
  let t := s.erase 3
  have b := a.sub (erase_subset 3 s)
  have h : t.card+1=s.card := card_erase_add_one ht
  have g : 3 * G e 3 ≤ 2*M e 3 := by
    have r := (local_ratio (a.low ht) (a 3 ht).2.2.1).1
    have j := Nat.mul_le_mul_right (geom 3 (e 3+1)) (show 6 ≤ 3*(e 3+1) by have := (a 3 ht).2.2.1;omega)
    unfold G M
    linarith only [r,j]
  have z : 11^t.card*(∏ x ∈ t, G e x) ≤ 4^t.card*(∏ x ∈ t, M e x) :=
    b.base_pressure (notMem_erase _ _)
  have q := growing (d:=t.card) (by omega)
  rw [h] at q
  rw [← mul_prod_erase s (M e) ht,← mul_prod_erase s (G e) ht] at w
  have pos := (a.base ht).1.trans (a.base ht).2.1
  have pos' : 0 < ∏ x ∈ t, G e x := b.pos.2.1
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*4^t.card*(G e 3*(∏ x ∈ t, G e x)) by positivity)
  have r := Nat.mul_le_mul (Nat.mul_le_mul g z) hu
  change M e 3*(∏ x ∈ t, M e x)*u ≤ (p-1)*(G e 3*(∏ x ∈ t,G e x)) at w
  linarith only [Nat.mul_le_mul_right (G e 3*(∏ x ∈ t, G e x)) q,
    Nat.mul_le_mul_left (2*4^t.card) w,r]

end ManyRegular

/- At least three completed prime bases lie below the exceptional prime. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7bb5de56e0f539a46604d7d38b63d22c638e0b62/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.lean
-- Credit: @a458312
lemma close_ratio {p r A B Z f : ℕ} (p0 : 3 ≤ p) (h : p ≤ r+1)
    (hf : 2 ≤ f) (bz : B ≤ Z) (eq : Touch p r A B Z f) :
    6*(p-1)*Z ≤ 3*p*A + Z := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (r+1)*(p-1)*(f+1) by
    have : 0 < p-1 := by omega
    positivity)
  have x : p*3 ≤ (r+1)*(f+1) := Nat.mul_le_mul h (by omega)
  have t := Nat.mul_le_mul_right (p-1) (Nat.mul_le_mul x bz)
  have w := Nat.mul_le_mul_left p (Nat.sub_le ((r+1)*(p-1)) 1)
  unfold Touch at eq
  linarith only [eq,t,Nat.mul_le_mul_right (A*(f+1)) w]

lemma short_prefix {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e) (ht : 3 ∈ s)
    (low : s.card ≤ 2) :
    8*(∏ x ∈ s, M e x) ≤ 15*(∏ x ∈ s, Z e x) := by
  let t := s.erase 3
  have b := a.sub (erase_subset 3 s)
  have hc : t.card+1=s.card := card_erase_add_one ht
  have small : 4*(∏ x ∈ t, M e x) ≤ 5*(∏ x ∈ t, Z e x) := by
    rcases t.eq_empty_or_nonempty with h|h
    · simp [h]
    have one : t.card = 1 := by have := card_pos.mpr h; omega
    obtain ⟨x,hx⟩ := card_eq_one.mp one
    have m : x ∈ t := by simp [hx]
    have l := (FiveSingular.size (b x m).1 (b x m).2.1).2 (mem_erase.mp m).1
    have u := (b.terms m (show 5 ≤ x from l)).2.1
    rw [hx,prod_singleton,prod_singleton]
    omega
  have u := (a.terms ht (show 3 ≤ 3 by decide)).2.1
  rw [← mul_prod_erase s (M e) ht,← mul_prod_erase s (Z e) ht]
  have z : 2*M e 3 ≤ 3*Z e 3 := by omega
  change 8*(M e 3*(∏ x ∈ t,M e x)) ≤ 15*(Z e 3*(∏ x ∈ t,Z e x))
  linarith only [Nat.mul_le_mul z small]

lemma prefix_width {a b c d p m : ℕ} (hc : 0 < c) (hd : 0 < d)
    (h : 16*m+25 ≤ p-1)
    (z : 6*(p-1)*(c*d) ≤ 3*p*(a*b) + c*d)
    (u : 8*a ≤ 15*c) (v : p*b ≤ p*d + m*b) :
    False := by
  have fl : (p-m)*b ≤ p*d := by
    have w := congrArg (fun y => y*b) (Nat.sub_add_cancel (show m ≤ p by omega))
    linarith only [w,v]
  have sub : p-m+m=p := Nat.sub_add_cancel (by omega)
  have cmp : 45*p*p+(p-m)*8 < (p-m)*48*(p-1) := by
    have g := Nat.mul_le_mul_left p (show 48*m+75 ≤ 3*p by omega)
    have i := congrArg (fun y => y*p) sub
    have j := congrArg (fun y => (p-m)*y) (Nat.sub_add_cancel (show 1 ≤ p by omega))
    linarith only [g,i,j,sub,h,show 1 ≤ p by omega,Nat.zero_le m]
  linarith only [Nat.mul_le_mul u fl,Nat.mul_le_mul_left (8*(p-m)) z,
    Nat.mul_le_mul_left (3*p) (Nat.mul_le_mul u fl),Nat.mul_lt_mul_of_pos_right cmp (Nat.mul_pos hc hd)]

lemma three_below {s : Finset ℕ} {e : ℕ → ℕ} {p r f : ℕ} (a : Regular s e)
    (ht : 3 ∈ s) (h : 16*s.card+25 ≤ p-1) (hr : p ≤ r+1) (hf : 2 ≤ f)
    (z : Touch p r (∏ x ∈ s, M e x) (∏ x ∈ s,G e x) (∏ x ∈ s,Z e x) f) :
    3 ≤ (s.filter fun x => x<p).card := by
  let l := s.filter fun x => x<p
  let u := s.filter fun x => ¬ x<p
  have b : Regular l e := a.sub (filter_subset (fun x => x<p) s)
  have c : Regular u e := a.sub (filter_subset (fun x => ¬ x<p) s)
  have n : u.card ≤ s.card := card_le_card (filter_subset _ _)
  have high (x : ℕ) (hx : x ∈ u) : p ≤ x := le_of_not_gt (mem_filter.mp hx).2
  have part (F : ℕ → ℕ) : (∏ x ∈ s,F x) = (∏ x ∈ l,F x)*(∏ x ∈ u,F x) :=
    (prod_filter_mul_prod_filter_not s (fun x => x<p) F).symm
  have cmp := close_ratio (by omega) hr hf (prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun x hx => (a.base hx).2.2.1)) z
  rw [part,part] at cmp
  by_contra! hsmall
  change l.card < 3 at hsmall
  exact prefix_width (m:=u.card) b.pos.2.2.1 c.pos.2.2.1 (by omega) cmp
    (short_prefix b (mem_filter.mpr ⟨ht,by omega⟩) (by omega)) (c.moments high).1

end ManyRegular

/- Charge the exponents on the small bases to the ratio of the two local sums. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma off_small {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e) (h : 3 ∉ s)
    (n : s.Nonempty) :
    2 ≤ ∑ i ∈ s, e i ∧
    ((∑ i ∈ s, e i)+3)*(∏ i ∈ s, G e i) ≤ 2*(∏ i ∈ s, M e i) ∧
    (2 ≤ s.card → ((∑ i ∈ s, e i)+8)*(∏ i ∈ s, G e i) ≤ 2*(∏ i ∈ s, M e i)) := by
  induction s using Finset.induction_on with
  | empty => simp at n
  | @insert x s nx ih =>
    have hx : x ∈ insert x s := mem_insert_self _ _
    have ne : x≠3 := fun t => h (t ▸ hx)
    have u := (a.strong hx ne).1
    have low := (a x hx).2.2.2 ne
    unfold H at u
    rw [sum_insert nx,prod_insert nx,prod_insert nx,card_insert_of_notMem nx]
    refine ⟨by omega,?_⟩
    rcases s.eq_empty_or_nonempty with z|z
    · subst s
      simp only [sum_empty,prod_empty,card_empty,add_zero,mul_one]
      have g := Nat.mul_le_mul_right (G e x) low
      exact ⟨by linarith only [u,g], fun q => by omega⟩
    obtain ⟨r,t,_⟩ := ih (a.sub (subset_insert _ _)) (fun hy => h (mem_insert_of_mem hy)) z
    have cmp : 6*(e x+(∑ i ∈ s,e i)+8) ≤ 5*(e x+1)*((∑ i ∈ s,e i)+3) := by
      linarith only [Nat.mul_le_mul_right (∑ i ∈ s,e i) low,low,r]
    have w : (e x+(∑ i ∈ s, e i)+8)*(G e x*(∏ i ∈ s, G e i)) ≤
        2*(M e x*(∏ i ∈ s, M e i)) := by
      linarith only [Nat.mul_le_mul u t,Nat.mul_le_mul_right (G e x*(∏ i ∈ s,G e i)) cmp]
    exact ⟨(Nat.mul_le_mul_right _ (by omega)).trans w,fun _ => w⟩

lemma small_cost {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e) (ht : 3 ∈ s)
    (low : 3 ≤ s.card) :
    9*((∑ i ∈ s, e i)+7)*(∏ i ∈ s, G e i) ≤ 12*(∏ i ∈ s, M e i) := by
  let t := s.erase 3
  have b : Regular t e := a.sub (erase_subset 3 s)
  have hc : t.card+1=s.card := card_erase_add_one ht
  have h := (off_small b (notMem_erase _ _) (card_pos.mp (by omega))).2.2 (by omega)
  have g : (∏ i ∈ t, G e i) ≤ ∏ i ∈ t, M e i :=
    prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun i hi => (b.base hi).2.2.1.trans (b.base hi).2.2.2.le)
  have j := (a 3 ht).2.2.1
  have u : (e 3+(∑ i ∈ t,e i)+7)*(∏ i ∈ t,G e i) ≤ (e 3+1)*(∏ i ∈ t,M e i) := by
    have z := Nat.mul_le_mul_left (e 3-1) g
    have v := Nat.sub_add_cancel j
    linarith only [h,z,congrArg (fun y => y*(∏ i ∈ t,G e i)) v,
      congrArg (fun y => y*(∏ i ∈ t,M e i)) v]
  have r : 3*(e 3+1)*G e 3 ≤ 4*M e 3 := (local_ratio (a.low ht) j).1
  rw [← add_sum_erase s e ht,← mul_prod_erase s (M e) ht,← mul_prod_erase s (G e) ht]
  change 9*(e 3+(∑ i ∈ t,e i)+7)*(G e 3*(∏ i ∈ t,G e i)) ≤
    12*(M e 3*(∏ i ∈ t,M e i))
  linarith only [Nat.mul_le_mul_left (G e 3) u,Nat.mul_le_mul_right (∏ i ∈ t,M e i) r]

lemma large_cost {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (a : Regular s e)
    (l : ∀ i ∈ s, p ≤ i) (h : 9*s.card < p) :
    8*((∏ i ∈ s, H e i)*(∏ i ∈ s, G e i)) ≤ 9*(∏ i ∈ s, M e i) := by
  have u := (a.moments l).2.2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
  linarith only [u,Nat.mul_le_mul_right ((∏ i ∈ s,H e i)*(∏ i ∈ s,G e i)) h.le]

end ManyRegular

/- The small bases pay for ordering all the remaining completed powers. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma cost_split {s : Finset ℕ} {e : ℕ → ℕ} {p u : ℕ} (a : Regular s e)
    (ht : 3 ∈ s) (h : 16*s.card+25 ≤ p-1)
    (hc : 3 ≤ (s.filter fun x => x<p).card) (hu : 3 ≤ u)
    (w : (∏ x ∈ s, M e x)*u ≤ (p-1)*(∏ x ∈ s, G e x)) :
    2*(∏ i ∈ s.filter (fun x => ¬x<p), H e i)*((∑ i ∈ s.filter (fun x => x<p), e i)+7) ≤ p-1 := by
  let l := s.filter fun x => x<p
  let t := s.filter fun x => ¬ x<p
  have b : Regular l e := a.sub (filter_subset _ _)
  have c : Regular t e := a.sub (filter_subset _ _)
  have n : t.card ≤ s.card := card_le_card (filter_subset _ _)
  have high (x : ℕ) (hx : x ∈ t) : p ≤ x := le_of_not_gt (mem_filter.mp hx).2
  have part (F : ℕ → ℕ) : (∏ x ∈ s,F x) = (∏ x ∈ l,F x)*(∏ x ∈ t,F x) :=
    (prod_filter_mul_prod_filter_not s (fun x => x<p) F).symm
  have r := small_cost b (mem_filter.mpr ⟨ht,by omega⟩) hc
  have z := large_cost c high (by omega)
  rw [part,part] at w
  have v := Nat.mul_le_mul (Nat.mul_le_mul r z) hu
  change 2*(∏ i ∈ t,H e i)*((∑ i ∈ l,e i)+7) ≤ p-1
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos b.pos.2.1 c.pos.2.1)
  linarith only [v,w]

lemma total_price {s : Finset ℕ} {e : ℕ → ℕ} {p u : ℕ} (a : Regular s e)
    (hu : 0 < u)
    (w : (∏ x ∈ s, M e x)*u ≤ (p-1)*(∏ x ∈ s, G e x)) :
    u*(∏ x ∈ s,H e x) ≤ p^2 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) a.pos.2.1)
  have q := a.global_tau
  have u2 : u ≤ u^2 := by rw [pow_two];exact Nat.le_mul_of_pos_left _ hu
  have v := Nat.pow_le_pow_left (Nat.sub_le p 1) 2
  linarith only [Nat.mul_le_mul u2 q,Nat.mul_le_mul w w,Nat.mul_le_mul_right ((∏ x ∈ s,G e x)^2) v]

lemma power_charge {p h L T : ℕ} (hp : 4 ≤ p) (hh : p ≤ h) (ht : 0 < T)
    (c : 2*T*(L+7) ≤ p-1) :
    3*(h*p^(L+5))^(2*T) < p^(h-1) := by
  have pp : 0 < p := by omega
  have t : ∃ k : ℕ, h ≤ p^k ∧ 2*T*(L+5+k)+1 ≤ h-1 := by
    by_cases eq : h=p
    · exact ⟨1,by simpa only [pow_one] using eq.le,by linarith only [ht,c,show p-1+1=p by omega,show h-1+1=h by omega,eq]⟩
    let m := (h-1)/p
    have mp : 1 ≤ m := (Nat.le_div_iff_mul_le pp).mpr (by omega)
    have m1 : m*p ≤ h-1 := Nat.div_mul_le_self (h-1) p
    have m2 : h ≤ (m+1)*p := by
      have u := (Nat.div_lt_iff_lt_mul pp).mp (show (h-1)/p < m+1 by omega)
      omega
    have bound : m+1 ≤ p^m := by
      have u := Nat.lt_two_pow_self (n:=m)
      exact le_trans u (Nat.pow_le_pow_left (by omega) m)
    refine ⟨m+1,m2.trans (by rw [pow_succ];exact Nat.mul_le_mul_right _ bound),?_⟩
    have z : L+5+(m+1) ≤ m*(L+7) := by
      linarith only [mp,Nat.mul_le_mul_right L mp]
    have z' := Nat.mul_le_mul_left (2*T) z
    have r := Nat.mul_le_mul_left m c
    linarith only [m1,mp,z',r,congrArg (fun y => m*y) (Nat.sub_add_cancel pp)]
  obtain ⟨k,b,v⟩ := t
  calc
    _ ≤ 3*(p^k*p^(L+5))^(2*T) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ b) _)
    _ < p*(p^k*p^(L+5))^(2*T) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = p^(2*T*(L+5+k)+1) := by
      rw [← pow_add,← pow_mul,pow_succ',add_comm k,mul_comm (L+5+k)]
    _ ≤ _ := Nat.pow_le_pow_right pp v

end ManyRegular

/- An exact sum of two positive products imposes a bound on each base after sorting. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


def Equation (s : Finset ℕ) (e : ℕ → ℕ) (A B C : ℕ) :=
  A * (∏ i ∈ s, M e i) + B * (∏ i ∈ s, G e i) = C * (∏ i ∈ s, Z e i)

lemma Equation.first {s : Finset ℕ} {e : ℕ → ℕ} {A B C l : ℕ} (a : Regular s e)
    (n : s.Nonempty) (ap : 0 < A) (lo : ∀ i ∈ s,l ≤ i)
    (eq : Equation s e A B C) :
    l ≤ s.card*C*(∏ i ∈ s,H e i) := by
  obtain ⟨x,hx⟩ := n
  have cmp : (∏ i ∈ s,Z e i) < ∏ i ∈ s,M e i := by
    refine prod_lt_prod (fun i hi => ?_) (fun i hi => (a.base hi).2.2.2.le)
      ⟨x,hx,(a.base hx).2.2.2⟩
    exact ((a.base hi).1.trans (a.base hi).2.1).trans_le (a.base hi).2.2.1
  have g : (∏ i ∈ s,V e i) ≤ ∏ i ∈ s,G e i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => (a.base hi).2.1.le)
  unfold Equation at eq
  have z : (∏ i ∈ s, Z e i) = (∏ i ∈ s,H e i)*(∏ i ∈ s,V e i) := by
    simp only [Z,scale,H,V,prod_mul_distrib]
  have gap : A*(∏ i ∈ s,H e i) + B < C*(∏ i ∈ s,H e i) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=(∏ i ∈ s,V e i))
    linarith only [eq,Nat.mul_lt_mul_of_pos_left cmp ap,Nat.mul_le_mul_left B g,
      congrArg (fun y => A*y) z,congrArg (fun y => C*y) z]
  obtain ⟨m,u,_⟩ := a.moments lo
  apply Nat.le_of_mul_le_mul_right _ a.pos.1
  have r := Nat.mul_le_mul_left (l*(∏ i ∈ s,V e i)) (Nat.succ_le_iff.mpr gap)
  rw [z] at eq m
  linarith only [r,Nat.mul_le_mul_left A m,Nat.mul_le_mul_left B u,
    congrArg (fun y => l*y) eq,congrArg (fun y => s.card*y) eq]

lemma Equation.cut {s : Finset ℕ} {e : ℕ → ℕ} {A B C : ℕ} (eq : Equation s e A B C)
    (P : ℕ → Prop) [DecidablePred P] :
    Equation (s.filter fun x => ¬P x) e (A*∏ i ∈ s.filter P,M e i)
      (B*∏ i ∈ s.filter P,G e i) (C*∏ i ∈ s.filter P,Z e i) := by
  unfold Equation at *
  simpa only [mul_assoc,prod_filter_mul_prod_filter_not] using eq

lemma Equation.ordered {s : Finset ℕ} {e : ℕ → ℕ} {A B C K : ℕ}
    (a : Regular s e) (ap : 0 < A)
    (eq : Equation s e A B C) (k : s.card*C*(∏ i ∈ s,H e i) ≤ K) :
    K * (∏ i ∈ s, V e i) ≤ K^(∏ i ∈ s,H e i) := by
  apply sorted_bound s (fun i => i) e K (fun i hi => by have := a.low hi;omega)
  intro x hx
  let l := s.filter fun i => i<x
  let t := s.filter fun i => ¬ i<x
  have b : Regular l e := a.sub (filter_subset _ _)
  have c : Regular t e := a.sub (filter_subset _ _)
  have f : t.Nonempty := ⟨x,mem_filter.mpr ⟨hx,lt_irrefl _⟩⟩
  have g := Equation.first c f (Nat.mul_pos ap b.pos.2.2.2.1)
    (l:=x) (fun i hi => le_of_not_gt (mem_filter.mp hi).2) (eq.cut (fun i => i<x))
  have card : t.card ≤ s.card := card_le_card (filter_subset _ _)
  have r : (∏ i ∈ l,Z e i) * (∏ i ∈ t,H e i) =
      (∏ i ∈ s,H e i) * (∏ i ∈ l,V e i) := by
    rw [← prod_filter_mul_prod_filter_not s (fun i => i<x) (H e)]
    change (∏ i ∈ l,Z e i) * (∏ i ∈ t,H e i) =
      ((∏ i ∈ l,H e i)*(∏ i ∈ t,H e i)) * (∏ i ∈ l,V e i)
    have z : (∏ i ∈ l,Z e i) = (∏ i ∈ l,H e i)*(∏ i ∈ l,V e i) := by
      simp only [Z,scale,H,V,prod_mul_distrib]
    rw [z]
    ring
  change x ≤ K * (∏ i ∈ l,V e i)
  apply g.trans
  rw [mul_assoc t.card, mul_assoc C, r,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C card)).trans k)

end ManyRegular

/- Separation of the exceptional prime power from all completed geometric factors. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma scale_cost {p h L u j a b x : ℕ} (hu : u*(a*b) ≤ p^2) (hx : x ≤ p^L)
    (hj : 2*j ≤ p) :
    j * (2*h*(p-1)^2*u*(a*x)) * b ≤ h*p^(L+5) := by
  calc
    _ = h*((2*j)*(p-1)^2*(u*(a*b))*x) := by ring
    _ ≤ h*(p*p^2*p^2*p^L) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hj
        (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)) hu) hx)
    _ = _ := by rw [pow_add p L]; ring

lemma partial_product {p : ℕ} {e : ℕ → ℕ} {s : Finset ℕ} (l : ∀ i ∈ s, i<p) :
    (∏ i ∈ s, V e i) ≤ p^(∑ i ∈ s,e i) := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => Nat.pow_le_pow_left (l i hi).le _)

lemma s_factor {s : Finset ℕ} {e : ℕ → ℕ} :
    (∏ i ∈ s,Z e i) = (∏ i ∈ s,H e i)*(∏ i ∈ s,V e i) := by
  simp only [Z,scale,H,V,prod_mul_distrib]

lemma separation {s : Finset ℕ} {e : ℕ → ℕ} {p r f : ℕ}
    (a : Regular s e) (ht : 3 ∈ s) (hc : 4 ≤ s.card) (hr : p ≤ r+1) (hf : 2 ≤ f)
    (w : (∏ x ∈ s, M e x)*(f+1) ≤ (p-1)*(∏ x ∈ s, G e x))
    (z : Touch p r (∏ x ∈ s, M e x) (∏ x ∈ s,G e x) (∏ x ∈ s,Z e x) f) :
    3*(∏ x ∈ s,G e x)^2 < p^r := by
  let l := s.filter fun x => x<p
  let t := s.filter fun x => ¬ x<p
  let L := ∑ x ∈ l, e x
  let T := ∏ x ∈ t, H e x
  let K := (r+1)*p^(L+5)
  have b : Regular l e := a.sub (filter_subset _ _)
  have c : Regular t e := a.sub (filter_subset _ _)
  have n : t.card ≤ s.card := card_le_card (filter_subset _ _)
  have part (F : ℕ → ℕ) : (∏ x ∈ s,F x) = (∏ x ∈ l,F x)*(∏ x ∈ t,F x) :=
    (prod_filter_mul_prod_filter_not s (fun x => x<p) F).symm
  have hp := a.pressure ht hc (by omega) w
  have low := three_below a ht hp hr hf z
  have cost : 2*T*(L+7) ≤ p-1 := cost_split a ht hp low (by omega) w
  have u := total_price a (by omega) w
  have exp := power_charge (by omega) hr c.pos.2.2.2.2 cost
  have h : (∏ i ∈ l,V e i) ≤ p^L :=
    partial_product (fun i hi => (mem_filter.mp hi).2)
  rw [part] at u
  have k : t.card*(2*(r+1)*(p-1)^2*(f+1)*(∏ i ∈ l,Z e i))*(∏ i ∈ t,H e i) ≤ K := by
    rw [s_factor]
    exact scale_cost u h (by omega)
  have sat : Equation s e (p*((r+1)*(p-1)-1)*(f+1)) (p*(p-1))
      (2*(r+1)*(p-1)^2*(f+1)) := by
    unfold Equation
    simpa only [Touch,mul_assoc,mul_left_comm,mul_comm] using z
  have ap : 0 < p*((r+1)*(p-1)-1)*(f+1) := by
    have d : 2 ≤ (r+1)*(p-1) := Nat.mul_le_mul (show 1 ≤ r+1 by omega) (show 2 ≤ p-1 by omega)
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have big : K*(∏ i ∈ t,V e i) ≤ K^T :=
    Equation.ordered c (Nat.mul_pos ap b.pos.2.2.2.1) (sat.cut (fun i => i<p)) k
  have short : ((∏ x ∈ l,H e x)*(∏ x ∈ t,H e x))*(∏ x ∈ l,V e x) ≤ K := by
    have m : (∏ x ∈ l,H e x)*(∏ x ∈ t,H e x) ≤ p^2 :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos f)).trans u
    apply (Nat.mul_le_mul m h).trans
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have ub : (∏ x ∈ s,G e x) ≤ K^T := by
    have v := prod_le_prod (s:=s) (fun _ _ => Nat.zero_le _) (fun i hi => (a.base hi).2.2.1)
    rw [s_factor,part (H e),part (V e),← mul_assoc] at v
    exact v.trans ((Nat.mul_le_mul_right _ short).trans big)
  rw [show (r+1)-1=r by omega] at exp
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ub 2))
  rw [← pow_mul,mul_comm T 2]
  exact exp

end ManyRegular

/- A saturated threshold needs at least four completed bases, independently of the size of the support. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma head_three {s : Finset ℕ} {t : ℕ} (h : 4 ≤ s.card)
    (lo : (s.filter fun x => x<t).card ≤ 3) :
    ∃ (a b c : ℕ) (u : Finset ℕ), a < b ∧ b < c ∧ a ∈ s ∧ b ∈ s ∧ c ∈ s ∧
      u ⊆ s ∧ u.Nonempty ∧ (∀ x ∈ u, t ≤ x) ∧
      ∀ F : ℕ → ℕ, (∏ x ∈ s,F x)=F a*F b*F c*(∏ x ∈ u,F x) := by
  obtain ⟨a,u,ha,w,hu,am⟩ := pop (k:=s.card-1) (show s.card=s.card-1+1 by omega)
  obtain ⟨b,v,hb,z,hv,bm⟩ := pop (k:=u.card-1) (show u.card=u.card-1+1 by omega)
  obtain ⟨c,r,hc,y,hr,cm⟩ := pop (k:=v.card-1) (show v.card=v.card-1+1 by omega)
  have ab := am b (by rw [z];simp)
  have bc := bm c (by rw [y];simp)
  have full : s = insert a (insert b (insert c r)) := by rw [w,z,y]
  have sub : r ⊆ s := by
    intro x hx
    rw [full]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hx))
  refine ⟨a,b,c,r,ab,bc,by rw [full];simp,by rw [full];simp,by rw [full];simp,sub,
    card_pos.mp (by omega),?_,?_⟩
  · intro x hx
    by_contra! less
    have d := cm x hx
    have part : ({a,b,c,x} : Finset ℕ) ⊆ s.filter (fun i => i<t) := by
      intro i hi
      rw [mem_filter]
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl
      · exact ⟨by rw [full];simp,by omega⟩
      · exact ⟨by rw [full];simp,by omega⟩
      · exact ⟨by rw [full];simp,by omega⟩
      exact ⟨sub hx,less⟩
    have n : ({a,b,c,x} : Finset ℕ).card=4 := by
      rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;>
        simp <;> omega
    have := card_le_card part
    omega
  intro F
  rw [w,prod_insert ha,z,prod_insert hb,y,prod_insert hc]
  simp only [mul_assoc]

lemma later_values {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ} (a : Regular s e)
    (n : s.Nonempty) (l : ∀ i ∈ s,t ≤ i) :
    2 ≤ (∏ i ∈ s,H e i) ∧
    (∏ i ∈ s, nearW i (e i) t) = (∏ i ∈ s,H e i) ∧
    (∏ i ∈ s, nearG i (e i) t) = 1 ∧
    (∏ i ∈ s, fee i (e i) t) = ∏ i ∈ s,H e i := by
  obtain ⟨x,hx⟩ := n
  refine ⟨?_,prod_congr rfl fun i hi => if_pos (l i hi),
    prod_eq_one fun i hi => if_pos (l i hi),prod_congr rfl fun i hi => if_pos (l i hi)⟩
  rw [← mul_prod_erase s (H e) hx]
  have b := a.sub (erase_subset x s)
  have j := (a x hx).2.2.1
  exact le_trans (show 2 ≤ H e x by unfold H;omega) (Nat.le_mul_of_pos_right _ b.pos.2.2.2.2)

structure Frame (s : Finset ℕ) (e : ℕ → ℕ) (p r t : ℕ) : Prop where
  many : 4 ≤ s.card
  bases : Regular s e
  prime : p.Prime
  low : 3 ≤ p
  cut : p<t
  high : p ≤ r+1
  outer : ∀ i ∈ s, Outer i (e i) t
  price : (∏ i ∈ s, nearW i (e i) t) ≤ (p-1)*(∏ i ∈ s, nearG i (e i) t)
  equal : p*((r+1)*(p-1)-1)*(∏ i ∈ s,nearW i (e i) t) +
    p*(p-1)*(∏ i ∈ s,nearG i (e i) t)=2*((r+1)*(p-1)^2*(∏ i ∈ s,fee i (e i) t))

set_option maxHeartbeats 850000 in
lemma Frame.four {s : Finset ℕ} {e : ℕ → ℕ} {p r t : ℕ} (h : Frame s e p r t) :
    4 ≤ (s.filter fun i => i<t).card := by
  by_contra! lo
  obtain ⟨a,b,c,u,ab,bc,ha,hb,hc,sub,n,l,row⟩ := head_three (t:=t) h.many (by omega)
  obtain ⟨dp,y,x,z⟩ := later_values (h.bases.sub sub) n l
  have w := h.price
  have v := h.equal
  rw [row,row] at w
  rw [row,row,row] at v
  rw [x,y,mul_one] at w
  rw [x,y,z,mul_one] at v
  exact future resolved (h.outer a ha) (h.outer b hb) (h.outer c hc) ab bc
    (h.bases a ha).2.1 (h.bases b hb).2.1 (h.bases c hc).2.1
    (h.bases c hc).1 h.prime h.high dp w v

end ManyRegular

/- An exact and a limiting equation cannot agree with fewer than two later primes. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


def Middle (s : Finset ℕ) (e : ℕ → ℕ) (p r : ℕ) :=
  moment p (r+1)*(∏ x ∈ s,M e x) + geom p (r+1)*(∏ x ∈ s,G e x) =
    2*(scale p r*(∏ x ∈ s,Z e x))

lemma Frame.after_nonempty {s : Finset ℕ} {e : ℕ → ℕ} {p r t : ℕ}
    (h : Frame s e p r t) (away : (∏ x ∈ s,M e x) ≠ (p-1)*(∏ x ∈ s,G e x))
    (eq : Middle s e p r) :
    (s.filter fun i => ¬i<t).Nonempty := by
  by_contra z
  have early (i : ℕ) (hi : i ∈ s) := (h.outer i hi).early
    (by by_contra v;exact z ⟨i,mem_filter.mpr ⟨hi,v⟩⟩)
  apply no_single h.low away _ eq
  have sat := h.equal
  rw [prod_congr (s₁:=s) (s₂:=s) rfl (fun i hi => (early i hi).1),
    prod_congr (s₁:=s) (s₂:=s) rfl (fun i hi => (early i hi).2.1),
    prod_congr (s₁:=s) (s₂:=s) rfl (fun i hi => (early i hi).2.2)] at sat
  exact sat

lemma Frame.limits {s : Finset ℕ} {e : ℕ → ℕ} {p r t : ℕ}
    (h : Frame s e p r t) (n : (s.filter fun i => ¬i<t).Nonempty) :
    let l := s.filter fun i => i<t
    let u := s.filter fun i => ¬i<t
    let D := ∏ i ∈ u,H e i
    3 ≤ D ∧ (∏ x ∈ l,M e x)*D ≤ (p-1)*(∏ x ∈ l,G e x) ∧
    Touch p r (∏ x ∈ l,M e x) (∏ x ∈ l,G e x) (∏ x ∈ l,Z e x) (D-1) := by
  intro l u D
  have a : Regular u e := h.bases.sub (filter_subset _ _)
  have f (i : ℕ) (hi : i ∈ u) : t ≤ i := le_of_not_gt (mem_filter.mp hi).2
  obtain ⟨_,u1,u2,u3⟩ := later_values a n f
  have part (F : ℕ → ℕ) : (∏ x ∈ s,F x) = (∏ x ∈ l,F x)*(∏ x ∈ u,F x) :=
    (prod_filter_mul_prod_filter_not s (fun i => i<t) F).symm
  have early (i : ℕ) (hi : i ∈ l) :=
    (h.outer i (mem_filter.mp hi).1).early (mem_filter.mp hi).2
  have e1 : (∏ i ∈ l, nearW i (e i) t) = ∏ i ∈ l,M e i :=
    prod_congr rfl fun i hi => (early i hi).1
  have e2 : (∏ i ∈ l, nearG i (e i) t) = ∏ i ∈ l,G e i :=
    prod_congr rfl fun i hi => (early i hi).2.1
  have e3 : (∏ i ∈ l, fee i (e i) t) = ∏ i ∈ l,Z e i :=
    prod_congr rfl fun i hi => (early i hi).2.2
  have dp : 3 ≤ D := by
    obtain ⟨i,hi⟩ := (show u.Nonempty from n)
    have v := f i hi
    have j := (a i hi).2.2.2 (by have := h.low;have := h.cut;omega)
    unfold D
    rw [← mul_prod_erase _ _ hi]
    have b := a.sub (erase_subset i u)
    exact le_trans (show 3 ≤ H e i by unfold H;omega) (Nat.le_mul_of_pos_right _ b.pos.2.2.2.2)
  have w := h.price
  have sat := h.equal
  rw [part,part] at w
  rw [part,part,part] at sat
  rw [u1,u2,mul_one,e1,e2] at w
  rw [u1,u2,u3,mul_one,e1,e2,e3] at sat
  refine ⟨dp,w,?_⟩
  unfold Touch
  rw [Nat.sub_add_cancel (by omega : 1 ≤ D)]
  simpa only [D,mul_assoc] using sat

set_option maxHeartbeats 850000 in
lemma Frame.after_two {s : Finset ℕ} {e : ℕ → ℕ} {p r t : ℕ}
    (h : Frame s e p r t) (three : p=3 ∨ 3 ∈ s)
    (away : (∏ x ∈ s,M e x) ≠ (p-1)*(∏ x ∈ s,G e x))
    (eq : Middle s e p r) :
    let l := s.filter fun i => i<t
    let u := s.filter fun i => ¬i<t
    3 ∈ l ∧ 16*l.card+25 ≤ p-1 ∧ 3*(∏ x ∈ l,G e x)^2 < p^r ∧ 2 ≤ u.card := by
  intro l u
  have n : u.Nonempty := h.after_nonempty away eq
  have a : Regular l e := h.bases.sub (filter_subset _ _)
  let D := ∏ i ∈ u,H e i
  have f (i : ℕ) (hi : i ∈ u) : t ≤ i := le_of_not_gt (mem_filter.mp hi).2
  obtain ⟨dp,w,sat⟩ := h.limits n
  have lt : 3 ≤ D := dp
  have hp : 3 ≤ p-1 := by
    apply Nat.le_of_mul_le_mul_right _ a.pos.2.1
    have g := prod_le_prod (s:=l) (fun _ _ => Nat.zero_le _)
      (fun i hi => (a.base hi).2.2.1.trans (a.base hi).2.2.2.le)
    exact (Nat.mul_le_mul lt g).trans ((mul_comm _ _).le.trans w)
  have ht : 3 ∈ l := mem_filter.mpr ⟨three.resolve_left (by omega),by have := h.cut;omega⟩
  have c := a.pressure ht h.four lt w
  have sep := separation a ht h.four h.high (show 2 ≤ D-1 by omega)
    (by rw [Nat.sub_add_cancel (show 1 ≤ D by omega)];exact w) sat
  refine ⟨ht,c,sep,?_⟩
  by_contra! low
  obtain ⟨q,hq⟩ := card_eq_one.mp (show u.card=1 by have := card_pos.mpr n;omega)
  have qm : q ∈ u := by rw [hq];simp
  have dq : D-1=e q := by unfold D; rw [hq,prod_singleton];simp [H]
  change Touch p r (∏ x ∈ l,M e x) (∏ x ∈ l,G e x) (∏ x ∈ l,Z e x) (D-1) at sat
  rw [dq] at sat
  have fq : 2 ≤ e q := dq ▸ (show 2 ≤ D-1 by omega)
  have tq := f q qm
  have pl : 36 ≤ p := by have v : 4 ≤ l.card := h.four;omega
  apply no_tail pl (show 3 ≤ q by have := h.cut;omega) h.high fq
    a.pos.2.2.2.1 a.pos.2.1 sep sat
  have part (F : ℕ → ℕ) : (∏ x ∈ s,F x) = (∏ x ∈ l,F x)*F q := by
    rw [← prod_filter_mul_prod_filter_not s (fun i => i<t) F]
    change (∏ x ∈ l,F x)*(∏ x ∈ u,F x) = _
    rw [hq,prod_singleton]
  unfold Middle at eq
  rw [part,part,part] at eq
  simpa only [Last,M,G,Z,mul_assoc,mul_left_comm,mul_comm] using eq

end ManyRegular

/- Necessary conditions for a saturated level on an arbitrary number of odd primes. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma nine_price {s : Finset ℕ} {e : ℕ → ℕ} {p u : ℕ} (a : Regular s e)
    (ht : 3 ∈ s) (hc : 4 ≤ s.card) (hu : 9 ≤ u)
    (w : (∏ x ∈ s, M e x)*u ≤ (p-1)*(∏ x ∈ s, G e x)) :
    282 ≤ p := by
  let t := s.erase 3
  have b : Regular t e := a.sub (erase_subset 3 s)
  have h : t.card+1=s.card := card_erase_add_one ht
  have g : 3 * G e 3 ≤ 2*M e 3 := by
    have r := (local_ratio (a.low ht) (a 3 ht).2.2.1).1
    have j := Nat.mul_le_mul_right (geom 3 (e 3+1)) (show 6 ≤ 3*(e 3+1) by have := (a 3 ht).2.2.1;omega)
    unfold G M
    linarith only [r,j]
  have z := b.base_pressure (notMem_erase _ _)
  have ratio (d : ℕ) (l : 3 ≤ d) : 1331*4^d ≤ 64*11^d := by
    induction d,l using Nat.le_induction with
    | base => decide
    | succ n h ih =>
      rw [pow_succ,pow_succ]
      linarith only [ih,Nat.zero_le (11^n)]
  have z' : 1331*(∏ x ∈ t,G e x) ≤ 64*(∏ x ∈ t,M e x) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^t.card by positivity)
    linarith only [z,Nat.mul_le_mul_right (∏ x ∈ t, G e x) (ratio t.card (by omega))]
  rw [← mul_prod_erase s (M e) ht,← mul_prod_erase s (G e) ht] at w
  have n := (a.base ht).1.trans (a.base ht).2.1
  have r := Nat.mul_le_mul (Nat.mul_le_mul g z') hu
  change M e 3*(∏ x ∈ t, M e x)*u ≤ (p-1)*(G e 3*(∏ x ∈ t,G e x)) at w
  have m : 35937 ≤ 128*(p-1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos n b.pos.2.1)
    linarith only [w,r]
  omega

lemma many_fees {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e) (l : ∀ i ∈ s, 3 < i)
    (n : 2 ≤ s.card) : 9 ≤ ∏ i ∈ s,H e i := by
  have bound : 3^s.card ≤ ∏ i ∈ s,H e i := by
    have b := prod_le_prod (s:=s) (fun _ _ => Nat.zero_le _)
      (fun i hi => show 3 ≤ H e i by
        have := (a i hi).2.2.2 (l i hi).ne'
        unfold H
        omega)
    simpa only [prod_const] using b
  exact (Nat.pow_le_pow_right (by decide : 0 < 3) n).trans bound

set_option maxHeartbeats 850000 in
theorem exceptional {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hc : 5 ≤ s.card) (three : 3 ∈ s) (g : Regular s e) (h : Away s e) (eq : Exact s e)
    (ht : ∃ x ∈ s, t ≤ x^e x) (lev : Level s e t) :
    7 ≤ s.card ∧ ∃ p ∈ s, 282 ≤ p ∧ p < t ∧ t ≤ p^e p ∧ p ≤ e p+1 ∧
      (∀ i ∈ s.erase p, e i+1 < p) ∧
      let l := (s.erase p).filter fun i => i<t
      let u := (s.erase p).filter fun i => ¬i<t
      3 ∈ l ∧ 4 ≤ l.card ∧ 2 ≤ u.card ∧ 3*(∏ i ∈ l,G e i)^2 < p^e p := by
  obtain ⟨x,hx,xt⟩ := ht
  have thr (i : ℕ) (hi : i ∈ s) := (FiveSingular.size (g i hi).1 (g i hi).2.1).1
  obtain ⟨p,hp,p0,⟨pt,tr⟩,pr,out,w⟩ := exact_cut (s:=s) (e:=e) (t:=t)
    (fun i hi => (g i hi).1.two_le) (fun i hi => (g i hi).1)
    (fun i hi => (g i hi).2.2.1) ⟨x,hx,thr x hx⟩ ⟨x,hx,xt⟩ eq lev
  have card : 4 ≤ (s.erase p).card := by rw [card_erase_of_mem hp];omega
  have z (y : ℕ) (hy : y ∈ s.erase p) : Outer y (e y) t := by
    obtain ⟨p',o,a,_⟩ := g y (mem_erase.mp hy).2
    exact ⟨(FiveSingular.size p' o).1,a,(out y hy).2⟩
  have f : ∀ F : ℕ → ℕ, (∏ i ∈ s, F i)=F p*(∏ i ∈ s.erase p, F i) :=
    fun F => (mul_prod_erase s F hp).symm
  unfold Exact at eq
  unfold Level at lev
  rw [f,f,f] at eq lev
  have u : nearW p (e p) t = p*((e p+1)*(p-1)-1) := by simp [nearW,pt.not_ge,tr]
  have v : nearG p (e p) t = p*(p-1) := by simp [nearG,pt.not_ge,tr]
  have k : fee p (e p) t = (e p+1)*(p-1)^2 := by simp [fee,pt.not_ge,tr]
  rw [u,v,k] at lev
  have a : Frame (s.erase p) e p (e p) t :=
    ⟨card,g.sub (erase_subset _ _),(g p hp).1,p0,pt,pr,z,w,lev⟩
  have h3 : p=3 ∨ 3 ∈ s.erase p := by
    by_cases v : p=3
    · exact .inl v
    exact .inr (mem_erase.mpr ⟨Ne.symm v,three⟩)
  obtain ⟨l3,_,sep,n⟩ := a.after_two h3 (h p hp) eq
  have b := a.four
  obtain ⟨_,u,_⟩ := a.limits (card_pos.mp (by omega))
  have h9 := many_fees (a.bases.sub (filter_subset (fun i => ¬i<t) _))
    (fun i hi => lt_of_lt_of_le (lt_of_le_of_lt p0 pt) (le_of_not_gt (mem_filter.mp hi).2)) n
  have prime := nine_price (a.bases.sub (filter_subset (fun i => i<t) _)) l3 b h9 u
  refine ⟨?_,p,hp,prime,pt,tr,pr,fun i hi => (out i hi).1,l3,b,n,sep⟩
  have size := card_filter_add_card_filter_not (s:=s.erase p) (fun i => i<t)
  have erase := card_erase_add_one hp
  omega

end ManyRegular

/- Finer lower endpoints for a strict division near an integer. -/

namespace FiveSingular
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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

end FiveSingular

/- Fourth-prime separation for positive exponents on the first three primes. Zero upper endpoints denote infinity. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

structure Close (A B Z P v : ℕ) : Prop where
  z : 0 < Z
  v2 : 2 ≤ v
  lo : A*v+B < 2*Z*v
  hi : (2*P-4)*Z*v < P*(A*v+B)

def amount (L K S : ℕ) :=
  max 2 (K/(2*S-L)+1)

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
  have l := a.v2
  unfold amount
  omega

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

def Large (P r i j k v : ℕ) :=
  Close (triple W r i j k) (triple G r i j k) (triple scale r i j k) P v

def outTail (P r a b c x y z : ℕ) :=
  let S := triple den r a b c
  let T := triple den r x y z
  decide (2*S ≤ triple bot r a b c) ||
  decide (P*(triple top r x y z*S*2+triple gtop r a b c*T) ≤ (2*P-4)*S*T*2)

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
      have hu := compare_v band (cover3 hr u w t) (by decide : 0 < 2) (Close.v2 band)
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

def pLimit (r : ℕ) := if r=7 then 2^47 else if r=11 then 2^54 else 2^64

def TailClear (r a b c x y z : ℕ) :=
  ∀ {i j k v : ℕ}, Large (pLimit r) r i j k v →
    Inside a i x → Inside b j y → Inside c k z → False

lemma tCertified {r a b c x y z : ℕ} (hr : 3 ≤ r)
    (test : tailBoxes (pLimit r) r 72 a b c x y z = true) : TailClear r a b c x y z := by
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


end FourLimit

/- Unbounded exponent intervals for third prime 7. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear7_1 : TailClear 7 1 1 1 3 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear7_2 : TailClear 7 4 1 1 0 3 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear7_3 : TailClear 7 4 4 1 9 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear7_4 : TailClear 7 10 4 1 0 0 0 :=
  tCertified (by decide) (by decide +kernel)

end FourLimit

/- Join every exponent interval for third prime 7. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 6000 in
lemma all7 : TailClear 7 1 1 1 0 0 0 :=
  (tMergeA (s:=3) tClear7_1 (tMergeB (s:=3) tClear7_2 (tMergeA (s:=9) tClear7_3 tClear7_4)))

end FourLimit

/- Unbounded exponent intervals for third prime 11. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_1 : TailClear 11 1 1 1 3 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_2 : TailClear 11 4 1 1 0 3 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_3 : TailClear 11 4 4 1 9 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_4 : TailClear 11 10 4 1 0 9 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_5 : TailClear 11 10 10 1 0 0 3 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_6 : TailClear 11 10 10 4 13 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_7 : TailClear 11 14 10 4 21 21 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_8 : TailClear 11 14 22 4 21 0 9 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_9 : TailClear 11 14 22 10 21 45 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_10 : TailClear 11 14 46 10 16 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_11 : TailClear 11 17 46 10 21 0 0 :=
  tCertified (by decide) (by decide +kernel)

end FourLimit

/- Unbounded exponent intervals for third prime 11. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_12 : TailClear 11 22 10 4 0 21 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear11_13 : TailClear 11 22 22 4 0 0 0 :=
  tCertified (by decide) (by decide +kernel)

end FourLimit

/- Join every exponent interval for third prime 11. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 6000 in
lemma all11 : TailClear 11 1 1 1 0 0 0 :=
  (tMergeA (s:=3) tClear11_1 (tMergeB (s:=3) tClear11_2 (tMergeA (s:=9) tClear11_3 (tMergeB (s:=9) tClear11_4 (tMergeC (s:=3) tClear11_5 (tMergeA (s:=21) (tMergeA (s:=13) tClear11_6 (tMergeB (s:=21) tClear11_7 (tMergeC (s:=9) tClear11_8 (tMergeB (s:=45) tClear11_9 (tMergeA (s:=16) tClear11_10 tClear11_11))))) (tMergeB (s:=21) tClear11_12 tClear11_13)))))))

end FourLimit

/- Unbounded exponent intervals for third prime 13. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_1 : TailClear 13 1 1 1 3 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_2 : TailClear 13 4 1 1 0 3 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_3 : TailClear 13 4 4 1 9 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_4 : TailClear 13 10 4 1 0 9 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_5 : TailClear 13 10 10 1 21 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_6 : TailClear 13 22 10 1 0 0 3 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_7 : TailClear 13 22 10 4 45 21 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_8 : TailClear 13 46 10 4 0 21 9 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_9 : TailClear 13 46 10 10 0 13 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_10 : TailClear 13 46 14 10 93 21 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_11 : TailClear 13 94 14 10 0 21 21 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_12 : TailClear 13 94 14 22 189 16 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_13 : TailClear 13 190 14 22 0 16 45 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_14 : TailClear 13 190 14 46 381 16 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_15 : TailClear 13 382 14 46 0 14 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_16 : TailClear 13 382 15 46 0 16 93 :=
  tCertified (by decide) (by decide +kernel)

end FourLimit

/- Unbounded exponent intervals for third prime 13. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_17 : TailClear 13 382 15 94 765 16 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_18 : TailClear 13 766 15 94 0 15 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_19 : TailClear 13 766 16 94 0 16 189 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_20 : TailClear 13 766 16 190 0 16 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_21 : TailClear 13 94 17 22 189 21 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_22 : TailClear 13 190 17 22 0 21 45 :=
  tCertified (by decide) (by decide +kernel)

end FourLimit

/- Unbounded exponent intervals for third prime 13. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_23 : TailClear 13 190 17 46 0 21 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_24 : TailClear 13 22 22 4 45 0 9 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_25 : TailClear 13 22 22 10 29 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_26 : TailClear 13 30 22 10 45 45 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_27 : TailClear 13 30 46 10 45 0 21 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_28 : TailClear 13 30 46 22 45 93 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_29 : TailClear 13 30 94 22 36 0 45 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_30 : TailClear 13 30 94 46 36 189 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_31 : TailClear 13 30 190 46 32 0 93 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_32 : TailClear 13 30 190 94 32 381 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_33 : TailClear 13 30 382 94 30 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_34 : TailClear 13 31 382 94 32 0 189 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_35 : TailClear 13 31 382 190 32 765 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_36 : TailClear 13 31 766 190 31 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_37 : TailClear 13 32 766 190 32 0 381 :=
  tCertified (by decide) (by decide +kernel)

end FourLimit

/- Unbounded exponent intervals for third prime 13. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_38 : TailClear 13 32 766 382 32 1533 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_39 : TailClear 13 32 1534 382 32 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_40 : TailClear 13 33 190 46 36 0 93 :=
  tCertified (by decide) (by decide +kernel)

end FourLimit

/- Unbounded exponent intervals for third prime 13. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_41 : TailClear 13 33 190 94 36 381 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_42 : TailClear 13 33 382 94 36 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_43 : TailClear 13 37 94 22 45 0 0 :=
  tCertified (by decide) (by decide +kernel)

end FourLimit

/- Unbounded exponent intervals for third prime 13. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_44 : TailClear 13 46 22 4 0 45 9 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_45 : TailClear 13 46 46 4 93 0 9 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_46 : TailClear 13 94 46 4 0 0 5 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_47 : TailClear 13 94 46 6 0 93 9 :=
  tCertified (by decide) (by decide +kernel)

end FourLimit

/- Unbounded exponent intervals for third prime 13. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_48 : TailClear 13 94 94 6 0 0 9 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_49 : TailClear 13 46 22 10 93 45 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_50 : TailClear 13 94 22 10 0 45 21 :=
  tCertified (by decide) (by decide +kernel)

end FourLimit

/- Unbounded exponent intervals for third prime 13. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_51 : TailClear 13 94 22 22 0 45 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_52 : TailClear 13 46 46 10 93 0 21 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_53 : TailClear 13 46 46 22 93 0 0 :=
  tCertified (by decide) (by decide +kernel)

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 9000 in
lemma tClear13_54 : TailClear 13 94 46 10 0 0 0 :=
  tCertified (by decide) (by decide +kernel)

end FourLimit

/- Join every exponent interval for third prime 13. -/

namespace FourLimit
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 6000 in
lemma all13 : TailClear 13 1 1 1 0 0 0 :=
  (tMergeA (s:=3) tClear13_1 (tMergeB (s:=3) tClear13_2 (tMergeA (s:=9) tClear13_3 (tMergeB (s:=9) tClear13_4 (tMergeA (s:=21) tClear13_5 (tMergeC (s:=3) tClear13_6 (tMergeB (s:=21) (tMergeA (s:=45) tClear13_7 (tMergeC (s:=9) tClear13_8 (tMergeB (s:=13) tClear13_9 (tMergeA (s:=93) tClear13_10 (tMergeC (s:=21) tClear13_11 (tMergeB (s:=16) (tMergeA (s:=189) tClear13_12 (tMergeC (s:=45) tClear13_13 (tMergeA (s:=381) tClear13_14 (tMergeB (s:=14) tClear13_15 (tMergeC (s:=93) tClear13_16 (tMergeA (s:=765) tClear13_17 (tMergeB (s:=15) tClear13_18 (tMergeC (s:=189) tClear13_19 tClear13_20)))))))) (tMergeA (s:=189) tClear13_21 (tMergeC (s:=45) tClear13_22 tClear13_23)))))))) (tMergeA (s:=45) (tMergeC (s:=9) tClear13_24 (tMergeA (s:=29) tClear13_25 (tMergeB (s:=45) tClear13_26 (tMergeC (s:=21) tClear13_27 (tMergeB (s:=93) tClear13_28 (tMergeA (s:=36) (tMergeC (s:=45) tClear13_29 (tMergeB (s:=189) tClear13_30 (tMergeA (s:=32) (tMergeC (s:=93) tClear13_31 (tMergeB (s:=381) tClear13_32 (tMergeA (s:=30) tClear13_33 (tMergeC (s:=189) tClear13_34 (tMergeB (s:=765) tClear13_35 (tMergeA (s:=31) tClear13_36 (tMergeC (s:=381) tClear13_37 (tMergeB (s:=1533) tClear13_38 tClear13_39)))))))) (tMergeC (s:=93) tClear13_40 (tMergeB (s:=381) tClear13_41 tClear13_42))))) tClear13_43)))))) (tMergeC (s:=9) (tMergeB (s:=45) tClear13_44 (tMergeA (s:=93) tClear13_45 (tMergeC (s:=5) tClear13_46 (tMergeB (s:=93) tClear13_47 tClear13_48)))) (tMergeB (s:=45) (tMergeA (s:=93) tClear13_49 (tMergeC (s:=21) tClear13_50 tClear13_51)) (tMergeA (s:=93) (tMergeC (s:=21) tClear13_52 tClear13_53) tClear13_54)))))))))))

end FourLimit

/- A gap for an unrestricted nonempty remaining block of odd primes. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma compare_base {x i p : ℕ} (low : 3 ≤ x) (hi : 0 < i) (px : p ≤ x) :
    p*moment x (i+1) + geom x (i+1) ≤ p*scale x i + moment x (i+1) ∧
    p*geom x (i+1) ≤ p*x^i + geom x (i+1) := by
  obtain ⟨g,m⟩ := telescoping low i
  obtain ⟨a,b,_⟩ := coarse low hi
  have v := Nat.sub_add_cancel (show 1 ≤ x by omega)
  have w := Nat.sub_add_cancel px
  constructor
  · linarith only [m,Nat.mul_le_mul_left (x-p) a.le,congrArg (fun y => y*moment x (i+1)) v,
      congrArg (fun y => y*moment x (i+1)) w,congrArg (fun y => y*scale x i) w]
  linarith only [g,Nat.mul_le_mul_left (x-p) b.le,congrArg (fun y => y*geom x (i+1)) v,
    congrArg (fun y => y*geom x (i+1)) w,congrArg (fun y => y*x^i) w]

set_option maxHeartbeats 820000 in
lemma unrestricted_tail {s : Finset ℕ} {e : ℕ → ℕ} {A B C p : ℕ}
    (a : Good s e) (l : ∀ i ∈ s, p ≤ i) (n : s.Nonempty) (ap : 0 < A)
    (eq : A*(∏ i ∈ s,M e i)+B*(∏ i ∈ s,G e i) = 2*(C*(∏ i ∈ s,Z e i))) :
    let v := ∏ i ∈ s,H e i
    2 ≤ v ∧ A*v+B < 2*C*v ∧ p*(2*C*v) ≤ p*(A*v+B)+s.card*(2*C*v) := by
  intro v
  obtain ⟨x,hx⟩ := n
  have base (i : ℕ) (hi : i ∈ s) := (FiveSingular.size (a i hi).1 (a i hi).2.1).1
  have pos (i : ℕ) (hi : i ∈ s) : 0 < V e i :=
    Nat.pow_pos (by have := base i hi;omega)
  have orig (i : ℕ) (hi : i ∈ s) :
      Z e i < M e i ∧ V e i < G e i ∧ G e i ≤ Z e i := coarse (base i hi) (a i hi).2.2
  have cmp : (∏ i ∈ s,Z e i) < ∏ i ∈ s,M e i :=
    prod_lt_prod (fun i hi => (pos i hi).trans_le ((orig i hi).2.1.le.trans (orig i hi).2.2))
      (fun i hi => (orig i hi).1.le) ⟨x,hx,(orig x hx).1⟩
  have g : (∏ i ∈ s,V e i) ≤ ∏ i ∈ s,G e i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => (orig i hi).2.1.le)
  have scale_product : (∏ i ∈ s,Z e i) = v*(∏ i ∈ s,V e i) := by
    simp only [v,Z,scale,H,V,prod_mul_distrib]
  have m := sum_error s (M e) (Z e) (M e) p
    (fun i hi => ⟨le_rfl,(orig i hi).1.le,(Nat.le_add_right _ _).trans
      (compare_base (base i hi) (a i hi).2.2 (l i hi)).1⟩)
  have u := sum_error s (G e) (V e) (G e) p
    (fun i hi => ⟨le_rfl,(orig i hi).2.1.le,(compare_base (base i hi) (a i hi).2.2 (l i hi)).2⟩)
  rw [scale_product] at eq m cmp
  refine ⟨?_,?_,?_⟩
  · unfold v
    rw [← mul_prod_erase s (H e) hx]
    have j := (a x hx).2.2
    exact (show 2 ≤ H e x by unfold H;omega).trans (Nat.le_mul_of_pos_right _ (tau_pos _ e))
  · apply Nat.lt_of_mul_lt_mul_right (a:=(∏ i ∈ s,V e i))
    linarith only [eq,Nat.mul_lt_mul_of_pos_left cmp ap,Nat.mul_le_mul_left B g]
  apply Nat.le_of_mul_le_mul_right _ (prod_pos pos)
  linarith only [Nat.mul_le_mul_left A m,Nat.mul_le_mul_left B u,
    congrArg (fun y => p*y) eq,congrArg (fun y => s.card*y) eq]

end ManyRegular

/- Linear bounds on the second and third primes and on the fourth prime outside the three dense triples. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma price_one {x i v : ℕ} (h : 3 ≤ x) (hi : 0 < i) (hv : 2 ≤ v) :
    2*(moment x (i+1)*v+geom x (i+1)) ≤ 3*(scale x i*v) := by
  have cmp := (compare_base h hi (show 3 ≤ x from h)).1
  linarith only [Nat.mul_le_mul_right v cmp,Nat.mul_le_mul_right (geom x (i+1)) hv]

lemma increase {u w b i m v A B Z : ℕ}
    (h : u*(A*v+B) ≤ w*(Z*v)) (hb : m+1 ≤ b) (hi : 0 < i) (m2 : 2 ≤ m) :
    (u*m)*(A*moment b (i+1)*v+B*geom b (i+1)) ≤ (w*(m+1))*(Z*scale b i*v) := by
  have c := (compare_base (show 3 ≤ b by omega) hi hb).1
  have z : m*moment b (i+1) ≤ (m+1)*scale b i := by
    linarith only [c,Nat.zero_le (geom b (i+1))]
  have y := coarse (by omega : 3 ≤ b) hi
  have g : geom b (i+1) ≤ moment b (i+1) := y.2.2.trans y.1.le
  linarith only [Nat.mul_le_mul h z,Nat.mul_le_mul_left (u*m*B) g]

lemma price_two {a b i j v : ℕ} (ha : 3 ≤ a) (hb : 5 ≤ b)
    (hi : 0 < i) (hj : 0 < j) (hv : 2 ≤ v) :
    8*(moment a (i+1)*moment b (j+1)*v+geom a (i+1)*geom b (j+1)) ≤
      15*(scale a i*scale b j*v) :=
  increase (price_one ha hi hv) (m:=4) hb hj (by decide)

lemma price_three {a b c i j k v : ℕ} (ha : 3 ≤ a) (hb : 5 ≤ b)
    (tc : 17 ≤ c ∨ 7 ≤ b ∧ 11 ≤ c)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hv : 2 ≤ v) :
    128*(moment a (i+1)*moment b (j+1)*moment c (k+1)*v+
      geom a (i+1)*geom b (j+1)*geom c (k+1)) ≤
      255*(scale a i*scale b j*scale c k*v) := by
  rcases tc with l|⟨b7,c11⟩
  · exact increase (price_two ha hb hi hj hv) (m:=16) l hk (by decide)
  have f := increase (price_one ha hi hv) (m:=6) b7 hj (by decide)
  have g := increase f (m:=10) c11 hk (by decide)
  linarith only [g,Nat.zero_le (scale a i*scale b j*scale c k*v)]

lemma linear {A B Z p m v r d : ℕ} (P : 0 < Z) (V : 0 < v)
    (z : p*(2*Z*v) ≤ p*(A*v+B) + m*(2*Z*v))
    (h : r*(A*v+B) ≤ d*(Z*v)) (e : d+1 = 2*r) :
    p ≤ 2*r*m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos P V)
  linarith only [Nat.mul_le_mul_left r z,Nat.mul_le_mul_left p h,
    congrArg (fun y => p*y*(Z*v)) e]

lemma linear_fine {A B Z p m v P : ℕ} (zp : 0 < Z) (vp : 0 < v)
    (z : p*(2*Z*v) ≤ p*(A*v+B) + m*(2*Z*v)) (hp : 2 ≤ P)
    (h : P*(A*v+B) ≤ (2*P-4)*Z*v) : 2*p ≤ P*m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos zp vp)
  linarith only [Nat.mul_le_mul_left P z,Nat.mul_le_mul_left p h,
    congrArg (fun y => p*y*(Z*v)) (Nat.sub_add_cancel (show 4 ≤ 2*P by omega))]

end ManyRegular

/- A linear bound for the fourth prime of any odd solution on at least four distinct primes. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


def coefficient (b c : ℕ) :=
  if b=5 then (if c=7 then 2^46 else if c=11 then 2^53 else if c=13 then 2^63 else 256)
  else 256

lemma fourth {a b c i j k d m v : ℕ}
    (la : 3 ≤ a) (oa : Odd a) (ab : a < b) (bc : b < c) (bb : b.Prime) (cc : c.Prime)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hv : 2 ≤ v)
    (lo : moment a (i+1)*moment b (j+1)*moment c (k+1)*v+
      geom a (i+1)*geom b (j+1)*geom c (k+1) < 2*(scale a i*scale b j*scale c k)*v)
    (z : d*(2*(scale a i*scale b j*scale c k)*v) ≤
      d*(moment a (i+1)*moment b (j+1)*moment c (k+1)*v+
        geom a (i+1)*geom b (j+1)*geom c (k+1)) + m*(2*(scale a i*scale b j*scale c k)*v)) :
    d ≤ coefficient b c*m := by
  have P : 0 < scale a i*scale b j*scale c k :=
    Nat.mul_pos (Nat.mul_pos (scale_pos la i) (scale_pos (by omega) j)) (scale_pos (by omega) k)
  have V : 0 < v := by omega
  have B : b=5 ∨ 7 ≤ b := by
    have := bb.eq_two_or_odd
    omega
  have C : c=7 ∨ c=11 ∨ c=13 ∨ 17 ≤ c := by
    have y : c ≠ 9 := by intro e;rw [e] at cc;norm_num at cc
    have t : c ≠ 15 := by intro e;rw [e] at cc;norm_num at cc
    have := cc.eq_two_or_odd
    omega
  by_cases dense : b=5 ∧ (c=7 ∨ c=11 ∨ c=13)
  · obtain ⟨rfl,cs⟩ := dense
    have aa : a=3 := by
      obtain ⟨w,ww⟩ := oa
      omega
    subst a
    have test : FourLimit.TailClear c 1 1 1 0 0 0 := by
      rcases cs with rfl|rfl|rfl
      · exact FourLimit.all7
      · exact FourLimit.all11
      exact FourLimit.all13
    have clear : FourLimit.pLimit c*(moment 3 (i+1)*moment 5 (j+1)*moment c (k+1)*v+
          geom 3 (i+1)*geom 5 (j+1)*geom c (k+1)) ≤
        (2*FourLimit.pLimit c-4)*(scale 3 i*scale 5 j*scale c k)*v := by
      by_contra! h
      exact test (i:=i) (j:=j) (k:=k) (v:=v) ⟨P,hv,lo,h⟩
        ⟨by decide,hi,Or.inl rfl⟩ ⟨by decide,hj,Or.inl rfl⟩ ⟨by decide,hk,Or.inl rfl⟩
    have pp : 2 ≤ FourLimit.pLimit c := by
      unfold FourLimit.pLimit
      split_ifs <;> decide
    have e : FourLimit.pLimit c = 2*coefficient 5 c := by
      rcases cs with rfl|rfl|rfl <;> decide
    have r := linear_fine P V z pp clear
    rw [e,mul_assoc] at r
    omega
  have g : coefficient b c = 256 := by
    unfold coefficient
    split_ifs <;> omega
  rw [g]
  exact linear P V z (price_three la (by omega) (by omega) hi hj hk hv) (by decide)

end ManyRegular

/- The four least prime factors of an odd solution have linear bounds in the size of its support. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma smallest {r v p : ℕ} (hr : 4 ≤ r) (hv : 2^r ≤ v)
    (hx : p*(2*v) ≤ p*(v+1)+r*(2*v)) :
    p ≤ 2*r := by
  have cmp (i : ℕ) (hi : 4 ≤ i) : 2*i+1 < 2^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i le ih => rw [pow_succ];omega
  have u := (cmp r hr).trans_le hv
  by_contra! h
  have one : 2*r+1 ≤ p := by omega
  have m := Nat.mul_le_mul_right (v-1) one
  have z := Nat.sub_add_cancel (show 1 ≤ v by omega)
  linarith only [m,hx,u,congrArg (fun y => p*y) z,congrArg (fun y => r*y) z,z]

structure Front (s : Finset ℕ) (a b c d : ℕ) (t : Finset ℕ) : Prop where
  full : s = insert a (insert b (insert c t))
  sub : t ⊆ s
  low : 3 ≤ a
  order1 : a < b
  order2 : b < c
  order3 : c < d
  mem : d ∈ t
  least : ∀ i ∈ t, d ≤ i
  count : t.card+3=s.card
  first : a ≤ 2*s.card
  second : b ≤ 4*(s.card-1)
  third : c ≤ 16*(s.card-2)
  fourth : d ≤ coefficient b c*(s.card-3)

set_option maxHeartbeats 1500000 in
lemma front {s : Finset ℕ} {e : ℕ → ℕ} (hc : 4 ≤ s.card) (g : Good s e) (eq : Exact s e) :
    ∃ (a b c d : ℕ) (t : Finset ℕ), Front s a b c d t := by
  obtain ⟨a,u,ha,w,hu,am⟩ := pop (k:=s.card-1) (show s.card=s.card-1+1 by omega)
  obtain ⟨b,v,hb,z,hv,bm⟩ := pop (k:=u.card-1) (show u.card=u.card-1+1 by omega)
  obtain ⟨c,t,hc',y,ht,cm⟩ := pop (k:=v.card-1) (show v.card=v.card-1+1 by omega)
  obtain ⟨d,hd,dm⟩ := t.exists_min_image (fun x => x) (card_pos.mp (by omega))
  have subu : u ⊆ s := by rw [w];exact subset_insert _ _
  have subv : v ⊆ u := by rw [z];exact subset_insert _ _
  have subt : t ⊆ v := by rw [y];exact subset_insert _ _
  have sub := (subt.trans subv).trans subu
  have ax : a ∈ s := by rw [w];simp
  have bx : b ∈ u := by rw [z];simp
  have cx : c ∈ v := by rw [y];simp
  have ab := am b bx
  have bc := bm c cx
  have cd := cm d hd
  have low (i : ℕ) (hi : i ∈ s) := (FiveSingular.size (g i hi).1 (g i hi).2.1).1
  have ae := (g a ax).2.2
  have be := (g b (subu bx)).2.2
  have ce := (g c (subu (subv cx))).2.2
  have a3 := low a ax
  have b5 := (FiveSingular.size (g b (subu bx)).1 (g b (subu bx)).2.1).2 (by omega)
  have mp (i : ℕ) (hi : i ∈ s) : 0 < M e i :=
    (scale_pos (low i hi) _).trans (coarse (low i hi) (g i hi).2.2).1
  have la (x : ℕ) (hx : x ∈ s) : a ≤ x := by
    rw [w] at hx
    rcases mem_insert.mp hx with rfl|v
    · exact le_rfl
    exact (am _ v).le
  have lb (x : ℕ) (hx : x ∈ u) : b ≤ x := by
    rw [z] at hx
    rcases mem_insert.mp hx with rfl|v
    · exact le_rfl
    exact (bm _ v).le
  have lc (x : ℕ) (hx : x ∈ v) : c ≤ x := by
    rw [y] at hx
    rcases mem_insert.mp hx with rfl|v
    · exact le_rfl
    exact (cm _ v).le
  have eq0 : (∏ x ∈ s,M e x)+(∏ x ∈ s,G e x) = 2*(∏ x ∈ s,Z e x) := eq
  have ar : a ≤ 2*s.card := by
    obtain ⟨_,_,rel⟩ := unrestricted_tail (A:=1) (B:=1) (C:=1) g la ⟨a,ax⟩ (by decide)
      (by simpa only [one_mul] using eq0)
    have bound : 2^s.card ≤ ∏ i ∈ s,H e i := by
      have m := prod_le_prod (s:=s) (fun _ _ => Nat.zero_le _)
        (fun i hi => show 2 ≤ H e i from Nat.succ_le_succ (g i hi).2.2)
      simpa only [prod_const] using m
    apply smallest hc bound
    simpa only [one_mul,mul_one] using rel
  rw [w,prod_insert ha,prod_insert ha,prod_insert ha] at eq0
  have br : b ≤ 4*(s.card-1) := by
    obtain ⟨h,_,rel⟩ := unrestricted_tail (e:=e) (fun i hi => g i (subu hi)) lb ⟨b,bx⟩ (mp a ax) eq0
    rw [← hu]
    exact linear (scale_pos a3 _) (by omega) rel (price_one a3 ae h) (by decide)
  rw [z,prod_insert hb,prod_insert hb,prod_insert hb,← mul_assoc,← mul_assoc,
    ← mul_assoc (Z e a)] at eq0
  have cr : c ≤ 16*(s.card-2) := by
    obtain ⟨h,_,rel⟩ := unrestricted_tail (e:=e) (fun i hi => g i (subu (subv hi))) lc ⟨c,cx⟩
      (Nat.mul_pos (mp a ax) (mp b (subu bx))) eq0
    rw [show s.card-2=v.card by omega]
    exact linear (Nat.mul_pos (scale_pos a3 _) (scale_pos (by omega : 3 ≤ b) _)) (by omega) rel
      (price_two a3 b5 ae be h) (by decide)
  rw [y,prod_insert hc',prod_insert hc',prod_insert hc',← mul_assoc,← mul_assoc,
    ← mul_assoc (Z e a * Z e b)] at eq0
  obtain ⟨h,o,rel⟩ := unrestricted_tail (e:=e) (fun i hi => g i (sub hi)) dm ⟨d,hd⟩
    (Nat.mul_pos (Nat.mul_pos (mp a ax) (mp b (subu bx))) (mp c (subu (subv cx)))) eq0
  refine ⟨a,b,c,d,t,by rw [w,z,y],sub,a3,ab,bc,cd,hd,dm,by omega,ar,br,cr,?_⟩
  rw [show s.card-3=t.card by omega]
  exact fourth a3 (g a ax).2.1 ab bc (g b (subu bx)).1 (g c (subu (subv cx))).1 ae be ce h o rel

end ManyRegular

/- Bounds on the four smallest primes of every odd solution of the original divisor problem. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma original {n : ℕ} (ho : Odd n) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    Good n.primeFactors n.factorization ∧ Exact n.primeFactors n.factorization ∧
    (∏ i ∈ n.primeFactors, i^n.factorization i) = n := by
  have hn := ho.pos.ne'
  have z : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn
  have epos (i : ℕ) (hi : i ∈ n.primeFactors) : 0 < n.factorization i :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (show i ∈ n.factorization.support from by simpa only [Nat.support_factorization] using hi))
  have pr (i : ℕ) (hi : i ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors hi
  have po (i : ℕ) (hi : i ∈ n.primeFactors) := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hi)
  have eq :
      (∏ i ∈ n.primeFactors, ∑ j ∈ range (n.factorization i+1), i^j*(j+1)) +
      (∏ i ∈ n.primeFactors, ∑ j ∈ range (n.factorization i+1), i^j) =
      2*(∏ i ∈ n.primeFactors, (n.factorization i+1)*i^(n.factorization i)) := by
    rw [sum_identity hn ha,prod_mul_distrib,z]
    ring
  exact ⟨fun p hp => ⟨pr p hp,po p hp,epos p hp⟩,eq,z⟩

theorem four_least {n : ℕ} (ho : Odd n) (hc : 4 ≤ n.primeFactors.card)
    (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    let r := n.primeFactors.card
    ∃ (a b c d : ℕ) (u : Finset ℕ), n.primeFactors=insert a (insert b (insert c u)) ∧
      3 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d ∈ u ∧ (∀ i ∈ u,d ≤ i) ∧
      a ≤ 2*r ∧ b ≤ 4*(r-1) ∧ c ≤ 16*(r-2) ∧ d ≤ 2^63*(r-3) ∧
      (b=5 → c=7 → d ≤ 2^46*(r-3)) ∧
      (b=5 → c=11 → d ≤ 2^53*(r-3)) ∧
      (b≠5 ∨ 17 ≤ c → d ≤ 256*(r-3)) := by
  intro r
  obtain ⟨g,eq,_⟩ := original ho ha
  obtain ⟨a,b,c,d,u,h⟩ := front hc g eq
  refine ⟨a,b,c,d,u,h.full,h.low,h.order1,h.order2,h.order3,h.mem,h.least,
    h.first,h.second,h.third,?_,?_,?_,?_⟩
  · have cmp : coefficient b c ≤ 2^63 := by unfold coefficient;split_ifs <;> decide
    exact h.fourth.trans (Nat.mul_le_mul_right _ cmp)
  · rintro rfl rfl
    exact h.fourth
  · rintro rfl rfl
    exact h.fourth
  intro g
  have cmp : coefficient b c=256 := by unfold coefficient;split_ifs <;> omega
  exact h.fourth.trans_eq (congrArg (fun x => x*(r-3)) cmp)

end ManyRegular

/- Ordering all prime powers and only the bases that still need to be bounded. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma joint_events {s u : Finset ℕ} {e : ℕ → ℕ} {k : ℕ} (g : Good s e) (h : u ⊆ s)
    (bound : ∀ t, (∃ i ∈ s, t ≤ V e i) →
      t ≤ k * ((∏ i ∈ s.filter (fun x => V e x < t), V e i) *
        ∏ i ∈ u.filter (fun x => x < t), i^2)) :
    k*((∏ i ∈ s, V e i)*(∏ i ∈ u, i^2)) ≤ k^(2^s.card*3^u.card) := by
  let v : ℕ ⊕ ℕ → ℕ := Sum.elim (V e) id
  let w : ℕ ⊕ ℕ → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)
  have pos (x : ℕ ⊕ ℕ) (hx : x ∈ s.disjSum u) : 0 < v x := by
    rcases mem_disjSum.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact Nat.pow_pos (g i hi).1.pos
    exact (g i (h hi)).1.pos
  have cut (x : ℕ ⊕ ℕ) (hx : x ∈ s.disjSum u) :
      v x ≤ k * ∏ j ∈ (s.disjSum u).filter (fun j => v j < v x), v j ^ w j := by
    have lim : ∃ i ∈ s, v x ≤ V e i := by
      rcases mem_disjSum.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
      · exact ⟨i,hi,le_rfl⟩
      refine ⟨i,h hi,?_⟩
      simpa [v,V] using Nat.pow_le_pow_right (g i (h hi)).1.pos
        (show 1 ≤ e i from (g i (h hi)).2.2)
    simpa [prod_filter,v,w] using! bound (v x) lim
  simpa [v,w] using sorted_bound (s.disjSum u) v w k pos cut

end ManyRegular

/- Charging the primes in a chosen subset only when their bases have been passed. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406057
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


lemma fees {s u : Finset ℕ} {e : ℕ → ℕ} (g : Good s e) (h : u ⊆ s) (t : ℕ) :
    (∏ i ∈ s, fee i (e i) t) ≤
      ((∏ i ∈ s, H e i) * (∏ i ∈ s \ u, (i-1))^2) *
      ((∏ i ∈ s.filter (fun x => V e x < t), V e i) * ∏ i ∈ u.filter (fun x => x<t), i^2) := by
  have eq : u.filter (fun x => x<t) = s.filter (fun x => x ∈ u ∧ x<t) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun a => ⟨h a.1,a⟩,fun a => a.2⟩
  rw [eq,← filter_notMem_eq_sdiff,← prod_pow,prod_filter,prod_filter,prod_filter,
    ← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro i hi
  have l := (FiveSingular.size (g i hi).1 (g i hi).2.1).1
  by_cases a : i ∈ u
  · simpa only [fee,H,V,scale,a,not_true_eq_false,if_false,if_true,true_and,false_and,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using!
      upper_denom l (e i) t
  simpa only [fee,H,V,scale,a,not_true_eq_false,if_false,if_true,true_and,false_and,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using!
    smaller (e:=e i) (t:=t) l

def Strict (s : Finset ℕ) (e : ℕ → ℕ) :=
  ∀ t, (∃ i ∈ s, t ≤ V e i) → ¬ Level s e t

lemma cost {s u : Finset ℕ} {e : ℕ → ℕ} (g : Good s e) (h : u ⊆ s)
    (eq : Exact s e) (strict : Strict s e) :
    let k := 3*s.card*(∏ i ∈ s, H e i)*(∏ i ∈ s \ u, (i-1))^2
    k*((∏ i ∈ s, V e i)*(∏ i ∈ u, i^2)) ≤ k^(2^s.card*3^u.card) := by
  intro k
  apply joint_events g h
  intro t ht
  have b := thresholds.2.1 (s:=s) (e:=e) (t:=t) (fun i hi => (g i hi).1.two_le)
    (fun i hi => (g i hi).2.2) eq (strict t ht)
  exact b.trans ((Nat.mul_le_mul_left (3*s.card) (fees g h t)).trans_eq (by
    simp only [k,mul_assoc]))

end ManyRegular

/- Eliminating the unknown primes from the height estimate. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma intersection_bound {n k c r u : ℕ} (p : 0 < r)
    (ha : k*(n*c) ≤ k^(r*u)) (hb : n ≤ (k*c)^(r-1)) :
    n ≤ k^((r-1)*u) := by
  apply (Nat.pow_le_pow_iff_left p.ne').mp
  calc
    n^r = n*n^(r-1) := by rw [← pow_succ',Nat.sub_add_cancel p]
    _ ≤ (k*c)^(r-1)*n^(r-1) := Nat.mul_le_mul_right _ hb
    _ = (k*(n*c))^(r-1) := by rw [← mul_pow,mul_assoc,mul_comm c n]
    _ ≤ (k^(r*u))^(r-1) := Nat.pow_le_pow_left ha _
    _ = (k^((r-1)*u))^r := by rw [← pow_mul,← pow_mul]; ring

lemma plain {s : Finset ℕ} {e : ℕ → ℕ} (g : Good s e) (hp : 0 < s.card)
    (eq : Exact s e) (strict : Strict s e) :
    (∏ i ∈ s, V e i) ≤ (3*s.card*(∏ i ∈ s, H e i)*(∏ i ∈ s, (i-1))^2)^(2^s.card-1) := by
  have b := cost g (empty_subset s) eq strict
  have a : 0 < ∏ i ∈ s, H e i := tau_pos s e
  have f : 0 < ∏ i ∈ s, (i-1) := prod_pos fun i hi => Nat.sub_pos_of_lt (g i hi).1.one_lt
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*s.card*(∏ i ∈ s, H e i)*(∏ i ∈ s, (i-1))^2 by positivity)
  rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ 2^s.card from Nat.one_le_pow _ _ (by decide))]
  simpa only [sdiff_empty,card_empty,prod_empty,pow_zero,mul_one] using b

theorem height {s u : Finset ℕ} {e : ℕ → ℕ} (g : Good s e) (h : u ⊆ s)
    (hp : 0 < s.card) (eq : Exact s e) (strict : Strict s e) :
    (∏ i ∈ s, V e i) ≤
      (3*s.card*(∏ i ∈ s, H e i)*(∏ i ∈ s \ u, (i-1))^2)^((2^s.card-1)*3^u.card) := by
  apply intersection_bound (by positivity) (cost g h eq strict)
  apply (plain g hp eq strict).trans
  apply Nat.pow_le_pow_left
  rw [← prod_sdiff h (f:=fun i => i-1),mul_pow,← mul_assoc,← prod_pow (s:=u)]
  exact Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _)
    fun i hi => Nat.pow_le_pow_left (Nat.sub_le i 1) _)

end ManyRegular

/- Using the four known bases up front, uniformly in the size of the support. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma Front.pieces {s t : Finset ℕ} {a b c d : ℕ} (f : Front s a b c d t) :
    t.erase d ⊆ s ∧ (t.erase d).card=s.card-4 ∧
    (∏ i ∈ s \ t.erase d, (i-1)) = (a-1)*(b-1)*(c-1)*(d-1) := by
  have ab := f.order1
  have bc := f.order2
  have cd := f.order3
  have n (x : ℕ) (h : x<d) : x ∉ t := fun v => h.not_ge (f.least x v)
  have he : s \ t.erase d = {a,b,c,d} := by
    ext x
    rw [f.full]
    simp only [mem_sdiff,mem_insert,mem_erase,mem_singleton]
    have := f.mem
    have := n a (by omega)
    have := n b (by omega)
    have := n c cd
    grind
  refine ⟨Subset.trans (erase_subset _ _) f.sub,?_,?_⟩
  · rw [card_erase_of_mem f.mem]
    have := f.count
    omega
  rw [he,prod_insert,prod_insert,prod_insert,prod_singleton] <;> simp [mul_assoc] <;> omega

lemma Front.three {s t : Finset ℕ} {a b c d : ℕ} (f : Front s a b c d t) (h : 3 ∈ s) :
    a = 3 := by
  have l := f.low
  have ab := f.order1
  have bc := f.order2
  have cd := f.order3
  rw [f.full,mem_insert,mem_insert,mem_insert] at h
  rcases h with z|z|z|z
  · exact z.symm
  · omega
  · omega
  have := f.least 3 z
  omega

lemma Front.price {s t : Finset ℕ} {a b c d : ℕ} (f : Front s a b c d t) :
    (a-1)*(b-1)*(c-1)*(d-1) ≤ 2^70 * s.card^4 := by
  have b : b-1 ≤ 4*s.card := by have := f.second;omega
  have c : c-1 ≤ 16*s.card := by have := f.third;omega
  have d : d-1 ≤ 2^63*s.card := by
    have h := f.fourth
    unfold coefficient at h
    split_ifs at h <;> omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (le_trans (Nat.sub_le _ _) f.first) b) c) d).trans_eq (by ring)

lemma front_height {s : Finset ℕ} {e : ℕ → ℕ} (g : Good s e) (hc : 4 ≤ s.card)
    (eq : Exact s e) (strict : Strict s e) :
    (∏ i ∈ s,V e i) ≤ (3*s.card*(∏ i ∈ s,H e i)*(2^70*s.card^4)^2)^
      ((2^s.card-1)*3^(s.card-4)) := by
  obtain ⟨a,b,c,d,t,f⟩ := front hc g eq
  obtain ⟨sub,sz,price⟩ := f.pieces
  have u := height g sub (by omega) eq strict
  rw [price,sz] at u
  exact u.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f.price _)) _)

end ManyRegular

/- Bounding the divisor count with six lower bounds for the logarithms of the bases. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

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


lemma mean_six {a b c d f g u : ℕ} (up : 0 < u)
    (h : a+b+c+d+f+g ≤ 6*u) : a*b*c*d*f*g ≤ u^6 := by
  have v := Nat.mul_le_mul (mean_four a b c d) (mean_four f g u u)
  rw [← mul_pow] at v
  have q : (a+b+c+d)*(f+g+u+u) ≤ 16*u^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    exact (mean_two _ _).trans ((Nat.pow_le_pow_left
      (show a+b+c+d+(f+g+u+u) ≤ 8*u by omega) 2).trans_eq (by ring))
  have z := v.trans (Nat.pow_le_pow_left q 4)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 65536*u^2 by positivity)
  exact le_trans (le_of_eq (by ring)) (z.trans_eq (by ring))

lemma raise {p w : ℕ} (h : 2^w ≤ p^10) (a : ℕ) :
    2^(w*a) ≤ (p^a)^10 := by
  rw [pow_mul,← pow_mul p,mul_comm a,pow_mul p]
  exact Nat.pow_le_pow_left h _

lemma six_weight {p q r x y z i j k l m n a b c d f g t : ℕ}
    (A : 2^a ≤ p^10) (B : 2^b ≤ q^10) (C : 2^c ≤ r^10)
    (D : 2^d ≤ x^10) (F : 2^f ≤ y^10) (G : 2^g ≤ z^10)
    (total : a+b+c+d+f+g ≤ 1998)
    (h : p^i*q^j*r^k*x^l*y^m*z^n < 2^((t+1)*567)) :
    ((i+1)*(j+1)*(k+1)*(l+1)*(m+1)*(n+1))*(a*b*c*d*f*g) ≤
      (945*(t+1)+333)^6 := by
  have w : a*i+b*j+c*k+d*l+f*m+g*n < ((t+1)*567)*10 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    have u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (raise A i) (raise B j)) (raise C k)) (raise D l)) (raise F m)) (raise G n)
    simp only [← mul_pow,← pow_add] at u
    rw [pow_mul 2 ((t+1)*567)]
    exact u.trans_lt (Nat.pow_lt_pow_left h (by decide))
  have v : a*(i+1)+b*(j+1)+c*(k+1)+d*(l+1)+f*(m+1)+g*(n+1) ≤ 6*(945*(t+1)+333) := by
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  exact le_trans (le_of_eq (by ring)) (mean_six (by omega) v)

end ManyRegular

/- A finite certified comparison for the six-prime estimate. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma compare_six {c w b t : ℕ} (h : 12 ≤ b)
    (test : c*(945*(b+1)+333)^6 < 2^b*w) (ht : b ≤ t) :
    c*(945*(t+1)+333)^6 < 2^t*w := by
  induction t, ht using Nat.le_induction with
  | base => exact test
  | succ i le ih =>
    have u : 12*(945*(i+1+1)+333) ≤ 13*(945*(i+1)+333) := by omega
    apply Nat.lt_of_mul_lt_mul_left _ (a:=12^6)
    calc
      _ = c*(12*(945*(i+1+1)+333))^6 := by rw [mul_pow,mul_left_comm]
      _ ≤ c*(13*(945*(i+1)+333))^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)
      _ = 13^6*(c*(945*(i+1)+333)^6) := by rw [mul_pow,mul_left_comm]
      _ < 13^6*(2^i*w) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ (2*12^6)*(2^i*w) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [pow_succ 2 i]; ring

lemma six_cap {v tau c w b : ℕ} (hb : 12 ≤ b)
    (test : 18*c^2*(945*(b+1)+333)^6 < 2^b*w)
    (bound : v ≤ (18*tau*c^2)^567)
    (size : ∀ t, v < 2^((t+1)*567) → tau*w ≤ (945*(t+1)+333)^6) :
    18*tau*c^2 < 2^b ∧ v < 2^(b*567) := by
  let k := 18*tau*c^2
  have sm : k < 2^b := by
    by_contra! h
    let l := Nat.log 2 k
    have le : b ≤ l := Nat.le_log_of_pow_le (by decide) h
    have v' : v < 2^((l+1)*567) := by
      rw [pow_mul]
      exact bound.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) k) (by decide))
    have hK : 0 < k := lt_of_lt_of_le (by positivity) h
    apply (compare_six hb test le).not_ge
    apply le_trans (Nat.mul_le_mul_right w (Nat.pow_log_le_self 2 hK.ne'))
    apply le_trans _ (Nat.mul_le_mul_left (18*c^2) (size l v'))
    unfold k
    exact le_of_eq (by ring)
  refine ⟨sm,bound.trans_lt ?_⟩
  rw [pow_mul]
  exact Nat.pow_lt_pow_left sm (by decide)

end ManyRegular

/- Recovering the ordered six-prime factorization and its cost. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma Front.last_two {s t : Finset ℕ} {a b c d : ℕ} {e : ℕ → ℕ} (f : Front s a b c d t)
    (g : Good s e) (h : s.card = 6) :
    ∃ x y : ℕ, d < x ∧ x < y ∧
      5 ≤ b ∧ 7 ≤ c ∧ 11 ≤ d ∧ 13 ≤ x ∧ 17 ≤ y ∧
      s = {a,b,c,d,x,y} ∧
      ∀ F : ℕ → ℕ, (∏ i ∈ s,F i) = F a*F b*F c*F d*F x*F y := by
  have ab := f.order1
  have bc := f.order2
  have cd := f.order3
  have lo := f.low
  obtain ⟨x,u,hx,w,sz,hm⟩ := pop (k:=1) (s:=t.erase d) (by rw [f.pieces.2.1,h])
  obtain ⟨y,rfl⟩ := card_eq_one.mp sz
  have xy := hm y (mem_singleton_self _)
  have dx : d < x := by
    obtain ⟨ne,m⟩ := mem_erase.mp (show x ∈ t.erase d by rw [w]; simp)
    exact lt_of_le_of_ne (f.least x m) (Ne.symm ne)
  have r : s = {a,b,c,d,x,y} := by
    rw [f.full]
    have v := insert_erase f.mem
    rw [w] at v
    rw [v]
  obtain ⟨_,⟨j,hj⟩,_⟩ := g b (by rw [r];simp)
  obtain ⟨_,⟨k,hk⟩,_⟩ := g c (by rw [r];simp)
  obtain ⟨pd,⟨l,hl⟩,_⟩ := g d (by rw [r];simp)
  obtain ⟨_,⟨m,hm⟩,_⟩ := g x (by rw [r];simp)
  obtain ⟨py,⟨n,hn⟩,_⟩ := g y (by rw [r];simp)
  have n9 : d ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ pd)
  have n15 : y ≠ 15 := fun h => (by decide : ¬ Nat.Prime 15) (h ▸ py)
  refine ⟨x,y,dx,xy,by omega,by omega,by omega,by omega,by omega,r,?_⟩
  intro F
  rw [r,prod_insert,prod_insert,prod_insert,prod_insert,prod_insert,prod_singleton] <;>
    simp [mul_assoc] <;> omega

lemma Front.six_cost {s t : Finset ℕ} {a b c d : ℕ} {e : ℕ → ℕ} (f : Front s a b c d t)
    (g : Good s e) (h : s.card = 6) (eq : Exact s e) (strict : Strict s e) :
    (∏ i ∈ s,V e i) ≤ (18*(∏ i ∈ s,H e i)*((a-1)*(b-1)*(c-1)*(d-1))^2)^567 := by
  obtain ⟨sub,sz,price⟩ := f.pieces
  have u := height g sub (by omega) eq strict
  rw [price,sz,h] at u
  exact u

end ManyRegular

/- An odd solution with six distinct prime divisors must contain three. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma local_bounds {s : Finset ℕ} {e : ℕ → ℕ} (g : Good s e) {x : ℕ} (h : x ∈ s) :
    3*G e x ≤ 2*M e x ∧ ∀ z, z+1 ≤ x → z*M e x ≤ (z+1)*Z e x := by
  have p := (FiveSingular.size (g x h).1 (g x h).2.1).1
  have a := (g x h).2.2
  unfold G M Z
  constructor
  · have u := (local_ratio p a).1
    have v := Nat.mul_le_mul_right (geom x (e x+1)) (show 6 ≤ 3*(e x+1) by omega)
    linarith only [u,v]
  intro z l
  have t := (compare_base p a l).1
  linarith only [t,Nat.zero_le (geom x (e x+1))]

set_option maxHeartbeats 960000 in
lemma three_needed {s : Finset ℕ} {e : ℕ → ℕ} (g : Good s e) (h : s.card = 6)
    (eq : Exact s e) : 3 ∈ s := by
  by_contra no
  obtain ⟨a,b,c,d,t,f⟩ := front (by omega) g eq
  obtain ⟨x,y,dx,xy,_,_,_,_,_,r,w⟩ := f.last_two g h
  have aa : a ∈ s := by rw [r];simp
  have bb : b ∈ s := by rw [r];simp
  have cc : c ∈ s := by rw [r];simp
  have dd : d ∈ s := by rw [r];simp
  have xx : x ∈ s := by rw [r];simp
  have yy : y ∈ s := by rw [r];simp
  have ab := f.order1
  have bc := f.order2
  have cd := f.order3
  have la := (FiveSingular.size (g a aa).1 (g a aa).2.1).2 (fun z => no (z ▸ aa))
  obtain ⟨j,hj⟩ := (g b bb).2.1
  obtain ⟨k,hk⟩ := (g c cc).2.1
  obtain ⟨l,hl⟩ := (g d dd).2.1
  obtain ⟨m,hm⟩ := (g x xx).2.1
  obtain ⟨n,hn⟩ := (g y yy).2.1
  have n9 : c ≠ 9 := fun v => (by decide : ¬ Nat.Prime 9) (v ▸ (g c cc).1)
  have n15 : x ≠ 15 := fun v => (by decide : ¬ Nat.Prime 15) (v ▸ (g x xx).1)
  obtain ⟨gb,mb⟩ := local_bounds g bb
  obtain ⟨gc,mc⟩ := local_bounds g cc
  obtain ⟨gd,md⟩ := local_bounds g dd
  obtain ⟨gx,mx⟩ := local_bounds g xx
  obtain ⟨gy,my⟩ := local_bounds g yy
  have ag := (compare_base f.low (g a aa).2.2 la).1
  have au : 4*M e a+G e a ≤ 5*Z e a := by
    unfold G M Z
    linarith only [ag]
  have uu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul gb gc) gd) gx) gy
  have u : 4*(G e b*G e c*G e d*G e x*G e y) ≤ M e b*M e c*M e d*M e x*M e y := by
    linarith only [uu,Nat.zero_le (G e b*G e c*G e d*G e x*G e y)]
  have vv := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (mb 6 (by omega)) (mc 10 (by omega))) (md 12 (by omega))) (mx 16 (by omega))) (my 18 (by omega))
  have pos : 0 < ∏ i ∈ s,Z e i := prod_pos fun i hi =>
    scale_pos (FiveSingular.size (g i hi).1 (g i hi).2.1).1 _
  change (∏ i ∈ s,M e i)+(∏ i ∈ s,G e i) = 2*(∏ i ∈ s,Z e i) at eq
  rw [w,w,w] at eq
  rw [w] at pos
  linarith only [pos,eq,Nat.mul_le_mul au vv,Nat.mul_le_mul_left (G e a) u]

end ManyRegular

/- Numerical height bounds for each possible leading triple. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


def bits (b c : ℕ) : ℕ :=
  if b=5 then (if c=7 then 187 else if c=11 then 203 else if c=13 then 211 else 118)
  else 118

set_option maxHeartbeats 1300000 in
lemma Front.six_limits {s t : Finset ℕ} {a b c d : ℕ} {e : ℕ → ℕ} (f : Front s a b c d t)
    (g : Good s e) (h : s.card = 6) (eq : Exact s e) (strict : Strict s e) :
    let k := 18*(∏ i ∈ s,H e i)*((a-1)*(b-1)*(c-1)*(d-1))^2
    k < 2^(bits b c) ∧ (∏ i ∈ s,V e i) < 2^(bits b c*567) := by
  intro k
  obtain ⟨x,y,dx,xy,lb,lc,ld,lx,ly,_,w⟩ := f.last_two g h
  have v := f.six_cost g h eq strict
  have aa := f.three (three_needed g h eq)
  subst a
  have test {C B W : ℕ} (p : (3-1)*(b-1)*(c-1)*(d-1) ≤ C)
      (b0 : 12 ≤ B) (ok : 18*C^2*(945*(B+1)+333)^6 < 2^B*W)
      (lim : ∀ t, (∏ i ∈ s,V e i) < 2^((t+1)*567) →
        (∏ i ∈ s,H e i)*W ≤ (945*(t+1)+333)^6) :
      k < 2^B ∧ (∏ i ∈ s,V e i) < 2^(B*567) := by
    have u := Nat.mul_le_mul_left (18*(∏ i ∈ s,H e i)) (Nat.pow_le_pow_left p 2)
    obtain ⟨m,n⟩ := six_cap b0 ok (v.trans (Nat.pow_le_pow_left u _)) lim
    exact ⟨u.trans_lt m,n⟩
  have low (t : ℕ) (u : (∏ i ∈ s,V e i) < 2^((t+1)*567)) :
      (∏ i ∈ s,H e i)*(15*23*28*34*37*40) ≤ (945*(t+1)+333)^6 := by
    rw [w] at u ⊢
    exact six_weight (by decide : 2^15 ≤ 3^10)
      ((by decide : 2^23 ≤ 5^10).trans (Nat.pow_le_pow_left lb 10))
      ((by decide : 2^28 ≤ 7^10).trans (Nat.pow_le_pow_left lc 10))
      ((by decide : 2^34 ≤ 11^10).trans (Nat.pow_le_pow_left ld 10))
      ((by decide : 2^37 ≤ 13^10).trans (Nat.pow_le_pow_left lx 10))
      ((by decide : 2^40 ≤ 17^10).trans (Nat.pow_le_pow_left ly 10)) (by decide) u
  have d0 := f.fourth
  rw [h] at d0
  by_cases dense : b=5 ∧ (c=7 ∨ c=11 ∨ c=13)
  · obtain ⟨rfl,z⟩ := dense
    rcases z with rfl|rfl|rfl
    · change d ≤ 2^46*3 at d0
      exact test (C:=48*2^46*3) (B:=187) (W:=15*23*28*34*37*40)
        (by omega) (by decide) (by decide +kernel) low
    · change d ≤ 2^53*3 at d0
      exact test (C:=80*2^53*3) (B:=203) (W:=15*23*28*34*37*40)
        (by omega) (by decide) (by decide +kernel) low
    change d ≤ 2^63*3 at d0
    by_cases small : d ≤ 5*2^56
    · exact test (C:=96*(5*2^56)) (B:=211) (W:=15*23*28*34*37*40)
        (by omega) (by decide) (by decide +kernel) low
    apply test (C:=96*2^63*3) (B:=211) (W:=15*23*37*583*583*583)
      (by omega) (by decide) (by decide +kernel)
    intro t u
    rw [w] at u ⊢
    have big : 2^583 ≤ d^10 :=
      (by decide +kernel : 2^583 ≤ (5*2^56)^10).trans (Nat.pow_le_pow_left (by omega) 10)
    exact six_weight (by decide : 2^15 ≤ 3^10)
      (by decide : 2^23 ≤ 5^10) (by decide : 2^37 ≤ 13^10)
      big (big.trans (Nat.pow_le_pow_left dx.le 10))
      (big.trans (Nat.pow_le_pow_left (dx.trans xy).le 10)) (by decide) u
  have r : bits b c=118 := by unfold bits;split_ifs <;> omega
  have m : coefficient b c=256 := by unfold coefficient;split_ifs <;> omega
  rw [r]
  rw [m] at d0
  have bp := f.second
  have cp := f.third
  have p := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 3-1 ≤ 2 by decide)
    (show b-1 ≤ 19 by omega)) (show c-1 ≤ 63 by omega)) (show d-1 ≤ 768 by omega)
  exact test (C:=2*19*63*768) (B:=118) (W:=15*23*28*34*37*40) p
    (by decide) (by decide +kernel) low

end ManyRegular

/- Bounds up to a specified threshold, including the first as yet unbounded primes. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma joint_prefix {s u : Finset ℕ} {a : ℕ → ℕ} {k b : ℕ}
    (hk : 0 < k) (p : ∀ i ∈ s, 0 < a i) (q : ∀ i ∈ u, 0 < i)
    (bound : ∀ t, t ≤ b →
      t ≤ k * ((∏ i ∈ s.filter (fun x => a x < t), a i) *
        ∏ i ∈ u.filter (fun x => x < t), i^2)) :
    b ≤ k^(2^s.card*3^u.card) := by
  let v : ℕ ⊕ ℕ → ℕ := Sum.elim a id
  let w : ℕ ⊕ ℕ → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)
  have pos (x : ℕ ⊕ ℕ) (hx : x ∈ s.disjSum u) : 0 < v x := by
    rcases mem_disjSum.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact p i hi
    exact q i hi
  have cut (x : ℕ ⊕ ℕ) (hx : x ∈ s.disjSum u) (l : v x < b) :
      v x ≤ k * ∏ j ∈ (s.disjSum u).filter (fun j => v j < v x), v j ^ w j := by
    simpa [prod_filter,v,w] using! bound (v x) l.le
  apply (bound b le_rfl).trans
  simpa [prod_filter,v,w] using! sorted_prefix (s.disjSum u) v w hk pos cut

lemma through_base {s u : Finset ℕ} {e : ℕ → ℕ} {b : ℕ} (g : Good s e) (h : u ⊆ s)
    (eq : Exact s e) (strict : Strict s e) (hb : b ∈ s) :
    let k := 3*s.card*(∏ i ∈ s, H e i)*(∏ i ∈ s \ u, (i-1))^2
    b ≤ k^(2^(s.filter (fun x => x<b)).card*3^(u.filter (fun x => x<b)).card) := by
  intro k
  have vp (x : ℕ) (hx : x ∈ s) : x ≤ V e x := by
    simpa [V] using Nat.pow_le_pow_right (g x hx).1.pos
      (show 1 ≤ e x from (g x hx).2.2)
  have kp : 0 < k := by
    have sc := card_pos.mpr (show s.Nonempty from ⟨b,hb⟩)
    have ta : 0 < ∏ i ∈ s,H e i := tau_pos s e
    have fc : 0 < ∏ i ∈ s \ u,(i-1) := prod_pos fun i hi =>
      Nat.sub_pos_of_lt (g i (mem_sdiff.mp hi).1).1.one_lt
    unfold k
    positivity
  apply joint_prefix (a:=V e) kp
    (fun i hi => Nat.pow_pos (g i (mem_filter.mp hi).1).1.pos)
    (fun i hi => (g i (h (mem_filter.mp hi).1)).1.pos)
  intro t ht
  have ys : (s.filter fun x => x<b).filter (fun x => V e x<t) =
      s.filter fun x => V e x<t := by
    ext x
    simp only [mem_filter]
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,(vp x z.1).trans_lt (z.2.trans_le ht)⟩,z.2⟩⟩
  have yu : (u.filter fun x => x<b).filter (fun x => x<t) =
      u.filter fun x => x<t := by
    ext x
    simp only [mem_filter]
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,z.2.trans_le ht⟩,z.2⟩⟩
  rw [ys,yu]
  have z := thresholds.2.1 (s:=s) (e:=e) (t:=t) (fun i hi => (g i hi).1.two_le)
    (fun i hi => (g i hi).2.2) eq (strict t ⟨b,hb,ht.trans (vp b hb)⟩)
  exact z.trans ((Nat.mul_le_mul_left (3*s.card) (fees g h t)).trans_eq (by
    simp only [k,mul_assoc]))

end ManyRegular

/- Applying the prefix estimate to the fifth and sixth primes. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma below_two {s : Finset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (ab : a < b) :
    (s.filter (fun x => x < a)).card ≤ s.card-2 ∧
    (s.filter (fun x => x < b)).card ≤ s.card-1 := by
  have x : a ∈ s.erase b := mem_erase.mpr ⟨ab.ne,ha⟩
  have u : s.filter (fun i => i<a) ⊆ (s.erase b).erase a := by
    intro i hi
    obtain ⟨m,l⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨l.ne,mem_erase.mpr ⟨(l.trans ab).ne,m⟩⟩
  have v : s.filter (fun i => i<b) ⊆ s.erase b := by
    intro i hi
    obtain ⟨m,l⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨l.ne,m⟩
  have r := card_le_card u
  have z := card_le_card v
  rw [card_erase_of_mem x,card_erase_of_mem hb] at r
  rw [card_erase_of_mem hb] at z
  exact ⟨by omega,z⟩

lemma high_power {k r b q : ℕ} (l : k < 2^b) (hr : 0 < r)
    (er : r ≤ q) : k^r < 2^(b*q) := by
  rw [pow_mul]
  exact (Nat.pow_lt_pow_left l hr.ne').trans_le (Nat.pow_le_pow_right (by positivity) er)

lemma last_two_bounds {s u : Finset ℕ} {e : ℕ → ℕ} {x y b : ℕ} (g : Good s e) (h : u ⊆ s)
    (hc : s.card=6) (hu : u.card=2) (eq : Exact s e) (strict : Strict s e)
    (hx : x ∈ u) (hy : y ∈ u) (xy : x < y)
    (l : 3*s.card*(∏ i ∈ s, H e i)*(∏ i ∈ s \ u, (i-1))^2 < 2^b) :
    x < 2^(b*16) ∧ y < 2^(b*96) := by
  obtain ⟨a,c⟩ := below_two (h hx) (h hy) xy
  obtain ⟨d,f⟩ := below_two hx hy xy
  have p := through_base g h eq strict (h hx)
  have q := through_base g h eq strict (h hy)
  refine ⟨p.trans_lt (high_power l (by positivity) ?_),q.trans_lt (high_power l (by positivity) ?_)⟩
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (s.filter (fun i => i<x)).card ≤ 4 by omega))
      (Nat.pow_le_pow_right (by decide : 0 < 3)
        (show (u.filter (fun i => i<x)).card ≤ 0 by omega))
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (s.filter (fun i => i<y)).card ≤ 5 by omega))
    (Nat.pow_le_pow_right (by decide : 0 < 3)
      (show (u.filter (fun i => i<y)).card ≤ 1 by omega))

end ManyRegular

/- The six-prime estimate, both for the product equation and for the original arithmetic function. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma Regular.good {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e) : Good s e :=
  fun i hi => ⟨(a i hi).1,(a i hi).2.1,(a i hi).2.2.1⟩

lemma Regular.away {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e) (h : 5 ≤ s.card)
    (ht : 3 ∈ s) (eq : Exact s e) : Away s e := by
  have z := support_test (s:=s) (e:=e) (fun _ hi => a.low hi) (fun i hi => (a i hi).1)
    (fun i hi => (a i hi).2.2.1) h ht eq
  exact fun p hp => (z.2.2.2.2.2 p hp).1

lemma Regular.six_strict {s : Finset ℕ} {e : ℕ → ℕ} (a : Regular s e)
    (h : s.card = 6) (eq : Exact s e) : Strict s e := by
  have three := three_needed a.good h eq
  have away := a.away (by omega) three eq
  intro t ht level
  have r := (exceptional (by omega) three a away eq ht level).1
  omega

theorem six_strict {s : Finset ℕ} {e : ℕ → ℕ} (g : Good s e)
    (h : s.card = 6) (eq : Exact s e) (strict : Strict s e) :
    ∃ b c d x y : ℕ, 3 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧
      s = {3,b,c,d,x,y} ∧ b ≤ 20 ∧ c ≤ 64 ∧ d ≤ coefficient b c*3 ∧
      x < 2^(bits b c*16) ∧ y < 2^(bits b c*96) ∧
      (∏ i ∈ s,V e i) < 2^(bits b c*567) := by
  obtain ⟨a,b,c,d,t,f⟩ := front (by omega) g eq
  have ha := f.three (three_needed g h eq)
  subst a
  obtain ⟨x,y,dx,xy,_,_,_,_,_,r,_⟩ := f.last_two g h
  obtain ⟨k,v⟩ := f.six_limits g h eq strict
  obtain ⟨sub,sz,p⟩ := f.pieces
  have ab := f.order1
  have bc := f.order2
  have cd := f.order3
  have mem (z : ℕ) (hz : z ∈ s) (l : d < z) : z ∈ t.erase d := by
    rw [f.full,mem_insert,mem_insert,mem_insert] at hz
    exact mem_erase.mpr ⟨l.ne',hz.resolve_left (by omega) |>.resolve_left (by omega) |>.resolve_left (by omega)⟩
  have mx := mem x (by rw [r];simp) dx
  have my := mem y (by rw [r];simp) (dx.trans xy)
  obtain ⟨xx,yy⟩ := last_two_bounds (b:=bits b c) g sub h (by omega) eq strict mx my xy
    (by rw [p,h];exact k)
  have bd := f.fourth
  rw [h] at bd
  exact ⟨b,c,d,x,y,ab,bc,cd,dx,xy,r,by have := f.second;omega,by have := f.third;omega,
    bd,xx,yy,v⟩

open scoped ArithmeticFunction.sigma

theorem six {n : ℕ} (ho : Odd n) (hc : n.primeFactors.card=6)
    (reg : ∀ p ∈ n.primeFactors,p ≠ 3 → 2 ≤ n.factorization p)
    (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    n < 2^119637 ∧
    ∃ b c d x y : ℕ, 3 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧
      n.primeFactors = {3,b,c,d,x,y} ∧ b ≤ 20 ∧ c ≤ 64 ∧ d ≤ coefficient b c*3 ∧
      x < 2^(bits b c*16) ∧ y < 2^(bits b c*96) ∧ n < 2^(bits b c*567) := by
  obtain ⟨g,eq,z⟩ := original ho ha
  have good : Regular n.primeFactors n.factorization :=
    fun p hp => ⟨(g p hp).1,(g p hp).2.1,(g p hp).2.2,reg p hp⟩
  obtain ⟨b,c,d,x,y,ab,bc,cd,dx,xy,r,b0,c0,d0,x0,y0,v⟩ :=
    six_strict g hc eq (good.six_strict hc eq)
  change (∏ i ∈ n.primeFactors, V n.factorization i) = n at z
  rw [z] at v
  have ub : bits b c*567 ≤ 119637 := by unfold bits;split_ifs <;> decide
  exact ⟨v.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ub),b,c,d,x,y,ab,bc,cd,dx,xy,r,
    b0,c0,d0,x0,y0,v⟩

end ManyRegular

/- Joint ordering of the completed powers, their bases, the exceptional prime and its shifted exponent. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma all_fees {s : Finset ℕ} {e : ℕ → ℕ} (g : Good s e) (t : ℕ) :
    (∏ i ∈ s, fee i (e i) t) ≤
      (∏ i ∈ s, H e i) * ((∏ i ∈ s.filter (fun x => V e x < t), V e i) *
        ∏ i ∈ s.filter (fun x => x<t), i^2) := by
  simpa only [Finset.sdiff_self,prod_empty,one_pow,mul_one] using fees g (Finset.Subset.refl s) t

def supply (s : Finset ℕ) (e : ℕ → ℕ) (p h j t : ℕ) :=
  ((∏ i ∈ s.filter (fun x => V e x < t), V e i)*(∏ i ∈ s.filter (fun x => x<t), i^2))*
  ((if p<t then p else 1)*(if h<t then h^j else 1))

lemma item_order {s : Finset ℕ} {e : ℕ → ℕ} {p h j : ℕ} (g : Good s e)
    (pp : 0 < p) (hp : 0 < h) :
    let r := (s.disjSum s).disjSum (univ : Finset Bool)
    let v : (ℕ ⊕ ℕ) ⊕ Bool → ℕ := Sum.elim (Sum.elim (V e) id) (fun b => if b then p else h)
    let w : (ℕ ⊕ ℕ) ⊕ Bool → ℕ := Sum.elim (Sum.elim (fun _ => 1) (fun _ => 2))
      (fun b => if b then 1 else j)
    (∀ i ∈ r,0 < v i) ∧ (∏ i ∈ r, (w i+1)) = (2*(j+1))*6^s.card ∧
    (∀ t, (∏ i ∈ r.filter (fun i => v i<t),v i^w i) = supply s e p h j t) ∧
    (∏ i ∈ r,v i^w i) = ((∏ i ∈ s,V e i)*(∏ i ∈ s,i^2))*(p*h^j) := by
  intro r v w
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    rcases mem_disjSum.mp hi with ⟨z,hz,rfl⟩|⟨b,hb,rfl⟩
    · rcases mem_disjSum.mp hz with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
      · exact Nat.pow_pos (g x hx).1.pos
      exact (g x hx).1.pos
    cases b
    · exact hp
    exact pp
  · simp [r,w,← mul_pow,mul_comm]
  · intro t
    simp [r,v,w,prod_filter,supply] <;> rfl
  simp [r,v,w]

end ManyRegular

/- Bounding the exceptional shifted exponent and the product strictly before the first exact cutoff. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma peak_bound {s : Finset ℕ} {e : ℕ → ℕ} {p h k : ℕ} (g : Good s e) (kp : 0 < k)
    (pp : 0 < p) (hp : 0 < h)
    (cut : ∀ t, t ≤ h → t ≤ k * supply s e p h 0 t) :
    h ≤ k^(2*6^s.card) := by
  let r := (s.disjSum s).disjSum (univ : Finset Bool)
  let v : (ℕ ⊕ ℕ) ⊕ Bool → ℕ := Sum.elim (Sum.elim (V e) id) (fun b => if b then p else h)
  let w : (ℕ ⊕ ℕ) ⊕ Bool → ℕ := Sum.elim (Sum.elim (fun _ => 1) (fun _ => 2))
    (fun b => if b then 1 else 0)
  obtain ⟨pos,size,f,_⟩ := item_order (j:=0) g pp hp
  have b (x) (_ : x ∈ r) (l : v x < h) :
      v x ≤ k * ∏ i ∈ r.filter (fun i => v i < v x),v i^w i := by
    exact (cut _ l.le).trans_eq (congrArg (fun z => k*z) (f (v x)).symm)
  have z := sorted_prefix r v w kp pos b
  exact (cut h le_rfl).trans ((congrArg (fun z => k*z) (f h).symm).le.trans
    (z.trans_eq (congrArg (fun y => k^y) size)))

lemma earlier_bound {s : Finset ℕ} {e : ℕ → ℕ} {p h k u : ℕ} (g : Good s e) (kp : 0 < k)
    (pp : 0 < p) (le : p ≤ h) (endpoints : ∀ x ∈ s,V e x < u)
    (cut : ∀ t, t ≤ h ∨ t < u → t ≤ k * supply s e p h 3 t) :
    (∏ i ∈ s,V e i) ≤ k^(8*6^s.card) := by
  have hp := pp.trans_le le
  let r := (s.disjSum s).disjSum (univ : Finset Bool)
  let v : (ℕ ⊕ ℕ) ⊕ Bool → ℕ := Sum.elim (Sum.elim (V e) id) (fun b => if b then p else h)
  let w : (ℕ ⊕ ℕ) ⊕ Bool → ℕ := Sum.elim (Sum.elim (fun _ => 1) (fun _ => 2))
    (fun b => if b then 1 else 3)
  obtain ⟨pos,size,f,all⟩ := item_order (j:=3) g pp hp
  have b (x) (hx : x ∈ r) :
      v x ≤ k * ∏ i ∈ r.filter (fun i => v i < v x),v i^w i := by
    have l : v x ≤ h ∨ v x < u := by
      rcases mem_disjSum.mp hx with ⟨z,hz,rfl⟩|⟨j,hj,rfl⟩
      · rcases mem_disjSum.mp hz with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
        · exact .inr (endpoints i hi)
        have sz : i ≤ V e i := by
          simpa [V] using Nat.pow_le_pow_right (g i hi).1.pos
            (show 1 ≤ e i from (g i hi).2.2)
        exact .inr (sz.trans_lt (endpoints i hi))
      cases j
      · exact .inl le_rfl
      exact .inl le
    exact (cut _ l).trans_eq (congrArg (fun z => k*z) (f (v x)).symm)
  have z := sorted_bound r v w k pos b
  have c : 0 < ∏ i ∈ s,i^2 := prod_pos fun i hi => Nat.pow_pos (g i hi).1.pos
  have m : (∏ i ∈ s,V e i) ≤ ∏ i ∈ r,v i^w i := by
    exact le_trans ((Nat.le_mul_of_pos_right _ c).trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos pp (Nat.pow_pos hp)))) all.ge
  exact (m.trans (Nat.le_mul_of_pos_left _ kp)).trans
    (z.trans_eq (congrArg (fun y => k^y) size))

end ManyRegular

/- Placing the exceptional base into a single chain of estimates for the moment product. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401677
-- Credit: @a458312
lemma moment_cut {s : Finset ℕ} {e : ℕ → ℕ} {B b u t : ℕ} (g : Good s e)
    (hl : b*(∏ i ∈ s,M e i) < B*(∏ i ∈ s,Z e i)) (hu : B ≤ 2*b)
    (hq : u*(B*(∏ i ∈ s,Z e i)) ≤ u*(b*(∏ i ∈ s,M e i)) + 3*b*(∏ i ∈ s,Z e i))
    (ht : t ≤ u) : t ≤ (2*s.card+3)*b*(∏ i ∈ s, fee i (e i) t) := by
  let real := fun i => M e i*fee i (e i) t
  let approx := fun i => nearW i (e i) t*Z e i
  have two (i : ℕ) (hi : i ∈ s) := (g i hi).1.two_le
  have near (i : ℕ) (hi : i ∈ s) : real i ≤ real i ∧ approx i ≤ real i ∧
      t*real i ≤ t*approx i + real i ∧ t*approx i ≤ t*real i + real i :=
    (local_facts.2.2.2.2.1 (two i hi) (g i hi).2.2 t).1
  have pos (i : ℕ) (hi : i ∈ s) : 0 < fee i (e i) t :=
    local_facts.2.2.2.2.2.2.2.2.2 (two i hi) _ _
  have hx : (∏ i ∈ s, approx i) ≤ (∏ i ∈ s, real i) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => (near i hi).2.1
  have hz := two_errors s real approx real t near
  simp only [real,approx,prod_mul_distrib] at hx hz
  obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le ht
  rw [rr] at hq
  have zp : 0 < ∏ i ∈ s,Z e i := prod_pos fun i hi => local_facts.2.1 (two i hi) (e i)
  exact one_gap zp
    (prod_pos pos) hl hu (by linarith only [hq,Nat.mul_le_mul_left r hl.le]) hx hz.1

lemma not_scale {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (pp : p.Prime) (hp : 3 ≤ p)
    (g : Good s e) (l : ∀ i ∈ s,i ≠ p ∧ H e i < p) :
    ¬ p ∣ 2*(p-1)*(∏ i ∈ s,Z e i) := by
  intro hd
  rcases pp.dvd_mul.mp hd with d|d
  · rcases pp.dvd_mul.mp d with w|w
    · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p) w
    exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-1) (by omega : p-1 < p) w
  obtain ⟨i,hi,di⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
  obtain ⟨ne,lt⟩ := l i hi
  change p ∣ H e i * V e i at di
  rcases pp.dvd_mul.mp di with v|v
  · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) lt v
  exact ne ((Nat.prime_dvd_prime_iff_eq pp (g i hi).1).mp (pp.dvd_of_dvd_pow v)).symm

end ManyRegular

/- The two rational inequalities for one saturated level, with the charge for p incurred only past p. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


structure Window (s : Finset ℕ) (e : ℕ → ℕ) (p h D : ℕ) : Prop where
  good : Good s e
  prime : p.Prime
  low : 3 ≤ p
  high : p ≤ h
  later : 0 < D
  below : ∀ i ∈ s,i ≠ p ∧ H e i < p
  price : (∏ i ∈ s,M e i)*D ≤ (p-1)*(∏ i ∈ s,G e i)
  sharp : p*(h*(p-1)-1)*((∏ i ∈ s,M e i)*D) + p*(p-1)*(∏ i ∈ s,G e i) =
    2*(h*(p-1)^2)*((∏ i ∈ s,Z e i)*D)

lemma Window.weight {s : Finset ℕ} {e : ℕ → ℕ} {p h D : ℕ} (a : Window s e p h D) :
    D ≤ p := by
  have large (i : ℕ) (hi : i ∈ s) := (FiveSingular.size (a.good i hi).1 (a.good i hi).2.1).1
  have z (i : ℕ) (hi : i ∈ s) := coarse (large i hi) (a.good i hi).2.2
  have g : (∏ i ∈ s,G e i) ≤ (∏ i ∈ s,M e i) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => (z i hi).2.2.trans (z i hi).1.le
  have m : 0 < ∏ i ∈ s,M e i := prod_pos fun i hi =>
    (scale_pos (large i hi) _).trans (z i hi).1
  apply Nat.le_of_mul_le_mul_left _ m
  rw [mul_comm _ p]
  exact a.price.trans (Nat.mul_le_mul (Nat.sub_le _ _) g)

lemma Window.lower {s : Finset ℕ} {e : ℕ → ℕ} {p h D : ℕ} (a : Window s e p h D)
    {t : ℕ} (ht : t ≤ h) :
    t ≤ (2*s.card+3)*(if p<t then p else 1)*(∏ i ∈ s, fee i (e i) t) := by
  have g : (∏ i ∈ s,G e i) ≤ ∏ i ∈ s,Z e i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi =>
      (coarse (FiveSingular.size (a.good i hi).1 (a.good i hi).2.1).1 (a.good i hi).2.2).2.2
  obtain ⟨hl1,hu1,hl2,hu2⟩ := saturated_gaps a.low a.high a.later a.price g
    (not_scale a.prime a.low a.good a.below) a.sharp
  split
  · exact moment_cut a.good hl1 (Nat.mul_le_mul_left 2 (Nat.sub_le p 1))
      (hu1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_left p (by decide : 0 < 3))) _)) ht
  rename_i h'
  exact moment_cut (b:=1) (B:=2) a.good (by simpa only [one_mul] using hl2)
    (by decide) (by simpa only [one_mul,mul_one] using hu2) (le_of_not_gt h')

lemma Window.early {s : Finset ℕ} {e : ℕ → ℕ} {p h D r : ℕ} (a : Window s e p h D)
    (sc : s.card < r) (j t : ℕ) (ht : t ≤ h) :
    t ≤ (3*r*(∏ i ∈ s,H e i)) * supply s e p h j t := by
  have b := Nat.mul_le_mul (Nat.mul_le_mul_right (if p<t then p else 1)
    (show 2*s.card+3 ≤ 3*r by omega)) (all_fees a.good t)
  exact (a.lower ht).trans (b.trans_eq (by
    rw [supply,if_neg (not_lt.mpr ht),mul_one]
    ring))

end ManyRegular

/- Joint bounds for the peak and the earlier prime powers. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma Window.join {s : Finset ℕ} {e : ℕ → ℕ} {p h D r u : ℕ} (a : Window s e p h D)
    (sc : s.card < r) (done : ∀ i ∈ s,V e i < u)
    (before : ∀ t, h < t → t < u →
      t ≤ 3*r*(h*(p-1)^2*((∏ i ∈ s, fee i (e i) t)*D))) :
    let k := 3*r*(∏ i ∈ s,H e i)
    h ≤ k^(2*6^s.card) ∧ (∏ i ∈ s,V e i) ≤ k^(8*6^s.card) := by
  intro k
  have kp : 0 < k := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (tau_pos s e)
  have pl := a.prime.pos
  have ph := a.high
  have hp := pl.trans_le ph
  refine ⟨peak_bound a.good kp pl hp (a.early sc 0),earlier_bound a.good kp pl ph done ?_⟩
  intro t ht
  by_cases c : t ≤ h
  · exact a.early sc 3 t c
  have lt := lt_of_not_ge c
  have p2 : (p-1)^2 ≤ p*h := by
    rw [sq]
    exact Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.sub_le _ _).trans ph)
  have m := Nat.mul_le_mul_left (3*r) (Nat.mul_le_mul (Nat.mul_le_mul_left h p2)
    (Nat.mul_le_mul (all_fees a.good t) (a.weight.trans ph)))
  apply (before t lt (ht.resolve_left c)).trans
  exact m.trans_eq (by
    rw [supply,if_pos (ph.trans_lt lt),if_pos lt]
    unfold k
    ring)

def span (r m : ℕ) := 2*(Nat.log 3 (3*(r*(8*6^m)*2))+1)*(r*(8*6^m)*2)

def crest (r m : ℕ) := (3*r*(span r m)^m)^(2*6^m)

lemma rise {s : Finset ℕ} {e : ℕ → ℕ} {h r m : ℕ} (g : Good s e) (sc : s.card ≤ m)
    (l : 0 < r) (v : m ≤ r)
    (w : h ≤ (3*r*(∏ i ∈ s,H e i))^(2*6^s.card))
    (y : (∏ i ∈ s,V e i) ≤ (3*r*(∏ i ∈ s,H e i))^(8*6^s.card)) :
    h ≤ crest r m ∧ Nat.log 2 (∏ i ∈ s,V e i)+1 ≤ span r m := by
  have q : ∀ i ∈ s, 2 ≤ i := fun i hi => (g i hi).1.two_le
  have tau : (∏ i ∈ s,H e i) ≤ (Nat.log 2 (∏ i ∈ s,V e i)+1)^m := partial_tau q sc
  have k : 0 < 3*r*(∏ i ∈ s,H e i) :=
    Nat.mul_pos (Nat.mul_pos (by decide) l) (tau_pos s e)
  have n : 0 < ∏ i ∈ s,V e i := prod_power_pos q
  have exp := Nat.pow_le_pow_right (by decide : 0 < 6) sc
  have size := log_product (s:=r) (G:=8*6^m) n l (by positivity)
    (tau.trans (Nat.pow_le_pow_right (Nat.succ_pos _) v))
    (y.trans (Nat.pow_le_pow_right k (Nat.mul_le_mul_left _ exp)))
  exact ⟨(w.trans (Nat.pow_le_pow_right k (Nat.mul_le_mul_left 2 exp))).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (tau.trans (Nat.pow_le_pow_left size m))) _),size⟩

end ManyRegular

/- Splitting an odd support at the first exact cutoff, without any further assumptions on the exponents. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


def past (s : Finset ℕ) (p t : ℕ) := (s.erase p).filter fun i => i<t
def nextSet (s : Finset ℕ) (p t : ℕ) := (s.erase p).filter fun i => ¬i<t

structure Pivot (s : Finset ℕ) (e : ℕ → ℕ) (p t : ℕ) : Prop where
  good : Good s e
  eq : Exact s e
  mem : p ∈ s
  mid : p < t
  top : t ≤ V e p
  level : Level s e t
  first : ∀ u < t,¬Level s e u
  done : ∀ i ∈ past s p t, V e i < t
  small : ∀ i ∈ s.erase p,H e i < p
  core : Window (past s p t) e p (H e p) (∏ i ∈ nextSet s p t,H e i)

lemma divide_support {s : Finset ℕ} {p t : ℕ} (h : p ∈ s) (F : ℕ → ℕ) :
    (∏ i ∈ s,F i) = F p*((∏ i ∈ past s p t,F i)*(∏ i ∈ nextSet s p t,F i)) := by
  rw [← mul_prod_erase s F h,← prod_filter_mul_prod_filter_not (s.erase p) (fun i => i<t) F]
  rfl

set_option maxHeartbeats 920000 in
lemma cut_exists {s : Finset ℕ} {e : ℕ → ℕ} (g : Good s e) (eq : Exact s e)
    (z : ¬ Strict s e) : ∃ p t, Pivot s e p t := by
  classical
  have n : ∃ t, (∃ i ∈ s,t ≤ V e i) ∧ Level s e t := by
    unfold Strict at z
    push Not at z
    exact z
  let t := Nat.find n
  obtain ⟨⟨x,hx,xt⟩,lev⟩ := Nat.find_spec n
  have prior (u : ℕ) (lt : u < t) (v : Level s e u) : False :=
    Nat.find_min n lt ⟨⟨x,hx,lt.le.trans xt⟩,v⟩
  have low (i : ℕ) (hi : i ∈ s) := (FiveSingular.size (g i hi).1 (g i hi).2.1).1
  obtain ⟨p,hp,p0,⟨pt,tr⟩,pr,out,w⟩ := exact_cut (s:=s) (e:=e) (t:=t)
    (fun i hi => (g i hi).1.two_le) (fun i hi => (g i hi).1)
    (fun i hi => (g i hi).2.2) ⟨x,hx,low x hx⟩ ⟨x,hx,xt⟩ eq lev
  let a := past s p t
  let b := nextSet s p t
  have sub : a ⊆ s := fun i hi => (mem_erase.mp (mem_filter.mp hi).1).2
  have early (i : ℕ) (hi : i ∈ a) : V e i < t :=
    lt_of_not_ge (fun u => (out i (mem_filter.mp hi).1).2 ⟨(mem_filter.mp hi).2,u⟩)
  have miss (i : ℕ) (hi : i ∈ a) : ¬t ≤ i ∧ ¬t ≤ i^e i :=
    ⟨(mem_filter.mp hi).2.not_ge,(early i hi).not_ge⟩
  have late (i : ℕ) (hi : i ∈ b) : t ≤ i := le_of_not_gt (mem_filter.mp hi).2
  refine ⟨p,t,g,eq,hp,pt,tr,lev,prior,early,fun i hi => (out i hi).1,?_⟩
  have part (F : ℕ → ℕ) : (∏ i ∈ s.erase p,F i) = (∏ i ∈ a,F i)*(∏ i ∈ b,F i) :=
    (prod_filter_mul_prod_filter_not _ _ _).symm
  have rw1 : (∏ i ∈ s.erase p, nearW i (e i) t) = (∏ i ∈ a,M e i)*(∏ i ∈ b,H e i) := by
    rw [part]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => by simp [nearW,M,(miss i hi).1,(miss i hi).2])
      (prod_congr rfl fun i hi => if_pos (late i hi))
  have rw2 : (∏ i ∈ s.erase p, nearG i (e i) t) = ∏ i ∈ a,G e i := by
    rw [part,prod_eq_one (s:=b) (f:=fun i => nearG i (e i) t) (fun i hi => if_pos (late i hi)),mul_one]
    exact prod_congr rfl fun i hi => by simp [nearG,G,(miss i hi).1,(miss i hi).2]
  have rw3 : (∏ i ∈ s.erase p, fee i (e i) t) = (∏ i ∈ a,Z e i)*(∏ i ∈ b,H e i) := by
    rw [part]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => by simp [fee,Z,(miss i hi).1,(miss i hi).2])
      (prod_congr rfl fun i hi => if_pos (late i hi))
  refine ⟨fun i hi => g i (sub hi),(g p hp).1,p0,pr,tau_pos b e,
    fun i hi => ⟨(mem_erase.mp (mem_filter.mp hi).1).1,(out i (mem_filter.mp hi).1).1⟩,?_,?_⟩
  · rw [← rw1,← rw2]
    exact w
  change Level s e t at lev
  unfold Level at lev
  have f (F : ℕ → ℕ) : (∏ i ∈ s,F i) = F p*(∏ i ∈ s.erase p,F i) :=
    (mul_prod_erase s F hp).symm
  rw [f,f,f,rw1,rw2,rw3] at lev
  simpa only [H,nearW,nearG,fee,if_neg pt.not_ge,if_pos tr,mul_assoc] using lev

end ManyRegular

/- Controlling every exponent by the size of the completed part at the first exact cutoff. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma Pivot.parts {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ} (a : Pivot s e p t) :
    (past s p t).card + (nextSet s p t).card + 1 = s.card := by
  unfold past nextSet
  rw [card_filter_add_card_filter_not,card_erase_add_one a.mem]

lemma Pivot.group {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ} (a : Pivot s e p t) :
    Good (nextSet s p t) e := fun i hi => a.good i (mem_erase.mp (mem_filter.mp hi).1).2

lemma Pivot.estimates {s : Finset ℕ} {e : ℕ → ℕ} {p t m : ℕ} (a : Pivot s e p t)
    (lo : (past s p t).card ≤ m) (hi : m ≤ s.card) :
    (∀ i ∈ s,H e i ≤ crest s.card m) ∧
    Nat.log 2 (∏ i ∈ past s p t,V e i)+1 ≤ span s.card m := by
  have n := a.parts
  have b := a.core.join (show (past s p t).card < s.card by omega) a.done
  have before (u : ℕ) (l : H e p < u) (h : u < t) :
      u ≤ 3*s.card*(H e p*(p-1)^2*((∏ i ∈ past s p t, fee i (e i) u)*
        ∏ i ∈ nextSet s p t,H e i)) := by
    have d : u ≤ 3*s.card*(∏ i ∈ s, fee i (e i) u) :=
      thresholds.2.1 (s:=s) (e:=e) (t:=u) (fun i hi => (a.good i hi).1.two_le)
        (fun i hi => (a.good i hi).2.2) a.eq (a.first u h)
    have pt := a.core.high.trans_lt l
    have up := h.le.trans a.top
    have fe : fee p (e p) u=H e p*(p-1)^2 := by
      exact (if_neg pt.not_ge).trans (if_pos up)
    have z : (∏ i ∈ nextSet s p t, fee i (e i) u)=∏ i ∈ nextSet s p t,H e i :=
      prod_congr rfl fun i hi => if_pos (h.le.trans (le_of_not_gt (mem_filter.mp hi).2))
    rw [divide_support (t:=t) a.mem,fe,z] at d
    exact d
  obtain ⟨peak,early⟩ := b before
  obtain ⟨top,size⟩ := rise a.core.good lo (by omega) hi peak early
  refine ⟨?_,size⟩
  intro i hi
  by_cases w : i=p
  · exact w ▸ top
  exact ((a.small i (mem_erase.mpr ⟨w,hi⟩)).le.trans a.core.high).trans top

lemma Pivot.unique {s : Finset ℕ} {e : ℕ → ℕ} {p t q : ℕ} (a : Pivot s e p t)
    (hq : q ∈ s) (qh : q ≤ H e q) (others : ∀ i ∈ s.erase q,H e i < q) :
    q=p := by
  by_contra v
  have l := others p (mem_erase.mpr ⟨Ne.symm v,a.mem⟩)
  have m := a.small q (mem_erase.mpr ⟨v,hq⟩)
  have w := a.core.high
  omega

lemma Pivot.regular {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ} (a : Pivot s e p t)
    (g : Regular s e) (l : 5 ≤ s.card) (h3 : 3 ∈ s) :
    7 ≤ s.card ∧ 282 ≤ p ∧ 3 ∈ past s p t ∧ 4 ≤ (past s p t).card ∧
      2 ≤ (nextSet s p t).card ∧ 3*(∏ i ∈ past s p t,G e i)^2 < p^e p := by
  obtain ⟨r,q,hq,lo,_,_,high,other,z⟩ :=
    exceptional l h3 g (g.away l h3 a.eq) a.eq ⟨p,a.mem,a.top⟩ a.level
  have w := a.unique hq high other
  subst q
  exact ⟨r,lo,z⟩

end ManyRegular

/- The next coefficient puts every later prime far beyond the exceptional prime power. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma second_term {q i : ℕ} (h : 0 < i) :
    (2*q+1)*scale q i ≤ 2*q*moment q (i+1) := by
  obtain ⟨j,rfl⟩ : ∃ j,i=j+1 := ⟨i-1,by omega⟩
  have l : q^j*(j+1) ≤ moment q (j+1) := by
    unfold moment
    rw [sum_range_succ]
    exact Nat.le_add_left _ _
  unfold moment scale
  rw [sum_range_succ,pow_succ]
  unfold moment at l
  linarith only [Nat.mul_le_mul_left q l,Nat.zero_le (q*q^j*j)]

lemma later_cost {u : Finset ℕ} {e : ℕ → ℕ} {X Y S q : ℕ} (g : Good u e) (hq : q ∈ u)
    (eq : X*(∏ i ∈ u,M e i)+Y*(∏ i ∈ u,G e i)=2*(S*(∏ i ∈ u,Z e i))) :
    let D := ∏ i ∈ u,H e i
    (2*q+1)*X*D+2*q*Y ≤ 2*q*(2*S*D) := by
  intro D
  have low (i : ℕ) (hi : i ∈ u) := (FiveSingular.size (g i hi).1 (g i hi).2.1).1
  have z (i : ℕ) (hi : i ∈ u) := coarse (low i hi) (g i hi).2.2
  have r : 0 < ∏ i ∈ u,V e i := prod_power_pos (fun i hi => (g i hi).1.two_le)
  have f : (∏ i ∈ u,Z e i)=D*(∏ i ∈ u,V e i) := by
    simp only [D,H,V,Z,scale,prod_mul_distrib]
  have mm : (2*q+1)*(∏ i ∈ u,Z e i) ≤ 2*q*(∏ i ∈ u,M e i) := by
    rw [← mul_prod_erase _ (Z e) hq,← mul_prod_erase _ (M e) hq,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul (second_term (g q hq).2.2) (prod_le_prod
      (fun _ _ => Nat.zero_le _) fun i hi => (z i (mem_of_mem_erase hi)).1.le)
  have gg : (∏ i ∈ u,V e i) ≤ ∏ i ∈ u,G e i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => (z i hi).2.1.le
  rw [f] at mm eq
  apply Nat.le_of_mul_le_mul_right _ r
  linarith only [Nat.mul_le_mul_left X mm,Nat.mul_le_mul_left (2*q*Y) gg,
    congrArg (fun y => 2*q*y) eq]

lemma distance {p r A B Z D q : ℕ} (p0 : 3 ≤ p) (pr : 0 < r) (ap : 0 < A) (dp : 0 < D)
    (sat : Touch p r A B Z (D-1))
    (near : A*moment p (r+1)*D+B*geom p (r+1) < 2*(Z*scale p r)*D)
    (cost : (2*q+1)*(A*moment p (r+1))*D+2*q*(B*geom p (r+1)) ≤ 2*q*(2*(Z*scale p r)*D)) :
    (p-1)*A*scale p r*D < 2*q*B := by
  obtain ⟨T,eq⟩ := Nat.exists_eq_add_of_le near.le
  have pos : 0 < T := by omega
  have b := difference (T:=T) p0 sat (by rw [Nat.sub_add_cancel dp];exact eq.symm)
  rw [Nat.sub_add_cancel dp] at b
  have c : A*moment p (r+1)*D ≤ 2*q*T := by
    linarith only [cost,congrArg (fun y => 2*q*y) eq]
  have v : (p-1)*T ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    rw [← mul_assoc,← sq]
    omega
  have a := (coarse p0 pr).1
  exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left a
    (Nat.mul_pos (by omega) ap)) dp).trans_le (by
      linarith only [Nat.mul_le_mul_left (p-1) c,Nat.mul_le_mul_left (2*q) v])

end ManyRegular

/- Two-sided expansion at the first pivot, also when some exponents equal one. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma Window.less {s : Finset ℕ} {e : ℕ → ℕ} {p h D : ℕ} (a : Window s e p h D) :
    (∏ i ∈ s,M e i)*D < (p-1)*(∏ i ∈ s,G e i) := by
  apply lt_of_le_of_ne a.price
  intro z
  have g : (∏ i ∈ s,G e i) ≤ ∏ i ∈ s,Z e i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi =>
      (coarse (FiveSingular.size (a.good i hi).1 (a.good i hi).2.1).1 (a.good i hi).2.2).2.2
  have gap := (saturated_gaps a.low a.high a.later a.price g
    (not_scale a.prime a.low a.good a.below) a.sharp).1
  have hp := a.low
  have hi := a.high
  have m : 0 < h*(p-1) := Nat.mul_pos (by omega) (by omega)
  have u := Nat.sub_add_cancel m
  linarith only [a.sharp,congrArg (fun y => p*y) z,
    congrArg (fun y => p*y*((∏ i ∈ s,M e i)*D)) u,
    Nat.mul_lt_mul_of_pos_right gap (Nat.mul_pos m a.later)]

lemma Pivot.expanded {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ} (a : Pivot s e p t) :
    let l := past s p t
    let u := nextSet s p t
    let D := ∏ i ∈ u,H e i
    let A := ∏ i ∈ l,M e i
    let B := ∏ i ∈ l,G e i
    let C := ∏ i ∈ l,Z e i
    Touch p (e p) A B C (D-1) ∧
    (A*M e p)*(∏ i ∈ u,M e i)+(B*G e p)*(∏ i ∈ u,G e i) =
      2*((C*Z e p)*(∏ i ∈ u,Z e i)) := by
  intro l u D A B C
  have d : 0 < D := a.core.later
  constructor
  · unfold Touch
    rw [Nat.sub_add_cancel d]
    change p*(H e p*(p-1)-1)*A*D+p*(p-1)*B=2*(H e p*(p-1)^2*C*D)
    simpa only [A,B,C,l,D,u,mul_assoc] using a.core.sharp
  have eq : (∏ i ∈ s,M e i)+(∏ i ∈ s,G e i)=2*(∏ i ∈ s,Z e i) := a.eq
  rw [divide_support (t:=t) a.mem,divide_support (t:=t) a.mem,
    divide_support (t:=t) a.mem] at eq
  simpa only [A,B,C,l,u,mul_assoc,mul_comm,mul_left_comm] using eq

lemma Pivot.later {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ} (a : Pivot s e p t) :
    (nextSet s p t).Nonempty := by
  by_contra v
  have z := not_nonempty_iff_eq_empty.mp v
  obtain ⟨sat,eq⟩ := a.expanded
  have lo := a.core.less
  simp only [z,prod_empty,mul_one] at sat eq lo
  apply no_single (r:=e p) a.core.low lo.ne
  · simpa only [Touch,Nat.sub_self,zero_add,mul_one] using sat
  change M e p*(∏ i ∈ past s p t,M e i)+G e p*(∏ i ∈ past s p t,G e i) =
    2*(Z e p*(∏ i ∈ past s p t,Z e i))
  simpa only [mul_comm] using eq

end ManyRegular

/- The strict triple separation also applies to an arbitrary odd support. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma Pivot.four {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ} (a : Pivot s e p t)
    (hc : 5 ≤ s.card) : 4 ≤ (past s p t).card := by
  by_contra! less
  have g := a.good
  obtain ⟨q,hq,p0,⟨pt,tr⟩,pr,out,w⟩ := exact_cut (s:=s) (e:=e) (t:=t)
    (fun i hi => (g i hi).1.two_le) (fun i hi => (g i hi).1)
    (fun i hi => (g i hi).2.2) ⟨p,a.mem,a.core.low⟩ ⟨p,a.mem,a.top⟩ a.eq a.level
  have same := a.unique hq pr (fun i hi => (out i hi).1)
  subst q
  have z (y : ℕ) (hy : y ∈ s.erase p) : Outer y (e y) t := by
    obtain ⟨p',o,k⟩ := g y (mem_erase.mp hy).2
    exact ⟨(FiveSingular.size p' o).1,k,(out y hy).2⟩
  have v := a.level
  have ins (F : ℕ → ℕ) : (∏ i ∈ s,F i) = F p*(∏ i ∈ s.erase p,F i) :=
    (mul_prod_erase s F a.mem).symm
  unfold Level at v
  rw [ins,ins,ins] at v
  have u1 : nearW p (e p) t = p*((e p+1)*(p-1)-1) := by simp [nearW,pt.not_ge,tr]
  have u2 : nearG p (e p) t = p*(p-1) := by simp [nearG,pt.not_ge,tr]
  have u3 : fee p (e p) t = (e p+1)*(p-1)^2 := by simp [fee,pt.not_ge,tr]
  rw [u1,u2,u3] at v
  obtain ⟨x,b,c,u,xb,bc,hx,hb,hh,sub,n,l,row⟩ := head_three (s:=s.erase p) (t:=t)
    (by rw [card_erase_of_mem a.mem];omega) (Nat.le_of_lt_succ less)
  have incl (i : ℕ) (hi : i ∈ s.erase p) := g i (mem_erase.mp hi).2
  have one : (∏ i ∈ u,nearW i (e i) t)=∏ i ∈ u,H e i :=
    prod_congr rfl fun i hi => if_pos (l i hi)
  have two : (∏ i ∈ u,nearG i (e i) t)=1 :=
    prod_eq_one fun i hi => if_pos (l i hi)
  have three : (∏ i ∈ u,fee i (e i) t)=∏ i ∈ u,H e i :=
    prod_congr rfl fun i hi => if_pos (l i hi)
  have dp : 2 ≤ ∏ i ∈ u,H e i := by
    obtain ⟨j,hj⟩ := n
    rw [← mul_prod_erase u (H e) hj]
    exact (show 2 ≤ H e j from Nat.succ_le_succ (incl j (sub hj)).2.2).trans
      (Nat.le_mul_of_pos_right _ (tau_pos _ e))
  change (∏ i ∈ s.erase p, nearW i (e i) t) ≤ (p-1)*(∏ i ∈ s.erase p,nearG i (e i) t) at w
  rw [row,row,one,two,mul_one] at w
  rw [row,row,row,one,two,three,mul_one] at v
  exact future resolved (z x hx) (z b hb) (z c hh) xb bc
    (incl x hx).2.1 (incl b hb).2.1 (incl c hh).2.1 (incl c hh).1 a.core.prime pr dp w v

end ManyRegular

/- Bounds for all the primes beyond an exact cutoff, with no regularity assumption. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma five_ratio {s : Finset ℕ} {e : ℕ → ℕ} (g : Good s e) (h : 4 ≤ s.card) :
    0 < (∏ i ∈ s,G e i) ∧ 5*(∏ i ∈ s,G e i) ≤ ∏ i ∈ s,M e i := by
  have b := prod_le_prod (s:=s) (fun _ _ => Nat.zero_le _) fun i hi => (local_bounds g hi).1
  simp only [prod_mul_distrib,prod_const] at b
  have l (d : ℕ) (hd : 4 ≤ d) : 5*2^d ≤ 3^d := by
    induction d,hd using Nat.le_induction with
    | base => decide
    | succ i ge ih => rw [pow_succ,pow_succ];omega
  constructor
  · exact prod_pos fun i hi => (Nat.pow_pos (g i hi).1.pos).trans
      (coarse (FiveSingular.size (g i hi).1 (g i hi).2.1).1 (g i hi).2.2).2.1
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^s.card by positivity)
  linarith only [b,Nat.mul_le_mul_right (∏ i ∈ s,G e i) (l _ h)]

set_option maxHeartbeats 850000 in
lemma Pivot.distant {s : Finset ℕ} {e : ℕ → ℕ} {p t q : ℕ} (a : Pivot s e p t)
    (hc : 5 ≤ s.card) (hq : q ∈ nextSet s p t) :
    2*(∏ i ∈ nextSet s p t,H e i)*H e p*p^(H e p) < q := by
  let l := past s p t
  let u := nextSet s p t
  let D := ∏ i ∈ u,H e i
  let A := ∏ i ∈ l,M e i
  let B := ∏ i ∈ l,G e i
  let C := ∏ i ∈ l,Z e i
  obtain ⟨bp,ratio⟩ := five_ratio a.core.good (a.four hc)
  change 0 < B at bp
  change 5*B ≤ A at ratio
  have ap : 0 < A := by omega
  have dp : 0 < D := a.core.later
  have price : A*D < (p-1)*B := a.core.less
  have p5 : 5 ≤ p := by
    have le : 5 < p-1 := Nat.lt_of_mul_lt_mul_right (a:=B)
      (ratio.trans_lt ((Nat.le_mul_of_pos_right _ dp).trans_lt price))
    omega
  obtain ⟨sat,eq⟩ := a.expanded
  have m : 0 < M e p := (scale_pos a.core.low _).trans (coarse a.core.low (a.good p a.mem).2.2).1
  obtain ⟨_,near,_⟩ := unrestricted_tail (p:=t) a.group (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
    a.later (Nat.mul_pos ap m) eq
  have bound : (p-1)*A*scale p (e p)*D < 2*q*B :=
    distance a.core.low (a.good p a.mem).2.2 ap dp sat near (later_cost a.group hq eq)
  have w : 4*p*B ≤ (p-1)*A := by
    linarith only [Nat.mul_le_mul_right B (show 4*p ≤ (p-1)*5 by omega),Nat.mul_le_mul_left (p-1) ratio]
  have z := (Nat.mul_le_mul_right D (Nat.mul_le_mul_right (scale p (e p)) w)).trans_lt bound
  change 2*D*(e p+1)*p^(e p+1) < q
  apply Nat.lt_of_mul_lt_mul_right (a:=2*B)
  rw [pow_succ]
  unfold scale at z
  linarith only [z]

end ManyRegular

/- Any saturated level has the same middle prime. Only the remaining primes enter the last ordering. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma Pivot.above {s : Finset ℕ} {e : ℕ → ℕ} {p t w : ℕ} (a : Pivot s e p t)
    (ht : V e p < w) (h : ∃ i ∈ s,w ≤ V e i) : ¬Level s e w := by
  intro lev
  have g := a.good
  obtain ⟨q,hq,_,⟨_,tr⟩,pr,out,_⟩ := exact_cut (s:=s) (e:=e) (t:=w)
    (fun i hi => (g i hi).1.two_le) (fun i hi => (g i hi).1)
    (fun i hi => (g i hi).2.2) ⟨p,a.mem,a.core.low⟩ h a.eq lev
  have same := a.unique hq pr (fun i hi => (out i hi).1)
  subst q
  exact ht.not_ge tr

lemma Pivot.upper {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ} (a : Pivot s e p t) :
    let l := past s p t
    let u := nextSet s p t
    let k := 3*s.card*(Z e p*(∏ i ∈ l,Z e i))*(∏ i ∈ u,H e i)
    (∏ i ∈ s,V e i) ≤ k^(6^u.card) := by
  intro l u k
  have pos := card_pos.mpr (show s.Nonempty from ⟨p,a.mem⟩)
  have pl : 0 < ∏ i ∈ l,Z e i := prod_pos fun i hi =>
    scale_pos (FiveSingular.size (a.core.good i hi).1 (a.core.good i hi).2.1).1 _
  have ps : 0 < Z e p := scale_pos a.core.low _
  have du : 0 < ∏ i ∈ u,H e i := a.core.later
  have g := a.group
  have tr : V e p ≤ Z e p := Nat.le_mul_of_pos_left _ (Nat.succ_pos (e p))
  have small : V e p*(∏ i ∈ l,V e i) ≤ k := by
    have z : (∏ i ∈ l,V e i) ≤ ∏ i ∈ l,Z e i :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos (e i))
    exact ((Nat.mul_le_mul tr z).trans (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (by decide : 0 < 3) pos))).trans (Nat.le_mul_of_pos_right _ du)
  have cost (w : ℕ) (h : ∃ i ∈ u,w ≤ V e i) :
      w ≤ k*((∏ i ∈ u.filter (fun x => V e x<w),V e i)*(∏ i ∈ u.filter (fun x => x<w),i^2)) := by
    rcases le_or_gt w (V e p) with low|high
    · have wl := (low.trans (Nat.le_mul_of_pos_right _ (prod_power_pos
        (m:=l) (e:=e) fun i hi => (a.core.good i hi).1.two_le))).trans small
      apply wl.trans
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos
        (prod_pos fun i hi => Nat.pow_pos (g i (mem_filter.mp hi).1).1.pos)
        (prod_pos fun i hi => Nat.pow_pos (g i (mem_filter.mp hi).1).1.pos))
    obtain ⟨j,hj,b⟩ := h
    have no := a.above high ⟨j,(mem_erase.mp (mem_filter.mp hj).1).2,b⟩
    have z : w ≤ 3*s.card*(∏ i ∈ s,fee i (e i) w) :=
      thresholds.2.1 (s:=s) (e:=e) (t:=w) (fun i hi => (a.good i hi).1.two_le)
        (fun i hi => (a.good i hi).2.2) a.eq no
    have fe (i : ℕ) (hi : i<w) (h' : V e i<w) : fee i (e i) w = Z e i :=
      (if_neg hi.not_ge).trans (if_neg h'.not_ge)
    have earlier : (∏ i ∈ past s p t,fee i (e i) w) = ∏ i ∈ l,Z e i :=
      prod_congr rfl fun i hi => fe i ((mem_filter.mp hi).2.trans (a.top.trans_lt high))
        ((a.done i hi).trans (a.top.trans_lt high))
    rw [divide_support (t:=t) a.mem,fe p (a.mid.trans (a.top.trans_lt high)) high,earlier] at z
    apply z.trans
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (all_fees g w)))).trans_eq (by simp only [k,u,mul_assoc])
  have b := joint_events g (Finset.Subset.refl u) cost
  rw [← mul_pow] at b
  have ub : 0 < ∏ i ∈ u,i^2 := prod_pos fun i hi => Nat.pow_pos (g i hi).1.pos
  rw [divide_support (t:=t) a.mem,← mul_assoc]
  apply le_trans _ b
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ small).trans (Nat.le_mul_of_pos_right _ ub)

end ManyRegular

/- Closed height estimates in terms of support sizes alone for exact cutoffs. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


def exceptionalHeight (r m f : ℕ) :=
  let T := crest r m
  let L := span r m
  (3*r*(T^T*(L^m*2^L))*T)^(6^f)

theorem Pivot.explicit {s : Finset ℕ} {e : ℕ → ℕ} {p t m f : ℕ} (a : Pivot s e p t)
    (lo : (past s p t).card ≤ m) (hi : m ≤ s.card) (lf : (nextSet s p t).card ≤ f) :
    (∀ i ∈ s,H e i ≤ crest s.card m) ∧
    (∏ i ∈ past s p t,V e i) < 2^(span s.card m) ∧
    (∏ i ∈ s,V e i) ≤ exceptionalHeight s.card m f := by
  let l := past s p t
  let u := nextSet s p t
  let T := crest s.card m
  let L := span s.card m
  obtain ⟨all,lg⟩ := a.estimates lo hi
  have h : H e p ≤ T := all p a.mem
  have pl : p ≤ T := a.core.high.trans h
  have pp := a.core.prime.pos
  have tp := pp.trans_le pl
  have sp := card_pos.mpr (show s.Nonempty from ⟨p,a.mem⟩)
  have lp : 0 < L := (Nat.succ_pos _).trans_le lg
  have v : (∏ i ∈ l,V e i) < 2^L :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) lg)
  have z : Z e p ≤ T^T := by
    calc
      _ = H e p*p^e p := rfl
      _ ≤ T*T^e p := Nat.mul_le_mul h (Nat.pow_le_pow_left pl _)
      _ = T^(e p+1) := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right tp h
  have q : ∀ i ∈ l,2 ≤ i := fun i hi => (a.core.good i hi).1.two_le
  have tau : (∏ i ∈ l,H e i) ≤ L^m :=
    (show (∏ i ∈ l,H e i) ≤ (Nat.log 2 (∏ i ∈ l,V e i)+1)^m from partial_tau q lo).trans
      (Nat.pow_le_pow_left lg _)
  have b : (∏ i ∈ l,Z e i) ≤ L^m*2^L := by
    rw [s_factor]
    exact Nat.mul_le_mul tau v.le
  have c := Nat.mul_le_mul (Nat.mul_le_mul_left (3*s.card) (Nat.mul_le_mul z b))
    (a.core.weight.trans pl)
  refine ⟨all,v,a.upper.trans ((Nat.pow_le_pow_left c _).trans ?_)⟩
  exact Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by decide : 0 < 6) lf)

end ManyRegular

/- An elementary bound on the number of bits for strict odd solutions of any rank. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


def slopeBits (r : ℕ) := 4*r^2+5*r+142
def degree (r : ℕ) := (2^r-1)*3^(r-4)

lemma power_increment {t r : ℕ} (h : 2*r ≤ t+2) :
    (t+2)^r ≤ 2*(t+1)^r := by
  have b := sum_error (range r) (fun _ => t+2) (fun _ => t+1) (fun _ => t+2)
    (t+2) (fun _ _ => ⟨le_rfl,by omega,by ring_nf;omega⟩)
  simp only [prod_const,card_range] at b
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t+2 by omega)
  linarith only [b,Nat.mul_le_mul_right ((t+2)^r) h]

lemma propagate {b r t c d : ℕ} (h : 2*r ≤ b)
    (base : c*((b+1)*d)^r < 2^b) (l : b ≤ t) :
    c*((t+1)*d)^r < 2^t := by
  induction t,l using Nat.le_induction with
  | base => exact base
  | succ i ge ih =>
    rw [mul_pow] at ih
    rw [mul_pow,pow_succ 2 i]
    exact (Nat.mul_le_mul_left c (Nat.mul_le_mul_right _ (power_increment
      (show 2*r ≤ i+2 by omega)))).trans_lt (by linarith only [ih])

lemma bit_cost {r : ℕ} (h : 4 ≤ r) :
    3*r*(2^70*r^4)^2 * ((slopeBits r+1)*degree r)^r < 2^slopeBits r := by
  have sm : slopeBits r+1 ≤ 2^(r+4) := by
    induction r,h using Nat.le_induction with
    | base => decide
    | succ i ge ih =>
      rw [show i+1+4=i+4+1 by omega,pow_succ]
      unfold slopeBits at *
      nlinarith only [ih,sq_nonneg ((i:ℤ)-1)]
  have l : (slopeBits r+1)*degree r ≤ 2^(4*r-4) := by
    apply (Nat.mul_le_mul sm (Nat.mul_le_mul (Nat.sub_le (2^r) 1)
      (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (r-4)))).trans
    rw [← pow_mul,← pow_add,← pow_add,show r+4+(r+2*(r-4))=4*r-4 by omega]
  have z : 3*r*(2^70*r^4)^2 < 2^(142+9*r) := by
    have rr : r ≤ 2^r := (Nat.lt_two_pow_self).le
    calc
      _ = 3*2^140*r^9 := by ring
      _ ≤ 3*2^140*(2^r)^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rr _)
      _ < 2^142*(2^r)^9 := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
      _ = _ := by rw [pow_add 2 142,mul_comm 9,pow_mul 2 r]
  apply lt_of_lt_of_le ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l r)).trans_lt
    (Nat.mul_lt_mul_of_pos_right z (by positivity)))
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold slopeBits
  linarith only [congrArg (fun y => y*r) (Nat.sub_add_cancel (show 4 ≤ 4*r by omega))]

end ManyRegular

/- Bounding the common cost before powers are ordered, and hence the height. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


def ordinaryBits (r : ℕ) := slopeBits r*degree r

lemma strict_cost {s : Finset ℕ} {e : ℕ → ℕ} (g : Good s e) (h : 4 ≤ s.card)
    (eq : Exact s e) (st : Strict s e) :
    let k := 3*s.card*(∏ i ∈ s,H e i)*(2^70*s.card^4)^2
    k < 2^(slopeBits s.card) ∧ (∏ i ∈ s,V e i) < 2^(ordinaryBits s.card) := by
  intro k
  let r := s.card
  let n := ∏ i ∈ s,V e i
  have b : n ≤ k^degree r := front_height g h eq st
  have rr : 4 ≤ r := h
  have d : 0 < degree r := by
    have z := Nat.pow_le_pow_right (by decide : 0 < 2) rr
    exact Nat.mul_pos (by omega) (by positivity)
  have sm : k < 2^slopeBits r := by
    by_contra! hi
    let l := Nat.log 2 k
    have le : slopeBits r ≤ l := Nat.le_log_of_pow_le (by decide) hi
    have v : n < 2^((l+1)*degree r) := by
      rw [pow_mul]
      exact b.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) k) d.ne')
    have t : Nat.log 2 n+1 ≤ (l+1)*degree r := by
      have pn : 0 < n := prod_power_pos (fun i hi => (g i hi).1.two_le)
      exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow pn.ne' v)
    have tau : (∏ i ∈ s,H e i) ≤ (Nat.log 2 n+1)^r :=
      partial_tau (fun i hi => (g i hi).1.two_le) le_rfl
    have hK : 0 < k := lt_of_lt_of_le (by positivity) hi
    apply (propagate (show 2*r ≤ slopeBits r by unfold slopeBits;omega) (bit_cost rr) le).not_ge
    apply (Nat.pow_log_le_self 2 hK.ne').trans
    unfold k
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (3*s.card)
      (tau.trans (Nat.pow_le_pow_left t _)))).trans_eq (by unfold r;ring)
  refine ⟨sm,b.trans_lt ?_⟩
  unfold ordinaryBits
  rw [pow_mul]
  exact Nat.pow_lt_pow_left sm d.ne'

end ManyRegular

/- A bound for every prime, in terms of its position in the ordered support. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


def position (s : Finset ℕ) (p : ℕ) := (s.filter fun x => x<p).card
def primeBits (r j : ℕ) := slopeBits r*(2^j*3^(j-4))

lemma Front.before {s t : Finset ℕ} {a b c d p : ℕ} (f : Front s a b c d t)
    (hp : p ∈ t.erase d) :
    position (t.erase d) p = position s p - 4 := by
  have ab := f.order1
  have bc := f.order2
  have cd := f.order3
  have dp := lt_of_le_of_ne (f.least p (mem_erase.mp hp).2) (mem_erase.mp hp).1.symm
  have u : d ∈ t.filter fun i => i<p := mem_filter.mpr ⟨f.mem,dp⟩
  have x : a ∉ t := fun v => (f.least a v).not_gt (by omega)
  have y : b ∉ t := fun v => (f.least b v).not_gt (by omega)
  have z : c ∉ t := fun v => (f.least c v).not_gt cd
  have h : (s.filter fun i => i<p).card = (t.filter fun i => i<p).card+3 := by
    rw [f.full,filter_insert,filter_insert,filter_insert,if_pos (show a<p by omega),
      if_pos (show b<p by omega),if_pos (show c<p by omega)]
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem] <;> simp [x,y,z] <;> omega
  unfold position
  rw [filter_erase,card_erase_of_mem u,h]
  omega

theorem strict_prime {s : Finset ℕ} {e : ℕ → ℕ} (g : Good s e) (h : 4 ≤ s.card)
    (eq : Exact s e) (st : Strict s e) {p : ℕ} (hp : p ∈ s) :
    p < 2^(primeBits s.card (position s p)) := by
  obtain ⟨a,b,c,d,t,f⟩ := front h g eq
  obtain ⟨small,_⟩ := strict_cost g h eq st
  obtain ⟨sub,_,m⟩ := f.pieces
  have v := through_base g sub eq st hp
  rw [m] at v
  have q := (Nat.mul_le_mul_left (3*s.card*(∏ i ∈ s,H e i))
    (Nat.pow_le_pow_left f.price 2)).trans_lt small
  have u : position (t.erase d) p ≤ position s p-4 := by
    by_cases w : p ∈ t.erase d
    · exact (f.before w).le
    have le : p ≤ d := by
      have ab := f.order1
      have bc := f.order2
      have cd := f.order3
      rw [f.full,mem_insert,mem_insert,mem_insert] at hp
      by_contra! lt
      exact w (mem_erase.mpr ⟨lt.ne', (hp.resolve_left (by omega) |>.resolve_left (by omega) |>.resolve_left (by omega))⟩)
    have y : (t.erase d).filter (fun x => x<p) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hi',lt⟩ := mem_filter.mp hi
      exact lt.not_ge (le.trans (f.least i (mem_erase.mp hi').2))
    unfold position
    rw [y,card_empty]
    omega
  exact v.trans_lt (high_power q (by positivity)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) u)))

end ManyRegular

/- An exact integral parametrization of the limiting equality. -/

namespace ManyRegular
open Finset FiveSingular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1


lemma Window.divisor {s : Finset ℕ} {e : ℕ → ℕ} {p h D : ℕ} (a : Window s e p h D) :
    p ∣ h := by
  have g : (∏ i ∈ s,G e i) ≤ (∏ i ∈ s,M e i) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => by
      obtain ⟨m,_,b⟩ := coarse (FiveSingular.size (a.good i hi).1 (a.good i hi).2.1).1
        (a.good i hi).2.2
      exact b.trans m.le
  have dl : D < p-1 := Nat.lt_of_mul_lt_mul_left (a:=(∏ i ∈ s,G e i))
    (((Nat.mul_le_mul_right _ g).trans_lt a.less).trans_eq (mul_comm _ _))
  have k := a.sharp
  have u : p ∣ (2*(p-1)*(∏ i ∈ s,Z e i))*(p-1)*D*h := by
    rw [show (2*(p-1)*(∏ i ∈ s,Z e i))*(p-1)*D*h =
      2*(h*(p-1)^2)*((∏ i ∈ s,Z e i)*D) by ring,← k]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have no := not_scale a.prime a.low a.good a.below
  have low := a.low
  have one : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have two : ¬p ∣ D := Nat.not_dvd_of_pos_of_lt a.later (by omega)
  exact (a.prime.dvd_mul.mp u).resolve_left fun x =>
    ((a.prime.dvd_mul.mp x).resolve_right two |> a.prime.dvd_mul.mp).elim no one

lemma integral_form {p h d k A B C D : ℕ} (dp : 0 < d) (pp : 0 < p) (hp : 0 < h)
    (ap : 0 < A) (cp : 0 < D) (w : h=p*k)
    (lo : A*D < d*B)
    (eq : p*(h*d-1)*(A*D)+p*d*B=2*(h*d^2)*(C*D)) :
    ∃ R J : ℕ, 0 < R ∧ 0 < J ∧ A*D=d*R ∧ 2*C*D=p*R+J ∧ B=R+d*k*J := by
  have rel : 2*k*d^2*(C*D)+A*D=d*(h*(A*D)+B) := by
    apply Nat.eq_of_mul_eq_mul_left pp
    rw [show p*(2*k*d^2*(C*D)+A*D)=2*((p*k)*d^2)*(C*D)+p*(A*D) by ring,← w]
    linarith only [eq,congrArg (fun y => p*y*(A*D)) (Nat.sub_add_cancel (Nat.mul_pos hp dp))]
  have dv : d ∣ A*D := by
    have z : d ∣ 2*k*d^2*(C*D) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _
    apply (Nat.dvd_add_iff_right z).mpr
    rw [rel]
    exact dvd_mul_right _ _
  obtain ⟨R,v⟩ := dv
  have rp : 0 < R := Nat.pos_of_mul_pos_left (v ▸ Nat.mul_pos ap cp : 0 < d*R)
  rw [v] at lo rel
  have b := Nat.lt_of_mul_lt_mul_left lo
  have u : d*k*(2*C*D)+R=d*k*(p*R)+B := by
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [show d*(d*k*(p*R)+B)=d*((p*k)*(d*R)+B) by ring,← w,← rel]
    ring
  have step : p*R < 2*C*D := by
    apply Nat.lt_of_mul_lt_mul_left (a:=d*k)
    omega
  obtain ⟨J,c⟩ := Nat.exists_eq_add_of_le step.le
  refine ⟨R,J,rp,by omega,v,c,?_⟩
  rw [c,mul_add] at u
  omega

lemma Window.integral {s : Finset ℕ} {e : ℕ → ℕ} {p h D : ℕ} (a : Window s e p h D) :
    ∃ k R J : ℕ, 0 < k ∧ 0 < R ∧ 0 < J ∧ h=p*k ∧
      (∏ i ∈ s,M e i)*D=(p-1)*R ∧ 2*(∏ i ∈ s,Z e i)*D=p*R+J ∧
      (∏ i ∈ s,G e i)=R+(p-1)*k*J := by
  obtain ⟨k,v⟩ := a.divisor
  have l := a.low
  have ph := a.prime.pos.trans_le a.high
  have m : 0 < ∏ i ∈ s,M e i := prod_pos fun i hi => by
    have lo := (FiveSingular.size (a.good i hi).1 (a.good i hi).2.1).1
    exact (scale_pos lo _).trans (coarse lo (a.good i hi).2.2).1
  obtain ⟨R,J,rp,jp,w,u,z⟩ := integral_form (by omega) a.prime.pos ph m a.later v a.less a.sharp
  exact ⟨k,R,J,Nat.pos_of_mul_pos_left (v ▸ ph : 0 < p*k),rp,jp,v,w,u,z⟩

end ManyRegular

/- Product estimates without a lower bound of two on the exponents. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Extending the local argument for the regular branch.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406545
-- Credit: @a458312
def Plain (s : Finset ℕ) (e : ℕ → ℕ) := Good s e

lemma Plain.sub {s u : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) (h : u ⊆ s) :
    Plain u e := fun x hx => a x (h hx)

lemma Plain.low {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) {x : ℕ} (h : x ∈ s) :
    3 ≤ x := (FiveSingular.size (a x h).1 (a x h).2.1).1

lemma Plain.base {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) {x : ℕ} (h : x ∈ s) :
    0 < V e x ∧ V e x < G e x ∧ G e x ≤ Z e x ∧ Z e x < M e x := by
  have l := a.low h
  obtain ⟨m,g,z⟩ := coarse l (a x h).2.2
  exact ⟨Nat.pow_pos (by omega),g,z,m⟩

lemma Plain.pos {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) :
    0 < ∏ x ∈ s, V e x ∧ 0 < ∏ x ∈ s, G e x ∧ 0 < ∏ x ∈ s, Z e x ∧
    0 < ∏ x ∈ s, M e x ∧ 0 < ∏ x ∈ s, H e x := by
  have g (i : ℕ) (hi : i ∈ s) := (a.base hi).1.trans (a.base hi).2.1
  have z (i : ℕ) (hi : i ∈ s) := (g i hi).trans_le (a.base hi).2.2.1
  exact ⟨prod_pos fun i hi => (a.base hi).1,prod_pos g,prod_pos z,
    prod_pos fun i hi => (z i hi).trans (a.base hi).2.2.2, tau_pos s e⟩

lemma Plain.global_tau {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) :
    (∏ x ∈ s, H e x) * (∏ x ∈ s, G e x)^2 ≤ (∏ x ∈ s, M e x)^2 := by
  rw [← prod_pow,← prod_pow,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro x hx
  have z : 3*H e x*G e x ≤ 4*M e x := (local_ratio (a.low hx) (a x hx).2.2).1
  have k := (a x hx).2.2
  have w : 16 ≤ 9 * H e x := by unfold H;omega
  linarith only [Nat.mul_le_mul z z,Nat.mul_le_mul_right (H e x*(G e x)^2) w]

lemma Plain.terms {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) {x : ℕ} (hx : x ∈ s)
    {p : ℕ} (l : p ≤ x) :
    M e x ≤ H e x * G e x ∧
    p*M e x ≤ p*Z e x + M e x ∧
    p*G e x ≤ p*V e x + G e x ∧
    p*(H e x*G e x) ≤ p*M e x + H e x*G e x := by
  obtain ⟨g,m⟩ := telescoping (a.low hx) (e x)
  change (x-1)*G e x+1=x*V e x at g
  change (x-1)*M e x+G e x=x*Z e x at m
  have t : (x-1)*M e x+G e x=H e x*((x-1)*G e x+1) := by
    rw [m,g]
    unfold H Z V scale
    ring
  have u := a.low hx
  have v := Nat.sub_add_cancel (show 1 ≤ x by omega)
  have w : H e x ≤ G e x := by
    have := sum_le_sum (s:=range (e x+1)) (f:=fun _ => 1) (g:=fun j => x^j)
      (fun i _ => Nat.pow_pos (by omega))
    simpa [geom,ManyRegular.G,H] using this
  have b : M e x ≤ H e x * G e x := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by omega)
    linarith only [t,w]
  have sub (A B : ℕ) (ab : B ≤ A) (v : (x-1)*A ≤ x*B) : p*A ≤ p*B+A := by
    linarith only [v,Nat.mul_le_mul (show p ≤ x from l) (show A-B ≤ A-B from le_rfl),
      congrArg (fun z => z*A) (Nat.sub_add_cancel (show 1 ≤ x by omega)),
      congrArg (fun z => z*x) (Nat.sub_add_cancel ab),
      congrArg (fun z => z*p) (Nat.sub_add_cancel ab)]
  refine ⟨b,sub _ _ (a.base hx).2.2.2.le (by omega),sub _ _ (a.base hx).2.1.le (by omega),
    sub _ _ b ?_⟩
  have mz := (a.base hx).2.2.1.trans (a.base hx).2.2.2.le
  linarith only [t,mz,congrArg (fun z => z*M e x) v,Nat.zero_le (H e x)]

lemma Plain.moments {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) {p : ℕ}
    (l : ∀ i ∈ s, p ≤ i) :
    p*(∏ x ∈ s, M e x) ≤ p*(∏ x ∈ s, Z e x) + s.card*(∏ x ∈ s, M e x) ∧
    p*(∏ x ∈ s, G e x) ≤ p*(∏ x ∈ s, V e x) + s.card*(∏ x ∈ s, G e x) ∧
    p*((∏ x ∈ s, H e x)*(∏ x ∈ s, G e x)) ≤
      p*(∏ x ∈ s, M e x) + s.card*((∏ x ∈ s, H e x)*(∏ x ∈ s, G e x)) := by
  refine ⟨sum_error s (M e) (Z e) (M e) p (fun y hy =>
    ⟨le_rfl,(a.base hy).2.2.2.le,(a.terms hy (l y hy)).2.1⟩),
    sum_error s (G e) (V e) (G e) p (fun y hy =>
    ⟨le_rfl,(a.base hy).2.1.le,(a.terms hy (l y hy)).2.2.1⟩),?_⟩
  rw [← prod_mul_distrib]
  exact sum_error s _ (M e) _ p fun y hy =>
    ⟨le_rfl,(a.terms hy (l y hy)).1,(a.terms hy (l y hy)).2.2.2⟩

lemma large_cost {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (a : Plain s e)
    (l : ∀ i ∈ s, p ≤ i) (h : 9*s.card < p) :
    8*((∏ i ∈ s, H e i)*(∏ i ∈ s, G e i)) ≤ 9*(∏ i ∈ s, M e i) := by
  have u := (a.moments l).2.2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
  linarith only [u,Nat.mul_le_mul_right ((∏ i ∈ s,H e i)*(∏ i ∈ s,G e i)) h.le]

lemma total_price {s : Finset ℕ} {e : ℕ → ℕ} {p u : ℕ} (a : Plain s e)
    (hu : 0 < u)
    (w : (∏ x ∈ s, M e x)*u ≤ (p-1)*(∏ x ∈ s, G e x)) :
    u*(∏ x ∈ s,H e x) ≤ p^2 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) a.pos.2.1)
  have q := a.global_tau
  have u2 : u ≤ u^2 := by rw [pow_two];exact Nat.le_mul_of_pos_left _ hu
  have v := Nat.pow_le_pow_left (Nat.sub_le p 1) 2
  linarith only [Nat.mul_le_mul u2 q,Nat.mul_le_mul w w,Nat.mul_le_mul_right ((∏ x ∈ s,G e x)^2) v]

end ManySingular

/- The prime at an exact level must dominate the number of completed factors. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma local_floor {x d : ℕ} (hx : 3 ≤ x) (hd : 0 < d) :
    7*geom x (d+1) ≤ 4*moment x (d+1) ∧ (5 ≤ x → 11*geom x (d+1) ≤ 6*moment x (d+1)) := by
  by_cases v : d=1
  · subst d
    simp [geom,moment,sum_range_succ]
    omega
  have t := (local_ratio hx hd).1
  have h := Nat.mul_le_mul_right (geom x (d+1)) (show 9 ≤ 3*(d+1) by omega)
  constructor <;> omega

lemma Plain.others {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) (h : 3 ∉ s) :
    11^s.card * (∏ x ∈ s, G e x) ≤ 6^s.card * (∏ x ∈ s, M e x) := by
  have t := prod_le_prod (s:=s) (fun _ _ => Nat.zero_le _)
    (fun x hx => (local_floor (a.low hx) (a x hx).2.2).2
      ((FiveSingular.size (a x hx).1 (a x hx).2.1).2 (fun z => h (z ▸ hx))))
  simpa only [prod_mul_distrib,prod_const,M,ManyRegular.G] using t

lemma growth {d : ℕ} (hd : 3 ≤ d) : (10*d+2)*(4*6^d) < 21*11^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ,pow_succ]
    linarith only [ih,Nat.mul_le_mul_right (6^n) h,Nat.zero_le (6^n)]

lemma Plain.pressure {s : Finset ℕ} {e : ℕ → ℕ} {p u : ℕ} (a : Plain s e)
    (ht : 3 ∈ s) (hc : 4 ≤ s.card) (hu : 3 ≤ u)
    (w : (∏ x ∈ s, M e x)*u ≤ (p-1)*(∏ x ∈ s, G e x)) :
    10*s.card ≤ p+6 := by
  let t := s.erase 3
  have b : Plain t e := a.sub (erase_subset 3 s)
  have h : t.card+1=s.card := card_erase_add_one ht
  have g : 7 * G e 3 ≤ 4*M e 3 := (local_floor (a.low ht) (a 3 ht).2.2).1
  have z := b.others (notMem_erase _ _)
  have q := growth (d:=t.card) (by omega)
  rw [← mul_prod_erase s (M e) ht,← mul_prod_erase s (G e) ht] at w
  have pos := (a.base ht).1.trans (a.base ht).2.1
  have pos' : 0 < ∏ x ∈ t, G e x := b.pos.2.1
  have r := Nat.mul_le_mul (Nat.mul_le_mul g z) hu
  change M e 3*(∏ x ∈ t, M e x)*u ≤ (p-1)*(G e 3*(∏ x ∈ t,G e x)) at w
  have t0 : 10*t.card+2 < p-1 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=4*6^t.card*(G e 3*(∏ x ∈ t, G e x)))
    linarith only [Nat.mul_lt_mul_of_pos_right q (Nat.mul_pos pos pos'),
      Nat.mul_le_mul_left (4*6^t.card) w,r]
  omega

end ManySingular

/- The completed powers with base below p already give more than seven quarters. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma width {a b c d p m : ℕ} (hc : 0 < c) (hd : 0 < d)
    (h : 8*m+10 ≤ p)
    (z : 6*(p-1)*(c*d) ≤ 3*p*(a*b) + c*d)
    (v : p*b ≤ p*d + m*b) :
    7*c < 4*a := by
  by_contra! u
  have sub : p-m+m=p := Nat.sub_add_cancel (by omega)
  have fl : (p-m)*b ≤ p*d := by
    linarith only [congrArg (fun y => y*b) sub,v]
  have cmp : 21*p*p+(p-m)*4 < (p-m)*24*(p-1) := by
    have g := Nat.mul_le_mul_left p (show 24*m+30 ≤ 3*p by omega)
    have i := congrArg (fun y => y*p) sub
    have j := congrArg (fun y => (p-m)*y) (Nat.sub_add_cancel (show 1 ≤ p by omega))
    linarith only [g,i,j,sub,h,Nat.zero_le m]
  linarith only [Nat.mul_le_mul_left (4*(p-m)) z,
    Nat.mul_le_mul_left (3*p) (Nat.mul_le_mul u fl),Nat.mul_lt_mul_of_pos_right cmp (Nat.mul_pos hc hd)]

lemma rich {s : Finset ℕ} {e : ℕ → ℕ} {p r f : ℕ} (a : Plain s e)
    (ht : 3 ∈ s) (h : 10*s.card ≤ p+6) (hc : 4 ≤ s.card) (hr : p ≤ r+1) (hf : 2 ≤ f)
    (z : Touch p r (∏ x ∈ s, M e x) (∏ x ∈ s,G e x) (∏ x ∈ s,Z e x) f) :
    7*(∏ x ∈ s.filter (fun x => x<p), Z e x) < 4*(∏ x ∈ s.filter (fun x => x<p), M e x) := by
  let l := s.filter fun x => x<p
  let u := s.filter fun x => ¬ x<p
  have b : Plain l e := a.sub (filter_subset _ _)
  have c : Plain u e := a.sub (filter_subset _ _)
  have n : u.card < s.card := by
    have nl : 0 < l.card := card_pos.mpr ⟨3,mem_filter.mpr ⟨ht,by omega⟩⟩
    have eq : l.card+u.card=s.card := card_filter_add_card_filter_not (s:=s) (fun x => x<p)
    omega
  have high (x : ℕ) (hx : x ∈ u) : p ≤ x := le_of_not_gt (mem_filter.mp hx).2
  have part (F : ℕ → ℕ) : (∏ x ∈ s,F x) = (∏ x ∈ l,F x)*(∏ x ∈ u,F x) :=
    (prod_filter_mul_prod_filter_not s (fun x => x<p) F).symm
  have cmp := close_ratio (by omega) hr hf (prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun x hx => (a.base hx).2.2.1)) z
  rw [part,part] at cmp
  exact width b.pos.2.2.1 c.pos.2.2.1 (by omega) cmp (c.moments high).1

end ManySingular

/- Bounding the geometric product by charging the sum of the exponents away from three. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma sum_floor {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) :
    s.card ≤ ∑ i ∈ s,e i := by
  simpa using
    sum_le_sum (s:=s) (f:=fun _ => 1) (g:=e) (fun i hi => (a i hi).2.2)

lemma term_price {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) (h : 3 ∉ s)
    {x : ℕ} (hx : x ∈ s) :
    4*(e x+1)*G e x ≤ 5*Z e x := by
  have l := (FiveSingular.size (a x hx).1 (a x hx).2.1).2 (fun z => h (z ▸ hx))
  have g : 4*G e x ≤ 5*V e x := by have := (a.terms hx l).2.2.1;omega
  change 4*(e x+1)*G e x ≤ 5*((e x+1)*V e x)
  linarith only [Nat.mul_le_mul_left (e x+1) g]

lemma off_price {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) (h : 3 ∉ s)
    (l : 2 ≤ s.card) : 32*(∑ i ∈ s, e i)*(∏ i ∈ s,G e i) ≤ 25*(∏ i ∈ s,Z e i) := by
  induction s using Finset.induction_on with
  | empty => simp at l
  | @insert x s nx ih =>
    rw [card_insert_of_notMem nx] at l
    have hx : x ∈ insert x s := mem_insert_self _ _
    have b : Plain s e := a.sub (subset_insert _ _)
    have ht : 3 ∉ s := fun z => h (mem_insert_of_mem z)
    have w := term_price a h hx
    have p := (a x hx).2.2
    rw [sum_insert nx,prod_insert nx,prod_insert nx]
    by_cases small : s.card=1
    · obtain ⟨y,rfl⟩ := card_eq_one.mp small
      rw [sum_singleton,prod_singleton,prod_singleton]
      have hy : y ∈ ({y} : Finset ℕ) := mem_singleton_self _
      have v := term_price b ht hy
      have z : 2*(e x+e y) ≤ (e x+1)*(e y+1) := by
        have := (b y hy).2.2
        nlinarith
      linarith only [Nat.mul_le_mul w v,Nat.mul_le_mul_right (16*(G e x*G e y)) z]
    have n : 2 ≤ s.card := by omega
    have v := ih b ht n
    have m := n.trans (sum_floor b)
    have z : 5*(e x+(∑ i ∈ s,e i)) ≤ 4*(e x+1)*(∑ i ∈ s,e i) := by
      linarith only [Nat.mul_le_mul_left (e x) m,Nat.mul_le_mul_right (∑ i ∈ s,e i) p,p]
    linarith only [Nat.mul_le_mul w v,Nat.mul_le_mul_right (32*(G e x*(∏ i ∈ s,G e i))) z]

end ManySingular

/- Short products of moments stay away from seven quarters. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma few {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) (h : 3 ∉ s)
    (l : (∑ i ∈ s,e i) ≤ 2) :
    2*(∏ i ∈ s, M e i) ≤ 3*(∏ i ∈ s,Z e i) := by
  have n : s.card ≤ 2 := (sum_floor a).trans l
  have m (x : ℕ) (hx : x ∈ s) : 6*M e x ≤ 7*Z e x := by
    have low := (FiveSingular.size (a x hx).1 (a x hx).2.1).2 (fun z => h (z ▸ hx))
    have sm : e x ≤ 2 := (single_le_sum (f:=e) (fun _ _ => Nat.zero_le _) hx).trans l
    have v := Nat.mul_le_mul (show e x+1 ≤ 3 by omega) (a.base hx).2.1.le
    change Z e x ≤ 3*G e x at v
    have r : (x-1)*M e x + G e x=x*Z e x := (telescoping (a.low hx) (e x)).2
    have u := Nat.sub_add_cancel (show 1 ≤ x by omega)
    have z := (a.base hx).2.2.2.le
    linarith only [v,r,congrArg (fun y => y*Z e x) u,
      Nat.mul_le_mul (show 4 ≤ x-1 by omega) (show M e x-Z e x ≤ M e x-Z e x from le_rfl),
      congrArg (fun y => (x-1)*y) (Nat.sub_add_cancel z),Nat.sub_add_cancel z]
  have z : 6^s.card*(∏ i ∈ s,M e i) ≤ 7^s.card*(∏ i ∈ s,Z e i) := by
    simpa only [prod_mul_distrib,prod_const] using
      prod_le_prod (s:=s) (fun _ _ => Nat.zero_le _) m
  have q : 2*7^s.card ≤ 3*6^s.card := by
    generalize s.card = k at n ⊢
    interval_cases k <;> decide
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6^s.card by positivity)
  linarith only [z,Nat.mul_le_mul_right (∏ i ∈ s,Z e i) q]

lemma three_low {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) (ht : 3 ∈ s)
    (h : e 3 ≤ 4) : 5*M e 3 ≤ 7*Z e 3 := by
  have v := Nat.mul_le_mul (show e 3+1 ≤ 5 by omega) (a.base ht).2.1.le
  change Z e 3 ≤ 5*G e 3 at v
  have r : 2*M e 3 + G e 3=3*Z e 3 := (telescoping (a.low ht) (e 3)).2
  omega

lemma sum_large {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) (ht : 3 ∈ s)
    (h : 7*(∏ i ∈ s,Z e i) < 4*(∏ i ∈ s,M e i)) :
    2 ≤ s.card ∧ (s.card=2 → 5 ≤ e 3) ∧ (e 3=1 → 3 ≤ ∑ i ∈ s.erase 3,e i) := by
  let t := s.erase 3
  have b : Plain t e := a.sub (erase_subset 3 s)
  have hc : t.card+1=s.card := card_erase_add_one ht
  have v : 2*M e 3 ≤ 3*Z e 3 := by
    have := (a.terms ht (show 3 ≤ 3 by decide)).2.1
    omega
  rw [← mul_prod_erase s (M e) ht,← mul_prod_erase s (Z e) ht] at h
  change 7*(Z e 3*(∏ i ∈ t,Z e i)) < 4*(M e 3*(∏ i ∈ t,M e i)) at h
  have low : 2 ≤ s.card := by
    by_contra! p
    have u : t=∅ := card_eq_zero.mp (by omega)
    rw [u,prod_empty,prod_empty,mul_one,mul_one] at h
    omega
  refine ⟨low,?_,?_⟩
  · intro hn
    by_contra! z
    have one : t.card=1 := by omega
    obtain ⟨y,hy⟩ := card_eq_one.mp one
    have m : y ∈ t := by simp [hy]
    have n := (FiveSingular.size (b y m).1 (b y m).2.1).2 (mem_erase.mp m).1
    have l : 4*M e y ≤ 5*Z e y := by have := (b.terms m n).2.1;omega
    rw [hy,prod_singleton,prod_singleton] at h
    linarith only [h,Nat.mul_le_mul (three_low a ht (by omega)) l]
  intro eq
  by_contra! l
  have u := few b (notMem_erase _ _) (by exact Nat.le_of_lt_succ l)
  have w : 6*M e 3 ≤ 7*Z e 3 := by
    unfold M Z
    rw [eq]
    decide
  linarith only [h,Nat.mul_le_mul w u]

end ManySingular

/- A geometric estimate from the large normalized product of moments. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma rich_price {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) (ht : 3 ∈ s)
    (h : 7*(∏ i ∈ s,Z e i) < 4*(∏ i ∈ s,M e i)) :
    3*((∑ i ∈ s,e i)+7)*(∏ i ∈ s,G e i) ≤ 7*(∏ i ∈ s,Z e i) := by
  let t := s.erase 3
  have b : Plain t e := a.sub (erase_subset 3 s)
  have hc : t.card+1=s.card := card_erase_add_one ht
  obtain ⟨l,r,u⟩ := sum_large a ht h
  have g : 2*G e 3 ≤ 3*V e 3 := by
    have := (a.terms ht (show 3 ≤ 3 by decide)).2.2.1
    omega
  rw [← add_sum_erase s e ht,← mul_prod_erase s (G e) ht,← mul_prod_erase s (Z e) ht]
  change 3*(e 3+(∑ i ∈ t,e i)+7)*(G e 3*(∏ i ∈ t,G e i)) ≤
    7*((e 3+1)*V e 3*(∏ i ∈ t,Z e i))
  by_cases small : t.card=1
  · have x := r (by omega)
    obtain ⟨y,hy⟩ := card_eq_one.mp small
    have m : y ∈ t := by simp [hy]
    have v := term_price b (notMem_erase _ _) m
    have o := (b y m).2.2
    have z : 45*(e 3+e y+7) ≤ 56*(e 3+1)*(e y+1) := by
      nlinarith
    rw [hy,sum_singleton,prod_singleton,prod_singleton]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (e y))
    linarith only [Nat.mul_le_mul_right (V e 3*Z e y) z,
      Nat.mul_le_mul_left (e 3+e y+7) (Nat.mul_le_mul g v)]
  have v := off_price b (notMem_erase _ _) (by omega)
  let U := ∑ i ∈ t,e i
  have m : 2 ≤ U := (show 2 ≤ t.card by omega).trans (sum_floor b)
  have x := (a 3 ht).2.2
  have z : 225*(e 3+U+7) ≤ 448*(e 3+1)*U := by
    by_cases one : e 3=1
    · have lo : 3 ≤ U := u one
      rw [one]
      omega
    have lo : 2 ≤ e 3 := by omega
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ (show 0 < U by omega)
  unfold U at *
  linarith only [Nat.mul_le_mul_right (V e 3*(∏ i ∈ t, Z e i)) z,
    Nat.mul_le_mul_left (e 3+(∑ i ∈ t,e i)+7) (Nat.mul_le_mul g v)]

end ManySingular

/- Order the bases still above the distinguished prime and account for their total contribution. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma first_above {s : Finset ℕ} {e : ℕ → ℕ} {A B C l : ℕ} (a : Plain s e)
    (n : s.Nonempty) (ap : 0 < A) (_bp : 0 < B) (lo : ∀ i ∈ s,l ≤ i)
    (eq : Equation s e A B C) :
    l ≤ s.card*C*(∏ i ∈ s,H e i) := by
  obtain ⟨x,hx⟩ := n
  have cmp : (∏ i ∈ s,Z e i) < ∏ i ∈ s,M e i := by
    refine prod_lt_prod (fun i hi => ?_) (fun i hi => (a.base hi).2.2.2.le)
      ⟨x,hx,(a.base hx).2.2.2⟩
    exact ((a.base hi).1.trans (a.base hi).2.1).trans_le (a.base hi).2.2.1
  have g : (∏ i ∈ s,V e i) ≤ ∏ i ∈ s,G e i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => (a.base hi).2.1.le)
  unfold Equation at eq
  have z : (∏ i ∈ s, Z e i) = (∏ i ∈ s,H e i)*(∏ i ∈ s,V e i) := by
    simp only [Z,scale,H,V,prod_mul_distrib]
  have gap : A*(∏ i ∈ s,H e i) + B < C*(∏ i ∈ s,H e i) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=(∏ i ∈ s,V e i))
    linarith only [eq,Nat.mul_lt_mul_of_pos_left cmp ap,Nat.mul_le_mul_left B g,
      congrArg (fun y => A*y) z,congrArg (fun y => C*y) z]
  obtain ⟨m,u,_⟩ := a.moments lo
  apply Nat.le_of_mul_le_mul_right _ a.pos.1
  have r := Nat.mul_le_mul_left (l*(∏ i ∈ s,V e i)) (Nat.succ_le_iff.mpr gap)
  rw [z] at eq m
  linarith only [r,Nat.mul_le_mul_left A m,Nat.mul_le_mul_left B u,
    congrArg (fun y => l*y) eq,congrArg (fun y => s.card*y) eq]

lemma order_above {s : Finset ℕ} {e : ℕ → ℕ} {A B C K : ℕ}
    (a : Plain s e) (ap : 0 < A) (bp : 0 < B)
    (eq : Equation s e A B C) (k : s.card*C*(∏ i ∈ s,H e i) ≤ K) :
    K * (∏ i ∈ s, V e i) ≤ K^(∏ i ∈ s,H e i) := by
  apply sorted_bound s (fun i => i) e K (fun i hi => by have := a.low hi;omega)
  intro x hx
  let l := s.filter fun i => i<x
  let t := s.filter fun i => ¬ i<x
  have b : Plain l e := a.sub (filter_subset _ _)
  have c : Plain t e := a.sub (filter_subset _ _)
  have f : t.Nonempty := ⟨x,mem_filter.mpr ⟨hx,lt_irrefl _⟩⟩
  have g := first_above c f (Nat.mul_pos ap b.pos.2.2.2.1) (Nat.mul_pos bp b.pos.2.1)
    (l:=x) (fun i hi => le_of_not_gt (mem_filter.mp hi).2) (eq.cut (fun i => i<x))
  have card : t.card ≤ s.card := card_le_card (filter_subset _ _)
  have r : (∏ i ∈ l,Z e i) * (∏ i ∈ t,H e i) =
      (∏ i ∈ s,H e i) * (∏ i ∈ l,V e i) := by
    rw [← prod_filter_mul_prod_filter_not s (fun i => i<x) (H e)]
    change (∏ i ∈ l,Z e i) * (∏ i ∈ t,H e i) =
      ((∏ i ∈ l,H e i)*(∏ i ∈ t,H e i)) * (∏ i ∈ l,V e i)
    have z : (∏ i ∈ l,Z e i) = (∏ i ∈ l,H e i)*(∏ i ∈ l,V e i) := by
      simp only [Z,scale,H,V,prod_mul_distrib]
    rw [z]
    ring
  change x ≤ K * (∏ i ∈ l,V e i)
  apply g.trans
  rw [mul_assoc t.card, mul_assoc C, r,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C card)).trans k)

lemma split_price {s : Finset ℕ} {e : ℕ → ℕ} {p u : ℕ} (a : Plain s e)
    (ht : 3 ∈ s) (h : 10*s.card ≤ p+6)
    (hc : 7*(∏ x ∈ s.filter (fun x => x<p), Z e x) < 4*(∏ x ∈ s.filter (fun x => x<p), M e x))
    (n4 : 4 ≤ s.card) (hu : 3 ≤ u)
    (w : (∏ x ∈ s, M e x)*u ≤ (p-1)*(∏ x ∈ s, G e x)) :
    2*(∏ i ∈ s.filter (fun x => ¬x<p), H e i)*((∑ i ∈ s.filter (fun x => x<p), e i)+7) ≤ p-1 := by
  let l := s.filter fun x => x<p
  let t := s.filter fun x => ¬ x<p
  have b : Plain l e := a.sub (filter_subset _ _)
  have c : Plain t e := a.sub (filter_subset _ _)
  have n : t.card < s.card := by
    have hl : 0 < l.card := card_pos.mpr ⟨3, mem_filter.mpr ⟨ht,by omega⟩⟩
    have hlt : l.card+t.card=s.card := card_filter_add_card_filter_not (s:=s) (fun x => x<p)
    omega
  have high (x : ℕ) (hx : x ∈ t) : p ≤ x := le_of_not_gt (mem_filter.mp hx).2
  have part (F : ℕ → ℕ) : (∏ x ∈ s,F x) = (∏ x ∈ l,F x)*(∏ x ∈ t,F x) :=
    (prod_filter_mul_prod_filter_not s (fun x => x<p) F).symm
  have r : 3*((∑ i ∈ l,e i)+7)*(∏ i ∈ l,G e i) ≤ 4*(∏ x ∈ l,M e x) :=
    (rich_price b (mem_filter.mpr ⟨ht,by omega⟩) hc).trans hc.le
  have z := large_cost c high (by omega)
  rw [part,part] at w
  have v := Nat.mul_le_mul (Nat.mul_le_mul r z) hu
  change 2*(∏ i ∈ t,H e i)*((∑ i ∈ l,e i)+7) ≤ p-1
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos b.pos.2.1 c.pos.2.1)
  linarith only [v,w]

end ManySingular

/- The exceptional prime power dominates three times the square of the completed geometric product. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma plain_separation {s : Finset ℕ} {e : ℕ → ℕ} {p r f : ℕ}
    (a : Plain s e) (ht : 3 ∈ s) (hc : 4 ≤ s.card) (hr : p ≤ r+1) (hf : 2 ≤ f)
    (w : (∏ x ∈ s, M e x)*(f+1) ≤ (p-1)*(∏ x ∈ s, G e x))
    (z : Touch p r (∏ x ∈ s, M e x) (∏ x ∈ s,G e x) (∏ x ∈ s,Z e x) f) :
    3*(∏ x ∈ s,G e x)^2 < p^r := by
  let l := s.filter fun x => x<p
  let t := s.filter fun x => ¬ x<p
  let L := ∑ x ∈ l, e x
  let T := ∏ x ∈ t, H e x
  let K := (r+1)*p^(L+5)
  have b : Plain l e := a.sub (filter_subset _ _)
  have c : Plain t e := a.sub (filter_subset _ _)
  have n : t.card ≤ s.card := card_le_card (filter_subset _ _)
  have part (F : ℕ → ℕ) : (∏ x ∈ s,F x) = (∏ x ∈ l,F x)*(∏ x ∈ t,F x) :=
    (prod_filter_mul_prod_filter_not s (fun x => x<p) F).symm
  have hp := a.pressure ht hc (by omega) w
  have low := rich a ht hp hc hr hf z
  have cost : 2*T*(L+7) ≤ p-1 := split_price a ht hp low hc (by omega) w
  have u := total_price a (by omega) w
  have exp := power_charge (by omega) hr c.pos.2.2.2.2 cost
  have h : (∏ i ∈ l,V e i) ≤ p^L :=
    partial_product (fun i hi => (mem_filter.mp hi).2)
  rw [part] at u
  have k : t.card*(2*(r+1)*(p-1)^2*(f+1)*(∏ i ∈ l,Z e i))*(∏ i ∈ t,H e i) ≤ K := by
    rw [s_factor]
    exact scale_cost u h (by omega)
  have sat : Equation s e (p*((r+1)*(p-1)-1)*(f+1)) (p*(p-1))
      (2*(r+1)*(p-1)^2*(f+1)) := by
    unfold Equation
    simpa only [Touch,mul_assoc,mul_left_comm,mul_comm] using z
  have ap : 0 < p*((r+1)*(p-1)-1)*(f+1) := by
    have d : 2 ≤ (r+1)*(p-1) := Nat.mul_le_mul (show 1 ≤ r+1 by omega) (show 2 ≤ p-1 by omega)
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have big : K*(∏ i ∈ t,V e i) ≤ K^T :=
    order_above c (Nat.mul_pos ap b.pos.2.2.2.1)
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) b.pos.2.1) (sat.cut (fun i => i<p)) k
  have short : ((∏ x ∈ l,H e x)*(∏ x ∈ t,H e x))*(∏ x ∈ l,V e x) ≤ K := by
    have m : (∏ x ∈ l,H e x)*(∏ x ∈ t,H e x) ≤ p^2 :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos f)).trans u
    apply (Nat.mul_le_mul m h).trans
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have ub : (∏ x ∈ s,G e x) ≤ K^T := by
    have v := prod_le_prod (s:=s) (fun _ _ => Nat.zero_le _) (fun i hi => (a.base hi).2.2.1)
    rw [s_factor,part (H e),part (V e),← mul_assoc] at v
    exact v.trans ((Nat.mul_le_mul_right _ short).trans big)
  rw [show (r+1)-1=r by omega] at exp
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ub 2))
  rw [← pow_mul,mul_comm T 2]
  exact exp

end ManySingular

/- A lone remaining prime at an exact cut must occur to the first power. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma has_three {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ} (a : Pivot s e p t)
    (h : 5 ≤ s.card) (ht : 3 ∈ s) :
    3 ∈ past s p t := by
  obtain ⟨_,r⟩ := five_ratio a.core.good (a.four h)
  have w := a.core.less
  have b : 5 < p-1 := Nat.lt_of_mul_lt_mul_right
    (r.trans_lt ((Nat.le_mul_of_pos_right _ a.core.later).trans_lt w))
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,ht⟩,by have := a.mid;omega⟩

lemma result_of_cost {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ} (a : Pivot s e p t)
    (h : 5 ≤ s.card) (ht : 3 ∈ s) (hu : 3 ≤ ∏ i ∈ nextSet s p t,H e i) :
    36 ≤ p ∧ 3*(∏ x ∈ past s p t,G e x)^2 < p^e p := by
  have c := a.core
  have g : Plain (past s p t) e := c.good
  have m := has_three a h ht
  have l := a.four h
  have pr := g.pressure m l hu c.price
  constructor
  · by_contra! hi
    have low : 34 ≤ p := by omega
    have v := c.prime
    interval_cases p <;> revert v <;> decide
  have r := a.expanded.1
  apply plain_separation g m l c.high (show 2 ≤ (∏ i ∈ nextSet s p t,H e i)-1 by omega) _ r
  rw [Nat.sub_add_cancel c.later]
  exact c.price

theorem one_later {s : Finset ℕ} {e : ℕ → ℕ} {p t q : ℕ} (a : Pivot s e p t)
    (h : 5 ≤ s.card) (ht : 3 ∈ s) (n : nextSet s p t={q}) :
    e q=1 := by
  have m : q ∈ nextSet s p t := by rw [n];simp
  obtain ⟨pr,od,v⟩ := a.group q m
  have g : Plain (past s p t) e := a.core.good
  by_contra ne
  have fq : 2 ≤ e q := by omega
  obtain ⟨pl,sep⟩ := result_of_cost a h ht (by rw [n,prod_singleton];unfold H;omega)
  obtain ⟨sat,eq⟩ := a.expanded
  rw [n,prod_singleton] at sat
  rw [n,prod_singleton,prod_singleton,prod_singleton] at eq
  have d : H e q-1=e q := by simp [H]
  rw [d] at sat
  apply no_tail pl (FiveSingular.size pr od).1 a.core.high fq g.pos.2.2.2.1 g.pos.2.1 sep sat
  simpa only [Last,M,ManyRegular.G,Z,mul_assoc] using eq

lemma six_one {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ} (a : Pivot s e p t)
    (h : s.card=6) (ht : 3 ∈ s) :
    (past s p t).card=4 ∧ ∃ q, nextSet s p t={q} ∧ e q=1 := by
  have parts := a.parts
  have u := a.four (by omega)
  have f := card_pos.mpr a.later
  obtain ⟨q,v⟩ := card_eq_one.mp (show (nextSet s p t).card=1 by omega)
  exact ⟨by omega,q,v,one_later a (by omega) ht v⟩

end ManySingular

/- A weighted sorting estimate, including the bases whose sizes are unknown. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma ordered_terms {s u : Finset ℕ} {a z : ℕ → ℕ} {k : ℕ}
    (m : ∀ i ∈ s,0 < i ∧ i ≤ a i) (h : u ⊆ s)
    (bound : ∀ t, (∃ i ∈ s, t ≤ a i) →
      t ≤ k * ((∏ i ∈ s.filter (fun x => a x < t), a i ^ z i) *
        ∏ i ∈ u.filter (fun x => x < t), i^2)) :
    k*((∏ i ∈ s,a i ^ z i)*(∏ i ∈ u, i^2)) ≤ k^((∏ i ∈ s,(z i+1))*3^u.card) := by
  let v : ℕ ⊕ ℕ → ℕ := Sum.elim a id
  let w : ℕ ⊕ ℕ → ℕ := Sum.elim z (fun _ => 2)
  have pos (x : ℕ ⊕ ℕ) (hx : x ∈ s.disjSum u) : 0 < v x := by
    rcases mem_disjSum.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact (m i hi).1.trans_le (m i hi).2
    exact (m i (h hi)).1
  have cut (x : ℕ ⊕ ℕ) (hx : x ∈ s.disjSum u) :
      v x ≤ k * ∏ j ∈ (s.disjSum u).filter (fun j => v j < v x), v j ^ w j := by
    have lim : ∃ i ∈ s, v x ≤ a i := by
      rcases mem_disjSum.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
      · exact ⟨i,hi,le_rfl⟩
      exact ⟨i,h hi,(m i (h hi)).2⟩
    simpa [prod_filter,v,w] using! bound (v x) lim
  simpa [v,w] using! sorted_bound (s.disjSum u) v w k pos cut

def bill (a z : ℕ → ℕ) (t i : ℕ) :=
  (if i < t then (i-1)^2 else 1)*(if a i < t then a i ^ z i else 1)

lemma bill_bound {s u : Finset ℕ} {a z : ℕ → ℕ} (h : u ⊆ s) (t : ℕ)
    (l : ∀ i ∈ s,2 ≤ i) :
    (∏ i ∈ s,bill a z t i) ≤ (∏ i ∈ s \ u, (i-1))^2 *
      ((∏ i ∈ s.filter (fun x => a x < t), a i^z i) * ∏ i ∈ u.filter (fun x => x<t), i^2) := by
  have eq : u.filter (fun x => x<t) = s.filter (fun x => x ∈ u ∧ x<t) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun a => ⟨h a.1,a⟩,fun a => a.2⟩
  rw [eq,← filter_notMem_eq_sdiff,← prod_pow,prod_filter,prod_filter,prod_filter,
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro i hi
  have r := l i hi
  by_cases c : i ∈ u
  · simp only [bill,c,not_true_eq_false,if_false,true_and,one_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by split;exact Nat.pow_le_pow_left (Nat.sub_le _ _) 2;exact le_rfl)
  simp only [bill,c,not_false_eq_true,if_true,false_and,if_false,mul_one]
  exact Nat.mul_le_mul_right _ (by split;exact le_rfl;exact Nat.one_le_pow _ _ (by omega))

end ManySingular

/- Height with a weighted replacement for one expensive power. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma raw_price {s u : Finset ℕ} {a z : ℕ → ℕ} {k : ℕ}
    (l : ∀ i ∈ s,2 ≤ i ∧ i ≤ a i) (h : u ⊆ s)
    (bound : ∀ t, (∃ i ∈ s, t ≤ a i) → t ≤ k * ∏ i ∈ s,bill a z t i) :
    let b := k*(∏ i ∈ s \ u, (i-1))^2
    b*((∏ i ∈ s,a i ^ z i)*(∏ i ∈ u, i^2)) ≤ b^((∏ i ∈ s,(z i+1))*3^u.card) := by
  intro b
  apply ordered_terms (fun i hi => ⟨lt_of_lt_of_le (by decide : 0 < 2) (l i hi).1,(l i hi).2⟩) h
  intro t ht
  exact (bound t ht).trans ((Nat.mul_le_mul_left k (bill_bound h t
    (fun i hi => (l i hi).1))).trans_eq (mul_assoc _ _ _).symm)

theorem weighted_price {s u : Finset ℕ} {a z : ℕ → ℕ} {k : ℕ}
    (l : ∀ i ∈ s,2 ≤ i ∧ i ≤ a i) (h : u ⊆ s)
    (bound : ∀ t, (∃ i ∈ s, t ≤ a i) → t ≤ k * ∏ i ∈ s,bill a z t i) :
    (∏ i ∈ s,a i ^ z i) ≤ (k*(∏ i ∈ s \ u, (i-1))^2)^(((∏ i ∈ s,(z i+1))-1)*3^u.card) := by
  have n : 0 < ∏ i ∈ s,(z i+1) := prod_pos fun i _ => Nat.succ_pos _
  apply intersection_bound n (raw_price l h bound)
  have f := raw_price l (empty_subset s) bound
  simp only [sdiff_empty,card_empty,prod_empty,pow_zero,mul_one] at f
  by_cases zero : k=0
  · have emp : s=∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have g := bound (a i) ⟨i,hi,le_rfl⟩
      have := l i hi
      rw [zero,zero_mul] at g
      omega
    simp [emp]
  have kp : 0 < k := Nat.pos_of_ne_zero zero
  have vp : 0 < ∏ i ∈ s,(i-1) := prod_pos fun i hi => Nat.sub_pos_of_lt (l i hi).1
  have a0 : (∏ i ∈ s,a i ^ z i) ≤ (k*(∏ i ∈ s,(i-1))^2)^((∏ i ∈ s,(z i+1))-1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k*(∏ i ∈ s,(i-1))^2 by positivity)
    rw [← pow_succ',Nat.sub_add_cancel n]
    exact f
  apply a0.trans
  apply Nat.pow_le_pow_left
  rw [← prod_sdiff h (f:=fun i => i-1),mul_pow,← mul_assoc,← prod_pow (s:=u)]
  exact Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _)
    fun i hi => Nat.pow_le_pow_left (Nat.sub_le i 1) _)

def timeOf (e : ℕ → ℕ) (p i : ℕ) := if i=p then H e p else V e i
def loadOf (p j i : ℕ) := if i=p then j else 1

lemma simple_fee {x : ℕ} (hx : 3 ≤ x) (e t : ℕ) :
    fee x e t ≤ (e+1)*((if x<t then (x-1)^2 else 1)*(if x^e<t then x^e else 1)) := by
  by_cases ht : t ≤ x
  · rw [fee,if_pos ht,if_neg (not_lt.mpr ht),one_mul]
    exact Nat.le_mul_of_pos_right _ (by split;exact Nat.pow_pos (by omega);decide)
  rw [if_pos (lt_of_not_ge ht)]
  rw [← mul_assoc]
  exact smaller (e:=e) (t:=t) hx

end ManySingular

/- Accounting separately for the shifted exponent of the distinguished prime. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma not_past {s : Finset ℕ} {p t : ℕ} : p ∉ past s p t := by simp [past]

lemma charge_left {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ} (a : Pivot s e p t)
    (j u : ℕ) :
    (∏ i ∈ past s p t, fee i (e i) u) ≤
      (∏ i ∈ past s p t,H e i)*(∏ i ∈ past s p t,bill (timeOf e p) (loadOf p j) u i) := by
  rw [← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro i hi
  have ne := (mem_erase.mp (mem_filter.mp hi).1).1
  have q := a.core.good i hi
  simp only [bill,timeOf,loadOf,if_neg ne,pow_one,H,V]
  exact simple_fee (FiveSingular.size q.1 q.2.1).1 (e i) u

lemma charge_short {s : Finset ℕ} {e : ℕ → ℕ} {p t u : ℕ} (a : Pivot s e p t)
    (j : ℕ) (h : u ≤ H e p) :
    (if p<u then p else 1) ≤ bill (timeOf e p) (loadOf p j) u p := by
  simp only [bill,timeOf,loadOf,if_true,if_neg (not_lt.mpr h),mul_one]
  have low := a.core.low
  split
  · have g := Nat.sub_add_cancel (show 1 ≤ p by omega)
    nlinarith
  exact le_rfl

lemma charge_long {s : Finset ℕ} {e : ℕ → ℕ} {p t u : ℕ} (a : Pivot s e p t)
    (h : H e p < u) (l : u < t) :
    u ≤ 3*s.card*(H e p*(p-1)^2*((∏ i ∈ past s p t, fee i (e i) u)*
      ∏ i ∈ nextSet s p t,H e i)) := by
  have d : u ≤ 3*s.card*(∏ i ∈ s, fee i (e i) u) :=
    thresholds.2.1 (s:=s) (e:=e) (t:=u) (fun i hi => (a.good i hi).1.two_le)
      (fun i hi => (a.good i hi).2.2) a.eq (a.first u l)
  have pt := a.core.high.trans_lt h
  have up := l.le.trans a.top
  have fe : fee p (e p) u=H e p*(p-1)^2 := by
    exact (if_neg pt.not_ge).trans (if_pos up)
  have z : (∏ i ∈ nextSet s p t, fee i (e i) u)=∏ i ∈ nextSet s p t,H e i :=
    prod_congr rfl fun i hi => if_pos (l.le.trans (le_of_not_gt (mem_filter.mp hi).2))
  rw [divide_support (t:=t) a.mem,fe,z] at d
  exact d

lemma quota {s : Finset ℕ} {e : ℕ → ℕ} {p t j c : ℕ} (a : Pivot s e p t)
    (pos : 0 < c) (charge : H e p*(∏ i ∈ nextSet s p t,H e i) ≤ c*H e p^j)
    (u : ℕ) (hu : ∃ i ∈ insert p (past s p t),u ≤ timeOf e p i) :
    u ≤ 3*s.card*c*(∏ i ∈ past s p t,H e i) *
      ∏ i ∈ insert p (past s p t),bill (timeOf e p) (loadOf p j) u i := by
  rw [prod_insert not_past]
  have v := charge_left a j u
  by_cases small : u ≤ H e p
  · have parts := a.parts
    have r : 2*(past s p t).card+3 ≤ 3*s.card*c :=
      (show 2*(past s p t).card+3 ≤ 3*s.card by omega).trans (Nat.le_mul_of_pos_right _ pos)
    exact (a.core.lower small).trans ((Nat.mul_le_mul (Nat.mul_le_mul r
      (charge_short a j small)) v).trans_eq (by ring))
  have hi := lt_of_not_ge small
  have pt := a.core.high.trans_lt hi
  have l : u < t := by
    obtain ⟨i,m,le⟩ := hu
    rcases mem_insert.mp m with rfl|hp
    · simp [timeOf] at le
      omega
    rw [timeOf,if_neg (mem_erase.mp (mem_filter.mp hp).1).1] at le
    exact le.trans_lt (a.done i hp)
  have be : bill (timeOf e p) (loadOf p j) u p = (p-1)^2*H e p^j := by
    simp only [bill,timeOf,loadOf,if_true,if_pos pt,if_pos hi]
  rw [be]
  linarith only [charge_long a hi l,Nat.mul_le_mul_left (3*s.card*(p-1)^2) (Nat.mul_le_mul charge v)]

end ManySingular

/- The first four bases can be included from the start in all three cost estimates. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma first_four {s v : Finset ℕ} {a b c d t : ℕ} (f : Front s a b c d v)
    (wide : 4 ≤ (s.filter fun x => x<t).card) :
    {a,b,c,d} ⊆ s.filter (fun x => x<t) := by
  have ab := f.order1
  have bc := f.order2
  have cd := f.order3
  have dt : d<t := by
    by_contra! h
    have sb : s.filter (fun x => x<t) ⊆ {a,b,c} := by
      intro i hi
      obtain ⟨m,l⟩ := mem_filter.mp hi
      rw [f.full,mem_insert,mem_insert,mem_insert] at m
      have n : i ∉ v := fun q => l.not_ge (h.trans (f.least i q))
      simp only [mem_insert,mem_singleton]
      tauto
    have k : ({a,b,c} : Finset ℕ).card=3 := by
      rw [card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;> simp <;> omega
    have := card_le_card sb
    omega
  have hd := f.mem
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rw [mem_filter,f.full]
  simp only [mem_insert]
  grind

lemma left_keys {s v : Finset ℕ} {a b c d p t : ℕ} {e : ℕ → ℕ}
    (f : Front s a b c d v) (g : Pivot s e p t) (h : 5 ≤ s.card) :
    ∃ u ⊆ insert p (past s p t), u.card=(past s p t).card-3 ∧
      (∏ i ∈ insert p (past s p t) \ u, (i-1)) = (a-1)*(b-1)*(c-1)*(d-1) := by
  have ab := f.order1
  have bc := f.order2
  have cd := f.order3
  have eq : insert p (past s p t) = s.filter (fun x => x<t) := by
    ext x
    simp only [past,mem_insert,mem_filter,mem_erase]
    have := g.mid
    have := g.mem
    grind
  have sub : {a,b,c,d} ⊆ insert p (past s p t) := by
    rw [eq]
    apply first_four f
    rw [← eq,card_insert_of_notMem not_past]
    exact (g.four h).trans (Nat.le_succ _)
  have size : ({a,b,c,d} : Finset ℕ).card=4 := by
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;>
      simp <;> omega
  refine ⟨insert p (past s p t) \ {a,b,c,d},sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset sub,size,card_insert_of_notMem not_past]
    omega
  rw [Finset.sdiff_sdiff_eq_self sub,prod_insert,prod_insert,prod_insert,prod_singleton] <;>
    simp [mul_assoc] <;> omega

end ManySingular

/- A uniform bound on the earlier product with the exceptional exponent in place of its power. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma event_low {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ} (a : Pivot s e p t)
    (i : ℕ) (hi : i ∈ insert p (past s p t)) :
    2 ≤ i ∧ i ≤ timeOf e p i := by
  rcases mem_insert.mp hi with rfl|u
  · rw [timeOf,if_pos rfl]
    exact ⟨a.core.prime.two_le,a.core.high⟩
  rw [timeOf,if_neg (mem_erase.mp (mem_filter.mp u).1).1]
  exact ⟨(a.core.good i u).1.two_le,Nat.le_self_pow (a.core.good i u).2.2.ne' i⟩

lemma product_times {s : Finset ℕ} {e : ℕ → ℕ} {p t j : ℕ} :
    (∏ i ∈ insert p (past s p t),timeOf e p i ^ loadOf p j i) =
      H e p ^ j*(∏ i ∈ past s p t,V e i) ∧
    (∏ i ∈ insert p (past s p t),(loadOf p j i+1)) = (j+1)*2^(past s p t).card := by
  rw [prod_insert not_past,prod_insert not_past]
  have z : (∏ i ∈ past s p t,timeOf e p i ^ loadOf p j i) = ∏ i ∈ past s p t,V e i := by
    refine prod_congr rfl fun i hi => ?_
    have ne := (mem_erase.mp (mem_filter.mp hi).1).1
    simp [timeOf,loadOf,ne]
  have w : (∏ i ∈ past s p t,(loadOf p j i+1)) = 2^(past s p t).card := by
    rw [← prod_const]
    refine prod_congr rfl fun i hi => ?_
    simp [loadOf,(mem_erase.mp (mem_filter.mp hi).1).1]
  rw [z,w]
  simp [timeOf,loadOf]

lemma projected_product {s v : Finset ℕ} {e : ℕ → ℕ} {p t j c a b d x : ℕ}
    (f : Front s a b d x v) (g : Pivot s e p t) (h : 5 ≤ s.card)
    (pos : 0 < c) (charge : H e p*(∏ i ∈ nextSet s p t,H e i) ≤ c*H e p^j) :
    let l := past s p t
    let B := 3*s.card*c*(∏ i ∈ l,H e i)*((a-1)*(b-1)*(d-1)*(x-1))^2
    H e p^j*(∏ i ∈ l,V e i) ≤ B^(((j+1)*2^l.card-1)*3^(l.card-3)) := by
  obtain ⟨u,sub,count,head⟩ := left_keys f g h
  have t0 := weighted_price (event_low g) sub (quota g pos charge)
  obtain ⟨pow,weights⟩ := product_times (s:=s) (p:=p) (e:=e) (j:=j) (t:=t)
  rw [pow,head,count,weights] at t0
  exact t0

end ManySingular

/- Bounds on the shifted exponent and the remaining unknown bases. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma projected_cut {s u : Finset ℕ} {e : ℕ → ℕ} {p t j c : ℕ}
    (a : Pivot s e p t) (sub : u ⊆ insert p (past s p t))
    (pos : 0 < c) (charge : H e p*(∏ i ∈ nextSet s p t,H e i) ≤ c*H e p^j)
    (x : ℕ) (hx : ∃ i ∈ insert p (past s p t),x ≤ timeOf e p i) :
    let l := insert p (past s p t)
    let k := 3*s.card*c*(∏ i ∈ past s p t,H e i)*(∏ i ∈ l \ u,(i-1))^2
    x ≤ k*((∏ i ∈ l.filter (fun y => timeOf e p y < x),timeOf e p i ^ loadOf p j i)*
      ∏ i ∈ u.filter (fun y => y<x),i^2) := by
  intro l k
  have b := bill_bound (a:=timeOf e p) (z:=loadOf p j) sub x
    (fun i hi => (event_low a i hi).1)
  exact (quota a pos charge x hx).trans ((Nat.mul_le_mul_left _ b).trans_eq (mul_assoc _ _ _).symm)

lemma peak_cost {s u : Finset ℕ} {e : ℕ → ℕ} {p t j c : ℕ}
    (a : Pivot s e p t) (sub : u ⊆ insert p (past s p t))
    (pos : 0 < c) (charge : H e p*(∏ i ∈ nextSet s p t,H e i) ≤ c*H e p^j) :
    let l := past s p t
    let k := 3*s.card*c*(∏ i ∈ l,H e i)*(∏ i ∈ insert p l \ u,(i-1))^2
    H e p ≤ k^(2^l.card*3^u.card) := by
  intro l k
  have kp : 0 < k := by
    have d := tau_pos l e
    have n := card_pos.mpr (show s.Nonempty from ⟨p,a.mem⟩)
    have w : 0 < ∏ i ∈ insert p l \ u,(i-1) := prod_pos fun i hi =>
      Nat.sub_pos_of_lt (event_low a i (mem_sdiff.mp hi).1).1
    unfold k
    positivity
  have pp (i : ℕ) (hi : i ∈ u) : 0 < i :=
    lt_of_lt_of_le (by decide : 0 < 2) (event_low a i (sub hi)).1
  apply joint_prefix (s:=l) (a:=V e) kp (fun i hi => Nat.pow_pos (a.core.good i hi).1.pos) pp
  intro x hx
  have z := projected_cut a sub pos charge x
    ⟨p,mem_insert_self _ _,by simpa only [timeOf,if_true] using hx⟩
  have f : (∏ i ∈ (insert p l).filter (fun y => timeOf e p y < x),timeOf e p i ^ loadOf p j i) =
      ∏ i ∈ l.filter (fun y => V e y < x),V e i := by
    rw [prod_filter,prod_insert not_past,prod_filter]
    have n : ¬timeOf e p p < x := by simpa [timeOf] using hx
    rw [if_neg n,one_mul]
    refine prod_congr rfl fun i hi => ?_
    have ne := (mem_erase.mp (mem_filter.mp hi).1).1
    simp [timeOf,loadOf,ne]
  dsimp only at z
  dsimp only [l] at f
  rw [f] at z
  exact z

lemma projected_peak {s v : Finset ℕ} {e : ℕ → ℕ} {p t j c a b d x : ℕ}
    (f : Front s a b d x v) (g : Pivot s e p t) (h : 5 ≤ s.card)
    (pos : 0 < c) (charge : H e p*(∏ i ∈ nextSet s p t,H e i) ≤ c*H e p^j) :
    let l := past s p t
    let B := 3*s.card*c*(∏ i ∈ l,H e i)*((a-1)*(b-1)*(d-1)*(x-1))^2
    H e p ≤ B^(2^l.card*3^(l.card-3)) := by
  obtain ⟨u,sub,count,head⟩ := left_keys f g h
  have z := peak_cost g sub pos charge
  dsimp only at z
  rw [count,head] at z
  exact z

end ManySingular

/- Four ordered factors in an arbitrary subset of the support. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma ordered_four {s v w : Finset ℕ} {a b c d : ℕ} (f : Front s a b c d v)
    (h : w ⊆ s) (n : w.card=4) :
    ∃ r t u x : ℕ, a ≤ r ∧ b ≤ t ∧ c ≤ u ∧ d ≤ x ∧
      r < t ∧ t < u ∧ u < x ∧ w={r,t,u,x} ∧
      ∀ F : ℕ → ℕ, (∏ i ∈ w,F i) = F r*F t*F u*F x := by
  obtain ⟨r,r',hr,l,m,g⟩ := pop (k:=3) n
  obtain ⟨t,t',ht,l',m',g'⟩ := pop (k:=2) m
  obtain ⟨u,u',hu,l'',m'',g''⟩ := pop (k:=1) m'
  obtain ⟨x,xe⟩ := card_eq_one.mp m''
  have rt := g t (by rw [l'];simp)
  have tu := g' u (by rw [l''];simp)
  have ux := g'' x (by rw [xe];simp)
  have w0 : w={r,t,u,x} := by rw [l,l',l'',xe]
  have z (y : ℕ) (hy : y ∈ w) : y=a ∨ y=b ∨ y=c ∨ d ≤ y := by
    have q := h hy
    rw [f.full,mem_insert,mem_insert,mem_insert] at q
    exact q.imp_right (fun k => k.imp_right (fun i => i.imp_right (f.least y)))
  have ab := f.order1
  have bc := f.order2
  have cd := f.order3
  have z1 := z r (by rw [w0];simp)
  have z2 := z t (by rw [w0];simp)
  have z3 := z u (by rw [w0];simp)
  have z4 := z x (by rw [w0];simp)
  refine ⟨r,t,u,x,by omega,by omega,by omega,by omega,rt,tu,ux,w0,?_⟩
  intro F
  rw [w0,prod_insert,prod_insert,prod_insert,prod_singleton] <;> simp [mul_assoc] <;> omega

lemma four_weight {p q r x i j k l a b c d t : ℕ}
    (A : 2^a ≤ p^10) (B : 2^b ≤ q^10) (C : 2^c ≤ r^10)
    (D : 2^d ≤ x^10) (total : a+b+c+d ≤ 810)
    (h : p^i*q^j*r^k*x^l < 2^((t+1)*93)) :
    ((i+1)*(j+1)*(k+1)*(l+1))*(256*(a*b*c*d)) ≤ (930*(t+1)+810)^4 := by
  have w : a*i+b*j+c*k+d*l < ((t+1)*93)*10 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    have u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ManyRegular.raise A i)
      (ManyRegular.raise B j)) (ManyRegular.raise C k)) (ManyRegular.raise D l)
    simp only [← mul_pow,← pow_add] at u
    rw [pow_mul 2 ((t+1)*93)]
    exact u.trans_lt (Nat.pow_lt_pow_left h (by decide))
  have v : a*(i+1)+b*(j+1)+c*(k+1)+d*(l+1) ≤ 930*(t+1)+810 := by
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  exact le_trans (le_of_eq (by ring))
    ((ManyRegular.mean_four _ _ _ _).trans (Nat.pow_le_pow_left v _))

end ManySingular

/- Self-bounding a product of four prime powers. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma compare_four {c w b t : ℕ} (h : 12 ≤ b)
    (test : c*(930*(b+1)+810)^4 < 2^b*w) (ht : b ≤ t) :
    c*(930*(t+1)+810)^4 < 2^t*w := by
  induction t, ht using Nat.le_induction with
  | base => exact test
  | succ i le ih =>
    have u : 12*(930*(i+1+1)+810) ≤ 13*(930*(i+1)+810) := by omega
    apply Nat.lt_of_mul_lt_mul_left _ (a:=12^4)
    calc
      _ = c*(12*(930*(i+1+1)+810))^4 := by rw [mul_pow,mul_left_comm]
      _ ≤ c*(13*(930*(i+1)+810))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)
      _ = 13^4*(c*(930*(i+1)+810)^4) := by rw [mul_pow,mul_left_comm]
      _ < 13^4*(2^i*w) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ (2*12^4)*(2^i*w) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [pow_succ 2 i]; ring

lemma block_cap {v tau c w b : ℕ} (hb : 12 ≤ b)
    (test : 36*c^2*(930*(b+1)+810)^4 < 2^b*w)
    (bound : v ≤ (36*tau*c^2)^93)
    (size : ∀ t, v < 2^((t+1)*93) → tau*w ≤ (930*(t+1)+810)^4) :
    36*tau*c^2 < 2^b ∧ v < 2^(b*93) := by
  let k := 36*tau*c^2
  have sm : k < 2^b := by
    by_contra! h
    let l := Nat.log 2 k
    have le : b ≤ l := Nat.le_log_of_pow_le (by decide) h
    have v' : v < 2^((l+1)*93) := by
      rw [pow_mul]
      exact bound.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) k) (by decide))
    have hK : 0 < k := lt_of_lt_of_le (by positivity) h
    apply (compare_four hb test le).not_ge
    apply le_trans (Nat.mul_le_mul_right w (Nat.pow_log_le_self 2 hK.ne'))
    apply le_trans _ (Nat.mul_le_mul_left (36*c^2) (size l v'))
    unfold k
    exact le_of_eq (by ring)
  refine ⟨sm,bound.trans_lt ?_⟩
  rw [pow_mul]
  exact Nat.pow_lt_pow_left sm (by decide)

end ManySingular

/- Two simultaneous bounds after removing the last prime. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma block_cost {s v : Finset ℕ} {b c d p t : ℕ} {e : ℕ → ℕ}
    (f : Front s 3 b c d v) (g : Pivot s e p t) (h : s.card=6) :
    let l := past s p t
    let k := 36*(∏ i ∈ l,H e i)*((3-1)*(b-1)*(c-1)*(d-1))^2
    H e p*(∏ i ∈ l,V e i) ≤ k^93 ∧ H e p ≤ k^48 := by
  obtain ⟨hl,q,nq,fq⟩ := six_one g h (by rw [f.full];simp)
  have pay : H e p*(∏ i ∈ nextSet s p t,H e i) ≤ 2*H e p^1 := by
    rw [nq,prod_singleton,pow_one]
    simp [H,fq,mul_comm]
  have z := projected_product f g (by omega) (by decide : 0 < 2) pay
  have y := projected_peak f g (by omega) (by decide : 0 < 2) pay
  dsimp only at z y
  rw [h,hl,pow_one] at z
  rw [h,hl] at y
  exact ⟨z,y⟩

end ManySingular

/- Explicit bounds with the first three primes fixed. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

def blockBits (b c : ℕ) : ℕ :=
  if b=5 then (if c=7 then 150 else if c=11 then 166 else if c=13 then 187 else 86)
  else 86

set_option maxHeartbeats 1500000 in
lemma block_limits {s v : Finset ℕ} {b c d p t : ℕ} {e : ℕ → ℕ}
    (f : Front s 3 b c d v) (g : Pivot s e p t) (h : s.card=6) :
    let l := past s p t
    let k := 36*(∏ i ∈ l,H e i)*((3-1)*(b-1)*(c-1)*(d-1))^2
    k < 2^(blockBits b c) ∧ H e p*(∏ i ∈ l,V e i) < 2^(blockBits b c*93) := by
  intro l k
  obtain ⟨_,_,_,_,lb,lc,ld,_,_,_,_⟩ := f.last_two g.good h
  have n : l.card=4 := (six_one g h (by rw [f.full];simp)).1
  have sub : l ⊆ s := fun _ hi => (mem_erase.mp (mem_filter.mp hi).1).2
  obtain ⟨r,x,y,z,lr,lx,ly,lz,_,_,_,_,w⟩ := ordered_four f sub n
  have bound := (block_cost f g h).1
  have test {C B j i : ℕ} (p0 : (3-1)*(b-1)*(c-1)*(d-1) ≤ C)
      (b0 : 12 ≤ B) (cy : 2^j ≤ c^10) (dz : 2^i ≤ d^10)
      (total : 15+23+j+i ≤ 810) (ok : 36*C^2*(930*(B+1)+810)^4 < 2^B*(256*(15*23*j*i))) :
      k < 2^B ∧ H e p*(∏ i ∈ l,V e i) < 2^(B*93) := by
    have le := Nat.mul_le_mul_left (36*(∏ i ∈ l,H e i)) (Nat.pow_le_pow_left p0 2)
    have lim (a : ℕ) (u : H e p*(∏ i ∈ l,V e i) < 2^((a+1)*93)) :
        (∏ i ∈ l,H e i)*(256*(15*23*j*i)) ≤ (930*(a+1)+810)^4 := by
      have up := (Nat.le_mul_of_pos_left _ (Nat.succ_pos (e p))).trans_lt u
      rw [w] at up ⊢
      exact four_weight ((by decide : 2^15 ≤ 3^10).trans (Nat.pow_le_pow_left lr 10))
        ((by decide : 2^23 ≤ 5^10).trans (Nat.pow_le_pow_left (lb.trans lx) 10))
        (cy.trans (Nat.pow_le_pow_left ly 10)) (dz.trans (Nat.pow_le_pow_left lz 10)) total up
    obtain ⟨m,u⟩ := block_cap b0 ok (bound.trans (Nat.pow_le_pow_left le _)) lim
    exact ⟨le.trans_lt m,u⟩
  have low := (by decide : 2^34 ≤ 11^10).trans (Nat.pow_le_pow_left ld 10)
  have d0 := f.fourth
  rw [h] at d0
  by_cases dense : b=5 ∧ (c=7 ∨ c=11 ∨ c=13)
  · obtain ⟨rfl,z0⟩ := dense
    rcases z0 with rfl|rfl|rfl
    · change d ≤ 2^46*3 at d0
      by_cases small : d ≤ 2^44
      · exact test (C:=48*2^44) (B:=150) (j:=28) (i:=34) (by omega) (by decide)
          (by decide) low (by decide) (by decide +kernel)
      exact test (C:=48*2^46*3) (B:=150) (j:=28) (i:=440) (by omega) (by decide)
        (by decide) ((by decide +kernel : 2^440 ≤ (2^44)^10).trans
          (Nat.pow_le_pow_left (by omega) 10)) (by decide) (by decide +kernel)
    · change d ≤ 2^53*3 at d0
      by_cases small : d ≤ 2^51
      · exact test (C:=80*2^51) (B:=166) (j:=34) (i:=34) (by omega) (by decide)
          (by decide) low (by decide) (by decide +kernel)
      exact test (C:=80*2^53*3) (B:=166) (j:=34) (i:=510) (by omega) (by decide)
        (by decide) ((by decide +kernel : 2^510 ≤ (2^51)^10).trans
          (Nat.pow_le_pow_left (by omega) 10)) (by decide) (by decide +kernel)
    · change d ≤ 2^63*3 at d0
      by_cases small : d ≤ 2^61
      · exact test (C:=96*2^61) (B:=187) (j:=37) (i:=34) (by omega) (by decide)
          (by decide) low (by decide) (by decide +kernel)
      exact test (C:=96*2^63*3) (B:=187) (j:=37) (i:=610) (by omega) (by decide)
        (by decide) ((by decide +kernel : 2^610 ≤ (2^61)^10).trans
          (Nat.pow_le_pow_left (by omega) 10)) (by decide) (by decide +kernel)
  have eq : blockBits b c=86 := by unfold blockBits;split_ifs <;> omega
  have m : coefficient b c=256 := by unfold coefficient;split_ifs <;> omega
  rw [eq]
  rw [m] at d0
  have bp := f.second
  have cp := f.third
  have cost := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 3-1 ≤ 2 by decide)
    (show b-1 ≤ 19 by omega)) (show c-1 ≤ 63 by omega)) (show d-1 ≤ 768 by omega)
  exact test (C:=2*19*63*768) (B:=86) (j:=28) (i:=34) cost (by decide)
    ((by decide : 2^28 ≤ 7^10).trans (Nat.pow_le_pow_left lc 10)) low (by decide) (by decide +kernel)

end ManySingular

/- Reconstruct the first unbounded prime and its multiplicity using two complementary divisors. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma indices {A B C D p k R J : ℕ} (hp : 3 ≤ p) (hk : 0 < k)
    (hr : 0 < R) (hj : 0 < J)
    (ha : A*D = (p-1)*R) (hc : 2*C*D = p*R+J) (hb : B=R+(p-1)*k*J) :
    let v := D*(2*C-A)
    v=R+J ∧ v<B ∧ J ∣ B-v ∧ R ∣ A*D ∧ p=A*D/R+1 ∧ k=(B-R)/((p-1)*J) := by
  intro v
  have high : v=R+J := by
    unfold v
    rw [Nat.mul_sub, mul_comm D (2*C),mul_comm D A,hc,ha]
    have y : p*R=(p-1)*R+R := by rw [← Nat.succ_mul, show (p-1).succ=p by omega]
    rw [y]
    omega
  have l : 1 < (p-1)*k := (show 1 < p-1 by omega).trans_le (Nat.le_mul_of_pos_right _ hk)
  have w : v < B := by
    have := Nat.mul_lt_mul_of_pos_right l hj
    rw [one_mul] at this
    omega
  refine ⟨high,w,?_,?_,?_,?_⟩
  · rw [high,hb,Nat.add_sub_add_left]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_refl _)
  · rw [ha]
    exact dvd_mul_left _ _
  · rw [ha,Nat.mul_div_cancel _ hr,Nat.sub_add_cancel (by omega)]
  · rw [hb,Nat.add_sub_cancel_left,mul_right_comm,Nat.mul_div_cancel_left _ (Nat.mul_pos (by omega) hj)]

end ManySingular

/- A strict margin for the totient ratio of the completed block. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma off_six {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) (h : 3 ∉ s) (l : 3 ≤ s.card) :
    6*(∏ i ∈ s,G e i) ≤ ∏ i ∈ s,M e i := by
  have cmp (n : ℕ) (u : 3 ≤ n) : 6^n*6 ≤ 11^n := by
    induction n,u using Nat.le_induction with
    | base => decide
    | succ i ge ih => rw [pow_succ,pow_succ];omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6^s.card by positivity)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (cmp _ l)).trans (a.others h)

lemma off_radical {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) :
    (∏ i ∈ s,(i-1))*(∏ i ∈ s,M e i) ≤ (∏ i ∈ s,i)*(∏ i ∈ s,Z e i) := by
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun i hi => (Nat.le_add_right _ _).trans_eq (telescoping (a.low hi) (e i)).2)

lemma rich_three {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) (h : 3 ∈ s) :
    4*V e 3 ≤ 3*G e 3 ∧ 2*M e 3+G e 3=3*Z e 3 := by
  have z : 2*G e 3+1=3*V e 3 := (telescoping (by decide : 3 ≤ 3) (e 3)).1
  have v : 3 ≤ V e 3 := Nat.le_self_pow (a 3 h).2.2.ne' 3
  exact ⟨by omega,(telescoping (by decide : 3 ≤ 3) (e 3)).2⟩

end ManySingular

/- Extract a quantitative ratio from the local moment inequality. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma raise_ratio {h V G M Z A B C f r : ℕ} (fp : 0 < f)
    (v : 4*V ≤ 3*G) (m : 2*M+G=3*Z) (z : Z=h*V)
    (ab : 6*B ≤ A) (ac : f*A ≤ r*C)
    (rich : 4*(Z*C)<2*(M*A)+G*B) :
    36*h*f+10*r < 27*h*r := by
  have t : 36*h*C+10*A < 27*h*A := by
    apply Nat.lt_of_mul_lt_mul_left (a:=V)
    rw [z] at rich m
    linarith only [rich,congrArg (fun y => y*A) m,Nat.mul_le_mul_right A v,
      Nat.mul_le_mul_left G ab]
  have lt : 10 < 27*h := Nat.lt_of_mul_lt_mul_right (a:=A) (by linarith only [t,Nat.zero_le (h*C)])
  apply Nat.lt_of_mul_lt_mul_right (a:=C)
  have w := Nat.mul_le_mul_left (27*h-10) ac
  linarith only [Nat.mul_lt_mul_of_pos_right t fp,w,
    congrArg (fun y => y*f*A) (Nat.sub_add_cancel lt.le),
    congrArg (fun y => y*r*C) (Nat.sub_add_cancel lt.le)]

lemma margin {s : Finset ℕ} {e : ℕ → ℕ} (a : Plain s e) (ht : 3 ∈ s) (hc : 4 ≤ s.card)
    (w : 4*(∏ i ∈ s,Z e i)<2*(∏ i ∈ s,M e i)+(∏ i ∈ s,G e i)) :
    let f := ∏ i ∈ s,(i-1)
    let r := ∏ i ∈ s,i
    27*H e 3*(2*f)+10*r < 27*H e 3*r := by
  let t := s.erase 3
  have b : Plain t e := a.sub (erase_subset _ _)
  have lt : t.card+1=s.card := card_erase_add_one ht
  have fp : 0 < ∏ i ∈ t,(i-1) := prod_pos fun i hi => by have := b.low hi;omega
  obtain ⟨v,m⟩ := rich_three a ht
  rw [← mul_prod_erase s (M e) ht,← mul_prod_erase s (G e) ht,← mul_prod_erase s (Z e) ht] at w
  have z := raise_ratio fp v m (rfl : Z e 3=H e 3*V e 3)
    (off_six b (notMem_erase _ _) (by omega)) (off_radical b) w
  dsimp only
  rw [← mul_prod_erase s (fun i => i-1) ht,← mul_prod_erase s (fun i => i) ht]
  change 27*H e 3*(2*(2*(∏ i ∈ t,(i-1))))+10*(3*(∏ i ∈ t,i))<27*H e 3*(3*(∏ i ∈ t,i))
  unfold H
  linarith only [z]

end ManySingular

/- The nine candidate pairs for the second and third completed primes. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma jump {p a b : ℕ} (hp : p.Prime) (ha : a ≤ p)
    (w : ∀ i : Fin (b-a), ¬Nat.Prime (a+i.val)) : b ≤ p := by
  by_contra! h
  have v := w ⟨p-a,by omega⟩
  exact v (by simpa only [Nat.add_sub_of_le ha] using hp)

lemma lower_triple {b c d x y z h k : ℕ}
    (ineq : h*(b-1)*(c-1)*(d-1)<k*b*c*d)
    (test : k*x*y*z ≤ h*(x-1)*(y-1)*(z-1))
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (xb : x ≤ b) (yc : y ≤ c) (zd : z ≤ d) : False := by
  have v := Nat.mul_le_mul (Nat.mul_le_mul (ratio_step hx xb) (ratio_step hy yc)) (ratio_step hz zd)
  have pos : 0 < x*y*z := by positivity
  linarith only [Nat.mul_lt_mul_of_pos_right ineq pos,Nat.mul_le_mul_left h v,
    Nat.mul_le_mul_right (b*c*d) test]

def Shapes (b c d : ℕ) :=
  b=5 ∧ (c=7 ∨ c=11 ∨ c=13 ∨ (c=17 ∧ d≤251) ∨ (c=19 ∧ d≤89) ∨
    (c=23 ∧ d≤47) ∨ (c=29 ∧ d=31)) ∨
  b=7 ∧ ((c=11 ∧ d≤23) ∨ (c=13 ∧ d≤19))

set_option maxHeartbeats 920000 in
lemma shapes {b c d : ℕ} (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (hb : 5 ≤ b) (bc : b<c) (cd : c<d)
    (u : 4*(b-1)*(c-1)*(d-1)<3*b*c*d) : Shapes b c d := by
  have l : b<11 := by
    by_contra! h
    have hc : 13 ≤ c := jump (a:=12) pc (by omega) (by decide)
    have hd : 17 ≤ d := jump (a:=14) pd (by omega) (by decide)
    exact lower_triple u (x:=11) (y:=13) (z:=17) (by decide) (by decide) (by decide) (by decide) h hc hd
  have b2 : b=5 ∨ b=7 := by interval_cases b <;> first | omega | revert pb;decide
  unfold Shapes
  rcases b2 with rfl|rfl
  · left
    refine ⟨rfl,?_⟩
    have z : c<31 := by
      by_contra! h
      have hd : 37 ≤ d := jump (a:=32) pd (by omega) (by decide)
      exact lower_triple u (x:=5) (y:=31) (z:=37) (by decide) (by decide) (by decide) (by decide) le_rfl h hd
    have cl : c=7 ∨ c=11 ∨ c=13 ∨ c=17 ∨ c=19 ∨ c=23 ∨ c=29 := by
      have test : ∀ i : Fin 31, 5 < i.val → i.val.Prime →
          i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 := by decide +kernel
      exact test ⟨c,z⟩ bc pc
    rcases cl with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp
    · simp
    · simp
    · have h : d≤251 := by
        by_contra! q
        have v : 256 ≤ d := jump (a:=252) pd q (by decide +kernel)
        omega
      simp [h]
    · have h : d≤89 := by
        by_contra! q
        have v : 96 ≤ d := jump (a:=90) pd q (by decide +kernel)
        omega
      simp [h]
    · have h : d≤47 := by
        by_contra! q
        have v : 51 ≤ d := jump (a:=48) pd q (by decide)
        omega
      simp [h]
    have h : d=31 := by
      have m : 31 ≤ d := jump (a:=30) pd cd (by decide)
      by_contra n
      have v : 35 ≤ d := jump (a:=32) pd (by omega) (by decide)
      omega
    simp [h]
  right
  refine ⟨rfl,?_⟩
  have z : c<17 := by
    by_contra! h
    exact lower_triple u (x:=7) (y:=17) (z:=18) (by decide) (by decide) (by decide) (by decide)
      le_rfl h (by omega)
  have cl : c=11 ∨ c=13 := by interval_cases c <;> first | omega | revert pc;decide
  rcases cl with rfl|rfl
  · have h : d≤23 := by
      by_contra! q
      have v : 27 ≤ d := jump (a:=24) pd q (by decide)
      omega
    simp [h]
  have h : d≤19 := by omega
  simp [h]

end ManySingular

/- Restriction on the completed primes and the exponent of three. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma candidates {s v l : Finset ℕ} {e : ℕ → ℕ} {b c d : ℕ}
    (f : Front s 3 b c d v) (sub : l ⊆ s) (a : Plain l e) (ht : 3 ∈ l) (hc : l.card=4)
    (w : 4*(∏ i ∈ l,Z e i)<2*(∏ i ∈ l,M e i)+(∏ i ∈ l,G e i)) :
    2 ≤ e 3 ∧ ∃ x y z : ℕ, l={3,x,y,z} ∧ 3<x ∧ x<y ∧ y<z ∧ Shapes x y z := by
  obtain ⟨r,x,y,z,lr,_,_,_,rx,xy,yz,eq,row⟩ := ordered_four f sub hc
  have r3 : r=3 := by
    have := ht
    simp only [eq,mem_insert,mem_singleton] at this
    omega
  subst r
  have px := (a x (by rw [eq];simp)).1
  have py := (a y (by rw [eq];simp)).1
  have pz := (a z (by rw [eq];simp)).1
  have h5 : 5 ≤ x := jump (a:=4) px rx (by decide)
  have h7 : 7 ≤ y := jump (a:=6) py (by omega) (by decide)
  have h11 : 11 ≤ z := jump (a:=8) pz (by omega) (by decide)
  have u := margin a ht hc.ge w
  dsimp only at u
  rw [row,row] at u
  change 27*H e 3*(2*(2*(x-1)*(y-1)*(z-1)))+10*(3*x*y*z) < 27*H e 3*(3*x*y*z) at u
  have high : 2 ≤ e 3 := by
    by_contra! h
    have v := (a 3 ht).2.2
    rw [show H e 3=2 by unfold H;omega] at u
    have r : 72*(x-1)*(y-1)*(z-1)<44*x*y*z := by linarith only [u]
    exact lower_triple r (x:=5) (y:=7) (z:=11) (by decide) (by decide) (by decide) (by decide)
      h5 h7 h11
  have v : 4*(x-1)*(y-1)*(z-1)<3*x*y*z := by
    apply Nat.lt_of_mul_lt_mul_left (a:=27*H e 3)
    linarith only [u,Nat.zero_le (x*y*z)]
  exact ⟨high,x,y,z,eq,rx,xy,yz,shapes px py pz h5 xy yz v⟩

end ManySingular

/- The first three completed primes precede the exceptional prime. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma min_pivot {l : Finset ℕ} {e : ℕ → ℕ} {p D : ℕ} (a : Plain l e)
    (ht : 3 ∈ l) (hc : 4 ≤ l.card) (he : 2 ≤ e 3) (hp : p.Prime) (lo : 2 ≤ D)
    (u : (∏ i ∈ l,M e i)*D < (p-1)*(∏ i ∈ l,G e i)) : 37 ≤ p := by
  have v : 5*G e 3 ≤ 2*M e 3 := by
    by_cases w : e 3=2
    · simp only [ManyRegular.G,M,w]
      decide
    have r := (local_ratio (by decide : 3 ≤ 3) (show 0 < e 3 by omega)).1
    have v := Nat.mul_le_mul_right (geom 3 (e 3+1)) (show 12 ≤ 3*(e 3+1) by omega)
    unfold ManyRegular.G M
    omega
  have b : Plain (l.erase 3) e := a.sub (erase_subset _ _)
  have size := card_erase_add_one ht
  have c := off_six b (notMem_erase _ _) (by omega)
  have f : 30*(∏ i ∈ l,G e i) ≤ (∏ i ∈ l,M e i)*D := by
    apply le_trans _ (Nat.mul_le_mul_left _ lo)
    rw [← mul_prod_erase l (M e) ht,← mul_prod_erase l (G e) ht]
    linarith only [Nat.mul_le_mul v c]
  have z : 30 < p-1 := Nat.lt_of_mul_lt_mul_right (f.trans_lt u)
  exact jump (a:=32) hp (by omega) (by decide)

lemma first_pair {s v l : Finset ℕ} {b c d x y z p t : ℕ}
    (f : Front s 3 b c d v) (eq : past s p t=l)
    (row : l={3,x,y,z}) (xy : x<y) (yz : y<z) (shape : Shapes x y z)
    (hp : 37 ≤ p) (pt : p<t) : b=x ∧ c=y := by
  have ab := f.order1
  have bc := f.order2
  have cd := f.order3
  have byp : y < p := by unfold Shapes at shape;omega
  have sub : l ⊆ s := by
    rw [← eq]
    exact fun _ h => (mem_erase.mp (mem_filter.mp h).1).2
  have small (i : ℕ) (hi : i ∈ l) : i=3 ∨ i=b ∨ i=c ∨ d ≤ i := by
    have m := sub hi
    rw [f.full,mem_insert,mem_insert,mem_insert] at m
    exact m.imp_right fun h => h.imp_right fun w => w.imp_right (f.least i)
  have sx := small x (by rw [row];simp)
  have sy := small y (by rw [row];simp)
  have x3 : 3<x := by unfold Shapes at shape;omega
  have v1 : b ∈ l := by
    rw [← eq]
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,by rw [f.full];simp⟩,by omega⟩
  rw [row,mem_insert,mem_insert,mem_insert,mem_singleton] at v1
  have v2 : c ∈ l := by
    rw [← eq]
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,by rw [f.full];simp⟩,by omega⟩
  rw [row,mem_insert,mem_insert,mem_insert,mem_singleton] at v2
  omega

end ManySingular

/- A pair of complementary divisors, valid with any number of later primes. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma later_floor {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ} (a : Pivot s e p t) :
    2 ≤ ∏ i ∈ nextSet s p t,H e i := by
  obtain ⟨i,hi⟩ := a.later
  rw [← mul_prod_erase _ (H e) hi]
  exact (show 2 ≤ H e i from Nat.succ_le_succ (a.group i hi).2.2).trans
    (Nat.le_mul_of_pos_right _ (tau_pos _ e))

lemma pivot_divisors {s : Finset ℕ} {e : ℕ → ℕ} {p t D : ℕ} (a : Pivot s e p t)
    (dn : (∏ i ∈ nextSet s p t,H e i)=D) :
    let l := past s p t
    let A := ∏ i ∈ l,M e i
    let B := ∏ i ∈ l,G e i
    let C := ∏ i ∈ l,Z e i
    let v := D*(2*C-A)
    A<2*C ∧ 4*C<2*A+B ∧ v<B ∧
    ∃ J : ℕ, 0<J ∧ J<v ∧ J ∣ B-v ∧
      let R := v-J
      R ∣ A*D ∧ p=A*D/R+1 ∧
      let k := (B-R)/((p-1)*J)
      0<k ∧ H e p=p*k ∧ A*D=(p-1)*R ∧ 2*C*D=p*R+J ∧ B=R+(p-1)*k*J := by
  intro l A B C v
  have int := a.core.integral
  have large := later_floor a
  rw [dn] at int large
  obtain ⟨k,R,J,hk,hr,hj,he,ha,hc,hb⟩ := int
  obtain ⟨h0,w,u,z,p0,k0⟩ := indices a.core.low hk hr hj ha hc hb
  change v=R+J at h0
  change v<B at w
  have lo : 2*(2*C-A) < B := (Nat.mul_le_mul_right _ large).trans_lt w
  have ne : 0 < 2*C-A := Nat.pos_of_mul_pos_left (show 0 < v by omega)
  refine ⟨by omega,by omega,w,J,hj,by omega,u,?_⟩
  have y : v-J=R := by omega
  dsimp only
  rw [y,← k0]
  exact ⟨z,p0,hk,he,ha,hc,hb⟩

end ManySingular

/- Controlling the size of the completed block for arbitrary support sizes. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

def paidDegree (m : ℕ) := (3*2^m-1)*3^(m-3)
def peakDegree (m : ℕ) := 2^m*3^(m-3)

lemma small_degree {m r : ℕ} (u : m+2 ≤ r) : paidDegree m ≤ degree r := by
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) u
  rw [pow_add] at b
  exact Nat.mul_le_mul (by omega : 3*2^m-1 ≤ 2^r-1)
    (Nat.pow_le_pow_right (by decide) (by omega : m-3 ≤ r-4))

-- The comparison at fixed support size also works with a smaller moment block.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406545
-- Credit: @a458312
lemma core_height {s : Finset ℕ} {e : ℕ → ℕ} {r : ℕ}
    (g : Good s e) (h : 4 ≤ s.card) (lr : s.card+2 ≤ r) :
    let k := 3*r*(∏ i ∈ s,H e i)*(2^70*r^4)^2
    (∏ i ∈ s,V e i) ≤ k^paidDegree s.card → k < 2^(slopeBits r) := by
  intro k bound
  let n := ∏ i ∈ s,V e i
  have rr : 4 ≤ r := by omega
  have kp : 0 < k := by
    have := tau_pos s e
    unfold k
    positivity
  have b : n ≤ k^degree r := bound.trans (Nat.pow_le_pow_right kp (small_degree lr))
  have d : 0 < degree r := by
    have z := Nat.pow_le_pow_right (by decide : 0 < 2) rr
    exact Nat.mul_pos (by omega) (by positivity)
  have sm : k < 2^slopeBits r := by
    by_contra! hi
    let l := Nat.log 2 k
    have le : slopeBits r ≤ l := Nat.le_log_of_pow_le (by decide) hi
    have v : n < 2^((l+1)*degree r) := by
      rw [pow_mul]
      exact b.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) k) d.ne')
    have t : Nat.log 2 n+1 ≤ (l+1)*degree r := by
      have pn : 0 < n := prod_power_pos (fun i hi => (g i hi).1.two_le)
      exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow pn.ne' v)
    have tau : (∏ i ∈ s,H e i) ≤ (Nat.log 2 n+1)^r :=
      partial_tau (fun i hi => (g i hi).1.two_le) (by omega)
    have hK : 0 < k := lt_of_lt_of_le (by positivity) hi
    apply (propagate (show 2*r ≤ slopeBits r by unfold slopeBits;omega) (bit_cost rr) le).not_ge
    apply (Nat.pow_log_le_self 2 hK.ne').trans
    unfold k
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (3*r)
      (tau.trans (Nat.pow_le_pow_left t _)))).trans_eq (by ring)
  exact sm

end ManySingular

/- Joint bounds on the exceptional exponent and on the completed product. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma paid_height {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ}
    (a : Pivot s e p t) (h : 5 ≤ s.card) :
    let l := past s p t
    let W := slopeBits s.card
    H e p^2*(∏ i ∈ l,V e i)<2^(W*paidDegree l.card) ∧ H e p<2^(W*peakDegree l.card) := by
  intro l W
  obtain ⟨x,b,c,d,v,f⟩ := front (by omega : 4 ≤ s.card) a.good a.eq
  have pay : H e p*(∏ i ∈ nextSet s p t,H e i) ≤ 1*H e p^2 := by
    rw [one_mul,sq]
    exact Nat.mul_le_mul_left _ (a.core.weight.trans a.core.high)
  have z := projected_product f a h (by decide : 0 < 1) pay
  have y := projected_peak f a h (by decide : 0 < 1) pay
  dsimp only at z y
  rw [mul_one] at z y
  let k := 3*s.card*(∏ i ∈ l,H e i)*(2^70*s.card^4)^2
  have le := Nat.mul_le_mul_left (3*s.card*(∏ i ∈ l,H e i)) (Nat.pow_le_pow_left f.price 2)
  have u : H e p^2*(∏ i ∈ l,V e i) ≤ k^paidDegree l.card :=
    z.trans (Nat.pow_le_pow_left le _)
  have b : (∏ i ∈ l,V e i) ≤ k^paidDegree l.card :=
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos (e p)))).trans u
  have lr : l.card+2 ≤ s.card := by
    have := a.parts
    have := card_pos.mpr a.later
    unfold l
    omega
  have bd : k < 2^W := core_height a.core.good (a.four h) lr b
  have np : 0 < paidDegree l.card := by
    have : 0 < 2^l.card := by positivity
    exact Nat.mul_pos (by omega) (by positivity)
  have pp : 0 < peakDegree l.card := by unfold peakDegree;positivity
  rw [pow_mul,pow_mul 2 W]
  exact ⟨u.trans_lt (Nat.pow_lt_pow_left bd np.ne'),
    (y.trans (Nat.pow_le_pow_left le _)).trans_lt (Nat.pow_lt_pow_left bd pp.ne')⟩

end ManySingular

/- An upper bound depending only on the two block sizes. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

def paidHeight (r m f : ℕ) :=
  let W := slopeBits r
  let L := 2^(W*paidDegree m)
  let T := 2^(W*peakDegree m)
  (3*r*T^T*L^2)^(6^f)

lemma paid_upper {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ}
    (a : Pivot s e p t) (h : 5 ≤ s.card) :
    (∏ i ∈ s,V e i) ≤ paidHeight s.card (past s p t).card (nextSet s p t).card := by
  let l := past s p t
  let N := ∏ i ∈ l,V e i
  let Y := ∏ i ∈ l,H e i
  let W := slopeBits s.card
  let L := 2^(W*paidDegree l.card)
  let T := 2^(W*peakDegree l.card)
  have ys : Y ≤ N := by
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro i hi
    have le : 2 ≤ i := (a.core.good i hi).1.two_le
    exact (show e i+1 ≤ 2^(e i) from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left le _)
  obtain ⟨b,hs⟩ := paid_height a h
  have n : N ≤ L := (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos (e p)))).trans b.le
  have v : p^e p ≤ T^T := by
    have pt := a.core.high.trans hs.le
    exact (Nat.pow_le_pow_left pt _).trans
      (Nat.pow_le_pow_right (a.core.prime.pos.trans_le pt) (Nat.le_of_succ_le hs.le))
  have z : (∏ i ∈ l,Z e i)=Y*N := s_factor
  have w : (∏ i ∈ nextSet s p t,H e i) ≤ H e p := a.core.weight.trans a.core.high
  apply a.upper.trans
  apply Nat.pow_le_pow_left
  rw [z]
  change 3*s.card*(H e p*p^e p*(Y*N))*(∏ i ∈ nextSet s p t,H e i) ≤ 3*s.card*T^T*L^2
  calc
    _ ≤ 3*s.card*(H e p*p^e p*(Y*N))*H e p := Nat.mul_le_mul_left _ w
    _ = 3*s.card*p^e p*(Y*(H e p^2*N)) := by ring
    _ ≤ _ := by
      rw [sq L]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ v) (Nat.mul_le_mul (ys.trans n) b.le)

end ManySingular

/- A uniform spacing estimate for the exceptional prime. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma fifth_ratio {l : Finset ℕ} {e : ℕ → ℕ} (a : Plain l e)
    (ht : 3 ∈ l) (hc : 5 ≤ l.card) :
    19*(∏ i ∈ l,G e i) ≤ (∏ i ∈ l,M e i) := by
  let v := l.erase 3
  have b : Plain v e := a.sub (erase_subset _ _)
  have size : v.card+1=l.card := card_erase_add_one ht
  have cmp (i : ℕ) (u : 4 ≤ i) : 6^i*11 ≤ 11^i := by
    induction i,u using Nat.le_induction with
    | base => decide
    | succ i ge ih => rw [pow_succ,pow_succ];omega
  have f : 11*(∏ i ∈ v,G e i) ≤ ∏ i ∈ v,M e i := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 6^v.card by positivity)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (cmp _ (by omega))).trans (b.others (notMem_erase _ _))
  have g : 7 * G e 3 ≤ 4*M e 3 := (local_floor (a.low ht) (a 3 ht).2.2).1
  rw [← mul_prod_erase l (M e) ht,← mul_prod_erase l (G e) ht]
  linarith only [Nat.mul_le_mul g f,Nat.zero_le (G e 3*(∏ i ∈ v,G e i))]

lemma spread {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ}
    (a : Pivot s e p t) (h : 5 ≤ s.card) (ht : 3 ∈ s) :
    let l := past s p t
    let D := ∏ i ∈ nextSet s p t,H e i
    37 ≤ p ∧ 15*D < p-1 ∧
    (l.card=4 → 2 ≤ e 3 ∧ ∃ x y z : ℕ, l={3,x,y,z} ∧ 3<x ∧ x<y ∧ y<z ∧ Shapes x y z) := by
  intro l D
  have g : Plain l e := a.core.good
  have tl := has_three a h ht
  have four : 4 ≤ l.card := a.four h
  have r (hc : l.card=4) : 2 ≤ e 3 ∧ ∃ x y z : ℕ, l={3,x,y,z} ∧ 3<x ∧ x<y ∧ y<z ∧ Shapes x y z := by
    obtain ⟨u,b,c,d,v,f⟩ := front (by omega : 4 ≤ s.card) a.good a.eq
    have := f.three ht
    subst u
    exact candidates f (fun _ hi => (mem_erase.mp (mem_filter.mp hi).1).2) g tl hc
      (pivot_divisors a rfl).2.1
  have cost : 15*(∏ i ∈ l,G e i) ≤ (∏ i ∈ l,M e i) := by
    rcases eq_or_lt_of_le four with eq|lt
    · have he := (r eq.symm).1
      have v : 5*G e 3 ≤ 2*M e 3 := by
        by_cases w : e 3=2
        · simp only [ManyRegular.G,M,w]
          decide
        have m := (local_ratio (by decide : 3 ≤ 3) (show 0 < e 3 by omega)).1
        have u := Nat.mul_le_mul_right (geom 3 (e 3+1)) (show 12 ≤ 3*(e 3+1) by omega)
        unfold ManyRegular.G M
        omega
      have b : Plain (l.erase 3) e := g.sub (erase_subset _ _)
      have size : (l.erase 3).card+1=l.card := card_erase_add_one tl
      have c := off_six b (notMem_erase _ _) (by omega)
      rw [← mul_prod_erase l (M e) tl,← mul_prod_erase l (G e) tl]
      linarith only [Nat.mul_le_mul v c]
    exact (Nat.mul_le_mul_right _ (by decide : 15 ≤ 19)).trans (fifth_ratio g tl lt)
  have z : 15*D < p-1 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=(∏ i ∈ l,G e i))
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ cost).trans_lt a.core.less
  have u : 2 ≤ D := later_floor a
  exact ⟨jump (a:=32) a.core.prime (by omega) (by decide),z,r⟩

end ManySingular

/- Combining block size, prime gaps and reconstruction data. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

lemma later_mass {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ} (a : Pivot s e p t) :
    2^(nextSet s p t).card ≤ ∏ i ∈ nextSet s p t,H e i := by
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => Nat.succ_le_succ (a.group i hi).2.2

lemma shape_profile {s : Finset ℕ} {e : ℕ → ℕ} {p t : ℕ}
    (a : Pivot s e p t) (hc : 5 ≤ s.card) (ht : 3 ∈ s) :
    let l := past s p t
    let m := l.card
    let f := (nextSet s p t).card
    let N := ∏ i ∈ l,V e i
    let h := H e p
    (m=4 → 2 ≤ e 3 ∧ ∃ x y z : ℕ, l={3,x,y,z} ∧ 3 < x ∧ x < y ∧ y < z ∧
      (x=5 ∧ (y=7 ∨ y=11 ∨ y=13 ∨ (y=17 ∧ z≤251) ∨ (y=19 ∧ z≤89) ∨
        (y=23 ∧ z≤47) ∨ (y=29 ∧ z=31)) ∨
        x=7 ∧ ((y=11 ∧ z≤23) ∨ (y=13 ∧ z≤19))) ∧
      (f=1 →
        let b := if x=5 then (if y=7 then 150 else if y=11 then 166 else if y=13 then 187 else 86) else 86
        h*N < 2^(b*93) ∧ h < 2^(b*48))) := by
  intro l m f N h four
  obtain ⟨hp,_,w⟩ := spread a hc ht
  obtain ⟨h3,x,y,z,row,lx,xy,yz,shape⟩ := w four
  refine ⟨h3,x,y,z,row,lx,xy,yz,shape,?_⟩
  intro one
  have n : s.card=6 := by
    have := a.parts
    unfold m l at four
    unfold f at one
    omega
  obtain ⟨u,b,c,d,v,head⟩ := front (by omega : 4 ≤ s.card) a.good a.eq
  have u3 := head.three ht
  subst u
  obtain ⟨eqb,eqc⟩ := first_pair head rfl row xy yz shape hp a.mid
  subst b c
  have size := block_limits head a n
  have high := (block_cost head a n).2
  have peak := high.trans_lt (Nat.pow_lt_pow_left size.1 (by decide : (48 : ℕ) ≠ 0))
  rw [← pow_mul] at peak
  exact ⟨size.2,peak⟩

end ManySingular

/- Full estimate for odd numbers with at least six prime divisors and a factor three. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Global and ordinary bounds use the earlier argument without restrictions on exponents.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406545
-- Credit: @a458312
set_option maxHeartbeats 1300000 in
theorem first_bounds : ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  6 ≤ s.card → 3 ∈ s → (∀ p ∈ s,p.Prime ∧ Odd p ∧ 0 < e p) →
  let M (i : ℕ) := ∑ j ∈ range (e i+1), i^j*(j+1)
  let G (i : ℕ) := ∑ j ∈ range (e i+1), i^j
  let Z (i : ℕ) := (e i+1)*i^(e i)
  (∏ i ∈ s,M i)+(∏ i ∈ s,G i)=2*(∏ i ∈ s,Z i) →
  let r := s.card
  let n := ∏ i ∈ s,i^e i
  (∃ (b c d : ℕ) (v : Finset ℕ), s=insert 3 (insert b (insert c v)) ∧
    3 < b ∧ b < c ∧ c < d ∧ d ∈ v ∧ (∀ i ∈ v,d ≤ i) ∧
    b ≤ 4*(r-1) ∧ c ≤ 16*(r-2) ∧ d ≤ 2^63*(r-3) ∧ (b ≠ 5 ∨ 17 ≤ c → d ≤ 256*(r-3))) ∧
  (((r=6 → ∃ b c d x y : ℕ, 3 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧ s={3,b,c,d,x,y} ∧
    b ≤ 20 ∧ c ≤ 64 ∧
    let C := if b=5 then (if c=7 then 2^46 else if c=11 then 2^53 else if c=13 then 2^63 else 256) else 256
    let U := if b=5 then (if c=7 then 187 else if c=11 then 203 else if c=13 then 211 else 118) else 118
    d ≤ C*3 ∧ x < 2^(U*16) ∧ y < 2^(U*96) ∧ n < 2^(U*567)) ∧
  ((∀ t, (∃ i ∈ s,t ≤ i^e i) →
    t ≤ 3*r*∏ i ∈ s, (e i+1)*(if t ≤ i then 1 else if t ≤ i^e i then (i-1)^2 else i^e i)) ∧
  let W := 4*r^2+5*r+142
  n < 2^(W*((2^r-1)*3^(r-4))) ∧ ∀ p ∈ s,
    let j := (s.filter fun x => x < p).card
    p < 2^(W*(2^j*3^(j-4))))) ∨
  (∃ p ∈ s, ∃ t,
    let l := (s.erase p).filter fun i => i < t
    let u := (s.erase p).filter fun i => ¬i < t
    let m := l.card
    let f := u.card
    let D := ∏ i ∈ u,(e i+1)
    let A := ∏ i ∈ l,M i
    let B := ∏ i ∈ l,G i
    let C := ∏ i ∈ l,Z i
    let h := e p+1
    let N := ∏ i ∈ l,i^e i
    let W := 4*r^2+5*r+142
    let L := 2^(W*((3*2^m-1)*3^(m-3)))
    let T := 2^(W*(2^m*3^(m-3)))
    37 ≤ p ∧ p < t ∧ t ≤ p^(e p) ∧ 4 ≤ m ∧ 1 ≤ f ∧ m+f+1=r ∧ 3 ∈ l ∧
    2^f ≤ D ∧ 15*D < p-1 ∧ (∀ i ∈ l,i^e i < t) ∧ (∀ i ∈ s.erase p,e i+1 < p) ∧
    (∀ q ∈ u,2*D*h*p^h < q) ∧ h^2*N < L ∧ h < T ∧ n ≤ (3*r*T^T*L^2)^(6^f) ∧
    27*(e 3+1)*(2*(∏ i ∈ l,(i-1)))+10*(∏ i ∈ l,i) < 27*(e 3+1)*(∏ i ∈ l,i) ∧
    (m=4 → 2 ≤ e 3 ∧ ∃ x y z : ℕ, l={3,x,y,z} ∧ 3 < x ∧ x < y ∧ y < z ∧
      (x=5 ∧ (y=7 ∨ y=11 ∨ y=13 ∨ (y=17 ∧ z≤251) ∨ (y=19 ∧ z≤89) ∨
        (y=23 ∧ z≤47) ∨ (y=29 ∧ z=31)) ∨
        x=7 ∧ ((y=11 ∧ z≤23) ∨ (y=13 ∧ z≤19))) ∧
      (f=1 →
        let b := if x=5 then (if y=7 then 150 else if y=11 then 166 else if y=13 then 187 else 86) else 86
        h*N < 2^(b*93) ∧ h < 2^(b*48))) ∧
    (f=1 → ∃ q, u={q} ∧ e q=1) ∧ (2 ≤ f → 3*B^2 < p^(e p)) ∧
    ∃ k R J : ℕ, 0 < k ∧ 0 < R ∧ 0 < J ∧ h=p*k ∧ A*D=(p-1)*R ∧
      2*C*D=p*R+J ∧ B=R+(p-1)*k*J)) := by
  intro s e hc h3 g m w z eq r n
  have b : Good s e := g
  have h : Exact s e := eq
  have count : 5 ≤ s.card := by omega
  refine ⟨?_,?_⟩
  · obtain ⟨y,u,v,d,t,f⟩ := front (by omega) b h
    have low := f.three h3
    subst y
    have c : coefficient u v ≤ 2^63 := by unfold coefficient;split_ifs <;> decide
    refine ⟨u,v,d,t,f.full,f.order1,f.order2,f.order3,f.mem,f.least,f.second,f.third,
      f.fourth.trans (Nat.mul_le_mul_right _ c),?_⟩
    intro l
    have x : coefficient u v=256 := by unfold coefficient;split_ifs <;> omega
    exact f.fourth.trans_eq (congrArg (fun y => y*(s.card-3)) x)
  by_cases st : Strict s e
  · refine Or.inl ⟨fun l => six_strict b l h st,?_,(strict_cost b (by omega) h st).2,
      fun _ hp => strict_prime b (by omega) h st hp⟩
    intro t ht
    have cut : t ≤ 3*s.card*(∏ i ∈ s,fee i (e i) t) :=
      thresholds.2.1 (s:=s) (e:=e) (t:=t) (fun i hi => (b i hi).1.two_le)
        (fun i hi => (b i hi).2.2) h (st t ht)
    exact cut.trans_eq (congrArg (fun y => 3*r*y) (prod_congr rfl fun i hi => by
      unfold fee scale
      split_ifs <;> simp))
  obtain ⟨p,t,o⟩ := cut_exists b h st
  obtain ⟨lo,pd,_⟩ := spread o count h3
  have four := o.four count
  have three := has_three o count h3
  have pay := later_mass o
  have hgt := paid_height o count
  have local_margin := margin (show Plain _ _ from o.core.good) three four
    (pivot_divisors o rfl).2.1
  refine Or.inr ⟨p,o.mem,t,lo,o.mid,o.top,four,card_pos.mpr o.later,o.parts,three,pay,pd,
    o.done,o.small,fun _ hq => o.distant count hq,hgt.1,hgt.2,paid_upper o count,
    local_margin,shape_profile o count h3,?_,?_,o.core.integral⟩
  · intro one
    obtain ⟨q,nq⟩ := card_eq_one.mp one
    exact ⟨q,nq,one_later o count h3 nq⟩
  intro large
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) large
  exact (result_of_cost o count h3 ((by decide : 3 ≤ 2^2).trans (v.trans pay))).2

end ManySingular

/- Bounds used in the public statement. -/

namespace ManySingular
open Finset FiveSingular ManyRegular
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

theorem support_cases : ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  6 ≤ s.card → 3 ∈ s → (∀ p ∈ s,p.Prime ∧ Odd p ∧ 0 < e p) →
  let M (i : ℕ) := ∑ j ∈ range (e i+1), i^j*(j+1)
  let G (i : ℕ) := ∑ j ∈ range (e i+1), i^j
  let Z (i : ℕ) := (e i+1)*i^(e i)
  (∏ i ∈ s,M i)+(∏ i ∈ s,G i)=2*(∏ i ∈ s,Z i) →
  let r := s.card
  let n := ∏ i ∈ s,i^e i
  (((r=6 → ∃ b c d x y : ℕ, 3 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧ s={3,b,c,d,x,y} ∧
    b ≤ 20 ∧ c ≤ 64 ∧
    let U := if b=5 then (if c=7 then 187 else if c=11 then 203 else if c=13 then 211 else 118) else 118
    d ≤ 3*2^63 ∧ x < 2^(U*16) ∧ y < 2^(U*96) ∧ n < 2^(U*567)) ∧
  (let W := 4*r^2+5*r+142
   n < 2^(W*((2^r-1)*3^(r-4))) ∧ ∀ p ∈ s,
    let j := (s.filter fun x => x < p).card
    p < 2^(W*(2^j*3^(j-4))))) ∨
  (∃ p ∈ s, ∃ t,
    let l := (s.erase p).filter fun i => i < t
    let u := (s.erase p).filter fun i => ¬i < t
    let m := l.card
    let f := u.card
    let D := ∏ i ∈ u,(e i+1)
    let A := ∏ i ∈ l,M i
    let B := ∏ i ∈ l,G i
    let C := ∏ i ∈ l,Z i
    let h := e p+1
    let N := ∏ i ∈ l,i^e i
    let W := 4*r^2+5*r+142
    let L := 2^(W*((3*2^m-1)*3^(m-3)))
    let T := 2^(W*(2^m*3^(m-3)))
    37 ≤ p ∧ p < t ∧ t ≤ p^(e p) ∧ 4 ≤ m ∧ 1 ≤ f ∧ m+f+1=r ∧ 3 ∈ l ∧
    2^f ≤ D ∧ 15*D < p-1 ∧ (∀ i ∈ l,i^e i < t) ∧ (∀ i ∈ s.erase p,e i+1 < p) ∧
    (∀ q ∈ u,2*D*h*p^h < q) ∧ h^2*N < L ∧ h < T ∧ n ≤ (3*r*T^T*L^2)^(6^f) ∧
    27*(e 3+1)*(2*(∏ i ∈ l,(i-1)))+10*(∏ i ∈ l,i) < 27*(e 3+1)*(∏ i ∈ l,i) ∧
    (m=4 → 2 ≤ e 3 ∧ ∃ x y z : ℕ, l={3,x,y,z} ∧ 3 < x ∧ x < y ∧ y < z ∧
      (x=5 ∧ (y=7 ∨ y=11 ∨ y=13 ∨ (y=17 ∧ z≤251) ∨ (y=19 ∧ z≤89) ∨
        (y=23 ∧ z≤47) ∨ (y=29 ∧ z=31)) ∨
        x=7 ∧ ((y=11 ∧ z≤23) ∨ (y=13 ∧ z≤19))) ∧
      (f=1 →
        let b := if x=5 then (if y=7 then 150 else if y=11 then 166 else if y=13 then 187 else 86) else 86
        h*N < 2^(b*93) ∧ h < 2^(b*48))) ∧
    (f=1 → ∃ q, u={q} ∧ e q=1) ∧ (2 ≤ f → 3*B^2 < p^(e p)) ∧
    ∃ k R J : ℕ, 0 < k ∧ 0 < R ∧ 0 < J ∧ h=p*k ∧ A*D=(p-1)*R ∧
      2*C*D=p*R+J ∧ B=R+(p-1)*k*J)) := by
  intro s e hc h3 g m w z eq r n
  obtain ⟨_,choice⟩ := first_bounds s e hc h3 g eq
  rcases choice with ⟨six,_,u⟩|v
  · refine Or.inl ⟨?_,u⟩
    intro l
    obtain ⟨b,c,d,x,y,lb,bc,cd,dx,xy,row,bh,ch,dh,xh,yh,nh⟩ := six l
    have cap : coefficient b c ≤ 2^63 := by unfold coefficient;split_ifs <;> decide
    refine ⟨b,c,d,x,y,lb,bc,cd,dx,xy,row,bh,ch,?_,xh,yh,nh⟩
    rw [mul_comm 3]
    exact dh.trans (Nat.mul_le_mul_right _ cap)
  exact Or.inr v

end ManySingular

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H4_R1.H1 := ManySingular.support_cases
