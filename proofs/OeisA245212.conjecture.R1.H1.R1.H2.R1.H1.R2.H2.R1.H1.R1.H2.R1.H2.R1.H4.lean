import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1.H4: hypothesis H4 of reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @a458312

/-
For H4 there are seven possibilities for the fourth prime. We use
the equation and three restrictions proved upstream: the size bounds,
the threshold inequalities, and the product congruence modulo five.

The congruence removes two of every ten indices on four axes. On the
remaining progressions, M/S increases and G/S decreases. Lower and upper
bounds with a common denominator are obtained by rounding outwards.
This makes most comparisons independent of the number of digits of n.

Below 320, fixing both primes leaves a five-dimensional box. A split
uses the variation of an endpoint ratio and the lower index, but its
soundness needs only that the two children cover the parent.

From 320 on, p can only be 31 or 37. We project away the last prime
and exponent. The same exponent must simultaneously pay all four
thresholds. A threshold too large to be paid before the last power
bounds the last exponent from above, and all four thresholds bound it
from below. At a point the last prime is recovered by division and
an exact congruence is checked. All tests are verified in the kernel.
-/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def Abundant (r p q : ℕ) : Prop :=
  16*(r-1)*(p-1)*(q-1)<15*r*p*q

lemma abundance_lower {r p q a b c : ℕ} (h : Abundant r p q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ar : a ≤ r) (bp : b ≤ p) (cq : c ≤ q) :
    Abundant a b c := by
  have z := Nat.mul_le_mul (Nat.mul_le_mul (ratio_step ha ar) (ratio_step hb bp))
    (ratio_step hc cq)
  unfold Abundant at *
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r*p*q))
  have pos : 0 < a*b*c := by positivity
  linarith only [Nat.mul_lt_mul_of_pos_right h pos,Nat.mul_le_mul_left 16 z]

lemma gap {x a b : ℕ} (p : x.Prime) (lo : a ≤ x)
    (test : ∀ i : Fin (b-a), ¬Nat.Prime (a+i.val)) : b ≤ x := by
  by_contra! h
  have t := test ⟨x-a,by omega⟩
  simp only [Nat.add_sub_of_le lo] at t
  exact t p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
def moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
def geom (p h : ℕ) := ∑ i ∈ range h, p^i

def scale (p e : ℕ) := (e+1)*p^e

def denom (p e t : ℕ) :=
  if t ≤ p then e+1
  else if t ≤ p^e then (e+1)*(p-1)^2
  else scale p e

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

lemma closed {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
    (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e := by
  obtain ⟨b,a⟩ := telescoping hp e
  have h : 1 ≤ (e+1)*(p-1) := Nat.mul_pos (Nat.succ_pos _) (show 0 < p-1 by omega)
  have he := congrArg (fun z : ℕ => p*z*p^e) (Nat.sub_add_cancel h)
  change p*((e+1)*(p-1)-1+1)*p^e = p*((e+1)*(p-1))*p^e at he
  unfold scale at a
  constructor
  · linarith only [congrArg (fun z : ℕ => (p-1)*z) a,b,he]
  · linarith only [congrArg (fun z : ℕ => (p-1)*z) b]

lemma edge {r p e : ℕ} (hr : 3 ≤ r) (hp : r ≤ p) (he : 8 ≤ e) :
    (r-1)*moment p (e+1) ≤ r*scale p e ∧
    9*((r-1)*geom p (e+1)) ≤ r*scale p e := by
  obtain ⟨b,a⟩ := telescoping (hr.trans hp) e
  have cmp := OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.ratio_step (by omega : 1 ≤ r) hp
  have pos : 0 < p-1 := by omega
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [Nat.mul_le_mul_right (scale p e) cmp,
      Nat.mul_le_mul_left (r-1) (show (p-1)*moment p (e+1) ≤ p*scale p e by omega)]
  · have u : 9*((p-1)*geom p (e+1)) ≤ p*scale p e := by
      unfold scale
      linarith only [b,Nat.mul_le_mul_right (p*p^e) (show 9 ≤ e+1 by omega)]
    apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [Nat.mul_le_mul_right (scale p e) cmp,Nat.mul_le_mul_left (r-1) u]

def Equation (r p q a b j i f : ℕ) : Prop :=
  moment 3 (a+1)*moment 5 (b+1)*moment r (j+1)*moment p (i+1)*moment q (f+1)+
  geom 3 (a+1)*geom 5 (b+1)*geom r (j+1)*geom p (i+1)*geom q (f+1) =
  2*(scale 3 a*scale 5 b*scale r j*scale p i*scale q f)

lemma no_four {r p q b j i f : ℕ} (hr : 17 ≤ r) (hp : 19 ≤ p) (hq : 23 ≤ q)
    (hb : 8 ≤ b) (hj : 8 ≤ j) (hi : 8 ≤ i) (hf : 8 ≤ f) :
    ¬ Equation r p q 4 b j i f := by
  intro eq
  unfold Equation at eq
  rw [show moment 3 (4+1)=547 by decide +kernel,
      show geom 3 (4+1)=121 by decide +kernel,
      show scale 3 4=405 by decide +kernel] at eq
  have x := edge (by decide : 3 ≤ 5) le_rfl hb
  have y := edge (by decide : 3 ≤ 17) hr hj
  have z := edge (by decide : 3 ≤ 19) hp hi
  have t := edge (by decide : 3 ≤ 23) hq hf
  have m := Nat.mul_le_mul (Nat.mul_le_mul x.1 y.1) (Nat.mul_le_mul z.1 t.1)
  have g := Nat.mul_le_mul (Nat.mul_le_mul x.2 y.2) (Nat.mul_le_mul z.2 t.2)
  norm_num only [Nat.reduceSub] at m g
  have pos := Nat.mul_pos
    (Nat.mul_pos (scale_pos (by decide : 3 ≤ 5) b) (scale_pos (by omega : 3 ≤ r) j))
    (Nat.mul_pos (scale_pos (by omega : 3 ≤ p) i) (scale_pos (by omega : 3 ≤ q) f))
  linarith only [m,g,pos,eq]

def Grid (x e : ℕ) : Prop :=
  8 ≤ e ∧ 4 ∣ e ∧ (x=3 ∨ e%12=0 ∨ e%12=8 ∧ x%9≠7)

lemma first_three {r p q : ℕ} (h : 17 ≤ r) (rp : r<p) (pq : p<q) (p0 : p.Prime) (q0 : q.Prime) :
    19 ≤ p ∧ 23 ≤ q := by
  have b : 19 ≤ p := gap (a:=18) p0 (by omega) (by decide)
  exact ⟨b,gap (a:=20) q0 (by omega) (by decide)⟩

def argument (r p q a b j i f : ℕ) := 3^a*5^b*r^j*p^i*q^f

def Threshold (r p q a b j i f : ℕ) : Prop :=
  ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
    t ≤ 15*(denom 3 a t*(denom 5 b t*(denom r j t*(denom p i t*denom q f t))))

namespace ModFive

def slope (r : ZMod 5) : ZMod 5 :=
  if r=0 then 0 else if r=2 then 2 else if r=3 then 4 else 3

def phase (p e : ℕ) : ZMod 5 := 1+slope p*e

end ModFive

open ModFive

structure Situation (r p q a b j i f : ℕ) : Prop where
  hr : 11 ≤ r
  hp : 13 ≤ p
  hq : 17 ≤ q
  rp : r < p
  pq : p < q
  r0 : r.Prime
  p0 : p.Prime
  q0 : q.Prime
  ab : Abundant r p q
  a0 : 0 < a
  a4 : 4 ∣ a
  gb : Grid 5 b
  gj : Grid r j
  gi : Grid p i
  gf : Grid q f
  parity : ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1
  bound : argument r p q a b j i f < 2^7680
  early : q < 320 → argument r p q a b j i f < 2^2800
  residue : phase 3 a*phase 5 b*phase r j*phase p i*phase q f = -1
  thresh : Threshold r p q a b j i f
  eq : Equation r p q a b j i f

lemma Situation.ga {r p q a b j i f : ℕ} (h : Situation r p q a b j i f)
    (lo : 17 ≤ r) : Grid 3 a := by
  obtain ⟨hp,hq⟩ := first_three lo h.rp h.pq h.p0 h.q0
  have a0 := h.a0
  have a4 := h.a4
  have ne : a≠4 := by
    rintro rfl
    exact no_four lo hp hq h.gb.1 h.gj.1 h.gi.1 h.gf.1 h.eq
  exact ⟨by omega,a4,Or.inl rfl⟩

end FiveSupport

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

structure Axis where
  x : ℕ
  l : ℕ
  u : ℕ
  deriving Inhabited

def degree (x t : ℕ) : ℕ :=
  if x=3 then 4*(t+2) else if x%9=7 then 12*(t+1) else 12*(t/2)+8+4*(t%2)

def Axis.low (s : Axis) := degree s.x s.l
def Axis.high (s : Axis) := degree s.x s.u
def Axis.bottom (s : Axis) := s.x^s.low
def Axis.top (s : Axis) := s.x^s.high
def Axis.small (s : Axis) := s.bottom*(s.low+1)
def Axis.large (s : Axis) := s.top*(s.high+1)
def Axis.g0 (s : Axis) := (s.x*s.bottom-1)/(s.x-1)
def Axis.g1 (s : Axis) := (s.x*s.top-1)/(s.x-1)
def Axis.m0 (s : Axis) := (s.x*s.small-s.g0)/(s.x-1)
def Axis.m1 (s : Axis) := (s.x*s.large-s.g1)/(s.x-1)

def Axis.fee (s : Axis) (t : ℕ) := if s.bottom<t then s.top else (s.x-1)^2
def checkFee (a b j i f : Axis) (t : ℕ) :=
  decide (t ≤ 15*(a.high+1)*(b.high+1)*(j.high+1)*(i.high+1)*(f.high+1)*
    (a.fee t*b.fee t*j.fee t*i.fee t*f.fee t))

def Axis.score (s : Axis) : ℕ :=
  ((s.high - s.low)*1000000000) / ((s.x-1)*(s.high+1)*(s.low+1))

def choice (a b j i f : Axis) : ℕ :=
  let v := max (max (max (max a.score b.score) j.score) i.score) f.score
  if a.score=v then 0 else if b.score=v then 1 else if j.score=v then 2 else if i.score=v then 3 else 4

def Axis.middle (s : Axis) := (2*(s.l+1)*(s.u+1))/(s.l+s.u+2)-1
def Axis.left (s : Axis) : Axis := ⟨s.x,s.l,s.middle⟩
def Axis.right (s : Axis) : Axis := ⟨s.x,s.middle+1,s.u⟩

end FiveSupport

/- Interpolation of the two product terms and the threshold costs inside each box. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
-- Adapted from the exponent monotonicity lemmas in our four-prime case.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1cf2d8b12854c94ed6b5db97bb3a2bba89a6f38b/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.lean#L68-L101
lemma decrease {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    geom p (e+1+1)*scale p e ≤ geom p (e+1)*scale p (e+1) := by
  have b : geom p (e+1+1) = p*geom p (e+1) + 1 := by
    unfold geom
    rw [sum_range_succ',mul_sum]
    simp only [pow_zero,pow_succ',add_comm]
  have low : e+1 ≤ geom p (e+1) := by
    calc
      _ = ∑ _j ∈ range (e+1), 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.one_le_pow i p (by omega)
  have w := low.trans (Nat.le_mul_of_pos_left _ (show 0 < p by omega))
  unfold scale
  rw [b,pow_succ p e]
  linarith only [Nat.mul_le_mul_right (p^e) w]

lemma monoG {p i a : ℕ} (hp : 3 ≤ p) (h : i ≤ a) :
    geom p (a+1)*scale p i ≤ geom p (i+1)*scale p a := by
  induction a, h using Nat.le_induction with
  | base => exact le_rfl
  | succ a h ih =>
    apply Nat.le_of_mul_le_mul_right _ (scale_pos hp a)
    linarith only [Nat.mul_le_mul_right (scale p i) (decrease hp a),
      Nat.mul_le_mul_right (scale p (a+1)) ih]

lemma monoM {p i a : ℕ} (hp : 3 ≤ p) (h : i ≤ a) :
    moment p (i+1)*scale p a ≤ moment p (a+1)*scale p i := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
  linarith only [monoG hp h,congrArg (fun y => y*scale p a) (telescoping hp i).2,
    congrArg (fun y => y*scale p i) (telescoping hp a).2]

lemma on_grid {x e : ℕ} (g : Grid x e) : ∃ t, degree x t = e := by
  obtain ⟨hl,hd,h⟩ := g
  by_cases v : x=3
  · exact ⟨e/4-2,by unfold degree;rw [if_pos v];omega⟩
  by_cases w : x%9=7
  · exact ⟨e/12-1,by unfold degree;rw [if_neg v,if_pos w];omega⟩
  by_cases z : e%12=0
  · exact ⟨2*(e/12)-1,by unfold degree;rw [if_neg v,if_neg w];omega⟩
  exact ⟨2*(e/12),by unfold degree;rw [if_neg v,if_neg w];omega⟩

lemma grid_rise {x a b : ℕ} (h : a ≤ b) : degree x a ≤ degree x b := by
  unfold degree
  split_ifs <;> omega

lemma grid_step {x a b : ℕ} (h : a < b) : degree x a < degree x b := by
  unfold degree
  split_ifs <;> omega

def Axis.has (s : Axis) (e : ℕ) := ∃ k, s.l ≤ k ∧ k ≤ s.u ∧ degree s.x k=e

lemma Axis.bounds {s : Axis} {e : ℕ} (m : s.has e) : s.low ≤ e ∧ e ≤ s.high := by
  obtain ⟨k,a,b,rfl⟩ := m
  exact ⟨grid_rise a,grid_rise b⟩

lemma Axis.divide {s : Axis} {e : ℕ} (m : s.has e) : s.left.has e ∨ s.right.has e := by
  obtain ⟨k,a,b,rfl⟩ := m
  rcases le_or_gt k s.middle with h|h
  · exact Or.inl ⟨k,a,h,rfl⟩
  exact Or.inr ⟨k,h,b,rfl⟩

lemma Axis.low_eq {s : Axis} (hp : 3 ≤ s.x) :
    s.g0 = geom s.x (s.low+1) ∧ s.m0 = moment s.x (s.low+1) := by
  have pos : 0 < s.x-1 := by omega
  have g : s.g0 = geom s.x (s.low+1) := by
    unfold g0 bottom
    rw [← (telescoping hp s.low).1,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pos]
  have z : s.small = scale s.x s.low := by unfold small bottom scale;ring
  refine ⟨g,?_⟩
  unfold m0
  rw [z,g,← (telescoping hp s.low).2,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pos]

lemma Axis.high_eq {s : Axis} (hp : 3 ≤ s.x) :
    s.g1 = geom s.x (s.high+1) ∧ s.m1 = moment s.x (s.high+1) := by
  have pos : 0 < s.x-1 := by omega
  have g : s.g1 = geom s.x (s.high+1) := by
    unfold g1 top
    rw [← (telescoping hp s.high).1,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pos]
  have z : s.large = scale s.x s.high := by unfold large top scale;ring
  refine ⟨g,?_⟩
  unfold m1
  rw [z,g,← (telescoping hp s.high).2,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pos]

lemma Axis.estimates {s : Axis} {e : ℕ} (hp : 3 ≤ s.x) (m : s.has e) :
    scale s.x e*s.m0 ≤ s.small*moment s.x (e+1) ∧
    scale s.x e*s.g1 ≤ s.large*geom s.x (e+1) ∧
    s.large*moment s.x (e+1) ≤ scale s.x e*s.m1 ∧
    s.small*geom s.x (e+1) ≤ scale s.x e*s.g0 := by
  have u : s.small = scale s.x s.low := by unfold small bottom scale;ring
  have v : s.large = scale s.x s.high := by unfold large top scale;ring
  obtain ⟨g₀,m₀⟩ := low_eq hp
  obtain ⟨g₁,m₁⟩ := high_eq hp
  rw [u,v,g₀,g₁,m₀,m₁]
  obtain ⟨a,b⟩ := bounds m
  exact ⟨by simpa only [mul_comm] using monoM hp a,
    by simpa only [mul_comm] using monoG hp b,by simpa only [mul_comm] using monoM hp b,
    by simpa only [mul_comm] using monoG hp a⟩

lemma Axis.price {s : Axis} {e : ℕ} (hp : 3 ≤ s.x) (m : s.has e)
    (ep : 8 ≤ e) (t : ℕ) : denom s.x e t ≤ (s.high+1)*s.fee t := by
  obtain ⟨a,b⟩ := bounds m
  have pos : 0 < s.x := by omega
  have cheap : 1 ≤ (s.x-1)^2 := Nat.one_le_pow _ _ (by omega)
  unfold fee bottom top
  split
  · have am : (s.x-1)^2 ≤ s.x^s.high := (Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans
      (Nat.pow_le_pow_right pos (by omega))
    unfold denom
    split
    · exact (show e+1 ≤ s.high+1 by omega).trans
        (Nat.le_mul_of_pos_right _ (pow_pos pos _))
    split
    · exact Nat.mul_le_mul (by omega) am
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right pos b)
  rename_i h
  have up : t ≤ s.x^e := (le_of_not_gt h).trans (Nat.pow_le_pow_right pos a)
  unfold denom
  split
  · exact (show e+1 ≤ s.high+1 by omega).trans (Nat.le_mul_of_pos_right _ cheap)
  exact Nat.mul_le_mul_right _ (by omega)

end FiveSupport

/- Every putative solution passes all tests on each containing box. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

structure Placed (s : Axis) (x e : ℕ) : Prop where
  atBase : s.x=x
  atIndex : s.has e

lemma Placed.part {s : Axis} {x e : ℕ} (h : Placed s x e) :
    Placed s.left x e ∨ Placed s.right x e := by
  rcases Axis.divide h.atIndex with l|r
  · exact Or.inl ⟨h.atBase,l⟩
  exact Or.inr ⟨h.atBase,r⟩

lemma Placed.data {s : Axis} {x e : ℕ} (h : Placed s x e) (hp : 3 ≤ x) (ep : 8 ≤ e) :
    scale x e*s.m0 ≤ s.small*moment x (e+1) ∧
    scale x e*s.g1 ≤ s.large*geom x (e+1) ∧
    s.large*moment x (e+1) ≤ scale x e*s.m1 ∧
    s.small*geom x (e+1) ≤ scale x e*s.g0 ∧
    s.bottom ≤ x^e ∧ ∀ t : ℕ, denom x e t ≤ (s.high+1)*s.fee t := by
  obtain ⟨rfl,z⟩ := h
  obtain ⟨a,b,c,d⟩ := Axis.estimates hp z
  exact ⟨a,b,c,d,Nat.pow_le_pow_right (by omega) (Axis.bounds z).1,Axis.price hp z ep⟩

set_option maxHeartbeats 1300000 in
lemma stack {d n d' n' x y z w : ℕ} (a : d*x ≤ n*y) (b : d'*z ≤ n'*w) :
    d*d'*(x*z) ≤ n*n'*(y*w) := by
  simpa only [mul_mul_mul_comm d x d' z,mul_mul_mul_comm n y n' w] using Nat.mul_le_mul a b

lemma placed_from_power {x e L u : ℕ} (p : 1 < x) (g : Grid x e)
    (bound : x^e ≤ 2^L) (test : 2^L < x^(degree x (u+1))) :
    Placed ⟨x,0,u⟩ x e := by
  obtain ⟨t,eq⟩ := on_grid g
  refine ⟨rfl,t,Nat.zero_le _,?_,eq⟩
  have v := (Nat.pow_lt_pow_iff_right p).mp (bound.trans_lt test)
  change t ≤ u
  by_contra! h
  exact v.not_ge ((grid_rise (x:=x) h).trans_eq eq)

lemma broad_grid {x u : ℕ} (hn : 3 < x) : 6*(u+1) ≤ degree x u := by
  unfold degree
  split_ifs <;> omega

end FiveSupport

/- A common denominator for estimates of the two product terms.
The lower endpoint is rounded down and the upper one is rounded up.
The comparisons at each node use integers bounded independently of
the original exponents. The bounds for the threshold use exact powers. -/

namespace FiveSupport
open Finset

def unit52 : ℕ := 2^52
def Axis.mL (s : Axis) := unit52*s.m0/s.small
def Axis.mU (s : Axis) := unit52*s.m1/s.large+1
def Axis.gL (s : Axis) := unit52*s.g1/s.large
def Axis.gU (s : Axis) := unit52*s.g0/s.small+1

lemma floor_step {P U M x c : ℕ} (u : 0 < U) (h : P*x ≤ U*M) :
    P*(c*x/U) ≤ c*M := by
  apply Nat.le_of_mul_le_mul_left _ u
  have t := Nat.mul_le_mul_left P (Nat.div_mul_le_self (c*x) U)
  linarith only [t,Nat.mul_le_mul_left c h]

lemma ceil_step {P U M x c : ℕ} (u : 0 < U) (h : U*M ≤ P*x) :
    c*M ≤ P*(c*x/U+1) := by
  apply Nat.le_of_mul_le_mul_left _ u
  have bound : c*x ≤ U*(c*x/U+1) := by
    rw [mul_add,mul_one]
    have a := Nat.mod_add_div (c*x) U
    have b := Nat.mod_lt (c*x) u
    omega
  linarith only [Nat.mul_le_mul_left P bound,Nat.mul_le_mul_left c h]

lemma Placed.rounded {s : Axis} {x e : ℕ} (h : Placed s x e) (hp : 3 ≤ x) (ep : 8 ≤ e) :
    scale x e*s.mL ≤ unit52*moment x (e+1) ∧
    scale x e*s.gL ≤ unit52*geom x (e+1) ∧
    unit52*moment x (e+1) ≤ scale x e*s.mU ∧
    unit52*geom x (e+1) ≤ scale x e*s.gU ∧
    s.bottom ≤ x^e ∧ ∀ t : ℕ, denom x e t ≤ (s.high+1)*s.fee t := by
  obtain ⟨a,b,c,d,p⟩ := h.data hp ep
  have z : 0 < s.x := by rw [h.atBase]; omega
  have lo : 0 < s.small := by unfold Axis.small Axis.bottom; positivity
  have hi : 0 < s.large := by unfold Axis.large Axis.top; positivity
  exact ⟨floor_step lo a,floor_step hi b,ceil_step hi c,ceil_step lo d,p⟩

lemma common_denom {P U M G x y w z : ℕ} (pp : 0 < P) (eq : M+G=2*P)
    (a : P*x ≤ U*M) (b : P*z ≤ U*G) (c : U*M ≤ P*y) (d : U*G ≤ P*w) :
    x+z ≤ 2*U ∧ 2*U ≤ y+w := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pp
    linarith only [Nat.mul_le_mul_left U (le_of_eq eq),a,b]
  apply Nat.le_of_mul_le_mul_left _ pp
  linarith only [Nat.mul_le_mul_left U (le_of_eq eq.symm),c,d]

def gate52 (a b j i f : Axis) : Bool :=
  let v := 2*(unit52*unit52*unit52*unit52*unit52)
  decide (a.mL*b.mL*j.mL*i.mL*f.mL + a.gL*b.gL*j.gL*i.gL*f.gL ≤ v) &&
  decide (v ≤ a.mU*b.mU*j.mU*i.mU*f.mU + a.gU*b.gU*j.gU*i.gU*f.gU) &&
  decide (a.bottom*b.bottom*j.bottom*i.bottom*f.bottom < 2^2800) &&
  checkFee a b j i f a.bottom &&
  checkFee a b j i f b.bottom &&
  checkFee a b j i f j.bottom &&
  checkFee a b j i f i.bottom &&
  checkFee a b j i f f.bottom

lemma alive52 {r p q a b j i f : ℕ} {A B J I F : Axis}
    (h : Situation r p q a b j i f) (qt : 17 ≤ r) (uq : q < 320)
    (va : Placed A 3 a) (vb : Placed B 5 b) (vj : Placed J r j)
    (vi : Placed I p i) (vf : Placed F q f) :
    gate52 A B J I F = true := by
  have hr : 3 ≤ r := (by decide : 3≤11).trans h.hr
  have hp : 3 ≤ p := (by decide : 3≤13).trans h.hp
  have hq : 3 ≤ q := (by decide : 3≤17).trans h.hq
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := va.rounded (by decide) (h.ga (by omega)).1
  obtain ⟨b1,b2,b3,b4,b5,b6⟩ := vb.rounded (by decide) h.gb.1
  obtain ⟨j1,j2,j3,j4,j5,j6⟩ := vj.rounded hr h.gj.1
  obtain ⟨i1,i2,i3,i4,i5,i6⟩ := vi.rounded hp h.gi.1
  obtain ⟨f1,f2,f3,f4,f5,f6⟩ := vf.rounded hq h.gf.1
  have pp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (scale_pos (by decide : 3 ≤ 3) a) (scale_pos (by decide : 3 ≤ 5) b))
      (scale_pos hr j)) (scale_pos hp i)) (scale_pos hq f)
  have cut := common_denom pp h.eq
    (stack (stack (stack (stack a1 b1) j1) i1) f1)
    (stack (stack (stack (stack a2 b2) j2) i2) f2)
    (stack (stack (stack (stack a3 b3) j3) i3) f3)
    (stack (stack (stack (stack a4 b4) j4) i4) f4)
  have ht := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a5 b5) j5) i5) f5
  have z := ht.trans_lt (h.early uq)
  have fee (t : ℕ) (le : t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) :
      checkFee A B J I F t=true := by
    have d := Nat.mul_le_mul_left 15 (Nat.mul_le_mul (a6 t)
      (Nat.mul_le_mul (b6 t) (Nat.mul_le_mul (j6 t) (Nat.mul_le_mul (i6 t) (f6 t)))))
    apply decide_eq_true
    exact (h.thresh t le).trans (d.trans_eq (by ring))
  unfold gate52
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨cut,z⟩,fee _ (Or.inl a5)⟩,fee _ (Or.inr (Or.inl b5))⟩,
    fee _ (Or.inr (Or.inr (Or.inl j5)))⟩,fee _ (Or.inr (Or.inr (Or.inr (Or.inl i5))))⟩,
    fee _ (Or.inr (Or.inr (Or.inr (Or.inr f5))))⟩

end FiveSupport

/- Remove the two forbidden indices from each block of ten. -/

namespace FiveSupport
namespace ModFive

def forbidden (r : ℕ) :=
  if r=0 then 5 else if r=2 then 2 else if r=3 then 1 else 3

def Good (x e : ℕ) := e%5 ≠ forbidden (x%5)

lemma allowed {x e : ℕ} (h : phase x e ≠ 0) : Good x e := by
  have check : ∀ t j : ZMod 5, 1+slope t*j ≠ 0 → j.val ≠ forbidden t.val := by decide +kernel
  simpa only [ZMod.val_natCast,Good] using check x e h

lemma necessary {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) :
    Good 3 a ∧ Good 5 b ∧ Good r j ∧ Good p i ∧ Good q f := by
  have u := h.residue
  have nz : (0:ZMod 5) ≠ -1 := by decide
  refine ⟨allowed ?_,?_,allowed ?_,allowed ?_,allowed ?_⟩
  · intro g;rw [g,zero_mul,zero_mul,zero_mul,zero_mul] at u;exact nz u
  · unfold Good;rw [show forbidden (5%5)=5 by decide];omega
  · intro g;rw [g,mul_zero,zero_mul,zero_mul] at u;exact nz u
  · intro g;rw [g,mul_zero,zero_mul] at u;exact nz u
  intro g;rw [g,mul_zero] at u;exact nz u

def lost (x : ℕ) : ℕ × ℕ :=
  if x=3 then (2,7)
  else if x%9=7 then
    if x%5=2 then (0,5) else if x%5=3 then (2,7) else (3,8)
  else
    if x%5=2 then (1,4) else if x%5=3 then (5,8) else (0,7)

def spot (a b k : ℕ) : ℕ :=
  k + (if a≤k then 1 else 0) + (if b≤k+1 then 1 else 0)

def expand (x k : ℕ) :=
  if x%5=0 then k else 10*(k/8)+spot (lost x).1 (lost x).2 (k%8)

lemma order (x : ℕ) {j k : ℕ} (h : j≤k) : expand x j ≤ expand x k := by
  simp only [expand,spot]
  split_ifs <;> omega

set_option maxHeartbeats 1300000 in
lemma avoid {x n : ℕ} (ne : x%5 ≠ 0) (g : Good x (degree x n)) :
    n%10 ≠ (lost x).1 ∧ n%10 ≠ (lost x).2 := by
  unfold Good degree forbidden at g
  unfold lost
  split_ifs at * <;> simp only at * <;> omega

lemma compact {x n : ℕ} (g : Good x (degree x n)) : ∃ t, t≤n ∧ expand x t=n := by
  by_cases ne : x%5=0
  · exact ⟨n,le_rfl,by rw [expand,if_pos ne]⟩
  obtain ⟨av,bv⟩ := avoid ne g
  have ok : (lost x).1 < (lost x).2 ∧ (lost x).2 < 10 := by
    unfold lost;split_ifs <;> decide
  have check : ∀ a b j : Fin 10, a.val < b.val → j.val ≠ a.val → j.val ≠ b.val →
      ∃ i : Fin 8, i.val ≤ j.val ∧ spot a.val b.val i.val = j.val := by decide +kernel
  obtain ⟨i,u,v⟩ := check ⟨(lost x).1,by omega⟩ ⟨(lost x).2,ok.2⟩ ⟨n%10,by omega⟩ ok.1 av bv
  change i.val ≤ n%10 at u
  change spot (lost x).1 (lost x).2 i.val = n%10 at v
  refine ⟨8*(n/10)+i.val,by omega,?_⟩
  rw [expand,if_neg ne,show (8*(n/10)+i.val)/8 = n/10 by omega,
    show (8*(n/10)+i.val)%8 = i.val by omega,v]
  omega

def wide (s : Axis) : Axis := ⟨s.x,expand s.x s.l,expand s.x s.u⟩

structure Located (s : Axis) (x e : ℕ) : Prop where
  atBase : s.x=x
  atIndex : ∃ k, s.l ≤ k ∧ k ≤ s.u ∧ degree x (expand x k)=e

lemma Located.part {s : Axis} {x e : ℕ} (v : Located s x e) :
    Located s.left x e ∨ Located s.right x e := by
  obtain ⟨k,l,u,w⟩ := v.atIndex
  by_cases h : k ≤ s.middle
  · exact .inl ⟨v.atBase,k,l,h,w⟩
  exact .inr ⟨v.atBase,k,lt_of_not_ge h,u,w⟩

lemma Located.place {s : Axis} {x e : ℕ} (v : Located s x e) : Placed (wide s) x e := by
  obtain ⟨k,l,u,w⟩ := v.atIndex
  have hx := v.atBase
  subst x
  exact ⟨rfl,expand s.x k,order s.x l,order s.x u,w⟩

lemma start {x e u : ℕ} (p : Placed ⟨x,0,u⟩ x e) (g : Good x e) :
    Located ⟨x,0,u⟩ x e := by
  obtain ⟨n,_,h,w⟩ := p.atIndex
  change degree x n=e at w
  rw [← w] at g
  obtain ⟨k,l,v⟩ := compact g
  exact ⟨rfl,k,Nat.zero_le k,l.trans h,by rw [v,w]⟩

end ModFive
end FiveSupport

/- Comparisons and branching directly on booleans. -/
namespace FiveSupport.ModFive
def brisk (s : Axis) (t : ℕ) :=
  bif Nat.ble t s.bottom then Nat.pow (Nat.sub s.x 1) 2 else s.top

def narrowFee (a b j i f : Axis) (t : ℕ) :=
  Nat.ble t (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 15 (Nat.add a.high 1)) (Nat.add b.high 1)) (Nat.add j.high 1)) (Nat.add i.high 1)) (Nat.add f.high 1))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (brisk a t) (brisk b t)) (brisk j t)) (brisk i t)) (brisk f t)))

def tightGate (a b j i f : Axis) : Bool :=
  let v : ℕ := 3705346855594118253554271520278013051304639509300498049262642688253220148477952
  Nat.ble (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.mul a.mL b.mL) j.mL) i.mL) f.mL) (Nat.mul (Nat.mul (Nat.mul (Nat.mul a.gL b.gL) j.gL) i.gL) f.gL)) v &&
  Nat.ble v (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.mul a.mU b.mU) j.mU) i.mU) f.mU) (Nat.mul (Nat.mul (Nat.mul (Nat.mul a.gU b.gU) j.gU) i.gU) f.gU)) &&
  narrowFee a b j i f a.bottom &&
  narrowFee a b j i f b.bottom &&
  narrowFee a b j i f j.bottom &&
  narrowFee a b j i f i.bottom &&
  narrowFee a b j i f f.bottom

/- The squared variation, penalized by the number of earlier candidates.
Only the order of the splits depends on this heuristic. -/
def priority5 (t : Axis) :=
  let s := wide t
  ((s.high - s.low)^2*100000000000000000000000000) /
    (((s.x-1)*(s.high+1)*(s.low+1))^2*(t.l+1))

def tightChoice (a b j i f : Axis) : ℕ :=
  let u := bif Nat.ble (priority5 i) (priority5 f) then (priority5 f) else (priority5 i)
  let v := bif Nat.ble (priority5 j) u then u else (priority5 j)
  let w := bif Nat.ble (priority5 b) v then v else (priority5 b)
  bif Nat.ble w (priority5 a) then 0 else
    bif Nat.ble v (priority5 b) then 1 else
      bif Nat.ble u (priority5 j) then 2 else
        bif Nat.ble (priority5 f) (priority5 i) then 3 else 4

def tightRun (gate : Axis → Axis → Axis → Axis → Axis → Bool)
    (pick : Axis → Axis → Axis → Axis → Axis → ℕ) : ℕ → Axis → Axis → Axis → Axis → Axis → Bool :=
  Nat.rec (motive:= fun _ => Axis → Axis → Axis → Axis → Axis → Bool)
  (fun _ _ _ _ _ => false)
  (fun _ run a b j i f =>
   bif gate a b j i f then
     match pick a b j i f with
     | 0 => run a.left b j i f && run a.right b j i f
     | 1 => run a b.left j i f && run a b.right j i f
     | 2 => run a b j.left i f && run a b j.right i f
     | 3 => run a b j i.left f && run a b j i.right f
     | _ => run a b j i f.left && run a b j i f.right
   else true)

lemma brisk_eq (s : Axis) (t : ℕ) : brisk s t = s.fee t := by
  unfold brisk Axis.fee
  cases e : Nat.ble t s.bottom with
  | false =>
    have h : s.bottom < t := by
      by_contra! h
      rw [Nat.ble_eq.mpr h] at e
      contradiction
    rw [if_pos h]
    rfl
  | true =>
    rw [if_neg (not_lt.mpr (Nat.ble_eq.mp e))]
    rfl

lemma fee_eq {A B J I F : Axis} {t : ℕ} (h : checkFee A B J I F t=true) :
    narrowFee A B J I F t=true := by
  unfold narrowFee
  simp only [Nat.ble_eq,brisk_eq]
  exact of_decide_eq_true h

lemma tight_pass {A B J I F : Axis} (h : gate52 A B J I F = true) :
    tightGate A B J I F = true := by
  unfold gate52 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨w,_⟩,a⟩,b⟩,j⟩,i⟩,f⟩ := h
  unfold tightGate
  simp only [Bool.and_eq_true,Nat.ble_eq]
  exact ⟨⟨⟨⟨⟨w,fee_eq a⟩,fee_eq b⟩,fee_eq j⟩,fee_eq i⟩,fee_eq f⟩

def goodHere (A B J I F : Axis) : Bool :=
  tightGate (wide A) (wide B) (wide J) (wide I) (wide F)

def tightAll (r p q : ℕ) := tightRun goodHere tightChoice 99 ⟨3,0,445⟩ ⟨5,0,205⟩ ⟨r,0,116⟩ ⟨p,0,116⟩ ⟨q,0,116⟩

set_option maxHeartbeats 300000 in
lemma descendScan {r p q a b j i f : ℕ} {A B J I F : Axis}
    (gate : Axis → Axis → Axis → Axis → Axis → Bool)
    (pick : Axis → Axis → Axis → Axis → Axis → ℕ)
    (valid : ∀ {A B J I F}, Located A 3 a → Located B 5 b → Located J r j →
      Located I p i → Located F q f → gate A B J I F = true)
    (va : Located A 3 a) (vb : Located B 5 b) (vj : Located J r j)
    (vi : Located I p i) (vf : Located F q f) (depth : ℕ)
    (ok : tightRun gate pick depth A B J I F=true) : False := by
  induction depth generalizing A B J I F with
  | zero => exact Bool.false_ne_true ok
  | succ depth ih =>
    have pass := valid va vb vj vi vf
    change (bif gate A B J I F then
       match pick A B J I F with
       | 0 => tightRun gate pick depth A.left B J I F && tightRun gate pick depth A.right B J I F
       | 1 => tightRun gate pick depth A B.left J I F && tightRun gate pick depth A B.right J I F
       | 2 => tightRun gate pick depth A B J.left I F && tightRun gate pick depth A B J.right I F
       | 3 => tightRun gate pick depth A B J I.left F && tightRun gate pick depth A B J I.right F
       | _ => tightRun gate pick depth A B J I F.left && tightRun gate pick depth A B J I F.right
      else true)=true at ok
    rw [pass] at ok
    simp only [cond_true] at ok
    split at ok
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases va.part with z|z
      · exact ih z vb vj vi vf le
      exact ih z vb vj vi vf ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vb.part with z|z
      · exact ih va z vj vi vf le
      exact ih va z vj vi vf ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vj.part with z|z
      · exact ih va vb z vi vf le
      exact ih va vb z vi vf ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vi.part with z|z
      · exact ih va vb vj z vf le
      exact ih va vb vj z vf ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vf.part with z|z
      · exact ih va vb vj vi z le
      exact ih va vb vj vi z ri

lemma sweepGood {r p q a b j i f : ℕ} (h : Situation r p q a b j i f)
    (u : 17 ≤ r) (uq : q < 320) (verified : tightAll r p q=true) : False := by
  have hr := h.hr
  have rp := h.rp
  have pq := h.pq
  have hr0 := h.r0.pos
  have hp0 := h.p0.pos
  have hq0 := h.q0.pos
  have le (t : ℕ) (d : t ∣ 3^a*5^b*r^j*p^i*q^f) : t ≤ 2^2800 :=
    (Nat.le_of_dvd (by positivity) d).trans (h.early uq).le
  have asmall := le (3^a) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  have bsmall := le (5^b) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have jsmall := le (r^j) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have ismall := le (p^i) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have fs := le (q^f) (dvd_mul_left _ _)
  have jcap {x : ℕ} (hx : 17 ≤ x) : 2^2800 < x^degree x (116+1) :=
    (by decide +kernel : 2^2800 < 17^(6*(116+1+1))).trans_le ((Nat.pow_le_pow_left hx _).trans
      (Nat.pow_le_pow_right (by omega) (broad_grid (by omega))))
  obtain ⟨pa,pb,pj,pi,pf⟩ := necessary h
  change tightRun goodHere tightChoice 99 ⟨3,0,445⟩ ⟨5,0,205⟩ ⟨r,0,116⟩ ⟨p,0,116⟩ ⟨q,0,116⟩ = true at verified
  exact descendScan (A:=⟨3,0,445⟩) (B:=⟨5,0,205⟩) (J:=⟨r,0,116⟩)
    (I:=⟨p,0,116⟩) (F:=⟨q,0,116⟩) goodHere tightChoice
    (fun s t x y z => tight_pass (alive52 h u uq s.place t.place x.place y.place z.place))
    (start (placed_from_power (by decide) (h.ga (by omega)) asmall (u:=445) (by decide +kernel)) pa)
    (start (placed_from_power (by decide) h.gb bsmall (u:=205) (by decide +kernel)) pb)
    (start (placed_from_power (by omega) h.gj jsmall (jcap u)) pj)
    (start (placed_from_power (by omega) h.gi ismall (jcap (by omega))) pi)
    (start (placed_from_power (by omega) h.gf fs (jcap (by omega))) pf) 99 verified

end FiveSupport.ModFive

/- Projecting out the fifth prime. -/

/- Large last primes with third prime at least 17. -/

namespace FiveSupport.Range17
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

structure Late (r p q a b j i f : ℕ) : Prop where
  hr : 11 ≤ r
  hp : 13 ≤ p
  hq : 17 ≤ q
  rp : r < p
  pq : p < q
  r0 : r.Prime
  p0 : p.Prime
  q0 : q.Prime
  large : 17 ≤ r
  ga : Grid 3 a
  gb : Grid 5 b
  gj : Grid r j
  gi : Grid p i
  gf : Grid q f
  parity : ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1
  bound : argument r p q a b j i f < 2^7680
  thresh : Threshold r p q a b j i f
  eq : Equation r p q a b j i f

lemma late_of {r p q a b j i f : ℕ} (h : Situation r p q a b j i f)
    (u : 17 ≤ r) : Late r p q a b j i f :=
  ⟨h.hr,h.hp,h.hq,h.rp,h.pq,h.r0,h.p0,h.q0,u,h.ga (by omega),h.gb,h.gj,h.gi,h.gf,
    h.parity,h.bound,h.thresh,h.eq⟩

lemma full_size {r p q a b j i f : ℕ} (h : Late r p q a b j i f) :
    3^a*5^b*r^j*p^i*q^f < 2^7680 := h.bound

end FiveSupport.Range17

/- The last prime is determined by the four prefix exponents and the final exponent. -/

namespace FiveSupport.Range17
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a459592
lemma odd_moment {p e : ℕ} (po : Odd p) (h : 4 ∣ e) : Odd (moment p (e+1)) := by
  have g : Even (geom p 4) := by
    simp only [geom,sum_range_succ,sum_range_zero,zero_add]
    exact (((show Odd (p^0) from po.pow).add_odd (show Odd (p^1) from po.pow)).add_odd (show Odd (p^2) from po.pow)).add_odd (show Odd (p^3) from po.pow)
  have a : Even (moment p 4) := by
    simp only [moment,sum_range_succ,sum_range_zero,zero_add]
    have o₁ : Odd (p^0*(0+1)) := (show Odd (p^0) from po.pow).mul odd_one
    have e₂ := (show Even (1+1:ℕ) by decide).mul_left (p^1)
    have o₃ := (show Odd (p^2) from po.pow).mul (show Odd (2+1:ℕ) by decide)
    have e₄ := (show Even (3+1:ℕ) by decide).mul_left (p^3)
    exact ((o₁.add_even e₂).add_odd o₃).add e₄
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => simp [moment]
  | succ k ih =>
    have h : moment p (4*k+1+4) = moment p (4*k+1) +
        p^(4*k+1)*(moment p 4+(4*k+1)*geom p 4) :=
      (OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.append_sums p (4*k+1) 4).2
    rw [show 4*(k+1)+1 = (4*k+1)+4 by omega, h]
    exact ih.add_even ((a.add (g.mul_left _)).mul_left _)

lemma high_mod {p e a b z : ℕ} (hp : 3 ≤ p)
    (h : a*moment p (e+1)+b*geom p (e+1)=2*z*scale p e) :
    (a+b)%p^e = (p*b)%p^e := by
  obtain ⟨ca,cb⟩ := closed hp e
  have h₁ := congrArg (fun t : ℕ => a*t) ca
  have h₂ := congrArg (fun t : ℕ => b*t) cb
  have h₃ := congrArg (fun t : ℕ => (p-1)^2*t) h
  have h₄ := congrArg (fun t : ℕ => t*b) (Nat.sub_add_cancel (show 1 ≤ p by omega))
  unfold scale at h₃
  have eq : a+b+p^e*(a*(p*((e+1)*(p-1)-1))+b*(p*(p-1))) =
      p*b+p^e*(2*z*(e+1)*(p-1)^2) := by
    linarith only [h₁,h₂,h₃,h₄]
  simpa only [Nat.add_mul_mod_self_left] using congrArg (fun t : ℕ => t % p^e) eq

lemma last_prime {p e a b z : ℕ} (hp : 3 ≤ p) (he : 0 < e) (ha : 0 < a)
    (h : (a*moment p (e+1)+b*geom p (e+1))=2*(z*scale p e)) :
    let T := (e+1)*(2*z)-((e+1)*a+b)
    0 < T ∧ p=(e*a+b-1)/T+1 ∧ (a+b)%p^e = (p*b)%p^e := by
  have eq : (2*z)*(p^e*(e+1)) =
      a*(∑ j ∈ range (e+1),p^j*(j+1)) + b*(∑ j ∈ range (e+1),p^j) := by
    unfold scale moment geom at h
    linarith only [h]
  have u := OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1.force_last (show 1 < p by omega) ha he eq
  rw [← mul_assoc 2 z] at h
  exact ⟨u.1,u.2,high_mod hp h⟩

lemma brief {k x p g : ℕ} (hk : 0 < k) (hp : 3 ≤ p) (hg : 4 ≤ g)
    (h : ∀ t : ℕ, t ≤ x → t ≤
      k*(if t ≤ p then 1 else if t ≤ p^g then p^2 else p^g)) :
    x ≤ k^3 ∧ x ≤ (k*p)^2 := by
  have a := h x le_rfl
  by_cases sm : x ≤ p
  · rw [if_pos sm,mul_one] at a
    have q : k ≤ k^3 := by simpa using Nat.pow_le_pow_right hk (show 1 ≤ 3 by decide)
    have u : k ≤ (k*p)^2 := by
      have g := Nat.le_mul_of_pos_right k (by omega : 0 < p)
      rw [pow_two]; exact g.trans (Nat.le_mul_of_pos_right _ (by positivity))
    exact ⟨a.trans q,a.trans u⟩
  have b := h p (le_of_not_ge sm)
  rw [if_pos le_rfl,mul_one] at b
  rw [if_neg sm] at a
  split at a
  · constructor
    · rw [pow_succ' k 2]
      exact a.trans (Nat.mul_le_mul_left k (Nat.pow_le_pow_left b 2))
    · rw [mul_pow]
      exact a.trans (Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hk))
  rename_i hx
  have c := h (p^g) (le_of_not_ge hx)
  have pp : p < p^g := by
    simpa only [pow_one] using Nat.pow_lt_pow_right (show 1 < p by omega)
      (show 1 < g by omega)
  rw [if_neg pp.not_ge,if_pos le_rfl] at c
  have le : p^2 ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega) hg).trans c
  have z := a.trans (Nat.mul_le_mul_left k c)
  constructor
  · exact (z.trans (Nat.mul_le_mul_left k (Nat.mul_le_mul_left _ le))).trans_eq (by ring)
  · exact z.trans_eq (by ring)

lemma fit {x y z a b c d p : ℕ} (h : (p-1)*(18*z) ≤ p*(9*x+y))
    (hx : x*d ≤ a*z) (hy : y*c ≤ b*z) (hp : 3 ≤ p) (hz : 0 < z) :
    p*(18*c*d-(9*a*c+b*d)) ≤ 18*c*d := by
  by_cases lo : 18*c*d ≤ 9*a*c+b*d
  · rw [Nat.sub_eq_zero_of_le lo,mul_zero]
    exact Nat.zero_le _
  have sub := Nat.sub_add_cancel (le_of_not_ge lo)
  have ps := Nat.sub_add_cancel (show 1 ≤ p by omega)
  apply Nat.le_of_mul_le_mul_right _ hz
  linarith only [Nat.mul_le_mul_right (c*d) h,Nat.mul_le_mul_right (p*c) hx,
    Nat.mul_le_mul_right (p*d) hy,congrArg (fun t : ℕ => t*(p*z)) sub,
    congrArg (fun t : ℕ => t*(18*z*c*d)) ps]

end FiveSupport.Range17

/- Four prescribed prime powers leave only a one-dimensional test. -/

namespace FiveSupport.Range17
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def prodM (r p a b j i : ℕ) :=
  moment 3 (a+1)*moment 5 (b+1)*moment r (j+1)*moment p (i+1)

def prodG (r p a b j i : ℕ) :=
  geom 3 (a+1)*geom 5 (b+1)*geom r (j+1)*geom p (i+1)

def prodS (r p a b j i : ℕ) :=
  scale 3 a*scale 5 b*scale r j*scale p i

lemma ceiling {r p q a b j i f : ℕ} (h : Late r p q a b j i f) :
    let x := prodM r p a b j i
    let y := prodG r p a b j i
    let z := prodS r p a b j i
    0 < x ∧ Odd x ∧ y ≤ z ∧ x < 2*z ∧ (q-1)*(18*z) ≤ q*(9*x+y) := by
  let x := prodM r p a b j i
  let y := prodG r p a b j i
  let z := prodS r p a b j i
  have aux {w e : ℕ} (hw : 3 ≤ w) (ho : Odd w) (he : Grid w e) :
      Odd (moment w (e+1)) ∧ geom w (e+1) ≤ scale w e :=
    ⟨odd_moment ho he.2.1,(coarse hw ((by decide : 0 < 8).trans_le he.1)).2.2⟩
  have hr := h.hr
  have hp := h.hp
  have hq := h.hq
  have a1 := aux (by decide) (by decide) h.ga
  have b1 := aux (by decide) (by decide) h.gb
  have j1 := aux (by omega) (h.r0.odd_of_ne_two (by omega)) h.gj
  have i1 := aux (by omega) (h.p0.odd_of_ne_two (by omega)) h.gi
  have odd : Odd x := ((a1.1.mul b1.1).mul j1.1).mul i1.1
  have lim : y ≤ z :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a1.2 b1.2) j1.2) i1.2
  have t : 3 ≤ q := by omega
  have zero : x*moment q (f+1) + y*geom q (f+1) = 2*(z*scale q f) := h.eq
  have full := edge t le_rfl h.gf.1
  have sm := (coarse t ((by decide : 0<8).trans_le h.gf.1)).1
  refine ⟨odd.pos,odd,lim,?_,?_⟩
  · change x < 2*z
    apply Nat.lt_of_mul_lt_mul_right (a := scale q f)
    have lo := Nat.mul_lt_mul_of_pos_left sm odd.pos
    linarith only [lo,zero,Nat.zero_le (y*geom q (f+1))]
  · change (q-1)*(18*z) ≤ q*(9*x+y)
    apply Nat.le_of_mul_le_mul_right _ (scale_pos t f)
    linarith only [congrArg (fun w : ℕ => 9*(q-1)*w) zero,
      Nat.mul_le_mul_left (9*x) full.1,
      Nat.mul_le_mul_left y full.2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a459592
lemma last_data {x y z p g : ℕ} (hp : 3 ≤ p) (oddP : Odd p) (hg : 8 ≤ g)
    (odd : Odd x) (lim : y ≤ z) (lt : x < 2*z)
    (ht : x*moment p (g+1)+y*geom p (g+1)=2*(z*scale p g)) :
    let v := (g+1)*(2*z)-((g+1)*x+y)
    0 < v ∧ p=(g*x+y-1)/v+1 ∧ (x+y)%p^8=(p*y)%p^8 ∧
      p^(g-1)<2*z ∧ 8*x ≤ 9*(2*z-x)*p := by
  let v := (g+1)*(2*z)-((g+1)*x+y)
  obtain ⟨hv,base,hit⟩ := last_prime hp (by omega : 0 < g) odd.pos ht
  change 0 < v at hv
  change p = (g*x+y-1)/v+1 at base
  have dv := pow_dvd_pow p hg
  refine ⟨hv,base,?_,?_,?_⟩
  · rw [← Nat.mod_mod_of_dvd _ dv,hit,Nat.mod_mod_of_dvd _ dv]
  · by_contra! hle
    have le : p*(2*z) ≤ p^g := by
      have l := Nat.mul_le_mul_left p hle
      rwa [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ g)] at l
    have uu : x+y < p^g := by
      have l := Nat.mul_le_mul_right (2*z) hp
      omega
    have vv : p*y < p^g :=
      (Nat.mul_lt_mul_of_pos_left (show y < 2*z by omega) (by omega : 0 < p)).trans_le le
    rw [Nat.mod_eq_of_lt uu,Nat.mod_eq_of_lt vv] at hit
    have eq : x=(p-1)*y := by
      have a := congrArg (fun t : ℕ => t*y) (Nat.sub_add_cancel (show 1 ≤ p by omega))
      linarith only [a,hit]
    have oddp := Nat.odd_iff.mp oddP
    have ev := (show Even (p-1) by rw [Nat.even_iff];omega).mul_right y
    rw [eq] at odd
    exact (Nat.not_odd_iff_even.mpr ev) odd
  · have lo : g*x ≤ p*v := by
      have fac := (Nat.div_lt_iff_lt_mul hv).mp (show (g*x+y-1)/v < p by omega)
      omega
    have up : v ≤ (g+1)*(2*z-x) := by
      unfold v
      rw [Nat.mul_sub]
      omega
    have cut := lo.trans (Nat.mul_le_mul_left p up)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < g+1 by omega)
    linarith only [cut,Nat.mul_le_mul_right x hg]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a459592
def screen (a b c g r : ℕ) : Bool :=
  let v := (g+1)*(2*c)-((g+1)*a+b)
  let p := (g*a+b-1)/v+1
  v == 0 || Nat.ble p r || (a+b)%(p^8) != (p*b)%(p^8)

lemma start_index {a g : ℕ} (h : (a*(g/2+1))%8=1) (h4 : 4 ∣ g) (hg : 8 ≤ g) :
    8+(2*a+6)%16 ≤ g ∧ (8+(2*a+6)%16)%16 = g%16 := by
  have inv : ∀ i j : Fin 8, i.val*j.val%8=1 → i.val=j.val := by decide
  have a8 : a%8 = (g/2+1)%8 :=
    inv ⟨a%8,by omega⟩ ⟨(g/2+1)%8,by omega⟩ (by
      dsimp only
      rwa [← Nat.mul_mod])
  omega

end FiveSupport.Range17

/- Only one residue class modulo sixteen needs to be tested for the exponent of q. -/

namespace FiveSupport.Range17
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def offset (a b j i : ℕ) := 8+(2*((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1))+6)%16

lemma last_limit {r p q a b j i f : ℕ} (h : Late r p q a b j i f) (qt : 320 ≤ q) :
    f < 960 := by
  have up : q^f < 2^7680 := by
    refine lt_of_le_of_lt ?_ (full_size h)
    have c3 : 0 < 3^a := Nat.pow_pos (by decide)
    have c5 : 0 < 5^b := Nat.pow_pos (by decide)
    have cr : 0 < r^j := Nat.pow_pos h.r0.pos
    have cp : 0 < p^i := Nat.pow_pos h.p0.pos
    exact Nat.le_mul_of_pos_left (q^f) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos c3 c5) cr) cp)
  have pl := (Nat.pow_le_pow_left ((by decide : 2^8 ≤ 320).trans qt) f).trans_lt up
  rw [←pow_mul] at pl
  have w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp pl
  omega

lemma Placed.pinned {s : Axis} {x e : ℕ} (h : Placed s x e)
    (h0 : 3 ≤ x) (h1 : s.l=s.u) :
    s.low = e ∧ s.m0 = moment x (e+1) ∧ s.g0 = geom x (e+1) ∧ s.small = scale x e := by
  obtain ⟨rfl,z,v,w,rfl⟩ := h
  have ze : z=s.l := by omega
  subst z
  have t := s.low_eq h0
  exact ⟨rfl,t.2,t.1,by change s.bottom*(s.low+1)=(s.low+1)*s.bottom;rw [mul_comm]⟩

end FiveSupport.Range17

/- Branch and bound for the four remaining coordinates. -/

namespace FiveSupport.Range17
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def maximumF (v : ℕ) :=
  if 2*v ≤ 2^512 then 64 else if 2*v ≤ 2^1024 then 128 else if 2*v ≤ 2^2048 then 256
  else if 2*v ≤ 2^4096 then 512 else 959

def pick4 (a b j i : Axis) : ℕ :=
  let s := max (max (max a.score b.score) j.score) i.score
  if s=a.score then 0 else if s=b.score then 1 else if s=j.score then 2 else 3

def pin4 (a b j i : Axis) : Bool :=
  a.l==a.u && b.l==b.u && j.l==j.u && i.l==i.u

def scan4 (gate pin exit : Axis → Axis → Axis → Axis → Bool)
    (pick : Axis → Axis → Axis → Axis → ℕ) : ℕ → Axis → Axis → Axis → Axis → Bool :=
  Nat.rec (motive:= fun _ => Axis → Axis → Axis → Axis → Bool)
    (fun _ _ _ _ => false)
    (fun _ run a b j i =>
      if gate a b j i then
        if pin a b j i then exit a b j i else
        match pick a b j i with
        | 0 => run a.left b j i && run a.right b j i
        | 1 => run a b.left j i && run a b.right j i
        | 2 => run a b j.left i && run a b j.right i
        | _ => run a b j i.left && run a b j i.right
      else true)

end FiveSupport.Range17

/- Cost of the fifth prime and its power, tested at an arbitrary earlier threshold. -/

namespace FiveSupport.Range17
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma maxF_ok {q f z v : ℕ} (hq : 320 ≤ q) (hf : f<960)
    (pq : q^(f-1)<2*z) (bd : z ≤ v) : f ≤ maximumF v := by
  have aux {w : ℕ} (t : 2*v ≤ 2^(8*w)) : f ≤ w := by
    have r := (Nat.pow_le_pow_left (show 2^8 ≤ q by omega) (f-1)).trans_lt
      (pq.trans_le ((Nat.mul_le_mul_left 2 bd).trans t))
    rw [←pow_mul] at r
    have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp r
    omega
  unfold maximumF
  split
  · exact aux (w:=64) (by assumption)
  split
  · exact aux (w:=128) (by assumption)
  split
  · exact aux (w:=256) (by assumption)
  split
  · exact aux (w:=512) (by assumption)
  omega

lemma Placed.mono {s : Axis} {x e : ℕ} (w : Placed s x e) (hp : 3 ≤ x) :
    scale x e ≤ s.large := by
  obtain ⟨rfl,z⟩ := w
  have b := (Axis.bounds z).2
  unfold scale Axis.large Axis.top
  rw [mul_comm (s.x^s.high)]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) b)

lemma Placed.cost {s : Axis} {x e t : ℕ} (w : Placed s x e)
    (hp : 3 ≤ x) (ep : 8 ≤ e) {v : ℕ} (le : v ≤ t) :
    denom x e v ≤ (s.high+1)*s.fee t := by
  have z := (w.data hp ep).2.2.2.2.2 v
  apply z.trans
  apply Nat.mul_le_mul_left
  unfold Axis.fee
  split
  · rw [if_pos (by omega)]
  split
  · have xx := w.atBase
    have he := (Axis.bounds w.atIndex).2
    exact (Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  exact le_rfl

end FiveSupport.Range17

/- Admissible points can never be discarded by the four-axis gate. -/

namespace FiveSupport.Range17
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma fifth_fee {q f m : ℕ} (h : f ≤ m) (t : ℕ) :
    denom q f t ≤ (m+1)*(if t ≤ q then 1 else if t ≤ q^f then q^2 else q^f) := by
  unfold denom scale
  split
  · rw [mul_one]
    omega
  split
  · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)
  exact Nat.mul_le_mul_right _ (by omega)

lemma smaller_cut {x z a c : ℕ} (lt : x < 2*z)
    (hc : 0 < c) (a0 : z*a ≤ c*x) : a<2*c := by
  apply Nat.lt_of_mul_lt_mul_left (a:=z)
  exact a0.trans_lt ((Nat.mul_lt_mul_of_pos_left lt hc).trans_eq (by ring))

lemma Placed.small_pos {s : Axis} {x e : ℕ} (w : Placed s x e) (hp : 3 ≤ x) :
    0 < s.small := by
  have c := w.atBase
  exact Nat.mul_pos (Nat.pow_pos (by omega : 0 < s.x)) (Nat.succ_pos _)

lemma swap_mul {x y a b : ℕ} (h : x*y ≤ a*b) : y*x ≤ b*a := by
  rwa [mul_comm y,mul_comm b]

end FiveSupport.Range17

namespace FiveSupport.Range17
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma full_axes {r p q a b j i f : ℕ} (h : Late r p q a b j i f) :
    Placed ⟨3,0,1220⟩ 3 a ∧ Placed ⟨5,0,552⟩ 5 b ∧
    Placed ⟨r,0,320⟩ r j ∧ Placed ⟨p,0,320⟩ p i := by
  have hr := h.large
  have hp := h.rp
  have c3 : 0 < 3^a := Nat.pow_pos (by decide)
  have c5 : 0 < 5^b := Nat.pow_pos (by decide)
  have cr : 0 < r^j := Nat.pow_pos h.r0.pos
  have cp : 0 < p^i := Nat.pow_pos h.p0.pos
  have cq : 0 < q^f := Nat.pow_pos h.q0.pos
  have z := (Nat.le_mul_of_pos_right _ cq).trans (show 3^a*5^b*r^j*p^i*q^f ≤ 2^7680 from
    (full_size h).le)
  have t := (Nat.le_mul_of_pos_right _ cp).trans z
  have u := (Nat.le_mul_of_pos_right _ cr).trans t
  have w {x : ℕ} (hx : 17 ≤ x) : 2^7680 < x^degree x (320+1) :=
    (by decide +kernel : 2^7680 < 17^(6*(320+1+1))).trans_le ((Nat.pow_le_pow_left hx _).trans
      (Nat.pow_le_pow_right (by omega) (broad_grid (by omega))))
  exact ⟨placed_from_power (by decide) h.ga ((Nat.le_mul_of_pos_right _ c5).trans u) (by decide +kernel),
    placed_from_power (by decide) h.gb ((Nat.le_mul_of_pos_left _ c3).trans u) (by decide +kernel),
    placed_from_power (by omega) h.gj ((Nat.le_mul_of_pos_left _ (Nat.mul_pos c3 c5)).trans t) (w hr),
    placed_from_power (by omega) h.gi ((Nat.le_mul_of_pos_left _
      (Nat.mul_pos (Nat.mul_pos c3 c5) cr)).trans z) (w (by omega))⟩

end FiveSupport.Range17

/- If the last power was required to pay an earlier threshold, its exponent has a separate bound. -/

namespace FiveSupport.Range17
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def floorPrime (x u : ℕ) := max 320 (8*x/(9*(2*u-x)))

def low4 (A B J I : Axis) :=
  floorPrime (A.m0*B.m0*J.m0*I.m0) (A.small*B.small*J.small*I.small)

def due (cost t drop top l total : ℕ) :=
  if drop=0 then total else
  if t ≤ cost*(top/drop)^2 then total else cost*l+1

def pay4 (a b j i : Axis) (l : ℕ) :=
  let u := a.small*b.small*j.small*i.small
  let v := a.large*b.large*j.large*i.large
  let top := 18*u*v
  let y := a.m1*b.m1*j.m1*i.m1
  let g := a.g0*b.g0*j.g0*i.g0
  let drop := top-(9*y*u+g*v)
  let bound := 15*(a.high+1)*(b.high+1)*(j.high+1)*(i.high+1)*(maximumF v + 1)
  let cost := fun t => due (bound*a.fee t*b.fee t*j.fee t*i.fee t) t drop top l (2*v)
  min (2*v) (min (min (cost a.bottom) (cost b.bottom)) (min (cost j.bottom) (cost i.bottom)))

def shortScan (x y z l cap : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive:= fun _ => ℕ → Bool) (fun _ => true)
    (fun _ run a => Nat.ble cap (l^(a-1)) ||
      (((a%12==4) || screen x y z a 319) && run (a+16)))

def final4 (A B J I : Axis) : Bool :=
  let l := low4 A B J I
  shortScan (A.m0*B.m0*J.m0*I.m0) (A.g0*B.g0*J.g0*I.g0)
    (A.small*B.small*J.small*I.small) l (pay4 A B J I l)
    60 (offset A.low B.low J.low I.low)

end FiveSupport.Range17

/- An oversized threshold forces a contribution from the entire last prime power. -/

namespace FiveSupport.Range17
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma due_bound {k x q f drop top l total : ℕ} (hp : 320 ≤ q) (hg : 8 ≤ f)
    (lim : q*drop ≤ top) (lq : l ≤ q) (lt : l^(f-1)<total)
    (h : ∀ t : ℕ, t ≤ x → t ≤
      k*(if t ≤ q then 1 else if t ≤ q^f then q^2 else q^f)) :
    l^(f-1)<due k x drop top l total := by
  unfold due
  split
  · exact lt
  rename_i nz
  split
  · exact lt
  rename_i hi
  have large : q^f < x := by
    by_contra! hle
    have qq := (Nat.le_div_iff_mul_le (by omega : 0 < drop)).mpr lim
    have r := h x le_rfl
    apply hi
    apply r.trans
    apply Nat.mul_le_mul_left
    split
    · exact Nat.one_le_pow _ _ (by omega)
    exact Nat.pow_le_pow_left qq 2
  have hq : q < q^f :=
    (pow_one q).symm.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have side := h (q^f) large.le
  rw [if_neg hq.not_ge,if_pos le_rfl] at side
  have narrow : q^(f-2) ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<q^2 by positivity)
    rw [←pow_add,Nat.sub_add_cancel (by omega : 2 ≤ f)]
    exact side
  rw [show f-1=(f-2)+1 by omega,pow_succ]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left lq _).trans narrow))

lemma floorPrime_le {x z a c q : ℕ}
    (lt : x < 2*z) (qt : 320 ≤ q) (hz : 0 < z) (hc : 0 < c)
    (a0 : z*a ≤ c*x) (h : 8*x ≤ 9*(2*z-x)*q) : floorPrime a c ≤ q := by
  have lo := smaller_cut lt hc a0
  apply max_le qt
  apply Nat.div_le_of_le_mul
  apply Nat.le_of_mul_le_mul_left _ hz
  have e := Nat.sub_add_cancel lt.le
  have e' := Nat.sub_add_cancel lo.le
  linarith only [Nat.mul_le_mul_left c h,Nat.mul_le_mul_right 8 a0,
    Nat.mul_le_mul_right (9*q) a0,congrArg (fun w : ℕ => 9*c*q*w) e,
    congrArg (fun w : ℕ => 9*z*q*w) e']

lemma allow_due {r p q a b j i f m drop top l total : ℕ} {A B J I : Axis}
    (h : Late r p q a b j i f) (qt : 320 ≤ q)
    (va : Placed A 3 a) (vb : Placed B 5 b) (vj : Placed J r j)
    (vi : Placed I p i) (fm : f ≤ m) (lim : q*drop ≤ top)
    (lq : l ≤ q) (lt : l^(f-1)<total)
    (t : ℕ) (u : t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i) :
    l^(f-1)<due (15*(A.high+1)*(B.high+1)*(J.high+1)*(I.high+1)*(m+1)*
      A.fee t*B.fee t*J.fee t*I.fee t) t drop top l total := by
  have hr := h.hr
  have hp := h.hp
  apply due_bound qt h.gf.1 lim lq lt
  intro v hv
  have up : v ≤ 3^a ∨ v ≤ 5^b ∨ v ≤ r^j ∨ v ≤ p^i ∨ v ≤ q^f := by
    rcases u with u|u|u|u
    · exact Or.inl (hv.trans u)
    · exact Or.inr (Or.inl (hv.trans u))
    · exact Or.inr (Or.inr (Or.inl (hv.trans u)))
    exact Or.inr (Or.inr (Or.inr (Or.inl (hv.trans u))))
  have d := Nat.mul_le_mul_left 15 (Nat.mul_le_mul (Placed.cost va (by decide) h.ga.1 hv)
    (Nat.mul_le_mul (Placed.cost vb (by decide) h.gb.1 hv)
    (Nat.mul_le_mul (Placed.cost vj (by omega) h.gj.1 hv)
    (Nat.mul_le_mul (Placed.cost vi (by omega) h.gi.1 hv) (fifth_fee (q:=q) fm v)))))
  exact (h.thresh v up).trans (d.trans_eq (by ring))

end FiveSupport.Range17

/- The additional bound is compatible with every actual solution. -/

namespace FiveSupport.Range17
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 850000 in
lemma pay_ok {r p q a b j i f : ℕ} {A B J I : Axis}
    (h : Late r p q a b j i f) (qt : 320 ≤ q)
    (va : Placed A 3 a) (vb : Placed B 5 b) (vj : Placed J r j)
    (vi : Placed I p i) :
    low4 A B J I ≤ q ∧ (low4 A B J I)^(f-1)<pay4 A B J I (low4 A B J I) := by
  have hr : 3 ≤ r := (by decide : 3≤11).trans h.hr
  have hp : 3 ≤ p := (by decide : 3≤13).trans h.hp
  have hq : 3 ≤ q := by omega
  obtain ⟨a1,_,a3,a4,a5,_⟩ := va.data (by decide) h.ga.1
  obtain ⟨b1,_,b3,b4,b5,_⟩ := vb.data (by decide) h.gb.1
  obtain ⟨j1,_,j3,j4,j5,_⟩ := vj.data hr h.gj.1
  obtain ⟨i1,_,i3,i4,i5,_⟩ := vi.data hp h.gi.1
  have pp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (scale_pos (by decide : 3 ≤ 3) a) (scale_pos (by decide : 3 ≤ 5) b))
      (scale_pos hr j)) (scale_pos hp i)
  have pl := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Placed.small_pos va (by decide)) (Placed.small_pos vb (by decide))) (Placed.small_pos vj hr)) (Placed.small_pos vi hp)
  obtain ⟨_,odd,lim,lt,ratio⟩ := ceiling h
  obtain ⟨_,_,_,l,lo⟩ :=
    last_data hq (h.q0.odd_of_ne_two (by omega)) h.gf.1 odd lim lt h.eq
  have lq : low4 A B J I ≤ q :=
    floorPrime_le lt qt pp pl (stack (stack (stack a1 b1) j1) i1) lo
  have bound := fit ratio (swap_mul (stack (stack (stack a3 b3) j3) i3))
    (swap_mul (stack (stack (stack a4 b4) j4) i4)) hq pp
  have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Placed.mono va (by decide)) (Placed.mono vb (by decide))) (Placed.mono vj hr)) (Placed.mono vi hp)
  have cut := (Nat.pow_le_pow_left lq (f-1)).trans_lt (l.trans_le (Nat.mul_le_mul_left 2 v))
  have fm := maxF_ok qt (last_limit h qt) l v
  have fee := allow_due h qt va vb vj vi fm bound lq cut
  exact ⟨lq,lt_min cut (lt_min
    (lt_min (fee _ (Or.inl a5)) (fee _ (Or.inr (Or.inl b5))))
    (lt_min (fee _ (Or.inr (Or.inr (Or.inl j5)))) (fee _ (Or.inr (Or.inr (Or.inr i5))))))⟩

end FiveSupport.Range17

/- Proof of the test used at a singleton. -/

namespace FiveSupport.Range17
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma scan_hit {x y z p g l cap : ℕ} (hl : 0 < l) (lt : 319 < p) (hpow : l^(g-1)<cap)
    (hv : 0 < (g+1)*(2*z)-((g+1)*x+y))
    (base : p=(g*x+y-1)/((g+1)*(2*z)-((g+1)*x+y))+1)
    (hit : (x+y)%p^8=(p*y)%p^8) (res : g%12≠4)
    {k a : ℕ} (h : a ≤ g) (hq : a%16=g%16) (hi : g < a+16*k) :
    shortScan x y z l cap k a = false := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    have w := (Nat.pow_le_pow_right hl (Nat.sub_le_sub_right h 1)).trans_lt hpow
    have cut : Nat.ble cap (l^(a-1)) = false :=
      Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp w.not_ge)
    change (Nat.ble cap (l^(a-1)) ||
      (((a%12==4) || screen x y z a 319) && shortScan x y z l cap k (a+16))) = false
    rw [cut,Bool.false_or]
    by_cases v : a=g
    · subst a
      have up : Nat.ble p 319 = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp lt.not_ge)
      have no : screen x y z g 319 = false := by
        unfold screen
        dsimp only
        rw [← base,up,hit]
        simp [hv.ne']
      simp [no,res]
    rw [ih (a:=a+16) (by omega) (by omega) (by omega),Bool.and_false]

lemma fail_final {r p q a b j i f : ℕ} {A B J I : Axis}
    (h : Late r p q a b j i f) (qt : 320 ≤ q)
    (va : Placed A 3 a) (vb : Placed B 5 b) (vj : Placed J r j)
    (vi : Placed I p i) (pin : pin4 A B J I = true) : final4 A B J I = false := by
  have hr := h.hr
  have hp := h.hp
  have hq : 3 ≤ q := by omega
  obtain ⟨_,odd,lim,lt,_⟩ := ceiling h
  obtain ⟨hv,base,hit,_,_⟩ :=
    last_data hq (h.q0.odd_of_ne_two (by omega)) h.gf.1 odd lim lt h.eq
  have he := h.gf.2.2
  have res : f%12≠4 := by omega
  have hb := last_limit h qt
  have l : 320 ≤ low4 A B J I := le_max_left _ _
  have ⟨lo,eq⟩ := start_index h.parity h.gf.2.1 h.gf.1
  have pay := (pay_ok h qt va vb vj vi).2
  simp only [pin4,Bool.and_eq_true,beq_iff_eq] at pin
  obtain ⟨a1,a2,a3,a4⟩ := Placed.pinned va (by decide) pin.1.1.1
  obtain ⟨b1,b2,b3,b4⟩ := Placed.pinned vb (by decide) pin.1.1.2
  obtain ⟨j1,j2,j3,j4⟩ := Placed.pinned vj (by omega) pin.1.2
  obtain ⟨i1,i2,i3,i4⟩ := Placed.pinned vi (by omega) pin.2
  unfold final4
  dsimp only
  rw [a1,a2,a3,a4,b1,b2,b3,b4,j1,j2,j3,j4,i1,i2,i3,i4]
  unfold offset
  exact scan_hit (by omega) (by omega) pay hv base hit res lo eq (by omega)

end FiveSupport.Range17

/- Joint lower and upper tests for a single exponent in the fifth power. -/
namespace FiveSupport.Range17
open Finset

/-- If the estimate at x cannot be paid before the fifth power, the
threshold at that fifth power must itself be affordable. -/
def cutoff (l u m k x : ℕ) :=
  if x ≤ k*(m+1)*u^2 then l^34 else k

def Pays (l u f cap need : ℕ) : Prop :=
  need < (f+1)*u^f ∧
  ∀ j : ℕ, 8 ≤ j → j ≤ 36 → j ≤ f → l^(j-2) ≤ cap*(j+1)

lemma shorter {l k f : ℕ} (hl : 2 ≤ l)
    (b : l^(f-2) ≤ k*(f+1)) (j : ℕ) (hj : 8 ≤ j) (jf : j ≤ f) :
    l^(j-2) ≤ k*(j+1) := by
  induction f,jf using Nat.le_induction with
  | base => exact b
  | succ f h ih =>
    apply ih
    have e : f+1-2 = f-2+1 := by omega
    rw [e,pow_succ] at b
    apply Nat.le_of_mul_le_mul_right _ (show 0<l by omega)
    apply b.trans
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_left (f+1) hl
    omega

lemma at_both {k x q f l u m : ℕ}
    (l0 : 2 ≤ l) (lq : l ≤ q) (qu : q ≤ u) (hf : 8 ≤ f) (fm : f ≤ m)
    (h : ∀ t : ℕ, t ≤ x → t ≤
      k*(f+1)*(if t ≤ q then 1 else if t ≤ q^f then q^2 else q^f)) :
    Pays l u f (cutoff l u m k x) ((x-1)/k) := by
  have pq : 0 < q := by omega
  have pu : 0 < u := by omega
  have xp := h x le_rfl
  constructor
  · have far : 0 < (f+1)*u^f := by positivity
    by_cases zero : x=0
    · simpa only [zero,Nat.zero_sub,Nat.zero_div] using far
    have pk : 0 < k := by
      by_contra! hle
      rw [show k=0 by omega,zero_mul,zero_mul] at xp
      omega
    have g : x ≤ k*(f+1)*u^f := by
      apply xp.trans
      apply Nat.mul_le_mul_left
      split
      · exact Nat.one_le_pow _ _ pu
      split
      · exact (Nat.pow_le_pow_right pq (by omega : 2 ≤ f)).trans (Nat.pow_le_pow_left qu _)
      exact Nat.pow_le_pow_left qu _
    apply (Nat.div_lt_iff_lt_mul pk).mpr
    rw [mul_comm _ k,← mul_assoc]
    omega
  intro j hj lim jf
  unfold cutoff
  split
  · exact (Nat.pow_le_pow_right (by omega : 0<l) (by omega : j-2≤34)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  rename_i hbig
  have low : q^f < x := by
    by_contra! hle
    apply hbig
    apply xp.trans
    apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ fm))
    split
    · exact Nat.one_le_pow _ _ pu
    exact Nat.pow_le_pow_left qu _
  have lt : q < q^f :=
    (pow_one q).symm.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have side := h (q^f) low.le
  rw [if_neg lt.not_ge,if_pos le_rfl] at side
  have co : q^(f-2) ≤ k*(f+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q^2 by positivity)
    rw [←pow_add,Nat.sub_add_cancel (by omega : 2 ≤ f)]
    exact side
  exact shorter l0 ((Nat.pow_le_pow_left lq _).trans co) j hj jf

lemma Pays.join {l u f a b c d : ℕ} (h : Pays l u f a b) (g : Pays l u f c d) :
    Pays l u f (min a c) (max b d) := by
  refine ⟨max_lt h.1 g.1,?_⟩
  intro j hj lim jf
  rcases le_total a c with t|t
  · rw [min_eq_left t]; exact h.2 j hj lim jf
  rw [min_eq_right t]
  exact g.2 j hj lim jf

end FiveSupport.Range17

/- More bounds on the last exponent in the fourth-power case. -/

/- The nontrivial cuts in f occur consecutively at 8,12,20,24,32,36. -/
namespace FiveSupport.Range17

def withinWindow (l u cap need : ℕ) : Bool :=
  if cap*9 < l^6 then false else
  if cap*13 < l^10 then decide (need < 9*u^8) else
  if cap*21 < l^18 then decide (need < 13*u^12) else
  if cap*25 < l^22 then decide (need < 21*u^20) else
  if cap*33 < l^30 then decide (need < 25*u^24) else
  if cap*37 < l^34 then decide (need < 33*u^32) else true

lemma withinWindow_ok {l u f cap need : ℕ} (p : 0 < u) (hf : 8 ≤ f)
    (mod : f%12=0 ∨ f%12=8) (v : Pays l u f cap need) :
    withinWindow l u cap need = true := by
  have large {j : ℕ} (lower : 8 ≤ j) (upper : j ≤ 36)
      (bad : cap*(j+1) < l^(j-2)) : f < j := by
    by_contra! e
    exact bad.not_ge (v.2 j lower upper e)
  have pay {j : ℕ} (le : f ≤ j) : need < (j+1)*u^j :=
    v.1.trans_le (Nat.mul_le_mul (Nat.succ_le_succ le) (Nat.pow_le_pow_right p le))
  unfold withinWindow
  split
  · rename_i h
    exact (h.not_ge (v.2 8 le_rfl (by decide) hf)).elim
  split
  · rename_i h
    have := large (j:=12) (by decide) (by decide) h
    exact decide_eq_true (pay (j:=8) (by omega))
  split
  · rename_i h
    have := large (j:=20) (by decide) (by decide) h
    exact decide_eq_true (pay (j:=12) (by omega))
  split
  · rename_i h
    have := large (j:=24) (by decide) (by decide) h
    exact decide_eq_true (pay (j:=20) (by omega))
  split
  · rename_i h
    have := large (j:=32) (by decide) (by decide) h
    exact decide_eq_true (pay (j:=24) (by omega))
  split
  · rename_i h
    have := large (j:=36) (by decide) (by decide) h
    exact decide_eq_true (pay (j:=32) (by omega))
  rfl

def checkJoint (l u m k : ℕ) (A B J I : Axis) : Bool :=
  let w (t : ℕ) := k*A.fee t*B.fee t*J.fee t*I.fee t
  let c (t : ℕ) := cutoff l u m (w t) t
  let d (t : ℕ) := (t-1)/w t
  let paid := min (min (c A.bottom) (c B.bottom)) (min (c J.bottom) (c I.bottom))
  let left := max (max (d A.bottom) (d B.bottom)) (max (d J.bottom) (d I.bottom))
  withinWindow l u paid left

end FiveSupport.Range17

/- More bounds on the last exponent in the fourth-power case. -/

/- The lower cost and upper size can be obtained from different powers. -/
namespace FiveSupport.Range17

def jointFee (A B J I : Axis) (t : ℕ) :=
  15*(A.high+1)*(B.high+1)*(J.high+1)*(I.high+1)*
    A.fee t*B.fee t*J.fee t*I.fee t

lemma allowJoint {r p q a b j i f l u m : ℕ} {A B J I : Axis}
    (h : Late r p q a b j i f) (_qt : 320 ≤ q)
    (va : Placed A 3 a) (vb : Placed B 5 b) (vj : Placed J r j)
    (vi : Placed I p i) (fm : f ≤ m) (l0 : 2 ≤ l)
    (lq : l ≤ q) (qu : q ≤ u)
    (t : ℕ) (which : t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i) :
    Pays l u f (cutoff l u m (jointFee A B J I t) t) ((t-1)/jointFee A B J I t) := by
  have hr := h.hr
  have hp := h.hp
  apply at_both l0 lq qu h.gf.1 fm
  intro v hv
  have up : v ≤ 3^a ∨ v ≤ 5^b ∨ v ≤ r^j ∨ v ≤ p^i ∨ v ≤ q^f := by
    rcases which with w|w|w|w
    · exact Or.inl (hv.trans w)
    · exact Or.inr (Or.inl (hv.trans w))
    · exact Or.inr (Or.inr (Or.inl (hv.trans w)))
    exact Or.inr (Or.inr (Or.inr (Or.inl (hv.trans w))))
  have d := Nat.mul_le_mul_left 15 (Nat.mul_le_mul (Placed.cost va (by decide) h.ga.1 hv)
    (Nat.mul_le_mul (Placed.cost vb (by decide) h.gb.1 hv)
    (Nat.mul_le_mul (Placed.cost vj (by omega) h.gj.1 hv)
    (Nat.mul_le_mul (Placed.cost vi (by omega) h.gi.1 hv) (fifth_fee (q:=q) (le_refl f) v)))))
  exact (h.thresh v up).trans (d.trans_eq (by unfold jointFee; ring))

end FiveSupport.Range17

/- Simultaneous control of the last power using a fixed denominator for the first four. -/

namespace FiveSupport.Range17

lemma fit_common {x y z a b c p : ℕ} (h : (p-1)*(18*z) ≤ p*(9*x+y))
    (hx : c*x ≤ z*a) (hy : c*y ≤ z*b) (hp : 3 ≤ p) (hz : 0 < z) :
    p*(18*c-(9*a+b)) ≤ 18*c := by
  by_cases lo : 18*c ≤ 9*a+b
  · rw [Nat.sub_eq_zero_of_le lo,mul_zero]
    exact Nat.zero_le _
  have sub := Nat.sub_add_cancel (le_of_not_ge lo)
  have ps := Nat.sub_add_cancel (show 1 ≤ p by omega)
  apply Nat.le_of_mul_le_mul_right _ hz
  linarith only [Nat.mul_le_mul_right c h,Nat.mul_le_mul_right (9*p) hx,
    Nat.mul_le_mul_right p hy,congrArg (fun t : ℕ => t*(p*z)) sub,
    congrArg (fun t : ℕ => t*(18*z*c)) ps]

def rounded4 := unit52*unit52*unit52*unit52

def cube (A B J I : Axis) (t : ℕ) :=
  Nat.ble t ((jointFee A B J I t*960)^3)

lemma cube_ok {r p q a b j i f : ℕ} {A B J I : Axis}
    (h : Late r p q a b j i f) (qt : 320 ≤ q)
    (va : Placed A 3 a) (vb : Placed B 5 b) (vj : Placed J r j)
    (vi : Placed I p i)
    (t : ℕ) (which : t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i) :
    cube A B J I t = true := by
  have hr := h.hr
  have hp := h.hp
  have fq := h.gf.1
  have fl := last_limit h qt
  have hh : ∀ v, v ≤ t → v ≤ jointFee A B J I t*960*
      (if v ≤ q then 1 else if v ≤ q^f then q^2 else q^f) := by
    intro v hv
    have up : v ≤ 3^a ∨ v ≤ 5^b ∨ v ≤ r^j ∨ v ≤ p^i ∨ v ≤ q^f := by
      rcases which with w|w|w|w
      · exact Or.inl (hv.trans w)
      · exact Or.inr (Or.inl (hv.trans w))
      · exact Or.inr (Or.inr (Or.inl (hv.trans w)))
      exact Or.inr (Or.inr (Or.inr (Or.inl (hv.trans w))))
    have d := Nat.mul_le_mul_left 15 (Nat.mul_le_mul (Placed.cost va (by decide) h.ga.1 hv)
      (Nat.mul_le_mul (Placed.cost vb (by decide) h.gb.1 hv)
      (Nat.mul_le_mul (Placed.cost vj (by omega) h.gj.1 hv)
      (Nat.mul_le_mul (Placed.cost vi (by omega) h.gi.1 hv)
        (fifth_fee (q:=q) (m:=959) (f:=f) (by omega) v)))))
    exact (h.thresh v up).trans (d.trans_eq (by unfold jointFee; ring))
  unfold cube
  rw [Nat.ble_eq]
  by_cases live : 0 < jointFee A B J I t*960
  · exact (brief live (by omega : 3 ≤ q) (by omega : 4 ≤ f) hh).1
  have cut := hh t le_rfl
  rw [show jointFee A B J I t*960=0 by omega, zero_mul] at cut
  exact cut.trans (Nat.zero_le _)

def heightGate (A B J I : Axis) : Bool :=
  let x := A.mL*B.mL*J.mL*I.mL
  let y := A.mU*B.mU*J.mU*I.mU
  let b := A.gU*B.gU*J.gU*I.gU
  let top := 18*rounded4
  let drop := top-(9*y+b)
  let k := 15*(A.high+1)*(B.high+1)*(J.high+1)*(I.high+1)
  Nat.ble (x+1) (2*rounded4) &&
  Nat.ble (320*drop) top &&
  cube A B J I A.bottom && cube A B J I B.bottom &&
  cube A B J I J.bottom && cube A B J I I.bottom &&
  (if drop=0 then true else
    checkJoint (floorPrime x rounded4) (top/drop) 959 k A B J I)

set_option maxHeartbeats 1300000 in
lemma height_ok {r p q a b j i f : ℕ} {A B J I : Axis}
    (h : Late r p q a b j i f) (qt : 320 ≤ q)
    (va : Placed A 3 a) (vb : Placed B 5 b) (vj : Placed J r j)
    (vi : Placed I p i) : heightGate A B J I = true := by
  have hr : 3 ≤ r := (by decide : 3≤11).trans h.hr
  have hp : 3 ≤ p := (by decide : 3≤13).trans h.hp
  have hq : 3 ≤ q := by omega
  obtain ⟨a1,_,a3,a4,a5,_⟩ := va.rounded (by decide) h.ga.1
  obtain ⟨b1,_,b3,b4,b5,_⟩ := vb.rounded (by decide) h.gb.1
  obtain ⟨j1,_,j3,j4,j5,_⟩ := vj.rounded hr h.gj.1
  obtain ⟨i1,_,i3,i4,i5,_⟩ := vi.rounded hp h.gi.1
  have pp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (scale_pos (by decide : 3 ≤ 3) a) (scale_pos (by decide : 3 ≤ 5) b))
      (scale_pos hr j)) (scale_pos hp i)
  have pc : 0 < rounded4 := by decide +kernel
  obtain ⟨_,odd,lim,lt,ratio⟩ := ceiling h
  obtain ⟨_,_,_,_,lo⟩ :=
    last_data hq (h.q0.odd_of_ne_two (by omega)) h.gf.1 odd lim lt h.eq
  have cut := stack (stack (stack a1 b1) j1) i1
  have lq := floorPrime_le lt qt pp pc cut lo
  have l0 : 2 ≤ floorPrime (A.mL*B.mL*J.mL*I.mL) rounded4 :=
    (by decide : 2 ≤ 320).trans (le_max_left _ _)
  have bound := fit_common ratio (stack (stack (stack a3 b3) j3) i3)
    (stack (stack (stack a4 b4) j4) i4) hq pp
  have special := cube_ok h qt va vb vj vi
  have fm : f ≤ 959 := Nat.le_of_lt_succ (last_limit h qt)
  unfold heightGate
  dsimp only
  simp only [Bool.and_eq_true,Nat.ble_eq]
  refine ⟨⟨⟨⟨⟨⟨smaller_cut lt pc cut,(Nat.mul_le_mul_right _ qt).trans bound⟩,
    special _ (Or.inl a5)⟩,special _ (Or.inr (Or.inl b5))⟩,
    special _ (Or.inr (Or.inr (Or.inl j5)))⟩,special _ (Or.inr (Or.inr (Or.inr i5)))⟩,?_⟩
  split
  · rfl
  rename_i nz
  have qu := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero nz)).mpr bound
  have allow := allowJoint h qt va vb vj vi fm l0 lq qu
  have cert := ((allow _ (Or.inl a5)).join (allow _ (Or.inr (Or.inl b5)))).join
    ((allow _ (Or.inr (Or.inr (Or.inl j5)))).join (allow _ (Or.inr (Or.inr (Or.inr i5)))))
  have residue := h.gf.2.2
  exact withinWindow_ok (lt_of_lt_of_le (by omega : 0 < q) qu) h.gf.1 (by omega) cert

end FiveSupport.Range17

/- The projection to four coordinates on the shorter progressions. -/

namespace FiveSupport.ModFive
open FiveSupport.Range17

lemma descend4 {r p a b j i : ℕ} {A B J I : Axis}
    (gate pin exit : Axis → Axis → Axis → Axis → Bool) (pick : Axis → Axis → Axis → Axis → ℕ)
    (valid : ∀ {A B J I}, Located A 3 a → Located B 5 b → Located J r j →
      Located I p i → gate A B J I = true)
    (point : ∀ {A B J I}, Located A 3 a → Located B 5 b → Located J r j →
      Located I p i → pin A B J I = true → exit A B J I = false)
    (va : Located A 3 a) (vb : Located B 5 b) (vj : Located J r j) (vi : Located I p i)
    (depth : ℕ) (ok : scan4 gate pin exit pick depth A B J I=true) : False := by
  induction depth generalizing A B J I with
  | zero => exact Bool.false_ne_true ok
  | succ depth ih =>
    let run := scan4 gate pin exit pick depth
    change (if gate A B J I then
      if pin A B J I then exit A B J I else
        match pick A B J I with
        | 0 => run A.left B J I && run A.right B J I
        | 1 => run A B.left J I && run A B.right J I
        | 2 => run A B J.left I && run A B J.right I
        | _ => run A B J I.left && run A B J I.right
      else true)=true at ok
    rw [if_pos (valid va vb vj vi)] at ok
    split at ok
    · rename_i h
      rw [point va vb vj vi h] at ok
      contradiction
    split at ok
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases va.part with z|z
      · exact ih z vb vj vi le
      exact ih z vb vj vi ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vb.part with z|z
      · exact ih va z vj vi le
      exact ih va z vj vi ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vj.part with z|z
      · exact ih va vb z vi le
      exact ih va vb z vi ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vi.part with z|z
      · exact ih va vb vj z le
      exact ih va vb vj z ri

def Empty4 (r p : ℕ) (A B J I : Axis) : Prop :=
  ∀ {q a b j i f}, Late r p q a b j i f → 320 ≤ q →
    Located A 3 a → Located B 5 b → Located J r j → Located I p i → False

lemma joinA {r p : ℕ} {A B J I : Axis}
    (l : Empty4 r p A.left B J I) (w : Empty4 r p A.right B J I) :
    Empty4 r p A B J I := by
  intro q a b j i f h qt va vb vj vi
  rcases va.part with t|t
  · exact l h qt t vb vj vi
  exact w h qt t vb vj vi

lemma joinB {r p : ℕ} {A B J I : Axis}
    (l : Empty4 r p A B.left J I) (w : Empty4 r p A B.right J I) :
    Empty4 r p A B J I := by
  intro q a b j i f h qt va vb vj vi
  rcases vb.part with t|t
  · exact l h qt va t vj vi
  exact w h qt va t vj vi

lemma joinJ {r p : ℕ} {A B J I : Axis}
    (l : Empty4 r p A B J.left I) (w : Empty4 r p A B J.right I) :
    Empty4 r p A B J I := by
  intro q a b j i f h qt va vb vj vi
  rcases vj.part with t|t
  · exact l h qt va vb t vi
  exact w h qt va vb t vi

lemma joinI {r p : ℕ} {A B J I : Axis}
    (l : Empty4 r p A B J I.left) (w : Empty4 r p A B J I.right) :
    Empty4 r p A B J I := by
  intro q a b j i f h qt va vb vj vi
  rcases vi.part with t|t
  · exact l h qt va vb vj t
  exact w h qt va vb vj t

def gated (A B J I : Axis) := heightGate (wide A) (wide B) (wide J) (wide I)
def selected (A B J I : Axis) := pick4 (wide A) (wide B) (wide J) (wide I)
def pinned (A B J I : Axis) := pin4 (wide A) (wide B) (wide J) (wide I)
def leaves (A B J I : Axis) := final4 (wide A) (wide B) (wide J) (wide I)

def checkedBox (r p al au bl bu jl ju il iu : ℕ) : Bool :=
  scan4 gated pinned leaves selected 90 ⟨3,al,au⟩ ⟨5,bl,bu⟩ ⟨r,jl,ju⟩ ⟨p,il,iu⟩

lemma proofBox {r p al au bl bu jl ju il iu : ℕ}
    (ok : checkedBox r p al au bl bu jl ju il iu=true) :
    Empty4 r p ⟨3,al,au⟩ ⟨5,bl,bu⟩ ⟨r,jl,ju⟩ ⟨p,il,iu⟩ := by
  intro q a b j i f h qt va vb vj vi
  exact descend4 gated pinned leaves selected
    (fun w x y z => height_ok h qt w.place x.place y.place z.place)
    (fun w x y z => fail_final h qt w.place x.place y.place z.place) va vb vj vi 90 ok

lemma complete {r p q a b j i f : ℕ} (h : Situation r p q a b j i f)
    (u : 17 ≤ r) (v : 320 ≤ q)
    (w : Empty4 r p ⟨3,0,1220⟩ ⟨5,0,552⟩ ⟨r,0,320⟩ ⟨p,0,320⟩) : False := by
  obtain ⟨pa,pb,pj,pi,_⟩ := necessary h
  have b := late_of h u
  obtain ⟨va,vb,vj,vi⟩ := full_axes b
  exact w b v (start va pa) (start vb pb) (start vj pj) (start vi pi)

end FiveSupport.ModFive

namespace FiveSupport
open ModFive

set_option maxRecDepth 9000 in
lemma setup29 {p q a b j i f : ℕ} (rp : 29 < p) (pq : p < q) (pp : p.Prime) (qp : q.Prime)
    (ab : Abundant 29 p q) (al : 4 ≤ a) (a4 : 4 ∣ a)
    (bl : 8 ≤ b) (b4 : 4 ∣ b) (br : b%12=0 ∨ b%12=8)
    (jl : 8 ≤ j) (j4 : 4 ∣ j) (jr : j%12=0 ∨ j%12=8 ∧ 29%9≠7)
    (il : 8 ≤ i) (i4 : 4 ∣ i) (ir : i%12=0 ∨ i%12=8 ∧ p%9≠7)
    (fl : 8 ≤ f) (f4 : 4 ∣ f) (fr : f%12=0 ∨ f%12=8 ∧ q%9≠7)
    (mod8 : ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1)
    (size : argument 29 p q a b j i f < 2^6940)
    (early : q ≤ 317 → argument 29 p q a b j i f < 2^2612)
    (bound : Threshold 29 p q a b j i f)
    (res : phase 3 a*phase 5 b*phase 29 j*phase p i*phase q f + 1 = 0)
    (eq : Equation 29 p q a b j i f) :
    Situation 29 p q a b j i f := by
  refine ⟨by decide,by omega,by omega,rp,pq,by decide,pp,qp,ab,by omega,a4,
    ⟨bl,b4,Or.inr ?_⟩,⟨jl,j4,Or.inr jr⟩,⟨il,i4,Or.inr ir⟩,⟨fl,f4,Or.inr fr⟩,mod8,
    size.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 6940 ≤ 7680)),?_,?_,bound,eq⟩
  · rcases br with z|z
    · exact Or.inl z
    exact Or.inr ⟨z,by decide⟩
  · intro l
    have le : q ≤ 317 := by
      by_contra! h
      have g := gap (a:=318) (b:=320) qp h (by decide)
      omega
    exact (early le).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 2612 ≤ 2800))
  exact eq_neg_of_add_eq_zero_left res

theorem exclude29
    (small : ∀ {p q a b j i f}, Situation 29 p q a b j i f → p ≤ 59 → q<320 → False)
    (large : ∀ {p q a b j i f}, Situation 29 p q a b j i f → 320 ≤ q → False) :
    OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro p a b j i f r lp M G S A B Z T q _ rp pq pp qp ab al a4 bl b4 br jl j4 jr
    il i4 ir fl f4 fr mod8 size _ early _ _ bound slope' phase' res eq
  have h := setup29 (p:=p) (q:=q) (a:=a) (b:=b) (j:=j) (i:=i) (f:=f)
    rp pq pp qp ab al a4 bl b4 br jl j4 jr il i4 ir fl f4 fr mod8 size early bound res eq
  rcases lt_or_ge q 320 with l|l
  · exact small h lp l
  exact large h l

end FiveSupport

namespace FiveSupport.ModFive

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_37 : tightAll 29 31 37 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_41 : tightAll 29 31 41 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_43 : tightAll 29 31 43 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_47 : tightAll 29 31 47 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_53 : tightAll 29 31 53 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_59 : tightAll 29 31 59 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_61 : tightAll 29 31 61 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_67 : tightAll 29 31 67 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_71 : tightAll 29 31 71 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_73 : tightAll 29 31 73 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_79 : tightAll 29 31 79 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_83 : tightAll 29 31 83 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_89 : tightAll 29 31 89 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_97 : tightAll 29 31 97 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_101 : tightAll 29 31 101 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_103 : tightAll 29 31 103 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_107 : tightAll 29 31 107 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_109 : tightAll 29 31 109 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_113 : tightAll 29 31 113 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_127 : tightAll 29 31 127 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_131 : tightAll 29 31 131 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_137 : tightAll 29 31 137 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_139 : tightAll 29 31 139 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_149 : tightAll 29 31 149 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_151 : tightAll 29 31 151 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_157 : tightAll 29 31 157 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_163 : tightAll 29 31 163 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_167 : tightAll 29 31 167 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_173 : tightAll 29 31 173 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_179 : tightAll 29 31 179 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_181 : tightAll 29 31 181 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_191 : tightAll 29 31 191 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_193 : tightAll 29 31 193 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_197 : tightAll 29 31 197 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_199 : tightAll 29 31 199 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_211 : tightAll 29 31 211 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_223 : tightAll 29 31 223 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_227 : tightAll 29 31 227 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_229 : tightAll 29 31 229 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_233 : tightAll 29 31 233 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_239 : tightAll 29 31 239 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_241 : tightAll 29 31 241 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_251 : tightAll 29 31 251 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_257 : tightAll 29 31 257 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_263 : tightAll 29 31 263 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_269 : tightAll 29 31 269 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_271 : tightAll 29 31 271 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_277 : tightAll 29 31 277 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_281 : tightAll 29 31 281 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_283 : tightAll 29 31 283 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_293 : tightAll 29 31 293 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_307 : tightAll 29 31 307 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_311 : tightAll 29 31 311 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_313 : tightAll 29 31 313 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_31_317 : tightAll 29 31 317 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_41 : tightAll 29 37 41 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_43 : tightAll 29 37 43 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_47 : tightAll 29 37 47 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_53 : tightAll 29 37 53 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_59 : tightAll 29 37 59 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_61 : tightAll 29 37 61 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_67 : tightAll 29 37 67 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_71 : tightAll 29 37 71 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_73 : tightAll 29 37 73 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_79 : tightAll 29 37 79 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_83 : tightAll 29 37 83 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_89 : tightAll 29 37 89 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_97 : tightAll 29 37 97 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_101 : tightAll 29 37 101 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_103 : tightAll 29 37 103 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_107 : tightAll 29 37 107 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_109 : tightAll 29 37 109 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_113 : tightAll 29 37 113 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_127 : tightAll 29 37 127 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_131 : tightAll 29 37 131 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_137 : tightAll 29 37 137 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_139 : tightAll 29 37 139 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_149 : tightAll 29 37 149 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_151 : tightAll 29 37 151 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_157 : tightAll 29 37 157 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_163 : tightAll 29 37 163 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_167 : tightAll 29 37 167 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_173 : tightAll 29 37 173 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_179 : tightAll 29 37 179 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_181 : tightAll 29 37 181 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_191 : tightAll 29 37 191 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_193 : tightAll 29 37 193 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_197 : tightAll 29 37 197 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_199 : tightAll 29 37 199 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_211 : tightAll 29 37 211 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_223 : tightAll 29 37 223 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_227 : tightAll 29 37 227 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_229 : tightAll 29 37 229 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_233 : tightAll 29 37 233 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_239 : tightAll 29 37 239 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_241 : tightAll 29 37 241 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_251 : tightAll 29 37 251 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_257 : tightAll 29 37 257 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_263 : tightAll 29 37 263 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_269 : tightAll 29 37 269 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_271 : tightAll 29 37 271 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_277 : tightAll 29 37 277 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_281 : tightAll 29 37 281 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_283 : tightAll 29 37 283 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_293 : tightAll 29 37 293 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_307 : tightAll 29 37 307 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_311 : tightAll 29 37 311 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_313 : tightAll 29 37 313 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_37_317 : tightAll 29 37 317 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_43 : tightAll 29 41 43 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_47 : tightAll 29 41 47 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_53 : tightAll 29 41 53 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_59 : tightAll 29 41 59 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_61 : tightAll 29 41 61 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_67 : tightAll 29 41 67 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_71 : tightAll 29 41 71 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_73 : tightAll 29 41 73 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_79 : tightAll 29 41 79 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_83 : tightAll 29 41 83 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_89 : tightAll 29 41 89 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_97 : tightAll 29 41 97 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_101 : tightAll 29 41 101 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_103 : tightAll 29 41 103 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_107 : tightAll 29 41 107 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_109 : tightAll 29 41 109 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_113 : tightAll 29 41 113 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_127 : tightAll 29 41 127 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_131 : tightAll 29 41 131 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_137 : tightAll 29 41 137 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_139 : tightAll 29 41 139 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_149 : tightAll 29 41 149 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_151 : tightAll 29 41 151 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_157 : tightAll 29 41 157 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_163 : tightAll 29 41 163 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_167 : tightAll 29 41 167 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_173 : tightAll 29 41 173 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_179 : tightAll 29 41 179 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_181 : tightAll 29 41 181 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_191 : tightAll 29 41 191 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_193 : tightAll 29 41 193 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_197 : tightAll 29 41 197 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_41_199 : tightAll 29 41 199 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_47 : tightAll 29 43 47 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_53 : tightAll 29 43 53 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_59 : tightAll 29 43 59 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_61 : tightAll 29 43 61 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_67 : tightAll 29 43 67 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_71 : tightAll 29 43 71 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_73 : tightAll 29 43 73 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_79 : tightAll 29 43 79 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_83 : tightAll 29 43 83 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_89 : tightAll 29 43 89 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_97 : tightAll 29 43 97 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_101 : tightAll 29 43 101 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_103 : tightAll 29 43 103 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_107 : tightAll 29 43 107 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_109 : tightAll 29 43 109 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_113 : tightAll 29 43 113 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_127 : tightAll 29 43 127 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_131 : tightAll 29 43 131 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_137 : tightAll 29 43 137 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_139 : tightAll 29 43 139 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_149 : tightAll 29 43 149 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_151 : tightAll 29 43 151 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_157 : tightAll 29 43 157 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_163 : tightAll 29 43 163 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_43_167 : tightAll 29 43 167 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_53 : tightAll 29 47 53 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_59 : tightAll 29 47 59 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_61 : tightAll 29 47 61 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_67 : tightAll 29 47 67 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_71 : tightAll 29 47 71 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_73 : tightAll 29 47 73 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_79 : tightAll 29 47 79 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_83 : tightAll 29 47 83 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_89 : tightAll 29 47 89 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_97 : tightAll 29 47 97 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_101 : tightAll 29 47 101 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_103 : tightAll 29 47 103 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_107 : tightAll 29 47 107 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_109 : tightAll 29 47 109 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_47_113 : tightAll 29 47 113 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_53_59 : tightAll 29 53 59 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_53_61 : tightAll 29 53 61 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_53_67 : tightAll 29 53 67 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_53_71 : tightAll 29 53 71 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_53_73 : tightAll 29 53 73 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_53_79 : tightAll 29 53 79 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_53_83 : tightAll 29 53 83 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_53_89 : tightAll 29 53 89 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_59_61 : tightAll 29 59 61 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_59_67 : tightAll 29 59 67 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_59_71 : tightAll 29 59 71 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_59_73 : tightAll 29 59 73 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma ok29_59_79 : tightAll 29 59 79 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma good29_31 {q : ℕ} (h : Abundant 29 31 q)
    (gt : 31<q) (pr : q.Prime) (lt : q<320) :
    tightAll 29 31 q=true := by
  have t : ∀ i : Fin 320, 31 < i.val → i.val.Prime → i.val ∈ [37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by decide +kernel
  have g : q ∈ [37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok29_31_37
  · exact ok29_31_41
  · exact ok29_31_43
  · exact ok29_31_47
  · exact ok29_31_53
  · exact ok29_31_59
  · exact ok29_31_61
  · exact ok29_31_67
  · exact ok29_31_71
  · exact ok29_31_73
  · exact ok29_31_79
  · exact ok29_31_83
  · exact ok29_31_89
  · exact ok29_31_97
  · exact ok29_31_101
  · exact ok29_31_103
  · exact ok29_31_107
  · exact ok29_31_109
  · exact ok29_31_113
  · exact ok29_31_127
  · exact ok29_31_131
  · exact ok29_31_137
  · exact ok29_31_139
  · exact ok29_31_149
  · exact ok29_31_151
  · exact ok29_31_157
  · exact ok29_31_163
  · exact ok29_31_167
  · exact ok29_31_173
  · exact ok29_31_179
  · exact ok29_31_181
  · exact ok29_31_191
  · exact ok29_31_193
  · exact ok29_31_197
  · exact ok29_31_199
  · exact ok29_31_211
  · exact ok29_31_223
  · exact ok29_31_227
  · exact ok29_31_229
  · exact ok29_31_233
  · exact ok29_31_239
  · exact ok29_31_241
  · exact ok29_31_251
  · exact ok29_31_257
  · exact ok29_31_263
  · exact ok29_31_269
  · exact ok29_31_271
  · exact ok29_31_277
  · exact ok29_31_281
  · exact ok29_31_283
  · exact ok29_31_293
  · exact ok29_31_307
  · exact ok29_31_311
  · exact ok29_31_313
  · exact ok29_31_317

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma good29_37 {q : ℕ} (h : Abundant 29 37 q)
    (gt : 37<q) (pr : q.Prime) (lt : q<320) :
    tightAll 29 37 q=true := by
  have t : ∀ i : Fin 320, 37 < i.val → i.val.Prime → i.val ∈ [41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by decide +kernel
  have g : q ∈ [41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok29_37_41
  · exact ok29_37_43
  · exact ok29_37_47
  · exact ok29_37_53
  · exact ok29_37_59
  · exact ok29_37_61
  · exact ok29_37_67
  · exact ok29_37_71
  · exact ok29_37_73
  · exact ok29_37_79
  · exact ok29_37_83
  · exact ok29_37_89
  · exact ok29_37_97
  · exact ok29_37_101
  · exact ok29_37_103
  · exact ok29_37_107
  · exact ok29_37_109
  · exact ok29_37_113
  · exact ok29_37_127
  · exact ok29_37_131
  · exact ok29_37_137
  · exact ok29_37_139
  · exact ok29_37_149
  · exact ok29_37_151
  · exact ok29_37_157
  · exact ok29_37_163
  · exact ok29_37_167
  · exact ok29_37_173
  · exact ok29_37_179
  · exact ok29_37_181
  · exact ok29_37_191
  · exact ok29_37_193
  · exact ok29_37_197
  · exact ok29_37_199
  · exact ok29_37_211
  · exact ok29_37_223
  · exact ok29_37_227
  · exact ok29_37_229
  · exact ok29_37_233
  · exact ok29_37_239
  · exact ok29_37_241
  · exact ok29_37_251
  · exact ok29_37_257
  · exact ok29_37_263
  · exact ok29_37_269
  · exact ok29_37_271
  · exact ok29_37_277
  · exact ok29_37_281
  · exact ok29_37_283
  · exact ok29_37_293
  · exact ok29_37_307
  · exact ok29_37_311
  · exact ok29_37_313
  · exact ok29_37_317

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma good29_41 {q : ℕ} (h : Abundant 29 41 q)
    (gt : 41<q) (pr : q.Prime) (lt : q<320) :
    tightAll 29 41 q=true := by
  have bound : q < 211 := by
    by_contra! hq
    exact (by unfold Abundant; decide +kernel : ¬Abundant 29 41 211)
      (abundance_lower h (by decide) (by decide) (by decide) le_rfl le_rfl hq)
  have t : ∀ i : Fin 211, 41 < i.val → i.val.Prime → i.val ∈ [43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199] := by decide +kernel
  have g : q ∈ [43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199] := t ⟨q,bound⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok29_41_43
  · exact ok29_41_47
  · exact ok29_41_53
  · exact ok29_41_59
  · exact ok29_41_61
  · exact ok29_41_67
  · exact ok29_41_71
  · exact ok29_41_73
  · exact ok29_41_79
  · exact ok29_41_83
  · exact ok29_41_89
  · exact ok29_41_97
  · exact ok29_41_101
  · exact ok29_41_103
  · exact ok29_41_107
  · exact ok29_41_109
  · exact ok29_41_113
  · exact ok29_41_127
  · exact ok29_41_131
  · exact ok29_41_137
  · exact ok29_41_139
  · exact ok29_41_149
  · exact ok29_41_151
  · exact ok29_41_157
  · exact ok29_41_163
  · exact ok29_41_167
  · exact ok29_41_173
  · exact ok29_41_179
  · exact ok29_41_181
  · exact ok29_41_191
  · exact ok29_41_193
  · exact ok29_41_197
  · exact ok29_41_199

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma good29_43 {q : ℕ} (h : Abundant 29 43 q)
    (gt : 43<q) (pr : q.Prime) (lt : q<320) :
    tightAll 29 43 q=true := by
  have bound : q < 170 := by
    by_contra! hq
    exact (by unfold Abundant; decide +kernel : ¬Abundant 29 43 170)
      (abundance_lower h (by decide) (by decide) (by decide) le_rfl le_rfl hq)
  have t : ∀ i : Fin 170, 43 < i.val → i.val.Prime → i.val ∈ [47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167] := by decide +kernel
  have g : q ∈ [47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167] := t ⟨q,bound⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok29_43_47
  · exact ok29_43_53
  · exact ok29_43_59
  · exact ok29_43_61
  · exact ok29_43_67
  · exact ok29_43_71
  · exact ok29_43_73
  · exact ok29_43_79
  · exact ok29_43_83
  · exact ok29_43_89
  · exact ok29_43_97
  · exact ok29_43_101
  · exact ok29_43_103
  · exact ok29_43_107
  · exact ok29_43_109
  · exact ok29_43_113
  · exact ok29_43_127
  · exact ok29_43_131
  · exact ok29_43_137
  · exact ok29_43_139
  · exact ok29_43_149
  · exact ok29_43_151
  · exact ok29_43_157
  · exact ok29_43_163
  · exact ok29_43_167

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma good29_47 {q : ℕ} (h : Abundant 29 47 q)
    (gt : 47<q) (pr : q.Prime) (lt : q<320) :
    tightAll 29 47 q=true := by
  have bound : q < 127 := by
    by_contra! hq
    exact (by unfold Abundant; decide +kernel : ¬Abundant 29 47 127)
      (abundance_lower h (by decide) (by decide) (by decide) le_rfl le_rfl hq)
  have t : ∀ i : Fin 127, 47 < i.val → i.val.Prime → i.val ∈ [53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] := by decide +kernel
  have g : q ∈ [53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] := t ⟨q,bound⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok29_47_53
  · exact ok29_47_59
  · exact ok29_47_61
  · exact ok29_47_67
  · exact ok29_47_71
  · exact ok29_47_73
  · exact ok29_47_79
  · exact ok29_47_83
  · exact ok29_47_89
  · exact ok29_47_97
  · exact ok29_47_101
  · exact ok29_47_103
  · exact ok29_47_107
  · exact ok29_47_109
  · exact ok29_47_113

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma good29_53 {q : ℕ} (h : Abundant 29 53 q)
    (gt : 53<q) (pr : q.Prime) (lt : q<320) :
    tightAll 29 53 q=true := by
  have bound : q < 97 := by
    by_contra! hq
    exact (by unfold Abundant; decide +kernel : ¬Abundant 29 53 97)
      (abundance_lower h (by decide) (by decide) (by decide) le_rfl le_rfl hq)
  have t : ∀ i : Fin 97, 53 < i.val → i.val.Prime → i.val ∈ [59,61,67,71,73,79,83,89] := by decide +kernel
  have g : q ∈ [59,61,67,71,73,79,83,89] := t ⟨q,bound⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok29_53_59
  · exact ok29_53_61
  · exact ok29_53_67
  · exact ok29_53_71
  · exact ok29_53_73
  · exact ok29_53_79
  · exact ok29_53_83
  · exact ok29_53_89

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma good29_59 {q : ℕ} (h : Abundant 29 59 q)
    (gt : 59<q) (pr : q.Prime) (lt : q<320) :
    tightAll 29 59 q=true := by
  have bound : q < 82 := by
    by_contra! hq
    exact (by unfold Abundant; decide +kernel : ¬Abundant 29 59 82)
      (abundance_lower h (by decide) (by decide) (by decide) le_rfl le_rfl hq)
  have t : ∀ i : Fin 82, 59 < i.val → i.val.Prime → i.val ∈ [61,67,71,73,79] := by decide +kernel
  have g : q ∈ [61,67,71,73,79] := t ⟨q,bound⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl
  · exact ok29_59_61
  · exact ok29_59_67
  · exact ok29_59_71
  · exact ok29_59_73
  · exact ok29_59_79

lemma small29 {p q a b j i f : ℕ} (h : Situation 29 p q a b j i f)
    (v : p ≤ 59) (u : q<320) : False := by
  have t : ∀ i : Fin 60, 29 < i.val → i.val.Prime → i.val ∈ [31,37,41,43,47,53,59] := by decide +kernel
  have g : p ∈ [31,37,41,43,47,53,59] := t ⟨p,by omega⟩ h.rp h.p0
  apply sweepGood h (by decide) u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good29_31 h.ab h.pq h.q0 u
  · exact good29_37 h.ab h.pq h.q0 u
  · exact good29_41 h.ab h.pq h.q0 u
  · exact good29_43 h.ab h.pq h.q0 u
  · exact good29_47 h.ab h.pq h.q0 u
  · exact good29_53 h.ab h.pq h.q0 u
  · exact good29_59 h.ab h.pq h.q0 u

end FiveSupport.ModFive

namespace FiveSupport.ModFive

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_2 : checkedBox 29 31 0 0 0 552 0 320 0 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_4 : checkedBox 29 31 1 2 0 552 0 320 0 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_6 : checkedBox 29 31 3 1220 0 0 0 320 0 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_8 : checkedBox 29 31 3 6 1 552 0 320 0 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_10 : checkedBox 29 31 7 1220 1 2 0 320 0 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_12 : checkedBox 29 31 7 14 3 552 0 320 0 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_14 : checkedBox 29 31 15 1220 3 6 0 320 0 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_16 : checkedBox 29 31 15 30 7 552 0 320 0 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_19 : checkedBox 29 31 31 61 7 14 0 320 0 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_21 : checkedBox 29 31 62 1220 7 14 0 0 0 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_23 : checkedBox 29 31 62 1220 7 14 1 320 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_25 : checkedBox 29 31 62 1220 7 9 1 320 1 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_27 : checkedBox 29 31 62 1220 10 14 1 2 1 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_29 : checkedBox 29 31 62 1220 10 14 3 320 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_31 : checkedBox 29 31 62 118 10 14 3 320 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_33 : checkedBox 29 31 119 1220 10 14 3 6 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_35 : checkedBox 29 31 119 1220 10 14 7 320 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_37 : checkedBox 29 31 119 1220 10 11 7 320 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_39 : checkedBox 29 31 119 217 12 14 7 320 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_41 : checkedBox 29 31 218 1220 12 14 7 14 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_43 : checkedBox 29 31 218 1220 12 14 15 320 7 14 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_45 : checkedBox 29 31 218 1220 12 12 15 320 15 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_48 : checkedBox 29 31 218 370 13 14 15 29 15 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_49 : checkedBox 29 31 218 370 13 14 30 320 15 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_50 : checkedBox 29 31 371 1220 13 14 15 320 15 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_53 : checkedBox 29 31 31 61 15 552 0 0 0 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_55 : checkedBox 29 31 31 61 15 552 1 320 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_58 : checkedBox 29 31 31 61 15 30 1 2 1 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_61 : checkedBox 29 31 31 41 15 30 3 320 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_62 : checkedBox 29 31 42 61 15 30 3 320 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_63 : checkedBox 29 31 31 61 15 30 3 320 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_66 : checkedBox 29 31 31 61 31 552 1 2 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_68 : checkedBox 29 31 31 41 31 552 1 2 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_69 : checkedBox 29 31 42 61 31 552 1 2 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_72 : checkedBox 29 31 31 41 31 552 3 320 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_74 : checkedBox 29 31 42 61 31 59 3 320 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_75 : checkedBox 29 31 42 61 60 552 3 320 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_77 : checkedBox 29 31 31 41 31 552 3 320 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_79 : checkedBox 29 31 42 61 31 59 3 320 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_82 : checkedBox 29 31 42 61 60 552 3 6 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_84 : checkedBox 29 31 42 49 60 552 3 6 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_86 : checkedBox 29 31 50 61 60 108 3 6 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_87 : checkedBox 29 31 50 61 109 552 3 6 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_90 : checkedBox 29 31 42 49 60 552 7 320 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_92 : checkedBox 29 31 50 61 60 108 7 320 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_93 : checkedBox 29 31 50 61 109 552 7 320 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_94 : checkedBox 29 31 42 61 60 552 7 320 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_96 : checkedBox 29 31 62 1220 15 552 0 0 0 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_98 : checkedBox 29 31 62 1220 15 552 1 320 0 0 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_102 : checkedBox 29 31 62 1220 15 30 1 2 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_105 : checkedBox 29 31 62 118 15 20 1 2 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_106 : checkedBox 29 31 62 118 21 30 1 2 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_107 : checkedBox 29 31 119 1220 15 30 1 2 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_111 : checkedBox 29 31 62 118 15 20 3 320 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_112 : checkedBox 29 31 62 118 21 30 3 320 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_113 : checkedBox 29 31 119 1220 15 30 3 320 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_115 : checkedBox 29 31 62 118 15 30 3 320 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_117 : checkedBox 29 31 119 1220 15 20 3 320 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_120 : checkedBox 29 31 119 1220 21 30 3 6 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_122 : checkedBox 29 31 119 217 21 30 3 6 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_123 : checkedBox 29 31 218 1220 21 30 3 6 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_126 : checkedBox 29 31 119 217 21 30 7 320 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_127 : checkedBox 29 31 218 1220 21 30 7 320 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_128 : checkedBox 29 31 119 1220 21 30 7 320 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_131 : checkedBox 29 31 62 1220 31 552 1 2 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_134 : checkedBox 29 31 62 118 31 59 1 2 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_136 : checkedBox 29 31 62 118 60 552 1 2 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_137 : checkedBox 29 31 62 118 60 552 1 2 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_140 : checkedBox 29 31 119 1220 31 59 1 2 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_142 : checkedBox 29 31 119 217 31 59 1 2 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_143 : checkedBox 29 31 218 1220 31 59 1 2 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_144 : checkedBox 29 31 119 1220 60 552 1 2 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_148 : checkedBox 29 31 62 118 31 59 3 320 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_150 : checkedBox 29 31 62 118 60 552 3 6 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_151 : checkedBox 29 31 62 118 60 552 7 320 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_154 : checkedBox 29 31 119 1220 31 59 3 6 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_156 : checkedBox 29 31 119 217 31 59 7 320 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_157 : checkedBox 29 31 218 1220 31 59 7 320 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_158 : checkedBox 29 31 119 1220 60 552 3 320 1 2 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_163 : checkedBox 29 31 62 118 31 59 3 6 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_165 : checkedBox 29 31 62 81 31 59 3 6 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_166 : checkedBox 29 31 82 118 31 59 3 6 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_169 : checkedBox 29 31 62 81 31 59 7 320 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_170 : checkedBox 29 31 82 118 31 59 7 320 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_171 : checkedBox 29 31 62 118 31 59 7 320 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_174 : checkedBox 29 31 62 118 60 552 3 6 3 6 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_175 : checkedBox 29 31 62 118 60 552 3 6 7 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_176 : checkedBox 29 31 62 118 60 552 7 320 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot31_177 : checkedBox 29 31 119 1220 31 552 3 320 3 320 = true := by decide +kernel

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 10000 in
lemma slot37_1 : checkedBox 29 37 0 1220 0 552 0 320 0 320 = true := by decide +kernel

lemma slot31_47 : Empty4 29 31 ⟨3,218,370⟩ ⟨5,13,14⟩ ⟨29,15,320⟩ ⟨31,15,320⟩ :=
  joinJ (proofBox slot31_48) (proofBox slot31_49)

lemma slot31_46 : Empty4 29 31 ⟨3,218,1220⟩ ⟨5,13,14⟩ ⟨29,15,320⟩ ⟨31,15,320⟩ :=
  joinA slot31_47 (proofBox slot31_50)

lemma slot31_44 : Empty4 29 31 ⟨3,218,1220⟩ ⟨5,12,14⟩ ⟨29,15,320⟩ ⟨31,15,320⟩ :=
  joinB (proofBox slot31_45) slot31_46

lemma slot31_42 : Empty4 29 31 ⟨3,218,1220⟩ ⟨5,12,14⟩ ⟨29,15,320⟩ ⟨31,7,320⟩ :=
  joinI (proofBox slot31_43) slot31_44

lemma slot31_40 : Empty4 29 31 ⟨3,218,1220⟩ ⟨5,12,14⟩ ⟨29,7,320⟩ ⟨31,7,320⟩ :=
  joinJ (proofBox slot31_41) slot31_42

lemma slot31_38 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,12,14⟩ ⟨29,7,320⟩ ⟨31,7,320⟩ :=
  joinA (proofBox slot31_39) slot31_40

lemma slot31_36 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,10,14⟩ ⟨29,7,320⟩ ⟨31,7,320⟩ :=
  joinB (proofBox slot31_37) slot31_38

lemma slot31_34 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,10,14⟩ ⟨29,7,320⟩ ⟨31,3,320⟩ :=
  joinI (proofBox slot31_35) slot31_36

lemma slot31_32 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,10,14⟩ ⟨29,3,320⟩ ⟨31,3,320⟩ :=
  joinJ (proofBox slot31_33) slot31_34

lemma slot31_30 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,10,14⟩ ⟨29,3,320⟩ ⟨31,3,320⟩ :=
  joinA (proofBox slot31_31) slot31_32

lemma slot31_28 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,10,14⟩ ⟨29,3,320⟩ ⟨31,1,320⟩ :=
  joinI (proofBox slot31_29) slot31_30

lemma slot31_26 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,10,14⟩ ⟨29,1,320⟩ ⟨31,1,320⟩ :=
  joinJ (proofBox slot31_27) slot31_28

lemma slot31_24 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,7,14⟩ ⟨29,1,320⟩ ⟨31,1,320⟩ :=
  joinB (proofBox slot31_25) slot31_26

lemma slot31_22 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,7,14⟩ ⟨29,1,320⟩ ⟨31,0,320⟩ :=
  joinI (proofBox slot31_23) slot31_24

lemma slot31_20 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,7,14⟩ ⟨29,0,320⟩ ⟨31,0,320⟩ :=
  joinJ (proofBox slot31_21) slot31_22

lemma slot31_18 : Empty4 29 31 ⟨3,31,1220⟩ ⟨5,7,14⟩ ⟨29,0,320⟩ ⟨31,0,320⟩ :=
  joinA (proofBox slot31_19) slot31_20

lemma slot31_60 : Empty4 29 31 ⟨3,31,61⟩ ⟨5,15,30⟩ ⟨29,3,320⟩ ⟨31,1,2⟩ :=
  joinA (proofBox slot31_61) (proofBox slot31_62)

lemma slot31_59 : Empty4 29 31 ⟨3,31,61⟩ ⟨5,15,30⟩ ⟨29,3,320⟩ ⟨31,1,320⟩ :=
  joinI slot31_60 (proofBox slot31_63)

lemma slot31_57 : Empty4 29 31 ⟨3,31,61⟩ ⟨5,15,30⟩ ⟨29,1,320⟩ ⟨31,1,320⟩ :=
  joinJ (proofBox slot31_58) slot31_59

lemma slot31_67 : Empty4 29 31 ⟨3,31,61⟩ ⟨5,31,552⟩ ⟨29,1,2⟩ ⟨31,3,320⟩ :=
  joinA (proofBox slot31_68) (proofBox slot31_69)

lemma slot31_65 : Empty4 29 31 ⟨3,31,61⟩ ⟨5,31,552⟩ ⟨29,1,2⟩ ⟨31,1,320⟩ :=
  joinI (proofBox slot31_66) slot31_67

lemma slot31_73 : Empty4 29 31 ⟨3,42,61⟩ ⟨5,31,552⟩ ⟨29,3,320⟩ ⟨31,1,2⟩ :=
  joinB (proofBox slot31_74) (proofBox slot31_75)

lemma slot31_71 : Empty4 29 31 ⟨3,31,61⟩ ⟨5,31,552⟩ ⟨29,3,320⟩ ⟨31,1,2⟩ :=
  joinA (proofBox slot31_72) slot31_73

lemma slot31_85 : Empty4 29 31 ⟨3,50,61⟩ ⟨5,60,552⟩ ⟨29,3,6⟩ ⟨31,7,320⟩ :=
  joinB (proofBox slot31_86) (proofBox slot31_87)

lemma slot31_83 : Empty4 29 31 ⟨3,42,61⟩ ⟨5,60,552⟩ ⟨29,3,6⟩ ⟨31,7,320⟩ :=
  joinA (proofBox slot31_84) slot31_85

lemma slot31_81 : Empty4 29 31 ⟨3,42,61⟩ ⟨5,60,552⟩ ⟨29,3,6⟩ ⟨31,3,320⟩ :=
  joinI (proofBox slot31_82) slot31_83

lemma slot31_91 : Empty4 29 31 ⟨3,50,61⟩ ⟨5,60,552⟩ ⟨29,7,320⟩ ⟨31,3,6⟩ :=
  joinB (proofBox slot31_92) (proofBox slot31_93)

lemma slot31_89 : Empty4 29 31 ⟨3,42,61⟩ ⟨5,60,552⟩ ⟨29,7,320⟩ ⟨31,3,6⟩ :=
  joinA (proofBox slot31_90) slot31_91

lemma slot31_88 : Empty4 29 31 ⟨3,42,61⟩ ⟨5,60,552⟩ ⟨29,7,320⟩ ⟨31,3,320⟩ :=
  joinI slot31_89 (proofBox slot31_94)

lemma slot31_80 : Empty4 29 31 ⟨3,42,61⟩ ⟨5,60,552⟩ ⟨29,3,320⟩ ⟨31,3,320⟩ :=
  joinJ slot31_81 slot31_88

lemma slot31_78 : Empty4 29 31 ⟨3,42,61⟩ ⟨5,31,552⟩ ⟨29,3,320⟩ ⟨31,3,320⟩ :=
  joinB (proofBox slot31_79) slot31_80

lemma slot31_76 : Empty4 29 31 ⟨3,31,61⟩ ⟨5,31,552⟩ ⟨29,3,320⟩ ⟨31,3,320⟩ :=
  joinA (proofBox slot31_77) slot31_78

lemma slot31_70 : Empty4 29 31 ⟨3,31,61⟩ ⟨5,31,552⟩ ⟨29,3,320⟩ ⟨31,1,320⟩ :=
  joinI slot31_71 slot31_76

lemma slot31_64 : Empty4 29 31 ⟨3,31,61⟩ ⟨5,31,552⟩ ⟨29,1,320⟩ ⟨31,1,320⟩ :=
  joinJ slot31_65 slot31_70

lemma slot31_56 : Empty4 29 31 ⟨3,31,61⟩ ⟨5,15,552⟩ ⟨29,1,320⟩ ⟨31,1,320⟩ :=
  joinB slot31_57 slot31_64

lemma slot31_54 : Empty4 29 31 ⟨3,31,61⟩ ⟨5,15,552⟩ ⟨29,1,320⟩ ⟨31,0,320⟩ :=
  joinI (proofBox slot31_55) slot31_56

lemma slot31_52 : Empty4 29 31 ⟨3,31,61⟩ ⟨5,15,552⟩ ⟨29,0,320⟩ ⟨31,0,320⟩ :=
  joinJ (proofBox slot31_53) slot31_54

lemma slot31_104 : Empty4 29 31 ⟨3,62,118⟩ ⟨5,15,30⟩ ⟨29,1,2⟩ ⟨31,3,320⟩ :=
  joinB (proofBox slot31_105) (proofBox slot31_106)

lemma slot31_103 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,15,30⟩ ⟨29,1,2⟩ ⟨31,3,320⟩ :=
  joinA slot31_104 (proofBox slot31_107)

lemma slot31_101 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,15,30⟩ ⟨29,1,2⟩ ⟨31,1,320⟩ :=
  joinI (proofBox slot31_102) slot31_103

lemma slot31_110 : Empty4 29 31 ⟨3,62,118⟩ ⟨5,15,30⟩ ⟨29,3,320⟩ ⟨31,1,2⟩ :=
  joinB (proofBox slot31_111) (proofBox slot31_112)

lemma slot31_109 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,15,30⟩ ⟨29,3,320⟩ ⟨31,1,2⟩ :=
  joinA slot31_110 (proofBox slot31_113)

lemma slot31_121 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,21,30⟩ ⟨29,3,6⟩ ⟨31,7,320⟩ :=
  joinA (proofBox slot31_122) (proofBox slot31_123)

lemma slot31_119 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,21,30⟩ ⟨29,3,6⟩ ⟨31,3,320⟩ :=
  joinI (proofBox slot31_120) slot31_121

lemma slot31_125 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,21,30⟩ ⟨29,7,320⟩ ⟨31,3,6⟩ :=
  joinA (proofBox slot31_126) (proofBox slot31_127)

lemma slot31_124 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,21,30⟩ ⟨29,7,320⟩ ⟨31,3,320⟩ :=
  joinI slot31_125 (proofBox slot31_128)

lemma slot31_118 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,21,30⟩ ⟨29,3,320⟩ ⟨31,3,320⟩ :=
  joinJ slot31_119 slot31_124

lemma slot31_116 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,15,30⟩ ⟨29,3,320⟩ ⟨31,3,320⟩ :=
  joinB (proofBox slot31_117) slot31_118

lemma slot31_114 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,15,30⟩ ⟨29,3,320⟩ ⟨31,3,320⟩ :=
  joinA (proofBox slot31_115) slot31_116

lemma slot31_108 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,15,30⟩ ⟨29,3,320⟩ ⟨31,1,320⟩ :=
  joinI slot31_109 slot31_114

lemma slot31_100 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,15,30⟩ ⟨29,1,320⟩ ⟨31,1,320⟩ :=
  joinJ slot31_101 slot31_108

lemma slot31_135 : Empty4 29 31 ⟨3,62,118⟩ ⟨5,60,552⟩ ⟨29,1,2⟩ ⟨31,3,320⟩ :=
  joinI (proofBox slot31_136) (proofBox slot31_137)

lemma slot31_133 : Empty4 29 31 ⟨3,62,118⟩ ⟨5,31,552⟩ ⟨29,1,2⟩ ⟨31,3,320⟩ :=
  joinB (proofBox slot31_134) slot31_135

lemma slot31_141 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,31,59⟩ ⟨29,1,2⟩ ⟨31,7,320⟩ :=
  joinA (proofBox slot31_142) (proofBox slot31_143)

lemma slot31_139 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,31,59⟩ ⟨29,1,2⟩ ⟨31,3,320⟩ :=
  joinI (proofBox slot31_140) slot31_141

lemma slot31_138 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,31,552⟩ ⟨29,1,2⟩ ⟨31,3,320⟩ :=
  joinB slot31_139 (proofBox slot31_144)

lemma slot31_132 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨29,1,2⟩ ⟨31,3,320⟩ :=
  joinA slot31_133 slot31_138

lemma slot31_130 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨29,1,2⟩ ⟨31,1,320⟩ :=
  joinI (proofBox slot31_131) slot31_132

lemma slot31_149 : Empty4 29 31 ⟨3,62,118⟩ ⟨5,60,552⟩ ⟨29,3,320⟩ ⟨31,1,2⟩ :=
  joinJ (proofBox slot31_150) (proofBox slot31_151)

lemma slot31_147 : Empty4 29 31 ⟨3,62,118⟩ ⟨5,31,552⟩ ⟨29,3,320⟩ ⟨31,1,2⟩ :=
  joinB (proofBox slot31_148) slot31_149

lemma slot31_155 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,31,59⟩ ⟨29,7,320⟩ ⟨31,1,2⟩ :=
  joinA (proofBox slot31_156) (proofBox slot31_157)

lemma slot31_153 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,31,59⟩ ⟨29,3,320⟩ ⟨31,1,2⟩ :=
  joinJ (proofBox slot31_154) slot31_155

lemma slot31_152 : Empty4 29 31 ⟨3,119,1220⟩ ⟨5,31,552⟩ ⟨29,3,320⟩ ⟨31,1,2⟩ :=
  joinB slot31_153 (proofBox slot31_158)

lemma slot31_146 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨29,3,320⟩ ⟨31,1,2⟩ :=
  joinA slot31_147 slot31_152

lemma slot31_164 : Empty4 29 31 ⟨3,62,118⟩ ⟨5,31,59⟩ ⟨29,3,6⟩ ⟨31,7,320⟩ :=
  joinA (proofBox slot31_165) (proofBox slot31_166)

lemma slot31_162 : Empty4 29 31 ⟨3,62,118⟩ ⟨5,31,59⟩ ⟨29,3,6⟩ ⟨31,3,320⟩ :=
  joinI (proofBox slot31_163) slot31_164

lemma slot31_168 : Empty4 29 31 ⟨3,62,118⟩ ⟨5,31,59⟩ ⟨29,7,320⟩ ⟨31,3,6⟩ :=
  joinA (proofBox slot31_169) (proofBox slot31_170)

lemma slot31_167 : Empty4 29 31 ⟨3,62,118⟩ ⟨5,31,59⟩ ⟨29,7,320⟩ ⟨31,3,320⟩ :=
  joinI slot31_168 (proofBox slot31_171)

lemma slot31_161 : Empty4 29 31 ⟨3,62,118⟩ ⟨5,31,59⟩ ⟨29,3,320⟩ ⟨31,3,320⟩ :=
  joinJ slot31_162 slot31_167

lemma slot31_173 : Empty4 29 31 ⟨3,62,118⟩ ⟨5,60,552⟩ ⟨29,3,6⟩ ⟨31,3,320⟩ :=
  joinI (proofBox slot31_174) (proofBox slot31_175)

lemma slot31_172 : Empty4 29 31 ⟨3,62,118⟩ ⟨5,60,552⟩ ⟨29,3,320⟩ ⟨31,3,320⟩ :=
  joinJ slot31_173 (proofBox slot31_176)

lemma slot31_160 : Empty4 29 31 ⟨3,62,118⟩ ⟨5,31,552⟩ ⟨29,3,320⟩ ⟨31,3,320⟩ :=
  joinB slot31_161 slot31_172

lemma slot31_159 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨29,3,320⟩ ⟨31,3,320⟩ :=
  joinA slot31_160 (proofBox slot31_177)

lemma slot31_145 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨29,3,320⟩ ⟨31,1,320⟩ :=
  joinI slot31_146 slot31_159

lemma slot31_129 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨29,1,320⟩ ⟨31,1,320⟩ :=
  joinJ slot31_130 slot31_145

lemma slot31_99 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,15,552⟩ ⟨29,1,320⟩ ⟨31,1,320⟩ :=
  joinB slot31_100 slot31_129

lemma slot31_97 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,15,552⟩ ⟨29,1,320⟩ ⟨31,0,320⟩ :=
  joinI (proofBox slot31_98) slot31_99

lemma slot31_95 : Empty4 29 31 ⟨3,62,1220⟩ ⟨5,15,552⟩ ⟨29,0,320⟩ ⟨31,0,320⟩ :=
  joinJ (proofBox slot31_96) slot31_97

lemma slot31_51 : Empty4 29 31 ⟨3,31,1220⟩ ⟨5,15,552⟩ ⟨29,0,320⟩ ⟨31,0,320⟩ :=
  joinA slot31_52 slot31_95

lemma slot31_17 : Empty4 29 31 ⟨3,31,1220⟩ ⟨5,7,552⟩ ⟨29,0,320⟩ ⟨31,0,320⟩ :=
  joinB slot31_18 slot31_51

lemma slot31_15 : Empty4 29 31 ⟨3,15,1220⟩ ⟨5,7,552⟩ ⟨29,0,320⟩ ⟨31,0,320⟩ :=
  joinA (proofBox slot31_16) slot31_17

lemma slot31_13 : Empty4 29 31 ⟨3,15,1220⟩ ⟨5,3,552⟩ ⟨29,0,320⟩ ⟨31,0,320⟩ :=
  joinB (proofBox slot31_14) slot31_15

lemma slot31_11 : Empty4 29 31 ⟨3,7,1220⟩ ⟨5,3,552⟩ ⟨29,0,320⟩ ⟨31,0,320⟩ :=
  joinA (proofBox slot31_12) slot31_13

lemma slot31_9 : Empty4 29 31 ⟨3,7,1220⟩ ⟨5,1,552⟩ ⟨29,0,320⟩ ⟨31,0,320⟩ :=
  joinB (proofBox slot31_10) slot31_11

lemma slot31_7 : Empty4 29 31 ⟨3,3,1220⟩ ⟨5,1,552⟩ ⟨29,0,320⟩ ⟨31,0,320⟩ :=
  joinA (proofBox slot31_8) slot31_9

lemma slot31_5 : Empty4 29 31 ⟨3,3,1220⟩ ⟨5,0,552⟩ ⟨29,0,320⟩ ⟨31,0,320⟩ :=
  joinB (proofBox slot31_6) slot31_7

lemma slot31_3 : Empty4 29 31 ⟨3,1,1220⟩ ⟨5,0,552⟩ ⟨29,0,320⟩ ⟨31,0,320⟩ :=
  joinA (proofBox slot31_4) slot31_5

lemma slot31_1 : Empty4 29 31 ⟨3,0,1220⟩ ⟨5,0,552⟩ ⟨29,0,320⟩ ⟨31,0,320⟩ :=
  joinA (proofBox slot31_2) slot31_3

lemma resolved31 {q a b j i f : ℕ} (h : Situation 29 31 q a b j i f)
    (qt : 320 ≤ q) : False :=
  complete h (by decide) qt slot31_1

lemma resolved37 {q a b j i f : ℕ} (h : Situation 29 37 q a b j i f)
    (qt : 320 ≤ q) : False :=
  complete h (by decide) qt (proofBox slot37_1)

theorem large29 {p q a b j i f : ℕ} (h : Situation 29 p q a b j i f)
    (u : 320 ≤ q) : False := by
  have sm : p < 41 := by
    by_contra! hge
    exact (by unfold Abundant; decide +kernel : ¬Abundant 29 41 320)
      (abundance_lower h.ab (by decide) (by decide) (by decide) le_rfl hge u)
  have w : ∀ i : Fin 41, 29 < i.val → i.val.Prime → i.val ∈ [31,37] := by
    decide +kernel
  have g : p ∈ [31,37] := w ⟨p,sm⟩ h.rp h.p0
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl
  · exact resolved31 h u
  · exact resolved37 h u

end FiveSupport.ModFive

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.H4 :=
  FiveSupport.exclude29 FiveSupport.ModFive.small29 FiveSupport.ModFive.large29
