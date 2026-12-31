import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1bbedee57bfc20c8f0083c78ed34a1b229bd0b76/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1.H4.lean
-- Credit: @a458312 for the five-support interval bounds and certification machinery.

/-
We extend the method of PRs 419009, 419253, 419354 and 419507 to a prime interval.
The third prime is 19, the fourth is any prime from 73 through 151,
and the last prime q exceeds it. Neither the divisibility of A+B by q
nor the particular formula for the last exponent f is required.

For q < 320 we certify all 600 possible prime pairs. After removing the
forbidden residue classes, we use monotonicity of the two normalized
divisor sums and the threshold inequalities on a five-dimensional grid.
For q ≥ 320 we project to the four initial exponents and partition each
region according to estimated work, including tests at the last exponent.
These partitions have 221 subregions in total. The kernel checks all
certificates and verifies coverage by the prime lists and box partitions.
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
lemma setup19 {p q a b j i f : ℕ} (rp : 19 < p) (pq : p < q) (pp : p.Prime) (qp : q.Prime)
    (ab : Abundant 19 p q) (al : 4 ≤ a) (a4 : 4 ∣ a)
    (bl : 8 ≤ b) (b4 : 4 ∣ b) (br : b%12=0 ∨ b%12=8)
    (jl : 8 ≤ j) (j4 : 4 ∣ j) (jr : j%12=0 ∨ j%12=8 ∧ 19%9≠7)
    (il : 8 ≤ i) (i4 : 4 ∣ i) (ir : i%12=0 ∨ i%12=8 ∧ p%9≠7)
    (fl : 8 ≤ f) (f4 : 4 ∣ f) (fr : f%12=0 ∨ f%12=8 ∧ q%9≠7)
    (mod8 : ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1)
    (size : argument 19 p q a b j i f < 2^7134)
    (early : q ≤ 317 → argument 19 p q a b j i f < 2^2676)
    (bound : Threshold 19 p q a b j i f)
    (res : phase 3 a*phase 5 b*phase 19 j*phase p i*phase q f + 1 = 0)
    (eq : Equation 19 p q a b j i f) :
    Situation 19 p q a b j i f := by
  refine ⟨by decide,by omega,by omega,rp,pq,by decide,pp,qp,ab,by omega,a4,
    ⟨bl,b4,Or.inr ?_⟩,⟨jl,j4,Or.inr jr⟩,⟨il,i4,Or.inr ir⟩,⟨fl,f4,Or.inr fr⟩,mod8,
    size.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 7134 ≤ 7680)),?_,?_,bound,eq⟩
  · rcases br with z|z
    · exact Or.inl z
    exact Or.inr ⟨z,by decide⟩
  · intro l
    have le : q ≤ 317 := by
      by_contra! h
      have g := gap (a:=318) (b:=320) qp h (by decide)
      omega
    exact (early le).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 2676 ≤ 2800))
  exact eq_neg_of_add_eq_zero_left res

end FiveSupport

namespace FiveSupport.ModFive

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks73 {q : ℕ} (gt : 73 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 73 q = true := by
  have cert79 : tightAll 19 73 79 = true := by decide +kernel
  have cert83 : tightAll 19 73 83 = true := by decide +kernel
  have cert89 : tightAll 19 73 89 = true := by decide +kernel
  have cert97 : tightAll 19 73 97 = true := by decide +kernel
  have cert101 : tightAll 19 73 101 = true := by decide +kernel
  have cert103 : tightAll 19 73 103 = true := by decide +kernel
  have cert107 : tightAll 19 73 107 = true := by decide +kernel
  have cert109 : tightAll 19 73 109 = true := by decide +kernel
  have cert113 : tightAll 19 73 113 = true := by decide +kernel
  have cert127 : tightAll 19 73 127 = true := by decide +kernel
  have cert131 : tightAll 19 73 131 = true := by decide +kernel
  have cert137 : tightAll 19 73 137 = true := by decide +kernel
  have cert139 : tightAll 19 73 139 = true := by decide +kernel
  have cert149 : tightAll 19 73 149 = true := by decide +kernel
  have cert151 : tightAll 19 73 151 = true := by decide +kernel
  have cert157 : tightAll 19 73 157 = true := by decide +kernel
  have cert163 : tightAll 19 73 163 = true := by decide +kernel
  have cert167 : tightAll 19 73 167 = true := by decide +kernel
  have cert173 : tightAll 19 73 173 = true := by decide +kernel
  have cert179 : tightAll 19 73 179 = true := by decide +kernel
  have cert181 : tightAll 19 73 181 = true := by decide +kernel
  have cert191 : tightAll 19 73 191 = true := by decide +kernel
  have cert193 : tightAll 19 73 193 = true := by decide +kernel
  have cert197 : tightAll 19 73 197 = true := by decide +kernel
  have cert199 : tightAll 19 73 199 = true := by decide +kernel
  have cert211 : tightAll 19 73 211 = true := by decide +kernel
  have cert223 : tightAll 19 73 223 = true := by decide +kernel
  have cert227 : tightAll 19 73 227 = true := by decide +kernel
  have cert229 : tightAll 19 73 229 = true := by decide +kernel
  have cert233 : tightAll 19 73 233 = true := by decide +kernel
  have cert239 : tightAll 19 73 239 = true := by decide +kernel
  have cert241 : tightAll 19 73 241 = true := by decide +kernel
  have cert251 : tightAll 19 73 251 = true := by decide +kernel
  have cert257 : tightAll 19 73 257 = true := by decide +kernel
  have cert263 : tightAll 19 73 263 = true := by decide +kernel
  have cert269 : tightAll 19 73 269 = true := by decide +kernel
  have cert271 : tightAll 19 73 271 = true := by decide +kernel
  have cert277 : tightAll 19 73 277 = true := by decide +kernel
  have cert281 : tightAll 19 73 281 = true := by decide +kernel
  have cert283 : tightAll 19 73 283 = true := by decide +kernel
  have cert293 : tightAll 19 73 293 = true := by decide +kernel
  have cert307 : tightAll 19 73 307 = true := by decide +kernel
  have cert311 : tightAll 19 73 311 = true := by decide +kernel
  have cert313 : tightAll 19 73 313 = true := by decide +kernel
  have cert317 : tightAll 19 73 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 73 < i.val → i.val.Prime → i.val ∈ [79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert79
  · exact cert83
  · exact cert89
  · exact cert97
  · exact cert101
  · exact cert103
  · exact cert107
  · exact cert109
  · exact cert113
  · exact cert127
  · exact cert131
  · exact cert137
  · exact cert139
  · exact cert149
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude73 {q a b j i f : ℕ} (h : Situation 19 73 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks73 h.pq h.q0 u)
  have cell1 : checkedBox 19 73 0 0 0 552 0 320 0 320 = true := by decide +kernel
  have cell2 : checkedBox 19 73 1 2 0 552 0 320 0 320 = true := by decide +kernel
  have cell3 : checkedBox 19 73 3 1220 0 0 0 320 0 320 = true := by decide +kernel
  have cell4 : checkedBox 19 73 3 6 1 552 0 320 0 320 = true := by decide +kernel
  have cell5 : checkedBox 19 73 7 1220 1 2 0 320 0 320 = true := by decide +kernel
  have cell6 : checkedBox 19 73 7 14 3 552 0 320 0 320 = true := by decide +kernel
  have cell7 : checkedBox 19 73 15 1220 3 6 0 320 0 320 = true := by decide +kernel
  have cell8 : checkedBox 19 73 15 30 7 14 0 320 0 320 = true := by decide +kernel
  have cell9 : checkedBox 19 73 15 30 15 552 0 0 0 320 = true := by decide +kernel
  have cell10 : checkedBox 19 73 15 20 15 552 1 320 0 320 = true := by decide +kernel
  have cell11 : checkedBox 19 73 21 30 15 552 1 2 0 320 = true := by decide +kernel
  have cell12 : checkedBox 19 73 21 30 15 30 3 320 0 320 = true := by decide +kernel
  have cell13 : checkedBox 19 73 21 30 31 552 3 6 0 320 = true := by decide +kernel
  have cell14 : checkedBox 19 73 21 30 31 552 7 320 0 0 = true := by decide +kernel
  have cell15 : checkedBox 19 73 21 24 31 552 7 320 1 320 = true := by decide +kernel
  have cell16 : checkedBox 19 73 25 27 31 59 7 14 1 2 = true := by decide +kernel
  have cell17 : checkedBox 19 73 28 30 31 59 7 14 1 2 = true := by decide +kernel
  have region18 : Empty4 19 73 ⟨3,25,30⟩ ⟨5,31,59⟩ ⟨19,7,14⟩ ⟨73,1,2⟩ :=
    joinA (proofBox cell16) (proofBox cell17)
  have cell19 : checkedBox 19 73 25 30 31 59 15 320 1 2 = true := by decide +kernel
  have region20 : Empty4 19 73 ⟨3,25,30⟩ ⟨5,31,59⟩ ⟨19,7,320⟩ ⟨73,1,2⟩ :=
    joinJ region18 (proofBox cell19)
  have cell21 : checkedBox 19 73 25 30 31 59 7 320 3 320 = true := by decide +kernel
  have region22 : Empty4 19 73 ⟨3,25,30⟩ ⟨5,31,59⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinI region20 (proofBox cell21)
  have cell23 : checkedBox 19 73 25 30 60 552 7 320 1 320 = true := by decide +kernel
  have region24 : Empty4 19 73 ⟨3,25,30⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinB region22 (proofBox cell23)
  have region25 : Empty4 19 73 ⟨3,21,30⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinA (proofBox cell15) region24
  have region26 : Empty4 19 73 ⟨3,21,30⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨73,0,320⟩ :=
    joinI (proofBox cell14) region25
  have region27 : Empty4 19 73 ⟨3,21,30⟩ ⟨5,31,552⟩ ⟨19,3,320⟩ ⟨73,0,320⟩ :=
    joinJ (proofBox cell13) region26
  have region28 : Empty4 19 73 ⟨3,21,30⟩ ⟨5,15,552⟩ ⟨19,3,320⟩ ⟨73,0,320⟩ :=
    joinB (proofBox cell12) region27
  have region29 : Empty4 19 73 ⟨3,21,30⟩ ⟨5,15,552⟩ ⟨19,1,320⟩ ⟨73,0,320⟩ :=
    joinJ (proofBox cell11) region28
  have region30 : Empty4 19 73 ⟨3,15,30⟩ ⟨5,15,552⟩ ⟨19,1,320⟩ ⟨73,0,320⟩ :=
    joinA (proofBox cell10) region29
  have region31 : Empty4 19 73 ⟨3,15,30⟩ ⟨5,15,552⟩ ⟨19,0,320⟩ ⟨73,0,320⟩ :=
    joinJ (proofBox cell9) region30
  have region32 : Empty4 19 73 ⟨3,15,30⟩ ⟨5,7,552⟩ ⟨19,0,320⟩ ⟨73,0,320⟩ :=
    joinB (proofBox cell8) region31
  have cell33 : checkedBox 19 73 31 1220 7 14 0 0 0 320 = true := by decide +kernel
  have cell34 : checkedBox 19 73 31 61 7 14 1 2 0 320 = true := by decide +kernel
  have cell35 : checkedBox 19 73 31 61 7 9 3 320 0 320 = true := by decide +kernel
  have cell36 : checkedBox 19 73 31 61 10 14 3 6 0 320 = true := by decide +kernel
  have cell37 : checkedBox 19 73 31 61 10 14 7 320 0 0 = true := by decide +kernel
  have cell38 : checkedBox 19 73 31 41 10 14 7 320 1 320 = true := by decide +kernel
  have cell39 : checkedBox 19 73 42 61 10 11 7 320 1 2 = true := by decide +kernel
  have cell40 : checkedBox 19 73 42 61 12 14 7 14 1 2 = true := by decide +kernel
  have cell41 : checkedBox 19 73 42 61 12 14 15 320 1 2 = true := by decide +kernel
  have region42 : Empty4 19 73 ⟨3,42,61⟩ ⟨5,12,14⟩ ⟨19,7,320⟩ ⟨73,1,2⟩ :=
    joinJ (proofBox cell40) (proofBox cell41)
  have region43 : Empty4 19 73 ⟨3,42,61⟩ ⟨5,10,14⟩ ⟨19,7,320⟩ ⟨73,1,2⟩ :=
    joinB (proofBox cell39) region42
  have cell44 : checkedBox 19 73 42 61 10 14 7 320 3 320 = true := by decide +kernel
  have region45 : Empty4 19 73 ⟨3,42,61⟩ ⟨5,10,14⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinI region43 (proofBox cell44)
  have region46 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,10,14⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinA (proofBox cell38) region45
  have region47 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,10,14⟩ ⟨19,7,320⟩ ⟨73,0,320⟩ :=
    joinI (proofBox cell37) region46
  have region48 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,10,14⟩ ⟨19,3,320⟩ ⟨73,0,320⟩ :=
    joinJ (proofBox cell36) region47
  have region49 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,7,14⟩ ⟨19,3,320⟩ ⟨73,0,320⟩ :=
    joinB (proofBox cell35) region48
  have region50 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,7,14⟩ ⟨19,1,320⟩ ⟨73,0,320⟩ :=
    joinJ (proofBox cell34) region49
  have cell51 : checkedBox 19 73 62 1220 7 14 1 2 0 320 = true := by decide +kernel
  have cell52 : checkedBox 19 73 62 1220 7 9 3 320 0 320 = true := by decide +kernel
  have cell53 : checkedBox 19 73 62 1220 10 14 3 6 0 320 = true := by decide +kernel
  have cell54 : checkedBox 19 73 62 1220 10 14 7 320 0 0 = true := by decide +kernel
  have cell55 : checkedBox 19 73 62 118 10 11 7 320 1 2 = true := by decide +kernel
  have cell56 : checkedBox 19 73 62 81 12 14 7 14 1 2 = true := by decide +kernel
  have cell57 : checkedBox 19 73 82 118 12 14 7 14 1 2 = true := by decide +kernel
  have region58 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,12,14⟩ ⟨19,7,14⟩ ⟨73,1,2⟩ :=
    joinA (proofBox cell56) (proofBox cell57)
  have cell59 : checkedBox 19 73 62 118 12 14 15 320 1 2 = true := by decide +kernel
  have region60 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,12,14⟩ ⟨19,7,320⟩ ⟨73,1,2⟩ :=
    joinJ region58 (proofBox cell59)
  have region61 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,10,14⟩ ⟨19,7,320⟩ ⟨73,1,2⟩ :=
    joinB (proofBox cell55) region60
  have cell62 : checkedBox 19 73 62 118 10 14 7 320 3 320 = true := by decide +kernel
  have region63 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,10,14⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinI region61 (proofBox cell62)
  have cell64 : checkedBox 19 73 119 1220 10 14 7 320 1 2 = true := by decide +kernel
  have cell65 : checkedBox 19 73 119 1220 10 11 7 320 3 320 = true := by decide +kernel
  have cell66 : checkedBox 19 73 119 1220 12 14 7 14 3 320 = true := by decide +kernel
  have cell67 : checkedBox 19 73 119 217 12 14 15 320 3 320 = true := by decide +kernel
  have cell68 : checkedBox 19 73 218 1220 12 14 15 320 3 6 = true := by decide +kernel
  have cell69 : checkedBox 19 73 218 1220 12 14 15 29 7 320 = true := by decide +kernel
  have cell70 : checkedBox 19 73 218 1220 12 12 30 320 7 320 = true := by decide +kernel
  have cell71 : checkedBox 19 73 218 370 13 14 30 320 7 320 = true := by decide +kernel
  have cell72 : checkedBox 19 73 371 1220 13 14 30 320 7 320 = true := by decide +kernel
  have region73 : Empty4 19 73 ⟨3,218,1220⟩ ⟨5,13,14⟩ ⟨19,30,320⟩ ⟨73,7,320⟩ :=
    joinA (proofBox cell71) (proofBox cell72)
  have region74 : Empty4 19 73 ⟨3,218,1220⟩ ⟨5,12,14⟩ ⟨19,30,320⟩ ⟨73,7,320⟩ :=
    joinB (proofBox cell70) region73
  have region75 : Empty4 19 73 ⟨3,218,1220⟩ ⟨5,12,14⟩ ⟨19,15,320⟩ ⟨73,7,320⟩ :=
    joinJ (proofBox cell69) region74
  have region76 : Empty4 19 73 ⟨3,218,1220⟩ ⟨5,12,14⟩ ⟨19,15,320⟩ ⟨73,3,320⟩ :=
    joinI (proofBox cell68) region75
  have region77 : Empty4 19 73 ⟨3,119,1220⟩ ⟨5,12,14⟩ ⟨19,15,320⟩ ⟨73,3,320⟩ :=
    joinA (proofBox cell67) region76
  have region78 : Empty4 19 73 ⟨3,119,1220⟩ ⟨5,12,14⟩ ⟨19,7,320⟩ ⟨73,3,320⟩ :=
    joinJ (proofBox cell66) region77
  have region79 : Empty4 19 73 ⟨3,119,1220⟩ ⟨5,10,14⟩ ⟨19,7,320⟩ ⟨73,3,320⟩ :=
    joinB (proofBox cell65) region78
  have region80 : Empty4 19 73 ⟨3,119,1220⟩ ⟨5,10,14⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinI (proofBox cell64) region79
  have region81 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,10,14⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinA region63 region80
  have region82 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,10,14⟩ ⟨19,7,320⟩ ⟨73,0,320⟩ :=
    joinI (proofBox cell54) region81
  have region83 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,10,14⟩ ⟨19,3,320⟩ ⟨73,0,320⟩ :=
    joinJ (proofBox cell53) region82
  have region84 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,7,14⟩ ⟨19,3,320⟩ ⟨73,0,320⟩ :=
    joinB (proofBox cell52) region83
  have region85 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,7,14⟩ ⟨19,1,320⟩ ⟨73,0,320⟩ :=
    joinJ (proofBox cell51) region84
  have region86 : Empty4 19 73 ⟨3,31,1220⟩ ⟨5,7,14⟩ ⟨19,1,320⟩ ⟨73,0,320⟩ :=
    joinA region50 region85
  have region87 : Empty4 19 73 ⟨3,31,1220⟩ ⟨5,7,14⟩ ⟨19,0,320⟩ ⟨73,0,320⟩ :=
    joinJ (proofBox cell33) region86
  have cell88 : checkedBox 19 73 31 1220 15 552 0 0 0 320 = true := by decide +kernel
  have cell89 : checkedBox 19 73 31 61 15 30 1 2 0 320 = true := by decide +kernel
  have cell90 : checkedBox 19 73 31 61 31 552 1 2 0 0 = true := by decide +kernel
  have cell91 : checkedBox 19 73 31 41 31 552 1 2 1 320 = true := by decide +kernel
  have cell92 : checkedBox 19 73 42 61 31 552 1 2 1 320 = true := by decide +kernel
  have region93 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,31,552⟩ ⟨19,1,2⟩ ⟨73,1,320⟩ :=
    joinA (proofBox cell91) (proofBox cell92)
  have region94 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,31,552⟩ ⟨19,1,2⟩ ⟨73,0,320⟩ :=
    joinI (proofBox cell90) region93
  have region95 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,15,552⟩ ⟨19,1,2⟩ ⟨73,0,320⟩ :=
    joinB (proofBox cell89) region94
  have cell96 : checkedBox 19 73 31 61 15 30 3 6 0 0 = true := by decide +kernel
  have cell97 : checkedBox 19 73 31 41 15 30 3 6 1 320 = true := by decide +kernel
  have cell98 : checkedBox 19 73 42 61 15 20 3 6 1 320 = true := by decide +kernel
  have cell99 : checkedBox 19 73 42 61 21 30 3 4 1 2 = true := by decide +kernel
  have cell100 : checkedBox 19 73 42 61 21 30 5 6 1 2 = true := by decide +kernel
  have region101 : Empty4 19 73 ⟨3,42,61⟩ ⟨5,21,30⟩ ⟨19,3,6⟩ ⟨73,1,2⟩ :=
    joinJ (proofBox cell99) (proofBox cell100)
  have cell102 : checkedBox 19 73 42 61 21 30 3 6 3 320 = true := by decide +kernel
  have region103 : Empty4 19 73 ⟨3,42,61⟩ ⟨5,21,30⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinI region101 (proofBox cell102)
  have region104 : Empty4 19 73 ⟨3,42,61⟩ ⟨5,15,30⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinB (proofBox cell98) region103
  have region105 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,15,30⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinA (proofBox cell97) region104
  have region106 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,15,30⟩ ⟨19,3,6⟩ ⟨73,0,320⟩ :=
    joinI (proofBox cell96) region105
  have cell107 : checkedBox 19 73 31 61 15 30 7 320 0 0 = true := by decide +kernel
  have cell108 : checkedBox 19 73 31 41 15 30 7 320 1 320 = true := by decide +kernel
  have cell109 : checkedBox 19 73 42 61 15 20 7 320 1 320 = true := by decide +kernel
  have cell110 : checkedBox 19 73 42 61 21 30 7 320 1 320 = true := by decide +kernel
  have region111 : Empty4 19 73 ⟨3,42,61⟩ ⟨5,15,30⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinB (proofBox cell109) (proofBox cell110)
  have region112 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,15,30⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinA (proofBox cell108) region111
  have region113 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,15,30⟩ ⟨19,7,320⟩ ⟨73,0,320⟩ :=
    joinI (proofBox cell107) region112
  have region114 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,15,30⟩ ⟨19,3,320⟩ ⟨73,0,320⟩ :=
    joinJ region106 region113
  have cell115 : checkedBox 19 73 31 61 31 552 3 6 0 0 = true := by decide +kernel
  have cell116 : checkedBox 19 73 31 41 31 59 3 4 1 2 = true := by decide +kernel
  have cell117 : checkedBox 19 73 31 41 31 59 5 6 1 2 = true := by decide +kernel
  have region118 : Empty4 19 73 ⟨3,31,41⟩ ⟨5,31,59⟩ ⟨19,3,6⟩ ⟨73,1,2⟩ :=
    joinJ (proofBox cell116) (proofBox cell117)
  have cell119 : checkedBox 19 73 31 41 31 59 3 6 3 320 = true := by decide +kernel
  have region120 : Empty4 19 73 ⟨3,31,41⟩ ⟨5,31,59⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinI region118 (proofBox cell119)
  have cell121 : checkedBox 19 73 31 41 60 552 3 6 1 320 = true := by decide +kernel
  have region122 : Empty4 19 73 ⟨3,31,41⟩ ⟨5,31,552⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinB region120 (proofBox cell121)
  have cell123 : checkedBox 19 73 42 61 31 59 3 4 1 2 = true := by decide +kernel
  have cell124 : checkedBox 19 73 42 49 31 59 5 6 1 2 = true := by decide +kernel
  have cell125 : checkedBox 19 73 50 61 31 59 5 6 1 2 = true := by decide +kernel
  have region126 : Empty4 19 73 ⟨3,42,61⟩ ⟨5,31,59⟩ ⟨19,5,6⟩ ⟨73,1,2⟩ :=
    joinA (proofBox cell124) (proofBox cell125)
  have region127 : Empty4 19 73 ⟨3,42,61⟩ ⟨5,31,59⟩ ⟨19,3,6⟩ ⟨73,1,2⟩ :=
    joinJ (proofBox cell123) region126
  have cell128 : checkedBox 19 73 42 61 31 59 3 6 3 320 = true := by decide +kernel
  have region129 : Empty4 19 73 ⟨3,42,61⟩ ⟨5,31,59⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinI region127 (proofBox cell128)
  have cell130 : checkedBox 19 73 42 61 60 552 3 6 1 320 = true := by decide +kernel
  have region131 : Empty4 19 73 ⟨3,42,61⟩ ⟨5,31,552⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinB region129 (proofBox cell130)
  have region132 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,31,552⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinA region122 region131
  have region133 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,31,552⟩ ⟨19,3,6⟩ ⟨73,0,320⟩ :=
    joinI (proofBox cell115) region132
  have cell134 : checkedBox 19 73 31 61 31 552 7 320 0 0 = true := by decide +kernel
  have cell135 : checkedBox 19 73 31 41 31 552 7 320 1 320 = true := by decide +kernel
  have cell136 : checkedBox 19 73 42 61 31 59 7 320 1 320 = true := by decide +kernel
  have cell137 : checkedBox 19 73 42 61 60 552 7 320 1 2 = true := by decide +kernel
  have cell138 : checkedBox 19 73 42 61 60 552 7 14 3 320 = true := by decide +kernel
  have cell139 : checkedBox 19 73 42 61 60 552 15 320 3 320 = true := by decide +kernel
  have region140 : Empty4 19 73 ⟨3,42,61⟩ ⟨5,60,552⟩ ⟨19,7,320⟩ ⟨73,3,320⟩ :=
    joinJ (proofBox cell138) (proofBox cell139)
  have region141 : Empty4 19 73 ⟨3,42,61⟩ ⟨5,60,552⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinI (proofBox cell137) region140
  have region142 : Empty4 19 73 ⟨3,42,61⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinB (proofBox cell136) region141
  have region143 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinA (proofBox cell135) region142
  have region144 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨73,0,320⟩ :=
    joinI (proofBox cell134) region143
  have region145 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,31,552⟩ ⟨19,3,320⟩ ⟨73,0,320⟩ :=
    joinJ region133 region144
  have region146 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,15,552⟩ ⟨19,3,320⟩ ⟨73,0,320⟩ :=
    joinB region114 region145
  have region147 : Empty4 19 73 ⟨3,31,61⟩ ⟨5,15,552⟩ ⟨19,1,320⟩ ⟨73,0,320⟩ :=
    joinJ region95 region146
  have cell148 : checkedBox 19 73 62 1220 15 30 1 2 0 0 = true := by decide +kernel
  have cell149 : checkedBox 19 73 62 118 15 20 1 2 1 320 = true := by decide +kernel
  have cell150 : checkedBox 19 73 62 118 21 30 1 2 1 2 = true := by decide +kernel
  have cell151 : checkedBox 19 73 62 118 21 30 1 2 3 320 = true := by decide +kernel
  have region152 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,21,30⟩ ⟨19,1,2⟩ ⟨73,1,320⟩ :=
    joinI (proofBox cell150) (proofBox cell151)
  have region153 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,15,30⟩ ⟨19,1,2⟩ ⟨73,1,320⟩ :=
    joinB (proofBox cell149) region152
  have cell154 : checkedBox 19 73 119 1220 15 30 1 2 1 320 = true := by decide +kernel
  have region155 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,15,30⟩ ⟨19,1,2⟩ ⟨73,1,320⟩ :=
    joinA region153 (proofBox cell154)
  have region156 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,15,30⟩ ⟨19,1,2⟩ ⟨73,0,320⟩ :=
    joinI (proofBox cell148) region155
  have cell157 : checkedBox 19 73 62 1220 31 552 1 2 0 0 = true := by decide +kernel
  have cell158 : checkedBox 19 73 62 118 31 552 1 2 1 320 = true := by decide +kernel
  have cell159 : checkedBox 19 73 119 1220 31 552 1 2 1 320 = true := by decide +kernel
  have region160 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨19,1,2⟩ ⟨73,1,320⟩ :=
    joinA (proofBox cell158) (proofBox cell159)
  have region161 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨19,1,2⟩ ⟨73,0,320⟩ :=
    joinI (proofBox cell157) region160
  have region162 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,15,552⟩ ⟨19,1,2⟩ ⟨73,0,320⟩ :=
    joinB region156 region161
  have cell163 : checkedBox 19 73 62 1220 15 30 3 6 0 0 = true := by decide +kernel
  have cell164 : checkedBox 19 73 62 81 15 20 3 6 1 2 = true := by decide +kernel
  have cell165 : checkedBox 19 73 82 118 15 20 3 6 1 2 = true := by decide +kernel
  have region166 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,15,20⟩ ⟨19,3,6⟩ ⟨73,1,2⟩ :=
    joinA (proofBox cell164) (proofBox cell165)
  have cell167 : checkedBox 19 73 62 118 15 20 3 6 3 320 = true := by decide +kernel
  have region168 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,15,20⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinI region166 (proofBox cell167)
  have cell169 : checkedBox 19 73 62 81 21 30 3 4 1 2 = true := by decide +kernel
  have cell170 : checkedBox 19 73 62 81 21 30 5 6 1 2 = true := by decide +kernel
  have region171 : Empty4 19 73 ⟨3,62,81⟩ ⟨5,21,30⟩ ⟨19,3,6⟩ ⟨73,1,2⟩ :=
    joinJ (proofBox cell169) (proofBox cell170)
  have cell172 : checkedBox 19 73 82 118 21 30 3 4 1 2 = true := by decide +kernel
  have cell173 : checkedBox 19 73 82 118 21 30 5 6 1 2 = true := by decide +kernel
  have region174 : Empty4 19 73 ⟨3,82,118⟩ ⟨5,21,30⟩ ⟨19,3,6⟩ ⟨73,1,2⟩ :=
    joinJ (proofBox cell172) (proofBox cell173)
  have region175 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,21,30⟩ ⟨19,3,6⟩ ⟨73,1,2⟩ :=
    joinA region171 region174
  have cell176 : checkedBox 19 73 62 118 21 30 3 6 3 320 = true := by decide +kernel
  have region177 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,21,30⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinI region175 (proofBox cell176)
  have region178 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,15,30⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinB region168 region177
  have cell179 : checkedBox 19 73 119 1220 15 20 3 6 1 320 = true := by decide +kernel
  have cell180 : checkedBox 19 73 119 1220 21 30 3 6 1 320 = true := by decide +kernel
  have region181 : Empty4 19 73 ⟨3,119,1220⟩ ⟨5,15,30⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinB (proofBox cell179) (proofBox cell180)
  have region182 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,15,30⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinA region178 region181
  have region183 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,15,30⟩ ⟨19,3,6⟩ ⟨73,0,320⟩ :=
    joinI (proofBox cell163) region182
  have cell184 : checkedBox 19 73 62 1220 15 30 7 320 0 0 = true := by decide +kernel
  have cell185 : checkedBox 19 73 62 81 15 20 7 14 1 2 = true := by decide +kernel
  have cell186 : checkedBox 19 73 82 118 15 20 7 14 1 2 = true := by decide +kernel
  have region187 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,15,20⟩ ⟨19,7,14⟩ ⟨73,1,2⟩ :=
    joinA (proofBox cell185) (proofBox cell186)
  have cell188 : checkedBox 19 73 62 118 15 20 15 320 1 2 = true := by decide +kernel
  have region189 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,15,20⟩ ⟨19,7,320⟩ ⟨73,1,2⟩ :=
    joinJ region187 (proofBox cell188)
  have cell190 : checkedBox 19 73 62 118 15 20 7 320 3 320 = true := by decide +kernel
  have region191 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,15,20⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinI region189 (proofBox cell190)
  have cell192 : checkedBox 19 73 62 118 21 30 7 320 1 2 = true := by decide +kernel
  have cell193 : checkedBox 19 73 62 118 21 30 7 320 3 320 = true := by decide +kernel
  have region194 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,21,30⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinI (proofBox cell192) (proofBox cell193)
  have region195 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,15,30⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinB region191 region194
  have cell196 : checkedBox 19 73 119 1220 15 20 7 320 1 2 = true := by decide +kernel
  have cell197 : checkedBox 19 73 119 1220 15 20 7 320 3 320 = true := by decide +kernel
  have region198 : Empty4 19 73 ⟨3,119,1220⟩ ⟨5,15,20⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinI (proofBox cell196) (proofBox cell197)
  have cell199 : checkedBox 19 73 119 1220 21 30 7 320 1 2 = true := by decide +kernel
  have cell200 : checkedBox 19 73 119 1220 21 30 7 320 3 320 = true := by decide +kernel
  have region201 : Empty4 19 73 ⟨3,119,1220⟩ ⟨5,21,30⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinI (proofBox cell199) (proofBox cell200)
  have region202 : Empty4 19 73 ⟨3,119,1220⟩ ⟨5,15,30⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinB region198 region201
  have region203 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,15,30⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinA region195 region202
  have region204 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,15,30⟩ ⟨19,7,320⟩ ⟨73,0,320⟩ :=
    joinI (proofBox cell184) region203
  have region205 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,15,30⟩ ⟨19,3,320⟩ ⟨73,0,320⟩ :=
    joinJ region183 region204
  have cell206 : checkedBox 19 73 62 1220 31 552 3 6 0 0 = true := by decide +kernel
  have cell207 : checkedBox 19 73 62 118 31 59 3 6 1 2 = true := by decide +kernel
  have cell208 : checkedBox 19 73 62 118 31 59 3 6 3 320 = true := by decide +kernel
  have region209 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,31,59⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinI (proofBox cell207) (proofBox cell208)
  have cell210 : checkedBox 19 73 62 118 60 552 3 6 1 2 = true := by decide +kernel
  have cell211 : checkedBox 19 73 62 81 60 108 3 4 3 320 = true := by decide +kernel
  have cell212 : checkedBox 19 73 62 81 109 552 3 4 3 6 = true := by decide +kernel
  have cell213 : checkedBox 19 73 62 70 109 552 3 4 7 320 = true := by decide +kernel
  have cell214 : checkedBox 19 73 71 81 109 552 3 4 7 320 = true := by decide +kernel
  have region215 : Empty4 19 73 ⟨3,62,81⟩ ⟨5,109,552⟩ ⟨19,3,4⟩ ⟨73,7,320⟩ :=
    joinA (proofBox cell213) (proofBox cell214)
  have region216 : Empty4 19 73 ⟨3,62,81⟩ ⟨5,109,552⟩ ⟨19,3,4⟩ ⟨73,3,320⟩ :=
    joinI (proofBox cell212) region215
  have region217 : Empty4 19 73 ⟨3,62,81⟩ ⟨5,60,552⟩ ⟨19,3,4⟩ ⟨73,3,320⟩ :=
    joinB (proofBox cell211) region216
  have cell218 : checkedBox 19 73 62 81 60 552 5 6 3 320 = true := by decide +kernel
  have region219 : Empty4 19 73 ⟨3,62,81⟩ ⟨5,60,552⟩ ⟨19,3,6⟩ ⟨73,3,320⟩ :=
    joinJ region217 (proofBox cell218)
  have cell220 : checkedBox 19 73 82 118 60 552 3 6 3 320 = true := by decide +kernel
  have region221 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,60,552⟩ ⟨19,3,6⟩ ⟨73,3,320⟩ :=
    joinA region219 (proofBox cell220)
  have region222 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,60,552⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinI (proofBox cell210) region221
  have region223 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,31,552⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinB region209 region222
  have cell224 : checkedBox 19 73 119 1220 31 59 3 6 1 2 = true := by decide +kernel
  have cell225 : checkedBox 19 73 119 217 31 40 3 4 3 320 = true := by decide +kernel
  have cell226 : checkedBox 19 73 119 217 41 59 3 4 3 320 = true := by decide +kernel
  have region227 : Empty4 19 73 ⟨3,119,217⟩ ⟨5,31,59⟩ ⟨19,3,4⟩ ⟨73,3,320⟩ :=
    joinB (proofBox cell225) (proofBox cell226)
  have cell228 : checkedBox 19 73 119 217 31 59 5 6 3 320 = true := by decide +kernel
  have region229 : Empty4 19 73 ⟨3,119,217⟩ ⟨5,31,59⟩ ⟨19,3,6⟩ ⟨73,3,320⟩ :=
    joinJ region227 (proofBox cell228)
  have cell230 : checkedBox 19 73 218 1220 31 59 3 6 3 320 = true := by decide +kernel
  have region231 : Empty4 19 73 ⟨3,119,1220⟩ ⟨5,31,59⟩ ⟨19,3,6⟩ ⟨73,3,320⟩ :=
    joinA region229 (proofBox cell230)
  have region232 : Empty4 19 73 ⟨3,119,1220⟩ ⟨5,31,59⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinI (proofBox cell224) region231
  have cell233 : checkedBox 19 73 119 1220 60 552 3 6 1 320 = true := by decide +kernel
  have region234 : Empty4 19 73 ⟨3,119,1220⟩ ⟨5,31,552⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinB region232 (proofBox cell233)
  have region235 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨19,3,6⟩ ⟨73,1,320⟩ :=
    joinA region223 region234
  have region236 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨19,3,6⟩ ⟨73,0,320⟩ :=
    joinI (proofBox cell206) region235
  have cell237 : checkedBox 19 73 62 1220 31 552 7 320 0 0 = true := by decide +kernel
  have cell238 : checkedBox 19 73 62 118 31 59 7 320 1 2 = true := by decide +kernel
  have cell239 : checkedBox 19 73 62 118 31 59 7 320 3 320 = true := by decide +kernel
  have region240 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,31,59⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinI (proofBox cell238) (proofBox cell239)
  have cell241 : checkedBox 19 73 62 118 60 552 7 320 1 320 = true := by decide +kernel
  have region242 : Empty4 19 73 ⟨3,62,118⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinB region240 (proofBox cell241)
  have cell243 : checkedBox 19 73 119 1220 31 552 7 320 1 320 = true := by decide +kernel
  have region244 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨73,1,320⟩ :=
    joinA region242 (proofBox cell243)
  have region245 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨73,0,320⟩ :=
    joinI (proofBox cell237) region244
  have region246 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨19,3,320⟩ ⟨73,0,320⟩ :=
    joinJ region236 region245
  have region247 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,15,552⟩ ⟨19,3,320⟩ ⟨73,0,320⟩ :=
    joinB region205 region246
  have region248 : Empty4 19 73 ⟨3,62,1220⟩ ⟨5,15,552⟩ ⟨19,1,320⟩ ⟨73,0,320⟩ :=
    joinJ region162 region247
  have region249 : Empty4 19 73 ⟨3,31,1220⟩ ⟨5,15,552⟩ ⟨19,1,320⟩ ⟨73,0,320⟩ :=
    joinA region147 region248
  have region250 : Empty4 19 73 ⟨3,31,1220⟩ ⟨5,15,552⟩ ⟨19,0,320⟩ ⟨73,0,320⟩ :=
    joinJ (proofBox cell88) region249
  have region251 : Empty4 19 73 ⟨3,31,1220⟩ ⟨5,7,552⟩ ⟨19,0,320⟩ ⟨73,0,320⟩ :=
    joinB region87 region250
  have region252 : Empty4 19 73 ⟨3,15,1220⟩ ⟨5,7,552⟩ ⟨19,0,320⟩ ⟨73,0,320⟩ :=
    joinA region32 region251
  have region253 : Empty4 19 73 ⟨3,15,1220⟩ ⟨5,3,552⟩ ⟨19,0,320⟩ ⟨73,0,320⟩ :=
    joinB (proofBox cell7) region252
  have region254 : Empty4 19 73 ⟨3,7,1220⟩ ⟨5,3,552⟩ ⟨19,0,320⟩ ⟨73,0,320⟩ :=
    joinA (proofBox cell6) region253
  have region255 : Empty4 19 73 ⟨3,7,1220⟩ ⟨5,1,552⟩ ⟨19,0,320⟩ ⟨73,0,320⟩ :=
    joinB (proofBox cell5) region254
  have region256 : Empty4 19 73 ⟨3,3,1220⟩ ⟨5,1,552⟩ ⟨19,0,320⟩ ⟨73,0,320⟩ :=
    joinA (proofBox cell4) region255
  have region257 : Empty4 19 73 ⟨3,3,1220⟩ ⟨5,0,552⟩ ⟨19,0,320⟩ ⟨73,0,320⟩ :=
    joinB (proofBox cell3) region256
  have region258 : Empty4 19 73 ⟨3,1,1220⟩ ⟨5,0,552⟩ ⟨19,0,320⟩ ⟨73,0,320⟩ :=
    joinA (proofBox cell2) region257
  have region259 : Empty4 19 73 ⟨3,0,1220⟩ ⟨5,0,552⟩ ⟨19,0,320⟩ ⟨73,0,320⟩ :=
    joinA (proofBox cell1) region258
  exact complete h (by decide) u (@region259)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks79 {q : ℕ} (gt : 79 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 79 q = true := by
  have cert83 : tightAll 19 79 83 = true := by decide +kernel
  have cert89 : tightAll 19 79 89 = true := by decide +kernel
  have cert97 : tightAll 19 79 97 = true := by decide +kernel
  have cert101 : tightAll 19 79 101 = true := by decide +kernel
  have cert103 : tightAll 19 79 103 = true := by decide +kernel
  have cert107 : tightAll 19 79 107 = true := by decide +kernel
  have cert109 : tightAll 19 79 109 = true := by decide +kernel
  have cert113 : tightAll 19 79 113 = true := by decide +kernel
  have cert127 : tightAll 19 79 127 = true := by decide +kernel
  have cert131 : tightAll 19 79 131 = true := by decide +kernel
  have cert137 : tightAll 19 79 137 = true := by decide +kernel
  have cert139 : tightAll 19 79 139 = true := by decide +kernel
  have cert149 : tightAll 19 79 149 = true := by decide +kernel
  have cert151 : tightAll 19 79 151 = true := by decide +kernel
  have cert157 : tightAll 19 79 157 = true := by decide +kernel
  have cert163 : tightAll 19 79 163 = true := by decide +kernel
  have cert167 : tightAll 19 79 167 = true := by decide +kernel
  have cert173 : tightAll 19 79 173 = true := by decide +kernel
  have cert179 : tightAll 19 79 179 = true := by decide +kernel
  have cert181 : tightAll 19 79 181 = true := by decide +kernel
  have cert191 : tightAll 19 79 191 = true := by decide +kernel
  have cert193 : tightAll 19 79 193 = true := by decide +kernel
  have cert197 : tightAll 19 79 197 = true := by decide +kernel
  have cert199 : tightAll 19 79 199 = true := by decide +kernel
  have cert211 : tightAll 19 79 211 = true := by decide +kernel
  have cert223 : tightAll 19 79 223 = true := by decide +kernel
  have cert227 : tightAll 19 79 227 = true := by decide +kernel
  have cert229 : tightAll 19 79 229 = true := by decide +kernel
  have cert233 : tightAll 19 79 233 = true := by decide +kernel
  have cert239 : tightAll 19 79 239 = true := by decide +kernel
  have cert241 : tightAll 19 79 241 = true := by decide +kernel
  have cert251 : tightAll 19 79 251 = true := by decide +kernel
  have cert257 : tightAll 19 79 257 = true := by decide +kernel
  have cert263 : tightAll 19 79 263 = true := by decide +kernel
  have cert269 : tightAll 19 79 269 = true := by decide +kernel
  have cert271 : tightAll 19 79 271 = true := by decide +kernel
  have cert277 : tightAll 19 79 277 = true := by decide +kernel
  have cert281 : tightAll 19 79 281 = true := by decide +kernel
  have cert283 : tightAll 19 79 283 = true := by decide +kernel
  have cert293 : tightAll 19 79 293 = true := by decide +kernel
  have cert307 : tightAll 19 79 307 = true := by decide +kernel
  have cert311 : tightAll 19 79 311 = true := by decide +kernel
  have cert313 : tightAll 19 79 313 = true := by decide +kernel
  have cert317 : tightAll 19 79 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 79 < i.val → i.val.Prime → i.val ∈ [83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert83
  · exact cert89
  · exact cert97
  · exact cert101
  · exact cert103
  · exact cert107
  · exact cert109
  · exact cert113
  · exact cert127
  · exact cert131
  · exact cert137
  · exact cert139
  · exact cert149
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude79 {q a b j i f : ℕ} (h : Situation 19 79 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks79 h.pq h.q0 u)
  have cell1 : checkedBox 19 79 0 0 0 552 0 320 0 320 = true := by decide +kernel
  have cell2 : checkedBox 19 79 1 2 0 552 0 320 0 320 = true := by decide +kernel
  have cell3 : checkedBox 19 79 3 1220 0 0 0 320 0 320 = true := by decide +kernel
  have cell4 : checkedBox 19 79 3 6 1 552 0 320 0 320 = true := by decide +kernel
  have cell5 : checkedBox 19 79 7 1220 1 2 0 320 0 320 = true := by decide +kernel
  have cell6 : checkedBox 19 79 7 14 3 552 0 320 0 320 = true := by decide +kernel
  have cell7 : checkedBox 19 79 15 1220 3 6 0 320 0 320 = true := by decide +kernel
  have cell8 : checkedBox 19 79 15 30 7 552 0 320 0 320 = true := by decide +kernel
  have cell9 : checkedBox 19 79 31 1220 7 14 0 320 0 320 = true := by decide +kernel
  have cell10 : checkedBox 19 79 31 1220 15 552 0 0 0 320 = true := by decide +kernel
  have cell11 : checkedBox 19 79 31 61 15 552 1 320 0 320 = true := by decide +kernel
  have cell12 : checkedBox 19 79 62 1220 15 552 1 2 0 320 = true := by decide +kernel
  have cell13 : checkedBox 19 79 62 1220 15 30 3 6 0 320 = true := by decide +kernel
  have cell14 : checkedBox 19 79 62 1220 15 30 7 320 0 320 = true := by decide +kernel
  have region15 : Empty4 19 79 ⟨3,62,1220⟩ ⟨5,15,30⟩ ⟨19,3,320⟩ ⟨79,0,320⟩ :=
    joinJ (proofBox cell13) (proofBox cell14)
  have cell16 : checkedBox 19 79 62 118 31 552 3 6 0 320 = true := by decide +kernel
  have cell17 : checkedBox 19 79 119 1220 31 59 3 6 0 320 = true := by decide +kernel
  have cell18 : checkedBox 19 79 119 1220 60 552 3 6 0 0 = true := by decide +kernel
  have cell19 : checkedBox 19 79 119 217 60 552 3 6 1 320 = true := by decide +kernel
  have cell20 : checkedBox 19 79 218 1220 60 552 3 4 1 320 = true := by decide +kernel
  have cell21 : checkedBox 19 79 218 1220 60 552 5 6 1 320 = true := by decide +kernel
  have region22 : Empty4 19 79 ⟨3,218,1220⟩ ⟨5,60,552⟩ ⟨19,3,6⟩ ⟨79,1,320⟩ :=
    joinJ (proofBox cell20) (proofBox cell21)
  have region23 : Empty4 19 79 ⟨3,119,1220⟩ ⟨5,60,552⟩ ⟨19,3,6⟩ ⟨79,1,320⟩ :=
    joinA (proofBox cell19) region22
  have region24 : Empty4 19 79 ⟨3,119,1220⟩ ⟨5,60,552⟩ ⟨19,3,6⟩ ⟨79,0,320⟩ :=
    joinI (proofBox cell18) region23
  have region25 : Empty4 19 79 ⟨3,119,1220⟩ ⟨5,31,552⟩ ⟨19,3,6⟩ ⟨79,0,320⟩ :=
    joinB (proofBox cell17) region24
  have region26 : Empty4 19 79 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨19,3,6⟩ ⟨79,0,320⟩ :=
    joinA (proofBox cell16) region25
  have cell27 : checkedBox 19 79 62 118 31 59 7 320 0 320 = true := by decide +kernel
  have cell28 : checkedBox 19 79 62 118 60 552 7 320 0 0 = true := by decide +kernel
  have cell29 : checkedBox 19 79 62 118 60 552 7 14 1 320 = true := by decide +kernel
  have cell30 : checkedBox 19 79 62 81 60 108 15 320 1 320 = true := by decide +kernel
  have cell31 : checkedBox 19 79 62 81 109 552 15 29 1 2 = true := by decide +kernel
  have cell32 : checkedBox 19 79 62 70 109 552 30 320 1 2 = true := by decide +kernel
  have cell33 : checkedBox 19 79 71 81 109 552 30 320 1 2 = true := by decide +kernel
  have region34 : Empty4 19 79 ⟨3,62,81⟩ ⟨5,109,552⟩ ⟨19,30,320⟩ ⟨79,1,2⟩ :=
    joinA (proofBox cell32) (proofBox cell33)
  have region35 : Empty4 19 79 ⟨3,62,81⟩ ⟨5,109,552⟩ ⟨19,15,320⟩ ⟨79,1,2⟩ :=
    joinJ (proofBox cell31) region34
  have cell36 : checkedBox 19 79 62 81 109 552 15 320 3 320 = true := by decide +kernel
  have region37 : Empty4 19 79 ⟨3,62,81⟩ ⟨5,109,552⟩ ⟨19,15,320⟩ ⟨79,1,320⟩ :=
    joinI region35 (proofBox cell36)
  have region38 : Empty4 19 79 ⟨3,62,81⟩ ⟨5,60,552⟩ ⟨19,15,320⟩ ⟨79,1,320⟩ :=
    joinB (proofBox cell30) region37
  have cell39 : checkedBox 19 79 82 118 60 552 15 320 1 320 = true := by decide +kernel
  have region40 : Empty4 19 79 ⟨3,62,118⟩ ⟨5,60,552⟩ ⟨19,15,320⟩ ⟨79,1,320⟩ :=
    joinA region38 (proofBox cell39)
  have region41 : Empty4 19 79 ⟨3,62,118⟩ ⟨5,60,552⟩ ⟨19,7,320⟩ ⟨79,1,320⟩ :=
    joinJ (proofBox cell29) region40
  have region42 : Empty4 19 79 ⟨3,62,118⟩ ⟨5,60,552⟩ ⟨19,7,320⟩ ⟨79,0,320⟩ :=
    joinI (proofBox cell28) region41
  have region43 : Empty4 19 79 ⟨3,62,118⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨79,0,320⟩ :=
    joinB (proofBox cell27) region42
  have cell44 : checkedBox 19 79 119 1220 31 59 7 320 0 0 = true := by decide +kernel
  have cell45 : checkedBox 19 79 119 1220 31 59 7 14 1 320 = true := by decide +kernel
  have cell46 : checkedBox 19 79 119 217 31 59 15 320 1 320 = true := by decide +kernel
  have cell47 : checkedBox 19 79 218 1220 31 59 15 320 1 320 = true := by decide +kernel
  have region48 : Empty4 19 79 ⟨3,119,1220⟩ ⟨5,31,59⟩ ⟨19,15,320⟩ ⟨79,1,320⟩ :=
    joinA (proofBox cell46) (proofBox cell47)
  have region49 : Empty4 19 79 ⟨3,119,1220⟩ ⟨5,31,59⟩ ⟨19,7,320⟩ ⟨79,1,320⟩ :=
    joinJ (proofBox cell45) region48
  have region50 : Empty4 19 79 ⟨3,119,1220⟩ ⟨5,31,59⟩ ⟨19,7,320⟩ ⟨79,0,320⟩ :=
    joinI (proofBox cell44) region49
  have cell51 : checkedBox 19 79 119 1220 60 552 7 320 0 320 = true := by decide +kernel
  have region52 : Empty4 19 79 ⟨3,119,1220⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨79,0,320⟩ :=
    joinB region50 (proofBox cell51)
  have region53 : Empty4 19 79 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨79,0,320⟩ :=
    joinA region43 region52
  have region54 : Empty4 19 79 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨19,3,320⟩ ⟨79,0,320⟩ :=
    joinJ region26 region53
  have region55 : Empty4 19 79 ⟨3,62,1220⟩ ⟨5,15,552⟩ ⟨19,3,320⟩ ⟨79,0,320⟩ :=
    joinB region15 region54
  have region56 : Empty4 19 79 ⟨3,62,1220⟩ ⟨5,15,552⟩ ⟨19,1,320⟩ ⟨79,0,320⟩ :=
    joinJ (proofBox cell12) region55
  have region57 : Empty4 19 79 ⟨3,31,1220⟩ ⟨5,15,552⟩ ⟨19,1,320⟩ ⟨79,0,320⟩ :=
    joinA (proofBox cell11) region56
  have region58 : Empty4 19 79 ⟨3,31,1220⟩ ⟨5,15,552⟩ ⟨19,0,320⟩ ⟨79,0,320⟩ :=
    joinJ (proofBox cell10) region57
  have region59 : Empty4 19 79 ⟨3,31,1220⟩ ⟨5,7,552⟩ ⟨19,0,320⟩ ⟨79,0,320⟩ :=
    joinB (proofBox cell9) region58
  have region60 : Empty4 19 79 ⟨3,15,1220⟩ ⟨5,7,552⟩ ⟨19,0,320⟩ ⟨79,0,320⟩ :=
    joinA (proofBox cell8) region59
  have region61 : Empty4 19 79 ⟨3,15,1220⟩ ⟨5,3,552⟩ ⟨19,0,320⟩ ⟨79,0,320⟩ :=
    joinB (proofBox cell7) region60
  have region62 : Empty4 19 79 ⟨3,7,1220⟩ ⟨5,3,552⟩ ⟨19,0,320⟩ ⟨79,0,320⟩ :=
    joinA (proofBox cell6) region61
  have region63 : Empty4 19 79 ⟨3,7,1220⟩ ⟨5,1,552⟩ ⟨19,0,320⟩ ⟨79,0,320⟩ :=
    joinB (proofBox cell5) region62
  have region64 : Empty4 19 79 ⟨3,3,1220⟩ ⟨5,1,552⟩ ⟨19,0,320⟩ ⟨79,0,320⟩ :=
    joinA (proofBox cell4) region63
  have region65 : Empty4 19 79 ⟨3,3,1220⟩ ⟨5,0,552⟩ ⟨19,0,320⟩ ⟨79,0,320⟩ :=
    joinB (proofBox cell3) region64
  have region66 : Empty4 19 79 ⟨3,1,1220⟩ ⟨5,0,552⟩ ⟨19,0,320⟩ ⟨79,0,320⟩ :=
    joinA (proofBox cell2) region65
  have region67 : Empty4 19 79 ⟨3,0,1220⟩ ⟨5,0,552⟩ ⟨19,0,320⟩ ⟨79,0,320⟩ :=
    joinA (proofBox cell1) region66
  exact complete h (by decide) u (@region67)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks83 {q : ℕ} (gt : 83 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 83 q = true := by
  have cert89 : tightAll 19 83 89 = true := by decide +kernel
  have cert97 : tightAll 19 83 97 = true := by decide +kernel
  have cert101 : tightAll 19 83 101 = true := by decide +kernel
  have cert103 : tightAll 19 83 103 = true := by decide +kernel
  have cert107 : tightAll 19 83 107 = true := by decide +kernel
  have cert109 : tightAll 19 83 109 = true := by decide +kernel
  have cert113 : tightAll 19 83 113 = true := by decide +kernel
  have cert127 : tightAll 19 83 127 = true := by decide +kernel
  have cert131 : tightAll 19 83 131 = true := by decide +kernel
  have cert137 : tightAll 19 83 137 = true := by decide +kernel
  have cert139 : tightAll 19 83 139 = true := by decide +kernel
  have cert149 : tightAll 19 83 149 = true := by decide +kernel
  have cert151 : tightAll 19 83 151 = true := by decide +kernel
  have cert157 : tightAll 19 83 157 = true := by decide +kernel
  have cert163 : tightAll 19 83 163 = true := by decide +kernel
  have cert167 : tightAll 19 83 167 = true := by decide +kernel
  have cert173 : tightAll 19 83 173 = true := by decide +kernel
  have cert179 : tightAll 19 83 179 = true := by decide +kernel
  have cert181 : tightAll 19 83 181 = true := by decide +kernel
  have cert191 : tightAll 19 83 191 = true := by decide +kernel
  have cert193 : tightAll 19 83 193 = true := by decide +kernel
  have cert197 : tightAll 19 83 197 = true := by decide +kernel
  have cert199 : tightAll 19 83 199 = true := by decide +kernel
  have cert211 : tightAll 19 83 211 = true := by decide +kernel
  have cert223 : tightAll 19 83 223 = true := by decide +kernel
  have cert227 : tightAll 19 83 227 = true := by decide +kernel
  have cert229 : tightAll 19 83 229 = true := by decide +kernel
  have cert233 : tightAll 19 83 233 = true := by decide +kernel
  have cert239 : tightAll 19 83 239 = true := by decide +kernel
  have cert241 : tightAll 19 83 241 = true := by decide +kernel
  have cert251 : tightAll 19 83 251 = true := by decide +kernel
  have cert257 : tightAll 19 83 257 = true := by decide +kernel
  have cert263 : tightAll 19 83 263 = true := by decide +kernel
  have cert269 : tightAll 19 83 269 = true := by decide +kernel
  have cert271 : tightAll 19 83 271 = true := by decide +kernel
  have cert277 : tightAll 19 83 277 = true := by decide +kernel
  have cert281 : tightAll 19 83 281 = true := by decide +kernel
  have cert283 : tightAll 19 83 283 = true := by decide +kernel
  have cert293 : tightAll 19 83 293 = true := by decide +kernel
  have cert307 : tightAll 19 83 307 = true := by decide +kernel
  have cert311 : tightAll 19 83 311 = true := by decide +kernel
  have cert313 : tightAll 19 83 313 = true := by decide +kernel
  have cert317 : tightAll 19 83 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 83 < i.val → i.val.Prime → i.val ∈ [89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert89
  · exact cert97
  · exact cert101
  · exact cert103
  · exact cert107
  · exact cert109
  · exact cert113
  · exact cert127
  · exact cert131
  · exact cert137
  · exact cert139
  · exact cert149
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude83 {q a b j i f : ℕ} (h : Situation 19 83 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks83 h.pq h.q0 u)
  have cell1 : checkedBox 19 83 0 0 0 552 0 320 0 320 = true := by decide +kernel
  have cell2 : checkedBox 19 83 1 2 0 552 0 320 0 320 = true := by decide +kernel
  have cell3 : checkedBox 19 83 3 1220 0 0 0 320 0 320 = true := by decide +kernel
  have cell4 : checkedBox 19 83 3 6 1 552 0 320 0 320 = true := by decide +kernel
  have cell5 : checkedBox 19 83 7 1220 1 2 0 320 0 320 = true := by decide +kernel
  have cell6 : checkedBox 19 83 7 14 3 552 0 320 0 320 = true := by decide +kernel
  have cell7 : checkedBox 19 83 15 1220 3 6 0 320 0 320 = true := by decide +kernel
  have cell8 : checkedBox 19 83 15 30 7 552 0 320 0 320 = true := by decide +kernel
  have cell9 : checkedBox 19 83 31 1220 7 14 0 320 0 320 = true := by decide +kernel
  have cell10 : checkedBox 19 83 31 1220 15 552 0 0 0 320 = true := by decide +kernel
  have cell11 : checkedBox 19 83 31 61 15 552 1 320 0 320 = true := by decide +kernel
  have cell12 : checkedBox 19 83 62 1220 15 552 1 2 0 320 = true := by decide +kernel
  have cell13 : checkedBox 19 83 62 1220 15 30 3 320 0 320 = true := by decide +kernel
  have cell14 : checkedBox 19 83 62 1220 31 552 3 6 0 320 = true := by decide +kernel
  have cell15 : checkedBox 19 83 62 118 31 552 7 320 0 0 = true := by decide +kernel
  have cell16 : checkedBox 19 83 62 118 31 59 7 320 1 320 = true := by decide +kernel
  have cell17 : checkedBox 19 83 62 118 60 552 7 320 1 2 = true := by decide +kernel
  have cell18 : checkedBox 19 83 62 118 60 552 7 14 3 320 = true := by decide +kernel
  have cell19 : checkedBox 19 83 62 81 60 552 15 320 3 320 = true := by decide +kernel
  have cell20 : checkedBox 19 83 82 118 60 108 15 320 3 320 = true := by decide +kernel
  have cell21 : checkedBox 19 83 82 118 109 552 15 29 3 6 = true := by decide +kernel
  have cell22 : checkedBox 19 83 82 96 109 552 30 320 3 6 = true := by decide +kernel
  have cell23 : checkedBox 19 83 97 118 109 552 30 320 3 6 = true := by decide +kernel
  have region24 : Empty4 19 83 ⟨3,82,118⟩ ⟨5,109,552⟩ ⟨19,30,320⟩ ⟨83,3,6⟩ :=
    joinA (proofBox cell22) (proofBox cell23)
  have region25 : Empty4 19 83 ⟨3,82,118⟩ ⟨5,109,552⟩ ⟨19,15,320⟩ ⟨83,3,6⟩ :=
    joinJ (proofBox cell21) region24
  have cell26 : checkedBox 19 83 82 118 109 552 15 320 7 320 = true := by decide +kernel
  have region27 : Empty4 19 83 ⟨3,82,118⟩ ⟨5,109,552⟩ ⟨19,15,320⟩ ⟨83,3,320⟩ :=
    joinI region25 (proofBox cell26)
  have region28 : Empty4 19 83 ⟨3,82,118⟩ ⟨5,60,552⟩ ⟨19,15,320⟩ ⟨83,3,320⟩ :=
    joinB (proofBox cell20) region27
  have region29 : Empty4 19 83 ⟨3,62,118⟩ ⟨5,60,552⟩ ⟨19,15,320⟩ ⟨83,3,320⟩ :=
    joinA (proofBox cell19) region28
  have region30 : Empty4 19 83 ⟨3,62,118⟩ ⟨5,60,552⟩ ⟨19,7,320⟩ ⟨83,3,320⟩ :=
    joinJ (proofBox cell18) region29
  have region31 : Empty4 19 83 ⟨3,62,118⟩ ⟨5,60,552⟩ ⟨19,7,320⟩ ⟨83,1,320⟩ :=
    joinI (proofBox cell17) region30
  have region32 : Empty4 19 83 ⟨3,62,118⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨83,1,320⟩ :=
    joinB (proofBox cell16) region31
  have region33 : Empty4 19 83 ⟨3,62,118⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨83,0,320⟩ :=
    joinI (proofBox cell15) region32
  have cell34 : checkedBox 19 83 119 1220 31 552 7 320 0 0 = true := by decide +kernel
  have cell35 : checkedBox 19 83 119 1220 31 59 7 320 1 2 = true := by decide +kernel
  have cell36 : checkedBox 19 83 119 1220 31 59 7 14 3 320 = true := by decide +kernel
  have cell37 : checkedBox 19 83 119 217 31 59 15 320 3 320 = true := by decide +kernel
  have cell38 : checkedBox 19 83 218 1220 31 40 15 320 3 320 = true := by decide +kernel
  have cell39 : checkedBox 19 83 218 1220 41 59 15 29 3 6 = true := by decide +kernel
  have cell40 : checkedBox 19 83 218 370 41 48 30 320 3 6 = true := by decide +kernel
  have cell41 : checkedBox 19 83 218 370 49 59 30 320 3 6 = true := by decide +kernel
  have region42 : Empty4 19 83 ⟨3,218,370⟩ ⟨5,41,59⟩ ⟨19,30,320⟩ ⟨83,3,6⟩ :=
    joinB (proofBox cell40) (proofBox cell41)
  have cell43 : checkedBox 19 83 371 1220 41 59 30 320 3 6 = true := by decide +kernel
  have region44 : Empty4 19 83 ⟨3,218,1220⟩ ⟨5,41,59⟩ ⟨19,30,320⟩ ⟨83,3,6⟩ :=
    joinA region42 (proofBox cell43)
  have region45 : Empty4 19 83 ⟨3,218,1220⟩ ⟨5,41,59⟩ ⟨19,15,320⟩ ⟨83,3,6⟩ :=
    joinJ (proofBox cell39) region44
  have cell46 : checkedBox 19 83 218 1220 41 59 15 320 7 320 = true := by decide +kernel
  have region47 : Empty4 19 83 ⟨3,218,1220⟩ ⟨5,41,59⟩ ⟨19,15,320⟩ ⟨83,3,320⟩ :=
    joinI region45 (proofBox cell46)
  have region48 : Empty4 19 83 ⟨3,218,1220⟩ ⟨5,31,59⟩ ⟨19,15,320⟩ ⟨83,3,320⟩ :=
    joinB (proofBox cell38) region47
  have region49 : Empty4 19 83 ⟨3,119,1220⟩ ⟨5,31,59⟩ ⟨19,15,320⟩ ⟨83,3,320⟩ :=
    joinA (proofBox cell37) region48
  have region50 : Empty4 19 83 ⟨3,119,1220⟩ ⟨5,31,59⟩ ⟨19,7,320⟩ ⟨83,3,320⟩ :=
    joinJ (proofBox cell36) region49
  have region51 : Empty4 19 83 ⟨3,119,1220⟩ ⟨5,31,59⟩ ⟨19,7,320⟩ ⟨83,1,320⟩ :=
    joinI (proofBox cell35) region50
  have cell52 : checkedBox 19 83 119 1220 60 552 7 320 1 2 = true := by decide +kernel
  have cell53 : checkedBox 19 83 119 217 60 552 7 14 3 320 = true := by decide +kernel
  have cell54 : checkedBox 19 83 218 1220 60 108 7 14 3 320 = true := by decide +kernel
  have cell55 : checkedBox 19 83 218 1220 109 552 7 14 3 320 = true := by decide +kernel
  have region56 : Empty4 19 83 ⟨3,218,1220⟩ ⟨5,60,552⟩ ⟨19,7,14⟩ ⟨83,3,320⟩ :=
    joinB (proofBox cell54) (proofBox cell55)
  have region57 : Empty4 19 83 ⟨3,119,1220⟩ ⟨5,60,552⟩ ⟨19,7,14⟩ ⟨83,3,320⟩ :=
    joinA (proofBox cell53) region56
  have cell58 : checkedBox 19 83 119 217 60 108 15 320 3 320 = true := by decide +kernel
  have cell59 : checkedBox 19 83 119 153 109 552 15 29 3 6 = true := by decide +kernel
  have cell60 : checkedBox 19 83 154 217 109 552 15 29 3 6 = true := by decide +kernel
  have region61 : Empty4 19 83 ⟨3,119,217⟩ ⟨5,109,552⟩ ⟨19,15,29⟩ ⟨83,3,6⟩ :=
    joinA (proofBox cell59) (proofBox cell60)
  have cell62 : checkedBox 19 83 119 217 109 552 30 320 3 6 = true := by decide +kernel
  have region63 : Empty4 19 83 ⟨3,119,217⟩ ⟨5,109,552⟩ ⟨19,15,320⟩ ⟨83,3,6⟩ :=
    joinJ region61 (proofBox cell62)
  have cell64 : checkedBox 19 83 119 217 109 552 15 320 7 320 = true := by decide +kernel
  have region65 : Empty4 19 83 ⟨3,119,217⟩ ⟨5,109,552⟩ ⟨19,15,320⟩ ⟨83,3,320⟩ :=
    joinI region63 (proofBox cell64)
  have region66 : Empty4 19 83 ⟨3,119,217⟩ ⟨5,60,552⟩ ⟨19,15,320⟩ ⟨83,3,320⟩ :=
    joinB (proofBox cell58) region65
  have cell67 : checkedBox 19 83 218 1220 60 552 15 320 3 320 = true := by decide +kernel
  have region68 : Empty4 19 83 ⟨3,119,1220⟩ ⟨5,60,552⟩ ⟨19,15,320⟩ ⟨83,3,320⟩ :=
    joinA region66 (proofBox cell67)
  have region69 : Empty4 19 83 ⟨3,119,1220⟩ ⟨5,60,552⟩ ⟨19,7,320⟩ ⟨83,3,320⟩ :=
    joinJ region57 region68
  have region70 : Empty4 19 83 ⟨3,119,1220⟩ ⟨5,60,552⟩ ⟨19,7,320⟩ ⟨83,1,320⟩ :=
    joinI (proofBox cell52) region69
  have region71 : Empty4 19 83 ⟨3,119,1220⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨83,1,320⟩ :=
    joinB region51 region70
  have region72 : Empty4 19 83 ⟨3,119,1220⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨83,0,320⟩ :=
    joinI (proofBox cell34) region71
  have region73 : Empty4 19 83 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨19,7,320⟩ ⟨83,0,320⟩ :=
    joinA region33 region72
  have region74 : Empty4 19 83 ⟨3,62,1220⟩ ⟨5,31,552⟩ ⟨19,3,320⟩ ⟨83,0,320⟩ :=
    joinJ (proofBox cell14) region73
  have region75 : Empty4 19 83 ⟨3,62,1220⟩ ⟨5,15,552⟩ ⟨19,3,320⟩ ⟨83,0,320⟩ :=
    joinB (proofBox cell13) region74
  have region76 : Empty4 19 83 ⟨3,62,1220⟩ ⟨5,15,552⟩ ⟨19,1,320⟩ ⟨83,0,320⟩ :=
    joinJ (proofBox cell12) region75
  have region77 : Empty4 19 83 ⟨3,31,1220⟩ ⟨5,15,552⟩ ⟨19,1,320⟩ ⟨83,0,320⟩ :=
    joinA (proofBox cell11) region76
  have region78 : Empty4 19 83 ⟨3,31,1220⟩ ⟨5,15,552⟩ ⟨19,0,320⟩ ⟨83,0,320⟩ :=
    joinJ (proofBox cell10) region77
  have region79 : Empty4 19 83 ⟨3,31,1220⟩ ⟨5,7,552⟩ ⟨19,0,320⟩ ⟨83,0,320⟩ :=
    joinB (proofBox cell9) region78
  have region80 : Empty4 19 83 ⟨3,15,1220⟩ ⟨5,7,552⟩ ⟨19,0,320⟩ ⟨83,0,320⟩ :=
    joinA (proofBox cell8) region79
  have region81 : Empty4 19 83 ⟨3,15,1220⟩ ⟨5,3,552⟩ ⟨19,0,320⟩ ⟨83,0,320⟩ :=
    joinB (proofBox cell7) region80
  have region82 : Empty4 19 83 ⟨3,7,1220⟩ ⟨5,3,552⟩ ⟨19,0,320⟩ ⟨83,0,320⟩ :=
    joinA (proofBox cell6) region81
  have region83 : Empty4 19 83 ⟨3,7,1220⟩ ⟨5,1,552⟩ ⟨19,0,320⟩ ⟨83,0,320⟩ :=
    joinB (proofBox cell5) region82
  have region84 : Empty4 19 83 ⟨3,3,1220⟩ ⟨5,1,552⟩ ⟨19,0,320⟩ ⟨83,0,320⟩ :=
    joinA (proofBox cell4) region83
  have region85 : Empty4 19 83 ⟨3,3,1220⟩ ⟨5,0,552⟩ ⟨19,0,320⟩ ⟨83,0,320⟩ :=
    joinB (proofBox cell3) region84
  have region86 : Empty4 19 83 ⟨3,1,1220⟩ ⟨5,0,552⟩ ⟨19,0,320⟩ ⟨83,0,320⟩ :=
    joinA (proofBox cell2) region85
  have region87 : Empty4 19 83 ⟨3,0,1220⟩ ⟨5,0,552⟩ ⟨19,0,320⟩ ⟨83,0,320⟩ :=
    joinA (proofBox cell1) region86
  exact complete h (by decide) u (@region87)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks89 {q : ℕ} (gt : 89 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 89 q = true := by
  have cert97 : tightAll 19 89 97 = true := by decide +kernel
  have cert101 : tightAll 19 89 101 = true := by decide +kernel
  have cert103 : tightAll 19 89 103 = true := by decide +kernel
  have cert107 : tightAll 19 89 107 = true := by decide +kernel
  have cert109 : tightAll 19 89 109 = true := by decide +kernel
  have cert113 : tightAll 19 89 113 = true := by decide +kernel
  have cert127 : tightAll 19 89 127 = true := by decide +kernel
  have cert131 : tightAll 19 89 131 = true := by decide +kernel
  have cert137 : tightAll 19 89 137 = true := by decide +kernel
  have cert139 : tightAll 19 89 139 = true := by decide +kernel
  have cert149 : tightAll 19 89 149 = true := by decide +kernel
  have cert151 : tightAll 19 89 151 = true := by decide +kernel
  have cert157 : tightAll 19 89 157 = true := by decide +kernel
  have cert163 : tightAll 19 89 163 = true := by decide +kernel
  have cert167 : tightAll 19 89 167 = true := by decide +kernel
  have cert173 : tightAll 19 89 173 = true := by decide +kernel
  have cert179 : tightAll 19 89 179 = true := by decide +kernel
  have cert181 : tightAll 19 89 181 = true := by decide +kernel
  have cert191 : tightAll 19 89 191 = true := by decide +kernel
  have cert193 : tightAll 19 89 193 = true := by decide +kernel
  have cert197 : tightAll 19 89 197 = true := by decide +kernel
  have cert199 : tightAll 19 89 199 = true := by decide +kernel
  have cert211 : tightAll 19 89 211 = true := by decide +kernel
  have cert223 : tightAll 19 89 223 = true := by decide +kernel
  have cert227 : tightAll 19 89 227 = true := by decide +kernel
  have cert229 : tightAll 19 89 229 = true := by decide +kernel
  have cert233 : tightAll 19 89 233 = true := by decide +kernel
  have cert239 : tightAll 19 89 239 = true := by decide +kernel
  have cert241 : tightAll 19 89 241 = true := by decide +kernel
  have cert251 : tightAll 19 89 251 = true := by decide +kernel
  have cert257 : tightAll 19 89 257 = true := by decide +kernel
  have cert263 : tightAll 19 89 263 = true := by decide +kernel
  have cert269 : tightAll 19 89 269 = true := by decide +kernel
  have cert271 : tightAll 19 89 271 = true := by decide +kernel
  have cert277 : tightAll 19 89 277 = true := by decide +kernel
  have cert281 : tightAll 19 89 281 = true := by decide +kernel
  have cert283 : tightAll 19 89 283 = true := by decide +kernel
  have cert293 : tightAll 19 89 293 = true := by decide +kernel
  have cert307 : tightAll 19 89 307 = true := by decide +kernel
  have cert311 : tightAll 19 89 311 = true := by decide +kernel
  have cert313 : tightAll 19 89 313 = true := by decide +kernel
  have cert317 : tightAll 19 89 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 89 < i.val → i.val.Prime → i.val ∈ [97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert97
  · exact cert101
  · exact cert103
  · exact cert107
  · exact cert109
  · exact cert113
  · exact cert127
  · exact cert131
  · exact cert137
  · exact cert139
  · exact cert149
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude89 {q a b j i f : ℕ} (h : Situation 19 89 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks89 h.pq h.q0 u)
  have cell1 : checkedBox 19 89 0 1220 0 552 0 320 0 320 = true := by decide +kernel
  exact complete h (by decide) u (proofBox cell1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks97 {q : ℕ} (gt : 97 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 97 q = true := by
  have cert101 : tightAll 19 97 101 = true := by decide +kernel
  have cert103 : tightAll 19 97 103 = true := by decide +kernel
  have cert107 : tightAll 19 97 107 = true := by decide +kernel
  have cert109 : tightAll 19 97 109 = true := by decide +kernel
  have cert113 : tightAll 19 97 113 = true := by decide +kernel
  have cert127 : tightAll 19 97 127 = true := by decide +kernel
  have cert131 : tightAll 19 97 131 = true := by decide +kernel
  have cert137 : tightAll 19 97 137 = true := by decide +kernel
  have cert139 : tightAll 19 97 139 = true := by decide +kernel
  have cert149 : tightAll 19 97 149 = true := by decide +kernel
  have cert151 : tightAll 19 97 151 = true := by decide +kernel
  have cert157 : tightAll 19 97 157 = true := by decide +kernel
  have cert163 : tightAll 19 97 163 = true := by decide +kernel
  have cert167 : tightAll 19 97 167 = true := by decide +kernel
  have cert173 : tightAll 19 97 173 = true := by decide +kernel
  have cert179 : tightAll 19 97 179 = true := by decide +kernel
  have cert181 : tightAll 19 97 181 = true := by decide +kernel
  have cert191 : tightAll 19 97 191 = true := by decide +kernel
  have cert193 : tightAll 19 97 193 = true := by decide +kernel
  have cert197 : tightAll 19 97 197 = true := by decide +kernel
  have cert199 : tightAll 19 97 199 = true := by decide +kernel
  have cert211 : tightAll 19 97 211 = true := by decide +kernel
  have cert223 : tightAll 19 97 223 = true := by decide +kernel
  have cert227 : tightAll 19 97 227 = true := by decide +kernel
  have cert229 : tightAll 19 97 229 = true := by decide +kernel
  have cert233 : tightAll 19 97 233 = true := by decide +kernel
  have cert239 : tightAll 19 97 239 = true := by decide +kernel
  have cert241 : tightAll 19 97 241 = true := by decide +kernel
  have cert251 : tightAll 19 97 251 = true := by decide +kernel
  have cert257 : tightAll 19 97 257 = true := by decide +kernel
  have cert263 : tightAll 19 97 263 = true := by decide +kernel
  have cert269 : tightAll 19 97 269 = true := by decide +kernel
  have cert271 : tightAll 19 97 271 = true := by decide +kernel
  have cert277 : tightAll 19 97 277 = true := by decide +kernel
  have cert281 : tightAll 19 97 281 = true := by decide +kernel
  have cert283 : tightAll 19 97 283 = true := by decide +kernel
  have cert293 : tightAll 19 97 293 = true := by decide +kernel
  have cert307 : tightAll 19 97 307 = true := by decide +kernel
  have cert311 : tightAll 19 97 311 = true := by decide +kernel
  have cert313 : tightAll 19 97 313 = true := by decide +kernel
  have cert317 : tightAll 19 97 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 97 < i.val → i.val.Prime → i.val ∈ [101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert101
  · exact cert103
  · exact cert107
  · exact cert109
  · exact cert113
  · exact cert127
  · exact cert131
  · exact cert137
  · exact cert139
  · exact cert149
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude97 {q a b j i f : ℕ} (h : Situation 19 97 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks97 h.pq h.q0 u)
  have cell1 : checkedBox 19 97 0 1220 0 552 0 320 0 320 = true := by decide +kernel
  exact complete h (by decide) u (proofBox cell1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks101 {q : ℕ} (gt : 101 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 101 q = true := by
  have cert103 : tightAll 19 101 103 = true := by decide +kernel
  have cert107 : tightAll 19 101 107 = true := by decide +kernel
  have cert109 : tightAll 19 101 109 = true := by decide +kernel
  have cert113 : tightAll 19 101 113 = true := by decide +kernel
  have cert127 : tightAll 19 101 127 = true := by decide +kernel
  have cert131 : tightAll 19 101 131 = true := by decide +kernel
  have cert137 : tightAll 19 101 137 = true := by decide +kernel
  have cert139 : tightAll 19 101 139 = true := by decide +kernel
  have cert149 : tightAll 19 101 149 = true := by decide +kernel
  have cert151 : tightAll 19 101 151 = true := by decide +kernel
  have cert157 : tightAll 19 101 157 = true := by decide +kernel
  have cert163 : tightAll 19 101 163 = true := by decide +kernel
  have cert167 : tightAll 19 101 167 = true := by decide +kernel
  have cert173 : tightAll 19 101 173 = true := by decide +kernel
  have cert179 : tightAll 19 101 179 = true := by decide +kernel
  have cert181 : tightAll 19 101 181 = true := by decide +kernel
  have cert191 : tightAll 19 101 191 = true := by decide +kernel
  have cert193 : tightAll 19 101 193 = true := by decide +kernel
  have cert197 : tightAll 19 101 197 = true := by decide +kernel
  have cert199 : tightAll 19 101 199 = true := by decide +kernel
  have cert211 : tightAll 19 101 211 = true := by decide +kernel
  have cert223 : tightAll 19 101 223 = true := by decide +kernel
  have cert227 : tightAll 19 101 227 = true := by decide +kernel
  have cert229 : tightAll 19 101 229 = true := by decide +kernel
  have cert233 : tightAll 19 101 233 = true := by decide +kernel
  have cert239 : tightAll 19 101 239 = true := by decide +kernel
  have cert241 : tightAll 19 101 241 = true := by decide +kernel
  have cert251 : tightAll 19 101 251 = true := by decide +kernel
  have cert257 : tightAll 19 101 257 = true := by decide +kernel
  have cert263 : tightAll 19 101 263 = true := by decide +kernel
  have cert269 : tightAll 19 101 269 = true := by decide +kernel
  have cert271 : tightAll 19 101 271 = true := by decide +kernel
  have cert277 : tightAll 19 101 277 = true := by decide +kernel
  have cert281 : tightAll 19 101 281 = true := by decide +kernel
  have cert283 : tightAll 19 101 283 = true := by decide +kernel
  have cert293 : tightAll 19 101 293 = true := by decide +kernel
  have cert307 : tightAll 19 101 307 = true := by decide +kernel
  have cert311 : tightAll 19 101 311 = true := by decide +kernel
  have cert313 : tightAll 19 101 313 = true := by decide +kernel
  have cert317 : tightAll 19 101 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 101 < i.val → i.val.Prime → i.val ∈ [103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert103
  · exact cert107
  · exact cert109
  · exact cert113
  · exact cert127
  · exact cert131
  · exact cert137
  · exact cert139
  · exact cert149
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude101 {q a b j i f : ℕ} (h : Situation 19 101 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks101 h.pq h.q0 u)
  have cell1 : checkedBox 19 101 0 1220 0 552 0 320 0 320 = true := by decide +kernel
  exact complete h (by decide) u (proofBox cell1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks103 {q : ℕ} (gt : 103 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 103 q = true := by
  have cert107 : tightAll 19 103 107 = true := by decide +kernel
  have cert109 : tightAll 19 103 109 = true := by decide +kernel
  have cert113 : tightAll 19 103 113 = true := by decide +kernel
  have cert127 : tightAll 19 103 127 = true := by decide +kernel
  have cert131 : tightAll 19 103 131 = true := by decide +kernel
  have cert137 : tightAll 19 103 137 = true := by decide +kernel
  have cert139 : tightAll 19 103 139 = true := by decide +kernel
  have cert149 : tightAll 19 103 149 = true := by decide +kernel
  have cert151 : tightAll 19 103 151 = true := by decide +kernel
  have cert157 : tightAll 19 103 157 = true := by decide +kernel
  have cert163 : tightAll 19 103 163 = true := by decide +kernel
  have cert167 : tightAll 19 103 167 = true := by decide +kernel
  have cert173 : tightAll 19 103 173 = true := by decide +kernel
  have cert179 : tightAll 19 103 179 = true := by decide +kernel
  have cert181 : tightAll 19 103 181 = true := by decide +kernel
  have cert191 : tightAll 19 103 191 = true := by decide +kernel
  have cert193 : tightAll 19 103 193 = true := by decide +kernel
  have cert197 : tightAll 19 103 197 = true := by decide +kernel
  have cert199 : tightAll 19 103 199 = true := by decide +kernel
  have cert211 : tightAll 19 103 211 = true := by decide +kernel
  have cert223 : tightAll 19 103 223 = true := by decide +kernel
  have cert227 : tightAll 19 103 227 = true := by decide +kernel
  have cert229 : tightAll 19 103 229 = true := by decide +kernel
  have cert233 : tightAll 19 103 233 = true := by decide +kernel
  have cert239 : tightAll 19 103 239 = true := by decide +kernel
  have cert241 : tightAll 19 103 241 = true := by decide +kernel
  have cert251 : tightAll 19 103 251 = true := by decide +kernel
  have cert257 : tightAll 19 103 257 = true := by decide +kernel
  have cert263 : tightAll 19 103 263 = true := by decide +kernel
  have cert269 : tightAll 19 103 269 = true := by decide +kernel
  have cert271 : tightAll 19 103 271 = true := by decide +kernel
  have cert277 : tightAll 19 103 277 = true := by decide +kernel
  have cert281 : tightAll 19 103 281 = true := by decide +kernel
  have cert283 : tightAll 19 103 283 = true := by decide +kernel
  have cert293 : tightAll 19 103 293 = true := by decide +kernel
  have cert307 : tightAll 19 103 307 = true := by decide +kernel
  have cert311 : tightAll 19 103 311 = true := by decide +kernel
  have cert313 : tightAll 19 103 313 = true := by decide +kernel
  have cert317 : tightAll 19 103 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 103 < i.val → i.val.Prime → i.val ∈ [107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert107
  · exact cert109
  · exact cert113
  · exact cert127
  · exact cert131
  · exact cert137
  · exact cert139
  · exact cert149
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude103 {q a b j i f : ℕ} (h : Situation 19 103 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks103 h.pq h.q0 u)
  have cell1 : checkedBox 19 103 0 1220 0 552 0 320 0 320 = true := by decide +kernel
  exact complete h (by decide) u (proofBox cell1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks107 {q : ℕ} (gt : 107 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 107 q = true := by
  have cert109 : tightAll 19 107 109 = true := by decide +kernel
  have cert113 : tightAll 19 107 113 = true := by decide +kernel
  have cert127 : tightAll 19 107 127 = true := by decide +kernel
  have cert131 : tightAll 19 107 131 = true := by decide +kernel
  have cert137 : tightAll 19 107 137 = true := by decide +kernel
  have cert139 : tightAll 19 107 139 = true := by decide +kernel
  have cert149 : tightAll 19 107 149 = true := by decide +kernel
  have cert151 : tightAll 19 107 151 = true := by decide +kernel
  have cert157 : tightAll 19 107 157 = true := by decide +kernel
  have cert163 : tightAll 19 107 163 = true := by decide +kernel
  have cert167 : tightAll 19 107 167 = true := by decide +kernel
  have cert173 : tightAll 19 107 173 = true := by decide +kernel
  have cert179 : tightAll 19 107 179 = true := by decide +kernel
  have cert181 : tightAll 19 107 181 = true := by decide +kernel
  have cert191 : tightAll 19 107 191 = true := by decide +kernel
  have cert193 : tightAll 19 107 193 = true := by decide +kernel
  have cert197 : tightAll 19 107 197 = true := by decide +kernel
  have cert199 : tightAll 19 107 199 = true := by decide +kernel
  have cert211 : tightAll 19 107 211 = true := by decide +kernel
  have cert223 : tightAll 19 107 223 = true := by decide +kernel
  have cert227 : tightAll 19 107 227 = true := by decide +kernel
  have cert229 : tightAll 19 107 229 = true := by decide +kernel
  have cert233 : tightAll 19 107 233 = true := by decide +kernel
  have cert239 : tightAll 19 107 239 = true := by decide +kernel
  have cert241 : tightAll 19 107 241 = true := by decide +kernel
  have cert251 : tightAll 19 107 251 = true := by decide +kernel
  have cert257 : tightAll 19 107 257 = true := by decide +kernel
  have cert263 : tightAll 19 107 263 = true := by decide +kernel
  have cert269 : tightAll 19 107 269 = true := by decide +kernel
  have cert271 : tightAll 19 107 271 = true := by decide +kernel
  have cert277 : tightAll 19 107 277 = true := by decide +kernel
  have cert281 : tightAll 19 107 281 = true := by decide +kernel
  have cert283 : tightAll 19 107 283 = true := by decide +kernel
  have cert293 : tightAll 19 107 293 = true := by decide +kernel
  have cert307 : tightAll 19 107 307 = true := by decide +kernel
  have cert311 : tightAll 19 107 311 = true := by decide +kernel
  have cert313 : tightAll 19 107 313 = true := by decide +kernel
  have cert317 : tightAll 19 107 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 107 < i.val → i.val.Prime → i.val ∈ [109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert109
  · exact cert113
  · exact cert127
  · exact cert131
  · exact cert137
  · exact cert139
  · exact cert149
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude107 {q a b j i f : ℕ} (h : Situation 19 107 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks107 h.pq h.q0 u)
  have cell1 : checkedBox 19 107 0 1220 0 552 0 320 0 320 = true := by decide +kernel
  exact complete h (by decide) u (proofBox cell1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks109 {q : ℕ} (gt : 109 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 109 q = true := by
  have cert113 : tightAll 19 109 113 = true := by decide +kernel
  have cert127 : tightAll 19 109 127 = true := by decide +kernel
  have cert131 : tightAll 19 109 131 = true := by decide +kernel
  have cert137 : tightAll 19 109 137 = true := by decide +kernel
  have cert139 : tightAll 19 109 139 = true := by decide +kernel
  have cert149 : tightAll 19 109 149 = true := by decide +kernel
  have cert151 : tightAll 19 109 151 = true := by decide +kernel
  have cert157 : tightAll 19 109 157 = true := by decide +kernel
  have cert163 : tightAll 19 109 163 = true := by decide +kernel
  have cert167 : tightAll 19 109 167 = true := by decide +kernel
  have cert173 : tightAll 19 109 173 = true := by decide +kernel
  have cert179 : tightAll 19 109 179 = true := by decide +kernel
  have cert181 : tightAll 19 109 181 = true := by decide +kernel
  have cert191 : tightAll 19 109 191 = true := by decide +kernel
  have cert193 : tightAll 19 109 193 = true := by decide +kernel
  have cert197 : tightAll 19 109 197 = true := by decide +kernel
  have cert199 : tightAll 19 109 199 = true := by decide +kernel
  have cert211 : tightAll 19 109 211 = true := by decide +kernel
  have cert223 : tightAll 19 109 223 = true := by decide +kernel
  have cert227 : tightAll 19 109 227 = true := by decide +kernel
  have cert229 : tightAll 19 109 229 = true := by decide +kernel
  have cert233 : tightAll 19 109 233 = true := by decide +kernel
  have cert239 : tightAll 19 109 239 = true := by decide +kernel
  have cert241 : tightAll 19 109 241 = true := by decide +kernel
  have cert251 : tightAll 19 109 251 = true := by decide +kernel
  have cert257 : tightAll 19 109 257 = true := by decide +kernel
  have cert263 : tightAll 19 109 263 = true := by decide +kernel
  have cert269 : tightAll 19 109 269 = true := by decide +kernel
  have cert271 : tightAll 19 109 271 = true := by decide +kernel
  have cert277 : tightAll 19 109 277 = true := by decide +kernel
  have cert281 : tightAll 19 109 281 = true := by decide +kernel
  have cert283 : tightAll 19 109 283 = true := by decide +kernel
  have cert293 : tightAll 19 109 293 = true := by decide +kernel
  have cert307 : tightAll 19 109 307 = true := by decide +kernel
  have cert311 : tightAll 19 109 311 = true := by decide +kernel
  have cert313 : tightAll 19 109 313 = true := by decide +kernel
  have cert317 : tightAll 19 109 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 109 < i.val → i.val.Prime → i.val ∈ [113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert113
  · exact cert127
  · exact cert131
  · exact cert137
  · exact cert139
  · exact cert149
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude109 {q a b j i f : ℕ} (h : Situation 19 109 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks109 h.pq h.q0 u)
  have cell1 : checkedBox 19 109 0 1220 0 552 0 320 0 320 = true := by decide +kernel
  exact complete h (by decide) u (proofBox cell1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks113 {q : ℕ} (gt : 113 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 113 q = true := by
  have cert127 : tightAll 19 113 127 = true := by decide +kernel
  have cert131 : tightAll 19 113 131 = true := by decide +kernel
  have cert137 : tightAll 19 113 137 = true := by decide +kernel
  have cert139 : tightAll 19 113 139 = true := by decide +kernel
  have cert149 : tightAll 19 113 149 = true := by decide +kernel
  have cert151 : tightAll 19 113 151 = true := by decide +kernel
  have cert157 : tightAll 19 113 157 = true := by decide +kernel
  have cert163 : tightAll 19 113 163 = true := by decide +kernel
  have cert167 : tightAll 19 113 167 = true := by decide +kernel
  have cert173 : tightAll 19 113 173 = true := by decide +kernel
  have cert179 : tightAll 19 113 179 = true := by decide +kernel
  have cert181 : tightAll 19 113 181 = true := by decide +kernel
  have cert191 : tightAll 19 113 191 = true := by decide +kernel
  have cert193 : tightAll 19 113 193 = true := by decide +kernel
  have cert197 : tightAll 19 113 197 = true := by decide +kernel
  have cert199 : tightAll 19 113 199 = true := by decide +kernel
  have cert211 : tightAll 19 113 211 = true := by decide +kernel
  have cert223 : tightAll 19 113 223 = true := by decide +kernel
  have cert227 : tightAll 19 113 227 = true := by decide +kernel
  have cert229 : tightAll 19 113 229 = true := by decide +kernel
  have cert233 : tightAll 19 113 233 = true := by decide +kernel
  have cert239 : tightAll 19 113 239 = true := by decide +kernel
  have cert241 : tightAll 19 113 241 = true := by decide +kernel
  have cert251 : tightAll 19 113 251 = true := by decide +kernel
  have cert257 : tightAll 19 113 257 = true := by decide +kernel
  have cert263 : tightAll 19 113 263 = true := by decide +kernel
  have cert269 : tightAll 19 113 269 = true := by decide +kernel
  have cert271 : tightAll 19 113 271 = true := by decide +kernel
  have cert277 : tightAll 19 113 277 = true := by decide +kernel
  have cert281 : tightAll 19 113 281 = true := by decide +kernel
  have cert283 : tightAll 19 113 283 = true := by decide +kernel
  have cert293 : tightAll 19 113 293 = true := by decide +kernel
  have cert307 : tightAll 19 113 307 = true := by decide +kernel
  have cert311 : tightAll 19 113 311 = true := by decide +kernel
  have cert313 : tightAll 19 113 313 = true := by decide +kernel
  have cert317 : tightAll 19 113 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 113 < i.val → i.val.Prime → i.val ∈ [127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert127
  · exact cert131
  · exact cert137
  · exact cert139
  · exact cert149
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude113 {q a b j i f : ℕ} (h : Situation 19 113 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks113 h.pq h.q0 u)
  have cell1 : checkedBox 19 113 0 1220 0 552 0 320 0 320 = true := by decide +kernel
  exact complete h (by decide) u (proofBox cell1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks127 {q : ℕ} (gt : 127 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 127 q = true := by
  have cert131 : tightAll 19 127 131 = true := by decide +kernel
  have cert137 : tightAll 19 127 137 = true := by decide +kernel
  have cert139 : tightAll 19 127 139 = true := by decide +kernel
  have cert149 : tightAll 19 127 149 = true := by decide +kernel
  have cert151 : tightAll 19 127 151 = true := by decide +kernel
  have cert157 : tightAll 19 127 157 = true := by decide +kernel
  have cert163 : tightAll 19 127 163 = true := by decide +kernel
  have cert167 : tightAll 19 127 167 = true := by decide +kernel
  have cert173 : tightAll 19 127 173 = true := by decide +kernel
  have cert179 : tightAll 19 127 179 = true := by decide +kernel
  have cert181 : tightAll 19 127 181 = true := by decide +kernel
  have cert191 : tightAll 19 127 191 = true := by decide +kernel
  have cert193 : tightAll 19 127 193 = true := by decide +kernel
  have cert197 : tightAll 19 127 197 = true := by decide +kernel
  have cert199 : tightAll 19 127 199 = true := by decide +kernel
  have cert211 : tightAll 19 127 211 = true := by decide +kernel
  have cert223 : tightAll 19 127 223 = true := by decide +kernel
  have cert227 : tightAll 19 127 227 = true := by decide +kernel
  have cert229 : tightAll 19 127 229 = true := by decide +kernel
  have cert233 : tightAll 19 127 233 = true := by decide +kernel
  have cert239 : tightAll 19 127 239 = true := by decide +kernel
  have cert241 : tightAll 19 127 241 = true := by decide +kernel
  have cert251 : tightAll 19 127 251 = true := by decide +kernel
  have cert257 : tightAll 19 127 257 = true := by decide +kernel
  have cert263 : tightAll 19 127 263 = true := by decide +kernel
  have cert269 : tightAll 19 127 269 = true := by decide +kernel
  have cert271 : tightAll 19 127 271 = true := by decide +kernel
  have cert277 : tightAll 19 127 277 = true := by decide +kernel
  have cert281 : tightAll 19 127 281 = true := by decide +kernel
  have cert283 : tightAll 19 127 283 = true := by decide +kernel
  have cert293 : tightAll 19 127 293 = true := by decide +kernel
  have cert307 : tightAll 19 127 307 = true := by decide +kernel
  have cert311 : tightAll 19 127 311 = true := by decide +kernel
  have cert313 : tightAll 19 127 313 = true := by decide +kernel
  have cert317 : tightAll 19 127 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 127 < i.val → i.val.Prime → i.val ∈ [131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert131
  · exact cert137
  · exact cert139
  · exact cert149
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude127 {q a b j i f : ℕ} (h : Situation 19 127 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks127 h.pq h.q0 u)
  have cell1 : checkedBox 19 127 0 1220 0 552 0 320 0 320 = true := by decide +kernel
  exact complete h (by decide) u (proofBox cell1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks131 {q : ℕ} (gt : 131 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 131 q = true := by
  have cert137 : tightAll 19 131 137 = true := by decide +kernel
  have cert139 : tightAll 19 131 139 = true := by decide +kernel
  have cert149 : tightAll 19 131 149 = true := by decide +kernel
  have cert151 : tightAll 19 131 151 = true := by decide +kernel
  have cert157 : tightAll 19 131 157 = true := by decide +kernel
  have cert163 : tightAll 19 131 163 = true := by decide +kernel
  have cert167 : tightAll 19 131 167 = true := by decide +kernel
  have cert173 : tightAll 19 131 173 = true := by decide +kernel
  have cert179 : tightAll 19 131 179 = true := by decide +kernel
  have cert181 : tightAll 19 131 181 = true := by decide +kernel
  have cert191 : tightAll 19 131 191 = true := by decide +kernel
  have cert193 : tightAll 19 131 193 = true := by decide +kernel
  have cert197 : tightAll 19 131 197 = true := by decide +kernel
  have cert199 : tightAll 19 131 199 = true := by decide +kernel
  have cert211 : tightAll 19 131 211 = true := by decide +kernel
  have cert223 : tightAll 19 131 223 = true := by decide +kernel
  have cert227 : tightAll 19 131 227 = true := by decide +kernel
  have cert229 : tightAll 19 131 229 = true := by decide +kernel
  have cert233 : tightAll 19 131 233 = true := by decide +kernel
  have cert239 : tightAll 19 131 239 = true := by decide +kernel
  have cert241 : tightAll 19 131 241 = true := by decide +kernel
  have cert251 : tightAll 19 131 251 = true := by decide +kernel
  have cert257 : tightAll 19 131 257 = true := by decide +kernel
  have cert263 : tightAll 19 131 263 = true := by decide +kernel
  have cert269 : tightAll 19 131 269 = true := by decide +kernel
  have cert271 : tightAll 19 131 271 = true := by decide +kernel
  have cert277 : tightAll 19 131 277 = true := by decide +kernel
  have cert281 : tightAll 19 131 281 = true := by decide +kernel
  have cert283 : tightAll 19 131 283 = true := by decide +kernel
  have cert293 : tightAll 19 131 293 = true := by decide +kernel
  have cert307 : tightAll 19 131 307 = true := by decide +kernel
  have cert311 : tightAll 19 131 311 = true := by decide +kernel
  have cert313 : tightAll 19 131 313 = true := by decide +kernel
  have cert317 : tightAll 19 131 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 131 < i.val → i.val.Prime → i.val ∈ [137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert137
  · exact cert139
  · exact cert149
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude131 {q a b j i f : ℕ} (h : Situation 19 131 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks131 h.pq h.q0 u)
  have cell1 : checkedBox 19 131 0 1220 0 552 0 320 0 320 = true := by decide +kernel
  exact complete h (by decide) u (proofBox cell1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks137 {q : ℕ} (gt : 137 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 137 q = true := by
  have cert139 : tightAll 19 137 139 = true := by decide +kernel
  have cert149 : tightAll 19 137 149 = true := by decide +kernel
  have cert151 : tightAll 19 137 151 = true := by decide +kernel
  have cert157 : tightAll 19 137 157 = true := by decide +kernel
  have cert163 : tightAll 19 137 163 = true := by decide +kernel
  have cert167 : tightAll 19 137 167 = true := by decide +kernel
  have cert173 : tightAll 19 137 173 = true := by decide +kernel
  have cert179 : tightAll 19 137 179 = true := by decide +kernel
  have cert181 : tightAll 19 137 181 = true := by decide +kernel
  have cert191 : tightAll 19 137 191 = true := by decide +kernel
  have cert193 : tightAll 19 137 193 = true := by decide +kernel
  have cert197 : tightAll 19 137 197 = true := by decide +kernel
  have cert199 : tightAll 19 137 199 = true := by decide +kernel
  have cert211 : tightAll 19 137 211 = true := by decide +kernel
  have cert223 : tightAll 19 137 223 = true := by decide +kernel
  have cert227 : tightAll 19 137 227 = true := by decide +kernel
  have cert229 : tightAll 19 137 229 = true := by decide +kernel
  have cert233 : tightAll 19 137 233 = true := by decide +kernel
  have cert239 : tightAll 19 137 239 = true := by decide +kernel
  have cert241 : tightAll 19 137 241 = true := by decide +kernel
  have cert251 : tightAll 19 137 251 = true := by decide +kernel
  have cert257 : tightAll 19 137 257 = true := by decide +kernel
  have cert263 : tightAll 19 137 263 = true := by decide +kernel
  have cert269 : tightAll 19 137 269 = true := by decide +kernel
  have cert271 : tightAll 19 137 271 = true := by decide +kernel
  have cert277 : tightAll 19 137 277 = true := by decide +kernel
  have cert281 : tightAll 19 137 281 = true := by decide +kernel
  have cert283 : tightAll 19 137 283 = true := by decide +kernel
  have cert293 : tightAll 19 137 293 = true := by decide +kernel
  have cert307 : tightAll 19 137 307 = true := by decide +kernel
  have cert311 : tightAll 19 137 311 = true := by decide +kernel
  have cert313 : tightAll 19 137 313 = true := by decide +kernel
  have cert317 : tightAll 19 137 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 137 < i.val → i.val.Prime → i.val ∈ [139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert139
  · exact cert149
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude137 {q a b j i f : ℕ} (h : Situation 19 137 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks137 h.pq h.q0 u)
  have cell1 : checkedBox 19 137 0 1220 0 552 0 320 0 320 = true := by decide +kernel
  exact complete h (by decide) u (proofBox cell1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks139 {q : ℕ} (gt : 139 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 139 q = true := by
  have cert149 : tightAll 19 139 149 = true := by decide +kernel
  have cert151 : tightAll 19 139 151 = true := by decide +kernel
  have cert157 : tightAll 19 139 157 = true := by decide +kernel
  have cert163 : tightAll 19 139 163 = true := by decide +kernel
  have cert167 : tightAll 19 139 167 = true := by decide +kernel
  have cert173 : tightAll 19 139 173 = true := by decide +kernel
  have cert179 : tightAll 19 139 179 = true := by decide +kernel
  have cert181 : tightAll 19 139 181 = true := by decide +kernel
  have cert191 : tightAll 19 139 191 = true := by decide +kernel
  have cert193 : tightAll 19 139 193 = true := by decide +kernel
  have cert197 : tightAll 19 139 197 = true := by decide +kernel
  have cert199 : tightAll 19 139 199 = true := by decide +kernel
  have cert211 : tightAll 19 139 211 = true := by decide +kernel
  have cert223 : tightAll 19 139 223 = true := by decide +kernel
  have cert227 : tightAll 19 139 227 = true := by decide +kernel
  have cert229 : tightAll 19 139 229 = true := by decide +kernel
  have cert233 : tightAll 19 139 233 = true := by decide +kernel
  have cert239 : tightAll 19 139 239 = true := by decide +kernel
  have cert241 : tightAll 19 139 241 = true := by decide +kernel
  have cert251 : tightAll 19 139 251 = true := by decide +kernel
  have cert257 : tightAll 19 139 257 = true := by decide +kernel
  have cert263 : tightAll 19 139 263 = true := by decide +kernel
  have cert269 : tightAll 19 139 269 = true := by decide +kernel
  have cert271 : tightAll 19 139 271 = true := by decide +kernel
  have cert277 : tightAll 19 139 277 = true := by decide +kernel
  have cert281 : tightAll 19 139 281 = true := by decide +kernel
  have cert283 : tightAll 19 139 283 = true := by decide +kernel
  have cert293 : tightAll 19 139 293 = true := by decide +kernel
  have cert307 : tightAll 19 139 307 = true := by decide +kernel
  have cert311 : tightAll 19 139 311 = true := by decide +kernel
  have cert313 : tightAll 19 139 313 = true := by decide +kernel
  have cert317 : tightAll 19 139 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 139 < i.val → i.val.Prime → i.val ∈ [149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert149
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude139 {q a b j i f : ℕ} (h : Situation 19 139 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks139 h.pq h.q0 u)
  have cell1 : checkedBox 19 139 0 1220 0 552 0 320 0 320 = true := by decide +kernel
  exact complete h (by decide) u (proofBox cell1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks149 {q : ℕ} (gt : 149 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 149 q = true := by
  have cert151 : tightAll 19 149 151 = true := by decide +kernel
  have cert157 : tightAll 19 149 157 = true := by decide +kernel
  have cert163 : tightAll 19 149 163 = true := by decide +kernel
  have cert167 : tightAll 19 149 167 = true := by decide +kernel
  have cert173 : tightAll 19 149 173 = true := by decide +kernel
  have cert179 : tightAll 19 149 179 = true := by decide +kernel
  have cert181 : tightAll 19 149 181 = true := by decide +kernel
  have cert191 : tightAll 19 149 191 = true := by decide +kernel
  have cert193 : tightAll 19 149 193 = true := by decide +kernel
  have cert197 : tightAll 19 149 197 = true := by decide +kernel
  have cert199 : tightAll 19 149 199 = true := by decide +kernel
  have cert211 : tightAll 19 149 211 = true := by decide +kernel
  have cert223 : tightAll 19 149 223 = true := by decide +kernel
  have cert227 : tightAll 19 149 227 = true := by decide +kernel
  have cert229 : tightAll 19 149 229 = true := by decide +kernel
  have cert233 : tightAll 19 149 233 = true := by decide +kernel
  have cert239 : tightAll 19 149 239 = true := by decide +kernel
  have cert241 : tightAll 19 149 241 = true := by decide +kernel
  have cert251 : tightAll 19 149 251 = true := by decide +kernel
  have cert257 : tightAll 19 149 257 = true := by decide +kernel
  have cert263 : tightAll 19 149 263 = true := by decide +kernel
  have cert269 : tightAll 19 149 269 = true := by decide +kernel
  have cert271 : tightAll 19 149 271 = true := by decide +kernel
  have cert277 : tightAll 19 149 277 = true := by decide +kernel
  have cert281 : tightAll 19 149 281 = true := by decide +kernel
  have cert283 : tightAll 19 149 283 = true := by decide +kernel
  have cert293 : tightAll 19 149 293 = true := by decide +kernel
  have cert307 : tightAll 19 149 307 = true := by decide +kernel
  have cert311 : tightAll 19 149 311 = true := by decide +kernel
  have cert313 : tightAll 19 149 313 = true := by decide +kernel
  have cert317 : tightAll 19 149 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 149 < i.val → i.val.Prime → i.val ∈ [151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert151
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude149 {q a b j i f : ℕ} (h : Situation 19 149 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks149 h.pq h.q0 u)
  have cell1 : checkedBox 19 149 0 1220 0 552 0 320 0 320 = true := by decide +kernel
  exact complete h (by decide) u (proofBox cell1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem earlyChecks151 {q : ℕ} (gt : 151 < q) (qp : q.Prime) (lt : q < 320) :
    tightAll 19 151 q = true := by
  have cert157 : tightAll 19 151 157 = true := by decide +kernel
  have cert163 : tightAll 19 151 163 = true := by decide +kernel
  have cert167 : tightAll 19 151 167 = true := by decide +kernel
  have cert173 : tightAll 19 151 173 = true := by decide +kernel
  have cert179 : tightAll 19 151 179 = true := by decide +kernel
  have cert181 : tightAll 19 151 181 = true := by decide +kernel
  have cert191 : tightAll 19 151 191 = true := by decide +kernel
  have cert193 : tightAll 19 151 193 = true := by decide +kernel
  have cert197 : tightAll 19 151 197 = true := by decide +kernel
  have cert199 : tightAll 19 151 199 = true := by decide +kernel
  have cert211 : tightAll 19 151 211 = true := by decide +kernel
  have cert223 : tightAll 19 151 223 = true := by decide +kernel
  have cert227 : tightAll 19 151 227 = true := by decide +kernel
  have cert229 : tightAll 19 151 229 = true := by decide +kernel
  have cert233 : tightAll 19 151 233 = true := by decide +kernel
  have cert239 : tightAll 19 151 239 = true := by decide +kernel
  have cert241 : tightAll 19 151 241 = true := by decide +kernel
  have cert251 : tightAll 19 151 251 = true := by decide +kernel
  have cert257 : tightAll 19 151 257 = true := by decide +kernel
  have cert263 : tightAll 19 151 263 = true := by decide +kernel
  have cert269 : tightAll 19 151 269 = true := by decide +kernel
  have cert271 : tightAll 19 151 271 = true := by decide +kernel
  have cert277 : tightAll 19 151 277 = true := by decide +kernel
  have cert281 : tightAll 19 151 281 = true := by decide +kernel
  have cert283 : tightAll 19 151 283 = true := by decide +kernel
  have cert293 : tightAll 19 151 293 = true := by decide +kernel
  have cert307 : tightAll 19 151 307 = true := by decide +kernel
  have cert311 : tightAll 19 151 311 = true := by decide +kernel
  have cert313 : tightAll 19 151 313 = true := by decide +kernel
  have cert317 : tightAll 19 151 317 = true := by decide +kernel
  have all : ∀ i : Fin 320, 151 < i.val → i.val.Prime → i.val ∈ [157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
    decide +kernel
  have one : q ∈ [157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := all ⟨q,lt⟩ gt qp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert157
  · exact cert163
  · exact cert167
  · exact cert173
  · exact cert179
  · exact cert181
  · exact cert191
  · exact cert193
  · exact cert197
  · exact cert199
  · exact cert211
  · exact cert223
  · exact cert227
  · exact cert229
  · exact cert233
  · exact cert239
  · exact cert241
  · exact cert251
  · exact cert257
  · exact cert263
  · exact cert269
  · exact cert271
  · exact cert277
  · exact cert281
  · exact cert283
  · exact cert293
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude151 {q a b j i f : ℕ} (h : Situation 19 151 q a b j i f) : False := by
  rcases lt_or_ge q 320 with u|u
  · exact sweepGood h (by decide) u (earlyChecks151 h.pq h.q0 u)
  have cell1 : checkedBox 19 151 0 1220 0 552 0 320 0 320 = true := by decide +kernel
  exact complete h (by decide) u (proofBox cell1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000000 in
theorem exclude {p q a b j i f : ℕ} (hp : 73 ≤ p) (lp : p ≤ 151)
    (h : Situation 19 p q a b j i f) : False := by
  have all : ∀ x : Fin 152, 73 ≤ x.val → x.val.Prime → x.val ∈ [73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151] := by
    decide +kernel
  have one : p ∈ [73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151] := all ⟨p,by omega⟩ hp h.p0
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude73 h
  · exact exclude79 h
  · exact exclude83 h
  · exact exclude89 h
  · exact exclude97 h
  · exact exclude101 h
  · exact exclude103 h
  · exact exclude107 h
  · exact exclude109 h
  · exact exclude113 h
  · exact exclude127 h
  · exact exclude131 h
  · exact exclude137 h
  · exact exclude139 h
  · exact exclude149 h
  · exact exclude151 h

end FiveSupport.ModFive

set_option maxRecDepth 12000 in
theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro p a b j i hp r lp M G S A B Z q candidate R L f _ _ rp pq pp ab al a4 bl b4 br
    jl j4 jr il i4 ir fl f4 fr mod8 size _ early _ _ bound slope' phase' res eq
  have qp := (Nat.mem_primeFactors.mp candidate).1
  have s := FiveSupport.setup19 (p:=p) (q:=q) (a:=a) (b:=b) (j:=j) (i:=i) (f:=f)
    rp pq pp qp ab al a4 bl b4 br jl j4 jr il i4 ir fl f4 fr mod8 size early bound res eq
  have lo : ∀ t : ℕ, 71 < t → t.Prime → 73 ≤ t := by
    intro t gt prime
    by_contra! lt
    have eq : t = 72 := by omega
    subst t
    exact (by decide : ¬ Nat.Prime 72) prime
  exact FiveSupport.ModFive.exclude (lo p hp pp) lp s
