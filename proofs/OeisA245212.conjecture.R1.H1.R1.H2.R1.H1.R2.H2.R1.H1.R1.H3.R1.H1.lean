import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1

-- Step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H3.R1
-- Credit: @a458312

/-
Exclude the twelve pairs of H1. A rank bound handles the unbounded
last prime for 13 and 19 and narrows each of the other prime ranges.
The remaining fixed supports admit a finite interval certificate.
All computations in the certificates are checked by the kernel.
-/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def Abundant (r p q : ℕ) : Prop :=
  8*(r-1)*(p-1)*(q-1)<7*r*p*q

lemma abundance_lower {r p q a b c : ℕ} (h : Abundant r p q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ar : a ≤ r) (bp : b ≤ p) (cq : c ≤ q) :
    Abundant a b c :=
  OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1.abundance_lower h ha hb hc ar bp cq

def Pair (r p : ℕ) : Prop :=
  (r=11 ∧ p ∈ [13,17,19,23,29,31,37,41,43,47]) ∨
  (r=13 ∧ p ∈ [17,19,23,29,31]) ∨
  (r=17 ∧ p ∈ [19,23])

def Unlimited (r p : ℕ) : Prop := (r=11 ∧ p≤23) ∨ (r=13 ∧ p≤19)

/- Local prime powers and the condition at the first power of 3. -/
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
  moment 3 (a+1)*moment 7 (b+1)*moment r (j+1)*moment p (i+1)*moment q (f+1)+
  geom 3 (a+1)*geom 7 (b+1)*geom r (j+1)*geom p (i+1)*geom q (f+1) =
  2*(scale 3 a*scale 7 b*scale r j*scale p i*scale q f)

lemma no_four {r p q b j i f : ℕ} (hr : 11 ≤ r) (hp : 13 ≤ p) (hq : 17 ≤ q)
    (hb : 8 ≤ b) (hj : 8 ≤ j) (hi : 8 ≤ i) (hf : 8 ≤ f) :
    ¬ Equation r p q 4 b j i f := by
  intro eq
  unfold Equation at eq
  rw [show moment 3 (4+1)=547 by decide +kernel,
      show geom 3 (4+1)=121 by decide +kernel,
      show scale 3 4=405 by decide +kernel] at eq
  have x := edge (by decide : 3 ≤ 7) le_rfl hb
  have y := edge (by decide : 3 ≤ 11) hr hj
  have z := edge (by decide : 3 ≤ 13) hp hi
  have t := edge (by decide : 3 ≤ 17) hq hf
  have m := Nat.mul_le_mul (Nat.mul_le_mul x.1 y.1) (Nat.mul_le_mul z.1 t.1)
  have g := Nat.mul_le_mul (Nat.mul_le_mul x.2 y.2) (Nat.mul_le_mul z.2 t.2)
  norm_num only [Nat.reduceSub] at m g
  have pos := Nat.mul_pos
    (Nat.mul_pos (scale_pos (by decide : 3 ≤ 7) b) (scale_pos (by omega : 3 ≤ r) j))
    (Nat.mul_pos (scale_pos (by omega : 3 ≤ p) i) (scale_pos (by omega : 3 ≤ q) f))
  linarith only [m,g,pos,eq]

def Grid (x e : ℕ) : Prop :=
  8 ≤ e ∧ 4 ∣ e ∧ (x=3 ∨ e%12=0 ∨ e%12=8 ∧ x%9≠7)

lemma initial_bounds {r p q a b j i f : ℕ} (hr : 11 ≤ r) (rp : r < p) (pq : p < q)
    (p0 : p.Prime) (q0 : q.Prime)
    (eq : Equation r p q a b j i f) (a0 : 0 < a) (a4 : 4 ∣ a)
    (gb : Grid 7 b) (gj : Grid r j) (gi : Grid p i) (gf : Grid q f) :
    Grid 3 a ∧ 12 ≤ b ∧ 12 ∣ b ∧ 13 ≤ p ∧ 17 ≤ q := by
  have n12 : p ≠ 12 := fun h => (by decide : ¬Nat.Prime 12) (h ▸ p0)
  have hp : 13 ≤ p := by omega
  have hq : 17 ≤ q := by
    by_contra! h
    have low : 14 ≤ q := by omega
    interval_cases q <;> norm_num at q0
  have n4 : a≠4 := by
    rintro rfl
    exact no_four hr hp hq gb.1 gj.1 gi.1 gf.1 eq
  have b12 : b%12=0 := by
    rcases gb.2.2 with z|z|z
    · contradiction
    · exact z
    exact (z.2 (by decide)).elim
  have bl := gb.1
  exact ⟨⟨by omega,a4,Or.inl rfl⟩,by omega,by omega,hp,hq⟩

/- Apply the threshold and divisor estimates proved in the parent reduction. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
lemma upper_denom {p : ℕ} (hp : 3 ≤ p) (e t : ℕ) :
    denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1)) :=
  OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1.upper_denom hp e t

lemma smaller {p t e : ℕ} (h : 3 ≤ p) :
    denom p e t ≤ ((e+1)*(p-1)^2)*(if p^e < t then p^e else 1) :=
  OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1.smaller h

def argument (r p q a b j i f : ℕ) := 3^a*7^b*r^j*p^i*q^f

def fiveTau (a b j i f : ℕ) := (a+1)*(b+1)*(j+1)*(i+1)*(f+1)

def price (r p a b j i f : ℕ) := 15*fiveTau a b j i f*(12*(r-1)*(p-1))^2

def Threshold (r p q a b j i f : ℕ) : Prop :=
  ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 7^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
    t ≤ 15*(denom 3 a t*(denom 7 b t*(denom r j t*(denom p i t*denom q f t))))

lemma tau_by_size {r p q a b j i f L : ℕ} (hr : 11 ≤ r) (hp : 13 ≤ p) (hq : 17 ≤ q)
    (h : argument r p q a b j i f < 2^L) :
    fiveTau a b j i f ≤ ((2*L+32)/5)^5/5040 :=
  OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1.tau_by_size hr hp hq h

/- Work directly with the bound in H1. -/
lemma pair_bounds {r p : ℕ} (h : Pair r p) :
    (r=11 ∧ p ≤ 47 ∧ p≠30) ∨ (r=13 ∧ p ≤ 31) ∨ (r=17 ∧ p ≤ 23) := by
  unfold Pair at h
  simp at h
  rcases h with ⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩
  · left
    refine ⟨rfl,?_⟩
    omega
  · right; left
    exact ⟨rfl,by omega⟩
  · right; right
    exact ⟨rfl,by omega⟩

lemma limited_price {r p q : ℕ} (h : Pair r p) (e : Abundant r p q)
    (_pq : p < q) (hb : q < 320) :
    (r-1)*(p-1)*(q-1) ≤ 89040 := by
  rcases pair_bounds h with ⟨rfl,t,n⟩|⟨rfl,t⟩|⟨rfl,t⟩
  · by_cases s : p ≤ 29
    · exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show p-1 ≤ 28 by omega))
        (show q-1 ≤ 318 by omega)).trans (by decide)
    have z : q<185 := by
      by_contra! a
      have c := abundance_lower e (by decide) (by decide) (by decide)
        le_rfl (show 31≤p by omega) a
      exact (by unfold Abundant;decide : ¬Abundant 11 31 185) c
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show p-1 ≤ 46 by omega))
      (show q-1 ≤ 183 by omega)).trans (by decide)
  · by_cases s : p ≤ 23
    · exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show p-1 ≤ 22 by omega))
        (show q-1 ≤ 318 by omega)).trans (by decide)
    have z : q<112 := by
      by_contra! a
      have c := abundance_lower e (by decide) (by decide) (by decide)
        le_rfl (show 23≤p by omega) a
      exact (by unfold Abundant;decide : ¬Abundant 13 23 112) c
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show p-1 ≤ 30 by omega))
      (show q-1 ≤ 110 by omega)).trans (by decide)
  by_cases s : p ≤ 18
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show p-1 ≤ 17 by omega))
      (show q-1 ≤ 318 by omega)).trans (by decide)
  have z : q<54 := by
    by_contra! a
    have c := abundance_lower e (by decide) (by decide) (by decide)
      le_rfl (show 19≤p by omega) a
    exact (by unfold Abundant;decide : ¬Abundant 17 19 54) c
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show p-1 ≤ 22 by omega))
    (show q-1 ≤ 52 by omega)).trans (by decide)

structure Situation (r p q a b j i f : ℕ) : Prop where
  hr : 11 ≤ r
  hp : 13 ≤ p
  hq : 17 ≤ q
  rp : r < p
  pq : p < q
  r0 : r.Prime
  p0 : p.Prime
  q0 : q.Prime
  pairs : Pair r p
  alt : Unlimited r p ∨ q < 320
  exc : ¬ (r=17 ∧ p=19 ∧ q=53)
  ab : Abundant r p q
  ga : Grid 3 a
  gb : Grid 7 b
  gj : Grid r j
  gi : Grid p i
  gf : Grid q f
  b0 : 12 ≤ b
  b1 : 12 ∣ b
  parity : ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1
  bound : argument r p q a b j i f < 2^6656
  size : argument r p q a b j i f ≤ (price r p a b j i f*(q-1)^2)^31
  thresh : Threshold r p q a b j i f
  eq : Equation r p q a b j i f

def tauCost (L : ℕ) := ((2*L+32)/5)^5/5040

lemma small_step {r p q a b j i f L H : ℕ} (h : Situation r p q a b j i f)
    (lt : q < 320) (s : argument r p q a b j i f < 2^L)
    (c : (15*tauCost L*(12*89040)^2)^31 < 2^H) :
    argument r p q a b j i f < 2^H := by
  apply lt_of_le_of_lt h.size
  apply lt_of_le_of_lt _ c
  apply Nat.pow_le_pow_left
  unfold price
  rw [mul_assoc, ← mul_pow, mul_assoc 12, mul_assoc 12]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 15 (tau_by_size h.hr h.hp h.hq s))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 12 (limited_price h.pairs h.ab h.pq lt)) 2)

lemma boxed {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) (lt : q < 320) :
    argument r p q a b j i f < 2^2560 := by
  have s := small_step (H:=4096) h lt h.bound (by decide +kernel)
  have t := small_step (H:=2816) h lt s (by decide +kernel)
  exact small_step h lt t (by decide +kernel)

lemma full_size {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) :
    argument r p q a b j i f < 2^6656 := h.bound

end SevenSupport

/- At each of the four prefix powers use only the prices at strictly smaller thresholds. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma price_before {s : Finset ℕ} {v w : ℕ → ℕ} {k : ℕ}
    (hp : ∀ i ∈ s, 0 < v i)
    (h : ∀ i ∈ s, v i ≤ k * ∏ j ∈ s.filter (fun j => v j < v i), v j ^ w j)
    (i : ℕ) (hi : i ∈ s) :
    v i ≤ k^(∏ j ∈ s.filter (fun j => v j < v i), (w j+1)) := by
  let a := s.filter (fun j => v j < v i)
  apply (h i hi).trans
  refine sorted_bound a v w k (fun j hj => hp j (mem_filter.mp hj).1) ?_
  intro j hj
  obtain ⟨sj,b⟩ := mem_filter.mp hj
  have cmp : a.filter (fun l => v l < v j) = s.filter (fun l => v l < v j) := by
    ext x
    simp only [mem_filter,a]
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,z.2.trans b⟩,z.2⟩⟩
  rw [cmp]
  exact h j sj

def precedes (x t : ℕ) := if x<t then 1 else 0
def prior (x y z u t : ℕ) := precedes x t + precedes y t + precedes z t + precedes u t

lemma one_event (x t : ℕ) : (if x<t then 1+1 else 1) = 2^(precedes x t) := by
  unfold precedes
  split <;> rfl

lemma rank_by_events {x y z u p g k d : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u)
    (hp : 3 ≤ p) (hg : 8 ≤ g) (hk : 0 < k)
    (bound : ∀ t : ℕ, (t ≤ x ∨ t ≤ y ∨ t ≤ z ∨ t ≤ u ∨ t ≤ p^g) →
      t ≤ k * ((if x < t then x else 1)*(if y < t then y else 1)*
        (if z < t then z else 1)*(if u < t then u else 1)*
        (if p^g < t then p^g else 1)*(if p < t then p^d else 1))) :
    ∀ t : ℕ, (t=x ∨ t=y ∨ t=z ∨ t=u) → t ≤ k^(2^(prior x y z u t)*(2*(d+1))) := by
  let v : ℕ → ℕ
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => u
    | 4 => p^g
    | _ => p
  let w : ℕ → ℕ := fun i => if i=5 then d else 1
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
  intro t ht
  obtain ⟨i,hi,eq⟩ : ∃ i ∈ range 6, v i=t := by
    rcases ht with rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    exact ⟨3,by decide,rfl⟩
  have h := price_before (v:=v) (w:=w) pos cut i hi
  rw [eq,prod_filter] at h
  apply h.trans
  apply Nat.pow_le_pow_right hk
  have l : (if p^g < t then 1+1 else 1) ≤ 2 := by split <;> decide
  have r : (if p < t then d+1 else 1) ≤ d+1 := by split <;> omega
  have fst : (∏ i ∈ range 4, if v i<t then w i+1 else 1) = 2^(prior x y z u t) := by
    unfold prior
    simp only [prod_range_succ,range_zero,prod_empty,one_mul,pow_add]
    change (if x<t then 1+1 else 1)*(if y<t then 1+1 else 1)*
      (if z<t then 1+1 else 1)*(if u<t then 1+1 else 1)=_
    rw [one_event,one_event,one_event,one_event]
  rw [prod_range_succ,prod_range_succ,fst,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul l r)

end SevenSupport

/- Two versions of the rank bound and the constraints on the four ranks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def Ranked (L x y z u : ℕ) : Prop :=
  ∀ t : ℕ, (t=x ∨ t=y ∨ t=z ∨ t=u) → t ≤ 2^(L*2^prior x y z u t)

lemma rank_raw {r p q a b j i f L : ℕ} (h : Situation r p q a b j i f)
    (bound : price r p a b j i f ≤ 2^L) :
    Ranked (L*6) (3^a) (7^b) (r^j) (p^i) := by
  have hr := h.hr
  have hp := h.hp
  have hq := h.hq
  have r1 : 0 < r-1 := by omega
  have p1 : 0 < p-1 := by omega
  have k0 : 0 < price r p a b j i f := by unfold price fiveTau; positivity
  intro t ht
  have c := rank_by_events (d:=2) (x:=3^a) (y:=7^b) (z:=r^j) (u:=p^i)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by omega : 3 ≤ q) h.gf.1 k0
  have ok : ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 7^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
      t ≤ price r p a b j i f * ((if 3^a < t then 3^a else 1)*(if 7^b < t then 7^b else 1)*
        (if r^j < t then r^j else 1)*(if p^i < t then p^i else 1)*
        (if q^f < t then q^f else 1)*(if q < t then q^2 else 1)) := by
    intro t le
    have lim := Nat.mul_le_mul_left 15
      (Nat.mul_le_mul (smaller (e:=a) (t:=t) (by decide : 3 ≤ 3))
        (Nat.mul_le_mul (smaller (e:=b) (t:=t) (by decide : 3 ≤ 7))
          (Nat.mul_le_mul (smaller (e:=j) (t:=t) (show 3 ≤ r by omega))
            (Nat.mul_le_mul (smaller (e:=i) (t:=t) (show 3 ≤ p by omega))
              (upper_denom (by omega : 3 ≤ q) f t)))))
    norm_num only [Nat.reduceSub] at lim
    exact (h.thresh t le).trans (lim.trans_eq (by unfold price fiveTau;ring))
  apply (c ok t ht).trans
  apply (Nat.pow_le_pow_left bound _).trans
  rw [←pow_mul]
  apply le_of_eq
  congr 1
  ring

lemma rank_full {r p q a b j i f L : ℕ} (h : Situation r p q a b j i f)
    (bound : price r p a b j i f*(q-1)^2 ≤ 2^L) :
    Ranked (L*2) (3^a) (7^b) (r^j) (p^i) := by
  have hr := h.hr
  have hp := h.hp
  have hq := h.hq
  have r1 : 0 < r-1 := by omega
  have p1 : 0 < p-1 := by omega
  have q1 : 0 < q-1 := by omega
  have k0 : 0 < price r p a b j i f*(q-1)^2 := by unfold price fiveTau; positivity
  let k := price r p a b j i f*(q-1)^2
  intro t ht
  have c := rank_by_events (d:=0) (x:=3^a) (y:=7^b) (z:=r^j) (u:=p^i)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by omega : 3 ≤ q) h.gf.1 k0
  have ok : ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 7^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
      t ≤ k * ((if 3^a < t then 3^a else 1)*(if 7^b < t then 7^b else 1)*
        (if r^j < t then r^j else 1)*(if p^i < t then p^i else 1)*
        (if q^f < t then q^f else 1)*(if q < t then q^0 else 1)) := by
    intro t le
    have lim := Nat.mul_le_mul_left 15
      (Nat.mul_le_mul (smaller (e:=a) (t:=t) (by decide : 3 ≤ 3))
        (Nat.mul_le_mul (smaller (e:=b) (t:=t) (by decide : 3 ≤ 7))
          (Nat.mul_le_mul (smaller (e:=j) (t:=t) (show 3 ≤ r by omega))
            (Nat.mul_le_mul (smaller (e:=i) (t:=t) (show 3 ≤ p by omega))
              (smaller (e:=f) (t:=t) (show 3 ≤ q by omega))))))
    norm_num only [Nat.reduceSub] at lim
    simp only [pow_zero,ite_self,mul_one]
    exact (h.thresh t le).trans (lim.trans_eq (by unfold k price fiveTau;ring))
  apply (c ok t ht).trans
  apply (Nat.pow_le_pow_left bound _).trans
  rw [←pow_mul]
  apply le_of_eq
  congr 1
  ring

lemma early_pair (x y : ℕ) : precedes x y + precedes y x ≤ 1 := by
  unfold precedes
  split_ifs <;> omega

lemma early_zero {x y z u : ℕ} (a : x ≤ y) (b : x ≤ z) (c : x ≤ u) :
    prior x y z u x = 0 := by
  simp [prior,precedes,a.not_gt,b.not_gt,c.not_gt]

lemma earlier (x y z u : ℕ) :
    let a := prior x y z u x
    let b := prior x y z u y
    let c := prior x y z u z
    let d := prior x y z u u
    a < 4 ∧ b < 4 ∧ c < 4 ∧ d < 4 ∧ a+b+c+d ≤ 6 ∧ (a=0 ∨ b=0 ∨ c=0 ∨ d=0) := by
  have zero : ∃ t, (t=x ∨ t=y ∨ t=z ∨ t=u) ∧ prior x y z u t = 0 := by
    let t := min x (min y (min z u))
    have h₁ : t ≤ x := by unfold t;omega
    have h₂ : t ≤ y := by unfold t;omega
    have h₃ : t ≤ z := by unfold t;omega
    have h₄ : t ≤ u := by unfold t;omega
    exact ⟨t,by unfold t;omega,by simp [prior,precedes,h₁.not_gt,h₂.not_gt,h₃.not_gt,h₄.not_gt]⟩
  have h1 := early_pair x y
  have h2 := early_pair x z
  have h3 := early_pair x u
  have h4 := early_pair y z
  have h5 := early_pair y u
  have h6 := early_pair z u
  have diag (v : ℕ) : precedes v v = 0 := by simp [precedes]
  intro a b c d
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp only [a,b,c,d,prior,diag]; omega)
  obtain ⟨t,eq,hi⟩ := zero
  rcases eq with rfl|rfl|rfl|rfl <;> simp only [a,b,c,d] <;> omega

end SevenSupport

/- A rational upper bound for both summands in terms of caps for four exponents. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def lossUnit (x u : ℕ) := 1000*(x-1)*(u+1)
def topNum (x u : ℕ) := x*(lossUnit x u - 999)
def topDen (x u : ℕ) := (x-1)*lossUnit x u

lemma loss_one {x e u : ℕ} (h : 3 ≤ x) (g : 8 ≤ e) (l : e ≤ u) :
    topDen x u * moment x (e+1) ≤ topNum x u * scale x e := by
  obtain ⟨eq,eq'⟩ := telescoping h e
  have large : 1000 ≤ x*x^e := (by decide : 1000 ≤ 3*3^8).trans
    (Nat.mul_le_mul h ((Nat.pow_le_pow_left h 8).trans (Nat.pow_le_pow_right (by omega) g)))
  have gap : 999*(x*x^e) ≤ 1000*((x-1)*geom x (e+1)) := by omega
  have z : 999 ≤ lossUnit x u := by
    unfold lossUnit
    exact (by omega : 999 ≤ 1000*(x-1)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have p := Nat.mul_le_mul gap (Nat.succ_le_succ l)
  have cost : 999*x*scale x e ≤ lossUnit x u * geom x (e+1) := by
    unfold scale lossUnit
    linarith only [p]
  unfold topDen topNum
  linarith only [cost,congrArg (fun y : ℕ => lossUnit x u * y) eq',
    congrArg (fun y : ℕ => x*y*scale x e) (Nat.sub_add_cancel z)]

lemma g_one {x e u : ℕ} (h : 3 ≤ x) (l : u ≤ e+1) :
    (x-1)*u * geom x (e+1) ≤ x * scale x e := by
  have c := (telescoping h e).1
  unfold scale
  linarith only [Nat.mul_le_mul_right u (show (x-1)*geom x (e+1) ≤ x*x^e by omega),
    Nat.mul_le_mul_left (x*x^e) l]

lemma stack {d n d' n' x y z w : ℕ} (a : d*x ≤ n*y) (b : d'*z ≤ n'*w) :
    d*d'*(x*z) ≤ n*n'*(y*w) := by
  simpa only [mul_mul_mul_comm d x d' z,mul_mul_mul_comm n y n' w] using Nat.mul_le_mul a b

def topA (r p a b j i : ℕ) := topNum 3 a*topNum 7 b*topNum r j*topNum p i
def topD (r p a b j i : ℕ) := topDen 3 a*topDen 7 b*topDen r j*topDen p i
def smallA (r p : ℕ) := 3*7*r*p
def smallD (r p : ℕ) := (2*9)*(6*13)*((r-1)*9)*((p-1)*9)*9

def closeBound (r p Q a b j i : ℕ) : Prop :=
  Q*(topA r p a b j i*smallD r p+smallA r p*topD r p a b j i) <
    (Q-1)*(2*topD r p a b j i*smallD r p)

lemma combine {q Q b d g h m n s : ℕ} (pos : 0 < s) (lo : 1 ≤ Q) (le : Q ≤ q)
    (u : d*(q-1)*m ≤ b*q*s) (v : h*(q-1)*n ≤ g*q*s) (eq : m+n=2*s)
    (check : Q*(b*h+g*d) < (Q-1)*(2*d*h)) : False := by
  have t : (q-1)*(2*d*h) ≤ q*(b*h+g*d) := by
    apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [Nat.mul_le_mul_left h u,Nat.mul_le_mul_left d v,
      congrArg (fun a : ℕ => d*h*(q-1)*a) eq]
  have qp : 0 < q := lo.trans le
  linarith only [Nat.mul_le_mul_right (2*d*h) (ratio_step lo le),
    Nat.mul_le_mul_left Q t,Nat.mul_lt_mul_of_pos_left check qp]

lemma cap_loss {r p q a b j i f A B J I Q : ℕ} (h : Situation r p q a b j i f)
    (aa : a ≤ A) (bb : b ≤ B) (jj : j ≤ J) (ii : i ≤ I)
    (lo : 1 ≤ Q) (check : closeBound r p Q A B J I) : q < Q := by
  by_contra! hq
  have hr : 3 ≤ r := le_trans (by decide) h.hr
  have hp : 3 ≤ p := le_trans (by decide) h.hp
  have ht : 3 ≤ q := le_trans (by decide) h.hq
  have v := stack (stack (stack (stack (loss_one (by decide : 3 ≤ 3) h.ga.1 aa)
    (loss_one (by decide : 3 ≤ 7) h.gb.1 bb)) (loss_one hr h.gj.1 jj))
    (loss_one hp h.gi.1 ii)) (edge ht le_rfl h.gf.1).1
  have gg := stack (stack (stack (stack (g_one (by decide : 3 ≤ 3) (Nat.succ_le_succ h.ga.1))
    (g_one (by decide : 3 ≤ 7) (Nat.succ_le_succ h.b0)))
    (g_one hr (Nat.succ_le_succ h.gj.1))) (g_one hp (Nat.succ_le_succ h.gi.1)))
    (g_one ht (Nat.succ_le_succ h.gf.1))
  rw [← mul_assoc _ (q-1) 9,mul_right_comm _ (q-1) 9] at gg
  have pos := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (scale_pos (by decide : 3 ≤ 3) a) (scale_pos (by decide : 3 ≤ 7) b))
      (scale_pos hr j)) (scale_pos hp i)) (scale_pos ht f)
  exact combine pos lo hq v gg h.eq check

end SevenSupport

/- Check the rank constraints for a proposed exclusion with one division per exponent. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def expLimit (B w i : ℕ) := 4*((B*2^i*100)/(4*w))

lemma bound_exp {x e B w i : ℕ} (h : x^e ≤ 2^(B*2^i)) (g : 4 ∣ e)
    (log : 2^w ≤ x^100) (w0 : 0 < w) : e ≤ expLimit B w i := by
  have t := (Nat.pow_le_pow_left log e).trans
    ((le_of_eq (show (x^100)^e=(x^e)^100 by rw [←pow_mul,←pow_mul,mul_comm 100 e])).trans
    (Nat.pow_le_pow_left h 100))
  rw [← pow_mul,←pow_mul] at t
  have z := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp t
  obtain ⟨v,rfl⟩ := g
  apply Nat.mul_le_mul_left 4
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  linarith only [z]

def RankCheck (r p K Q R P : ℕ) : Prop :=
  ∀ a b j i : Fin 4, a.val+b.val+j.val+i.val ≤ 6 →
    (a.val=0 ∨ b.val=0 ∨ j.val=0 ∨ i.val=0) →
    closeBound r p Q (expLimit K 158 a.val) (expLimit K 280 b.val)
      (expLimit K R j.val) (expLimit K P i.val)

lemma rank_exclude {r p q a b j i f K Q R P : ℕ} (h : Situation r p q a b j i f)
    (rank : Ranked K (3^a) (7^b) (r^j) (p^i))
    (l : 1 ≤ Q) (rl : 2^R ≤ r^100) (pl : 2^P ≤ p^100)
    (r0 : 0 < R) (p0 : 0 < P) (ok : RankCheck r p K Q R P) :
    q < Q := by
  obtain ⟨aa,bb,jj,ii,small,z⟩ := earlier (3^a) (7^b) (r^j) (p^i)
  have w := ok ⟨_,aa⟩ ⟨_,bb⟩ ⟨_,jj⟩ ⟨_,ii⟩ small z
  exact cap_loss h
    (bound_exp (rank _ (Or.inl rfl)) h.ga.2.1 (by decide +kernel : 2^158 ≤ 3^100) (by decide))
    (bound_exp (rank _ (Or.inr (Or.inl rfl))) h.gb.2.1 (by decide +kernel : 2^280 ≤ 7^100) (by decide))
    (bound_exp (rank _ (Or.inr (Or.inr (Or.inl rfl)))) h.gj.2.1 rl r0)
    (bound_exp (rank _ (Or.inr (Or.inr (Or.inr rfl)))) h.gi.2.1 pl p0) l w

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 4096 in
lemma table13 : RankCheck 13 19 432 1280 370 424 ∧
    RankCheck 13 19 184 360 370 424 ∧ RankCheck 13 19 164 317 370 424 := by
  unfold RankCheck closeBound
  decide +kernel

end SevenSupport

/- The pair 13 and 19 also has a small last prime, despite its prefix product exceeding two. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma price_by_total {r p q a b j i f L H : ℕ} (h : Situation r p q a b j i f)
    (lt : argument r p q a b j i f < 2^L)
    (c : 15*tauCost L*(12*(r-1)*(p-1))^2 ≤ 2^H) : price r p a b j i f ≤ 2^H :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 (tau_by_size h.hr h.hp h.hq lt))).trans c

lemma price_by_last {r p q a b j i f L H Q : ℕ} (h : Situation r p q a b j i f)
    (lt : argument r p q a b j i f < 2^L) (qt : q<Q)
    (c : 15*tauCost L*(12*(r-1)*(p-1))^2*(Q-1)^2 ≤ 2^H) :
    price r p a b j i f*(q-1)^2 ≤ 2^H :=
  (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15
    (tau_by_size h.hr h.hp h.hq lt))) (Nat.pow_le_pow_left (by omega : q-1 ≤ Q-1) _)).trans c

lemma refine_height {r p q a b j i f L H : ℕ} (h : Situation r p q a b j i f)
    (t : price r p a b j i f*(q-1)^2 ≤ 2^L) (c : L*31 < H) :
    argument r p q a b j i f < 2^H := by
  apply lt_of_le_of_lt (h.size.trans (Nat.pow_le_pow_left t 31))
  rw [←pow_mul]
  exact Nat.pow_lt_pow_right (by decide) c

lemma first_break {q a b j i f : ℕ} (h : Situation 13 19 q a b j i f) :
    q < 317 := by
  have rl : 2^370 ≤ 13^100 := by decide +kernel
  have pl : 2^424 ≤ 19^100 := by decide +kernel
  have t := full_size h
  have b1 := price_by_total (H:=72) h t (by decide +kernel)
  have f1 := rank_exclude h (rank_raw h b1) (by decide) rl pl (by decide) (by decide) table13.1
  have b2 := price_by_last (H:=92) h t f1 (by decide +kernel)
  have f2 := rank_exclude h (rank_full h b2) (by decide) rl pl (by decide) (by decide) table13.2.1
  have b3 := price_by_last (H:=89) h t f2 (by decide +kernel)
  have t' := refine_height (H:=2760) h b3 (by decide)
  have b4 := price_by_last (H:=82) h t' f2 (by decide +kernel)
  exact rank_exclude h (rank_full h b4) (by decide) rl pl (by decide) (by decide) table13.2.2

end SevenSupport
/- Explicit support after applying the rank estimate to each pair with a bounded last prime. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def SmallPair (r p q : ℕ) : Prop :=
  (r=11 ∧ p=29 ∧ q<153) ∨
  (r=11 ∧ p=31 ∧ q<114) ∨
  (r=11 ∧ p=37 ∧ q<72) ∨
  (r=11 ∧ p=41 ∧ q<61) ∨
  (r=11 ∧ p=43 ∧ q<57) ∨
  (r=13 ∧ p=23 ∧ q<81) ∨
  (r=13 ∧ p=29 ∧ q<47) ∨
  (r=13 ∧ p=31 ∧ q<43) ∨
  (r=17 ∧ p=19 ∧ q<46) ∨
  (r=17 ∧ p=23 ∧ q<32)

def BroadPair (r p : ℕ) : Prop :=
  r=11 ∧ p ∈ [13,17,19,23] ∨ r=13 ∧ p=17

lemma compact_rank {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) (qt : q<320) :
    Ranked 164 (3^a) (7^b) (r^j) (p^i) := by
  have t := tau_by_size h.hr h.hp h.hq (boxed h qt)
  have z := limited_price h.pairs h.ab h.pq qt
  have v : price r p a b j i f*(q-1)^2 ≤ 2^82 := by
    unfold price
    rw [mul_assoc, ← mul_pow, mul_assoc 12, mul_assoc 12]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 15 t)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 12 z) 2)).trans (by decide +kernel)
  exact rank_full h v

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 4096 in
lemma finite_list {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) :
    SmallPair r p q ∨ BroadPair r p ∨ r=13 ∧ p=19 ∧ q<317 := by
  have e := h.pairs
  simp [Pair] at e
  have small : ¬Unlimited r p → Ranked 164 (3^a) (7^b) (r^j) (p^i) := fun ne =>
    compact_rank h (h.alt.resolve_left ne)
  rcases e with ⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩
  · rcases v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inl (by simp [BroadPair]))
    · exact Or.inr (Or.inl (by simp [BroadPair]))
    · exact Or.inr (Or.inl (by simp [BroadPair]))
    · exact Or.inr (Or.inl (by simp [BroadPair]))
    · have ok : RankCheck 11 29 164 153 345 485 := by
        unfold RankCheck closeBound
        decide +kernel
      have z := rank_exclude h (small (by unfold Unlimited;decide)) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide) ok
      exact Or.inl (by simp [SmallPair,z])
    · have ok : RankCheck 11 31 164 114 345 495 := by
        unfold RankCheck closeBound
        decide +kernel
      have z := rank_exclude h (small (by unfold Unlimited;decide)) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide) ok
      exact Or.inl (by simp [SmallPair,z])
    · have ok : RankCheck 11 37 164 72 345 520 := by
        unfold RankCheck closeBound
        decide +kernel
      have z := rank_exclude h (small (by unfold Unlimited;decide)) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide) ok
      exact Or.inl (by simp [SmallPair,z])
    · have ok : RankCheck 11 41 164 61 345 535 := by
        unfold RankCheck closeBound
        decide +kernel
      have z := rank_exclude h (small (by unfold Unlimited;decide)) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide) ok
      exact Or.inl (by simp [SmallPair,z])
    · have ok : RankCheck 11 43 164 57 345 542 := by
        unfold RankCheck closeBound
        decide +kernel
      have z := rank_exclude h (small (by unfold Unlimited;decide)) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide) ok
      exact Or.inl (by simp [SmallPair,z])
    · have ok : RankCheck 11 47 164 51 345 555 := by
        unfold RankCheck closeBound
        decide +kernel
      have z := rank_exclude h (small (by unfold Unlimited;decide)) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide) ok
      have t := h.pq
      have v := h.q0
      exfalso
      interval_cases q <;> norm_num at v
  · rcases v with rfl|rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inl (by simp [BroadPair]))
    · exact Or.inr (Or.inr ⟨rfl,rfl,first_break h⟩)
    · have ok : RankCheck 13 23 164 81 370 452 := by
        unfold RankCheck closeBound
        decide +kernel
      have z := rank_exclude h (small (by unfold Unlimited;decide)) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide) ok
      exact Or.inl (by simp [SmallPair,z])
    · have ok : RankCheck 13 29 164 47 370 485 := by
        unfold RankCheck closeBound
        decide +kernel
      have z := rank_exclude h (small (by unfold Unlimited;decide)) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide) ok
      exact Or.inl (by simp [SmallPair,z])
    · have ok : RankCheck 13 31 164 43 370 495 := by
        unfold RankCheck closeBound
        decide +kernel
      have z := rank_exclude h (small (by unfold Unlimited;decide)) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide) ok
      exact Or.inl (by simp [SmallPair,z])
  · rcases v with rfl|rfl
    · have ok : RankCheck 17 19 164 46 408 424 := by
        unfold RankCheck closeBound
        decide +kernel
      have z := rank_exclude h (small (by unfold Unlimited;decide)) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide) ok
      exact Or.inl (by simp [SmallPair,z])
    · have ok : RankCheck 17 23 164 32 408 452 := by
        unfold RankCheck closeBound
        decide +kernel
      have z := rank_exclude h (small (by unfold Unlimited;decide)) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide) ok
      exact Or.inl (by simp [SmallPair,z])

end SevenSupport
/- Kernel evaluation of interval certificates for fixed support. -/

namespace SevenSupport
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

def feasible (a b j i f : Axis) : Bool :=
  let u := a.small*b.small*j.small*i.small*f.small
  let v := a.large*b.large*j.large*i.large*f.large
  let x := a.m0*b.m0*j.m0*i.m0*f.m0
  let y := a.m1*b.m1*j.m1*i.m1*f.m1
  let w := a.g0*b.g0*j.g0*i.g0*f.g0
  let z := a.g1*b.g1*j.g1*i.g1*f.g1
  decide (x*v+z*u ≤ 2*u*v) &&
  decide (2*u*v ≤ y*u+w*v) &&
  decide (a.bottom*b.bottom*j.bottom*i.bottom*f.bottom < 2^2560) &&
  checkFee a b j i f a.bottom &&
  checkFee a b j i f b.bottom &&
  checkFee a b j i f j.bottom &&
  checkFee a b j i f i.bottom &&
  checkFee a b j i f f.bottom

def Axis.score (s : Axis) : ℕ :=
  ((s.high - s.low)*1000000000) / ((s.x-1)*(s.high+1)*(s.low+1))

def choice (a b j i f : Axis) : ℕ :=
  let v := max (max (max (max a.score b.score) j.score) i.score) f.score
  if a.score=v then 0 else if b.score=v then 1 else if j.score=v then 2 else if i.score=v then 3 else 4

def Axis.middle (s : Axis) := (2*(s.l+1)*(s.u+1))/(s.l+s.u+2)-1
def Axis.left (s : Axis) : Axis := ⟨s.x,s.l,s.middle⟩
def Axis.right (s : Axis) : Axis := ⟨s.x,s.middle+1,s.u⟩

def sweep5 : ℕ → Axis → Axis → Axis → Axis → Axis → Bool :=
  Nat.rec (motive:= fun _ => Axis → Axis → Axis → Axis → Axis → Bool)
  (fun _ _ _ _ _ => false)
  (fun _ run a b j i f =>
   if feasible a b j i f then
     match choice a b j i f with
     | 0 => run a.left b j i f && run a.right b j i f
     | 1 => run a b.left j i f && run a b.right j i f
     | 2 => run a b j.left i f && run a b j.right i f
     | 3 => run a b j i.left f && run a b j i.right f
     | _ => run a b j i f.left && run a b j i f.right
   else true)

def clear5 (r p q : ℕ) : Bool :=
  sweep5 90 ⟨3,0,208⟩ ⟨7,0,39⟩ ⟨r,0,63⟩ ⟨p,0,63⟩ ⟨q,0,108⟩

end SevenSupport
/- Interpolation of the two product terms and the threshold costs inside each box. -/

namespace SevenSupport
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

end SevenSupport

/- Every putative solution passes all tests on each containing box. -/

namespace SevenSupport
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

lemma add_ranges {P U V M G x y w z : ℕ} (pp : 0 < P) (eq : M+G=2*P)
    (a : P*x ≤ U*M) (b : P*z ≤ V*G) (c : V*M ≤ P*y) (d : U*G ≤ P*w) :
    x*V+z*U ≤ 2*U*V ∧ 2*U*V ≤ y*U+w*V := by
  have t := congrArg (fun m : ℕ => U*V*m) eq
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pp
    linarith only [t,Nat.mul_le_mul_right V a,Nat.mul_le_mul_right U b]
  apply Nat.le_of_mul_le_mul_left _ pp
  linarith only [t,Nat.mul_le_mul_right U c,Nat.mul_le_mul_right V d]

set_option maxHeartbeats 1300000 in
lemma alive {r p q a b j i f : ℕ} {A B J I F : Axis}
    (h : Situation r p q a b j i f) (qt : q<320)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j)
    (vi : Placed I p i) (vf : Placed F q f) :
    feasible A B J I F = true := by
  have hr : 3 ≤ r := (by decide : 3≤11).trans h.hr
  have hp : 3 ≤ p := (by decide : 3≤13).trans h.hp
  have hq : 3 ≤ q := (by decide : 3≤17).trans h.hq
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := va.data (by decide) h.ga.1
  obtain ⟨b1,b2,b3,b4,b5,b6⟩ := vb.data (by decide) h.gb.1
  obtain ⟨j1,j2,j3,j4,j5,j6⟩ := vj.data hr h.gj.1
  obtain ⟨i1,i2,i3,i4,i5,i6⟩ := vi.data hp h.gi.1
  obtain ⟨f1,f2,f3,f4,f5,f6⟩ := vf.data hq h.gf.1
  have pp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (scale_pos (by decide : 3 ≤ 3) a) (scale_pos (by decide : 3 ≤ 7) b))
      (scale_pos hr j)) (scale_pos hp i)) (scale_pos hq f)
  have cut := add_ranges pp h.eq
    (stack (stack (stack (stack a1 b1) j1) i1) f1)
    (stack (stack (stack (stack a2 b2) j2) i2) f2)
    (stack (stack (stack (stack a3 b3) j3) i3) f3)
    (stack (stack (stack (stack a4 b4) j4) i4) f4)
  have ht := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a5 b5) j5) i5) f5
  have z := ht.trans_lt (boxed h qt)
  have fee (t : ℕ) (le : t ≤ 3^a ∨ t ≤ 7^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) :
      checkFee A B J I F t=true := by
    have d := Nat.mul_le_mul_left 15 (Nat.mul_le_mul (a6 t)
      (Nat.mul_le_mul (b6 t) (Nat.mul_le_mul (j6 t) (Nat.mul_le_mul (i6 t) (f6 t)))))
    apply decide_eq_true
    exact (h.thresh t le).trans (d.trans_eq (by ring))
  unfold feasible
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨cut,z⟩,fee _ (Or.inl a5)⟩,fee _ (Or.inr (Or.inl b5))⟩,
    fee _ (Or.inr (Or.inr (Or.inl j5)))⟩,fee _ (Or.inr (Or.inr (Or.inr (Or.inl i5))))⟩,
    fee _ (Or.inr (Or.inr (Or.inr (Or.inr f5))))⟩

end SevenSupport

/- Soundness of recursive splitting and coverage of the initial box. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def scan (gate : Axis → Axis → Axis → Axis → Axis → Bool)
    (pick : Axis → Axis → Axis → Axis → Axis → ℕ) : ℕ → Axis → Axis → Axis → Axis → Axis → Bool :=
  Nat.rec (motive:= fun _ => Axis → Axis → Axis → Axis → Axis → Bool)
  (fun _ _ _ _ _ => false)
  (fun _ run a b j i f =>
   if gate a b j i f then
     match pick a b j i f with
     | 0 => run a.left b j i f && run a.right b j i f
     | 1 => run a b.left j i f && run a b.right j i f
     | 2 => run a b j.left i f && run a b j.right i f
     | 3 => run a b j i.left f && run a b j i.right f
     | _ => run a b j i f.left && run a b j i f.right
   else true)

set_option maxHeartbeats 65000 in
lemma descendScan {r p q a b j i f : ℕ} {A B J I F : Axis}
    (gate : Axis → Axis → Axis → Axis → Axis → Bool)
    (pick : Axis → Axis → Axis → Axis → Axis → ℕ)
    (valid : ∀ {A B J I F}, Placed A 3 a → Placed B 7 b → Placed J r j →
      Placed I p i → Placed F q f → gate A B J I F = true)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j)
    (vi : Placed I p i) (vf : Placed F q f) (depth : ℕ)
    (ok : scan gate pick depth A B J I F=true) : False := by
  induction depth generalizing A B J I F with
  | zero => exact Bool.false_ne_true ok
  | succ depth ih =>
    have pass := valid va vb vj vi vf
    change (if gate A B J I F then
       match pick A B J I F with
       | 0 => scan gate pick depth A.left B J I F && scan gate pick depth A.right B J I F
       | 1 => scan gate pick depth A B.left J I F && scan gate pick depth A B.right J I F
       | 2 => scan gate pick depth A B J.left I F && scan gate pick depth A B J.right I F
       | 3 => scan gate pick depth A B J I.left F && scan gate pick depth A B J I.right F
       | _ => scan gate pick depth A B J I F.left && scan gate pick depth A B J I F.right
      else true)=true at ok
    rw [if_pos pass] at ok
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

set_option maxHeartbeats 24000 in
lemma descend {r p q a b j i f : ℕ} {A B J I F : Axis}
    (h : Situation r p q a b j i f) (qt : q<320)
    (va : Placed A 3 a) (vb : Placed B 7 b) (vj : Placed J r j)
    (vi : Placed I p i) (vf : Placed F q f) (depth : ℕ)
    (ok : sweep5 depth A B J I F=true) : False := by
  exact descendScan feasible choice (fun ha hb hj hi hf => alive h qt ha hb hj hi hf) va vb vj vi vf depth ok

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

end SevenSupport

/- The initial certificate contains each vector allowed in the original problem. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma sweep_empty {r p q a b j i f : ℕ} (h : Situation r p q a b j i f)
    (qt : q<320) (verified : clear5 r p q=true) : False := by
  have rank := compact_rank h qt
  have earlier4 := earlier (3^a) (7^b) (r^j) (p^i)
  have lim (d : ℕ) (lo : d < 4) : 2^(164*2^d) ≤ (2:ℕ)^1312 :=
    Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left 164 (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show d ≤ 3 by omega))).trans (by decide))
  have asmall := (rank _ (Or.inl rfl)).trans (lim _ earlier4.1)
  have bsmall := (rank _ (Or.inr (Or.inl rfl))).trans (lim _ earlier4.2.1)
  have jsmall := (rank _ (Or.inr (Or.inr (Or.inl rfl)))).trans (lim _ earlier4.2.2.1)
  have ismall := (rank _ (Or.inr (Or.inr (Or.inr rfl)))).trans (lim _ earlier4.2.2.2.1)
  have hr := h.hr
  have hp := h.hp
  have hq := h.hq
  have fs : q^f ≤ 2^2560 := by
    have pr : 0 < r := by omega
    have pp : 0 < p := by omega
    apply le_trans _ (boxed h qt).le
    have c3 : 0 < 3^a := Nat.pow_pos (by decide)
    have c7 : 0 < 7^b := Nat.pow_pos (by decide)
    have cr : 0 < r^j := Nat.pow_pos pr
    have cp : 0 < p^i := Nat.pow_pos pp
    exact Nat.le_mul_of_pos_left (q^f) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos c3 c7) cr) cp)
  have jcap {x : ℕ} (hx : 11 ≤ x) : 2^1312 < x^degree x (63+1) :=
    (by decide +kernel : 2^1312 < 11^(6*(63+1+1))).trans_le ((Nat.pow_le_pow_left hx _).trans
      (Nat.pow_le_pow_right (by omega) (broad_grid (by omega))))
  have fcap : 2^2560 < q^degree q (108+1) :=
    (by decide +kernel : 2^2560 < 17^(6*(108+1+1))).trans_le ((Nat.pow_le_pow_left hq _).trans
      (Nat.pow_le_pow_right (by omega) (broad_grid (by omega))))
  change sweep5 90 ⟨3,0,208⟩ ⟨7,0,39⟩ ⟨r,0,63⟩ ⟨p,0,63⟩ ⟨q,0,108⟩ = true at verified
  exact descend (A:=⟨3,0,208⟩) (B:=⟨7,0,39⟩) (J:=⟨r,0,63⟩)
    (I:=⟨p,0,63⟩) (F:=⟨q,0,108⟩) h qt
    (placed_from_power (by decide) h.ga asmall (u:=208) (by decide +kernel))
    (placed_from_power (by decide) h.gb bsmall (u:=39) (by decide +kernel))
    (placed_from_power (by omega) h.gj jsmall (jcap hr))
    (placed_from_power (by omega) h.gi ismall (jcap (by omega)))
    (placed_from_power (by omega) h.gf fs fcap) 90 verified

end SevenSupport

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma make_situation {r p q a b j i f : ℕ} (pairs : Pair r p)
    (hr : 11 ≤ r) (rp : r < p) (pq : p < q) (r0 : r.Prime) (p0 : p.Prime) (q0 : q.Prime)
    (ex : ¬ (r=17 ∧ p=19 ∧ q=53)) (wide : Abundant r p q) (alt : Unlimited r p ∨ q < 320)
    (ap : 0 < a) (a4 : 4 ∣ a) (bl : 12 ≤ b) (b12 : 12 ∣ b)
    (jl : 8 ≤ j) (j4 : 4 ∣ j) (jm : j%12=0 ∨ j%12=8 ∧ r%9≠7)
    (il : 8 ≤ i) (i4 : 4 ∣ i) (im : i%12=0 ∨ i%12=8 ∧ p%9≠7)
    (fl : 8 ≤ f) (f4 : 4 ∣ f) (fm : f%12=0 ∨ f%12=8 ∧ q%9≠7)
    (v : ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1)
    (size : argument r p q a b j i f < 2^6656)
    (bd : argument r p q a b j i f ≤ (price r p a b j i f*(q-1)^2)^31)
    (th : Threshold r p q a b j i f) (eq : Equation r p q a b j i f) :
    Situation r p q a b j i f := by
  have gb : Grid 7 b := ⟨by omega,by omega,Or.inr (Or.inl (by omega))⟩
  have gj : Grid r j := ⟨jl,j4,Or.inr jm⟩
  have gi : Grid p i := ⟨il,i4,Or.inr im⟩
  have gf : Grid q f := ⟨fl,f4,Or.inr fm⟩
  obtain ⟨ga,_,_,hp,hq⟩ := initial_bounds hr rp pq p0 q0 eq ap a4 gb gj gi gf
  exact ⟨hr,hp,hq,rp,pq,r0,p0,q0,pairs,alt,ex,wide,ga,gb,gj,gi,gf,bl,b12,v,
    size,bd,th,eq⟩

end SevenSupport

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
lemma ok17_23_29 : clear5 17 23 29=true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
lemma ok17_23_31 : clear5 17 23 31=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_31 : clear5 11 29 31=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_37 : clear5 11 29 37=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_41 : clear5 11 29 41=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_43 : clear5 11 29 43=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_47 : clear5 11 29 47=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_53 : clear5 11 29 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_59 : clear5 11 29 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_61 : clear5 11 29 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_67 : clear5 11 29 67=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_71 : clear5 11 29 71=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_73 : clear5 11 29 73=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_79 : clear5 11 29 79=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_83 : clear5 11 29 83=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_89 : clear5 11 29 89=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_97 : clear5 11 29 97=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_101 : clear5 11 29 101=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_103 : clear5 11 29 103=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_107 : clear5 11 29 107=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_109 : clear5 11 29 109=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_113 : clear5 11 29 113=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_127 : clear5 11 29 127=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_131 : clear5 11 29 131=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_137 : clear5 11 29 137=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_139 : clear5 11 29 139=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_149 : clear5 11 29 149=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_29_151 : clear5 11 29 151=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_37 : clear5 11 31 37=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_41 : clear5 11 31 41=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_43 : clear5 11 31 43=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_47 : clear5 11 31 47=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_53 : clear5 11 31 53=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_59 : clear5 11 31 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_61 : clear5 11 31 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_67 : clear5 11 31 67=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_71 : clear5 11 31 71=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_73 : clear5 11 31 73=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_79 : clear5 11 31 79=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_83 : clear5 11 31 83=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_89 : clear5 11 31 89=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_97 : clear5 11 31 97=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_101 : clear5 11 31 101=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_103 : clear5 11 31 103=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_107 : clear5 11 31 107=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_109 : clear5 11 31 109=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_31_113 : clear5 11 31 113=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_37_41 : clear5 11 37 41=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_37_43 : clear5 11 37 43=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_37_47 : clear5 11 37 47=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_37_53 : clear5 11 37 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_37_59 : clear5 11 37 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_37_61 : clear5 11 37 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_37_67 : clear5 11 37 67=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_37_71 : clear5 11 37 71=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_41_43 : clear5 11 41 43=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_41_47 : clear5 11 41 47=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_41_53 : clear5 11 41 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_41_59 : clear5 11 41 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_43_47 : clear5 11 43 47=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok11_43_53 : clear5 11 43 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_23 : clear5 13 19 23=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_29 : clear5 13 19 29=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_31 : clear5 13 19 31=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_37 : clear5 13 19 37=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_41 : clear5 13 19 41=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_43 : clear5 13 19 43=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_47 : clear5 13 19 47=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_53 : clear5 13 19 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_59 : clear5 13 19 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_61 : clear5 13 19 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_67 : clear5 13 19 67=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_71 : clear5 13 19 71=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_73 : clear5 13 19 73=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_79 : clear5 13 19 79=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_83 : clear5 13 19 83=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_89 : clear5 13 19 89=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_97 : clear5 13 19 97=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_101 : clear5 13 19 101=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_103 : clear5 13 19 103=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_107 : clear5 13 19 107=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_109 : clear5 13 19 109=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_113 : clear5 13 19 113=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_127 : clear5 13 19 127=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_131 : clear5 13 19 131=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_137 : clear5 13 19 137=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_139 : clear5 13 19 139=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_149 : clear5 13 19 149=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_151 : clear5 13 19 151=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_157 : clear5 13 19 157=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_163 : clear5 13 19 163=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_167 : clear5 13 19 167=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_173 : clear5 13 19 173=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_179 : clear5 13 19 179=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_181 : clear5 13 19 181=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_191 : clear5 13 19 191=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_193 : clear5 13 19 193=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_197 : clear5 13 19 197=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_199 : clear5 13 19 199=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_211 : clear5 13 19 211=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_223 : clear5 13 19 223=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_227 : clear5 13 19 227=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_229 : clear5 13 19 229=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_233 : clear5 13 19 233=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_239 : clear5 13 19 239=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_241 : clear5 13 19 241=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_251 : clear5 13 19 251=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_257 : clear5 13 19 257=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_263 : clear5 13 19 263=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_269 : clear5 13 19 269=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_271 : clear5 13 19 271=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_277 : clear5 13 19 277=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_281 : clear5 13 19 281=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_283 : clear5 13 19 283=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_293 : clear5 13 19 293=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_307 : clear5 13 19 307=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_311 : clear5 13 19 311=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_19_313 : clear5 13 19 313=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_23_29 : clear5 13 23 29=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_23_31 : clear5 13 23 31=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_23_37 : clear5 13 23 37=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_23_41 : clear5 13 23 41=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_23_43 : clear5 13 23 43=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_23_47 : clear5 13 23 47=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_23_53 : clear5 13 23 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_23_59 : clear5 13 23 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_23_61 : clear5 13 23 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_23_67 : clear5 13 23 67=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_23_71 : clear5 13 23 71=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_23_73 : clear5 13 23 73=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_23_79 : clear5 13 23 79=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_29_31 : clear5 13 29 31=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_29_37 : clear5 13 29 37=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_29_41 : clear5 13 29 41=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_29_43 : clear5 13 29 43=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_31_37 : clear5 13 31 37=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok13_31_41 : clear5 13 31 41=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok17_19_23 : clear5 17 19 23=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok17_19_29 : clear5 17 19 29=true := by decide +kernel

end SevenSupport

/- Fixed support checks. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok17_19_31 : clear5 17 19 31=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok17_19_37 : clear5 17 19 37=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok17_19_41 : clear5 17 19 41=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok17_19_43 : clear5 17 19 43=true := by decide +kernel

end SevenSupport

/- Verification for each prime in the stated intervals. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good11_29 {q : ℕ} (gt : 29<q) (pr : q.Prime) (lt : q<153) :
    clear5 11 29 q=true := by
  have t : ∀ i : Fin 153, 29 < i.val → i.val.Prime → i.val ∈ [31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151] := by decide +kernel
  have g : q ∈ [31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok11_29_31
  · exact ok11_29_37
  · exact ok11_29_41
  · exact ok11_29_43
  · exact ok11_29_47
  · exact ok11_29_53
  · exact ok11_29_59
  · exact ok11_29_61
  · exact ok11_29_67
  · exact ok11_29_71
  · exact ok11_29_73
  · exact ok11_29_79
  · exact ok11_29_83
  · exact ok11_29_89
  · exact ok11_29_97
  · exact ok11_29_101
  · exact ok11_29_103
  · exact ok11_29_107
  · exact ok11_29_109
  · exact ok11_29_113
  · exact ok11_29_127
  · exact ok11_29_131
  · exact ok11_29_137
  · exact ok11_29_139
  · exact ok11_29_149
  · exact ok11_29_151

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good11_31 {q : ℕ} (gt : 31<q) (pr : q.Prime) (lt : q<114) :
    clear5 11 31 q=true := by
  have t : ∀ i : Fin 114, 31 < i.val → i.val.Prime → i.val ∈ [37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] := by decide +kernel
  have g : q ∈ [37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok11_31_37
  · exact ok11_31_41
  · exact ok11_31_43
  · exact ok11_31_47
  · exact ok11_31_53
  · exact ok11_31_59
  · exact ok11_31_61
  · exact ok11_31_67
  · exact ok11_31_71
  · exact ok11_31_73
  · exact ok11_31_79
  · exact ok11_31_83
  · exact ok11_31_89
  · exact ok11_31_97
  · exact ok11_31_101
  · exact ok11_31_103
  · exact ok11_31_107
  · exact ok11_31_109
  · exact ok11_31_113

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good11_37 {q : ℕ} (gt : 37<q) (pr : q.Prime) (lt : q<72) :
    clear5 11 37 q=true := by
  have t : ∀ i : Fin 72, 37 < i.val → i.val.Prime → i.val ∈ [41,43,47,53,59,61,67,71] := by decide +kernel
  have g : q ∈ [41,43,47,53,59,61,67,71] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok11_37_41
  · exact ok11_37_43
  · exact ok11_37_47
  · exact ok11_37_53
  · exact ok11_37_59
  · exact ok11_37_61
  · exact ok11_37_67
  · exact ok11_37_71

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good11_41 {q : ℕ} (gt : 41<q) (pr : q.Prime) (lt : q<61) :
    clear5 11 41 q=true := by
  have t : ∀ i : Fin 61, 41 < i.val → i.val.Prime → i.val ∈ [43,47,53,59] := by decide +kernel
  have g : q ∈ [43,47,53,59] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl
  · exact ok11_41_43
  · exact ok11_41_47
  · exact ok11_41_53
  · exact ok11_41_59

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good11_43 {q : ℕ} (gt : 43<q) (pr : q.Prime) (lt : q<57) :
    clear5 11 43 q=true := by
  have t : ∀ i : Fin 57, 43 < i.val → i.val.Prime → i.val ∈ [47,53] := by decide +kernel
  have g : q ∈ [47,53] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl
  · exact ok11_43_47
  · exact ok11_43_53

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good13_23 {q : ℕ} (gt : 23<q) (pr : q.Prime) (lt : q<81) :
    clear5 13 23 q=true := by
  have t : ∀ i : Fin 81, 23 < i.val → i.val.Prime → i.val ∈ [29,31,37,41,43,47,53,59,61,67,71,73,79] := by decide +kernel
  have g : q ∈ [29,31,37,41,43,47,53,59,61,67,71,73,79] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok13_23_29
  · exact ok13_23_31
  · exact ok13_23_37
  · exact ok13_23_41
  · exact ok13_23_43
  · exact ok13_23_47
  · exact ok13_23_53
  · exact ok13_23_59
  · exact ok13_23_61
  · exact ok13_23_67
  · exact ok13_23_71
  · exact ok13_23_73
  · exact ok13_23_79

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good13_29 {q : ℕ} (gt : 29<q) (pr : q.Prime) (lt : q<47) :
    clear5 13 29 q=true := by
  have t : ∀ i : Fin 47, 29 < i.val → i.val.Prime → i.val ∈ [31,37,41,43] := by decide +kernel
  have g : q ∈ [31,37,41,43] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl
  · exact ok13_29_31
  · exact ok13_29_37
  · exact ok13_29_41
  · exact ok13_29_43

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good13_31 {q : ℕ} (gt : 31<q) (pr : q.Prime) (lt : q<43) :
    clear5 13 31 q=true := by
  have t : ∀ i : Fin 43, 31 < i.val → i.val.Prime → i.val ∈ [37,41] := by decide +kernel
  have g : q ∈ [37,41] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl
  · exact ok13_31_37
  · exact ok13_31_41

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good17_19 {q : ℕ} (gt : 19<q) (pr : q.Prime) (lt : q<46) :
    clear5 17 19 q=true := by
  have t : ∀ i : Fin 46, 19 < i.val → i.val.Prime → i.val ∈ [23,29,31,37,41,43] := by decide +kernel
  have g : q ∈ [23,29,31,37,41,43] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok17_19_23
  · exact ok17_19_29
  · exact ok17_19_31
  · exact ok17_19_37
  · exact ok17_19_41
  · exact ok17_19_43

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good17_23 {q : ℕ} (gt : 23<q) (pr : q.Prime) (lt : q<32) :
    clear5 17 23 q=true := by
  have t : ∀ i : Fin 32, 23 < i.val → i.val.Prime → i.val ∈ [29,31] := by decide +kernel
  have g : q ∈ [29,31] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl
  · exact ok17_23_29
  · exact ok17_23_31

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good13_19 {q : ℕ} (gt : 19<q) (pr : q.Prime) (lt : q<317) :
    clear5 13 19 q=true := by
  have t : ∀ i : Fin 317, 19 < i.val → i.val.Prime → i.val ∈ [23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313] := by decide +kernel
  have g : q ∈ [23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok13_19_23
  · exact ok13_19_29
  · exact ok13_19_31
  · exact ok13_19_37
  · exact ok13_19_41
  · exact ok13_19_43
  · exact ok13_19_47
  · exact ok13_19_53
  · exact ok13_19_59
  · exact ok13_19_61
  · exact ok13_19_67
  · exact ok13_19_71
  · exact ok13_19_73
  · exact ok13_19_79
  · exact ok13_19_83
  · exact ok13_19_89
  · exact ok13_19_97
  · exact ok13_19_101
  · exact ok13_19_103
  · exact ok13_19_107
  · exact ok13_19_109
  · exact ok13_19_113
  · exact ok13_19_127
  · exact ok13_19_131
  · exact ok13_19_137
  · exact ok13_19_139
  · exact ok13_19_149
  · exact ok13_19_151
  · exact ok13_19_157
  · exact ok13_19_163
  · exact ok13_19_167
  · exact ok13_19_173
  · exact ok13_19_179
  · exact ok13_19_181
  · exact ok13_19_191
  · exact ok13_19_193
  · exact ok13_19_197
  · exact ok13_19_199
  · exact ok13_19_211
  · exact ok13_19_223
  · exact ok13_19_227
  · exact ok13_19_229
  · exact ok13_19_233
  · exact ok13_19_239
  · exact ok13_19_241
  · exact ok13_19_251
  · exact ok13_19_257
  · exact ok13_19_263
  · exact ok13_19_269
  · exact ok13_19_271
  · exact ok13_19_277
  · exact ok13_19_281
  · exact ok13_19_283
  · exact ok13_19_293
  · exact ok13_19_307
  · exact ok13_19_311
  · exact ok13_19_313

end SevenSupport

/- The first 143 possible supports cannot occur. -/

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma small_cases {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) :
    BroadPair r p := by
  rcases finite_list h with v|v|⟨rfl,rfl,z⟩
  · rcases v with ⟨rfl,rfl,z⟩|⟨rfl,rfl,z⟩|⟨rfl,rfl,z⟩|⟨rfl,rfl,z⟩|⟨rfl,rfl,z⟩|⟨rfl,rfl,z⟩|⟨rfl,rfl,z⟩|⟨rfl,rfl,z⟩|⟨rfl,rfl,z⟩|⟨rfl,rfl,z⟩
    · exact (sweep_empty h (by omega) (good11_29 h.pq h.q0 z)).elim
    · exact (sweep_empty h (by omega) (good11_31 h.pq h.q0 z)).elim
    · exact (sweep_empty h (by omega) (good11_37 h.pq h.q0 z)).elim
    · exact (sweep_empty h (by omega) (good11_41 h.pq h.q0 z)).elim
    · exact (sweep_empty h (by omega) (good11_43 h.pq h.q0 z)).elim
    · exact (sweep_empty h (by omega) (good13_23 h.pq h.q0 z)).elim
    · exact (sweep_empty h (by omega) (good13_29 h.pq h.q0 z)).elim
    · exact (sweep_empty h (by omega) (good13_31 h.pq h.q0 z)).elim
    · exact (sweep_empty h (by omega) (good17_19 h.pq h.q0 z)).elim
    · exact (sweep_empty h (by omega) (good17_23 h.pq h.q0 z)).elim
  · exact v
  exact (sweep_empty h (by omega) (good13_19 h.pq h.q0 z)).elim

end SevenSupport

namespace SevenSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

theorem projected1 : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1.H1 := by
  intro r p a b j i f grp M G S A B Z T q _ hr rp pq r0 p0 q0 ex ab alt ap a4
    bl b12 jl j4 jm il i4 im fl f4 fm v8 nlim height th eq
  have pairs : Pair r p := by
    simp only [Pair,List.mem_cons,List.not_mem_nil,or_false] at grp ⊢
    omega
  have h := make_situation (q:=q) (a:=a) (b:=b) (j:=j) (i:=i) (f:=f)
    pairs hr rp pq r0 p0 q0 ex ab alt ap a4 bl b12 jl j4 jm il i4 im fl f4 fm v8 nlim height th eq
  have v := small_cases h
  simp only [BroadPair,List.mem_cons,List.not_mem_nil,or_false] at v grp
  omega

end SevenSupport

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1.H1 := SevenSupport.projected1
