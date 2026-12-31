import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1

-- Step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1
-- Credit: @a458312

/- Bound the support of an odd fourth power with five primes including 5.

Order the thresholds of the two largest primes and their powers. For r >= 31
the ratio condition leaves 117 supports. Monotonicity and the threshold
costs exclude whole rectangles of exponents on each support. -/

/- Classify the small prime pairs in the fourth-power case containing 3 and 5 but not 7. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def Abundant (r p q : ℕ) : Prop :=
  16*(r-1)*(p-1)*(q-1)<15*r*p*q

lemma ordered_support {s : Finset ℕ} (h : s.card = 5)
    (hs : ∀ i ∈ s, Nat.Prime i ∧ Odd i)
    (h3 : 3 ∈ s) (h5 : 5 ∈ s) (h7 : 7 ∉ s)
    (hf : 2*(∏ x ∈ s, (x-1)) < (∏ x ∈ s, x)) :
    ∃ r p q : ℕ, 11 ≤ r ∧ r < p ∧ p < q ∧
      s = {3,5,r,p,q} ∧ Abundant r p q := by
  obtain ⟨a,b,r,p,q,ab,br,rp,pq,eq,w,v⟩ := ordered h
  have ap := hs a (by rw [eq];simp)
  have bp := hs b (by rw [eq];simp)
  have rr := hs r (by rw [eq];simp)
  rw [eq] at h3 h7 h5
  simp only [mem_insert,mem_singleton] at h3 h7 h5
  obtain ⟨x,hx⟩ := ap.2
  obtain ⟨y,hy⟩ := bp.2
  obtain ⟨z,hz⟩ := rr.2
  have h0 := ap.1.two_le
  have n9 : r ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ rr.1)
  have aa : a = 3 := by omega
  have bb : b = 5 := by omega
  subst aa bb
  refine ⟨r,p,q,by omega,rp,pq,eq,?_⟩
  rw [w,v] at hf
  norm_num only [Nat.reduceSub] at hf
  unfold Abundant
  linarith only [hf]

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

def Pair (r p : ℕ) : Prop :=
  r=11 ∨ r=13 ∨ (r=17 ∧ p≤503) ∨ (r=19 ∧ p≤181) ∨ (r=23 ∧ p≤97) ∨
    (r=29 ∧ p≤61) ∨ (r=31 ∧ p≤59) ∨ (r=37 ∧ p≤47) ∨ (r=41 ∧ p≤47)

lemma gap {x a b : ℕ} (p : x.Prime) (lo : a ≤ x)
    (test : ∀ i : Fin (b-a), ¬Nat.Prime (a+i.val)) : b ≤ x := by
  by_contra! h
  have t := test ⟨x-a,by omega⟩
  simp only [Nat.add_sub_of_le lo] at t
  exact t p

set_option maxHeartbeats 600000 in
lemma floor_pair {r p q : ℕ} (h : Abundant r p q) (hr : 11 ≤ r)
    (rp : r < p) (pq : p < q) (r0 : r.Prime) (p0 : p.Prime) (q0 : q.Prime) :
    Pair r p := by
  have limited {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
      (no : ¬Abundant a b c) (ar : a ≤ r) (bp : b ≤ p) (cq : c ≤ q) : False :=
    no (abundance_lower h ha hb hc ar bp cq)
  have rb : r < 43 := by
    by_contra! h
    have pb : 47 ≤ p := gap (a:=44) p0 (by omega) (by decide +kernel)
    have qb : 53 ≤ q := gap (a:=48) q0 (by omega) (by decide +kernel)
    exact limited (by decide : 1 ≤ 43) (by decide : 1 ≤ 47) (by decide : 1 ≤ 53)
      (by unfold Abundant; decide) h pb qb
  have list : r ∈ [11,13,17,19,23,29,31,37,41] := by
    have t : ∀ i : Fin 43, 11 ≤ i.val → i.val.Prime →
        i.val ∈ [11,13,17,19,23,29,31,37,41] := by decide +kernel
    exact t ⟨r,rb⟩ hr r0
  simp at list
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [Pair]
  · simp [Pair]
  · have v : p ≤ 503 := by
      by_contra! z
      have pb : 509 ≤ p := gap (a:=504) p0 (by omega) (by decide +kernel)
      have qb : 521 ≤ q := gap (a:=510) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 17) (by decide : 1 ≤ 509) (by decide : 1 ≤ 521)
        (by unfold Abundant; decide) le_rfl pb qb
    simp [Pair,v]
  · have v : p ≤ 181 := by
      by_contra! z
      have pb : 191 ≤ p := gap (a:=182) p0 (by omega) (by decide +kernel)
      have qb : 193 ≤ q := gap (a:=192) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 19) (by decide : 1 ≤ 191) (by decide : 1 ≤ 193)
        (by unfold Abundant; decide) le_rfl pb qb
    simp [Pair,v]
  · have v : p ≤ 97 := by
      by_contra! z
      have pb : 101 ≤ p := gap (a:=98) p0 (by omega) (by decide +kernel)
      have qb : 103 ≤ q := gap (a:=102) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 23) (by decide : 1 ≤ 101) (by decide : 1 ≤ 103)
        (by unfold Abundant; decide) le_rfl pb qb
    simp [Pair,v]
  · have v : p ≤ 61 := by
      by_contra! z
      have pb : 67 ≤ p := gap (a:=62) p0 (by omega) (by decide +kernel)
      have qb : 71 ≤ q := gap (a:=68) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 29) (by decide : 1 ≤ 67) (by decide : 1 ≤ 71)
        (by unfold Abundant; decide) le_rfl pb qb
    simp [Pair,v]
  · have v : p ≤ 59 := by
      by_contra! z
      have pb : 61 ≤ p := gap (a:=60) p0 (by omega) (by decide +kernel)
      have qb : 67 ≤ q := gap (a:=62) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 31) (by decide : 1 ≤ 61) (by decide : 1 ≤ 67)
        (by unfold Abundant; decide) le_rfl pb qb
    simp [Pair,v]
  · have v : p ≤ 47 := by
      by_contra! z
      have pb : 53 ≤ p := gap (a:=48) p0 (by omega) (by decide +kernel)
      have qb : 59 ≤ q := gap (a:=54) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 37) (by decide : 1 ≤ 53) (by decide : 1 ≤ 59)
        (by unfold Abundant; decide) le_rfl pb qb
    simp [Pair,v]
  · have v : p ≤ 47 := by
      by_contra! z
      have pb : 53 ≤ p := gap (a:=48) p0 (by omega) (by decide +kernel)
      have qb : 59 ≤ q := gap (a:=54) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 41) (by decide : 1 ≤ 53) (by decide : 1 ≤ 59)
        (by unfold Abundant; decide) le_rfl pb qb
    simp [Pair,v]

end FiveSupport

/- Necessary exponent bounds at 3 and 5. Local sums and upper estimates from the companion H1 proof. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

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

lemma split_five {s : Finset ℕ} {r p q : ℕ} (hr : 11 ≤ r) (rp : r < p) (pq : p < q)
    (he : s = {3,5,r,p,q}) (a : ℕ → ℕ) :
    (∏ i ∈ s, a i) = a 3*(a 5*(a r*(a p*a q))) := by
  rw [he,prod_insert,prod_insert,prod_insert,prod_insert,prod_singleton] <;> simp <;> omega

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

end FiveSupport

/- Treat one or both of the largest primes as additional threshold events. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
lemma upper_denom {p : ℕ} (hp : 3 ≤ p) (e t : ℕ) :
    denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1)) := by
  have h (z : ℕ) (hz : 1 ≤ z) : 1 ≤ if z < t then z else 1 := by split <;> omega
  have p1 : 1 ≤ p^e := Nat.one_le_pow _ _ (by omega)
  unfold denom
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
    denom p e t ≤ ((e+1)*(p-1)^2)*(if p^e < t then p^e else 1) := by
  have one : 1 ≤ (p-1)^2 := Nat.one_le_pow _ _ (by omega)
  have he : 1 ≤ if p^e < t then p^e else 1 := by
    split
    · exact Nat.one_le_pow _ _ (by omega)
    exact le_rfl
  unfold denom
  split
  · exact (Nat.le_mul_of_pos_right _ one).trans (Nat.le_mul_of_pos_right _ he)
  split
  · exact Nat.le_mul_of_pos_right _ he
  rename_i h'
  rw [if_pos (lt_of_not_ge h')]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ one)

lemma six_events {x y z u p g k : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u)
    (hp : 3 ≤ p) (hg : 8 ≤ g) (hk : 0 < k)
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
  have sz := OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.sorted_bound (range 6) v w k pos cut
  have left : (∏ i ∈ range 6, v i^w i) = x*y*z*u*p^g*p^2 := by
    simp [prod_range_succ,v,w]
  have right : (∏ i ∈ range 6, (w i+1)) = 96 := by simp [prod_range_succ,w]
  rw [left,right] at sz
  exact Nat.le_of_mul_le_mul_left (by rw [← pow_succ']; exact sz) hk

def argument (r p q a b j i f : ℕ) := 3^a*5^b*r^j*p^i*q^f

def fiveTau (a b j i f : ℕ) := (a+1)*(b+1)*(j+1)*(i+1)*(f+1)

def price (r p a b j i f : ℕ) := 15*fiveTau a b j i f*(8*(r-1)*(p-1))^2

def Threshold (r p q a b j i f : ℕ) : Prop :=
  ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
    t ≤ 15*(denom 3 a t*(denom 5 b t*(denom r j t*(denom p i t*denom q f t))))

lemma weighted_bound {r p q a b j i f : ℕ} (hr : 11 ≤ r) (rp : r < p) (pq : p < q)
    (hf : 8 ≤ f) (h : Threshold r p q a b j i f) :
    argument r p q a b j i f*q^2 ≤ (price r p a b j i f)^95 := by
  have r1 : 0 < r-1 := by omega
  have p1 : 0 < p-1 := by omega
  have hr0 : 0 < r := by omega
  have hp0 : 0 < p := by omega
  apply six_events (by positivity) (by positivity) (by positivity) (by positivity)
    (by omega) hf (by unfold price fiveTau; positivity)
  intro t le
  have lim := Nat.mul_le_mul_left 15
    (Nat.mul_le_mul (smaller (e:=a) (t:=t) (by decide : 3 ≤ 3))
      (Nat.mul_le_mul (smaller (e:=b) (t:=t) (by decide : 3 ≤ 5))
        (Nat.mul_le_mul (smaller (e:=j) (t:=t) (show 3 ≤ r by omega))
          (Nat.mul_le_mul (smaller (e:=i) (t:=t) (show 3 ≤ p by omega))
            (upper_denom (by omega : 3 ≤ q) f t)))))
  norm_num only [Nat.reduceSub] at lim
  exact (h t le).trans (lim.trans_eq (by unfold price fiveTau;ring))

end FiveSupport

/- An integral arithmetic-geometric mean estimate with five weighted exponents. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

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

lemma counted {r p q a b j i f L : ℕ} (hr : 11 ≤ r) (hp : 13 ≤ p) (hq : 17 ≤ q)
    (h : argument r p q a b j i f < 2^L) :
    3*a+4*b+6*j+7*i+8*f < 2*L := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  have u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) a)
      (Nat.pow_le_pow_left (by decide : 2^4 ≤ 5^2) b))
      (Nat.pow_le_pow_left ((by decide : 2^6 ≤ 11^2).trans (Nat.pow_le_pow_left hr 2)) j))
      (Nat.pow_le_pow_left ((by decide : 2^7 ≤ 13^2).trans (Nat.pow_le_pow_left hp 2)) i))
      (Nat.pow_le_pow_left ((by decide : 2^8 ≤ 17^2).trans (Nat.pow_le_pow_left hq 2)) f)
  unfold argument at h
  have t := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
  simp only [← pow_mul,← pow_add] at u
  rw [mul_comm 2 a,mul_comm 2 b,mul_comm 2 j,mul_comm 2 i,mul_comm 2 f] at u
  simp only [pow_mul _ _ 2, ← mul_pow] at u
  rw [mul_comm 2 L,pow_mul 2 L 2]
  exact u.trans_lt t

lemma tau_by_size {r p q a b j i f L : ℕ} (hr : 11 ≤ r) (hp : 13 ≤ p) (hq : 17 ≤ q)
    (h : argument r p q a b j i f < 2^L) :
    fiveTau a b j i f ≤ ((2*L+32)/5)^5/4032 := by
  have z := counted hr hp hq h
  have u := mean_five (a:=3*(a+1)) (b:=4*(b+1)) (c:=6*(j+1)) (d:=7*(i+1)) (e:=8*(f+1))
    (u:=(2*L+32)/5) (by omega) (by omega)
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  exact le_trans (le_of_eq (by unfold fiveTau;ring)) u

end FiveSupport

/- A uniform estimate that does not assume either p or q is bounded. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1


lemma seven_events {x y z p i q f k : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hi : 8 ≤ i) (hf : 8 ≤ f) (hk : 0 < k)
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
  have sz := OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.sorted_bound (range 7) v w k pos cut
  have left : (∏ a ∈ range 7, v a^w a) = x*y*z*p^i*q^f*p^2*q^2 := by
    simp [prod_range_succ,v,w]
  have right : (∏ a ∈ range 7, (w a+1)) = 288 := by simp [prod_range_succ,w]
  rw [left,right] at sz
  exact Nat.le_of_mul_le_mul_left (by rw [← pow_succ']; exact sz) hk

def smallCost (r a b j i f : ℕ) := 15*fiveTau a b j i f*(8*(r-1))^2

lemma weighted_seven {r p q a b j i f : ℕ} (hr : 11 ≤ r) (rp : r < p) (pq : p < q)
    (hi : 8 ≤ i) (hf : 8 ≤ f) (h : Threshold r p q a b j i f) :
    argument r p q a b j i f*p^2*q^2 ≤ (smallCost r a b j i f)^287 := by
  have r1 : 0 < r-1 := by omega
  have hr0 : 0 < r := by omega
  apply seven_events (by positivity) (by positivity) (by positivity)
    (by omega) (by omega) hi hf (by unfold smallCost fiveTau; positivity)
  intro t le
  have lim := Nat.mul_le_mul_left 15
    (Nat.mul_le_mul (smaller (e:=a) (t:=t) (by decide : 3 ≤ 3))
      (Nat.mul_le_mul (smaller (e:=b) (t:=t) (by decide : 3 ≤ 5))
        (Nat.mul_le_mul (smaller (e:=j) (t:=t) (show 3 ≤ r by omega))
          (Nat.mul_le_mul (upper_denom (by omega : 3 ≤ p) i t)
            (upper_denom (by omega : 3 ≤ q) f t)))))
  norm_num only [Nat.reduceSub] at lim
  exact (h t le).trans (lim.trans_eq (by unfold smallCost fiveTau;ring))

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

lemma squeeze {n k t : ℕ} (tp : 0 < t)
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

end FiveSupport

/- Translate all conditions used in the ordered equation. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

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
  ab : Abundant r p q
  a0 : 0 < a
  a4 : 4 ∣ a
  gb : Grid 5 b
  gj : Grid r j
  gi : Grid p i
  gf : Grid q f
  parity : ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1
  bound : argument r p q a b j i f < 2^2000000
  size : argument r p q a b j i f ≤ (price r p a b j i f*(q-1)^2)^31
  thresh : Threshold r p q a b j i f
  eq : Equation r p q a b j i f

def tauCost (L : ℕ) := ((2*L+32)/5)^5/4032

def Bad (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
  s.card = 5 ∧ 3 ∈ s ∧ 5 ∈ s ∧ 7 ∉ s ∧
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < e p ∧ 4 ∣ e p) ∧
  (∀ p ∈ s, p ≠ 3 → e p % 12 = 0 ∨ (e p % 12 = 8 ∧ p % 9 ≠ 7)) ∧
  Odd (s.filter fun p => e p % 12 = 8 ∧
    (p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8)).card ∧
  (∏ p ∈ s, (e p/2+1))%8 = 1 ∧
  let d := s.card*(6^s.card-1)
  let r := ∏ p ∈ s, p
  let f := ∏ p ∈ s, (p-1)
  let n := ∏ p ∈ s, p^e p
  let k := 3*s.card*(∏ p ∈ s, (e p+1))*f^2
  let c := 5^(s.card-1)
  2*f < r ∧
  n < 3^(2*(Nat.log 3 (3*d)+1)*d) ∧
  n ≤ k^(2^s.card-1) ∧
  (∃ p ∈ s, p^e p ≤ k) ∧
  (∀ p ∈ s, r*(c-(p-1)) ≤ c*(r-2*f)*p*(e p+1)) ∧
  (∀ t : ℕ, (∃ p ∈ s, t ≤ p^e p) →
    t ≤ 3*s.card*(∏ p ∈ s, if t ≤ p then e p+1
        else if t ≤ p^e p then (e p+1)*(p-1)^2 else (e p+1)*p^e p)) ∧
  (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i*(i+1)) +
  (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i)  = 2*(∏ p ∈ s, (e p+1)*p^e p)

lemma begin_size {v : ℕ} (h : v < 3^(2*(Nat.log 3 (3*(5*(6^5-1)))+1)*(5*(6^5-1)))) :
    v < 2^2000000 := by
  have sm : 2*(Nat.log 3 (3*(5*(6^5-1)))+1)*(5*(6^5-1))=855250 := by decide +kernel
  rw [sm] at h
  have f := (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) 855250)
  rw [←pow_mul] at f
  exact h.trans_le (f.trans (Nat.pow_le_pow_right (by decide) (by decide)))

set_option maxHeartbeats 900000 in
lemma setup {s : Finset ℕ} {e : ℕ → ℕ} (h : Bad s e) :
    ∃ r p q : ℕ, s = {3,5,r,p,q} ∧ Situation r p q (e 3) (e 5) (e r) (e p) (e q) := by
  unfold Bad at h
  obtain ⟨hc,h3,h5,h7,hv,md,_,v8,hf,lim,bd,_,_,th,eq⟩ := h
  obtain ⟨r,p,q,hr,rp,pq,rw0,wide⟩ :=
    ordered_support hc (fun z hz => ⟨(hv z hz).1,(hv z hz).2.1⟩) h3 h5 h7 hf
  have rm : r ∈ s := by rw [rw0];simp
  have pm : p ∈ s := by rw [rw0];simp
  have qm : q ∈ s := by rw [rw0];simp
  have r0 := (hv r rm).1
  have p0 := (hv p pm).1
  have q0 := (hv q qm).1
  have ps := floor_pair wide hr rp pq r0 p0 q0
  have aux := split_five hr rp pq rw0
  have t {z : ℕ} (m : z ∈ s) (ne : z ≠ 3) : Grid z (e z) := by
    have g := md z m ne
    have hl := (hv z m).2.2.1
    exact ⟨by omega,(hv z m).2.2.2,Or.inr g⟩
  have gb := t h5 (by decide)
  have gj := t rm (by omega)
  have gi := t pm (by omega)
  have gf := t qm (by omega)
  rw [aux,aux,aux] at eq
  have eq0 : Equation r p q (e 3) (e 5) (e r) (e p) (e q) := by
    simpa only [Equation,moment,geom,scale,←mul_assoc] using eq
  have hp : 13 ≤ p := gap (a:=12) p0 (by omega) (by decide)
  have hq : 17 ≤ q := gap (a:=14) q0 (by omega) (by decide)
  refine ⟨r,p,q,rw0,hr,hp,hq,rp,pq,r0,p0,q0,ps,wide,(hv 3 h3).2.2.1,(hv 3 h3).2.2.2,
    gb,gj,gi,gf,?_,?_,?_,?_,eq0⟩
  · rw [aux] at v8
    simpa only [← mul_assoc] using v8
  · rw [aux,hc] at lim
    apply begin_size
    simpa only [argument,mul_assoc] using lim
  · rw [hc,aux,aux,aux] at bd
    norm_num only [Nat.reducePow,Nat.reduceSub,Nat.reduceMul] at bd
    unfold argument price fiveTau
    convert bd using 1
    · ring
    congr 1
    ring
  intro t le
  have m : ∃ z ∈ s, t ≤ z^e z := by
    rcases le with z|z|z|z|z
    · exact ⟨3,h3,z⟩
    · exact ⟨5,h5,z⟩
    · exact ⟨r,rm,z⟩
    · exact ⟨p,pm,z⟩
    exact ⟨q,qm,z⟩
  have c := th t m
  rw [hc,aux] at c
  exact c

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

/- Uniform height when both of the largest primes are free, and a sharper bound when p is bounded. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1


lemma dual_step {r p q a b j i f L H : ℕ} (h : Situation r p q a b j i f)
    (u : r ≤ 13) (s : argument r p q a b j i f < 2^L)
    (c : (15*tauCost L*96^2)^279 < 2^H) : argument r p q a b j i f < 2^H := by
  have n := weighted_seven h.hr h.rp h.pq h.gi.1 h.gf.1 h.thresh
  rw [mul_assoc] at n
  have d : price r p a b j i f*(q-1)^2 ≤ smallCost r a b j i f*(p^2*q^2) := by
    unfold price smallCost
    rw [mul_pow (8*(r-1)),← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le p 1) 2))
      (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)
  have pl := h.p0.pos
  have ql := h.q0.pos
  have z := squeeze (by positivity : 0 < p^2*q^2) n (h.size.trans (Nat.pow_le_pow_left d 31))
  apply lt_of_le_of_lt z
  apply lt_of_le_of_lt _ c
  apply Nat.pow_le_pow_left
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 15 (tau_by_size h.hr h.hp h.hq s))
    (Nat.pow_le_pow_left (show 8*(r-1)≤96 by omega) 2)

lemma dual_bound {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) (u : r ≤ 13) :
    argument r p q a b j i f < 2^19584 := by
  have a1 := dual_step (H:=29000) h u h.bound (by decide +kernel)
  have a2 := dual_step (H:=20300) h u a1 (by decide +kernel)
  exact dual_step h u a2 (by decide +kernel)

lemma smaller_price {r p : ℕ} (e : Pair r p) (h : 17≤r) :
    (r-1)*(p-1) ≤ 8032 := by
  rcases e with v|v|⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩ <;> omega

lemma ordinary_step {r p q a b j i f L H : ℕ} (h : Situation r p q a b j i f)
    (u : 17 ≤ r) (s : argument r p q a b j i f < 2^L)
    (c : (15*tauCost L*(8*8032)^2)^93 < 2^H) :
    argument r p q a b j i f < 2^H := by
  have t := weighted_bound h.hr h.rp h.pq h.gf.1 h.thresh
  have w := pressure h.q0.pos t h.size
  apply lt_of_le_of_lt w
  apply lt_of_le_of_lt _ c
  apply Nat.pow_le_pow_left
  unfold price
  rw [mul_assoc 8]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 15 (tau_by_size h.hr h.hp h.hq s))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 (smaller_price h.pairs u)) 2)

lemma ordinary_bound {r p q a b j i f : ℕ} (h : Situation r p q a b j i f)
    (u : 17 ≤ r) : argument r p q a b j i f < 2^7680 := by
  have a1 := ordinary_step (H:=11400) h u h.bound (by decide +kernel)
  have a2 := ordinary_step (H:=7900) h u a1 (by decide +kernel)
  exact ordinary_step h u a2 (by decide +kernel)

theorem explicit_height {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) :
    argument r p q a b j i f < 2^19584 := by
  by_cases u : r ≤ 13
  · exact dual_bound h u
  have v := gap (a:=14) (b:=17) h.r0 (by omega) (by decide)
  exact (ordinary_bound h v).trans_le (Nat.pow_le_pow_right (by decide) (by decide))

end FiveSupport

/- At most 231 for the last prime once the third prime reaches 31. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma large_box {r p q a b j i f : ℕ} (h : Situation r p q a b j i f)
    (u : 31 ≤ r) : q < 232 ∧ r ≤ 41 ∧ p ≤ 59 := by
  have v := gap (a:=32) (b:=37) h.p0 (u.trans_lt h.rp) (by decide)
  constructor
  · by_contra! w
    exact (by unfold Abundant; decide +kernel : ¬Abundant 31 37 232)
      (abundance_lower h.ab (by decide) (by decide) (by decide) u v w)
  rcases h.pairs with _|_|_|_|_|_|_|_|_ <;> omega

lemma limited_price {r p q a b j i f : ℕ} (h : Situation r p q a b j i f)
    (u : 31 ≤ r) : (r-1)*((p-1)*(q-1)) ≤ 40*(58*231) := by
  obtain ⟨z,x,y⟩ := large_box h u
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))

lemma small_step {r p q a b j i f L H : ℕ} (h : Situation r p q a b j i f)
    (u : 31 ≤ r) (s : argument r p q a b j i f < 2^L)
    (c : (15*tauCost L*(8*(40*(58*231)))^2)^31 < 2^H) :
    argument r p q a b j i f < 2^H := by
  apply lt_of_le_of_lt h.size
  apply lt_of_le_of_lt _ c
  apply Nat.pow_le_pow_left
  unfold price
  rw [mul_assoc, ← mul_pow, mul_assoc 8, mul_assoc 8, mul_assoc (r-1)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 15 (tau_by_size h.hr h.hp h.hq s))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 (limited_price h u)) 2)

lemma boxed {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) (u : 31 ≤ r) :
    argument r p q a b j i f < 2^2688 := by
  have s := small_step (H:=4200) h u h.bound (by decide +kernel)
  have t := small_step (H:=2800) h u s (by decide +kernel)
  exact small_step h u t (by decide +kernel)

end FiveSupport

/- Kernel evaluation of interval certificates for fixed support. -/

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

def feasible (a b j i f : Axis) : Bool :=
  let u := a.small*b.small*j.small*i.small*f.small
  let v := a.large*b.large*j.large*i.large*f.large
  let x := a.m0*b.m0*j.m0*i.m0*f.m0
  let y := a.m1*b.m1*j.m1*i.m1*f.m1
  let w := a.g0*b.g0*j.g0*i.g0*f.g0
  let z := a.g1*b.g1*j.g1*i.g1*f.g1
  decide (x*v+z*u ≤ 2*u*v) &&
  decide (2*u*v ≤ y*u+w*v) &&
  decide (a.bottom*b.bottom*j.bottom*i.bottom*f.bottom < 2^2688) &&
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
  sweep5 99 ⟨3,0,425⟩ ⟨5,0,195⟩ ⟨r,0,90⟩ ⟨p,0,90⟩ ⟨q,0,90⟩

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
lemma stack {d n d' n' x y z w : ℕ} (a : d*x ≤ n*y) (b : d'*z ≤ n'*w) :
    d*d'*(x*z) ≤ n*n'*(y*w) := by
  simpa only [mul_mul_mul_comm d x d' z,mul_mul_mul_comm n y n' w] using Nat.mul_le_mul a b

lemma alive {r p q a b j i f : ℕ} {A B J I F : Axis}
    (h : Situation r p q a b j i f) (qt : 31 ≤ r)
    (va : Placed A 3 a) (vb : Placed B 5 b) (vj : Placed J r j)
    (vi : Placed I p i) (vf : Placed F q f) :
    feasible A B J I F = true := by
  have hr : 3 ≤ r := (by decide : 3≤11).trans h.hr
  have hp : 3 ≤ p := (by decide : 3≤13).trans h.hp
  have hq : 3 ≤ q := (by decide : 3≤17).trans h.hq
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := va.data (by decide) (h.ga (by omega)).1
  obtain ⟨b1,b2,b3,b4,b5,b6⟩ := vb.data (by decide) h.gb.1
  obtain ⟨j1,j2,j3,j4,j5,j6⟩ := vj.data hr h.gj.1
  obtain ⟨i1,i2,i3,i4,i5,i6⟩ := vi.data hp h.gi.1
  obtain ⟨f1,f2,f3,f4,f5,f6⟩ := vf.data hq h.gf.1
  have pp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (scale_pos (by decide : 3 ≤ 3) a) (scale_pos (by decide : 3 ≤ 5) b))
      (scale_pos hr j)) (scale_pos hp i)) (scale_pos hq f)
  have cut := add_ranges pp h.eq
    (stack (stack (stack (stack a1 b1) j1) i1) f1)
    (stack (stack (stack (stack a2 b2) j2) i2) f2)
    (stack (stack (stack (stack a3 b3) j3) i3) f3)
    (stack (stack (stack (stack a4 b4) j4) i4) f4)
  have ht := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a5 b5) j5) i5) f5
  have z := ht.trans_lt (boxed h qt)
  have fee (t : ℕ) (le : t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) :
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

end FiveSupport

/- Soundness of recursive splitting and coverage of the initial box. -/

namespace FiveSupport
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
    (valid : ∀ {A B J I F}, Placed A 3 a → Placed B 5 b → Placed J r j →
      Placed I p i → Placed F q f → gate A B J I F = true)
    (va : Placed A 3 a) (vb : Placed B 5 b) (vj : Placed J r j)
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
    (h : Situation r p q a b j i f) (qt : 31 ≤ r)
    (va : Placed A 3 a) (vb : Placed B 5 b) (vj : Placed J r j)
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

end FiveSupport

/- The initial certificate contains every admissible exponent vector for r at least 31. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma sweep_empty {r p q a b j i f : ℕ} (h : Situation r p q a b j i f)
    (u : 31 ≤ r) (verified : clear5 r p q=true) : False := by
  have hr := h.hr
  have rp := h.rp
  have pq := h.pq
  have hr0 := h.r0.pos
  have hp0 := h.p0.pos
  have hq0 := h.q0.pos
  have le (t : ℕ) (d : t ∣ 3^a*5^b*r^j*p^i*q^f) : t ≤ 2^2688 :=
    (Nat.le_of_dvd (by positivity) d).trans (boxed h u).le
  have asmall := le (3^a) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  have bsmall := le (5^b) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have jsmall := le (r^j) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have ismall := le (p^i) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have fs := le (q^f) (dvd_mul_left _ _)
  have jcap {x : ℕ} (hx : 31 ≤ x) : 2^2688 < x^degree x (90+1) :=
    (by decide +kernel : 2^2688 < 31^(6*(90+1+1))).trans_le ((Nat.pow_le_pow_left hx _).trans
      (Nat.pow_le_pow_right (by omega) (broad_grid (by omega))))
  change sweep5 99 ⟨3,0,425⟩ ⟨5,0,195⟩ ⟨r,0,90⟩ ⟨p,0,90⟩ ⟨q,0,90⟩ = true at verified
  exact descend (A:=⟨3,0,425⟩) (B:=⟨5,0,195⟩) (J:=⟨r,0,90⟩)
    (I:=⟨p,0,90⟩) (F:=⟨q,0,90⟩) h u
    (placed_from_power (by decide) (h.ga (by omega)) asmall (u:=425) (by decide +kernel))
    (placed_from_power (by decide) h.gb bsmall (u:=195) (by decide +kernel))
    (placed_from_power (by omega) h.gj jsmall (jcap u))
    (placed_from_power (by omega) h.gi ismall (jcap (by omega)))
    (placed_from_power (by omega) h.gf fs (jcap (by omega))) 99 verified

end FiveSupport

/- The last prime is determined by the four prefix exponents and the final exponent. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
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

lemma sum_bounds {q b c f : ℕ} (hq : 1 < q) (hb : 0 < b) (hf : 0 < f) :
    let l := f*b+c
    let s := ∑ j ∈ range f, q^j*((j+1)*b+c)
    l*q^(f-1) ≤ s ∧ (q-1)*s < l*q^f := by
  dsimp only
  constructor
  · have h := Finset.single_le_sum (f:=fun j => q^j*((j+1)*b+c))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show f-1 < f by omega))
    rw [Nat.sub_add_cancel hf, mul_comm (q^(f-1))] at h
    exact h
  · have lim : (∑ j ∈ range f, q^j*((j+1)*b+c)) ≤
        (∑ j ∈ range f, q^j)*(f*b+c) := by
      rw [sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Finset.mem_range.mp hj)) _)
    have geom : (q-1)*(∑ j ∈ range f, q^j) + 1 = q^f := by
      clear lim hf
      induction f with
      | zero => simp
      | succ f ih =>
        rw [sum_range_succ,pow_succ]
        have e := congrArg (fun z : ℕ => z*q^f)
          (Nat.sub_add_cancel (show 1 ≤ q by omega))
        linarith only [ih,e]
    have eq := congrArg (fun z : ℕ => z*(f*b+c)) geom
    have pos : 0 < f*b+c := by positivity
    linarith only [Nat.mul_le_mul_left (q-1) lim,eq,pos]

lemma force_last {q f a b c : ℕ} (hq : 1 < q) (hb : 0 < b) (hf : 0 < f)
    (e : a*(q^f*(f+1)) =
      b*(∑ j ∈ range (f+1),q^j*(j+1)) + c*(∑ j ∈ range (f+1),q^j)) :
    let h := (f+1)*a-((f+1)*b+c)
    0 < h ∧ q = (f*b+c-1)/h+1 := by
  let h := (f+1)*a-((f+1)*b+c)
  let r := ∑ j ∈ range f, q^j*((j+1)*b+c)
  have he : h*q^f = r := by
    have shift : (f+1)*a*q^f = ((f+1)*b+c)*q^f + r := by
      have er : r = (∑ j ∈ range f,q^j*(j+1))*b + (∑ j ∈ range f,q^j)*c := by
        unfold r
        rw [sum_mul,sum_mul,← sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [sum_range_succ,sum_range_succ] at e
      linarith only [e,er]
    unfold h
    rw [Nat.sub_mul,shift,Nat.add_sub_cancel_left]
  have low : (f*b+c)*q^(f-1) ≤ r := (sum_bounds hq hb hf).1
  have high : (q-1)*r < (f*b+c)*q^f := (sum_bounds hq hb hf).2
  rw [← he] at low high
  have qpos : 0 < q := by omega
  have lh : (q-1)*h < f*b+c := by
    apply (Nat.mul_lt_mul_right (show 0 < q^f by positivity)).mp
    rwa [mul_assoc]
  have rh : f*b+c ≤ q*h := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q^(f-1) by positivity)
    rw [mul_comm q h, mul_assoc, ← pow_succ', Nat.sub_add_cancel hf]
    exact low
  have pos : 0 < f*b+c := by positivity
  have hp : 0 < h := by by_contra! h0; rw [show h = 0 by omega,mul_zero] at rh; omega
  have upper := (Nat.div_lt_iff_lt_mul hp).mpr (show f*b+c-1 < q*h by omega)
  have lower := (Nat.le_div_iff_mul_le hp).mpr (show (q-1)*h ≤ f*b+c-1 by omega)
  exact ⟨hp,show q = (f*b+c-1)/h+1 by omega⟩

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
  have u := force_last (show 1 < p by omega) ha he eq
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

end FiveSupport

/- Four prescribed prime powers leave only a one-dimensional test. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1


def prodM (r p a b j i : ℕ) :=
  moment 3 (a+1)*moment 5 (b+1)*moment r (j+1)*moment p (i+1)

def prodG (r p a b j i : ℕ) :=
  geom 3 (a+1)*geom 5 (b+1)*geom r (j+1)*geom p (i+1)

def prodS (r p a b j i : ℕ) :=
  scale 3 a*scale 5 b*scale r j*scale p i

lemma ceiling {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) :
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
  have a1 := And.intro (odd_moment (by decide : Odd 3) h.a4)
    (coarse (by decide : 3 ≤ 3) h.a0).2.2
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
-- Credit: @a458312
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
-- Credit: @a458312
def screen (a b c g r : ℕ) : Bool :=
  let v := (g+1)*(2*c)-((g+1)*a+b)
  let p := (g*a+b-1)/v+1
  v == 0 || Nat.ble p r || (a+b)%(p^8) != (p*b)%(p^8)

def lastScan (x y z r l : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, a => Nat.ble (2*z) (l^(a-1)) ||
      (screen x y z a r && lastScan x y z r l k (a+16))

lemma start_index {a g : ℕ} (h : (a*(g/2+1))%8=1) (h4 : 4 ∣ g) (hg : 8 ≤ g) :
    8+(2*a+6)%16 ≤ g ∧ (8+(2*a+6)%16)%16 = g%16 := by
  have inv : ∀ i j : Fin 8, i.val*j.val%8=1 → i.val=j.val := by decide
  have a8 : a%8 = (g/2+1)%8 :=
    inv ⟨a%8,by omega⟩ ⟨(g/2+1)%8,by omega⟩ (by
      dsimp only
      rwa [← Nat.mul_mod])
  omega

lemma scan_catches {x y z r p g l : ℕ} (hl : 0 < l) (le : l ≤ p)
    (lt : r < p) (hpow : p^(g-1)<2*z)
    (hv : 0 < (g+1)*(2*z)-((g+1)*x+y))
    (base : p=(g*x+y-1)/((g+1)*(2*z)-((g+1)*x+y))+1)
    (hit : (x+y)%p^8=(p*y)%p^8)
    {k a : ℕ} (h : a ≤ g) (hq : a%16=g%16) (hi : g < a+16*k) :
    lastScan x y z r l k a = false := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    have cap := (Nat.pow_le_pow_right hl (Nat.sub_le_sub_right h 1)).trans_lt
      ((Nat.pow_le_pow_left le (g-1)).trans_lt hpow)
    have cut : Nat.ble (2*z) (l^(a-1)) = false :=
      Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp cap.not_ge)
    rw [lastScan,cut,Bool.false_or]
    by_cases w : a=g
    · subst a
      have up : Nat.ble p r = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp lt.not_ge)
      have no : screen x y z g r = false := by
        unfold screen
        dsimp only
        rw [← base,up,hit]
        simp [hv.ne']
      rw [no,Bool.false_and]
    rw [ih (a:=a+16) (by omega) (by omega) (by omega),Bool.and_false]

end FiveSupport

/- A simultaneous upper envelope for both free prime factors. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma no_four_wide {r p q b j i f : ℕ} (hr : 11 ≤ r) (hp : 101 ≤ p) (hq : 101 ≤ q)
    (hb : 8 ≤ b) (hj : 8 ≤ j) (hi : 8 ≤ i) (hf : 8 ≤ f) :
    ¬ Equation r p q 4 b j i f := by
  intro eq
  unfold Equation at eq
  rw [show moment 3 (4+1)=547 by decide +kernel,
      show geom 3 (4+1)=121 by decide +kernel,
      show scale 3 4=405 by decide +kernel] at eq
  have x := edge (by decide : 3 ≤ 5) le_rfl hb
  have y := edge (by decide : 3 ≤ 11) hr hj
  have z := edge (by decide : 3 ≤ 101) hp hi
  have t := edge (by decide : 3 ≤ 101) hq hf
  have m := Nat.mul_le_mul (Nat.mul_le_mul x.1 y.1) (Nat.mul_le_mul z.1 t.1)
  have g := Nat.mul_le_mul (Nat.mul_le_mul x.2 y.2) (Nat.mul_le_mul z.2 t.2)
  norm_num only [Nat.reduceSub] at m g
  have pos := Nat.mul_pos
    (Nat.mul_pos (scale_pos (by decide : 3 ≤ 5) b) (scale_pos (by omega : 3 ≤ r) j))
    (Nat.mul_pos (scale_pos (by omega : 3 ≤ p) i) (scale_pos (by omega : 3 ≤ q) f))
  linarith only [m,g,pos,eq]

lemma wide_grid {r p q a b j i f : ℕ} (h : Situation r p q a b j i f)
    (hp : 101 ≤ p) : Grid 3 a := by
  have pq := h.pq
  have a0 := h.a0
  have a4 := h.a4
  have ne : a≠4 := by
    rintro rfl
    exact no_four_wide h.hr hp (by omega) h.gb.1 h.gj.1 h.gi.1 h.gf.1 h.eq
  exact ⟨by omega,a4,Or.inl rfl⟩

lemma free_edge {r p e : ℕ} (hr : 3 ≤ r) (hp : r ≤ p) :
    (r-1)*((e+1)*geom p (e+1)) ≤ r*scale p e := by
  obtain ⟨b,_⟩ := telescoping (hr.trans hp) e
  have cmp := ratio_step (by omega : 1 ≤ r) hp
  have u : (e+1)*((p-1)*geom p (e+1)) ≤ p*scale p e := by
    unfold scale
    linarith only [Nat.mul_le_mul_left (e+1) (show (p-1)*geom p (e+1)≤p*p^e by omega)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
  linarith only [Nat.mul_le_mul_right (scale p e) cmp,Nat.mul_le_mul_left (r-1) u]

def threeM (r a b j : ℕ) := moment 3 (a+1)*moment 5 (b+1)*moment r (j+1)
def threeG (r a b j : ℕ) := geom 3 (a+1)*geom 5 (b+1)*geom r (j+1)
def threeS (r a b j : ℕ) := scale 3 a*scale 5 b*scale r j

lemma low3 {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) :
    let x := threeM r a b j
    let y := threeG r a b j
    let z := threeS r a b j
    x ≤ 2*z ∧ (i+1)*(f+1)*x+y ≤ 2*(i+1)*(f+1)*z := by
  let x := threeM r a b j
  let y := threeG r a b j
  let z := threeS r a b j
  have eq : x*moment p (i+1)*moment q (f+1)+y*geom p (i+1)*geom q (f+1) =
      2*(z*scale p i*scale q f) := h.eq
  have pp := h.p0.pos
  have qp := h.q0.pos
  have hp := h.hp
  have hq := h.hq
  have ht := coarse (by omega : 3 ≤ p) (lt_of_lt_of_le (by decide : 0<8) h.gi.1)
  have kt := coarse (by omega : 3 ≤ q) (lt_of_lt_of_le (by decide : 0<8) h.gf.1)
  have m := Nat.mul_le_mul_left x (Nat.mul_le_mul ht.1.le kt.1.le)
  have g := Nat.mul_le_mul_left y (Nat.mul_le_mul ht.2.1.le kt.2.1.le)
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (scale_pos (by omega : 3 ≤ p) i)
      (scale_pos (by omega : 3 ≤ q) f))
    change x*(scale p i*scale q f) ≤ 2*z*(scale p i*scale q f)
    linarith only [eq,m,Nat.zero_le (y*geom p (i+1)*geom q (f+1))]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p^i*q^f by positivity)
  change ((i+1)*(f+1)*x+y)*(p^i*q^f) ≤ 2*(i+1)*(f+1)*z*(p^i*q^f)
  unfold scale at eq m
  linarith only [eq,m,g]

end FiveSupport

/- The digit count for p and q is 81 or at least 117. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 650000 in
lemma high3 {r p q a b j i f P d : ℕ} (h : Situation r p q a b j i f)
    (lo : 3 ≤ P) (le : P ≤ p) (den : d ≤ (i+1)*(f+1)) :
    let x := threeM r a b j
    let y := threeG r a b j
    let z := threeS r a b j
    (P-1)^2*(2*d*z) ≤ P^2*(d*x+y) := by
  let x := threeM r a b j
  let y := threeG r a b j
  let z := threeS r a b j
  have eq : x*moment p (i+1)*moment q (f+1)+y*geom p (i+1)*geom q (f+1) =
      2*(z*scale p i*scale q f) := h.eq
  have lq := le.trans h.pq.le
  have t := Nat.mul_le_mul (edge lo le h.gi.1).1 (edge lo lq h.gf.1).1
  have g := Nat.mul_le_mul (free_edge (e:=i) lo le) (free_edge (e:=f) lo lq)
  have w := Nat.mul_le_mul_left ((P-1)^2*(geom p (i+1)*geom q (f+1))) den
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (scale_pos (lo.trans le) i)
    (scale_pos (lo.trans lq) f))
  change (P-1)^2*(2*d*z)*(scale p i*scale q f) ≤ P^2*(d*x+y)*(scale p i*scale q f)
  linarith only [congrArg (fun z : ℕ => d*(P-1)^2*z) eq,
    Nat.mul_le_mul_left (d*x) t, Nat.mul_le_mul_left y g, Nat.mul_le_mul_left y w]

def tailDigits (U V x z : ℕ) :=
  if 162*U*V < 81*x*V+z*U then 117 else 81

lemma digits_fit {r p q a b j i f U V x z : ℕ} (h : Situation r p q a b j i f)
    (s : threeS r a b j*x ≤ U*threeM r a b j)
    (t : threeS r a b j*z ≤ V*threeG r a b j) :
    tailDigits U V x z ≤ (i+1)*(f+1) := by
  have hi := h.gi.1
  have hf := h.gf.1
  have di := h.gi.2.1
  have df := h.gf.2.1
  have pos := Nat.mul_pos
    (Nat.mul_pos (scale_pos (by decide : 3 ≤ 3) a) (scale_pos (by decide : 3 ≤ 5) b))
      (scale_pos ((by decide : 3 ≤ 11).trans h.hr) j)
  change 0 < threeS r a b j at pos
  unfold tailDigits
  split
  · rename_i gt
    by_cases vi : i=8
    · by_cases vf : f=8
      · have d := (low3 h).2
        rw [vi,vf] at d
        exfalso
        linarith only [Nat.mul_lt_mul_of_pos_left gt pos,Nat.mul_le_mul_right V s,
          Nat.mul_le_mul_right U t,Nat.mul_le_mul_left (U*V) d]
      exact Nat.mul_le_mul (by omega : 9 ≤ i+1) (by omega : 13 ≤ f+1)
    exact Nat.mul_le_mul (by omega : 13 ≤ i+1) (by omega : 9 ≤ f+1)
  exact Nat.mul_le_mul (by omega : 9 ≤ i+1) (by omega : 9 ≤ f+1)

end FiveSupport

/- Two levels of the cutoff suffice to isolate a thin part of the prefix grid. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def corner (a b j : ℕ) : Prop := a≤32 ∧ 1200≤b ∧ 2200≤j

def cutoff (a b j : ℕ) : ℕ :=
  if a≤32 ∧ 1200≤b ∧ 2200≤j then 2^37 else 2^30

def feasible3 (a b j : Axis) : Bool :=
  let U := a.small*b.small*j.small
  let V := a.large*b.large*j.large
  let x := a.m0*b.m0*j.m0
  let y := a.m1*b.m1*j.m1
  let z := a.g1*b.g1*j.g1
  let w := a.g0*b.g0*j.g0
  let d := tailDigits U V x z
  let P := cutoff a.high b.low j.low
  decide (x ≤ 2*U) &&
  decide ((P-1)^2*(2*d*U*V) ≤ P^2*(d*y*U+w*V))

def choose3 (a b j : Axis) : ℕ :=
  let v := max (max a.score b.score) j.score
  if a.score=v then 0 else if b.score=v then 1 else 2

def scan3 (gate : Axis → Axis → Axis → Bool) (pick : Axis → Axis → Axis → ℕ) :
    ℕ → Axis → Axis → Axis → Bool :=
  Nat.rec (motive:= fun _ => Axis → Axis → Axis → Bool)
  (fun _ _ _ => false)
  (fun _ run a b j =>
    if gate a b j then
      match pick a b j with
      | 0 => run a.left b j && run a.right b j
      | 1 => run a b.left j && run a b.right j
      | _ => run a b j.left && run a b j.right
    else true)

def clear3 (r : ℕ) := scan3 feasible3 choose3 70 ⟨3,0,3090⟩ ⟨5,0,1410⟩ ⟨r,0,950⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
lemma verified_11 : clear3 11 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
lemma verified_13 : clear3 13 = true := by decide +kernel

end FiveSupport

/- An admissible prefix survives each interval comparison. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma fee_low (a b j : ℕ) : 101 ≤ cutoff a b j := by
  unfold cutoff
  split <;> decide

lemma fee_mono {a b j v w t : ℕ} (a1 : a ≤ v) (a2 : w ≤ b) (a3 : t ≤ j) :
    cutoff v w t ≤ cutoff a b j := by
  unfold cutoff
  split_ifs <;> omega

lemma scale_range {U V X Y Z x y w P d : ℕ} (pos : 0 < Z)
    (lt : X ≤ 2*Z) (h : (P-1)^2*(2*d*Z) ≤ P^2*(d*X+Y))
    (h1 : Z*x ≤ U*X) (h2 : V*X ≤ Z*y) (h3 : U*Y ≤ Z*w) :
    x ≤ 2*U ∧ (P-1)^2*(2*d*U*V) ≤ P^2*(d*y*U+w*V) := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [h1,Nat.mul_le_mul_left U lt]
  apply Nat.le_of_mul_le_mul_left _ pos
  linarith only [Nat.mul_le_mul_left (U*V) h,Nat.mul_le_mul_left (P^2*d*U) h2,
    Nat.mul_le_mul_left (P^2*V) h3]

set_option maxHeartbeats 600000 in
lemma alive3 {r p q a b j i f : ℕ} {A B J : Axis}
    (h : Situation r p q a b j i f) (hp : cutoff a b j ≤ p)
    (va : Placed A 3 a) (vb : Placed B 5 b) (vj : Placed J r j) :
    feasible3 A B J = true := by
  have hr := (by decide : 3≤11).trans h.hr
  have ga := wide_grid h ((fee_low a b j).trans hp)
  obtain ⟨a1,a2,a3,a4,_⟩ := va.data (by decide) ga.1
  obtain ⟨b1,b2,b3,b4,_⟩ := vb.data (by decide) h.gb.1
  obtain ⟨j1,j2,j3,j4,_⟩ := vj.data hr h.gj.1
  have pos := Nat.mul_pos
    (Nat.mul_pos (scale_pos (by decide : 3 ≤ 3) a) (scale_pos (by decide : 3 ≤ 5) b))
      (scale_pos hr j)
  have bound := fee_mono (Axis.bounds va.atIndex).2 (Axis.bounds vb.atIndex).1
    (Axis.bounds vj.atIndex).1
  have t := digits_fit h (stack (stack a1 b1) j1) (stack (stack a2 b2) j2)
  have u := high3 h ((by decide : 3≤101).trans (fee_low _ _ _)) (bound.trans hp) t
  unfold feasible3
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact scale_range pos (low3 h).1 u (stack (stack a1 b1) j1)
    (stack (stack a3 b3) j3) (stack (stack a4 b4) j4)

end FiveSupport

/- Uniform control of the fourth prime before the threshold test. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma descend3 {r a b j : ℕ} {A B J : Axis}
    (gate : Axis → Axis → Axis → Bool)
    (pick : Axis → Axis → Axis → ℕ)
    (valid : ∀ {A B J}, Placed A 3 a → Placed B 5 b → Placed J r j →
      gate A B J = true)
    (va : Placed A 3 a) (vb : Placed B 5 b) (vj : Placed J r j)
    (depth : ℕ)
    (ok : scan3 gate pick depth A B J=true) : False := by
  induction depth generalizing A B J with
  | zero => exact Bool.false_ne_true ok
  | succ depth ih =>
    have pass := valid va vb vj
    change (if gate A B J then
       match pick A B J with
       | 0 => scan3 gate pick depth A.left B J && scan3 gate pick depth A.right B J
       | 1 => scan3 gate pick depth A B.left J && scan3 gate pick depth A B.right J
       | _ => scan3 gate pick depth A B J.left && scan3 gate pick depth A B J.right
      else true)=true at ok
    rw [if_pos pass] at ok
    split at ok
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases va.part with z|z
      · exact ih z vb vj le
      exact ih z vb vj ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vb.part with z|z
      · exact ih va z vj le
      exact ih va z vj ri
    · obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp ok
      rcases vj.part with z|z
      · exact ih va vb z le
      exact ih va vb z ri

set_option maxHeartbeats 600000 in
lemma local_price {r p q a b j i f : ℕ} (h : Situation r p q a b j i f)
    (u : r ≤ 13) : p < cutoff a b j := by
  by_contra! hp
  have ga := wide_grid h ((fee_low a b j).trans hp)
  have rg : r = 11 ∨ r = 13 := by
    rcases h.pairs with _|_|_|_|_|_|_|_|_ <;> omega
  have tested : clear3 r = true := by
    rcases rg with rfl|rfl
    · exact verified_11
    exact verified_13
  have hr := h.hr

  have hr0 := h.r0.pos
  have hp0 := h.p0.pos
  have hq0 := h.q0.pos
  have le (t : ℕ) (d : t ∣ 3^a*5^b*r^j*p^i*q^f) : t ≤ 2^19584 :=
    (Nat.le_of_dvd (by positivity) d).trans (dual_bound h u).le
  have asmall := le (3^a) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  have bsmall := le (5^b) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have jsmall := le (r^j) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have cap : 2^19584 < r^degree r (950+1) :=
    (by decide +kernel : 2^19584 < 11^(6*(950+1+1))).trans_le ((Nat.pow_le_pow_left hr _).trans
      (Nat.pow_le_pow_right (by omega) (broad_grid (by omega))))
  exact descend3 (A:=⟨3,0,3090⟩) (B:=⟨5,0,1410⟩) (J:=⟨r,0,950⟩) feasible3 choose3
    (fun va vb vj => alive3 h hp va vb vj)
    (placed_from_power (by decide) ga asmall (u:=3090) (by decide +kernel))
    (placed_from_power (by decide) h.gb bsmall (u:=1410) (by decide +kernel))
    (placed_from_power (by omega) h.gj jsmall cap) 70 tested

end FiveSupport

/- Even the exceptional prefix is inconsistent with the threshold constraints. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

def stage (x e t : ℕ) := if t ≤ x then 1 else if t ≤ x^e then x^2 else x^e

lemma charge {x e t : ℕ} : denom x e t ≤ (e+1)*stage x e t := by
  unfold denom stage scale
  split
  · rw [mul_one]
  split
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)
  exact le_rfl

lemma stage_early {x e t : ℕ} (p : 0 < x) (h : t ≤ x^e) : stage x e t ≤ x^2 := by
  unfold stage
  rw [if_pos h]
  split
  · exact Nat.one_le_pow _ _ p
  exact le_rfl

lemma stage_late {x e : ℕ} (p : 0 < x) (h : 2 ≤ e) (t : ℕ) : stage x e t ≤ x^e := by
  unfold stage
  split
  · exact Nat.one_le_pow _ _ p
  split
  · exact Nat.pow_le_pow_right p h
  exact le_rfl

lemma double_charge {x k p i q f : ℕ} (hk : 0 < k) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hi : 8 ≤ i) (hf : 8 ≤ f)
    (h : ∀ t : ℕ, t ≤ x → t ≤ k*stage p i t*stage q f t) :
    x ≤ (k*(k*p^2)^3)^3 := by
  have up : min x (p^i) ≤ (k*p^2)^3 := by
    refine (brief (by positivity : 0 < k*p^2) hq (by omega : 4 ≤ f) ?_).1
    intro t ht
    obtain ⟨ta,tb⟩ := le_min_iff.mp ht
    exact (h t ta).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k
      (stage_early (by omega) tb)))
  refine (brief (by positivity : 0 < k*(k*p^2)^3) hq (by omega : 4 ≤ f) ?_).1
  intro t ht
  apply (h t ht).trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  by_cases u : t ≤ p^i
  · have l := Nat.le_mul_of_pos_left (p^2) hk
    exact (stage_early (by omega) u).trans (l.trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right (by positivity : 0 < k*p^2)
        (by decide : 1 ≤ 3)))
  rw [min_eq_right ((le_of_not_ge u).trans ht)] at up
  exact (stage_late (by omega) (by omega : 2 ≤ i) t).trans up

def budget3 := 15*tauCost 19584*3^32*16*144

lemma corner_test {r p q a b j i f : ℕ} (h : Situation r p q a b j i f)
    (u : r ≤ 13) (aa : a ≤ 32) (bs : 1200 ≤ b) (js : 2200 ≤ j) :
    5^1200 ≤ (budget3*(budget3*p^2)^3)^3 := by
  have hr := h.hr
  have hp := h.hp
  have hq := h.hq
  have v := tau_by_size hr hp hq (dual_bound h u)
  have w : 15*fiveTau a b j i f*3^a*16*(r-1)^2 ≤ budget3 :=
    Nat.mul_le_mul (Nat.mul_le_mul_right 16 (Nat.mul_le_mul
      (Nat.mul_le_mul_left 15 v) (Nat.pow_le_pow_right (by decide) aa)))
      (Nat.pow_le_pow_left (by omega : r-1 ≤ 12) 2)
  refine double_charge (by decide +kernel : 0 < budget3) (by omega : 3 ≤ p)
    (by omega : 3 ≤ q) h.gi.1 h.gf.1 ?_
  intro t ht
  have tb : t ≤ 5^b := ht.trans (Nat.pow_le_pow_right (by decide) bs)
  have tj : t ≤ r^j := ht.trans ((Nat.pow_le_pow_left (by omega : 5 ≤ r) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))
  have a1 := (charge (x:=3) (e:=a) (t:=t)).trans (Nat.mul_le_mul_left _
    (stage_late (by decide) (by have := h.a0;have := h.a4;omega : 2≤a) t))
  have b1 := smaller (t:=t) (e:=b) (by decide : 3≤5)
  have j1 := smaller (t:=t) (e:=j) (show 3≤r by omega)
  rw [if_neg tb.not_gt,mul_one] at b1
  rw [if_neg tj.not_gt,mul_one] at j1
  have c := Nat.mul_le_mul_left 15 (Nat.mul_le_mul a1
    (Nat.mul_le_mul b1 (Nat.mul_le_mul j1
      (Nat.mul_le_mul (charge (x:=p) (e:=i) (t:=t)) (charge (x:=q) (e:=f) (t:=t))))))
  apply (h.thresh t (Or.inr (Or.inl tb))).trans
  apply c.trans
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ w))
  unfold fiveTau
  norm_num only [Nat.reduceSub,Nat.reducePow]
  exact le_of_eq (by ring)
  
end FiveSupport

/- The fourth prime is always less than 2^30. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma p_small {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) :
    p < 2^30 := by
  by_cases u : r ≤ 13
  · have c := local_price h u
    unfold cutoff at c
    split at c
    · rename_i v
      obtain ⟨aa,bs,js⟩ := v
      have fail := corner_test h u aa bs js
      have up := Nat.pow_le_pow_left (Nat.mul_le_mul_left budget3
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left budget3 (Nat.pow_le_pow_left c.le 2)) 3)) 3
      exact False.elim ((by decide +kernel :
        (budget3*(budget3*(2^37)^2)^3)^3 < 5^1200).not_ge (fail.trans up))
    exact c
  rcases h.pairs with _|_|_|_|_|_|_|_|_ <;> omega

lemma revised_step {r p q a b j i f L H : ℕ} (h : Situation r p q a b j i f)
    (u : r ≤ 13) (s : argument r p q a b j i f < 2^L)
    (c : (15*tauCost L*(8*(12*2^30))^2)^93 < 2^H) :
    argument r p q a b j i f < 2^H := by
  have t := weighted_bound h.hr h.rp h.pq h.gf.1 h.thresh
  have w := pressure h.q0.pos t h.size
  apply lt_of_le_of_lt w
  apply lt_of_le_of_lt _ c
  apply Nat.pow_le_pow_left
  unfold price
  rw [mul_assoc 8]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 15 (tau_by_size h.hr h.hp h.hq s))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 (Nat.mul_le_mul (by omega : r-1 ≤ 12)
      ((Nat.sub_le p 1).trans (p_small h).le))) 2)

theorem revised_height {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) :
    argument r p q a b j i f < 2^11776 := by
  by_cases u : r ≤ 13
  · have t := revised_step (H:=12100) h u (dual_bound h u) (by decide +kernel)
    exact revised_step h u t (by decide +kernel)
  have v := gap (a:=14) (b:=17) h.r0 (by omega) (by decide)
  exact (ordinary_bound h v).trans_le (Nat.pow_le_pow_right (by decide) (by decide))

end FiveSupport

/- Fixed support checks. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_41 : clear5 31 37 41=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_43 : clear5 31 37 43=true := by decide +kernel

end FiveSupport

/- Fixed support checks. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_47 : clear5 31 37 47=true := by decide +kernel

end FiveSupport

/- Fixed support checks. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_53 : clear5 31 37 53=true := by decide +kernel

end FiveSupport

/- Fixed support checks. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_59 : clear5 31 37 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_61 : clear5 31 37 61=true := by decide +kernel

end FiveSupport

/- Fixed support checks. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_67 : clear5 31 37 67=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_71 : clear5 31 37 71=true := by decide +kernel

end FiveSupport

/- Fixed support checks. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_73 : clear5 31 37 73=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_79 : clear5 31 37 79=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_83 : clear5 31 37 83=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_89 : clear5 31 37 89=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_97 : clear5 31 37 97=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_101 : clear5 31 37 101=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_103 : clear5 31 37 103=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_107 : clear5 31 37 107=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_109 : clear5 31 37 109=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_113 : clear5 31 37 113=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_127 : clear5 31 37 127=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_131 : clear5 31 37 131=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_137 : clear5 31 37 137=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_139 : clear5 31 37 139=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_149 : clear5 31 37 149=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_151 : clear5 31 37 151=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_157 : clear5 31 37 157=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_163 : clear5 31 37 163=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_167 : clear5 31 37 167=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_173 : clear5 31 37 173=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_179 : clear5 31 37 179=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_181 : clear5 31 37 181=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_191 : clear5 31 37 191=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_193 : clear5 31 37 193=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_197 : clear5 31 37 197=true := by decide +kernel

end FiveSupport

/- Fixed support checks. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_199 : clear5 31 37 199=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_211 : clear5 31 37 211=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_223 : clear5 31 37 223=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_227 : clear5 31 37 227=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_37_229 : clear5 31 37 229=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_43 : clear5 31 41 43=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_47 : clear5 31 41 47=true := by decide +kernel

end FiveSupport

/- Fixed support checks. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_53 : clear5 31 41 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_59 : clear5 31 41 59=true := by decide +kernel

end FiveSupport

/- Fixed support checks. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_61 : clear5 31 41 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_67 : clear5 31 41 67=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_71 : clear5 31 41 71=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_73 : clear5 31 41 73=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_79 : clear5 31 41 79=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_83 : clear5 31 41 83=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_89 : clear5 31 41 89=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_97 : clear5 31 41 97=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_101 : clear5 31 41 101=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_103 : clear5 31 41 103=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_107 : clear5 31 41 107=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_109 : clear5 31 41 109=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_113 : clear5 31 41 113=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_127 : clear5 31 41 127=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_131 : clear5 31 41 131=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_137 : clear5 31 41 137=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_41_139 : clear5 31 41 139=true := by decide +kernel

end FiveSupport

/- Fixed support checks. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_47 : clear5 31 43 47=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_53 : clear5 31 43 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_59 : clear5 31 43 59=true := by decide +kernel

end FiveSupport

/- Fixed support checks. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_61 : clear5 31 43 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_67 : clear5 31 43 67=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_71 : clear5 31 43 71=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_73 : clear5 31 43 73=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_79 : clear5 31 43 79=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_83 : clear5 31 43 83=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_89 : clear5 31 43 89=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_97 : clear5 31 43 97=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_101 : clear5 31 43 101=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_103 : clear5 31 43 103=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_107 : clear5 31 43 107=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_109 : clear5 31 43 109=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_43_113 : clear5 31 43 113=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_47_53 : clear5 31 47 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_47_59 : clear5 31 47 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_47_61 : clear5 31 47 61=true := by decide +kernel

end FiveSupport

/- Fixed support checks. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_47_67 : clear5 31 47 67=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_47_71 : clear5 31 47 71=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_47_73 : clear5 31 47 73=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_47_79 : clear5 31 47 79=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_47_83 : clear5 31 47 83=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_47_89 : clear5 31 47 89=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_47_97 : clear5 31 47 97=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_53_59 : clear5 31 53 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_53_61 : clear5 31 53 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_53_67 : clear5 31 53 67=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_53_71 : clear5 31 53 71=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_53_73 : clear5 31 53 73=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_53_79 : clear5 31 53 79=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_59_61 : clear5 31 59 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok31_59_67 : clear5 31 59 67=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_41_43 : clear5 37 41 43=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_41_47 : clear5 37 41 47=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_41_53 : clear5 37 41 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_41_59 : clear5 37 41 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_41_61 : clear5 37 41 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_41_67 : clear5 37 41 67=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_41_71 : clear5 37 41 71=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_41_73 : clear5 37 41 73=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_41_79 : clear5 37 41 79=true := by decide +kernel

end FiveSupport

/- Fixed support checks. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_43_47 : clear5 37 43 47=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_43_53 : clear5 37 43 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_43_59 : clear5 37 43 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_43_61 : clear5 37 43 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_43_67 : clear5 37 43 67=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_43_71 : clear5 37 43 71=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_43_73 : clear5 37 43 73=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_47_53 : clear5 37 47 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_47_59 : clear5 37 47 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok37_47_61 : clear5 37 47 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok41_43_47 : clear5 41 43 47=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok41_43_53 : clear5 41 43 53=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok41_43_59 : clear5 41 43 59=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok41_43_61 : clear5 41 43 61=true := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 10000 in
lemma ok41_47_53 : clear5 41 47 53=true := by decide +kernel

end FiveSupport

/- Verification for each prime in the stated intervals. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good31_37 {q : ℕ} (gt : 37<q) (pr : q.Prime) (lt : q<231) :
    clear5 31 37 q=true := by
  have t : ∀ i : Fin 231, 37 < i.val → i.val.Prime → i.val ∈ [41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229] := by decide +kernel
  have g : q ∈ [41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok31_37_41
  · exact ok31_37_43
  · exact ok31_37_47
  · exact ok31_37_53
  · exact ok31_37_59
  · exact ok31_37_61
  · exact ok31_37_67
  · exact ok31_37_71
  · exact ok31_37_73
  · exact ok31_37_79
  · exact ok31_37_83
  · exact ok31_37_89
  · exact ok31_37_97
  · exact ok31_37_101
  · exact ok31_37_103
  · exact ok31_37_107
  · exact ok31_37_109
  · exact ok31_37_113
  · exact ok31_37_127
  · exact ok31_37_131
  · exact ok31_37_137
  · exact ok31_37_139
  · exact ok31_37_149
  · exact ok31_37_151
  · exact ok31_37_157
  · exact ok31_37_163
  · exact ok31_37_167
  · exact ok31_37_173
  · exact ok31_37_179
  · exact ok31_37_181
  · exact ok31_37_191
  · exact ok31_37_193
  · exact ok31_37_197
  · exact ok31_37_199
  · exact ok31_37_211
  · exact ok31_37_223
  · exact ok31_37_227
  · exact ok31_37_229

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good31_41 {q : ℕ} (gt : 41<q) (pr : q.Prime) (lt : q<143) :
    clear5 31 41 q=true := by
  have t : ∀ i : Fin 143, 41 < i.val → i.val.Prime → i.val ∈ [43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139] := by decide +kernel
  have g : q ∈ [43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok31_41_43
  · exact ok31_41_47
  · exact ok31_41_53
  · exact ok31_41_59
  · exact ok31_41_61
  · exact ok31_41_67
  · exact ok31_41_71
  · exact ok31_41_73
  · exact ok31_41_79
  · exact ok31_41_83
  · exact ok31_41_89
  · exact ok31_41_97
  · exact ok31_41_101
  · exact ok31_41_103
  · exact ok31_41_107
  · exact ok31_41_109
  · exact ok31_41_113
  · exact ok31_41_127
  · exact ok31_41_131
  · exact ok31_41_137
  · exact ok31_41_139

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good31_43 {q : ℕ} (gt : 43<q) (pr : q.Prime) (lt : q<123) :
    clear5 31 43 q=true := by
  have t : ∀ i : Fin 123, 43 < i.val → i.val.Prime → i.val ∈ [47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] := by decide +kernel
  have g : q ∈ [47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok31_43_47
  · exact ok31_43_53
  · exact ok31_43_59
  · exact ok31_43_61
  · exact ok31_43_67
  · exact ok31_43_71
  · exact ok31_43_73
  · exact ok31_43_79
  · exact ok31_43_83
  · exact ok31_43_89
  · exact ok31_43_97
  · exact ok31_43_101
  · exact ok31_43_103
  · exact ok31_43_107
  · exact ok31_43_109
  · exact ok31_43_113

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good31_47 {q : ℕ} (gt : 47<q) (pr : q.Prime) (lt : q<99) :
    clear5 31 47 q=true := by
  have t : ∀ i : Fin 99, 47 < i.val → i.val.Prime → i.val ∈ [53,59,61,67,71,73,79,83,89,97] := by decide +kernel
  have g : q ∈ [53,59,61,67,71,73,79,83,89,97] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok31_47_53
  · exact ok31_47_59
  · exact ok31_47_61
  · exact ok31_47_67
  · exact ok31_47_71
  · exact ok31_47_73
  · exact ok31_47_79
  · exact ok31_47_83
  · exact ok31_47_89
  · exact ok31_47_97

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good31_53 {q : ℕ} (gt : 53<q) (pr : q.Prime) (lt : q<80) :
    clear5 31 53 q=true := by
  have t : ∀ i : Fin 80, 53 < i.val → i.val.Prime → i.val ∈ [59,61,67,71,73,79] := by decide +kernel
  have g : q ∈ [59,61,67,71,73,79] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok31_53_59
  · exact ok31_53_61
  · exact ok31_53_67
  · exact ok31_53_71
  · exact ok31_53_73
  · exact ok31_53_79

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good31_59 {q : ℕ} (gt : 59<q) (pr : q.Prime) (lt : q<69) :
    clear5 31 59 q=true := by
  have t : ∀ i : Fin 69, 59 < i.val → i.val.Prime → i.val ∈ [61,67] := by decide +kernel
  have g : q ∈ [61,67] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl
  · exact ok31_59_61
  · exact ok31_59_67

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good37_41 {q : ℕ} (gt : 41<q) (pr : q.Prime) (lt : q<81) :
    clear5 37 41 q=true := by
  have t : ∀ i : Fin 81, 41 < i.val → i.val.Prime → i.val ∈ [43,47,53,59,61,67,71,73,79] := by decide +kernel
  have g : q ∈ [43,47,53,59,61,67,71,73,79] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok37_41_43
  · exact ok37_41_47
  · exact ok37_41_53
  · exact ok37_41_59
  · exact ok37_41_61
  · exact ok37_41_67
  · exact ok37_41_71
  · exact ok37_41_73
  · exact ok37_41_79

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good37_43 {q : ℕ} (gt : 43<q) (pr : q.Prime) (lt : q<74) :
    clear5 37 43 q=true := by
  have t : ∀ i : Fin 74, 43 < i.val → i.val.Prime → i.val ∈ [47,53,59,61,67,71,73] := by decide +kernel
  have g : q ∈ [47,53,59,61,67,71,73] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok37_43_47
  · exact ok37_43_53
  · exact ok37_43_59
  · exact ok37_43_61
  · exact ok37_43_67
  · exact ok37_43_71
  · exact ok37_43_73

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good37_47 {q : ℕ} (gt : 47<q) (pr : q.Prime) (lt : q<65) :
    clear5 37 47 q=true := by
  have t : ∀ i : Fin 65, 47 < i.val → i.val.Prime → i.val ∈ [53,59,61] := by decide +kernel
  have g : q ∈ [53,59,61] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl
  · exact ok37_47_53
  · exact ok37_47_59
  · exact ok37_47_61

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good41_43 {q : ℕ} (gt : 43<q) (pr : q.Prime) (lt : q<62) :
    clear5 41 43 q=true := by
  have t : ∀ i : Fin 62, 43 < i.val → i.val.Prime → i.val ∈ [47,53,59,61] := by decide +kernel
  have g : q ∈ [47,53,59,61] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl
  · exact ok41_43_47
  · exact ok41_43_53
  · exact ok41_43_59
  · exact ok41_43_61

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma good41_47 {q : ℕ} (gt : 47<q) (pr : q.Prime) (lt : q<56) :
    clear5 41 47 q=true := by
  have t : ∀ i : Fin 56, 47 < i.val → i.val.Prime → i.val ∈ [53] := by decide +kernel
  have g : q ∈ [53] := t ⟨q,lt⟩ gt pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl
  · exact ok41_47_53

end FiveSupport

/- The third prime is at most 29. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma third_bound {r p q a b j i f : ℕ} (h : Situation r p q a b j i f) :
    r ≤ 29 := by
  by_contra! h30
  have large := gap (a:=30) (b:=31) h.r0 h30 (by decide)
  have short {x y : ℕ} (hx : x = r) (hy : y = p) {L : ℕ} (hL : 1 ≤ L)
      (test : ¬Abundant x y L) : q<L := by
    subst x y
    by_contra! hq
    exact test (abundance_lower h.ab h.r0.pos h.p0.pos hL le_rfl le_rfl hq)
  have cases : r=31 ∨ r=37 ∨ r=41 := by
    rcases h.pairs with _|_|_|_|_|_|_|_|_ <;> omega
  have pm := (large_box h large).2.2
  have rp := h.rp
  have pp := h.p0
  apply sweep_empty h large
  rcases cases with rfl|rfl|rfl
  · have le : p < 60 := by omega
    have t : ∀ i : Fin 60, 31 < i.val → i.val.Prime → i.val ∈ [37,41,43,47,53,59] := by decide +kernel
    have g : p ∈ [37,41,43,47,53,59] := t ⟨p,le⟩ rp pp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl|rfl|rfl|rfl|rfl
    · exact good31_37 h.pq h.q0 (short rfl rfl (by decide) (by unfold Abundant; decide +kernel))
    · exact good31_41 h.pq h.q0 (short rfl rfl (by decide) (by unfold Abundant; decide +kernel))
    · exact good31_43 h.pq h.q0 (short rfl rfl (by decide) (by unfold Abundant; decide +kernel))
    · exact good31_47 h.pq h.q0 (short rfl rfl (by decide) (by unfold Abundant; decide +kernel))
    · exact good31_53 h.pq h.q0 (short rfl rfl (by decide) (by unfold Abundant; decide +kernel))
    · exact good31_59 h.pq h.q0 (short rfl rfl (by decide) (by unfold Abundant; decide +kernel))
  · have le : p < 48 := by rcases h.pairs with _|_|_|_|_|_|_|_|_ <;> omega
    have t : ∀ i : Fin 48, 37 < i.val → i.val.Prime → i.val ∈ [41,43,47] := by decide +kernel
    have g : p ∈ [41,43,47] := t ⟨p,le⟩ rp pp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl|rfl
    · exact good37_41 h.pq h.q0 (short rfl rfl (by decide) (by unfold Abundant; decide +kernel))
    · exact good37_43 h.pq h.q0 (short rfl rfl (by decide) (by unfold Abundant; decide +kernel))
    · exact good37_47 h.pq h.q0 (short rfl rfl (by decide) (by unfold Abundant; decide +kernel))
  · have le : p < 48 := by rcases h.pairs with _|_|_|_|_|_|_|_|_ <;> omega
    have t : ∀ i : Fin 48, 41 < i.val → i.val.Prime → i.val ∈ [43,47] := by decide +kernel
    have g : p ∈ [43,47] := t ⟨p,le⟩ rp pp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl
    · exact good41_43 h.pq h.q0 (short rfl rfl (by decide) (by unfold Abundant; decide +kernel))
    · exact good41_47 h.pq h.q0 (short rfl rfl (by decide) (by unfold Abundant; decide +kernel))

end FiveSupport

/- Projection to the sharper box in the first step. -/

namespace FiveSupport
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

theorem first_range : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro r p q a b j i f pair M G S A B Z hr rp pq r0 p0 q0 ab ap a4 bl b4 bm jl j4 jm
    il i4 im fl f4 fm v8 nlim _ height th eq
  have hp := gap (a:=12) (b:=13) p0 (by omega) (by decide)
  have hq := gap (a:=14) (b:=17) q0 (by omega) (by decide)
  have rule : b%12=0 ∨ b%12=8 ∧ 5%9≠7 := by omega
  have bd : argument r p q a b j i f < 2^2000000 :=
    nlim.trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have h : Situation r p q a b j i f :=
    ⟨hr,hp,hq,rp,pq,r0,p0,q0,pair,ab,ap,a4,⟨bl,b4,Or.inr rule⟩,
      ⟨jl,j4,Or.inr jm⟩,⟨il,i4,Or.inr im⟩,⟨fl,f4,Or.inr fm⟩,v8,bd,height,th,eq⟩
  exact ⟨third_bound h,p_small h,revised_height h⟩

end FiveSupport

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1.H1 := FiveSupport.first_range
