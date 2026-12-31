import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1
-- Credit: @a458312

/-
Write the support as 3, 5, 7, r, p with r < p.
If the exponent of 3 is eight, use the fixed first three heights and
a short scan of r. Otherwise the exponent of 3 is four. In this case
bound 15 < r < 132 and prune triples of exponent intervals using bounds
on both factors of the normalized sum. At the leaves recover the last
prime from the product equation and test the necessary congruence.
All finite certificates are checked by the kernel.
-/

namespace FourthSupport
open Finset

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

end FourthSupport

namespace FourthSupport
open Finset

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

end FourthSupport

namespace FourthSupport
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/802107e0ac88e51c46ce5b10087ca771328da757/reductions/OeisA245212.conjecture.R1.H2.R2.H2.R1.lean#L557-L629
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

end FourthSupport

namespace FourthSupport
open Finset

lemma elementary_floor {p e j : ℕ} (hp : 3 ≤ p) (le : j ≤ e) :
    p*((j+1)*(p-1)-1)*scale p e ≤ ((j+1)*(p-1)^2)*moment p (e+1) := by
  have b (v : ℕ) : (v+1)*(p-1)-1+1 = (v+1)*(p-1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (show 0 < p-1 by omega))
  have h : ((j+1)*(p-1)-1)*(e+1) ≤ ((e+1)*(p-1)-1)*(j+1) := by
    linarith only [le,congrArg (fun t : ℕ => t*(e+1)) (b j),
      congrArg (fun t : ℕ => t*(j+1)) (b e)]
  unfold scale
  linarith only [Nat.mul_le_mul_right (p*p^e) h,
    congrArg (fun t : ℕ => (j+1)*t) (closed hp e).1,Nat.zero_le j]

end FourthSupport

namespace FourthSupport
open Finset

lemma tail_bound {k x p g : ℕ} (hk : 0 < k) (hp : 3 ≤ p) (hg : 4 ≤ g)
    (h : ∀ t : ℕ, (t ≤ x ∨ t ≤ p^g) →
      t ≤ k * (if t ≤ x then 1 else x) *
        (if t ≤ p then 1 else if t ≤ p^g then p^2 else p^g)) :
    x ≤ k^3 ∧ p^g ≤ k^4*p^2 := by
  have pp : p < p^g := by
    simpa only [pow_one] using Nat.pow_lt_pow_right (show 1 < p by omega)
      (show 1 < g by omega)
  have a := h x (Or.inl le_rfl)
  have b := h p (Or.inr pp.le)
  have c := h (p^g) (Or.inr le_rfl)
  rw [if_pos le_rfl,mul_one] at a
  rw [if_pos le_rfl,mul_one] at b
  rw [if_neg pp.not_ge,if_pos le_rfl] at c
  have lo : x ≤ k^3 := by
    by_cases small : x ≤ p
    · rw [if_pos small,mul_one] at a
      exact a.trans (by simpa using Nat.pow_le_pow_right hk (show 1 ≤ 3 by decide))
    rw [if_neg small] at a
    rw [if_pos (le_of_not_ge small),mul_one] at b
    split at a
    · rw [show k^3 = k*k^2 by ring]
      exact a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 2))
    rename_i hx
    rw [if_pos (le_of_not_ge hx),mul_one] at c
    have le : p^2 ≤ k := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by omega) hg).trans c
    calc
      _ ≤ k*p^g := a
      _ ≤ k*(k*p^2) := Nat.mul_le_mul_left _ c
      _ ≤ k*(k*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
      _ = k^3 := by ring
  refine ⟨lo,c.trans (Nat.mul_le_mul_right _ ?_)⟩
  have u : (if p^g ≤ x then 1 else x) ≤ k^3 := by
    split
    · exact Nat.one_le_pow _ _ hk
    exact lo
  exact (Nat.mul_le_mul_left k u).trans_eq (pow_succ' k 3).symm

lemma denom_loose {p : ℕ} (hp : 3 ≤ p) (e t : ℕ) (he : 4 ≤ e) :
    denom p e t ≤ (e+1)*p^e := by
  unfold denom
  split
  · exact Nat.le_mul_of_pos_right _ (by positivity)
  split
  · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.sub_le p 1) 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  exact le_rfl

lemma denom_end {p : ℕ} (_hp : 3 ≤ p) (e t : ℕ) :
    denom p e t ≤ (e+1)*(if t ≤ p then 1 else if t ≤ p^e then p^2 else p^e) := by
  unfold denom
  split
  · simp
  split
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  exact le_rfl

lemma bound_pair {r p e g j : ℕ} (hr : 3 ≤ r) (hp : 3 ≤ p) (hj : 4 ≤ j) (hg : 4 ≤ g)
    (h : ∀ t : ℕ, (t ≤ r^e ∨ t ≤ p^g) → t ≤
      15*(denom 3 8 t*(denom 5 8 t*(denom 7 j t*(denom r e t*denom p g t))))) :
    let k := 15*(9*3^8)*(9*5^8)*((j+1)*7^j)*((e+1)*(r-1)^2)*(g+1)
    r^e ≤ k^3 ∧ p^g ≤ k^4*p^2 := by
  apply tail_bound (by have : 0 < r-1 := by omega
                       positivity) hp hg
  intro t ht
  have aux := Nat.mul_le_mul_left 15 (Nat.mul_le_mul
    (denom_loose (by decide : 3 ≤ 3) 8 t (by decide)) (Nat.mul_le_mul
    (denom_loose (by decide : 3 ≤ 5) 8 t (by decide)) (Nat.mul_le_mul
    (denom_loose (by decide : 3 ≤ 7) j t hj) (Nat.mul_le_mul
    (smaller (t:=t) (e:=e) hr) (denom_end hp g t)))))
  rw [show (if r^e < t then r^e else 1) = (if t ≤ r^e then 1 else r^e) by
    split <;> split <;> omega] at aux
  exact (h t ht).trans (aux.trans_eq (by ring))

end FourthSupport

namespace FourthSupport
open Finset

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

lemma below {r e : ℕ} (he : 8 ≤ e) :
    (9*r+8)*scale r e ≤ 9*r*moment r (e+1) := by
  have a : r^(e-1)*((e-1)+1) ≤ moment r e :=
    single_le_sum (f:=fun i => r^i*(i+1)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show e-1<e by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ e)] at a
  have h := Nat.mul_le_mul_left r a
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ e)] at h
  have eq : moment r (e+1) = moment r e + r^e*(e+1) := sum_range_succ _ _
  unfold scale
  linarith only [h,congrArg (fun z : ℕ => 9*r*z) eq,
    Nat.mul_le_mul_right (r^e) (show 8*(e+1) ≤ 9*e by omega)]

lemma width {r p e g x y z : ℕ} (hr : 3 ≤ r) (hp : r ≤ p) (he : 8 ≤ e) (hg : 8 ≤ g)
    (h : x*moment r (e+1)*moment p (g+1)+y*geom r (e+1)*geom p (g+1) =
      2*(z*scale r e*scale p g)) :
    (9*r+8)*x ≤ 9*r*(2*z) ∧ 2*z*81*(r-1)^2 ≤ (81*x+y)*r^2 := by
  have sr := scale_pos hr e
  have sp := scale_pos (hr.trans hp) g
  constructor
  · have cm := (coarse (hr.trans hp) (show 0 < g by omega)).1
    have le := Nat.mul_le_mul (below (r:=r) he) cm.le
    have a : x*moment r (e+1)*moment p (g+1) ≤ 2*(z*scale r e*scale p g) := by omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos sr sp)
    linarith only [Nat.mul_le_mul_left x le,Nat.mul_le_mul_left (9*r) a]
  · have a := edge hr le_rfl he
    have b := edge hr hp hg
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos sr sp)
    linarith only [congrArg (fun u : ℕ => 81*(r-1)^2*u) h,
      Nat.mul_le_mul_left (81*x) (Nat.mul_le_mul a.1 b.1),
      Nat.mul_le_mul_left y (Nat.mul_le_mul a.2 b.2)]

lemma range_of_width {r x y z l u : ℕ} (hr : 3 ≤ r)
    (h : (9*r+8)*x ≤ 9*r*(2*z) ∧ 2*z*81*(r-1)^2 ≤ (81*x+y)*r^2)
    (lo : 9*l*(2*z) < (9*l+8)*x) (up : (81*x+y)*u^2 < 2*z*81*(u-1)^2)
    (hu : 1 ≤ u) : l < r ∧ r < u := by
  constructor
  · by_contra! hle
    have ht' := Nat.mul_lt_mul_of_pos_right lo (by omega : 0 < r)
    linarith only [ht',Nat.mul_le_mul_right l h.1,Nat.mul_le_mul_right (8*x) hle]
  · by_contra! hge
    have comp := Nat.pow_le_pow_left (OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.ratio_step hu hge) 2
    have a := Nat.mul_le_mul_left (2*z*81) comp
    have b := Nat.mul_le_mul_right (u^2) h.2
    have c := Nat.mul_lt_mul_of_pos_right up (by positivity : 0 < r^2)
    linarith only [a,b,c]

end FourthSupport

namespace FourthSupport
open Finset

lemma tail_sizes {r p u l z e g : ℕ} (hl : 1 < l) (hr : l < r) (ht : r ≤ p)
    (hu : r < u) (he : e+1 ≤ 855250) (hg : g+1 ≤ 855250) (h2 : 2 ≤ g)
    (bound : let k := 15*z*((e+1)*(r-1)^2)*(g+1)
             r^e ≤ k^3 ∧ p^g ≤ k^4*p^2)
    (cap : let k := 15*z*855250^2*u^2
           k^3 < l^64 ∧ k^4 < l^82) :
    e < 64 ∧ g < 84 := by
  let k := 15*z*((e+1)*(r-1)^2)*(g+1)
  let a := 15*z*855250^2*u^2
  have cmp : k ≤ a := by
    unfold k a
    have q := Nat.mul_le_mul (Nat.mul_le_mul_left (15*z)
      (Nat.mul_le_mul he (Nat.pow_le_pow_left (show r-1 ≤ u by omega) 2))) hg
    exact q.trans_eq (by ring)
  have cut : l^e < l^64 :=
    (Nat.pow_le_pow_left hr.le e).trans_lt (bound.1.trans_lt
      ((Nat.pow_le_pow_left cmp 3).trans_lt cap.1))
  have cut' : p^(g-2) ≤ k^4 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by exact pow_pos (by omega) _)
    rw [← pow_add,Nat.sub_add_cancel h2]
    exact bound.2
  have zz : l^(g-2) < l^82 :=
    (Nat.pow_le_pow_left (hr.le.trans ht) _).trans_lt (cut'.trans_lt
      ((Nat.pow_le_pow_left cmp 4).trans_lt cap.2))
  rw [Nat.pow_lt_pow_iff_right hl] at cut zz
  omega

lemma ranges {r p e g j : ℕ} (hr : 3 ≤ r) (ht : r ≤ p) (h2 : 8 ≤ g)
    (hj : j = 12 ∨ j = 24 ∨ j = 36)
    (he : e+1 ≤ 855250) (hg : g+1 ≤ 855250)
    (bound : let k := 15*(9*3^8)*(9*5^8)*((j+1)*7^j)*((e+1)*(r-1)^2)*(g+1)
             r^e ≤ k^3 ∧ p^g ≤ k^4*p^2)
    (h : let x := moment 3 9*moment 5 9*moment 7 (j+1)
         let y := geom 3 9*geom 5 9*geom 7 (j+1)
         let z := scale 3 8*scale 5 8*scale 7 j
         (9*r+8)*x ≤ 9*r*(2*z) ∧ 2*z*81*(r-1)^2 ≤ (81*x+y)*r^2) :
    e < 64 ∧ g < 84 ∧
    ((j = 12 ∧ 100 < r ∧ r < 240) ∨ (j = 24 ∧ 360 < r ∧ r < 850) ∨
      (j = 36 ∧ 3800 < r ∧ r < 9000)) := by
  have w := @range_of_width r (moment 3 9*moment 5 9*moment 7 (j+1)) (geom 3 9*geom 5 9*geom 7 (j+1)) (scale 3 8*scale 5 8*scale 7 j)
  have s (l u : ℕ) (hl : 1 < l) (hr' : l < r) (hu : r < u)
      (cap : let k := 15*(scale 3 8*scale 5 8*scale 7 j)*855250^2*u^2
             k^3 < l^64 ∧ k^4 < l^82) : e < 64 ∧ g < 84 := by
    apply tail_sizes (z := scale 3 8*scale 5 8*scale 7 j) hl hr' ht hu he hg (by omega) _ cap
    dsimp only [scale] at *
    rw [show 15*(9*3^8*(9*5^8)*((j+1)*7^j)) = 15*(9*3^8)*(9*5^8)*((j+1)*7^j) by ring]
    exact bound
  rcases hj with rfl|rfl|rfl
  · have a := @w 100 240 hr h (by decide +kernel) (by decide +kernel) (by decide)
    have b := s _ _ (by decide : 1 < 100) a.1 a.2 (by decide +kernel)
    exact ⟨b.1,b.2,Or.inl ⟨rfl,a⟩⟩
  · have a := @w 360 850 hr h (by decide +kernel) (by decide +kernel) (by decide)
    have b := s _ _ (by decide : 1 < 360) a.1 a.2 (by decide +kernel)
    exact ⟨b.1,b.2,Or.inr (Or.inl ⟨rfl,a⟩)⟩
  · have a := @w 3800 9000 hr h (by decide +kernel) (by decide +kernel) (by decide)
    have b := s _ _ (by decide : 1 < 3800) a.1 a.2 (by decide +kernel)
    exact ⟨b.1,b.2,Or.inr (Or.inr ⟨rfl,a⟩)⟩

end FourthSupport

namespace FourthSupport
open Finset

def screen (a b c g r : ℕ) : Bool :=
  let v := (g+1)*(2*c)-((g+1)*a+b)
  let p := (g*a+b-1)/v+1
  v == 0 || Nat.ble p r || (a+b)%(p^8) != (p*b)%(p^8)

def inspect (x y z r e : ℕ) : Bool :=
  let pow := r^e
  let a := x*((r*((e+1)*(r-1)-1)*pow+1)/(r-1)^2)
  let b := y*((r*pow-1)/(r-1))
  let c := z*((e+1)*pow)
  ([8,12,20,24,32,36,44,48,56,60,68,72,80] : List ℕ).all (fun g => screen a b c g r)

def scanrows (x y z l n : ℕ) : Bool :=
  (List.range n).all fun i => (List.range 64).all fun j =>
    let r := l+1+2*(64*i+j)
    ([8,12,20,24,32,36,44,48,56,60] : List ℕ).all fun e => inspect x y z r e

def rows (j l n : ℕ) :=
  scanrows (moment 3 9*moment 5 9*moment 7 (j+1)) (geom 3 9*geom 5 9*geom 7 (j+1))
    (scale 3 8*scale 5 8*scale 7 j) l n

set_option maxHeartbeats 800000 in
lemma pass12_100 : rows 12 100 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass24_360 : rows 24 360 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass24_616 : rows 24 616 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_3800 : rows 36 3800 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_4056 : rows 36 4056 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_4312 : rows 36 4312 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_4568 : rows 36 4568 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_4824 : rows 36 4824 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_5080 : rows 36 5080 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_5336 : rows 36 5336 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_5592 : rows 36 5592 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_5848 : rows 36 5848 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_6104 : rows 36 6104 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_6360 : rows 36 6360 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_6616 : rows 36 6616 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_6872 : rows 36 6872 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_7128 : rows 36 7128 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_7384 : rows 36 7384 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_7640 : rows 36 7640 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_7896 : rows 36 7896 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_8152 : rows 36 8152 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_8408 : rows 36 8408 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_8664 : rows 36 8664 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pass36_8920 : rows 36 8920 1 = true := by decide +kernel

end FourthSupport

namespace FourthSupport
open Finset

lemma reject_cell {r p e g x y z : ℕ} (hr : 3 ≤ r) (ht : r < p)
    (hx : 0 < x)
    (he : e ∈ ([8,12,20,24,32,36,44,48,56,60] : List ℕ))
    (hg : g ∈ ([8,12,20,24,32,36,44,48,56,60,68,72,80] : List ℕ))
    (eq : x*moment r (e+1)*moment p (g+1)+y*geom r (e+1)*geom p (g+1) =
      2*(z*scale r e*scale p g)) :
    inspect x y z r e = false := by
  have eg : 8 ≤ g := by simp at hg;omega
  have ee : 8 ≤ e := by simp at he;omega
  have mp : 0 < moment r (e+1) := (scale_pos hr _).trans (coarse hr (by omega : 0 < e)).1
  obtain ⟨hp,hq,hm⟩ := last_prime (by omega : 3 ≤ p) (by omega : 0 < g) (Nat.mul_pos hx mp) eq
  have div : p^8 ∣ p^g := pow_dvd_pow _ eg
  have hit : (x*moment r (e+1)+y*geom r (e+1))%p^8 = (p*(y*geom r (e+1)))%p^8 := by
    rw [← Nat.mod_mod_of_dvd _ div,hm,Nat.mod_mod_of_dvd _ div]
  have aa : (r*((e+1)*(r-1)-1)*r^e+1)/(r-1)^2 = moment r (e+1) := by
    rw [← (closed hr e).1,Nat.mul_div_cancel_left _ (pow_pos (by omega) _)]
  have bb : (r*r^e-1)/(r-1) = geom r (e+1) := by
    rw [← (telescoping hr e).1,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]
  have v : (p.ble r) = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp ht.not_ge)
  apply Bool.eq_false_iff.mpr
  intro hh
  unfold inspect at hh
  have pass := List.all_eq_true.mp hh g hg
  dsimp only [screen] at pass
  rw [aa,bb,show (e+1)*r^e = scale r e from rfl,← hq,v,hit] at pass
  simp [hp.ne'] at pass

lemma clear {r p e g x y z l n : ℕ} (hr : 3 ≤ r) (ht : r < p) (ho : Odd r)
    (hx : 0 < x)
    (he : 0 < e ∧ e < 64 ∧ (e%12 = 0 ∨ e%12 = 8))
    (hg : 0 < g ∧ g < 84 ∧ (g%12 = 0 ∨ g%12 = 8))
    (eq : x*moment r (e+1)*moment p (g+1)+y*geom r (e+1)*geom p (g+1) =
      2*(z*scale r e*scale p g))
    (lo : l < r) (hi : r < l+128*n) (hl : l%2=0) (pass : scanrows x y z l n = true) :
    False := by
  rw [Nat.odd_iff] at ho
  let i := (r-l-1)/2/64
  let j := (r-l-1)/2%64
  have a : i ∈ List.range n := List.mem_range.mpr (by unfold i;omega)
  have b : j ∈ List.range 64 := List.mem_range.mpr (by unfold j;omega)
  have w : l+1+2*(64*i+j)=r := by unfold i j;omega
  have h₁ := List.all_eq_true.mp pass i a
  have h₂ := List.all_eq_true.mp h₁ j b
  dsimp only at h₂
  rw [w] at h₂
  have ee : e ∈ ([8,12,20,24,32,36,44,48,56,60] : List ℕ) := by simp;omega
  have gg : g ∈ ([8,12,20,24,32,36,44,48,56,60,68,72,80] : List ℕ) := by simp;omega
  have h₃ := List.all_eq_true.mp h₂ e ee
  rw [reject_cell hr ht hx ee gg eq] at h₃
  contradiction

end FourthSupport

namespace FourthSupport
open Finset

lemma remove_eight {r p e g j : ℕ} (hr : 3 ≤ r) (ht : r < p) (ho : Odd r)
    (hj : j = 12 ∨ j = 24 ∨ j = 36)
    (he : e+1 ≤ 855250) (hg : g+1 ≤ 855250)
    (te : 0 < e ∧ (e%12 = 0 ∨ e%12 = 8))
    (tg : 0 < g ∧ (g%12 = 0 ∨ g%12 = 8))
    (eq : let x := moment 3 9*moment 5 9*moment 7 (j+1)
          let y := geom 3 9*geom 5 9*geom 7 (j+1)
          let z := scale 3 8*scale 5 8*scale 7 j
          x*moment r (e+1)*moment p (g+1)+y*geom r (e+1)*geom p (g+1) =
            2*(z*scale r e*scale p g))
    (h : ∀ t : ℕ, (t ≤ r^e ∨ t ≤ p^g) → t ≤
      15*(denom 3 8 t*(denom 5 8 t*(denom 7 j t*(denom r e t*denom p g t))))) :
    False := by
  have eg : 8 ≤ g := by omega
  have ee : 8 ≤ e := by omega
  have bound := bound_pair hr (hr.trans ht.le) (by omega : 4 ≤ j) (by omega : 4 ≤ g) h
  obtain ⟨le,lg,case⟩ := ranges hr ht.le eg hj he hg bound (width hr ht.le ee eg eq)
  have ex (p e : ℕ) (hp : 3 ≤ p) (he : 0 < e) : 0 < moment p (e+1) :=
    (scale_pos hp _).trans (coarse hp he).1
  have hx := Nat.mul_pos
    (Nat.mul_pos (ex 3 8 (by decide) (by decide)) (ex 5 8 (by decide) (by decide)))
    (ex 7 j (by decide) (by omega))
  have done := @clear r p e g (moment 3 9*moment 5 9*moment 7 (j+1))
    (geom 3 9*geom 5 9*geom 7 (j+1)) (scale 3 8*scale 5 8*scale 7 j)
  have odd_r := Nat.odd_iff.mp ho
  rcases case with ⟨rfl,a,b⟩|⟨rfl,a,b⟩|⟨rfl,a,b⟩
  · exact @done 100 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass12_100
  · by_cases step0 : r < 616
    · exact @done 360 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass24_360
    exact @done 616 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass24_616
  · by_cases step0 : r < 4056
    · exact @done 3800 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_3800
    by_cases step2 : r < 4312
    · exact @done 4056 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_4056
    by_cases step4 : r < 4568
    · exact @done 4312 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_4312
    by_cases step6 : r < 4824
    · exact @done 4568 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_4568
    by_cases step8 : r < 5080
    · exact @done 4824 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_4824
    by_cases step10 : r < 5336
    · exact @done 5080 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_5080
    by_cases step12 : r < 5592
    · exact @done 5336 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_5336
    by_cases step14 : r < 5848
    · exact @done 5592 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_5592
    by_cases step16 : r < 6104
    · exact @done 5848 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_5848
    by_cases step18 : r < 6360
    · exact @done 6104 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_6104
    by_cases step20 : r < 6616
    · exact @done 6360 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_6360
    by_cases step22 : r < 6872
    · exact @done 6616 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_6616
    by_cases step24 : r < 7128
    · exact @done 6872 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_6872
    by_cases step26 : r < 7384
    · exact @done 7128 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_7128
    by_cases step28 : r < 7640
    · exact @done 7384 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_7384
    by_cases step30 : r < 7896
    · exact @done 7640 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_7640
    by_cases step32 : r < 8152
    · exact @done 7896 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_7896
    by_cases step34 : r < 8408
    · exact @done 8152 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_8152
    by_cases step36 : r < 8664
    · exact @done 8408 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_8408
    by_cases step38 : r < 8920
    · exact @done 8664 2 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_8664
    exact @done 8920 1 hr ht ho hx ⟨te.1,le,te.2⟩ ⟨tg.1,lg,tg.2⟩ eq (by omega) (by omega) (by decide) pass36_8920

end FourthSupport

namespace FourthSupport
open Finset

lemma split_five {s : Finset ℕ} (h : s.card = 5)
    (hs : ∀ i ∈ s, Nat.Prime i ∧ 3 ≤ i)
    (h3 : 3 ∈ s) (h5 : 5 ∈ s) (h7 : 7 ∈ s) :
    ∃ r p : ℕ, 7 < r ∧ r < p ∧ s = {3,5,7,r,p} := by
  obtain ⟨a,b,c,r,p,ab,bc,cr,rp,eq,_,_⟩ := OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.ordered h
  have ap := hs a (by rw [eq];simp)
  have bp := hs b (by rw [eq];simp)
  have cp := hs c (by rw [eq];simp)
  rw [eq] at h3 h5 h7
  simp only [mem_insert,mem_singleton] at h3 h5 h7
  have h4 : b ≠ 4 := fun z => (by decide : ¬ Nat.Prime 4) (z ▸ bp.1)
  have h6 : c ≠ 6 := fun z => (by decide : ¬ Nat.Prime 6) (z ▸ cp.1)
  exact ⟨r,p,by omega,rp,by rwa [show a = 3 by omega,show b = 5 by omega,show c = 7 by omega] at eq⟩

lemma evaluate_five {s : Finset ℕ} {r p : ℕ} (hr : 7 < r) (ht : r < p)
    (he : s = {3,5,7,r,p}) (a : ℕ → ℕ) :
    (∏ i ∈ s, a i) = a 3*(a 5*(a 7*(a r*a p))) := by
  rw [he,prod_insert,prod_insert,prod_insert,prod_insert,prod_singleton] <;> simp <;> omega

end FourthSupport

namespace FourthSupport
open Finset

lemma five_events {x y z p g k : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 3 ≤ p) (hg : 8 ≤ g) (hk : 0 < k)
    (bound : ∀ t : ℕ, (t ≤ x ∨ t ≤ y ∨ t ≤ z ∨ t ≤ p^g) →
      t ≤ k * ((if x < t then x else 1)*(if y < t then y else 1)*
        (if z < t then z else 1)*(if p^g < t then p^g else 1)*(if p < t then p^2 else 1))) :
    x*y*z*p^g*p^2 ≤ k^48 := by
  let v : ℕ → ℕ
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => p^g
    | _ => p
  let w : ℕ → ℕ := fun i => if i=4 then 2 else 1
  have hh (i : ℕ) (hi : i ∈ range 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
    rw [mem_range] at hi
    omega
  have pos (i : ℕ) (hi : i ∈ range 5) : 0 < v i := by
    rcases hh i hi with rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> positivity
  have cut (i : ℕ) (hi : i ∈ range 5) :
      v i ≤ k * ∏ j ∈ (range 5).filter (fun j => v j < v i), v j ^ w j := by
    have le : p ≤ p^g := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < p by omega)
        (show 1 ≤ g by omega)
    have h : v i ≤ x ∨ v i ≤ y ∨ v i ≤ z ∨ v i ≤ p^g := by
      rcases hh i hi with rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> omega
    rw [prod_filter]
    simpa [prod_range_succ,v,w] using bound (v i) h
  have sz := OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.sorted_bound (range 5) v w k pos cut
  have left : (∏ i ∈ range 5, v i^w i) = x*y*z*p^g*p^2 := by
    simp [prod_range_succ,v,w]
  have right : (∏ i ∈ range 5, (w i+1)) = 48 := by simp [prod_range_succ,w]
  rw [left,right] at sz
  exact (Nat.le_mul_of_pos_left _ hk).trans sz

lemma parallel_bound {x y z p g k : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 3 ≤ p) (hg : 8 ≤ g) (hk : 0 < k)
    (bound : ∀ t : ℕ, (t ≤ x ∨ t ≤ y ∨ t ≤ z ∨ t ≤ p^g) →
      t ≤ k * ((if x < t then x else 1)*(if y < t then y else 1)*
        (if z < t then z else 1)*(if p^g < t then p^g else 1)*(if p < t then p^2 else 1))) :
    x ≤ k^48 ∧ y ≤ k^48 ∧ z ≤ k^48 ∧ p^g ≤ k^48 := by
  have cap := five_events hx hy hz hp hg hk bound
  have u : x*y*z*p^g ≤ k^48 := (Nat.le_mul_of_pos_right _ (by positivity)).trans cap
  have v : x*y*z ≤ k^48 := (Nat.le_mul_of_pos_right _ (by positivity)).trans u
  have t : x*y ≤ k^48 := (Nat.le_mul_of_pos_right _ hz).trans v
  exact ⟨(Nat.le_mul_of_pos_right _ hy).trans t,(Nat.le_mul_of_pos_left _ hx).trans t,
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hx hy)).trans v,
    (Nat.le_mul_of_pos_left _ (by positivity)).trans u⟩

end FourthSupport

namespace FourthSupport
open Finset

lemma start_3 : moment 3 5 = 547 ∧ geom 3 5 = 121 ∧ scale 3 4 = 405 := by
  decide +kernel

lemma four_upper {a b : ℕ} (ha : 8 ≤ a) (hb : 12 ≤ b) :
    81*24*(81*(547*moment 5 (a+1)*moment 7 (b+1))+121*geom 5 (a+1)*geom 7 (b+1)) ≤
      (81*81*547+121)*35*(scale 5 a*scale 7 b) := by
  have x := edge (by decide : 3 ≤ 5) le_rfl ha
  have y := edge (by decide : 3 ≤ 7) le_rfl (show 8 ≤ b by omega)
  have f := Nat.mul_le_mul x.1 y.1
  have g := Nat.mul_le_mul x.2 y.2
  norm_num only [Nat.reduceSub] at f g
  linarith only [f,g]

lemma four_lower {a b : ℕ} (ha : 8 ≤ a) (hb : 12 ≤ b) :
    189*405*(scale 5 a*scale 7 b) ≤ 100*(547*moment 5 (a+1)*moment 7 (b+1)) := by
  have h := Nat.mul_le_mul (elementary_floor (by decide : 3 ≤ 5) ha)
    (elementary_floor (by decide : 3 ≤ 7) hb)
  norm_num only [Nat.reduceSub] at h
  linarith only [h,Nat.zero_le (scale 5 a*scale 7 b)]

lemma four_interval {a b r p e g : ℕ} (ha : 8 ≤ a) (hb : 12 ≤ b)
    (hr : 7 < r) (ht : r < p) (he : 8 ≤ e) (hg : 8 ≤ g)
    (eq : (547*moment 5 (a+1)*moment 7 (b+1))*moment r (e+1)*moment p (g+1)+
      (121*geom 5 (a+1)*geom 7 (b+1))*geom r (e+1)*geom p (g+1) =
      2*(405*scale 5 a*scale 7 b*scale r e*scale p g)) :
    15 < r ∧ r < 132 := by
  have w := width (show 3 ≤ r by omega) ht.le he hg eq
  have pos := Nat.mul_pos (scale_pos (by decide : 3 ≤ 5) a) (scale_pos (by decide : 3 ≤ 7) b)
  apply range_of_width (by omega : 3 ≤ r) w _ _ (by decide)
  · linarith only [four_lower ha hb,pos]
  · linarith only [four_upper ha hb,pos]

lemma global_cut {a b r p e g : ℕ} (hr : 7 < r) (ht : r < p) (hg : 8 ≤ g)
    (h : ∀ t : ℕ, (t ≤ 5^a ∨ t ≤ 7^b ∨ t ≤ r^e ∨ t ≤ p^g) →
      t ≤ 15*(405*(denom 5 a t*(denom 7 b t*(denom r e t*denom p g t))))) :
    let k := 15*405*((a+1)*16)*((b+1)*36)*((e+1)*(r-1)^2)*(g+1)
    5^a ≤ k^48 ∧ 7^b ≤ k^48 ∧ r^e ≤ k^48 ∧ p^g ≤ k^48 := by
  have pos : 0 < r-1 := by omega
  apply parallel_bound (by positivity) (by positivity) (by positivity)
    (by omega) hg (by positivity)
  intro t le
  have lim := Nat.mul_le_mul_left 15 (Nat.mul_le_mul_left 405
    (Nat.mul_le_mul (smaller (e:=a) (t:=t) (by decide : 3 ≤ 5))
      (Nat.mul_le_mul (smaller (e:=b) (t:=t) (by decide : 3 ≤ 7))
        (Nat.mul_le_mul (smaller (e:=e) (t:=t) (show 3 ≤ r by omega))
          (upper_denom (by omega : 3 ≤ p) g t)))))
  norm_num only [Nat.reduceSub] at lim
  exact (h t le).trans (lim.trans_eq (by ring))

lemma compress {a b r p e g : ℕ} (hr : 7 < r) (hu : r < 132) (ht : r < p)
    (ha : a+1 ≤ 855250) (hb : b+1 ≤ 855250) (he : e+1 ≤ 855250) (hg : g+1 ≤ 855250)
    (h : let k := 15*405*((a+1)*16)*((b+1)*36)*((e+1)*(r-1)^2)*(g+1)
         5^a ≤ k^48 ∧ 7^b ≤ k^48 ∧ r^e ≤ k^48 ∧ p^g ≤ k^48) :
    a < 3072 ∧ b < 3072 ∧ e < 3072 ∧ g < 3072 := by
  let k := 15*405*((a+1)*16)*((b+1)*36)*((e+1)*(r-1)^2)*(g+1)
  have upper : k^48 < 5^3072 := by
    have q := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (15*405) (Nat.mul_le_mul_right 16 ha))
      (Nat.mul_le_mul_right 36 hb))
      (Nat.mul_le_mul he (Nat.pow_le_pow_left (show r-1 ≤ 131 by omega) 2))) hg
    apply lt_of_le_of_lt (Nat.pow_le_pow_left q 48)
    decide +kernel
  have cut {x i j : ℕ} (hh : k^48 < 5^j) (hx : 5 ≤ x) (le : x^i ≤ k^48) : i < j :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
      ((Nat.pow_le_pow_left hx _).trans_lt (le.trans_lt hh))
  exact ⟨cut upper le_rfl h.1,cut upper (by decide) h.2.1,
    cut upper (by omega) h.2.2.1,cut upper (by omega) h.2.2.2⟩

end FourthSupport

namespace FourthSupport
open Finset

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

def charge (p lo hi t : ℕ) := if p^lo < t then p^hi else (p-1)^2

lemma chargeBound {p e lo hi t v : ℕ} (hp : 3 ≤ p) (hlo : lo ≤ e) (hhi : e ≤ hi)
    (hh : 4 ≤ e) (ht : v ≤ t) :
    denom p e v ≤ (hi+1)*charge p lo hi t := by
  unfold charge
  split
  · exact (denom_loose hp e v hh).trans (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) hhi))
  rename_i h
  have low : ¬ p^e < v :=
    not_lt_of_ge (ht.trans ((le_of_not_gt h).trans (Nat.pow_le_pow_right (by omega) hlo)))
  have le := smaller (t:=v) (e:=e) hp
  rw [if_neg low,mul_one] at le
  exact le.trans (Nat.mul_le_mul_right _ (by omega))

def localCost (r i j k a b c t : ℕ) :=
  15*405*((a+1)*charge 5 i a t)*((b+1)*charge 7 j b t)*((c+1)*charge r k c t)*3072

lemma bound_small {r p m n e g : ℕ} (hr : 7 < r) (ht : r < p)
    (hm : 8 ≤ m) (hn : 12 ≤ n) (he : 8 ≤ e) (hg : 8 ≤ g) (gmax : g < 3072)
    (h : ∀ v : ℕ, (v ≤ 5^m ∨ v ≤ 7^n ∨ v ≤ r^e ∨ v ≤ p^g) →
      v ≤ 15*(405*(denom 5 m v*(denom 7 n v*(denom r e v*denom p g v)))))
    {i j k a b c t : ℕ} (mi : i ≤ m) (ma : m ≤ a) (nj : j ≤ n) (nb : n ≤ b)
    (ek : k ≤ e) (ec : e ≤ c) (low : t ≤ 5^m ∨ t ≤ 7^n ∨ t ≤ r^e) :
    let d := localCost r i j k a b c t
    t ≤ d^3 ∧ t ≤ (d*p)^2 := by
  have pos (x y z : ℕ) (u : 3 ≤ x) : 0 < charge x y z t := by
    unfold charge
    have pp : 0 < x-1 := by omega
    split <;> positivity
  have u := pos 5 i a (by decide)
  have v := pos 7 j b (by decide)
  have w := pos r k c (by omega)
  apply brief (g:=g) (by unfold localCost; positivity) (by omega) (by omega)
  intro z hz
  have zlow : z ≤ 5^m ∨ z ≤ 7^n ∨ z ≤ r^e ∨ z ≤ p^g := by omega
  have c₁ := chargeBound (by decide : 3 ≤ 5) mi ma (by omega) hz
  have c₂ := chargeBound (by decide : 3 ≤ 7) nj nb (by omega) hz
  have c₃ := chargeBound (by omega : 3 ≤ r) ek ec (by omega) hz
  have d := (denom_end (by omega : 3 ≤ p) g z).trans (Nat.mul_le_mul_right _
    (show g+1 ≤ 3072 from gmax))
  have ee := Nat.mul_le_mul_left 15 (Nat.mul_le_mul_left 405
    (Nat.mul_le_mul c₁ (Nat.mul_le_mul c₂ (Nat.mul_le_mul c₃ d))))
  exact (h z zlow).trans (ee.trans_eq (by unfold localCost;ring))

end FourthSupport

namespace FourthSupport
open Finset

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

def fastA (p e : ℕ) := (p*((e+1)*(p-1)-1)*p^e+1)/(p-1)^2
def fastB (p e : ℕ) := (p*p^e-1)/(p-1)

lemma fast_eq {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    fastA p e = moment p (e+1) ∧ fastB p e = geom p (e+1) := by
  unfold fastA fastB
  have h : 0 < p-1 := by omega
  rw [← (closed hp e).1,Nat.mul_div_cancel_left _ (pow_pos h _),
    ← (telescoping hp e).1,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ h]
  exact ⟨rfl,rfl⟩

def blockA (r m n e : ℕ) := 547 * fastA 5 m * fastA 7 n * fastA r e
def blockB (r m n e : ℕ) := 121 * fastB 5 m * fastB 7 n * fastB r e
def blockP (r m n e : ℕ) := 405 * scale 5 m * scale 7 n * scale r e

lemma posBlock {r : ℕ} (hr : 7 < r) (m n e : ℕ) : 0 < blockP r m n e := by
  unfold blockP scale
  positivity

lemma block_rise {r i j k a b c : ℕ} (hr : 7 < r) (mi : i ≤ a) (nj : j ≤ b) (ek : k ≤ c) :
    blockA r i j k*blockP r a b c ≤ blockA r a b c*blockP r i j k ∧
    blockB r a b c*blockP r i j k ≤ blockB r i j k*blockP r a b c := by
  have u : 3 ≤ r := by omega
  have a5 := fast_eq (by decide : 3 ≤ 5)
  have a7 := fast_eq (by decide : 3 ≤ 7)
  have ar := fast_eq u
  unfold blockA blockB blockP
  rw [(a5 i).1,(a5 a).1,(a7 j).1,(a7 b).1,(ar k).1,(ar c).1,
    (a5 i).2,(a5 a).2,(a7 j).2,(a7 b).2,(ar k).2,(ar c).2]
  constructor
  · have m := Nat.mul_le_mul (monoM (by decide : 3 ≤ 5) mi)
      (Nat.mul_le_mul (monoM (by decide : 3 ≤ 7) nj) (monoM u ek))
    linarith only [m]
  · have g := Nat.mul_le_mul (monoG (by decide : 3 ≤ 5) mi)
      (Nat.mul_le_mul (monoG (by decide : 3 ≤ 7) nj) (monoG u ek))
    linarith only [g]

end FourthSupport

namespace FourthSupport
open Finset

/-- The arithmetic data after removing the 3^4 factor and singling out
the largest prime p. The long estimates below use only the last identity
and the threshold bounds. -/
structure Data5 (r p m n e g : ℕ) : Prop where
  lower : 7 < r
  order : r < p
  oddR : Odd r
  oddP : Odd p
  mlow : 8 ≤ m
  nlow : 12 ≤ n
  elow : 8 ≤ e
  glow : 8 ≤ g
  mgrid : m%12 = 0 ∨ m%12 = 8
  ngrid : n%12 = 0
  egrid : e%12 = 0 ∨ e%12 = 8
  ggrid : 4 ∣ g
  high : g < 3072
  mod8 : (3*(m/2+1)*(n/2+1)*(e/2+1)*(g/2+1))%8 = 1
  top : blockA r m n e*moment p (g+1)+blockB r m n e*geom p (g+1) =
    2*(blockP r m n e*scale p g)
  bound : ∀ t : ℕ, (t ≤ 5^m ∨ t ≤ 7^n ∨ t ≤ r^e ∨ t ≤ p^g) →
    t ≤ 15*(405*(denom 5 m t*(denom 7 n t*(denom r e t*denom p g t))))

lemma ceiling {r p m n e g : ℕ} (h : Data5 r p m n e g) :
    let x := blockA r m n e
    let y := blockB r m n e
    let z := blockP r m n e
    0 < x ∧ Odd x ∧ y ≤ z ∧ x < 2*z ∧ (p-1)*(18*z) ≤ p*(9*x+y) := by
  have hr := h.lower
  have hp := h.order
  have f : 3 ≤ r := by omega
  have t : 3 ≤ p := by omega
  have zero := h.top
  have aux {a i : ℕ} (ha : 3 ≤ a) (hi : 0 < i) (ho : Odd a) (he : 4 ∣ i) :
      Odd (fastA a i) ∧ fastB a i ≤ scale a i := by
    rw [(fast_eq ha i).1,(fast_eq ha i).2]
    exact ⟨odd_moment ho he,(coarse ha hi).2.2⟩
  have u := h.mgrid
  have v := h.ngrid
  have w := h.egrid
  have u' := h.mlow
  have v' := h.nlow
  have w' := h.elow
  have a := aux (by decide : 3 ≤ 5) (show 0 < m by omega) (by decide) (by omega)
  have b := aux (by decide : 3 ≤ 7) (show 0 < n by omega) (by decide) (by omega)
  have c := aux f (show 0 < e by omega) h.oddR (by omega)
  have odd : Odd (blockA r m n e) :=
    (((by decide : Odd (547:ℕ)).mul a.1).mul b.1).mul c.1
  have lim : blockB r m n e ≤ blockP r m n e :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 121 ≤ 405) a.2) b.2) c.2
  have eg := h.glow
  have full := edge t le_rfl eg
  have sm := (coarse t (show 0 < g by omega)).1
  refine ⟨odd.pos,odd,lim,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := scale p g)
    have lo := Nat.mul_lt_mul_of_pos_left sm odd.pos
    linarith only [lo,zero,Nat.zero_le (blockB r m n e*geom p (g+1))]
  · apply Nat.le_of_mul_le_mul_right _ (scale_pos t g)
    linarith only [congrArg (fun z : ℕ => 9*(p-1)*z) zero,
      Nat.mul_le_mul_left (9*blockA r m n e) full.1,
      Nat.mul_le_mul_left (blockB r m n e) full.2]

lemma last_data {r p m n e g : ℕ} (h : Data5 r p m n e g) :
    let x := blockA r m n e
    let y := blockB r m n e
    let z := blockP r m n e
    let v := (g+1)*(2*z)-((g+1)*x+y)
    0 < v ∧ p=(g*x+y-1)/v+1 ∧ (x+y)%p^8=(p*y)%p^8 ∧
      p^(g-1)<2*z ∧ 8*x ≤ 9*(2*z-x)*p := by
  let x := blockA r m n e
  let y := blockB r m n e
  let z := blockP r m n e
  let v := (g+1)*(2*z)-((g+1)*x+y)
  have hr := h.lower
  have ht := h.order
  have hp : 3 ≤ p := by omega
  have hg := h.glow
  obtain ⟨hx,odd,lim,lt,_⟩ := ceiling h
  obtain ⟨hv,base,hit⟩ := last_prime hp (by omega : 0 < g) hx h.top
  change 0 < v at hv
  change p = (g*x+y-1)/v+1 at base
  change (x+y)%p^g = (p*y)%p^g at hit
  change x < 2*z at lt
  change y ≤ z at lim
  have dv := pow_dvd_pow p hg
  refine ⟨hv,base,?_,?_,?_⟩
  · change (x+y)%p^8 = (p*y)%p^8
    rw [← Nat.mod_mod_of_dvd _ dv,hit,Nat.mod_mod_of_dvd _ dv]
  · change p^(g-1)<2*z
    by_contra! hle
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
    have oddp := Nat.odd_iff.mp h.oddP
    have ev := (show Even (p-1) by rw [Nat.even_iff];omega).mul_right y
    change Odd x at odd
    rw [eq] at odd
    exact (Nat.not_odd_iff_even.mpr ev) odd
  · change 8*x ≤ 9*(2*z-x)*p
    have lo : g*x ≤ p*v := by
      have fac := (Nat.div_lt_iff_lt_mul hv).mp (show (g*x+y-1)/v < p by omega)
      omega
    have up : v ≤ (g+1)*(2*z-x) := by
      unfold v
      rw [Nat.mul_sub]
      omega
    have cut := lo.trans (Nat.mul_le_mul_left p up)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < g+1 by omega)
    linarith only [cut,Nat.mul_le_mul_right x hg]

end FourthSupport

namespace FourthSupport
open Finset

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

lemma box {r p m n e g : ℕ} (h : Data5 r p m n e g)
    {i j k a b c : ℕ} (mi : i ≤ m) (ma : m ≤ a) (nj : j ≤ n) (nb : n ≤ b)
    (ek : k ≤ e) (ec : e ≤ c) :
    let l := blockP r i j k
    let u := blockP r a b c
    let top := 18*l*u
    let drop := top-(9*blockA r a b c*l + blockB r i j k*u)
    blockA r i j k < 2*l ∧ p*drop ≤ top := by
  have gt := h.lower
  have t := h.order
  have lo := block_rise gt mi nj ek
  have hi := block_rise gt ma nb ec
  have pos := posBlock gt m n e
  obtain ⟨_,_,_,sm,ceil⟩ := ceiling h
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := blockP r m n e)
    linarith only [lo.1,Nat.mul_lt_mul_of_pos_right sm (posBlock gt i j k)]
  · exact fit ceil hi.1 lo.2 (by omega) pos

def testCost (r i j k a b c top drop t : ℕ) : Bool :=
  let v := localCost r i j k a b c t
  Nat.ble t (v^3) && Nat.ble (t*drop^2) ((v*top)^2)

def allow (r i j k a b c : ℕ) : Bool :=
  let l := blockP r i j k
  let u := blockP r a b c
  let top := 18*l*u
  let drop := top-(9*blockA r a b c*l+blockB r i j k*u)
  Nat.blt (blockA r i j k) (2*l) && Nat.ble ((r+1)*drop) top &&
    testCost r i j k a b c top drop (5^i) &&
    testCost r i j k a b c top drop (7^j) &&
    testCost r i j k a b c top drop (r^k)

lemma allow_ok {r p m n e g : ℕ} (h : Data5 r p m n e g)
    {i j k a b c : ℕ} (mi : i ≤ m) (ma : m ≤ a) (nj : j ≤ n) (nb : n ≤ b)
    (ek : k ≤ e) (ec : e ≤ c) : allow r i j k a b c = true := by
  let l := blockP r i j k
  let u := blockP r a b c
  let top := 18*l*u
  let drop := top-(9*blockA r a b c*l+blockB r i j k*u)
  obtain ⟨small,lim⟩ := box h mi ma nj nb ek ec
  change p*drop ≤ top at lim
  have ok (t : ℕ) (ht : t ≤ 5^m ∨ t ≤ 7^n ∨ t ≤ r^e) :
      testCost r i j k a b c top drop t = true := by
    obtain ⟨lo,hi⟩ := bound_small h.lower h.order h.mlow h.nlow h.elow h.glow h.high
      h.bound mi ma nj nb ek ec ht
    let d := localCost r i j k a b c t
    have le : t*drop^2 ≤ (d*top)^2 := by
      calc
        _ ≤ (d*p)^2*drop^2 := Nat.mul_le_mul_right _ hi
        _ = (d*(p*drop))^2 := by rw [← mul_pow,mul_assoc]
        _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ lim) _
    exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr lo,Nat.ble_eq.mpr le⟩
  have gap := (Nat.mul_le_mul_right drop (show r+1 ≤ p from h.order)).trans lim
  have hr := h.lower
  unfold allow
  dsimp only
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨Nat.blt_eq.mpr small,Nat.ble_eq.mpr gap⟩,
    ok _ (Or.inl (Nat.pow_le_pow_right (by decide : 0 < 5) mi))⟩,
    ok _ (Or.inr (Or.inl (Nat.pow_le_pow_right (by decide : 0 < 7) nj)))⟩,
    ok _ (Or.inr (Or.inr (Nat.pow_le_pow_right (by omega : 0 < r) ek)))⟩

end FourthSupport

namespace FourthSupport
open Finset

def seed (m n e : ℕ) :=
  8+(2*(3*(m/2+1)*(n/2+1)*(e/2+1))+6)%16

def lastScan (x y z r l : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, a => Nat.ble (2*z) (l^(a-1)) ||
      (screen x y z a r && lastScan x y z r l k (a+16))

def leaf (r m n e : ℕ) : Bool :=
  let x := blockA r m n e
  let y := blockB r m n e
  let z := blockP r m n e
  let l := max (r+1) (8*x/(9*(2*z-x)))
  Nat.ble (2*z) x || lastScan x y z r l 192 (seed m n e)

def halves (i w : ℕ) (f : ℕ → Bool) : Bool :=
  f i && f (i+w)

def cube (r : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,j,k =>
    let m := 12*i+8
    let n := 12*j+12
    let e := 12*k+8
    !(allow r m n e (m+4) n (e+4)) ||
      halves m 4 fun a => halves e 4 fun b => leaf r a n b
  | h+1,i,j,k =>
    let w := 2^h
    !(allow r (12*i+8) (12*j+12) (12*k+8)
      (12*(i+w+w)) (12*(j+w+w)) (12*(k+w+w))) ||
      halves i w fun a => halves j w fun b => halves k w fun c => cube r h a b c

end FourthSupport

namespace FourthSupport
open Finset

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

lemma leaf_catches {r p m n e g : ℕ} (h : Data5 r p m n e g) :
    leaf r m n e = false := by
  obtain ⟨hv,base,hit,hpow,lower⟩ := last_data h
  have lt := h.order
  have hr := h.lower
  have ⟨lo,eq⟩ := start_index h.mod8 h.ggrid h.glow
  have hg := h.high
  have sm := (ceiling h).2.2.2.1
  have low := Nat.div_le_of_le_mul (show
    8*blockA r m n e ≤ 9*(2*blockP r m n e-blockA r m n e)*p from lower)
  have cut : Nat.ble (2*blockP r m n e) (blockA r m n e) = false :=
    Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp sm.not_ge)
  unfold leaf
  dsimp only
  rw [cut,Bool.false_or]
  exact scan_catches (by omega) (max_le lt low) lt hpow hv base hit lo eq (by omega)

end FourthSupport

namespace FourthSupport
open Finset

def within (i w d v : ℕ) := 12*i+d ≤ v ∧ v ≤ 12*(i+w)

lemma descend {i w d v : ℕ} (h : within i (w+w) d v) (hd : d ≤ 12)
    (hv : v%12 = 0 ∨ v%12 = d) (f : ℕ → Bool)
    (child : ∀ a, within a w d v → f a = false) : halves i w f = false := by
  unfold within at *
  unfold halves
  by_cases le : v ≤ 12*(i+w)
  · rw [child i (by omega),Bool.false_and]
  rw [child (i+w) (by omega),Bool.and_false]

lemma endpair {i v : ℕ} (h : within i 1 8 v)
    (hv : v%12 = 0 ∨ v%12 = 8) (f : ℕ → Bool) (last : f v = false) :
    halves (12*i+8) 4 f = false := by
  unfold within at h
  unfold halves
  have pair : v = 12*i+8 ∨ v = 12*i+8+4 := by omega
  rcases pair with rfl|rfl
  · rw [last,Bool.false_and]
  rw [last,Bool.and_false]

lemma cover {r p m n e g : ℕ} (h : Data5 r p m n e g) (t i j k : ℕ)
    (hi : within i (2^t) 8 m) (hj : within j (2^t) 12 n) (hk : within k (2^t) 8 e) :
    cube r t i j k = false := by
  induction t generalizing i j k with
  | zero =>
    have a : 12*i+8 ≤ m ∧ m ≤ 12*i+8+4 := by
      unfold within at hi
      rw [pow_zero] at hi
      omega
    have b : 12*j+12 = n := by
      unfold within at hj
      rw [pow_zero] at hj
      omega
    have c : 12*k+8 ≤ e ∧ e ≤ 12*k+8+4 := by
      unfold within at hk
      rw [pow_zero] at hk
      omega
    have u := allow_ok h a.1 a.2 b.le b.ge c.1 c.2
    rw [cube]
    rw [u,Bool.not_true,Bool.false_or,b]
    apply endpair hi h.mgrid
    apply endpair hk h.egrid
    exact leaf_catches h
  | succ t ih =>
    have pow : 2^(t+1) = 2^t+2^t := by rw [pow_succ];omega
    rw [pow] at hi hj hk
    have u := allow_ok h hi.1 hi.2 hj.1 hj.2 hk.1 hk.2
    rw [cube]
    rw [← Nat.add_assoc i,← Nat.add_assoc j,← Nat.add_assoc k] at u
    rw [u,Bool.not_true,Bool.false_or]
    apply descend hi (by decide) h.mgrid
    intro a ha
    apply descend hj (by decide) (Or.inl h.ngrid)
    intro b hb
    apply descend hk (by decide) h.egrid
    intro c hc
    exact ih a b c ha hb hc

lemma all_covered {r p m n e g : ℕ} (h : Data5 r p m n e g)
    (hm : m < 3072) (hn : n < 3072) (he : e < 3072) :
    cube r 8 0 0 0 = false := by
  have a := h.mlow
  have b := h.nlow
  have c := h.elow
  apply cover h <;> unfold within <;> norm_num <;> omega

end FourthSupport

namespace FourthSupport
open Finset

lemma classify_r (r : ℕ) (hp : r.Prime) (hl : 15 < r) (hu : r < 132) :
    r=17 ∨ r=19 ∨ r=23 ∨ r=29 ∨ r=31 ∨ r=37 ∨ r=41 ∨ r=43 ∨ r=47 ∨ r=53 ∨ r=59 ∨ r=61 ∨ r=67 ∨ r=71 ∨ r=73 ∨ r=79 ∨ r=83 ∨ r=89 ∨ r=97 ∨ r=101 ∨ r=103 ∨ r=107 ∨ r=109 ∨ r=113 ∨ r=127 ∨ r=131 := by
  have t : ∀ a : Fin 132, Nat.Prime a.val → 15 < a.val →
      a.val=17 ∨ a.val=19 ∨ a.val=23 ∨ a.val=29 ∨ a.val=31 ∨ a.val=37 ∨ a.val=41 ∨ a.val=43 ∨ a.val=47 ∨ a.val=53 ∨ a.val=59 ∨ a.val=61 ∨ a.val=67 ∨ a.val=71 ∨ a.val=73 ∨ a.val=79 ∨ a.val=83 ∨ a.val=89 ∨ a.val=97 ∨ a.val=101 ∨ a.val=103 ∨ a.val=107 ∨ a.val=109 ∨ a.val=113 ∨ a.val=127 ∨ a.val=131 := by decide +kernel
  exact t ⟨r,hu⟩ hp hl

end FourthSupport

namespace FourthSupport
open Finset

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_17 : cube 17 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_19 : cube 19 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_23 : cube 23 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_29 : cube 29 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_31 : cube 31 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_37 : cube 37 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_41 : cube 41 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_43 : cube 43 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_47 : cube 47 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_53 : cube 53 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_59 : cube 59 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_61 : cube 61 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_67 : cube 67 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_71 : cube 71 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_73 : cube 73 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_79 : cube 79 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_83 : cube 83 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_89 : cube 89 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_97 : cube 97 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_101 : cube 101 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_103 : cube 103 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_107 : cube 107 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_109 : cube 109 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_113 : cube 113 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_127 : cube 127 8 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_131 : cube 131 8 0 0 0 = true := by decide +kernel

end FourthSupport

namespace FourthSupport
open Finset

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma verified_row (r : ℕ) (hp : r.Prime) (hl : 15 < r) (hu : r < 132) :
    cube r 8 0 0 0 = true := by
  rcases classify_r r hp hl hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_17
  · exact row_19
  · exact row_23
  · exact row_29
  · exact row_31
  · exact row_37
  · exact row_41
  · exact row_43
  · exact row_47
  · exact row_53
  · exact row_59
  · exact row_61
  · exact row_67
  · exact row_71
  · exact row_73
  · exact row_79
  · exact row_83
  · exact row_89
  · exact row_97
  · exact row_101
  · exact row_103
  · exact row_107
  · exact row_109
  · exact row_113
  · exact row_127
  · exact row_131

end FourthSupport

namespace FourthSupport
open Finset

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem first_branch : ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  s.card = 5 → 3 ∈ s → 5 ∈ s → 7 ∈ s →
  (e 3 = 4 ∨ e 3 = 8 ∧ e 5 = 8 ∧ (e 7 = 12 ∨ e 7 = 24 ∨ e 7 = 36)) →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < e p ∧ 4 ∣ e p) →
  (∀ p ∈ s, p ≠ 3 → e p % 12 = 0 ∨ (e p % 12 = 8 ∧ p % 9 ≠ 7)) →
  Odd (s.filter fun p => e p % 12 = 8 ∧
    (p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8)).card →
  (∏ p ∈ s, (e p/2+1))%8 = 1 →
  let d := s.card*(6^s.card-1)
  let r := ∏ p ∈ s, p
  let f := ∏ p ∈ s, (p-1)
  let n := ∏ p ∈ s, p^e p
  let k := 3*s.card*(∏ p ∈ s, (e p+1))*f^2
  let c := 5^(s.card-1)
  2*f < r →
  n < 3^(2*(Nat.log 3 (3*d)+1)*d) →
  n ≤ k^(2^s.card-1) →
  (∃ p ∈ s, p^e p ≤ k) →
  (∀ p ∈ s, r*(c-(p-1)) ≤ c*(r-2*f)*p*(e p+1)) →
  (∀ t : ℕ, (∃ p ∈ s, t ≤ p^e p) →
    t ≤ 3*s.card*(∏ p ∈ s, if t ≤ p then e p+1
        else if t ≤ p^e p then (e p+1)*(p-1)^2 else (e p+1)*p^e p)) →
  (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i*(i+1)) +
  (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i) ≠ 2*(∏ p ∈ s, (e p+1)*p^e p) := by
  intro s v hc a b c cases0 hv mods _ mod8
  dsimp only
  intro _ box _ _ _ cuts eq0
  have large (p : ℕ) (hp : p ∈ s) : 3 ≤ p := by
    have := (hv p hp).1.two_le
    have := Nat.odd_iff.mp (hv p hp).2.1
    omega
  have support {p : ℕ} (hp : p ∈ s) : Odd p ∧ 3 ≤ p ∧ 0 < v p :=
    ⟨(hv p hp).2.1,large p hp,(hv p hp).2.2.1⟩
  have small (i : ℕ) (hi : i ∈ s) : v i + 1 ≤ 855250 := by
    have d : 2*(Nat.log 3 (3*(5*(6^5-1)))+1)*(5*(6^5-1)) = 855250 := by decide
    rw [hc,d] at box
    have pos : 0 < ∏ q ∈ s, q^v q :=
      prod_pos fun q hq => pow_pos (hv q hq).1.pos _
    have z := Nat.le_of_dvd pos (dvd_prod_of_mem (fun p => p^v p) hi)
    have step {k : ℕ} (hh : (∏ q ∈ s, q^v q) < 3^k) : v i + 1 ≤ k :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
        ((Nat.pow_le_pow_left (large i hi) _).trans z |>.trans_lt hh)
    exact step box
  have eq : (∏ i ∈ s, moment i (v i+1)) + (∏ i ∈ s, geom i (v i+1)) =
      2*(∏ i ∈ s, scale i (v i)) := eq0
  have threshold' (t : ℕ) (hm : ∃ i ∈ s, t ≤ i^v i) :
      t ≤ 3*s.card*(∏ i ∈ s, denom i (v i) t) := cuts t hm
  obtain ⟨r,p,hr,lt,hs⟩ := split_five hc
    (fun i hi => ⟨(hv i hi).1,large i hi⟩) a b c
  have h₁ : r ∈ s := by rw [hs];simp
  have h₂ : p ∈ s := by rw [hs];simp
  have aux := evaluate_five hr lt hs
  have three : v 3 = 4 := by
    have te := mods r h₁ (by omega)
    have tg := mods p h₂ (by omega)
    rcases cases0 with h|⟨u,w,j⟩
    · exact h
    exfalso
    apply remove_eight (by omega : 3 ≤ r) lt (support h₁).1 j
      (small r h₁) (small p h₂)
      ⟨(support h₁).2.2,by omega⟩ ⟨(support h₂).2.2,by omega⟩
    · rw [aux,aux,aux,u,w] at eq
      simpa only [mul_assoc] using eq
    · intro t h
      have hm : ∃ i ∈ s, t ≤ i^v i := by
        rcases h with z|z
        · exact ⟨r,h₁,z⟩
        exact ⟨p,h₂,z⟩
      have cut := threshold' t hm
      rw [hc,aux,u,w] at cut
      exact cut
  have res (i : ℕ) (hi : i ∈ s) (hz : i ≠ 3) :
      8 ≤ v i ∧ (v i%12 = 0 ∨ v i%12 = 8) := by
    have := mods i hi hz
    have := (support hi).2.2
    omega
  have m := res 5 b (by decide)
  have e := res r h₁ (by omega)
  have g := res p h₂ (by omega)
  have d0 : v 7%12 = 0 := by
    have := mods 7 c (by decide)
    omega
  have d : 12 ≤ v 7 := by
    have := (support c).2.2
    omega
  have top := eq
  rw [aux,aux,aux,three] at top
  obtain ⟨a3,b3,c3⟩ := start_3
  rw [show 4+1=5 by decide,a3,b3,c3] at top
  simp only [← mul_assoc] at top
  have zero : 547*moment 5 (v 5+1)*moment 7 (v 7+1)*
        moment r (v r+1)*moment p (v p+1)+
      121*geom 5 (v 5+1)*geom 7 (v 7+1)*
        geom r (v r+1)*geom p (v p+1) =
      2*(405*scale 5 (v 5)*scale 7 (v 7)*
        scale r (v r)*scale p (v p)) := by
    simpa only [← mul_assoc] using top
  have rr := four_interval m.1 d hr lt e.1 g.1 zero
  have bound (t : ℕ) (z : t ≤ 5^v 5 ∨ t ≤ 7^v 7 ∨
      t ≤ r^v r ∨ t ≤ p^v p) :
      t ≤ 15*(405*(denom 5 (v 5) t*(denom 7 (v 7) t*
        (denom r (v r) t*denom p (v p) t)))) := by
    have hm : ∃ i ∈ s, t ≤ i^v i := by
      rcases z with z|z|z|z
      · exact ⟨5,b,z⟩
      · exact ⟨7,c,z⟩
      · exact ⟨r,h₁,z⟩
      exact ⟨p,h₂,z⟩
    have cut := threshold' t hm
    rw [hc,aux,three] at cut
    exact cut.trans (Nat.mul_le_mul_left 15 (Nat.mul_le_mul_right _
      (show denom 3 4 t ≤ 405 from denom_loose (by decide) _ _ (by decide))))
  obtain ⟨em,en,ee,eg⟩ := compress hr rr.2 lt (small 5 b) (small 7 c) (small r h₁)
    (small p h₂) (global_cut hr lt g.1 bound)
  have pass := verified_row r (hv r h₁).1 rr.1 rr.2
  suffices z : cube r 8 0 0 0 = false by rw [pass] at z;contradiction
  apply all_covered (p:=p) (g:=v p) _ em en ee
  refine ⟨hr,lt,(support h₁).1,(support h₂).1,m.1,d,e.1,g.1,m.2,d0,e.2,
    (hv p h₂).2.2.2,eg,?_,?_,bound⟩
  · have eq8 := mod8
    rw [aux,three] at eq8
    simpa only [← mul_assoc] using eq8
  · unfold blockA blockB blockP
    have aa := fast_eq (by decide : 3 ≤ 5) (v 5)
    have bb := fast_eq (by decide : 3 ≤ 7) (v 7)
    have cc := fast_eq (by omega : 3 ≤ r) (v r)
    rw [aa.1,bb.1,cc.1,aa.2,bb.2,cc.2]
    exact zero

end FourthSupport

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  exact FourthSupport.first_branch
