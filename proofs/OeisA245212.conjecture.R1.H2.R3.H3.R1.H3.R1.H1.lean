import OMAReductions.R_OeisA245212_conjecture_R1_H2_R3_H3_R1_H3_R1

-- Step OeisA245212.conjecture.R1.H2.R3.H3.R1.H3.R1.H1: hypothesis H1 of reduction OeisA245212.conjecture.R1.H2.R3.H3.R1.H3.R1
-- Credit: @a458312

/-!
# An effective two-box bound for the even part of A245212

Adjoin 2 with exponent t-1 to the support of odd primes. The balance
in H1 becomes the exact equality of the two divisor products. The
first threshold where its rational approximation is exact gives
either a height bound immediately, or a single intermediate prime p.
In the latter case the weighted/geometric ratio of the other factors
is at most p-1. Two such ratios already have product strictly greater
than either exponent length, giving the extra unit of separation in H1.

The quantitative point is to combine the two rational approximations
to the prefix weight in a single pass. Up to p the target is 2.
Above p the target is 2*(p-1)/p, so the gap estimate costs a factor p.
Adjoining p to the prefix with exponent ONE makes its denominator
2 and 2*p on the respective intervals. The sorted bound is now applied
only once. This keeps the exponent at 6^(m+1) for a prefix of m primes
and gives the prescribed J after a logarithmic cutoff.

The general threshold estimates are adapted from our reductions
#401677 and #402298. For related finiteness results with further
restrictions see Yi Yu, https://aixiv.online/abs/2612.02176 .
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4618f6da0230152ec9e8a934b1ed84c495111d0d/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8020404a4956822a404b9516f81891feae92f5dd/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.lean

namespace EvenHeight245212
open Finset

def moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
def geom (p h : ℕ) := ∑ i ∈ range h, p^i

def scale (p e : ℕ) := (e+1)*p^e

/-- Sort implicit bounds without choosing any order among equal values. -/
lemma sorted_bound {ι : Type*} (s : Finset ι) (v w : ι → ℕ) (k : ℕ)
    (hp : ∀ i ∈ s, 0 < v i)
    (h : ∀ i ∈ s, v i ≤ k * ∏ j ∈ s.filter (fun j => v j < v i), v j ^ w j) :
    k * (∏ j ∈ s, v j ^ w j) ≤ k ^ (∏ j ∈ s, (w j + 1)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|hne
    · simp [h0]
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image v hne
    have mem (j : ι) (hj : j ∈ s.erase i) := (mem_erase.mp hj).2
    have sub (j : ι) (hj : j ∈ s) :
        s.filter (fun a => v a < v j) = (s.erase i).filter (fun a => v a < v j) := by
      ext l
      simp only [mem_filter,mem_erase]
      refine ⟨fun z => ⟨⟨?_,z.1⟩,z.2⟩, fun z => ⟨z.1.2,z.2⟩⟩
      intro he
      exact (not_lt.mpr (hmax j hj)) (he ▸ z.2)
    have small := ih (s.erase i) (erase_ssubset hi) (fun j hj => hp j (mem j hj))
      (fun j hj => (sub j (mem j hj)) ▸ h j (mem j hj))
    have top : v i ≤ k * ∏ j ∈ s.erase i, v j ^ w j := by
      refine (h i hi).trans (Nat.mul_le_mul_left k ?_)
      rw [sub i hi]
      exact prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _)
        fun j hj _ => Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (hp j (mem j hj)).ne')
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase s (fun j => w j+1) hi]
    calc
      _ = v i^w i * (k * ∏ j ∈ s.erase i, v j ^ w j) := by ring
      _ ≤ (k ^ (∏ j ∈ s.erase i, (w j+1)))^w i *
          (k ^ (∏ j ∈ s.erase i, (w j+1))) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (top.trans small) _) small
      _ = _ := by rw [← pow_succ,← pow_mul,Nat.mul_comm _ (w i+1)]

/-- Clear all denominators before propagating the local errors. -/
lemma sum_error {ι : Type*} (s : Finset ι) (u v c : ι → ℕ) (t : ℕ)
    (h : ∀ i ∈ s, u i ≤ c i ∧ v i ≤ c i ∧ t*u i ≤ t*v i+c i) :
    t*(∏ i ∈ s, u i) ≤ t*(∏ i ∈ s, v i) + s.card*(∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h' (j : ι) (hj : j ∈ s) := h j (mem_insert_of_mem hj)
    have h₁ := h i (mem_insert_self _ _)
    have h₂ := ih h'
    have h₃ : (∏ j ∈ s, u j) ≤ (∏ j ∈ s, c j) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => (h' j hj).1
    rw [prod_insert hi,prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    have a := Nat.mul_le_mul_right (∏ j ∈ s, u j) h₁.2.2
    have b := Nat.mul_le_mul_left (v i) h₂
    have d := Nat.mul_le_mul_left (c i) h₃
    have e := Nat.mul_le_mul_right (s.card*(∏ j ∈ s, c j)) h₁.2.1
    linarith only [a,b,d,e]

lemma two_errors {ι : Type*} (s : Finset ι) (u v c : ι → ℕ) (t : ℕ)
    (h : ∀ i ∈ s, u i ≤ c i ∧ v i ≤ c i ∧
      t*u i ≤ t*v i+c i ∧ t*v i ≤ t*u i+c i) :
    t*(∏ i ∈ s, u i) ≤ t*(∏ i ∈ s, v i) + s.card*(∏ i ∈ s, c i) ∧
    t*(∏ i ∈ s, v i) ≤ t*(∏ i ∈ s, u i) + s.card*(∏ i ∈ s, c i) :=
  ⟨sum_error s u v c t fun i hi => by obtain ⟨a,b,d,_⟩ := h i hi; exact ⟨a,b,d⟩,
   sum_error s v u c t fun i hi => by obtain ⟨a,b,_,e⟩ := h i hi; exact ⟨b,a,e⟩⟩

lemma discrete_gap {a b p x y d s t : ℕ} (hp : 0 < p) (e : a+b = 2*p)
    (hn : x+y ≠ 2*d)
    (ha : t*(a*d) ≤ t*(x*p) + s*(a*d))
    (ha' : t*(x*p) ≤ t*(a*d) + s*(a*d))
    (hb : t*(b*d) ≤ t*(y*p) + s*(p*d))
    (hb' : t*(y*p) ≤ t*(b*d) + s*(p*d)) :
    t ≤ 3*s*d := by
  apply Nat.le_of_mul_le_mul_right _ hp
  have ea := Nat.mul_le_mul_right (s*d) (show a ≤ 2*p by omega)
  have he := congrArg (fun z : ℕ => t*(z*d)) e
  change t*((a+b)*d) = t*(2*p*d) at he
  rcases Nat.lt_or_gt_of_ne hn with h|h
  · have hh := Nat.mul_le_mul_right (t*p) (show x+y+1 ≤ 2*d from h)
    linarith only [ha,hb,hh,he,ea]
  · have hh := Nat.mul_le_mul_right (t*p) (show 2*d+1 ≤ x+y from h)
    linarith only [ha',hb',hh,he,ea]

def numer (p e t : ℕ) :=
  if t ≤ p then e+1
  else if t ≤ p^e then p*((e+1)*(p-1)-1)
  else moment p (e+1)

def numerG (p e t : ℕ) :=
  if t ≤ p then 1
  else if t ≤ p^e then p*(p-1)
  else geom p (e+1)

def denom (p e t : ℕ) :=
  if t ≤ p then e+1
  else if t ≤ p^e then (e+1)*(p-1)^2
  else scale p e

-- The two telescoping identities also underlie LastDivisor.identities.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbad75bd9108519e917624c8a24d87c542f54638/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean
lemma telescoping {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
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

lemma scale_pos {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 0 < scale p e := by
  unfold scale
  positivity

lemma coarse {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) :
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

lemma closed {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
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

def close (u v c t : ℕ) : Prop :=
  u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c

lemma close.self {u c t : ℕ} (h : u ≤ c) : close u u c t :=
  ⟨h,h,by omega,by omega⟩

lemma close.direct {u v c t : ℕ} (h : v ≤ u) (b : u ≤ c)
    (a : t*u ≤ t*v+c) : close u v c t :=
  ⟨b,h.trans b,a,by have := Nat.mul_le_mul_left t h; omega⟩

lemma close.flip {u v c t : ℕ} (a : close u v c t) : close v u c t :=
  ⟨a.2.1,a.1,a.2.2.2,a.2.2.1⟩

lemma tail {p t a b d c : ℕ} (hp : 2 ≤ p) (ht : t ≤ p)
    (h : (p-1)*a ≤ p*b) (ha : b ≤ a) (hc : a ≤ c) :
    close (a*d) (b*d) (c*d) t := by
  apply close.direct (Nat.mul_le_mul_right d ha) (Nat.mul_le_mul_right d hc)
  have hc' : (p-1)*a+a = p*a := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ p by omega)]
  have he : t*a ≤ t*b+c := by
    have m := Nat.mul_le_mul_right (a-b) ht
    have eq := Nat.sub_add_cancel ha
    linarith only [m,h,hc,hc',congrArg (fun z : ℕ => t*z) eq,congrArg (fun z : ℕ => p*z) eq]
  linarith only [Nat.mul_le_mul_right d he]

lemma approx_big {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p) :
    close (moment p (e+1)*(e+1)) ((e+1)*scale p e) (moment p (e+1)*(e+1)) t ∧
    close (geom p (e+1)*(e+1)) (scale p e) (scale p e*(e+1)) t := by
  obtain ⟨ga,gb⟩ := telescoping hp e
  obtain ⟨a,b,c⟩ := coarse hp he
  constructor
  · rw [mul_comm (e+1) (scale p e)]
    exact tail hp ht (by omega) a.le le_rfl
  · have eq : scale p e = p^e*(e+1) := by unfold scale; ring
    exact (show close (geom p (e+1)*(e+1)) (p^e*(e+1)) (scale p e*(e+1)) t from
      tail hp ht (by omega) b.le c) |> fun z => by rwa [← eq] at z

lemma approx_small {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p^e) :
    close (moment p (e+1)*((e+1)*(p-1)^2)) (p*((e+1)*(p-1)-1)*scale p e)
      (moment p (e+1)*((e+1)*(p-1)^2)) t ∧
    close (geom p (e+1)*((e+1)*(p-1)^2)) (p*(p-1)*scale p e)
      (scale p e*((e+1)*(p-1)^2)) t := by
  obtain ⟨ca,cb⟩ := closed hp e
  have a := (coarse hp he).1
  have pp : 1 ≤ p-1 := by omega
  have one : 1 ≤ (e+1)*(p-1)^2 :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ pp)
  have bound : p ≤ (e+1)*(p-1) := by
    have := Nat.mul_le_mul_right (p-1) (show 2 ≤ e+1 by omega)
    omega
  have bound' : p*(p-1) ≤ (e+1)*(p-1)^2 := by
    rw [pow_two,← mul_assoc]
    exact Nat.mul_le_mul_right _ bound
  constructor
  · have eq : moment p (e+1)*((e+1)*(p-1)^2) =
        p*((e+1)*(p-1)-1)*scale p e + (e+1) := by
      unfold scale
      linarith only [congrArg (fun z : ℕ => z*(e+1)) ca]
    apply close.direct (by omega) le_rfl
    have h : t*(e+1) ≤ scale p e := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ ht
    have b := Nat.mul_le_mul_left (moment p (e+1)) one
    linarith only [a,h,b,congrArg (fun z : ℕ => t*z) eq]
  · have eq : p*(p-1)*scale p e =
        geom p (e+1)*((e+1)*(p-1)^2) + (p-1)*(e+1) := by
      unfold scale
      linarith only [congrArg (fun z : ℕ => z*(e+1)) cb]
    apply close.flip
    apply close.direct (by omega)
    · rw [mul_comm (p*(p-1))]
      exact Nat.mul_le_mul_left _ bound'
    · have h := Nat.mul_le_mul_right ((p-1)*(e+1)) ht
      have g := Nat.mul_le_mul_left (scale p e) ((show p-1 ≤ p*(p-1) from
        Nat.le_mul_of_pos_left _ (by omega)).trans bound')
      unfold scale at eq g ⊢
      linarith only [h,g,congrArg (fun z : ℕ => t*z) eq]

lemma local_estimate {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) (t : ℕ) :
    close (moment p (e+1)*denom p e t) (numer p e t*scale p e)
      (moment p (e+1)*denom p e t) t ∧
    close (geom p (e+1)*denom p e t) (numerG p e t*scale p e)
      (scale p e*denom p e t) t := by
  unfold denom numer numerG
  by_cases ht : t ≤ p
  · simpa only [if_pos ht,one_mul] using approx_big hp he ht
  simp only [if_neg ht]
  by_cases ht' : t ≤ p^e
  · simpa only [if_pos ht'] using approx_small hp he ht'
  simp only [if_neg ht']
  exact ⟨close.self le_rfl, close.self (Nat.mul_le_mul_right _ (coarse hp he).2.2)⟩

lemma product_estimate (s : Finset ℕ) (a b p x y d : ℕ → ℕ) (t : ℕ)
    (hp : ∀ i ∈ s, 0 < p i)
    (h : ∀ i ∈ s, close (a i*d i) (x i*p i) (a i*d i) t ∧
      close (b i*d i) (y i*p i) (p i*d i) t)
    (he : (∏ i ∈ s, a i)+(∏ i ∈ s, b i) = 2*(∏ i ∈ s, p i))
    (hne : (∏ i ∈ s, x i)+(∏ i ∈ s, y i) ≠ 2*(∏ i ∈ s, d i)) :
    t ≤ 3*s.card*(∏ i ∈ s, d i) := by
  have ea := two_errors s (fun i => a i*d i) (fun i => x i*p i) (fun i => a i*d i) t
    fun i hi => (h i hi).1
  have eb := two_errors s (fun i => b i*d i) (fun i => y i*p i) (fun i => p i*d i) t
    fun i hi => (h i hi).2
  simp only [prod_mul_distrib] at ea eb
  exact discrete_gap (prod_pos hp) he hne ea.1 ea.2 eb.1 eb.2

lemma upper_denom {p : ℕ} (hp : 2 ≤ p) (e t : ℕ) :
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

lemma top_strict {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p) :
    numer p e t*scale p e < moment p (e+1)*denom p e t ∧
    numerG p e t*scale p e < geom p (e+1)*denom p e t := by
  simp only [numer,numerG,denom,if_pos ht,one_mul]
  have z := coarse hp he
  constructor
  · rw [mul_comm (e+1)]
    exact Nat.mul_lt_mul_of_pos_right z.1 (Nat.succ_pos _)
  · unfold scale
    rw [mul_comm (e+1)]
    exact Nat.mul_lt_mul_of_pos_right z.2.1 (Nat.succ_pos _)

lemma no_middle {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e)
    (hn : ¬ (p < t ∧ t ≤ p^e)) :
    numer p e t * scale p e ≤ moment p (e+1)*denom p e t ∧
    numerG p e t * scale p e ≤ geom p (e+1)*denom p e t := by
  by_cases ht : t ≤ p
  · have a := top_strict hp he ht
    exact ⟨a.1.le,a.2.le⟩
  have ng : ¬ t ≤ p^e := fun h => hn ⟨lt_of_not_ge ht,h⟩
  simp [numer,numerG,denom,ht,ng]

lemma log_cut {u d : ℕ} (hd : 0 < d) (hu : 3^u ≤ (3*(u+1))^d) :
    u+1 ≤ 2*(Nat.log 3 (3*d)+1)*d := by
  let q := u/d
  have qle : q*d ≤ u := Nat.div_mul_le_self u d
  have ult : u < (q+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have cut : 3^q ≤ 3*(u+1) := by
    apply (Nat.pow_le_pow_iff_left hd.ne').mp
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) qle).trans hu
  have half : q+1 ≤ 3^((q+1)/2) := by
    by_cases h : q = 0
    · simp [h]
    exact le_trans (show q+1 ≤ 3*((q+1)/2) by omega)
      (Nat.mul_le_pow (by decide : 3 ≠ 1) _)
  have pow : 3^(q/2) ≤ 3*d := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^((q+1)/2) by positivity)
    rw [← pow_add,show q/2+(q+1)/2=q by omega]
    calc
      _ ≤ 3*(u+1) := cut
      _ ≤ 3*((q+1)*d) := Nat.mul_le_mul_left _ ult
      _ ≤ 3*(3^((q+1)/2)*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ half)
      _ = _ := by ring
  have level := Nat.le_log_of_pow_le (by decide : 1 < 3) pow
  exact le_trans ult (Nat.mul_le_mul_right d (by omega))

lemma coarse_power (q k : ℕ) :
    (q+1)^(k+1) ≤ q^k*(q+1)+k*(q+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_left q ih
    rw [pow_succ q]
    have e := pow_succ (q+1) k
    rw [pow_succ (q+1) (k+1)]
    linarith only [h,congrArg (fun z : ℕ => k*z) e,Nat.zero_le (k*(q+1)^k)]

lemma grow_one {p q : ℕ} (h : 3 ≤ p) (h' : p ≤ q) :
    (q+1)^p ≤ q^p*p := by
  obtain ⟨k,rfl⟩ : ∃ k, p=k+1 := ⟨p-1,by omega⟩
  have hh : (q+1)^2 ≤ q*(k+1)*(q+1-k) := by
    have a : 2*q ≤ (k+1)*(q+1-k) := by
      have l := Nat.sub_add_cancel (show k ≤ q+1 by omega)
      nlinarith only [l,show 1 ≤ k by omega,show 2 ≤ q+1-k by omega]
    have b : (q+1)^2 ≤ 2*q^2 := by nlinarith
    linarith only [b,Nat.mul_le_mul_left q a]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (q+1)^2 by positivity)
  have cut : (q+1)^k*(q+1-k) ≤ q^k*(q+1) := by
    have c := coarse_power q k
    rw [pow_succ] at c
    have a := congrArg (fun z : ℕ => (q+1)^k*z) (Nat.sub_add_cancel (show k ≤ q+1 by omega))
    linarith only [c,a]
  rw [pow_succ,pow_succ q]
  linarith only [Nat.mul_le_mul_left ((q+1)^k*(q+1)) hh,
    Nat.mul_le_mul_right (q*(k+1)*(q+1)) cut]

lemma swap_exponents {p q : ℕ} (h : 3 ≤ p) (h' : p ≤ q) :
    q^p ≤ p^q := by
  induction q, h' using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih =>
    rw [pow_succ p]
    exact (grow_one h hq).trans (Nat.mul_le_mul_right _ ih)

lemma mixed_exponents {p q a b : ℕ} (hp : 3 ≤ p) (hq : 2 ≤ q)
    (ha : p ≤ a) (ha' : q ≤ a) (hb : b < p) :
    q^b * ((p-1-b)*(q-1)+1) < p^a := by
  have large : q ^ p ≤ p ^ a :=
    (Nat.pow_le_pow_left ha' _).trans (swap_exponents hp ha)
  have he : b+(p-1-b)+1=p := by omega
  have hx : (p-1-b)*(q-1)+1 < (p-1-b+1)*q := by
    have := Nat.mul_le_mul_left (p-1-b) (Nat.sub_le q 1)
    linarith
  have hm : p-1-b+1 ≤ q^(p-1-b) := by
    induction (p-1-b) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      nlinarith
  apply lt_of_lt_of_le _ large
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (by positivity : 0 < q^b)) ?_
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q hm)) ?_
  rw [← mul_assoc,← pow_add,← pow_succ,he]

lemma advantage {p q a b : ℕ} (hp : 3 ≤ p) (hq : 2 ≤ q)
    (ha : p ≤ a) (ha' : q ≤ a) (hb : b < p) :
    q^b * ((p-1-b)*(q-1)+1) < p^a * ((a-q+1)*(p-1)-1) := by
  apply lt_of_lt_of_le (mixed_exponents hp hq ha ha' hb)
  apply Nat.le_mul_of_pos_right
  exact Nat.sub_pos_of_lt (lt_of_lt_of_le (show 1 < p-1 by omega)
    (Nat.le_mul_of_pos_left (p-1) (by omega : 0 < a-q+1)))

lemma gain {p q a b : ℕ} (hp : 3 ≤ p) (hq : 2 ≤ q)
    (ha : p ≤ a) (ha' : q ≤ a) (hb : b < p) (hb' : 0 < b) :
    p^a*((q-1)*(p-1)) + q^b*((p-1)*(q-1)) <
    p^a*(a*(p-1)-1) + q^b*(b*(q-1)-1) := by
  have hlarge : a*(p-1)-1 = (q-1)*(p-1)+((a-q+1)*(p-1)-1) := by
    have d : 1 ≤ (a-q+1)*(p-1) := Nat.mul_pos (Nat.succ_pos _) (by omega)
    rw [show a*(p-1) = (q-1)*(p-1)+(a-q+1)*(p-1) by rw [← add_mul]; congr 1; omega,
      Nat.add_sub_assoc d]
  have hsmall : (p-1)*(q-1) = (b*(q-1)-1)+((p-1-b)*(q-1)+1) := by
    have d : 1 ≤ b*(q-1) := Nat.mul_pos hb' (by omega)
    have f : (p-1)*(q-1) = b*(q-1)+(p-1-b)*(q-1) := by rw [← add_mul]; congr 1; omega
    omega
  have z := advantage hp hq ha ha' hb
  rw [hlarge,hsmall]
  linarith only [z]

lemma two_changes {x y u v s t a b r w : ℕ}
    (hy : u+r*a=y) (hv : v+w*b=t)
    (h : b*w*y+a*r*t < b*x+a*s) :
    x*s+y*t < (x+a)*(s+b)+u*v := by
  rw [← hy,← hv] at h ⊢
  linarith only [h,Nat.zero_le (a*b),Nat.zero_le (r*a*w*b)]

lemma lift_weight {a b x y c d k : ℕ} (ha : x ≤ a)
    (h : k*x+y ≤ k*a+b) (hm : k*d ≤ c) :
    c*x+d*y ≤ c*a+d*b := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hm
  rw [hu]
  linarith only [Nat.mul_le_mul_left d h,Nat.mul_le_mul_left u ha]

lemma lift_strict {a b x y c d k : ℕ} (ha : x < a)
    (h : k*x+y ≤ k*a+b) (hm : k*d < c) :
    c*x+d*y < c*a+d*b := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hm.le
  have up : 0 < u := by omega
  rw [hu]
  linarith only [Nat.mul_le_mul_left d h,Nat.mul_lt_mul_of_pos_left ha up]

lemma chain (s : Finset ℕ) (a b x y : ℕ → ℕ) (k : ℕ)
    (h : ∀ i ∈ s, x i ≤ a i ∧ y i ≤ x i ∧ b i ≤ a i ∧ k*x i+y i ≤ k*a i+b i) :
    k * (∏ i ∈ s, x i) + (∏ i ∈ s, y i) ≤ k * (∏ i ∈ s, a i) + (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h' (j : ℕ) (hj : j ∈ s) := h j (mem_insert_of_mem hj)
    obtain ⟨l,m,_,n⟩ := h i (mem_insert_self _ _)
    have z := lift_weight (prod_le_prod (fun _ _ => Nat.zero_le _) (fun j hj => (h' j hj).1))
      (ih h') (Nat.mul_le_mul_left k m)
    have r := lift_weight l n (Nat.mul_le_mul_left k
      (prod_le_prod (fun _ _ => Nat.zero_le _) (fun j hj => (h' j hj).2.2.1)))
    rw [prod_insert hi,prod_insert hi,prod_insert hi,prod_insert hi]
    linarith only [z,r]

end EvenHeight245212

/- The first ratio can meet its lower bound only at a cut through the power of two. -/
namespace EvenHeight245212
open Finset

def realW (e : ℕ → ℕ) (t i : ℕ) := moment i (e i+1)*denom i (e i) t
def realG (e : ℕ → ℕ) (t i : ℕ) := geom i (e i+1)*denom i (e i) t
def nearW (e : ℕ → ℕ) (t i : ℕ) := numer i (e i) t*scale i (e i)
def nearG (e : ℕ → ℕ) (t i : ℕ) := numerG i (e i) t*scale i (e i)
def middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)

lemma dm_pos {p : ℕ} (hp : 2 ≤ p) (e t : ℕ) : 0 < denom p e t := by
  have : 0 < p-1 := by omega
  unfold denom
  split
  · exact Nat.succ_pos _
  split
  · positivity
  exact scale_pos hp _

lemma ratio_real {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    e * geom p (e+1) < moment p (e+1) := by
  obtain ⟨hb,ha⟩ := telescoping hp e
  have z : geom p (e+1) < p*p^e := by
    have := Nat.le_mul_of_pos_left (geom p (e+1)) (show 0 < p-1 by omega)
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := p-1)
  unfold scale at ha
  linarith only [ha,z,congrArg (fun u : ℕ => e*u) hb,Nat.zero_le e]

lemma ratio_near {p : ℕ} (hp : 2 ≤ p) (e t : ℕ) :
    0 < numerG p e t ∧ e * numerG p e t ≤ numer p e t ∧
    (e * numerG p e t = numer p e t → p=2 ∧ p<t ∧ t≤p^e) := by
  unfold numerG numer
  split
  · simp
  rename_i h
  split
  · rename_i h'
    have zp : 0 < p-1 := by omega
    refine ⟨by positivity,?_,?_⟩
    · rw [mul_left_comm]
      apply Nat.mul_le_mul_left
      rw [add_mul,one_mul]
      omega
    rw [mul_left_comm]
    intro eq
    have z := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) eq
    rw [add_mul,one_mul] at z
    exact ⟨by omega,lt_of_not_ge h,h'⟩
  have hb := (telescoping hp e).1
  have h : 1 < p * p^e :=
    lt_of_lt_of_le (by omega : 1 < p) (Nat.le_mul_of_pos_right _ (by positivity))
  exact ⟨Nat.pos_of_mul_pos_left (show 0 < (p-1)*geom p (e+1) by omega),
    (ratio_real hp _).le,fun z => absurd z (ratio_real hp _).ne⟩

lemma corrections {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (hm : middle e t i) :
    realW e t i = nearW e t i + (e i+1) ∧
    realG e t i + (i-1)*(e i+1) = nearG e t i := by
  obtain ⟨hw,hg⟩ := closed hi (e i)
  unfold realW nearW realG nearG
  simp only [denom,numer,numerG,scale,if_neg (not_le.mpr hm.1),if_pos hm.2]
  constructor
  · linarith only [congrArg (fun z : ℕ => z*(e i+1)) hw]
  · linarith only [congrArg (fun z : ℕ => z*(e i+1)) hg]

lemma mid_geometry {e : ℕ → ℕ} {t i : ℕ} (hm : middle e t i) :
    nearW e t i = (e i+1)*i^(e i+1)*((e i+1)*(i-1)-1) ∧
    nearG e t i = (e i+1)*i^(e i+1)*(i-1) := by
  simp only [nearW,nearG,numer,numerG,scale,if_neg (not_le.mpr hm.1),if_pos hm.2,pow_succ i]
  constructor <;> ring

lemma near_ratio {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) :
    0 < nearG e t i ∧ e i * nearG e t i ≤ nearW e t i ∧
    (e i * nearG e t i = nearW e t i → i=2 ∧ middle e t i) := by
  obtain ⟨hg,h,h'⟩ := ratio_near hi (e i) t
  unfold nearG nearW
  rw [← mul_assoc]
  exact ⟨Nat.mul_pos hg (scale_pos hi _),Nat.mul_le_mul_right _ h,
    fun z => h' (Nat.eq_of_mul_eq_mul_right (scale_pos hi _) z)⟩

lemma real_ratio {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (he : 0 < e i) :
    0 < realG e t i ∧ e i * realG e t i < realW e t i := by
  have he' := (coarse hi he).2.1
  unfold realG realW
  rw [← mul_assoc]
  exact ⟨Nat.mul_pos (lt_trans (by positivity) he') (dm_pos hi _ _),
    Nat.mul_lt_mul_of_pos_right (ratio_real hi _) (dm_pos hi _ _)⟩

lemma monoW {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (he : 0 < e i) :
    nearW e t i ≤ realW e t i :=
  (local_estimate hi he t).1.2.1

lemma near_le {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (he : 0 < e i) :
    nearG e t i ≤ nearW e t i :=
  le_trans (Nat.le_mul_of_pos_left _ he) (near_ratio hi).2.1

lemma real_le {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (he : 0 < e i) :
    realG e t i ≤ realW e t i :=
  le_trans (Nat.le_mul_of_pos_left _ he) (real_ratio hi he).2.le

lemma compensated {e : ℕ → ℕ} {t i k : ℕ} (hi : 2 ≤ i) (he : 0 < e i)
    (h : middle e t i → i-1 ≤ k) :
    k*nearW e t i+nearG e t i ≤ k*realW e t i+realG e t i := by
  by_cases hm : middle e t i
  · obtain ⟨hw,hg⟩ := corrections hi hm
    rw [hw,mul_add,← hg]
    have := Nat.mul_le_mul_right (e i+1) (h hm)
    omega
  obtain ⟨hx,hy⟩ := no_middle hi he hm
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) hy

lemma compensated_prod {s : Finset ℕ} {e : ℕ → ℕ} {t k : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (h : ∀ i ∈ s, middle e t i → i-1 ≤ k) :
    k*(∏ i ∈ s, nearW e t i)+(∏ i ∈ s, nearG e t i) ≤
    k*(∏ i ∈ s, realW e t i)+(∏ i ∈ s, realG e t i) := by
  apply chain
  intro i hi
  exact ⟨monoW (hp i hi) (he i hi),near_le (hp i hi) (he i hi),
    real_le (hp i hi) (he i hi),compensated (hp i hi) (he i hi) (h i hi)⟩

lemma prod_monoW {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) :
    (∏ i ∈ s, nearW e t i) ≤ ∏ i ∈ s, realW e t i :=
  prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => monoW (hp i hi) (he i hi)

lemma prod_strictW {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (h : ∃ i ∈ s, t ≤ i^(e i)) :
    (∏ i ∈ s, nearW e t i) < ∏ i ∈ s, realW e t i := by
  refine prod_lt_prod (fun i hi => lt_of_lt_of_le (near_ratio (hp i hi)).1
    (near_le (hp i hi) (he i hi))) (fun i hi => monoW (hp i hi) (he i hi)) ?_
  obtain ⟨i,hi,hpow⟩ := h
  refine ⟨i,hi,?_⟩
  rcases le_or_gt t i with ht|ht
  · exact (top_strict (hp i hi) (he i hi) ht).1
  rw [(corrections (hp i hi) (show middle e t i from ⟨ht,hpow⟩)).1]
  omega

lemma prod_dominates {s : Finset ℕ} {e : ℕ → ℕ} {t i : ℕ}
    (hp : ∀ j ∈ s, 2 ≤ j) (he : ∀ j ∈ s, 0 < e j) (hi : i ∈ s) :
    e i * (∏ j ∈ s, nearG e t j) ≤ (∏ j ∈ s, nearW e t j) ∧
    (e i * (∏ j ∈ s, nearG e t j) = (∏ j ∈ s, nearW e t j) → i=2 ∧ middle e t i) := by
  rw [← mul_prod_erase s (nearG e t) hi,← mul_prod_erase s (nearW e t) hi,← mul_assoc]
  have z : 0 < ∏ j ∈ s.erase i, nearG e t j :=
    prod_pos fun j hj => (near_ratio (hp j (mem_erase.mp hj).2)).1
  have big : (∏ j ∈ s.erase i, nearG e t j) ≤ ∏ j ∈ s.erase i, nearW e t j :=
    prod_le_prod (fun _ _ => Nat.zero_le _)
      fun j hj => near_le (hp j (mem_erase.mp hj).2) (he j (mem_erase.mp hj).2)
  obtain ⟨_,l,h⟩ := near_ratio (t := t) (e := e) (hp i hi)
  refine ⟨Nat.mul_le_mul l big,fun eq => h (le_antisymm l ?_)⟩
  apply Nat.le_of_mul_le_mul_right _ z
  exact (Nat.mul_le_mul_left _ big).trans eq.ge

end EvenHeight245212

/- An equality at a cutoff forces one distinguished odd prime. -/
namespace EvenHeight245212
open Finset

def exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
  (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
    2*(∏ i ∈ s, scale i (e i))

def saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
  (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
    2*(∏ i ∈ s, denom i (e i) t)

lemma balanced {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (eq : exactSum s e) (h : saturated s e t) :
    (∏ i ∈ s, nearW e t i)+(∏ i ∈ s, nearG e t i) =
    (∏ i ∈ s, realW e t i)+(∏ i ∈ s, realG e t i) := by
  unfold exactSum at eq
  unfold saturated at h
  simp only [nearW,nearG,realW,realG,prod_mul_distrib,← add_mul,eq,h]
  ring

lemma largest {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i)
    (he : ∀ i ∈ s, 0 < e i) (h : saturated s e t) (hm : ∃ i ∈ s, middle e t i) :
    ∃ p ∈ s, ∀ i ∈ s, middle e t i → i ≤ e p+1 := by
  classical
  have hn : (s.filter (middle e t)).Nonempty := by
    obtain ⟨i,hi,hu⟩ := hm
    exact ⟨i,mem_filter.mpr ⟨hi,hu⟩⟩
  obtain ⟨q,hq,hmax⟩ := (s.filter (middle e t)).exists_max_image (fun z => z) hn
  obtain ⟨hq',hqm⟩ := mem_filter.mp hq
  have pq := pr q hq'
  have qq := hp q hq'
  by_cases q2 : q=2
  · exact ⟨q,hq',fun i hi z =>
      le_trans (hmax i (mem_filter.mpr ⟨hi,z⟩)) (show q ≤ e q+1 by have := he q hq'; omega)⟩
  have qd : q ∣ 2*(∏ i ∈ s, denom i (e i) t) := by
    unfold saturated at h
    rw [← h]
    apply dvd_add
    · refine dvd_trans (b := numer q (e q) t) ?_ (dvd_prod_of_mem _ hq')
      simp only [numer,if_neg (not_le.mpr hqm.1),if_pos hqm.2]
      exact dvd_mul_right _ _
    · refine dvd_trans (b := numerG q (e q) t) ?_ (dvd_prod_of_mem _ hq')
      simp only [numerG,if_neg (not_le.mpr hqm.1),if_pos hqm.2]
      exact dvd_mul_right _ _
  have qd' := (pq.dvd_mul.mp qd).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨p,hp',hd⟩ := (pq.prime.dvd_finsetProd_iff _).mp qd'
  have qp : q ∣ e p+1 := by
    unfold denom at hd
    split at hd
    · exact hd
    rename_i np
    split at hd
    · rename_i hpow
      have j : p ≤ q := hmax p (mem_filter.mpr ⟨hp',lt_of_not_ge np,hpow⟩)
      have := hp p hp'
      apply (pq.dvd_mul.mp hd).resolve_right
      intro hx
      exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-1) (by omega : p-1 < q)
        (pq.dvd_of_dvd_pow hx)
    rename_i hpw
    apply (pq.dvd_mul.mp hd).resolve_right
    intro hx
    have ne := (Nat.prime_dvd_prime_iff_eq pq (pr p hp')).mp (pq.dvd_of_dvd_pow hx)
    exact hpw (ne ▸ hqm.2)
  exact ⟨p,hp',fun i hi hi' => le_trans (hmax i (mem_filter.mpr ⟨hi,hi'⟩))
    (Nat.le_of_dvd (Nat.succ_pos _) qp)⟩

lemma some_middle {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t) :
    ∃ i ∈ s, middle e t i := by
  by_contra hn
  have g : (∏ i ∈ s, nearG e t i) ≤ ∏ i ∈ s, realG e t i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi =>
      (no_middle (hp i hi) (he i hi) (fun z => hn ⟨i,hi,z⟩)).2
  exact (Nat.add_lt_add_of_lt_of_le (prod_strictW hp he ht) g).ne (balanced eq h)

lemma after_one {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (eq : exactSum s e) (h : saturated s e t) (pp : p ∈ s)
    (hm : ∀ i ∈ s, middle e t i → i ≤ e p+1) :
    realW e t p * (∏ i ∈ s.erase p, nearW e t i) +
      realG e t p * (∏ i ∈ s.erase p, nearG e t i) ≤
    nearW e t p * (∏ i ∈ s.erase p, nearW e t i) +
      nearG e t p * (∏ i ∈ s.erase p, nearG e t i) ∧
    ((∃ i ∈ s.erase p, t ≤ i^(e i)) →
      realW e t p * (∏ i ∈ s.erase p, nearW e t i) +
        realG e t p * (∏ i ∈ s.erase p, nearG e t i) <
      nearW e t p * (∏ i ∈ s.erase p, nearW e t i) +
        nearG e t p * (∏ i ∈ s.erase p, nearG e t i)) := by
  have hp' (i : ℕ) (hi : i ∈ s.erase p) := hp i (mem_erase.mp hi).2
  have he' (i : ℕ) (hi : i ∈ s.erase p) := he i (mem_erase.mp hi).2
  have rest := compensated_prod (t := t) (k := e p) hp' he'
    (fun i hi z => by have := hm i (mem_erase.mp hi).2 z; omega)
  have local' := (real_ratio (t := t) (hp p pp) (he p pp)).2
  have b := balanced eq h
  rw [← mul_prod_erase s (nearW e t) pp,← mul_prod_erase s (nearG e t) pp,
      ← mul_prod_erase s (realW e t) pp,← mul_prod_erase s (realG e t) pp] at b
  rw [b]
  exact ⟨lift_weight (prod_monoW hp' he') rest local'.le,
    fun z => lift_strict (prod_strictW hp' he' z) rest local'⟩

lemma driver_middle {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t) (pp : p ∈ s)
    (hm : ∀ i ∈ s, middle e t i → i ≤ e p+1) :
    middle e t p := by
  by_contra hn
  obtain ⟨i,hi,hmi⟩ := some_middle hp he ht eq h
  have ir : i ∈ s.erase p := mem_erase.mpr ⟨fun z => hn (z ▸ hmi),hi⟩
  have drop := (after_one hp he eq h pp hm).2 ⟨i,ir,hmi.2⟩
  obtain ⟨a,b⟩ := no_middle (hp p pp) (he p pp) hn
  exact drop.not_ge (Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_right _ b))

lemma negative {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (eq : exactSum s e) (h : saturated s e t) (pp : p ∈ s)
    (hm : ∀ i ∈ s, middle e t i → i ≤ e p+1) (mp : middle e t p) :
    (∏ i ∈ s.erase p, nearW e t i) ≤ (p-1) * (∏ i ∈ s.erase p, nearG e t i) ∧
    ((∏ i ∈ s.erase p, nearW e t i) = (p-1) * (∏ i ∈ s.erase p, nearG e t i) →
      ∀ i ∈ s.erase p, ¬ middle e t i) := by
  have fall := (after_one hp he eq h pp hm).1
  obtain ⟨hw,hg⟩ := corrections (hp p pp) mp
  rw [hw,← hg] at fall
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (e p))
    linarith only [fall]
  intro tie q hq mq
  have rise := (after_one hp he eq h pp hm).2 ⟨q,hq,mq.2⟩
  rw [hw,← hg,tie] at rise
  linarith only [rise]

lemma driver {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
    (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t) :
    ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ (∀ i ∈ s, middle e t i → i ≤ e p+1) ∧
      (∀ i ∈ s.erase p, e i+1 < p) ∧
      (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t) := by
  obtain ⟨p,pp,hm⟩ := largest hp pr he h (some_middle hp he ht eq h)
  have mp := driver_middle hp he ht eq h pp hm
  obtain ⟨neg,tie⟩ := negative hp he eq h pp hm mp
  have hp' (i : ℕ) (hi : i ∈ s.erase p) := hp i (mem_erase.mp hi).2
  have he' (i : ℕ) (hi : i ∈ s.erase p) := he i (mem_erase.mp hi).2
  have other (i : ℕ) (hi : i ∈ s.erase p) : e i+1 < p := by
    obtain ⟨le,exc⟩ := prod_dominates (t := t) hp' he' hi
    have d := Nat.le_of_mul_le_mul_right (le.trans neg)
      (prod_pos fun j hj => (near_ratio (hp' j hj)).1)
    have w : e i ≠ p-1 := by
      intro c
      rw [c] at le exc
      exact tie (le_antisymm neg le) i hi (exc (le_antisymm le neg)).2
    omega
  have p3 : 3 ≤ p := by
    obtain ⟨i,hi,hl⟩ := oddFactor
    by_cases h : i = p
    · exact h ▸ hl
    have := other i (mem_erase.mpr ⟨h,hi⟩)
    have := he i hi
    omega
  refine ⟨p,pp,p3,mp,hm,other,?_⟩
  · simp only [nearW,nearG,prod_mul_distrib,← mul_assoc] at neg
    exact Nat.le_of_mul_le_mul_right neg (prod_pos fun i hi => scale_pos (hp' i hi) _)

end EvenHeight245212

/- Single-factor gaps at an exact cutoff control the largest exponent. -/
namespace EvenHeight245212
open Finset

lemma lift_gain {a b x y c d : ℕ} (ha : x ≤ a)
    (h : x+y < a+b) (hm : d ≤ c) (hd : 0 < d) :
    c*x+d*y < c*a+d*b := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hm
  rw [hu]
  linarith only [Nat.mul_lt_mul_of_pos_left h hd,Nat.mul_le_mul_left u ha]

lemma pair_gain {e : ℕ → ℕ} {t p q : ℕ} (hp : 3 ≤ p) (hq : 2 ≤ q)
    (mp : middle e t p) (mq : middle e t q) (ha : p ≤ e p+1)
    (ha' : q ≤ e p+1) (hb : e q+1 < p) :
    nearW e t p * nearW e t q + nearG e t p * nearG e t q <
    realW e t p * realW e t q + realG e t p * realG e t q := by
  obtain ⟨lp,rp⟩ := corrections (by omega : 2 ≤ p) mp
  obtain ⟨lq,rq⟩ := corrections hq mq
  rw [lp,lq]
  apply two_changes rp rq
  obtain ⟨wp,gp⟩ := mid_geometry mp
  obtain ⟨wq,gq⟩ := mid_geometry mq
  rw [wp,gp,wq,gq]
  have z := gain hp hq ha ha' hb (Nat.succ_pos _)
  linarith only [Nat.mul_lt_mul_of_pos_left z
    (by positivity : 0 < (e p+1)*(e q+1))]

lemma pair_compare {s : Finset ℕ} {e : ℕ → ℕ} {t p q : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (pi : 2 ≤ p) (qi : 2 ≤ q) (ep : 0 < e p) (eq : 0 < e q)
    (hm : ∀ i ∈ s, middle e t i → i ≤ e p+1)
    (g : nearW e t p * nearW e t q + nearG e t p * nearG e t q <
      realW e t p * realW e t q + realG e t p * realG e t q) :
    nearW e t p * (nearW e t q * ∏ i ∈ s, nearW e t i) +
      nearG e t p * (nearG e t q * ∏ i ∈ s, nearG e t i) <
    realW e t p * (realW e t q * ∏ i ∈ s, realW e t i) +
      realG e t p * (realG e t q * ∏ i ∈ s, realG e t i) := by
  have rest := compensated_prod (t := t) (k := e p) hp he
    (fun i hi z => by have := hm i hi z; omega)
  have f : (∏ i ∈ s, nearG e t i) ≤ ∏ i ∈ s, nearW e t i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => near_le (hp i hi) (he i hi)
  have a := lift_gain (Nat.mul_le_mul (monoW pi ep) (monoW qi eq)) g f
    (prod_pos fun i hi => (near_ratio (hp i hi)).1)
  have b : e p*(realG e t p*realG e t q) ≤ realW e t p*realW e t q := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul (real_ratio pi ep).2.le (real_le qi eq)
  have c := lift_weight (prod_monoW hp he) rest b
  linarith only [a,c]

/-- An exact cut can cross just one prime power. Its exponent is strictly largest. -/
lemma unique_middle {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
    (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t) :
    ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ p ≤ e p+1 ∧
      (∀ i ∈ s.erase p, e i+1 < p ∧ ¬ middle e t i) ∧
      (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t) := by
  obtain ⟨p,pp,p3,mp,hm,hl,hr⟩ := driver hp pr he oddFactor ht eq h
  refine ⟨p,pp,p3,mp,hm p pp mp,?_,hr⟩
  intro q hq
  refine ⟨hl q hq,?_⟩
  intro mq
  have pq := (mem_erase.mp hq).2
  have rise := pair_gain p3 (hp q pq) mp mq (hm p pp mp) (hm q pq mq) (hl q hq)
  have incl (i : ℕ) (hi : i ∈ (s.erase p).erase q) := (mem_erase.mp (mem_erase.mp hi).2).2
  have z := pair_compare (fun i hi => hp i (incl i hi)) (fun i hi => he i (incl i hi))
    (hp p pp) (hp q pq) (he p pp) (he q pq) (fun i hi => hm i (incl i hi)) rise
  have b := balanced eq h
  rw [← mul_prod_erase s (nearW e t) pp,← mul_prod_erase s (nearG e t) pp,
      ← mul_prod_erase s (realW e t) pp,← mul_prod_erase s (realG e t) pp,
      ← mul_prod_erase _ (nearW e t) hq,← mul_prod_erase _ (nearG e t) hq,
      ← mul_prod_erase _ (realW e t) hq,← mul_prod_erase _ (realG e t) hq] at b
  exact z.ne b

lemma one_gap {A B X P D b s t : ℕ} (hp : 0 < P) (hd : 0 < D)
    (hl : b*A < B*P) (hu : B ≤ 2*b)
    (hq : t*(B*P) ≤ t*(b*A)+3*b*P) (hx : X*P ≤ A*D)
    (he : t*(A*D) ≤ t*(X*P)+s*(A*D)) :
    t ≤ (2*s+3)*b*D := by
  have sep : b*X < B*D := by
    apply Nat.lt_of_mul_lt_mul_right (a := P)
    linarith only [Nat.mul_le_mul_left b hx,Nat.mul_lt_mul_of_pos_right hl hd]
  have major : b*A ≤ 2*b*P := hl.le.trans (Nat.mul_le_mul_right P hu)
  have disc := Nat.mul_le_mul_left (t*P) (show b*X+1 ≤ B*D from sep)
  apply Nat.le_of_mul_le_mul_right _ hp
  linarith only [disc,Nat.mul_le_mul_right D hq,Nat.mul_le_mul_left b he,
    Nat.mul_le_mul_right (s*D) major]

lemma one_threshold {s : Finset ℕ} {e : ℕ → ℕ} {B b u : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (hl : b*(∏ i ∈ s, moment i (e i+1)) < B*(∏ i ∈ s, scale i (e i)))
    (hu : B ≤ 2*b)
    (hq : u*(B*(∏ i ∈ s, scale i (e i))) ≤
      u*(b*(∏ i ∈ s, moment i (e i+1))) + 3*b*(∏ i ∈ s, scale i (e i)))
    (t : ℕ) (ht : t ≤ u) :
    t ≤ (2*s.card+3)*b*(∏ i ∈ s, denom i (e i) t) := by
  obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le ht
  rw [rr] at hq
  have hx := prod_monoW (t := t) hp he
  simp only [nearW,realW,prod_mul_distrib] at hx
  have hz := two_errors s (realW e t) (nearW e t) (realW e t) t
    (fun i hi => (local_estimate (hp i hi) (he i hi) t).1)
  simp only [nearW,realW,prod_mul_distrib] at hz
  exact one_gap (prod_pos fun i hi => scale_pos (hp i hi) _)
    (prod_pos fun i hi => dm_pos (hp i hi) _ _) hl hu
    (by linarith only [hq,Nat.mul_le_mul_left r hl.le]) hx hz.1

lemma sorted_prefix {ι : Type*} (s : Finset ι) (v w : ι → ℕ) {k u : ℕ} (hk : 0 < k)
    (hp : ∀ i ∈ s, 0 < v i)
    (h : ∀ i ∈ s, v i < u → v i ≤ k * ∏ j ∈ s.filter (fun j => v j < v i), v j ^ w j) :
    k * (∏ i ∈ s.filter (fun i => v i < u), v i ^ w i) ≤ k ^ (∏ j ∈ s, (w j+1)) := by
  let r := s.filter (fun i => v i < u)
  have cut (i : ι) (hi : i ∈ r) :
      v i ≤ k * ∏ j ∈ r.filter (fun j => v j < v i), v j ^ w j := by
    obtain ⟨hi',lt⟩ := mem_filter.mp hi
    have same : r.filter (fun j => v j < v i) = s.filter (fun j => v j < v i) := by
      ext j
      simp only [r,mem_filter]
      exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.trans lt⟩,a.2⟩⟩
    rw [same]
    exact h i hi' lt
  have b := sorted_bound r v w k (fun i hi => hp i (mem_filter.mp hi).1) cut
  exact b.trans (Nat.pow_le_pow_right hk
    (prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _)
      (fun _ _ _ => Nat.succ_pos _)))

lemma up_to {s : Finset ℕ} {e : ℕ → ℕ} {k u : ℕ} (hk : 0 < k)
    (hp : ∀ i ∈ s, 2 ≤ i) (h : ∀ t < u, t ≤ k * ∏ i ∈ s, denom i (e i) t) :
    k * (∏ i ∈ s, denom i (e i) u) ≤
      (k * ∏ i ∈ s, (e i+1))^(6^s.card) ∧
    (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
      (k * ∏ i ∈ s, (e i+1))^(6^s.card) := by
  let r := s ×ˢ ({false,true} : Finset Bool)
  let v : ℕ × Bool → ℕ := fun i => if i.2 then i.1 ^ (e i.1) else i.1
  let w : ℕ × Bool → ℕ := fun i => if i.2 then 1 else 2
  let K := k * ∏ i ∈ s, (e i+1)
  have pos (i : ℕ × Bool) (hi : i ∈ r) : 0 < v i := by
    have := hp i.1 (mem_product.mp hi).1
    unfold v
    split <;> positivity
  have wide (t : ℕ) : k * (∏ i ∈ s, denom i (e i) t) ≤
      K * ∏ i ∈ r.filter (fun i => v i < t), v i ^ w i := by
    unfold K r
    rw [prod_filter,prod_product,mul_assoc,← prod_mul_distrib]
    apply Nat.mul_le_mul_left
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => by
      simpa [v,w] using upper_denom (hp j hj) (e j) t
  have cut (i : ℕ × Bool) (_ : i ∈ r) (le : v i < u) := (h _ le).trans (wide _)
  have pk : 0 < K := Nat.mul_pos hk (prod_pos fun _ _ => Nat.succ_pos _)
  have b := sorted_prefix r v w pk pos cut
  have right : (∏ j ∈ r, (w j+1)) = 6^s.card := by
    unfold r
    rw [prod_product]
    simp [w]
  rw [right] at b
  refine ⟨(wide u).trans b,le_trans ?_ ((Nat.le_mul_of_pos_left _ pk).trans b)⟩
  unfold r
  rw [prod_filter,prod_filter,prod_product]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro j hj
  have := hp j hj
  simp [v,w]
  split
  · split
    · exact Nat.le_mul_of_pos_left _ (by positivity)
    · exact le_rfl
  · split
    · exact Nat.one_le_pow _ _ (by omega)
    · exact le_rfl

lemma ordinary {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (eq : exactSum s e) (h : ¬ saturated s e t) :
    t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t) :=
  product_estimate s (fun i => moment i (e i+1)) (fun i => geom i (e i+1))
    (fun i => scale i (e i)) (fun i => numer i (e i) t) (fun i => numerG i (e i) t) _
    t (fun i hi => scale_pos (hp i hi) _) (fun i hi => local_estimate (hp i hi) (he i hi) _) eq h

lemma prefix_size {s : Finset ℕ} {e : ℕ → ℕ} {u : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) (hs : 0 < s.card)
    (eq : exactSum s e) (hr : ∀ t < u, ¬ saturated s e t) :
    (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
      (3*s.card * ∏ i ∈ s, (e i+1))^(6^s.card) :=
  (up_to (u := u) (k := 3*s.card) (by positivity) hp
    (fun t lt => ordinary hp he eq (hr t lt))).2

lemma saturated_gaps {p h X Y Z H : ℕ} (hp : 3 ≤ p) (hh : p ≤ h)
    (hH : 0 < H) (hl : X*H ≤ (p-1)*Y) (hu : Y ≤ Z)
    (hnd : ¬ p ∣ 2*(p-1)*Z)
    (hz : p*(h*(p-1)-1)*(X*H) + p*(p-1)*Y = 2*(h*(p-1)^2)*(Z*H)) :
    p*X < 2*(p-1)*Z ∧ h*(2*(p-1)*Z) ≤ h*(p*X)+p*Z ∧
    X < 2*Z ∧ p*(2*Z) ≤ p*X+3*Z := by
  have hr : 0 < p-1 := by omega
  have hh' : 0 < h := by omega
  have de := Nat.sub_add_cancel (show 1 ≤ h*(p-1) from Nat.mul_pos hh' hr)
  have f : h*(p-1)*H*(2*(p-1)*Z) + p*X*H =
      h*(p-1)*H*(p*X)+p*(p-1)*Y := by
    linarith only [hz,congrArg (fun z : ℕ => p*z*(X*H)) de]
  have low : p*X < 2*(p-1)*Z := by
    apply lt_of_le_of_ne
    · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < h*(p-1)*H)
      linarith only [f,Nat.mul_le_mul_left p hl]
    intro heq
    exact hnd (heq ▸ dvd_mul_right p X)
  have hi : h*(2*(p-1)*Z) ≤ h*(p*X)+p*Z := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (p-1)*H)
    have v := hu.trans (Nat.le_mul_of_pos_right Z hH)
    linarith only [f,Nat.mul_le_mul_left (p*(p-1)) v,Nat.zero_le (p*X*H)]
  have t : 2*(p-1)*Z ≤ p*X+Z := by
    apply Nat.le_of_mul_le_mul_left _ hh'
    linarith only [hi,Nat.mul_le_mul_right Z hh]
  have j := congrArg (fun z : ℕ => 2*z*Z) (Nat.sub_add_cancel (by omega : 1 ≤ p))
  refine ⟨low,hi,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := p)
    linarith only [j,low,Nat.zero_le Z]
  · linarith only [j,t]

lemma indivisible {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (hp : 3 ≤ p) (pp : Nat.Prime p)
    (pr : ∀ i ∈ s, Nat.Prime i) (hl : ∀ i ∈ s, i ≠ p ∧ e i+1 < p) :
    ¬ p ∣ 2*(p-1)*(∏ i ∈ s, scale i (e i)) := by
  intro hd
  rcases pp.dvd_mul.mp hd with d|d
  · rcases pp.dvd_mul.mp d with w|w
    · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p) w
    exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-1) (by omega : p-1 < p) w
  obtain ⟨i,hi,di⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
  obtain ⟨ne,lt⟩ := hl i hi
  rcases pp.dvd_mul.mp di with v|v
  · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) lt v
  exact ne ((Nat.prime_dvd_prime_iff_eq pp (pr i hi)).mp (pp.dvd_of_dvd_pow v)).symm

lemma splits {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (mp : middle e t p) (hr : ∀ i ∈ s.erase p, ¬ middle e t i) :
    let m := s.filter (fun i => i^(e i) < t)
    ∃ H, 0 < H ∧
      (∏ i ∈ s.erase p, numer i (e i) t) = (∏ i ∈ m, moment i (e i+1))*H ∧
      (∏ i ∈ s.erase p, numerG i (e i) t) = (∏ i ∈ m, geom i (e i+1)) ∧
      (∏ i ∈ s.erase p, denom i (e i) t) = (∏ i ∈ m, scale i (e i))*H := by
  let m := s.filter (fun i => i^(e i) < t)
  let l := (s.erase p).filter (fun i => ¬ i^(e i) < t)
  have f : (s.erase p).filter (fun i => i^(e i) < t) = m := by
    ext i
    simp only [m,mem_filter,mem_erase]
    refine ⟨fun z => ⟨z.1.2,z.2⟩,fun z => ⟨⟨?_,z.1⟩,z.2⟩⟩
    intro w
    subst i
    exact (not_lt.mpr mp.2) z.2
  have sm (i : ℕ) (hi : i ∈ m) : ¬ t ≤ i ∧ ¬ t ≤ i^(e i) := by
    obtain ⟨h,lt⟩ := mem_filter.mp hi
    have iz : i ≤ i^(e i) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < i by have := hp i h; omega)
        (show 1 ≤ e i from he i h)
    exact ⟨not_le.mpr (iz.trans_lt lt),not_le.mpr lt⟩
  have lg (i : ℕ) (hi : i ∈ l) : t ≤ i := by
    obtain ⟨h,ng⟩ := mem_filter.mp hi
    exact le_of_not_gt fun lt => hr i h ⟨lt,le_of_not_gt ng⟩
  have both (g : ℕ → ℕ) : (∏ i ∈ s.erase p, g i) = (∏ i ∈ m, g i)*(∏ i ∈ l, g i) := by
    rw [← f]
    exact (prod_filter_mul_prod_filter_not _ _ _).symm
  refine ⟨∏ i ∈ l, (e i+1),prod_pos fun _ _ => Nat.succ_pos _,?_,?_,?_⟩
  · rw [both]
    exact congrArg₂ (· * ·)
      (prod_congr rfl fun i hi => by simp [numer,(sm i hi).1,(sm i hi).2])
      (prod_congr rfl fun i hi => by simp [numer,lg i hi])
  · rw [both,prod_eq_one (s := l) (fun i hi => by simp [numerG,lg i hi]),mul_one]
    exact prod_congr rfl fun i hi => by simp [numerG,(sm i hi).1,(sm i hi).2]
  · rw [both]
    exact congrArg₂ (· * ·)
      (prod_congr rfl fun i hi => by simp [denom,(sm i hi).1,(sm i hi).2])
      (prod_congr rfl fun i hi => by simp [denom,lg i hi])

end EvenHeight245212

/- Uniform bounds on the exponents and the product. -/
namespace EvenHeight245212
open Finset

lemma log_product {n s G t : ℕ} (hn : 0 < n) (hs : 0 < s) (hg : 0 < G)
    (ht : t ≤ (Nat.log 2 n+1)^s) (hu : n ≤ (3*s*t)^G) :
    Nat.log 2 n+1 ≤ 2*(Nat.log 3 (3*(s*G*2))+1)*(s*G*2) := by
  apply log_cut (Nat.mul_pos (Nat.mul_pos hs hg) (by decide : 0 < 2))
  have sq : 3^(Nat.log 2 n) ≤ (2^(Nat.log 2 n))^2 := by
    rw [← pow_mul,mul_comm (Nat.log 2 n),pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  apply sq.trans
  rw [pow_mul _ (s*G) 2]
  apply Nat.pow_le_pow_left
  rw [pow_mul,mul_pow]
  exact (Nat.pow_log_le_self _ hn.ne').trans (hu.trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_pow (by decide : 3 ≠ 1) _) ht) _))

lemma tau_pos (m : Finset ℕ) (e : ℕ → ℕ) : 0 < ∏ i ∈ m, (e i+1) :=
  prod_pos fun _ _ => Nat.succ_pos _

lemma prod_power_pos {m : Finset ℕ} {e : ℕ → ℕ} (hp : ∀ i ∈ m, 2 ≤ i) :
    0 < ∏ i ∈ m, i^(e i) :=
  prod_pos fun i hi => by have := hp i hi; positivity

lemma partial_tau {m : Finset ℕ} {e : ℕ → ℕ} {s : ℕ}
    (hp : ∀ i ∈ m, 2 ≤ i) (hs : m.card ≤ s) :
    (∏ i ∈ m, (e i+1)) ≤ (Nat.log 2 (∏ i ∈ m, i^(e i))+1)^s := by
  refine le_trans ?_ (Nat.pow_le_pow_right (Nat.succ_pos _) hs)
  rw [← prod_const]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i hi
  apply Nat.add_le_add_right
  have z : i^(e i) ≤ (∏ j ∈ m, j^(e j)) :=
    Nat.le_of_dvd (prod_power_pos hp) (dvd_prod_of_mem _ hi)
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_le_pow_left (hp i hi) _).trans z)

lemma tau_of_max {m : Finset ℕ} {e : ℕ → ℕ} {T : ℕ}
    (h : ∀ i ∈ m, e i+1 ≤ T) : (∏ i ∈ m, (e i+1)) ≤ T^m.card := by
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) h

lemma eventually_exact {s : Finset ℕ} {e : ℕ → ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) (hs : 0 < s.card)
    (eq : exactSum s e) : ∃ t, saturated s e t := by
  obtain ⟨j,_,hj⟩ := s.exists_max_image (fun i => i^(e i)) (card_pos.mp hs)
  let t := j^(e j)+1
  have sm (i : ℕ) (hi : i ∈ s) : ¬ t ≤ i ∧ ¬ t ≤ i^(e i) := by
    have iz : i ≤ i^(e i) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < i by have := hp i hi; omega)
        (show 1 ≤ e i from he i hi)
    have lt : i^(e i) < t := Nat.lt_succ_of_le (hj i hi)
    exact ⟨not_le.mpr (iz.trans_lt lt),not_le.mpr lt⟩
  refine ⟨t,?_⟩
  have w : (∏ i ∈ s, numer i (e i) t) = ∏ i ∈ s, moment i (e i+1) :=
    prod_congr rfl fun i hi => by simp [numer,(sm i hi).1,(sm i hi).2]
  have g : (∏ i ∈ s, numerG i (e i) t) = ∏ i ∈ s, geom i (e i+1) :=
    prod_congr rfl fun i hi => by simp [numerG,(sm i hi).1,(sm i hi).2]
  have d : (∏ i ∈ s, denom i (e i) t) = ∏ i ∈ s, scale i (e i) :=
    prod_congr rfl fun i hi => by simp [denom,(sm i hi).1,(sm i hi).2]
  unfold saturated
  rw [w,g,d]
  exact eq

lemma all_cuts {s : Finset ℕ} {e : ℕ → ℕ} {T : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
    (hs : 0 < s.card) (oddFactor : ∃ i ∈ s, 3 ≤ i) (eq : exactSum s e) (hT : ∀ i ∈ s, e i+1 ≤ T) :
    (∏ i ∈ s, i^(e i)) ≤ ((3*s.card+T^T)*T^s.card)^(6^s.card) := by
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun i => i^(e i)) (card_pos.mp hs)
  let u := j^(e j)+1
  let k := 3*s.card+T^T
  have hk : 0 < k := by unfold k; positivity
  have h (t : ℕ) (lt : t < u) : t ≤ k * ∏ i ∈ s, denom i (e i) t := by
    by_cases sat : saturated s e t
    · have ht : ∃ i ∈ s, t ≤ i^(e i) := ⟨j,hj,Nat.le_of_lt_succ lt⟩
      obtain ⟨p,pp,_,mp,hl,_⟩ := unique_middle hp pr he oddFactor ht eq sat
      have l := hT p pp
      have b : t ≤ T^T := mp.2.trans ((Nat.pow_le_pow_left (hl.trans l) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
      exact (b.trans (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_right _
        (prod_pos fun i hi => dm_pos (hp i hi) _ _))
    exact (ordinary hp he eq sat).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have b := (up_to hk hp h).2
  have f : s.filter (fun i => i^(e i) < u) = s :=
    filter_true_of_mem fun i hi => Nat.lt_succ_of_le (hmax i hi)
  rw [f] at b
  exact b.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left k (tau_of_max hT)) _)

lemma jump_divides {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
    (pr : ∀ i ∈ s, Nat.Prime i) (h : saturated s e t)
    (pp : p ∈ s) (p3 : 3 ≤ p) (mp : middle e t p)
    (hl : ∀ i ∈ s.erase p, e i+1 < p ∧ ¬ middle e t i) : p ∣ e p+1 := by
  have pq := pr p pp
  have pd : p ∣ 2*(∏ i ∈ s, denom i (e i) t) := by
    unfold saturated at h
    rw [← h]
    apply dvd_add
    · refine dvd_trans (b := numer p (e p) t) ?_ (dvd_prod_of_mem _ pp)
      simp only [numer,if_neg (not_le.mpr mp.1),if_pos mp.2]
      exact dvd_mul_right _ _
    · refine dvd_trans (b := numerG p (e p) t) ?_ (dvd_prod_of_mem _ pp)
      simp only [numerG,if_neg (not_le.mpr mp.1),if_pos mp.2]
      exact dvd_mul_right _ _
  have pd' := (pq.dvd_mul.mp pd).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨i,hi,hd⟩ := (pq.prime.dvd_finsetProd_iff _).mp pd'
  by_cases z : i=p
  · subst i
    simp only [denom,if_neg (not_le.mpr mp.1),if_pos mp.2] at hd
    exact (pq.dvd_mul.mp hd).resolve_right (fun k =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-1) (by omega : p-1 < p) (pq.dvd_of_dvd_pow k))
  obtain ⟨l,m⟩ := hl i (mem_erase.mpr ⟨z,hi⟩)
  have no := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) l
  unfold denom at hd
  split at hd
  · exact False.elim (no hd)
  rename_i a
  split at hd
  · exact False.elim (m ⟨lt_of_not_ge a,by assumption⟩)
  exact False.elim (z ((Nat.prime_dvd_prime_iff_eq pq (pr i hi)).mp
    (pq.dvd_of_dvd_pow ((pq.dvd_mul.mp hd).resolve_left no))).symm)

/-- A single extra prime with exponent one accounts for the change
of the rational target. Its denominator is 2 up to p, and 2*p above p.
Thus the two stages use the same increasing sequence of denominators. -/
lemma mark_prime {m : Finset ℕ} {e : ℕ → ℕ} {p h k : ℕ}
    (hp : 2 ≤ p) (pn : p ∉ m) (hk : 0 < k) (hm : ∀ i ∈ m, 2 ≤ i)
    (lo : ∀ t ≤ p, t ≤ k * ∏ i ∈ m, denom i (e i) t)
    (hi : ∀ t ≤ h, t ≤ k * p * ∏ i ∈ m, denom i (e i) t) :
    h ≤ (2*k*∏ i ∈ m, (e i+1))^(6^(m.card+1)) := by
  let d := fun i => if i=p then 1 else e i
  have ds (i : ℕ) (u : i ∈ m) : d i = e i := if_neg (by rintro rfl; exact pn u)
  have dp : d p = 1 := if_pos rfl
  have all (i : ℕ) (u : i ∈ insert p m) : 2 ≤ i := by
    rcases mem_insert.mp u with rfl | z
    · exact hp
    · exact hm i z
  have cut (t : ℕ) (lt : t ≤ h) :
      t ≤ k * ∏ i ∈ insert p m, denom i (d i) t := by
    have same : (∏ i ∈ m, denom i (d i) t) = ∏ i ∈ m, denom i (e i) t :=
      prod_congr rfl fun i u => by rw [ds i u]
    rw [prod_insert pn,same,dp,← mul_assoc]
    by_cases v : t ≤ p
    · apply (lo t v).trans
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (dm_pos hp 1 t))
    apply (hi t lt).trans
    have w : p ≤ denom p 1 t := by
      simp only [denom,pow_one,if_neg v,scale]
      omega
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ w)
  have b := (up_to (u:=h) hk all (fun t l => cut t l.le)).1
  have same : (∏ i ∈ m, (d i+1)) = ∏ i ∈ m, (e i+1) :=
    prod_congr rfl fun i u => by rw [ds i u]
  rw [card_insert_of_notMem pn,prod_insert (f:=fun i => d i+1) pn,same,dp] at b
  apply (cut h le_rfl).trans
  simpa only [← mul_assoc, mul_comm k 2] using b

lemma coupled_levels {m : Finset ℕ} {e : ℕ → ℕ} {p h H : ℕ}
    (hp : 3 ≤ p) (pp : Nat.Prime p) (hh : p ≤ h) (hH : 0 < H)
    (hi : ∀ i ∈ m, 2 ≤ i) (pr : ∀ i ∈ m, Nat.Prime i) (he : ∀ i ∈ m, 0 < e i)
    (hl : ∀ i ∈ m, i ≠ p ∧ e i+1 < p)
    (hneg : (∏ i ∈ m, moment i (e i+1))*H ≤ (p-1)*(∏ i ∈ m, geom i (e i+1)))
    (hs : p*(h*(p-1)-1)*((∏ i ∈ m, moment i (e i+1))*H) +
      p*(p-1)*(∏ i ∈ m, geom i (e i+1)) =
      2*(h*(p-1)^2)*((∏ i ∈ m, scale i (e i))*H)) :
    let k := (2*m.card+3)*(∏ i ∈ m, (e i+1))
    h ≤ (2*k)^(6^(m.card+1)) := by
  have hg : (∏ i ∈ m, geom i (e i+1)) ≤ ∏ i ∈ m, scale i (e i) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i h' => (coarse (hi i h') (he i h')).2.2
  obtain ⟨hl1,hu1,hl2,hu2⟩ :=
    saturated_gaps hp hh hH hneg hg (indivisible hp pp pr hl) hs
  have pn : p ∉ m := fun a => (hl p a).1 rfl
  dsimp only
  rw [← mul_assoc]
  apply mark_prime (by omega) pn (by positivity) hi
  · have z := one_threshold (e:=e) (B:=2) (b:=1) (u:=p) hi he
      (by simpa only [one_mul] using hl2) (by decide)
      (by simpa only [one_mul,mul_one] using hu2)
    simpa only [mul_one] using z
  · exact one_threshold (u:=h) hi he hl1 (Nat.mul_le_mul_left 2 (Nat.sub_le p 1))
      (hu1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_left p (by decide : 0 < 3))) _))

/-- Away from the one intermediate prime the weighted factor is
at least 3/2 of the geometric one, and strictly more than two thirds
of the exponent length times that factor. -/
lemma separated_ratio {q v t : ℕ} (hq : 2 ≤ q) (hv : 0 < v) (notmid : ¬ (q < t ∧ t ≤ q^v)) :
    0 < numerG q v t ∧ 3*numerG q v t ≤ 2*numer q v t ∧
    2*((v+1)*numerG q v t) < 3*numer q v t := by
  obtain ⟨pos,lo,cut⟩ := ratio_near hq v t
  refine ⟨pos,?_⟩
  have gap := lt_of_le_of_ne lo (fun h => notmid (cut h).2)
  by_cases z : v=1
  · subst v
    unfold numerG numer
    by_cases b : t ≤ q
    · simp [b]
    simp only [if_neg b,geom,moment,sum_range_succ,range_zero,
      sum_empty,pow_zero,pow_one,zero_add,mul_one]
    omega
  have le := Nat.mul_le_mul_right (numerG q v t) (show 2 ≤ v by omega)
  rw [add_mul,one_mul]
  omega

lemma product_room {m : Finset ℕ} {W G : ℕ → ℕ} {p : ℕ} {e : ℕ → ℕ}
    (hm : 2 ≤ m.card)
    (rr : ∀ i ∈ m, 0 < G i ∧ 3*G i ≤ 2*W i ∧ 2*((e i+1)*G i)<3*W i)
    (lim : (∏ i ∈ m, W i) ≤ (p-1)*(∏ i ∈ m, G i)) :
    ∀ i ∈ m, e i+3 ≤ p := by
  intro i hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (m.erase i).card by
    rw [card_erase_of_mem hi]; omega)
  have hj' := (mem_erase.mp hj).2
  obtain ⟨gi,_,wi⟩ := rr i hi
  obtain ⟨gj,wj,_⟩ := rr j hj'
  have pair : (e i+1)*(G i*G j) < W i*W j := by
    linarith only [Nat.mul_lt_mul_of_pos_right wi gj,Nat.mul_le_mul_left (W i) wj]
  have sub : (m.erase i).erase j ⊆ m := (erase_subset _ _).trans (erase_subset _ _)
  have pos : 0 < ∏ x ∈ (m.erase i).erase j, G x :=
    prod_pos fun x hx => (rr x (sub hx)).1
  have cmp : (∏ x ∈ (m.erase i).erase j, G x) ≤ ∏ x ∈ (m.erase i).erase j, W x :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun x hx => by
      have := (rr x (sub hx)).2.1
      omega
  have g : (e i+1)*(∏ x ∈ m, G x) < ∏ x ∈ m, W x := by
    rw [← mul_prod_erase m G hi,← mul_prod_erase m W hi,← mul_prod_erase _ G hj,
      ← mul_prod_erase _ W hj,← mul_assoc,← mul_assoc (W i),← mul_assoc]
    simpa only [mul_assoc] using
      (Nat.mul_lt_mul_of_pos_right pair pos).trans_le (Nat.mul_le_mul_left _ cmp)
  have gt := lt_of_mul_lt_mul_right (g.trans_le lim) (Nat.zero_le _)
  omega

lemma exceptional_prime {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
    (hs : 3 ≤ s.card) (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t) :
    let m := s.filter (fun i => i^(e i) < t)
    let k := 6*s.card*(∏ i ∈ m, (e i+1))
    ∃ p ∈ s, 3 ≤ p ∧ p ∣ e p+1 ∧ (∀ i ∈ s.erase p, e i+3 ≤ p) ∧
      (∀ i ∈ s, e i+1 ≤ k^(6^s.card)) := by
  let m := s.filter (fun i => i^(e i) < t)
  obtain ⟨p,pp,p3,mp,hl,hr,hn⟩ := unique_middle hp pr he oddFactor ht eq h
  have div := jump_divides pr h pp p3 mp hr
  have room := product_room (e:=e) (m:=s.erase p) (p:=p)
    (by rw [card_erase_of_mem pp]; omega)
    (W:=fun i => numer i (e i) t) (G:=fun i => numerG i (e i) t)
    (fun i hi => separated_ratio (hp i (mem_of_mem_erase hi)) (he i (mem_of_mem_erase hi))
      (hr i hi).2) hn
  have sm (i : ℕ) (hi : i ∈ m) : i ∈ s.erase p := by
    obtain ⟨hi',lt⟩ := mem_filter.mp hi
    refine mem_erase.mpr ⟨?_,hi'⟩
    intro w
    subst i
    exact (not_lt.mpr mp.2) lt
  have sub (i : ℕ) (hi : i ∈ m) := (mem_filter.mp hi).1
  have highest (i : ℕ) (hi : i ∈ s) : e i+1 ≤ e p+1 := by
    by_cases w : i = p
    · exact w ▸ le_rfl
    exact (hr i (mem_erase.mpr ⟨w,hi⟩)).1.le.trans hl
  obtain ⟨H,hH,x,y,d⟩ := splits hp he mp (fun i hi => (hr i hi).2)
  rw [x,y] at hn
  unfold saturated at h
  rw [← mul_prod_erase s _ pp,← mul_prod_erase s (fun i => numerG i (e i) t) pp,
    ← mul_prod_erase s (fun i => denom i (e i) t) pp,x,y,d] at h
  simp only [numer,numerG,denom,if_neg (not_le.mpr mp.1),if_pos mp.2] at h
  rw [← mul_assoc 2] at h
  have bd := coupled_levels (m := m) (e := e) p3 (pr p pp) hl hH
    (fun i hi => hp i (sub i hi)) (fun i hi => pr i (sub i hi))
    (fun i hi => he i (sub i hi)) (fun i hi => ⟨(mem_erase.mp (sm i hi)).1,(hr i (sm i hi)).1⟩)
    hn h
  have lt : m.card < s.card :=
    card_lt_card ⟨filter_subset _ _,fun f => not_lt_of_ge mp.2 (mem_filter.mp (f pp)).2⟩
  refine ⟨p,pp,p3,div,room,?_⟩
  intro i hi
  refine (highest i hi).trans (bd.trans ?_)
  dsimp only [m]
  rw [← mul_assoc]
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    (show 2*(2*m.card+3) ≤ 6*s.card by omega)) _)
  exact Nat.pow_le_pow_right (Nat.mul_pos (by omega) (prod_pos fun _ _ => Nat.succ_pos _))
    (Nat.pow_le_pow_right (by decide : 0 < 6) lt)

/-- A square suffices in place of the logarithmic cutoff. -/
lemma log_square {n s G d : ℕ} (hn : 0 < n) (hs : 3 ≤ s) (hg : 0 < G)
    (ht : d ≤ (Nat.log 2 n+1)^s) (hu : n ≤ (3*s*d)^G) :
    Nat.log 2 n+1 ≤ 4*(s*G)^2 := by
  have bound := log_product hn (by omega : 0 < s) hg ht hu
  have aux (x : ℕ) (hx : 3 ≤ x) : 6*x < 3^x := by
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ x hx ih => rw [pow_succ]; omega
  have large := (Nat.le_mul_of_pos_right s hg)
  have cut : Nat.log 3 (3*(s*G*2))+1 ≤ s*G := by
    apply Nat.log_lt_of_lt_pow (by positivity)
    rw [show 3*(s*G*2)=6*(s*G) by ring]
    exact aux _ (by omega)
  refine bound.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 cut)).trans ?_)
  exact le_of_eq (by ring)

/-- If there was no exceptional prime before the last prime power,
all of n lies in the small box. -/
lemma small_case {n s N d a : ℕ} (hn : 0 < n) (hs : 3 ≤ s) (hN : 0 < N)
    (ha : s*N ≤ a)
    (ht : d ≤ (Nat.log 2 n+1)^s) (hu : n ≤ (3*s*d)^N) :
    n ≤ ((4*a^2)^a)^2 := by
  let h := 4*a^2
  have sa : s ≤ a := (Nat.le_mul_of_pos_right _ hN).trans ha
  have pa : 0 < a := by omega
  have pa2 : a ≤ a^2 := Nat.le_self_pow (by decide) _
  have low : 3*s ≤ h := by unfold h; omega
  have hh : 0 < h := by omega
  have log : Nat.log 2 n+1 ≤ h :=
    (log_square hn hs hN ht hu).trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left ha 2))
  have base : 3*s*d ≤ h^(s+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul low (ht.trans (Nat.pow_le_pow_left log s))
  have lim : (s+1)*N ≤ a*2 := by rw [add_mul,one_mul]; have := Nat.le_mul_of_pos_left N (by omega : 0 < s); omega
  apply hu.trans
  rw [← pow_mul]
  have z := Nat.pow_le_pow_left base N
  rw [← pow_mul] at z
  exact z.trans (Nat.pow_le_pow_right hh lim)

/-- Multiplying the exponent N by a linear factor still leaves room
inside the constant in J. -/
lemma exceptional_case {n s N d A : ℕ} (hn : 0 < n) (hs : 3 ≤ s) (hN : 0 < N)
    (ha : 6*(s*N) ≤ A)
    (ht : d ≤ (Nat.log 2 n+1)^s)
    (hu : n ≤ (3*s*d)^((1+2*N*s)*N)) :
    (6*s*d)^N ≤ (4*A^6)^A := by
  let G := (1+2*N*s)*N
  have hg : 0 < G := by unfold G; positivity
  have log := log_square hn hs hg ht hu
  have pos : 0 < s*N := by positivity
  have pA : 0 < A := by omega
  have sn : s ≤ s*N := Nat.le_mul_of_pos_right _ hN
  have nn : N ≤ s*N := Nat.le_mul_of_pos_left N (by omega : 0 < s)
  have g : 2*(s*G) ≤ A^2 := by
    apply le_trans _ (Nat.pow_le_pow_left ha 2)
    have z := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (s*N)
    unfold G
    linarith only [z, Nat.zero_le ((s*N)^2)]
  have l : Nat.log 2 n+1 ≤ A^6 := by
    apply log.trans
    rw [show 4*(s*G)^2 = (2*(s*G))^2 by ring]
    apply (Nat.pow_le_pow_left g 2).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have a6 : A ≤ A^6 := Nat.le_self_pow (by decide) _
  have base : 6*s*d ≤ (A^6)^(s+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) (ht.trans (Nat.pow_le_pow_left l s))
  have lim : (s+1)*N ≤ A := by rw [add_mul,one_mul]; omega
  apply (Nat.pow_le_pow_left base N).trans
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by positivity : 0 < A^6) lim).trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _)

def heightConstant (r : ℕ) := (6*r+9)*6^r

lemma constant_bounds (r : ℕ) :
    (r+1)*6^(r+1) ≤ heightConstant r ∧ 6*((r+1)*6^(r+1)) ≤ heightConstant (r+2) := by
  constructor
  · unfold heightConstant
    rw [pow_succ,show (r+1)*(6^r*6) = (6*r+6)*6^r by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  · unfold heightConstant
    rw [pow_succ 6 (r+1)]
    linarith only [Nat.zero_le (r*6^(r+1)),Nat.zero_le (6^(r+1))]

lemma full_box {r J : ℕ} (hr : 2 ≤ r)
    (j : 4*(heightConstant r)^2 ≤ J) :
    ((3*(r+1)+J^J)*J^(r+1))^(6^(r+1)) ≤
      2^J * (8*(J*2^J)*4^r*J^r)^((J+3)^r) := by
  let s := r+1
  let N := 6^(r+1)
  have sn : s*N ≤ heightConstant r := (constant_bounds r).1
  have hn : 0 < N := by unfold N; positivity
  have hs : 3 ≤ s := by unfold s; omega
  have ls := Nat.le_mul_of_pos_right s hn
  have ln := Nat.le_mul_of_pos_left N (by omega : 0 < s)
  have a2 := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (heightConstant r)
  have hj : 0 < J := by omega
  have base : (3*s+J^J)*J^s ≤ J^(2*J) := by
    have low : 3*s ≤ J^J := (show 3*s ≤ J by omega).trans (Nat.le_self_pow hj.ne' _)
    have small : 3*s + J^J ≤ J^(J+1) := by
      rw [pow_succ]
      exact (show 3*s+J^J ≤ J^J*2 by omega).trans
        (Nat.mul_le_mul_left _ (by omega))
    apply (Nat.mul_le_mul_right _ small).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right hj (by omega)
  have ex : 2*J*N ≤ (J+3)^r := by
    calc
      _ = J*(2*N) := by ring
      _ ≤ J*J := Nat.mul_le_mul_left J (by omega)
      _ = J^2 := by rw [pow_two]
      _ ≤ (J+3)^2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (J+3)^r := Nat.pow_le_pow_right (by omega) hr
  have lower : J ≤ 8*(J*2^J)*4^r*J^r := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide))
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have l := Nat.pow_le_pow_left base N
  rw [← pow_mul] at l
  exact (l.trans ((Nat.pow_le_pow_right hj ex).trans
    (Nat.pow_le_pow_left lower _))).trans (Nat.le_mul_of_pos_left _ (by positivity))

lemma prefix_drop {s : Finset ℕ} {e : ℕ → ℕ} {m : Finset ℕ}
    (hs : 3 ≤ s.card) (sm : m ⊆ s)
    (hp : ∀ i ∈ s, 2 ≤ i)
    (hpre : (∏ i ∈ m, i^(e i)) ≤
      (3*s.card*(∏ i ∈ s, (e i+1)))^(6^s.card))
    (lim : ∀ i ∈ s, e i+1 ≤ (6*s.card*(∏ j ∈ m, (e j+1)))^(6^s.card))
    {A : ℕ} (hA : 6*(s.card*6^s.card) ≤ A) :
    ∀ i ∈ s, e i+1 ≤ (4*A^6)^A := by
  let d := ∏ j ∈ m, (e j+1)
  let N := 6^s.card
  let K := 3*s.card*d
  have hd : 0 < d := tau_pos _ _
  have kp : 3*s.card ≤ K := Nat.le_mul_of_pos_right _ hd
  have sq : 6*s.card*d ≤ K^2 := by
    calc
      _ = 2*K := by unfold K; ring
      _ ≤ K*K := Nat.mul_le_mul_right K (by omega)
      _ = _ := by rw [pow_two]
  have tau : (∏ i ∈ s, (e i+1)) ≤ K^(2*N*s.card) := by
    rw [pow_mul,pow_mul]
    exact tau_of_max (fun i hi => (lim i hi).trans (Nat.pow_le_pow_left sq N))
  have small : (∏ i ∈ m, i^(e i)) ≤ K^((1+2*N*s.card)*N) := by
    apply hpre.trans
    rw [pow_mul,pow_add,pow_one]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul kp tau) N
  have p := fun i hi => hp i (sm hi)
  have bd := exceptional_case (prod_power_pos p) hs (by positivity) hA
    (partial_tau p (card_le_card sm)) small
  exact fun i hi => (lim i hi).trans bd

/-- At the first exact cutoff either all factors have already been
read or the unique intermediate prime divides its exponent length. -/
theorem rank_alternative {s : Finset ℕ} {e : ℕ → ℕ} {r : ℕ}
    (hr : 2 ≤ r) (cs : s.card = r+1)
    (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
    (oddFactor : ∃ i ∈ s, 3 ≤ i) (eq : exactSum s e) :
    let a := heightConstant
    let h := 4*a r^2
    let J := max h ((4*a (r+2)^6)^a (r+2))
    let L := 2^J * (8*(J*2^J)*4^r*J^r)^((J+3)^r)
    (∏ i ∈ s, i^(e i)) ≤ (h^a r)^2 ∨
    ((∏ i ∈ s, i^(e i)) ≤ L ∧ (∀ i ∈ s, e i+1 ≤ J) ∧
      ∃ p ∈ s, 3 ≤ p ∧ p ∣ e p+1 ∧ ∀ i ∈ s.erase p, e i+3 ≤ p) := by
  classical
  intro a h J L
  have hs : 3 ≤ s.card := by omega
  have hs' : 0 < s.card := by omega
  have ev := eventually_exact hp he hs' eq
  let t := Nat.find ev
  have ht : saturated s e t := Nat.find_spec ev
  have pre := prefix_size (u:=t) hp he hs' eq (fun _ lt => Nat.find_min ev lt)
  have b := constant_bounds r
  rw [← cs] at b
  by_cases z : ∃ i ∈ s, t ≤ i^(e i)
  · obtain ⟨p,pp,p3,pd,space,lim⟩ := exceptional_prime hp pr he hs oddFactor z eq ht
    have low := prefix_drop hs (filter_subset _ _) hp pre lim b.2
    have hJ : ∀ i ∈ s, e i+1 ≤ J := fun i hi => (low i hi).trans (le_max_right _ _)
    refine Or.inr ⟨?_,hJ,p,pp,p3,pd,space⟩
    have bound := all_cuts hp pr he hs' oddFactor eq hJ
    rw [cs] at bound
    exact bound.trans (full_box hr (le_max_left _ _))
  have full : s.filter (fun i => i^(e i) < t) = s :=
    filter_true_of_mem fun i hi => lt_of_not_ge (fun u => z ⟨i,hi,u⟩)
  rw [full] at pre
  exact Or.inl (small_case (prod_power_pos hp) hs (by positivity) b.1 (partial_tau hp le_rfl) pre)

lemma insert_dyadic {t P X Y : ℕ} (ht : 2 ≤ t)
    (eq : (t*2^t)*P+(2^t-1)*X=(t*2^t)*X+(2^t-1)*Y) :
    moment 2 (t-1+1)*X + geom 2 (t-1+1)*Y = 2*(scale 2 (t-1)*P) := by
  obtain ⟨g,w⟩ := telescoping (p:=2) (by decide) (t-1)
  have st : t-1+1=t := Nat.sub_add_cancel (by omega)
  have pw : 2*2^(t-1)=2^t := (pow_succ' (2:ℕ) (t-1)).symm.trans (by rw [st])
  norm_num only [Nat.reduceSub,one_mul] at g w
  have gg : geom 2 (t-1+1)=2^t-1 := by omega
  have sc : 2*scale 2 (t-1) = t*2^t := by
    unfold scale
    rw [st,mul_left_comm,pw]
  rw [← gg,← sc,← w] at eq
  linarith only [eq,congrArg (· * P) w]

end EvenHeight245212

open Finset EvenHeight245212

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H2_R3_H3_R1_H3_R1.H1 := by
  intro S e hr hp he M P X Y r a h J L t ht eq
  have no : 2 ∉ S := fun u => (by have := (hp ⟨2,u⟩).2; change 3 ≤ 2 at this; omega)
  let d : ℕ → ℕ := fun i => if hi : i ∈ S then e ⟨i,hi⟩ else t-1
  let s := insert 2 S
  have two : 2 ∈ s := mem_insert_self _ _
  have sub : S ⊆ s := subset_insert _ _
  have z : d 2 = t-1 := dif_neg no
  have ds (i : S) : d i.val = e i := dif_pos i.property
  have lift (F : ℕ → ℕ → ℕ) :
      (∏ i ∈ s, F i (d i)) = F 2 (t-1)*(∏ i ∈ S.attach, F i.val (e i)) := by
    unfold s
    rw [prod_insert no,z,← prod_attach S (fun i => F i (d i))]
    exact congrArg (F 2 (t-1) * ·) (prod_congr rfl fun i _ => by rw [ds i])
  have good (i : ℕ) (hi : i ∈ s) : i.Prime ∧ 0 < d i := by
    rcases mem_insert.mp hi with rfl | u
    · exact ⟨Nat.prime_two,by rw [z]; omega⟩
    · exact ⟨(hp ⟨i,u⟩).1,(ds ⟨i,u⟩).symm ▸ (he ⟨i,u⟩)⟩
  have af : ∃ i ∈ s, 3 ≤ i := by
    obtain ⟨i,u⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨i,sub u,(hp ⟨i,u⟩).2⟩
  have ex : exactSum s d := by
    unfold exactSum
    rw [lift (fun i j => moment i (j+1)),lift (fun i j => geom i (j+1)),lift scale]
    have x : (∏ i ∈ S.attach, scale i.val (e i)) = P := by
      unfold scale P M
      rw [prod_mul_distrib]
    rw [x]
    exact insert_dyadic ht eq
  have c : s.card = S.card+1 := card_insert_of_notMem no
  have alt := rank_alternative (e:=d) hr c (fun i hi => (good i hi).1.two_le)
    (fun i hi => (good i hi).1) (fun i hi => (good i hi).2) af ex
  have prod : (∏ i ∈ s, i^(d i)) = 2^(t-1)*M := lift (fun i j => i^j)
  dsimp only at alt
  rw [prod] at alt
  rcases alt with small | ⟨big,lim,p,pp,p3,pd,space⟩
  · exact Or.inl small
  have np : 2 ≠ p := by omega
  have l := lim 2 two
  have gap := space 2 (mem_erase.mpr ⟨np,two⟩)
  have zz : d 2+1=t := by rw [z]; omega
  rw [zz] at l
  have ps : p ∈ S := (mem_insert.mp pp).resolve_left np.symm
  refine Or.inr ⟨big,l,?_,⟨p,ps⟩,show t < p by omega,?_,?_⟩
  · intro i
    rw [← ds i]
    exact lim i.val (sub i.property)
  · rw [← ds ⟨p,ps⟩]
    exact pd
  · intro j ne
    rw [← ds j]
    exact space j.val (mem_erase.mpr ⟨fun h => ne (Subtype.ext h),sub j.property⟩)
