import OMAReductions.R_OeisA245212_conjecture_R1_H2_R3_H3_R1_H2_R1

-- Step OeisA245212.conjecture.R1.H2.R3.H3.R1.H2.R1.H1: hypothesis H1 of reduction OeisA245212.conjecture.R1.H2.R3.H3.R1.H2.R1
-- Credit: @a458312

/-! A245212 with one dyadic and three odd prime powers.

The divisor product identity, threshold method and carry lemma also occur
in our companion work #401677, #402298 and #402862. Here a pair of
integer residuals allows the exceptional threshold to be excluded completely.
The remaining bound does not use any a priori cutoff on the argument. -/

namespace EvenFour245212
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

/- The first ratio can meet its lower bound only at a cut through the power of two. -/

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

/- An equality at a cutoff forces one distinguished odd prime. -/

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

/- Single-factor gaps at an exact cutoff control the largest exponent. -/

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

lemma ordinary {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (eq : exactSum s e) (h : ¬ saturated s e t) :
    t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t) :=
  product_estimate s (fun i => moment i (e i+1)) (fun i => geom i (e i+1))
    (fun i => scale i (e i)) (fun i => numer i (e i) t) (fun i => numerG i (e i) t) _
    t (fun i hi => scale_pos (hp i hi) _) (fun i hi => local_estimate (hp i hi) (he i hi) _) eq h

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

def cost (m : Finset ℕ) := ∏ i ∈ m, if i=2 then (2:ℕ) else 6

lemma single_cost (m : Finset ℕ) (hm : 2 ∈ m) :
    cost m = 2*6^(m.card-1) := by
  unfold cost
  rw [← mul_prod_erase m _ hm,if_pos rfl]
  have low : (∏ i ∈ m.erase 2, if i=2 then (2:ℕ) else 6) =
      ∏ _i ∈ m.erase 2, (6:ℕ) :=
    prod_congr rfl fun i hi => if_neg (mem_erase.mp hi).1
  rw [low, prod_const,card_erase_of_mem hm]

lemma one_digit {q : ℕ} (hq : 2 ≤ q) (e t : ℕ) :
    denom q e t ≤ (e+1)*((if q < t then q^(if q=2 then 0 else 2) else 1)*
      (if q^e < t then q^e else 1)) := by
  by_cases z : q=2
  · subst q
    have pos := Nat.two_pow_pos e
    unfold denom scale
    split_ifs <;> (first | omega | simp <;> omega)
  simpa only [if_neg z] using upper_denom hq e t

lemma cost_up_to {s : Finset ℕ} {e : ℕ → ℕ} {k u : ℕ} (hk : 0 < k)
    (hp : ∀ i ∈ s, 2 ≤ i) (h : ∀ t < u, t ≤ k * ∏ i ∈ s, denom i (e i) t) :
    k * (∏ i ∈ s, denom i (e i) u) ≤
      (k * ∏ i ∈ s, (e i+1))^(cost s) ∧
    (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
      (k * ∏ i ∈ s, (e i+1))^(cost s) := by
  let r := s ×ˢ ({false,true} : Finset Bool)
  let v : ℕ × Bool → ℕ := fun i => if i.2 then i.1 ^ (e i.1) else i.1
  let w : ℕ × Bool → ℕ := fun i => if i.2 then 1 else if i.1=2 then 0 else 2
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
      simpa [v,w] using one_digit (hp j hj) (e j) t
  have cut (i : ℕ × Bool) (_ : i ∈ r) (le : v i < u) := (h _ le).trans (wide _)
  have pk : 0 < K := Nat.mul_pos hk (prod_pos fun _ _ => Nat.succ_pos _)
  have b := sorted_prefix r v w pk pos cut
  have right : (∏ j ∈ r, (w j+1)) = cost s := by
    unfold r
    rw [prod_product]
    apply prod_congr rfl
    intro j hj
    by_cases h : j=2 <;> simp [w,h]
  rw [right] at b
  refine ⟨(wide u).trans b,le_trans ?_ ((Nat.le_mul_of_pos_left _ pk).trans b)⟩
  unfold r
  rw [prod_filter,prod_filter,prod_product]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro j hj
  have := hp j hj
  have h : 0 < j := by omega
  have pos : 0 < (if j<u then j^(if j=2 then 0 else 2) else 1) := by
    split <;> positivity
  simpa [v,w] using Nat.le_mul_of_pos_left (if j^(e j) < u then j^(e j) else 1) pos

lemma cost_prefix_size {s : Finset ℕ} {e : ℕ → ℕ} {u : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) (hs : 0 < s.card)
    (eq : exactSum s e) (hr : ∀ t < u, ¬ saturated s e t) :
    (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
      (3*s.card * ∏ i ∈ s, (e i+1))^(cost s) :=
  (cost_up_to (u := u) (k := 3*s.card) (by positivity) hp
    (fun t lt => ordinary hp he eq (hr t lt))).2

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

lemma last_gap {p h Q A B d x y X Y Z : ℕ} (hq : 0 < Q)
    (a : (p-1)^2*A=x*Q+1) (b : (p-1)^2*B+(p-1)=y*Q)
    (c : (p-1)*A+B=p*(h*Q)) (hd : d=h*(p-1)^2)
    (eq : A*X+B*Y=2*(h*Q*Z)) (cut : x*X+y*Y=2*(d*Z)) (hh : 0 < h) :
    p ∣ 2*(p-1)*Z := by
  rw [hd] at cut
  have tie : X=(p-1)*Y := by
    linarith only [congrArg (fun z : ℕ => z*X) a,congrArg (fun z : ℕ => z*Y) b,
      congrArg (fun z : ℕ => (p-1)^2*z) eq,congrArg (fun z : ℕ => z*Q) cut]
  have z : 2*(p-1)*Z=p*X := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hh hq)
    linarith only [congrArg (fun z : ℕ => z*X) c,congrArg (fun z : ℕ => B*z) tie,
      congrArg (fun z : ℕ => (p-1)*z) eq]
  exact ⟨X,z⟩

lemma past_support {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
    (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i))
    (eq : exactSum s e) (past : ∀ i ∈ s, i < t) :
    ¬ saturated s e t := by
  intro h
  obtain ⟨p,pp,p3,mp,_,rest,_⟩ := unique_middle hp pr he oddFactor ht eq h
  have sub (i : ℕ) (hi : i ∈ s.erase p) := (mem_erase.mp hi).2
  have sm (i : ℕ) (hi : i ∈ s.erase p) : ¬ t ≤ i ∧ ¬ t ≤ i^(e i) :=
    ⟨not_le.mpr (past i (sub i hi)),fun z => (rest i hi).2 ⟨past i (sub i hi),z⟩⟩
  have nd := indivisible (s := s.erase p) (e := e) p3 (pr p pp)
    (fun i hi => pr i (sub i hi)) (fun i hi => ⟨(mem_erase.mp hi).1,(rest i hi).1⟩)
  have w : (∏ i ∈ s.erase p, numer i (e i) t) = ∏ i ∈ s.erase p, moment i (e i+1) :=
    prod_congr rfl fun i hi => by simp [numer,(sm i hi).1,(sm i hi).2]
  have g : (∏ i ∈ s.erase p, numerG i (e i) t) = ∏ i ∈ s.erase p, geom i (e i+1) :=
    prod_congr rfl fun i hi => by simp [numerG,(sm i hi).1,(sm i hi).2]
  have d : (∏ i ∈ s.erase p, denom i (e i) t) = ∏ i ∈ s.erase p, scale i (e i) :=
    prod_congr rfl fun i hi => by simp [denom,(sm i hi).1,(sm i hi).2]
  unfold saturated at h
  rw [← mul_prod_erase s _ pp,← mul_prod_erase s (fun i => numerG i (e i) t) pp,
    ← mul_prod_erase s (fun i => denom i (e i) t) pp,w,g,d] at h
  simp only [numer,numerG,denom,if_neg (not_le.mpr mp.1),if_pos mp.2] at h
  unfold exactSum at eq
  rw [← mul_prod_erase s _ pp,← mul_prod_erase s (fun i => geom i (e i+1)) pp,
    ← mul_prod_erase s (fun i => scale i (e i)) pp] at eq
  obtain ⟨a,b⟩ := closed (hp p pp) (e p)
  exact nd (last_gap (by positivity : 0 < p^e p) a b (telescoping (hp p pp) (e p)).2
    rfl eq h (Nat.succ_pos _))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8020404a4956822a404b9516f81891feae92f5dd/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.lean

lemma jump_gain {e : ℕ → ℕ} {t p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (mp : middle e t p) (ep : 0 < e p)
    (ht : t ≤ q) (eq : 0 < e q) (lt : q < p^(e p+1)) :
    nearW e t p * nearW e t q + nearG e t p * nearG e t q <
      realW e t p * realW e t q + realG e t p * realG e t q := by
  have gp : q * nearG e t p ≤ (q+1) * realG e t p := by
    have low := Nat.mul_le_mul_right ((p-1)*(e p+1)) (show q+1 ≤ p^(e p+1) from lt)
    have z := (corrections hp mp).2
    have high : (q+1)*((p-1)*(e p+1)) ≤ nearG e t p := by
      rw [(mid_geometry mp).2]
      exact low.trans_eq (by ring)
    linarith only [high,z,congrArg (fun i : ℕ => q*i) z]
  have gq : (q+1)*nearG e t q ≤ q*realG e t q := by
    have first := (coarse hq eq).2.1
    have z := (telescoping hq (e q)).1
    have h : (q+1)*q^e q ≤ q*geom q (e q+1) := by
      have u := congrArg (fun a : ℕ => a*geom q (e q+1))
        (Nat.sub_add_cancel (show 1 ≤ q by omega))
      linarith only [first,z,u]
    simp only [nearG,realG,numerG,denom,if_pos ht,one_mul,scale]
    linarith only [Nat.mul_le_mul_left (e q+1) h]
  have g : nearG e t p * nearG e t q ≤ realG e t p * realG e t q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
    linarith only [Nat.mul_le_mul_right (nearG e t q) gp,
      Nat.mul_le_mul_left (realG e t p) gq]
  have pos : 0 < nearW e t p :=
    lt_of_lt_of_le (Nat.mul_pos ep (near_ratio hp).1) (near_ratio hp).2.1
  have step : nearW e t q < realW e t q := (top_strict hq eq ht).1
  have w := (Nat.mul_lt_mul_of_pos_left step pos).trans_le
    (Nat.mul_le_mul_right _ (monoW hp ep))
  omega

lemma far_prime {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
    (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e)
    (h : saturated s e t) (pp : p ∈ s) (mp : middle e t p)
    (hl : ∀ i ∈ s.erase p, e i+1 < p ∧ ¬ middle e t i) :
    ∃ q ∈ s.erase p, t ≤ q ∧ p^(e p+1) ≤ q := by
  have far (q : ℕ) (hq : q ∈ s.erase p) (qt : t ≤ q) : p^(e p+1) ≤ q := by
    by_contra! hlt
    have pq := (mem_erase.mp hq).2
    have rise := jump_gain (hp p pp) (hp q pq) mp (he p pp) qt (he q pq) hlt
    have incl (i : ℕ) (hi : i ∈ (s.erase p).erase q) := (mem_erase.mp (mem_erase.mp hi).2).2
    have z := pair_compare (fun i hi => hp i (incl i hi)) (fun i hi => he i (incl i hi))
      (hp p pp) (hp q pq) (he p pp) (he q pq) (fun i hi mi => False.elim ((hl i (mem_of_mem_erase hi)).2 mi)) rise
    have b := balanced eq h
    rw [← mul_prod_erase s (nearW e t) pp,← mul_prod_erase s (nearG e t) pp,
        ← mul_prod_erase s (realW e t) pp,← mul_prod_erase s (realG e t) pp,
        ← mul_prod_erase _ (nearW e t) hq,← mul_prod_erase _ (nearG e t) hq,
        ← mul_prod_erase _ (realW e t) hq,← mul_prod_erase _ (realG e t) hq] at b
    exact z.ne b
  have existsQ : ∃ q ∈ s, t ≤ q := by
    by_contra! no
    exact past_support hp pr he oddFactor ht eq no h
  obtain ⟨q,hq,l⟩ := existsQ
  have sq : q ∈ s.erase p := mem_erase.mpr ⟨(mp.1.trans_le l).ne',hq⟩
  exact ⟨q,sq,l,far q sq l⟩

lemma sharpen_factor {q u t : ℕ} (hq : 2 ≤ q) (hu : 0 < u)
    (h : ¬ (q<t ∧ t≤q^u)) :
    q*((u+1)*numerG q u t) < (q+1)*numer q u t := by
  by_cases two : q = 2
  · subst q
    exact (separated_ratio hq hu h).2.2
  by_cases inactive : t ≤ q
  · simp [numerG,numer,inactive]
  have neg : ¬ t ≤ q^u := fun x => h ⟨lt_of_not_ge inactive,x⟩
  simp only [numer,numerG,if_neg inactive,if_neg neg]
  obtain ⟨a,b⟩ := telescoping hq u
  unfold scale at b
  have v : q+1 ≤ (q-1)*(u+1) := by
    have := Nat.mul_le_mul_left (q-1) (show 2 ≤ u+1 by omega)
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := q-1)
  have w := Nat.mul_le_mul_right (geom q (u+1)) v
  have i : (q-1)*moment q (u+1) + geom q (u+1) =
      (u+1)*((q-1)*geom q (u+1)+1) := by
    rw [b,a]
    ring
  linarith only [congrArg (fun z : ℕ => (q+1)*z) i,w,show 0 < (q+1)*(u+1) by positivity]

lemma pack {m : Finset ℕ} {a b : ℕ → ℕ}
    (hp : ∀ i ∈ m, 2 ≤ i)
    (h : ∀ i ∈ m, i*a i < (i+1)*b i) :
    2*(∏ i ∈ m, a i) ≤ (m.card+2)*(∏ i ∈ m, b i) := by
  induction m using Finset.induction_on_max with
  | empty => simp
  | insert j m above ih =>
    have ne : j ∉ m := fun e => (above j e).false
    have low := hp j (mem_insert_self _ _)
    have bound := h j (mem_insert_self _ _)
    have sub (i : ℕ) (u : i ∈ m) : i ∈ insert j m := mem_insert.mpr (.inr u)
    have prev := ih (fun i u => hp i (sub i u)) (fun i u => h i (sub i u))
    have range : m ⊆ Icc 2 (j-1) := by
      intro i u
      exact mem_Icc.mpr ⟨hp i (sub i u),Nat.le_sub_one_of_lt (above i u)⟩
    have max := card_le_card range
    rw [Nat.card_Icc] at max
    rw [prod_insert ne,prod_insert ne,card_insert_of_notMem ne]
    have w : (j+1)*(m.card+2) ≤ j*(m.card+1+2) := by
      nlinarith only [show m.card+2 ≤ j by omega]
    apply Nat.le_of_mul_le_mul_left _ (show 0<j by omega)
    have g := Nat.mul_le_mul bound.le prev
    have p := Nat.mul_le_mul_right (b j * ∏ i ∈ m, b i) w
    linarith only [g,p]

lemma length_product {s : Finset ℕ} {e : ℕ → ℕ} {t p q : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (pp : p ∈ s) (hq : q ∈ s.erase p) (hi : t ≤ q)
    (off : ∀ i ∈ s.erase p, ¬ middle e t i)
    (lim : (∏ i ∈ s.erase p, numer i (e i) t) ≤
      (p-1)*(∏ i ∈ s.erase p, numerG i (e i) t)) :
    2 * (∏ i ∈ s, (e i+1)) ≤ s.card*(p-1)*(e p+1) := by
  let m := (s.erase p).erase q
  have sub (i : ℕ) (u : i ∈ m) := mem_of_mem_erase (mem_of_mem_erase u)
  have size : m.card+2=s.card := by
    have ne := card_pos.mpr (show (s.erase p).Nonempty from ⟨q,hq⟩)
    unfold m
    rw [card_erase_of_mem hq,card_erase_of_mem pp]
    rw [card_erase_of_mem pp] at ne
    omega
  have g : 0 < ∏ i ∈ m, numerG i (e i) t :=
    prod_pos fun i u => (ratio_near (hp i (sub i u)) _ _).1
  have est := pack (m:=m) (a:=fun i => (e i+1)*numerG i (e i) t)
    (b:=fun i => numer i (e i) t) (fun i u => hp i (sub i u))
    (fun i u => sharpen_factor (hp i (sub i u)) (he i (sub i u)) (off i (mem_of_mem_erase u)))
  rw [size,prod_mul_distrib] at est
  rw [← mul_prod_erase _ _ hq,← mul_prod_erase _ (fun i => numerG i (e i) t) hq,
      show numer q (e q) t=e q+1 from if_pos hi,
      show numerG q (e q) t=1 from if_pos hi,one_mul] at lim
  rw [← mul_prod_erase s _ pp,← mul_prod_erase _ (fun i => e i+1) hq]
  apply Nat.le_of_mul_le_mul_right _ g
  dsimp only [m] at *
  linarith only [Nat.mul_le_mul_left ((e p+1)*(e q+1)) est,
    Nat.mul_le_mul_left ((e p+1)*s.card) lim]

open ArithmeticFunction

open scoped ArithmeticFunction.sigma

lemma moment_product {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, d * σ 0 d) =
      ∏ p ∈ n.primeFactors, moment p (n.factorization p+1) := by
  let f := ArithmeticFunction.zeta * (ArithmeticFunction.id.pmul (σ 0))
  have hm : IsMultiplicative f :=
    isMultiplicative_zeta.mul (isMultiplicative_id.pmul isMultiplicative_sigma)
  have he (m : ℕ) : f m = ∑ d ∈ m.divisors, d * σ 0 d := by
    simp only [f,zeta_mul_apply,pmul_apply,id_apply]
  rw [← he,hm.multiplicative_factorization _ hn]
  refine prod_congr n.support_factorization ?_
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  change f (p ^ n.factorization p) = ∑ i ∈ range (n.factorization p+1), p^i*(i+1)
  rw [he,Nat.divisors_prime_pow pp,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  simp [sigma_zero_apply,Nat.divisors_prime_pow pp]

lemma tau_product {n : ℕ} (hn : n ≠ 0) :
    σ 0 n = ∏ p ∈ n.primeFactors, (n.factorization p+1) := by
  simp [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]

lemma sigma_product {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ p ∈ n.primeFactors, geom p (n.factorization p+1) := by
  simp only [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
    mul_one,geom]

-- The proper divisor split is also used in the parent reduction, a_eq_sigma_iff.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb74912043ce2329f3881289b7e88fd0ea7bb917/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.lean

lemma identity {n : ℕ} (hn : n ≠ 0) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    (∏ p ∈ n.primeFactors, moment p (n.factorization p+1)) +
      (∏ p ∈ n.primeFactors, geom p (n.factorization p+1)) =
      2*n*(∏ p ∈ n.primeFactors, (n.factorization p+1)) := by
  rw [← moment_product hn,← sigma_product hn,← tau_product hn,
    ← Nat.cons_self_properDivisors hn,Finset.sum_cons]
  unfold OeisA245212.a at ha
  have e (d : ℕ) : d.divisors.card = σ 0 d := by simp [sigma_zero_apply]
  simp_rw [e] at ha
  zify
  rw [mul_assoc]
  omega

lemma product_scale {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, scale p (n.factorization p)) = n*σ 0 n := by
  have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  simp only [scale,prod_mul_distrib,hn',← tau_product hn,mul_comm]

/- The carry argument below was previously developed for the odd branch
   of this conjecture (lefttosolve2/open-math-agents#402298). -/
lemma exceeds_at_prefix {p h X Y Z H : ℕ} (hp : 3 ≤ p) (hh : p ≤ h)
    (hH : 0 < H) (hl : X*H ≤ (p-1)*Y) (hu : Y ≤ Z)
    (hnd : ¬ p ∣ 2*(p-1)*Z)
    (hz : p*(h*(p-1)-1)*(X*H) + p*(p-1)*Y = 2*(h*(p-1)^2)*(Z*H)) :
    X < 2*Z ∧ 2*Z*H < X*H + Y := by
  have hr : 0 < p-1 := by omega
  have hh' : 0 < h := by omega
  have de := Nat.sub_add_cancel (show 1 ≤ h*(p-1) from Nat.mul_pos hh' hr)
  have f : h*(p-1)*H*(2*(p-1)*Z) + p*X*H =
      h*(p-1)*H*(p*X)+p*(p-1)*Y := by
    linarith only [hz,congrArg (fun z : ℕ => p*z*(X*H)) de]
  obtain ⟨low,_,sm,_⟩ := saturated_gaps hp hh hH hl hu hnd hz
  obtain ⟨d,w⟩ := Nat.exists_eq_add_of_le low
  have large : p < h*(p-1) := by
    have := Nat.mul_le_mul_left h (show 2 ≤ p-1 by omega)
    omega
  have cmp := Nat.mul_lt_mul_of_pos_right large (by positivity : 0 < H*(d+1))
  refine ⟨sm,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=p*(p-1))
  linarith only [f,cmp,congrArg (fun z : ℕ => h*(p-1)*H*z) w,
    congrArg (fun z : ℕ => p*H*z) w,
    congrArg (fun z : ℕ => p*H*X*z) (Nat.sub_add_cancel (by omega : 1 ≤ p))]

lemma split_tail {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (mp : middle e t p) (hr : ∀ i ∈ s.erase p, ¬ middle e t i) :
    let m := s.filter (fun i => i^(e i) < t)
    let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
    0 < H ∧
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
  have fixed : (s.erase p) \ m = l := by
    ext i
    simp only [m,l,mem_sdiff,mem_erase,mem_filter]
    tauto
  dsimp only
  change 0 < (∏ i ∈ (s.erase p) \ m, (e i+1)) ∧ _
  rw [fixed]
  refine ⟨prod_pos fun _ _ => Nat.succ_pos _,?_,?_,?_⟩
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

lemma shorten_moment (q l : ℕ) :
    q*moment q l < moment q (l+1) ∧ q*geom q l < geom q (l+1) := by
  constructor
  · unfold moment
    rw [sum_range_succ',mul_sum]
    refine lt_of_le_of_lt (sum_le_sum ?_) (Nat.lt_add_of_pos_right (by simp))
    intro j _
    rw [pow_succ',← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  · unfold geom
    rw [sum_range_succ',mul_sum]
    simp only [pow_succ',pow_zero]
    omega

lemma strip_digit {q l D A B : ℕ} (hq : 0 < q) (ha : 0 < A)
    (ht : D*q^(l+1) = A*moment q (l+1) + B*geom q (l+1)) :
    ∃ a : ℕ, a < D ∧ D*q=(l+1)*A+B+a ∧ a*q^l=A*moment q l+B*geom q l := by
  have large := ht
  have m : moment q (l+1) = moment q l + q^l*(l+1) := sum_range_succ _ _
  have g : geom q (l+1) = geom q l + q^l := sum_range_succ _ _
  rw [m,g,pow_succ'] at ht
  have le : (l+1)*A+B ≤ D*q := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < q^l)
    linarith only [ht,Nat.zero_le (A*moment q l),Nat.zero_le (B*geom q l)]
  obtain ⟨a,r⟩ := Nat.exists_eq_add_of_le le
  have t : a*q^l=A*moment q l+B*geom q l := by
    linarith only [ht,congrArg (fun z : ℕ => z*q^l) r]
  refine ⟨a,?_,r,t⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=q^(l+1))
  rw [large,pow_succ,← mul_assoc a,t]
  obtain ⟨u,v⟩ := shorten_moment q l
  linarith only [Nat.mul_lt_mul_of_pos_left u ha,Nat.mul_le_mul_left B v.le]

lemma carry_span {D c X Y l a b : ℕ} (hc : 0 < c)
    (ha : a < D) (hb : b < a) (hs : c^2*D+(l+3)*X=c*Y) :
    ∃ E, 0 < E ∧ E ≤ Y^2 ∧
      D*b*c^2+a*(X+c^2*D)+E = D*(2*X+c^2*D)+a^2*c^2 := by
  have strict : D*b*c^2+a*(X+c^2*D) < D*(2*X+c^2*D)+a^2*c^2 := by
    have low : 2*D*a ≤ D^2+a^2 := by
      obtain ⟨d,r⟩ := Nat.exists_eq_add_of_le ha.le
      rw [r]
      linarith only [Nat.zero_le (d^2)]
    have step := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hb
      (show 0 < D by omega)) (by positivity : 0 < c^2)
    linarith only [step,Nat.mul_le_mul_right (c^2) low,Nat.mul_le_mul_right X
      (show a ≤ 2*D by omega)]
  obtain ⟨E,v⟩ := Nat.exists_eq_add_of_le strict.le
  refine ⟨E,by omega,?_,v.symm⟩
  have cD : c*D ≤ Y := by
    apply Nat.le_of_mul_le_mul_left _ hc
    linarith only [hs,Nat.zero_le ((l+3)*X)]
  have scale : 2*X+c^2*D ≤ c*Y := by
    linarith only [hs,Nat.zero_le ((l+1)*X)]
  have bound : D*(2*X+c^2*D) ≤ Y^2 := by
    linarith only [Nat.mul_le_mul_left D scale,Nat.mul_le_mul_right Y cD]
  linarith only [v,bound,Nat.mul_le_mul_left (a*c^2) ha.le,
    Nat.zero_le (D*b*c^2),Nat.zero_le (a*X)]

lemma carry_pressure {A B D c q X Y V w l a b : ℕ} (hc : 0 < c)
    (ha : a < D) (hb : b < a)
    (hs : c^2*D+(l+3)*X=c*Y)
    (hu : c^2*A=w*V+X)
    (hv : c^2*B+c*Y=c*Y*V)
    (hk : D*q=(l+2)*A+B+a)
    (hl : a*q=(l+1)*A+B+b) :
    V ≤ Y^2 := by
  obtain ⟨E,ep,em,u⟩ := carry_span hc ha hb hs
  let L := D*((l+1)*w+c*Y)
  let R := a*((l+2)*w+c*Y)
  have f : V*L=V*R+E := by
    unfold L R
    linarith only [u,congrArg (fun z : ℕ => D*c^2*z) hl,
      congrArg (fun z : ℕ => a*c^2*z) hk,congrArg (fun z : ℕ => D*(l+1)*z) hu,
      congrArg (fun z : ℕ => a*(l+2)*z) hu,congrArg (fun z : ℕ => D*z) hv,
      congrArg (fun z : ℕ => a*z) hv,congrArg (fun z : ℕ => D*z) hs,
      congrArg (fun z : ℕ => a*z) hs]
  have lt : R < L := Nat.lt_of_mul_lt_mul_left (show V*R < V*L by omega)
  have g := Nat.mul_le_mul_left V (show R+1 ≤ L from lt)
  rw [Nat.mul_succ] at g
  omega

lemma tail_remainder {q f A B W : ℕ} (hq : 0 < q)
    (eq : A*moment q (f+1) + B*geom q (f+1) = 2*W*scale q f) :
    ∃ D : ℕ, D+((f+1)*A+B)=2*W*(f+1) ∧ D*q^f=A*moment q f+B*geom q f := by
  have m : moment q (f+1) = moment q f + q^f*(f+1) := sum_range_succ _ _
  have g : geom q (f+1) = geom q f + q^f := sum_range_succ _ _
  rw [m,g,scale] at eq
  have le : (f+1)*A+B ≤ 2*W*(f+1) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < q^f)
    linarith only [eq,Nat.zero_le (A*moment q f),Nat.zero_le (B*geom q f)]
  obtain ⟨D,h⟩ := Nat.exists_eq_add_of_le le
  refine ⟨D,by omega,?_⟩
  linarith only [eq,congrArg (fun z : ℕ => z*q^f) h]

lemma residual_equation {p m f X Y Z D A B W : ℕ}
    (hh : D+((f+1)*A+B)=2*W*(f+1))
    (ha : (p-1)^2*A=((m+1)*(p-1)-1)*X*p^(m+1)+X)
    (hb : (p-1)^2*B+(p-1)*Y=(p-1)*Y*p^(m+1))
    (hw : W=Z*scale p m)
    (sat : p*((m+1)*(p-1)-1)*(X*(f+1)) + p*(p-1)*Y =
      2*((m+1)*(p-1)^2)*(Z*(f+1))) :
    (p-1)^2*D+(f+1)*X=(p-1)*Y := by
  rw [pow_succ' p m] at ha hb
  rw [hw,scale] at hh
  linarith only [congrArg (fun z : ℕ => (p-1)^2*z) hh,
    congrArg (fun z : ℕ => (f+1)*z) ha,hb,congrArg (fun z : ℕ => p^m*z) sat]

lemma terminal_prime {p q m f X Y Z : ℕ} (hp : 2 ≤ p) (hq : 0 < q)
    (hx : 0 < X) (hf : 0 < f)
    (eq : (X*moment p (m+1))*moment q (f+1) + (Y*geom p (m+1))*geom q (f+1) =
      2*(Z*scale p m)*scale q f)
    (sat : p*((m+1)*(p-1)-1)*(X*(f+1)) + p*(p-1)*Y =
      2*((m+1)*(p-1)^2)*(Z*(f+1))) :
    (f=1 ∧ ∃ D : ℕ, 0 < D ∧ (p-1)^2*D+2*X=(p-1)*Y ∧
      D*q=X*moment p (m+1)+Y*geom p (m+1)) ∨ p^(m+1) ≤ Y^2 := by
  let A := X*moment p (m+1)
  let B := Y*geom p (m+1)
  have ap : 0 < A := Nat.mul_pos hx (lt_of_le_of_lt (Nat.zero_le _) (ratio_real hp m))
  obtain ⟨D,hh,r⟩ := tail_remainder hq eq
  obtain ⟨u,v⟩ := closed hp m
  have ha : (p-1)^2*A=((m+1)*(p-1)-1)*X*p^(m+1)+X := by
    unfold A
    rw [pow_succ' p m]
    linarith only [congrArg (fun z : ℕ => X*z) u]
  have hb : (p-1)^2*B+(p-1)*Y=(p-1)*Y*p^(m+1) := by
    unfold B
    rw [pow_succ' p m]
    linarith only [congrArg (fun z : ℕ => Y*z) v]
  have h := residual_equation hh ha hb rfl sat
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  cases l with
  | zero =>
    left
    rw [pow_one,show moment q 1=1 by simp [moment],
      show geom q 1=1 by simp [geom],mul_one,mul_one] at r
    have d : 0 < D := by
      by_contra! h
      rw [show D=0 by omega,zero_mul] at r
      unfold A at ap
      omega
    exact ⟨rfl,D,d,h,r⟩
  | succ l =>
    right
    obtain ⟨a,ad,h1,r1⟩ := strip_digit hq ap r
    obtain ⟨b,ba,h2,_⟩ := strip_digit hq ap r1
    exact carry_pressure (by omega : 0 < p-1) ad ba h ha hb h1 h2

lemma dyad {k : ℕ} (hk : 0 < k) :
    moment 2 (k+1) + geom 2 (k+1) = 2*scale 2 k ∧
    geom 2 (k+1)+1 = 2^(k+1) ∧ k+1 ≤ geom 2 (k+1) := by
  obtain ⟨a,b⟩ := telescoping (p:=2) (by decide) k
  rw [pow_succ']
  have c := (coarse (p:=2) (by decide) hk).2.1
  have d : k < 2^k := Nat.lt_two_pow_self
  simp only [show (2:ℕ)-1=1 by decide,one_mul] at a b
  omega

lemma odd_forms {b j : ℕ} (hb : 2 ≤ b) :
    moment b (j+1) = scale b j + moment b j ∧
    moment b (j+1) = geom b (j+1) + b*moment b j := by
  have a : moment b (j+1) = scale b j + moment b j := by
    unfold moment scale
    rw [sum_range_succ,add_comm,mul_comm (j+1)]
  refine ⟨a,?_⟩
  have w := (telescoping hb j).2
  linarith only [w,congrArg (fun z : ℕ => z * moment b (j+1))
    (Nat.sub_add_cancel (by omega : 1 ≤ b)),congrArg (fun z : ℕ => b*z) a]

lemma dyadic_identity {b k j : ℕ} (hb : 2 ≤ b) (hk : 0 < k) :
    moment 2 (k+1)*moment b (j+1)+geom 2 (k+1)*geom b (j+1)+
      b*geom 2 (k+1)*moment b j =
    2*(scale 2 k*scale b j)+(k+1)*2^(k+1)*moment b j := by
  obtain ⟨a,c⟩ := odd_forms (j:=j) hb
  obtain ⟨d,_,_⟩ := dyad hk
  have s : 2*scale 2 k=(k+1)*2^(k+1) := by rw [pow_succ',scale];ring
  linarith only [congrArg (fun z : ℕ => z*moment b (j+1)) d,
    congrArg (fun z : ℕ => geom 2 (k+1)*z) c,congrArg (fun z : ℕ => 2*scale 2 k*z) a,
    congrArg (fun z : ℕ => z*moment b j) s]

lemma dyadic_high {b k j : ℕ} (hb : 2 ≤ b) (hk : 0 < k)
    (hi : 2*(scale 2 k*scale b j) <
      moment 2 (k+1)*moment b (j+1)+geom 2 (k+1)*geom b (j+1)) :
    b ≤ k+1 := by
  have a := dyadic_identity (j:=j) hb hk
  have h : b*geom 2 (k+1) < (k+1)*2^(k+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=moment b j)
    omega
  obtain ⟨_,u,w⟩ := dyad hk
  rw [← u,mul_add,mul_one] at h
  by_contra! f
  have := Nat.mul_le_mul_right (geom 2 (k+1)) f
  rw [Nat.succ_mul] at this
  omega

lemma small_sigma {p b k j : ℕ} (hb : 3 ≤ b) (ht : b ≤ k+1) (hj : 0 < j)
    (cp : (k+1)*(j+1) < p) :
    (geom 2 (k+1)*geom b (j+1))^2 < p^p := by
  have p4 : 4 ≤ p := by
    have := Nat.mul_le_mul (show 3 ≤ k+1 by omega) (show 2 ≤ j+1 by omega)
    omega
  have bp : b ≤ p := ht.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos j)).trans cp.le)
  have a : geom 2 (k+1) < 2^(k+1) := by
    have := (dyad (show 0<k by omega)).2.1
    omega
  have c : geom b (j+1) < b^(j+1) := by
    have w := (telescoping (p:=b) (by omega) j).1
    rw [pow_succ']
    have := Nat.le_mul_of_pos_left (geom b (j+1)) (show 0 < b-1 by omega)
    omega
  have d : k+1+(j+1)*2 ≤ p := by
    have := Nat.mul_le_mul (show 2 ≤ k by omega) (show 1 ≤ j by omega)
    have z := Nat.mul_le_mul_right j (show 2 ≤ k by omega)
    nlinarith
  calc
    _ < (2^(k+1)*b^(j+1))^2 :=
      Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_lt_of_lt a c) (by decide)
    _ = (2^2)^(k+1)*b^((j+1)*2) := by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm 2 (k+1)]
    _ ≤ p^(k+1)*p^((j+1)*2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left p4 _) (Nat.pow_le_pow_left bp _)
    _ ≤ p^p := by rw [← pow_add];exact Nat.pow_le_pow_right (by omega) d

lemma choose_fourth {s m : Finset ℕ} {e : ℕ → ℕ} {p q : ℕ}
    (hs : s.card = 4) (pp : p ∈ s) (hq : q ∈ s.erase p) (sub : m ⊆ s.erase p)
    (nq : q ∉ m) (hm : 2 ∈ m) (hk : 0 < e 2)
    (high : 2*(∏ i ∈ m, scale i (e i)) <
      (∏ i ∈ m, moment i (e i+1))+(∏ i ∈ m, geom i (e i+1))) :
    ∃ b ∈ m, b ≠ 2 ∧ m = {2,b} ∧ (s.erase p) \ m = {q} ∧
      ∀ f : ℕ → ℕ, (∏ i ∈ s, f i) = (f 2*f b)*f p*f q := by
  have two : 2 ∈ (s.erase p).erase q :=
    mem_erase.mpr ⟨fun h => nq (h ▸ hm),sub hm⟩
  have c : (((s.erase p).erase q).erase 2).card=1 := by
    rw [card_erase_of_mem two,card_erase_of_mem hq,card_erase_of_mem pp,hs]
  obtain ⟨b,w⟩ := card_eq_one.mp c
  have hb : b ∈ ((s.erase p).erase q).erase 2 := w.symm ▸ mem_singleton_self b
  have bn := (mem_erase.mp hb).1
  have cut : (s.erase p).erase q={2,b} := by
    rw [← w,insert_erase two]
  have sub' : m ⊆ ({2,b} : Finset ℕ) := by
    rw [← cut]
    exact fun i hi => mem_erase.mpr ⟨fun h => nq (h ▸ hi),sub hi⟩
  have both : b ∈ m := by
    by_contra v
    have single : m={2} := by
      ext i
      simp only [mem_singleton]
      constructor
      · intro hi
        rcases mem_insert.mp (sub' hi) with r|r
        · exact r
        exact False.elim (v ((mem_singleton.mp r) ▸ hi))
      rintro rfl
      exact hm
    rw [single,prod_singleton,prod_singleton,prod_singleton] at high
    exact (ne_of_lt high) (dyad hk).1.symm
  have pair : m={2,b} := Subset.antisymm sub' (insert_subset hm (singleton_subset_iff.mpr both))
  refine ⟨b,both,bn,pair,?_,?_⟩
  · rw [pair,← cut]
    ext i
    simp only [mem_sdiff,mem_erase,mem_singleton]
    by_cases v : i=q
    · subst i;exact ⟨fun _ => rfl,fun _ => ⟨mem_erase.mp hq,fun a => a.1 rfl⟩⟩
    tauto
  intro f
  rw [← mul_prod_erase s _ pp,← mul_prod_erase _ _ hq,cut,prod_insert,prod_singleton]
  · ring
  simpa only [mem_singleton] using Ne.symm bn

lemma from_four {k j m f p : ℕ} (hf : 0 < f)
    (lim : 2*((k+1)*(j+1)*(m+1)*(f+1)) ≤ 4*(p-1)*(m+1)) :
    (k+1)*(j+1) < p := by
  have w := Nat.mul_le_mul_left ((k+1)*(j+1)*(m+1)) (show 2 ≤ f+1 by omega)
  have a : ((k+1)*(j+1))*(m+1) ≤ (p-1)*(m+1) := by linarith only [lim,w]
  have := Nat.le_of_mul_le_mul_right a (Nat.succ_pos m)
  have z : 0 < (k+1)*(j+1) := by positivity
  omega

def exception (k b j p h : ℕ) : Prop :=
  let X := moment 2 (k+1)*moment b (j+1)
  let Y := geom 2 (k+1)*geom b (j+1)
  let Z := scale 2 k*scale b j
  0 < k ∧ 0 < j ∧ 3 ≤ b ∧ Nat.Prime b ∧ Nat.Prime p ∧ b ≤ k+1 ∧
  (k+1)*(j+1) < p ∧ p ∣ h ∧ p ≤ h ∧
  X*2 ≤ (p-1)*Y ∧ p*X < 2*(p-1)*Z ∧ X < 2*Z ∧ 2*Z*2 < X*2 + Y ∧
  p*(h*(p-1)-1)*(X*2)+p*(p-1)*Y = 2*(h*(p-1)^2)*(Z*2)

lemma four_exception {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
    (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i))
    (eq : exactSum s e) (h : saturated s e t) :
    ∃ b ∈ s, ∃ p ∈ s, ∃ q ∈ s, e q=1 ∧ p^(e p+1) ≤ q ∧
      exception (e 2) b (e b) p (e p+1) ∧
      (∀ f : ℕ → ℕ, (∏ i ∈ s, f i) = (f 2*f b)*f p*f q) ∧
      let X := moment 2 (e 2+1)*moment b (e b+1)
      let Y := geom 2 (e 2+1)*geom b (e b+1)
      ∃ D : ℕ, 0 < D ∧ (p-1)^2*D+2*X=(p-1)*Y ∧
        D*q=X*moment p (e p+1)+Y*geom p (e p+1) := by
  have hp (i : ℕ) (hi : i ∈ s) := (pr i hi).two_le
  obtain ⟨p,pp,p3,mp,pe,hl,bd⟩ := unique_middle hp pr he oddFactor ht eq h
  have dv := jump_divides pr h pp p3 mp hl
  obtain ⟨q,hq,qt,gap⟩ := far_prime hp pr he oddFactor ht eq h pp mp hl
  have no (i : ℕ) (hi : i ∈ s.erase p) := (hl i hi).2
  have len := length_product hp he pp hq qt no bd
  let m := s.filter (fun i => i^e i < t)
  let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
  have incl (i : ℕ) (hi : i ∈ m) : i ∈ s.erase p := by
    obtain ⟨hi',lt⟩ := mem_filter.mp hi
    refine mem_erase.mpr ⟨?_,hi'⟩
    intro w
    subst i
    exact (not_lt.mpr mp.2) lt
  have sub : m ⊆ s.erase p := fun _ hi => incl _ hi
  have sel : m ⊆ s := sub.trans (erase_subset _ _)
  have qs := mem_of_mem_erase hq
  have nq : q ∉ m := fun z => (not_lt.mpr
    (qt.trans (Nat.le_self_pow (he q qs).ne' _))) (mem_filter.mp z).2
  have mt : 2 ∈ m := by
    refine mem_filter.mpr ⟨two,?_⟩
    have low := mp.1
    exact lt_of_not_ge (fun w => no 2 (mem_erase.mpr ⟨by omega,two⟩) ⟨by omega,w⟩)
  have pf (i : ℕ) (hi : i ∈ m) := pr i (sel hi)
  have small (i : ℕ) (hi : i ∈ m) := hp i (sel hi)
  have exp (i : ℕ) (hi : i ∈ m) := he i (sel hi)
  have ml (i : ℕ) (hi : i ∈ m) :=
    And.intro (mem_erase.mp (incl i hi)).1 (hl i (incl i hi)).1
  have hu : (∏ i ∈ m, geom i (e i+1)) ≤ ∏ i ∈ m, scale i (e i) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => (coarse (small i hi) (exp i hi)).2.2
  have nd := indivisible (s:=m) (e:=e) p3 (pr p pp) pf ml
  obtain ⟨hH,x,y,z⟩ := split_tail hp he mp no
  rw [x,y] at bd
  unfold saturated at h
  rw [← mul_prod_erase s _ pp,← mul_prod_erase s (fun i => numerG i (e i) t) pp,
    ← mul_prod_erase s (fun i => denom i (e i) t) pp,x,y,z] at h
  simp only [numer,numerG,denom,if_neg (not_le.mpr mp.1),if_pos mp.2] at h
  rw [← mul_assoc 2] at h
  obtain ⟨tl,gtail⟩ := exceeds_at_prefix p3 pe hH bd hu nd h
  have low := (saturated_gaps p3 pe hH bd hu nd h).1
  have high : 2*(∏ i ∈ m, scale i (e i)) <
      (∏ i ∈ m, moment i (e i+1)) + (∏ i ∈ m, geom i (e i+1)) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=H)
    rw [add_mul]
    exact gtail.trans_le (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hH) _)
  obtain ⟨b,hb,bn,pair,tail,all⟩ := choose_fourth hs pp hq sub nq mt (he 2 two) high
  have b2 := small b hb
  have b3 : 3 ≤ b := by omega
  have hk := he 2 two
  have hj := exp b hb
  have non : 2 ∉ ({b} : Finset ℕ) := by simpa only [mem_singleton] using Ne.symm bn
  rw [all,hs] at len
  have cp := from_four (he q qs) len
  rw [pair,prod_insert non,prod_insert non,prod_insert non,prod_singleton,
    prod_singleton,prod_singleton] at high
  have kb := dyadic_high b2 hk high
  have sig := small_sigma b3 kb hj cp
  have yp := sig.trans_le (Nat.pow_le_pow_right (by omega : 0 < p) pe)
  unfold exactSum at eq
  rw [all,all,all] at eq
  rw [show 2*((scale 2 (e 2)*scale b (e b)*scale p (e p))*scale q (e q)) =
    2*(scale 2 (e 2)*scale b (e b)*scale p (e p))*scale q (e q) by ring] at eq
  change (∏ i ∈ m, moment i (e i+1))*H ≤ (p-1)*(∏ i ∈ m, geom i (e i+1)) at bd
  have th : H=e q+1 := by unfold H;rw [tail,prod_singleton]
  change p*((e p+1)*(p-1)-1)*((∏ i ∈ m, moment i (e i+1))*H) +
    p*(p-1)*(∏ i ∈ m, geom i (e i+1)) =
    2*((e p+1)*(p-1)^2)*((∏ i ∈ m, scale i (e i))*H) at h
  simp only [th,pair,prod_insert non,prod_singleton] at h bd
  have hx : 0 < moment 2 (e 2+1)*moment b (e b+1) := Nat.mul_pos
    ((scale_pos (p:=2) (by decide) _).trans (coarse (by decide) hk).1)
    ((scale_pos b2 _).trans (coarse b2 hj).1)
  obtain ⟨fq,D⟩ := (terminal_prime (by omega) (pr q qs).pos hx (he q qs) eq h).resolve_right
    (not_le.mpr yp)
  refine ⟨b,sel hb,p,pp,q,qs,fq,gap,?_,all,D⟩
  change p*(∏ i ∈ m, moment i (e i+1)) < 2*(p-1)*(∏ i ∈ m, scale i (e i)) at low
  change (∏ i ∈ m, moment i (e i+1)) < 2*(∏ i ∈ m, scale i (e i)) at tl
  change 2*(∏ i ∈ m, scale i (e i))*H < (∏ i ∈ m, moment i (e i+1))*H +
    (∏ i ∈ m, geom i (e i+1)) at gtail
  simp only [th,pair,prod_insert non,prod_singleton,fq] at low tl gtail h bd
  exact ⟨hk,hj,b3,pf b hb,pr p pp,kb,cp,dv,pe,bd,low,tl,gtail,h⟩

/- Two lower bounds on a positive integer residual, one from the whole
   product and one from just the larger power. -/
lemma large_residue {M m c d F α β B : ℕ} (hm : 0 < m) (h : m ≤ M)
    (hd : 2*d ≤ B) (lo : M*m ≤ d*F+c*(M+m))
    (hi : α*F ≤ β*(M*m)) (big : 4*c ≤ m) : α ≤ β*B := by
  have pos := hm.trans_le h
  have u : M*m ≤ B*F := by
    linarith only [lo,Nat.mul_le_mul_right F hd,Nat.mul_le_mul_left M big,Nat.mul_le_mul_left c h]
  apply Nat.le_of_mul_le_mul_right _ (mul_pos pos hm)
  linarith only [Nat.mul_le_mul_left B hi,Nat.mul_le_mul_left α u]

lemma small_residue {M m c d F α β B : ℕ} (hm : 0 < M)
    (hd : 2*d ≤ B) (lo : M ≤ d*F+c*m)
    (hi : α*F ≤ β*(M*m)) (big : 2*c*m ≤ M) : α ≤ β*B*m := by
  have u : M ≤ B*F := by linarith only [lo,Nat.mul_le_mul_right F hd,big]
  apply Nat.le_of_mul_le_mul_right _ hm
  linarith only [Nat.mul_le_mul_left B hi,Nat.mul_le_mul_left α u]

lemma two_residues {M m c d F C p g B : ℕ} (hb : 1 ≤ B)
    (hm : 0 < m) (h : m ≤ M) (hc : 4*c ≤ B^2) (hd : 2*d ≤ B^2)
    (hf : M*m ≤ d*F+c*(M+m)) (hf' : M ≤ d*F+c*m)
    (hp : p*F ≤ B*(M*m))
    (hg : M*m ≤ d*C+p*c*(M+m)) (hg' : M ≤ d*C+p*c*m)
    (hg'' : g*C ≤ M*m)
    (hm' : m ≤ B^2*p^2*g) (hM : M ≤ B^2*p^2*g*m) :
    M ≤ B^20 := by
  by_contra! contra
  have pos := hm.trans_le h
  have hi : g*C ≤ 1*(M*m) := by simpa using hg''
  have lim (k : ℕ) (hk : k ≤ 20) : B^k ≤ M :=
    (Nat.pow_le_pow_right hb hk).trans contra.le
  have done (i j k : ℕ) (s : 2+2*i+j+k ≤ 20) (ip : p ≤ B^i) (jg : g ≤ B^j) (km : m ≤ B^k) :
      False := by
    apply (not_le.mpr contra)
    calc
      _ ≤ B^2*(B^i)^2*B^j*B^k := hM.trans
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ip 2)) jg) km)
      _ = B^(2+2*i+j+k) := by rw [← pow_mul,mul_comm i 2,← pow_add,← pow_add,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right hb s
  have ag : 2*(p*c) ≤ p*B^2 := by
    linarith only [Nat.mul_le_mul_left p hc,Nat.zero_le (p*c)]
  by_cases sm : m ≤ B^2
  · have far : 2*c*m ≤ M := calc
      _ ≤ B^2*B^2 := Nat.mul_le_mul (by omega) sm
      _ = B^4 := by ring
      _ ≤ _ := lim 4 (by decide)
    have ip : p ≤ B^5 := calc
      _ ≤ B*B^2*m := small_residue pos hd hf' hp far
      _ ≤ B*B^2*B^2 := Nat.mul_le_mul_left _ sm
      _ = _ := by ring
    have far' : 2*(p*c)*m ≤ M := calc
      _ ≤ B^5*B^2*B^2 := Nat.mul_le_mul (ag.trans (Nat.mul_le_mul_right _ ip)) sm
      _ = B^9 := by ring
      _ ≤ _ := lim 9 (by decide)
    have jg : g ≤ B^4 := calc
      _ ≤ 1*B^2*m := small_residue pos hd hg' hi far'
      _ ≤ 1*B^2*B^2 := Nat.mul_le_mul_left _ sm
      _ = _ := by ring
    exact done 5 4 2 (by decide) ip jg sm
  have ip : p ≤ B^3 := by
    have := large_residue hm h hd hf hp (hc.trans (le_of_not_ge sm))
    simpa only [show B*B^2=B^3 by ring] using this
  by_cases mid : m ≤ B^5
  · have far' : 2*(p*c)*m ≤ M := calc
      _ ≤ B^3*B^2*B^5 := Nat.mul_le_mul (ag.trans (Nat.mul_le_mul_right _ ip)) mid
      _ = B^10 := by ring
      _ ≤ _ := lim 10 (by decide)
    have jg : g ≤ B^7 := calc
      _ ≤ 1*B^2*m := small_residue pos hd hg' hi far'
      _ ≤ 1*B^2*B^5 := Nat.mul_le_mul_left _ mid
      _ = _ := by ring
    exact done 3 7 5 (by decide) ip jg mid
  have wide : 4*(p*c) ≤ m := calc
    _ = p*(4*c) := by ring
    _ ≤ B^3*B^2 := Nat.mul_le_mul ip hc
    _ = B^5 := by ring
    _ ≤ _ := le_of_not_ge mid
  have jg : g ≤ B^2 := by
    simpa only [one_mul] using large_residue hm h hd hg hi wide
  have km : m ≤ B^10 := calc
    _ ≤ B^2*(B^3)^2*B^2 := hm'.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ip 2)) jg)
    _ = _ := by ring
  exact done 3 2 10 (by decide) ip jg km

def box (A W I c : ℕ) : Prop :=
  A*W ≤ I+c*(A+W) ∧ A ≤ I+c*W ∧ W ≤ I+c*A

lemma residual_box {A W a b I c v : ℕ} (hA : 0 < A) (hW : 0 < W)
    (ha : a+v ≤ c) (hb : b+v ≤ c) (pos : 0 < I+v)
    (dv : A*W ∣ I+a*A+b*W+v) : box A W I c := by
  have xa : a*A+v ≤ c*A := by
    linarith only [Nat.mul_le_mul_right A ha,Nat.le_mul_of_pos_right v hA]
  have xb : b*W+v ≤ c*W := by
    linarith only [Nat.mul_le_mul_right W hb,Nat.le_mul_of_pos_right v hW]
  refine ⟨?_,?_,?_⟩
  · have := Nat.le_of_dvd (by omega : 0 < I+a*A+b*W+v) dv
    rw [mul_add]
    omega
  · have x := dvd_trans (dvd_mul_right A W) dv
    rw [show I+a*A+b*W+v=a*A+(I+b*W+v) by ring] at x
    have := Nat.le_of_dvd (by omega : 0 < I+b*W+v)
      ((Nat.dvd_add_right (dvd_mul_left A a)).mp x)
    omega
  · have x := dvd_trans (dvd_mul_left W A) dv
    rw [show I+a*A+b*W+v=b*W+(I+a*A+v) by ring] at x
    have := Nat.le_of_dvd (by omega : 0 < I+a*A+v)
      ((Nat.dvd_add_right (dvd_mul_left W b)).mp x)
    omega

lemma residual_order {A W I c : ℕ} (h : box A W I c) :
    max A W*min A W ≤ I+c*(max A W+min A W) ∧ max A W ≤ I+c*min A W := by
  rcases le_total A W with e|e
  · rw [max_eq_right e,min_eq_left e,mul_comm W,add_comm W]
    exact ⟨h.1,h.2.2⟩
  rw [max_eq_left e,min_eq_right e]
  exact ⟨h.1,h.2.1⟩

lemma bound_boxes {A W I J F C B p g c d R : ℕ}
    (hA : 0 < A) (hW : 0 < W) (hb : 1 ≤ B)
    (hc : 4*c ≤ B^2) (hd : 2*d ≤ B^2) (hR : R ≤ 2*p^2*g)
    (hI : I=d*F) (hJ : J=d*C) (hf : box A W I c) (hg : box A W J (p*c))
    (hr : box A W 0 (R*c)) (hp : p*F ≤ B*(A*W)) (hC : g*C ≤ A*W) :
    max A W ≤ B^20 := by
  subst I J
  obtain ⟨f,f'⟩ := residual_order hf
  obtain ⟨k,k'⟩ := residual_order hg
  obtain ⟨s,s'⟩ := residual_order hr
  rw [zero_add] at s s'
  have step : 2*(R*c) ≤ B^2*p^2*g := by
    linarith only [Nat.mul_le_mul_right (p^2*g) hc,Nat.mul_le_mul_right c hR]
  have r : min A W ≤ max A W := (min_le_left A W).trans (le_max_left A W)
  have ee : A*W=max A W*min A W := by
    rcases le_total A W with e|e
    · rw [max_eq_right e,min_eq_left e,mul_comm A]
    rw [max_eq_left e,min_eq_right e]
  rw [ee] at hp hC
  refine two_residues hb (lt_min hA hW) r hc hd f f' hp k k' hC ?_ ?_
  · apply Nat.le_of_mul_le_mul_left _ (hA.trans_le (le_max_left A W))
    linarith only [s,Nat.mul_le_mul_left (R*c) r,Nat.mul_le_mul_left (max A W) step]
  exact s'.trans (Nat.mul_le_mul_right _ (by omega))

lemma multiple_drop {M u v z : ℕ} (h : u+v*M=z*M) : M ∣ u :=
  (Nat.dvd_add_left (dvd_mul_left M v)).mp (by rw [h];exact dvd_mul_left M z : M ∣ u+v*M)

lemma positive_boxes {A W a b X D J F C P p c : ℕ}
    (hA : 0 < A) (hW : 0 < W) (hp : 0 < p) (ha : a+1 ≤ c) (hb : b+1 ≤ c)
    (hx : D*X=J*(A*W)+a*A+b*W+1)
    (hf : F+X=P*(A*W)) (hC : C+P*(A*W)=p*F) :
    box A W (D*F) c ∧ box A W (D*C) (p*c) := by
  constructor
  · apply residual_box (a:=a) (b:=b) (v:=1) hA hW ha hb (by omega)
    apply multiple_drop (v:=J) (z:=D*P)
    linarith only [hx,congrArg (fun z : ℕ => D*z) hf]
  have la : p*a+p ≤ p*c := by simpa [mul_add] using Nat.mul_le_mul_left p ha
  have lb : p*b+p ≤ p*c := by simpa [mul_add] using Nat.mul_le_mul_left p hb
  apply residual_box (a:=p*a) (b:=p*b) (v:=p) hA hW la lb (by omega)
  apply multiple_drop (v:=p*J+D*P) (z:=D*P*p)
  linarith only [congrArg (fun z : ℕ => p*z) hx,
    congrArg (fun z : ℕ => D*p*z) hf,congrArg (fun z : ℕ => D*z) hC]

lemma threshold_box {A W a b X Y d D J R r T w c : ℕ}
    (hA : 0 < A) (hW : 0 < W) (hr : 0 < R)
    (ha : a+1 ≤ c) (hb : b+1 ≤ c) (hw : 1 ≤ w)
    (la : r*d ≤ R*a) (lb : r*d*w ≤ R*b)
    (hx : D*X=J*(A*W)+a*A+b*W+1)
    (hy : D*Y+d*A+d*w*W=d*w*(A*W)+d)
    (hs : R*X+r*Y=T*(A*W)) :
    box A W 0 (R*c) := by
  obtain ⟨i,u⟩ := Nat.exists_eq_add_of_le la
  obtain ⟨j,v⟩ := Nat.exists_eq_add_of_le lb
  have e : i+(R+r*d) ≤ R*c := by linarith only [u,Nat.mul_le_mul_left R ha]
  have f : j+(R+r*d) ≤ R*c := by
    linarith only [v,Nat.mul_le_mul_left R hb,Nat.le_mul_of_pos_right (r*d) hw]
  apply residual_box (a:=i) (b:=j) (v:=R+r*d) hA hW e f (by omega)
  apply multiple_drop (v:=R*J+r*d*w) (z:=D*T)
  linarith only [congrArg (fun z : ℕ => R*z) hx,congrArg (fun z : ℕ => r*z) hy,
    congrArg (fun z : ℕ => D*z) hs,congrArg (fun z : ℕ => z*A) u,
    congrArg (fun z : ℕ => z*W) v]

lemma four_values {k j b : ℕ} (hk : 0 < k) (hb : 3 ≤ b) :
    let A := 2^(k+1)
    let W := b^j
    let d := b-1
    let v := (j+1)*d-1
    let X := moment 2 (k+1)*moment b (j+1)
    let Y := geom 2 (k+1)*geom b (j+1)
    let Z := scale 2 k*scale b j
    d^2*X=(k*(b*v))*(A*W)+k*A+b*v*W+1 ∧
    d^2*Y+d*A+d*b*W=d*b*(A*W)+d ∧
    2*Z=(k+1)*(j+1)*(A*W) ∧ Y ≤ 2*(A*W) := by
  dsimp only
  have b2 : 2 ≤ b := by omega
  obtain ⟨x,y⟩ := closed b2 j
  obtain ⟨a,c,_⟩ := dyad hk
  have m : moment 2 (k+1) = k*2^(k+1)+1 := by
    unfold scale at a
    rw [pow_succ'] at c ⊢
    linarith only [a,c]
  refine ⟨?_,?_,?_,?_⟩
  · rw [m,mul_left_comm,x]
    ring
  · linarith only [congrArg (fun z : ℕ => geom 2 (k+1)*z) y,
      congrArg (fun z : ℕ => (b-1)*b*b^j*z) c,congrArg (fun z : ℕ => (b-1)*z) c]
  · rw [pow_succ',scale,scale]
    ring
  have w : geom b (j+1) ≤ 2*b^j := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b-1)
    linarith only [(telescoping b2 j).1,Nat.mul_le_mul_right (b^j) (show b ≤ 2*(b-1) by omega)]
  have l : geom 2 (k+1) ≤ 2^(k+1) := by omega
  exact (Nat.mul_le_mul l w).trans_eq (by ring)

lemma clean_threshold {X Y Z p g : ℕ} (hp : 3 ≤ p) (pg : p ≤ p*g)
    (sat : p*(p*g*(p-1)-1)*(X*2)+p*(p-1)*Y=2*(p*g*(p-1)^2)*(Z*2)) :
    2*(p*g*(p-1)-1)*X+(p-1)*Y=2*g*(p-1)^2*(2*Z) ∧
    (p-1)*(p-1) ≤ 2*(p*g*(p-1)-1) ∧
    2*(p*g*(p-1)-1) ≤ 2*p^2*g := by
  have bot : (p-1+1)*(p-1) ≤ p*g*(p-1) :=
    Nat.mul_le_mul_right _ (by omega)
  have top := Nat.mul_le_mul_left (p*g) (show p-1 ≤ p by omega)
  have u := Nat.sub_add_cancel (show 1 ≤ p*g*(p-1) by
    have := Nat.mul_pos (show 0 < p*g by omega) (show 0 < p-1 by omega)
    omega)
  refine ⟨?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
    linarith only [sat]
  · linarith only [bot,u,show 1 ≤ p-1 by omega,Nat.zero_le ((p-1)^2)]
  linarith only [top,u]

lemma exact_residue {X Y U p g : ℕ} (hp : 3 ≤ p) (pg : p ≤ p*g)
    (low : p*X < (p-1)*U) (sm : X < U)
    (sat : 2*(p*g*(p-1)-1)*X+(p-1)*Y=2*g*(p-1)^2*U) :
    ∃ F C : ℕ, 0 < F ∧ 0 < C ∧ F+X=U ∧ C+U=p*F ∧
      2*g*(p-1)*C+2*X=(p-1)*Y ∧ 2*C ≤ Y ∧ 2*(g*C) ≤ Y := by
  obtain ⟨F,u⟩ := Nat.exists_eq_add_of_le sm.le
  have a : U < p*F := by
    linarith only [low,congrArg (fun z : ℕ => z*U) (Nat.sub_add_cancel (by omega : 1 ≤ p)),
      congrArg (fun z : ℕ => p*z) u]
  obtain ⟨C,c⟩ := Nat.exists_eq_add_of_le a.le
  have gp : 0 < g := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at pg;omega)
  have pos : 0 < p*g*(p-1) := by
    have : 0 < p-1 := by omega
    positivity
  have h : 2*g*(p-1)*C+2*X=(p-1)*Y := by
    linarith only [sat,congrArg (fun z : ℕ => 2*g*(p-1)*z) c,
      congrArg (fun z : ℕ => 2*g*(p-1)*p*z) u,
      congrArg (fun z : ℕ => 2*g*(p-1)*U*z) (Nat.sub_add_cancel (by omega : 1 ≤ p)),
      congrArg (fun z : ℕ => 2*z*X) (Nat.sub_add_cancel pos)]
  have w : 2*(g*C) ≤ Y := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p-1)
    linarith only [h,Nat.zero_le X]
  have z := Nat.le_mul_of_pos_left C gp
  exact ⟨F,C,by omega,by omega,by omega,by omega,h,by omega,w⟩

lemma four_coefficients {k b j p : ℕ} (hb : 3 ≤ b)
    (kb : b ≤ k+1) (cp : (k+1)*(j+1) < p) :
    let d := b-1
    let P := (k+1)*(j+1)
    let v := (j+1)*d-1
    k+1 ≤ P^2 ∧ b*v+1 ≤ P^2 ∧ 2*d^2 ≤ (2*P)^2 ∧
    1 ≤ v ∧ d ≤ p-1 ∧ 3 ≤ p := by
  dsimp only
  have t : k+1 ≤ (k+1)*(j+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
  have f := Nat.le_self_pow (n:=2) (by decide) ((k+1)*(j+1))
  have g : (b-1)^2 ≤ ((k+1)*(j+1))^2 := Nat.pow_le_pow_left (by omega) _
  have s : 2 ≤ (j+1)*(b-1) := le_trans (by omega : 2 ≤ b-1)
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
  refine ⟨le_trans t f,?_,by nlinarith only [g,Nat.zero_le (((k+1)*(j+1))^2)],by omega,
    by omega,by omega⟩
  have w : (j+1)*(b-1)-1 < (k+1)*(j+1) := by
    have := Nat.mul_le_mul_left (j+1) (show b-1 ≤ k+1 by omega)
    rw [mul_comm (j+1) (k+1)] at this
    omega
  rw [sq]
  exact Nat.mul_lt_mul_of_le_of_lt (by omega) w (by omega)

lemma sparse_height {k b j p h : ℕ} (exc : exception k b j p h) :
    max (2^(k+1)) (b^j) ≤ (2*((k+1)*(j+1)))^20 := by
  obtain ⟨hk,_,hb,_,_,kb,cp,⟨g,rfl⟩,pg,_,low,sm,_,sat⟩ := exc
  let P := (k+1)*(j+1)
  let A := 2^(k+1)
  let W := b^j
  let X := moment 2 (k+1)*moment b (j+1)
  let Y := geom 2 (k+1)*geom b (j+1)
  let Z := scale 2 k*scale b j
  let d := b-1
  let v := (j+1)*d-1
  let R := 2*(p*g*(p-1)-1)
  have a : 0 < A := by unfold A;positivity
  have w : 0 < W := by unfold W;positivity
  have u : 0 < P := by unfold P;positivity
  obtain ⟨atop,btop,ds,sv,db,p3⟩ := four_coefficients hb kb cp
  obtain ⟨xx,yy,zz,yb⟩ := four_values (j:=j) hk hb
  obtain ⟨hs,bot,top⟩ := clean_threshold p3 pg sat
  rw [mul_comm 2 (p-1),mul_assoc (p-1)] at low
  obtain ⟨F,C,_,_,ff,cc,_,cf,cg⟩ := exact_residue p3 pg low sm hs
  rw [zz] at ff cc hs
  obtain ⟨sf,sg⟩ := positive_boxes a w (by omega : 0 < p) atop btop xx ff cc
  have rd : (p-1)*d ≤ R := (Nat.mul_le_mul_left _ db).trans bot
  have la : (p-1)*d ≤ R*k := rd.trans (Nat.le_mul_of_pos_right _ hk)
  have lb : (p-1)*d*b ≤ R*(b*v) := calc
    _ ≤ R*b := Nat.mul_le_mul_right _ rd
    _ ≤ _ := Nat.mul_le_mul_left R (Nat.le_mul_of_pos_right _ sv)
  have r : 0 < R := lt_of_lt_of_le (Nat.mul_pos (by omega : 0 < p-1) (by omega : 0 < p-1)) bot
  rw [← mul_assoc (2*g*(p-1)^2) ((k+1)*(j+1))] at hs
  have ht := threshold_box a w r atop btop (by omega : 1 ≤ b) la lb xx yy hs
  have big : A*W ≤ P*(A*W) := Nat.le_mul_of_pos_left _ u
  change Y ≤ 2*(A*W) at yb
  change 2*C ≤ Y at cf
  change 2*(g*C) ≤ Y at cg
  change C+P*(A*W)=p*F at cc
  have hi : p*F ≤ 2*P*(A*W) := by rw [mul_assoc];omega
  have hg : g*C ≤ A*W := by linarith only [cg,yb]
  have hc : 4*P^2 ≤ (2*P)^2 := by simp only [mul_pow,show (2:ℕ)^2=4 by decide,le_refl]
  exact bound_boxes (F:=F) (C:=C) (d:=d^2) a w (by omega : 1 ≤ 2*P) hc ds top
    rfl rfl sf sg ht hi hg

lemma too_large {n : ℕ} (hn : 384 ≤ n) : (4*n^2)^20 < 2^n := by
  rw [mul_pow,← pow_mul]
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have step : (n+1)^40 ≤ n^40*2 := by
      have u := Nat.pow_le_pow_left (show 384*(n+1) ≤ 385*n by omega) 40
      rw [mul_pow,mul_pow] at u
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (384:ℕ)^40)
      exact u.trans (by
        rw [mul_comm (n^40) 2,← mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide))
    rw [pow_succ 2 n]
    exact (Nat.mul_le_mul_left (4^20) step).trans_lt
      (by rw [← mul_assoc];exact Nat.mul_lt_mul_of_pos_right ih (by decide))

lemma exponent_window {k b j p h : ℕ} (exc : exception k b j p h) :
    k+1 < 384 ∧ j < 384 := by
  have ht := sparse_height exc
  obtain ⟨_,_,hb,_,_,_,_,_⟩ := exc
  let n := max (k+1) j
  have t : k+1 ≤ n := le_max_left _ _
  have s : j ≤ n := le_max_right _ _
  have cap : 2^n ≤ max (2^(k+1)) (b^j) := by
    rcases le_total j (k+1) with a|a
    · unfold n;rw [max_eq_left a];exact le_max_left _ _
    unfold n
    rw [max_eq_right a]
    exact (Nat.pow_le_pow_left (by omega : 2 ≤ b) j).trans (le_max_right _ _)
  have f : 2*((k+1)*(j+1)) ≤ 4*n^2 := by
    have := Nat.mul_le_mul t (show j+1 ≤ 2*n by omega)
    linarith only [this]
  have low := (cap.trans ht).trans (Nat.pow_le_pow_left f 20)
  have : n < 384 := lt_of_not_ge (fun v => (not_lt.mpr low) (too_large v))
  omega

lemma thin_length {b j l : ℕ} (hb : 3 ≤ b) (hj : 0 < j)
    (lo : l*moment b j < geom b (j+1)) :
    l*j ≤ b+1 := by
  have h : j*b^j ≤ b*moment b j := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    unfold moment
    rw [sum_range_succ,pow_succ]
    linarith only [Nat.zero_le (b*∑ x ∈ range i, b^x*(x+1))]
  have e := (telescoping (p:=b) (by omega) j).1
  have f : (l*j)*(b-1) < b*b := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b^j)
    linarith only [Nat.mul_le_mul_left ((b-1)*l) h,
      Nat.mul_lt_mul_of_pos_left lo (show 0<(b-1)*b by
        have : 0 < b-1 := by omega
        positivity),congrArg (fun z : ℕ => b*z) e,Nat.zero_le b]
  by_contra! h
  have := Nat.mul_le_mul_right (b-1) (show b+2 ≤ l*j by omega)
  linarith only [this,hb,f,congrArg (fun z : ℕ => (b+2)*z)
    (Nat.sub_add_cancel (by omega : 1 ≤ b))]

lemma thin_exception {k b j p h : ℕ} (exc : exception k b j p h) :
    k+1-b ≤ (b+1)/j := by
  obtain ⟨hk,hj,hb,_,_,kb,_,_,_,_,_,lo,_,_⟩ := exc
  apply (Nat.le_div_iff_mul_le hj).mpr
  apply thin_length hb hj
  obtain ⟨_,c,_⟩ := dyad hk
  have a := dyadic_identity (j:=j) (show 2 ≤ b by omega) hk
  apply Nat.lt_of_mul_lt_mul_left (a:=geom 2 (k+1))
  linarith only [lo,a,congrArg (fun z : ℕ => (k+1)*z*moment b j) c,
    congrArg (fun z : ℕ => geom 2 (k+1)*z*moment b j) (Nat.sub_add_cancel kb),
    Nat.zero_le ((k+1)*moment b j)]

def scan (x n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive:=fun _ => Bool) true (fun i r => f (x+i) && r) n

lemma scan_true {x n : ℕ} {f : ℕ → Bool} (h : scan x n f=true) :
    ∀ m ∈ List.range' x n, f m = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (f (x+n) && scan x n f)=true at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    intro m hm
    obtain ⟨i,hi,r⟩ := List.mem_range'.mp hm
    by_cases v : i=n
    · rwa [show m=x+n by omega]
    exact ih b _ (List.mem_range'.mpr ⟨i,by omega,r⟩)

/- A kernel check of the integer conditions. The length of the interval
   for p is governed by Y/(2*F), independently of h and q. -/
def noMiddlePrime (X Y U : ℕ) : Bool :=
  let F := U-X
  let L := U/F
  let H := (2*U+Y)/(2*F)
  F == 0 || decide (Y ≤ 2*F) ||
    scan (L+1) (H-L) fun p =>
      let r := p-1
      2*X%r != 0 || decide (r*Y ≤ 2*X) || (r*Y-2*X)%(2*r*(p*F-U)) != 0

def checkPower (b j : ℕ) : Bool :=
  let W := b^j
  let d := b-1
  let T := b+(b+1)/j
  let cap := (2*(T*(j+1)))^20
  decide (cap < W) || decide (cap < 2^b) ||
    scan b ((b+1)/j+1) fun t =>
      let A := 2^t
      let X := ((t-1)*A+1)*((b*W*((j+1)*d-1)+1)/(d^2))
      let Y := (A-1)*((b*W-1)/d)
      let U := t*(j+1)*(A*W)
      noMiddlePrime X Y U

def screened (b : ℕ) : Bool :=
  (List.range' 3 9 2).all fun d => decide (b ≤ d) || b%d != 0

def clearRange (x n : ℕ) : Bool :=
  (List.range' x n 2).all fun b =>
    !(screened b) || scan 1 383 (checkPower b)

lemma clearJoin {x m n : ℕ} (a : clearRange x m = true)
    (b : clearRange (x+2*m) n = true) : clearRange x (m+n) = true := by
  unfold clearRange at *
  rw [← List.range'_append,List.all_append,a,b]
  rfl

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear0 : clearRange 3 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear1 : clearRange 25 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear2 : clearRange 47 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear3 : clearRange 69 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear4 : clearRange 91 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear5 : clearRange 113 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear6 : clearRange 135 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear7 : clearRange 157 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear8 : clearRange 179 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear9 : clearRange 201 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear10 : clearRange 223 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear11 : clearRange 245 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear12 : clearRange 267 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear13 : clearRange 289 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear14 : clearRange 311 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear15 : clearRange 333 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear16 : clearRange 355 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 20000 in
lemma clear17 : clearRange 377 4 = true := by decide +kernel

lemma clearAll : clearRange 3 191 = true :=
  (clearJoin (n:=92) (clearJoin (n:=55) (clearJoin (n:=22) (clearJoin (n:=11) clear0 clear1) (clearJoin (n:=11) clear2 clear3)) (clearJoin (n:=33) (clearJoin (n:=11) clear4 clear5) (clearJoin (n:=22) clear6 (clearJoin (n:=11) clear7 clear8)))) (clearJoin (n:=48) (clearJoin (n:=22) (clearJoin (n:=11) clear9 clear10) (clearJoin (n:=11) clear11 clear12)) (clearJoin (n:=26) (clearJoin (n:=11) clear13 clear14) (clearJoin (n:=15) clear15 (clearJoin (n:=4) clear16 clear17)))))

lemma screened_prime {b : ℕ} (pb : Nat.Prime b) : screened b=true := by
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨i,_,r⟩ := List.mem_range'.mp hd
  simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
  by_cases z : b ≤ d
  · exact Or.inl z
  right
  intro e
  have := (Nat.dvd_prime pb).mp (Nat.dvd_of_mod_eq_zero e)
  omega

lemma scan_all {b j : ℕ} (pb : Nat.Prime b) (hb : 3 ≤ b) (bb : b < 384)
    (hj : 0 < j) (bj : j < 384) : checkPower b j=true := by
  have odd := pb.eq_two_or_odd.resolve_left (by omega)
  have mem : b ∈ List.range' 3 191 2 := List.mem_range'.mpr ⟨(b-3)/2,by omega,by omega⟩
  have t := List.all_eq_true.mp clearAll b mem
  rw [screened_prime pb] at t
  change scan 1 383 (checkPower b) = true at t
  exact scan_true t j (List.mem_range'.mpr ⟨j-1,by omega,by omega⟩)

lemma no_factorization {X Y U F C p g : ℕ}
    (fp : 0 < F) (cp : 0 < C) (pu : 1 < p) (gp : 0 < g)
    (ff : F+X=U) (cc : C+U=p*F) (sf : 2*F < Y)
    (eq : 2*g*(p-1)*C+2*X=(p-1)*Y) (cy : 2*C ≤ Y)
    (test : noMiddlePrime X Y U=true) : False := by
  have lt := (Nat.div_lt_iff_lt_mul fp).mpr (show U < p*F by omega)
  have le : p ≤ (2*U+Y)/(2*F) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*F)).mpr
    linarith only [cc,cy]
  have mp : p ∈ List.range' (U/F+1) ((2*U+Y)/(2*F)-U/F) :=
    List.mem_range'.mpr ⟨p-(U/F+1),by omega,by omega⟩
  unfold noMiddlePrime at test
  dsimp only at test
  rw [show U-X=F by omega,beq_eq_false_iff_ne.mpr fp.ne',decide_eq_false
    (not_le.mpr sf),Bool.false_or,Bool.false_or] at test
  have z := scan_true test p mp
  simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at z
  have dv : p-1 ∣ 2*X := by
    have d : p-1 ∣ 2*g*(p-1)*C := by exact ⟨2*g*C,by ring⟩
    exact (Nat.dvd_add_right d).mp (by rw [eq];exact dvd_mul_right (p-1) Y : p-1 ∣ 2*g*(p-1)*C+2*X)
  have pos : 0 < 2*g*(p-1)*C := by
    have : 0 < p-1 := by omega
    positivity
  have dvd : 2*(p-1)*(p*F-U) ∣ (p-1)*Y-2*X := by
    rw [show p*F-U=C by omega,show (p-1)*Y-2*X=2*g*(p-1)*C by omega]
    exact ⟨g,by ring⟩
  exact z.elim (fun t => t.elim (fun e => e (Nat.mod_eq_zero_of_dvd dv))
    (fun e => by omega)) (fun e => e (Nat.mod_eq_zero_of_dvd dvd))

lemma row_values {k j b : ℕ} (hk : 0 < k) (hb : 3 ≤ b) :
    let A := 2^(k+1)
    let W := b^j
    let d := b-1
    ((k+1-1)*A+1)*((b*W*((j+1)*d-1)+1)/(d^2))=moment 2 (k+1)*moment b (j+1) ∧
    (A-1)*((b*W-1)/d)=geom 2 (k+1)*geom b (j+1) ∧
    (k+1)*(j+1)*(A*W)=2*(scale 2 k*scale b j) := by
  dsimp only
  have b2 : 2 ≤ b := by omega
  obtain ⟨x,_⟩ := closed b2 j
  have z := (telescoping b2 j).1
  obtain ⟨a,c,_⟩ := dyad hk
  have m : moment 2 (k+1) = k*2^(k+1)+1 := by
    unfold scale at a
    rw [pow_succ'] at c ⊢
    linarith only [a,c]
  have d : 0 < b-1 := by omega
  have e : b*b^j*((j+1)*(b-1)-1)+1=(b-1)^2*moment b (j+1) := by
    linarith only [x]
  have f : b*b^j-1=(b-1)*geom b (j+1) := by omega
  rw [e,f,Nat.mul_div_cancel_left _ (pow_pos d 2),Nat.mul_div_cancel_left _ d,
    show 2^(k+1)-1=geom 2 (k+1) by omega,m]
  exact ⟨rfl,rfl,(four_values hk hb).2.2.1.symm⟩

lemma eliminate_exception {k b j p h : ℕ} (exc : exception k b j p h) : False := by
  have ⟨tt,bj⟩ := exponent_window exc
  have hgt := sparse_height exc
  have thin := thin_exception exc
  obtain ⟨hk,hj,hb,pb,pp,kb,room,⟨g,rfl⟩,pg,_,low,sm,high,sat⟩ := exc
  have t := scan_all pb hb (by omega) hj bj
  have mt : k+1 ∈ List.range' b ((b+1)/j+1) :=
    List.mem_range'.mpr ⟨k+1-b,by omega,by omega⟩
  let cap := (2*((b+(b+1)/j)*(j+1)))^20
  have lim : max (2^(k+1)) (b^j) ≤ cap :=
    hgt.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (by omega : k+1 ≤ b+(b+1)/j))) 20)
  have w : ¬ cap < b^j := not_lt.mpr ((le_max_right _ _).trans lim)
  have a : ¬ cap < 2^b := not_lt.mpr ((Nat.pow_le_pow_right (by decide : 0 < 2) kb).trans
    ((le_max_left _ _).trans lim))
  unfold checkPower at t
  dsimp only at t
  unfold cap at w a
  rw [decide_eq_false w,decide_eq_false a,Bool.false_or,Bool.false_or] at t
  have ck := scan_true t (k+1) mt
  obtain ⟨x,y,z⟩ := row_values (j:=j) hk hb
  rw [x,y,z] at ck
  have p3 : 3 ≤ p := by
    exact (hb.trans kb).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos j)).trans room.le)
  obtain ⟨hs,_,_⟩ := clean_threshold p3 pg sat
  rw [mul_comm 2 (p-1),mul_assoc (p-1)] at low
  obtain ⟨F,C,fp,cp,ff,cc,eq,cy,_⟩ := exact_residue p3 pg low sm hs
  have gp : 0 < g := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at pg;omega)
  exact no_factorization fp cp pp.one_lt gp ff cc (by omega) eq cy ck

lemma ordered_four {s : Finset ℕ} (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) :
    ∃ b ∈ s, ∃ p ∈ s, ∃ q ∈ s, 3 ≤ b ∧ b < p ∧ p < q ∧
      ∀ f : ℕ → ℕ, (∏ i ∈ s, f i) = (f 2*f b)*f p*f q := by
  let l := s.erase 2
  have hc : l.card=3 := by unfold l;rw [card_erase_of_mem two,hs]
  obtain ⟨b,hb,lo⟩ := l.exists_min_image id (card_pos.mp (by omega))
  have b3 : 3 ≤ b := by
    have := (pr _ (mem_of_mem_erase hb)).two_le
    have n := (mem_erase.mp hb).1
    omega
  have h : (l.erase b).card=2 := by rw [card_erase_of_mem hb,hc]
  have lt (i : ℕ) (u : i ∈ l.erase b) : b < i :=
    lt_of_le_of_ne (lo i (mem_of_mem_erase u)) (Ne.symm (mem_erase.mp u).1)
  have pick : ∃ p q : ℕ, p < q ∧ l.erase b={p,q} := by
    obtain ⟨x,y,n,pair⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne n with u|u
    · exact ⟨x,y,u,pair⟩
    exact ⟨y,x,u,pair.trans (pair_comm _ _)⟩
  obtain ⟨p,q,pq,pair⟩ := pick
  have hp : p ∈ l.erase b := by simp [pair]
  have hq : q ∈ l.erase b := by simp [pair]
  have sub : l.erase b ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  refine ⟨b,mem_of_mem_erase hb,p,sub hp,q,sub hq,b3,lt p hp,pq,?_⟩
  intro f
  have nd : p ∉ ({q} : Finset ℕ) := by simpa only [mem_singleton] using pq.ne
  rw [← mul_prod_erase s f two,← mul_prod_erase l f hb,pair,prod_insert nd,prod_singleton]
  ring

lemma four_ordinary {s : Finset ℕ} {e : ℕ → ℕ} (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    {t : ℕ} (ht : ∃ i ∈ s, t ≤ i^(e i)) : ¬ saturated s e t := by
  obtain ⟨b,hb,_,_,_,_,b3,_⟩ := ordered_four hs two pr
  intro a
  obtain ⟨_,_,_,_,_,_,_,_,exc,_⟩ := four_exception hs two pr he ⟨b,hb,b3⟩ ht eq a
  exact eliminate_exception exc

lemma four_product {s : Finset ℕ} {e : ℕ → ℕ} (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e) :
    (∏ i ∈ s, i^(e i)) ≤ (12*(∏ i ∈ s, (e i+1)))^432 := by
  have sp : 0 < s.card := by omega
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun i => i^(e i)) (card_pos.mp sp)
  have hp (i : ℕ) (u : i ∈ s) := (pr i u).two_le
  have pre := cost_prefix_size (u:=j^(e j)+1) hp he sp eq
    (fun _ lt => four_ordinary hs two pr he eq ⟨j,hj,Nat.le_of_lt_succ lt⟩)
  have full : s.filter (fun i => i^(e i) < j^(e j)+1) = s :=
    filter_true_of_mem fun i hi => Nat.lt_succ_of_le (hmax i hi)
  rw [full,single_cost s two,hs] at pre
  simpa only [show (3:ℕ)*4=12 by decide,show (2:ℕ)*6^(4-1)=432 by decide] using pre

lemma four_mean {a b c d N : ℕ} (h : a+b+c+d ≤ 4*N) :
    a*b*c*d ≤ N^4 := by
  have two (x y : ℕ) : 4*x*y ≤ (x+y)^2 := by
    rcases le_total x y with q|q
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le q
      linarith only [Nat.zero_le (i^2)]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le q
    linarith only [Nat.zero_le (i^2)]
  have sum : (a+b)*(c+d) ≤ (2*N)^2 := by
    have e : (a+b+(c+d))^2 ≤ (4*N)^2 := Nat.pow_le_pow_left (by omega) _
    linarith only [two (a+b) (c+d),e]
  linarith only [Nat.mul_le_mul (two a b) (two c d),Nat.pow_le_pow_left sum 2]

lemma four_divisors {b p q k j i f n : ℕ} (hb : 3 ≤ b) (hp : 5 ≤ p) (hq : 7 ≤ q)
    (hn : 2^k*b^j*p^i*q^f=n) :
    198*(12*((k+1)*(j+1)*(i+1)*(f+1))) ≤ (Nat.log 2 n+9)^4 := by
  have exp (a x y z : ℕ) (u : 2^x ≤ a^y) : 2^(x*z) ≤ (a^z)^y := by
    rw [pow_mul,← pow_mul a,mul_comm z y,pow_mul]
    exact Nat.pow_le_pow_left u z
  have v : 2^(4*k+6*j+9*i+11*f) ≤ n^4 := by
    rw [← hn,pow_add,pow_add,pow_add,mul_pow,mul_pow,mul_pow]
    refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (exp 2 4 4 k le_rfl)
      (exp b 6 4 j ?_)) (exp p 9 4 i ?_)) (exp q 11 4 f ?_)
    · exact le_trans (by decide : 2^6 ≤ (3:ℕ)^4) (Nat.pow_le_pow_left hb 4)
    · exact le_trans (by decide : 2^9 ≤ (5:ℕ)^4) (Nat.pow_le_pow_left hp 4)
    exact le_trans (by decide : 2^11 ≤ (7:ℕ)^4) (Nat.pow_le_pow_left hq 4)
  have w : n^4 < 2^((Nat.log 2 n+1)*4) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
  have z : 4*k+6*j+9*i+11*f < (Nat.log 2 n+1)*4 :=
    lt_of_not_ge fun a => (not_le.mpr (v.trans_lt w)) (Nat.pow_le_pow_right (by decide) a)
  have c := four_mean (a:=4*(k+1)) (b:=6*(j+1)) (c:=9*(i+1)) (d:=11*(f+1))
    (N:=Nat.log 2 n+9) (by omega)
  linarith only [c]

lemma bootstrap_four {n τ L j : ℕ} (hn : 0 < n) (hu : n ≤ (12*τ)^432)
    (ht : 198*(12*τ) ≤ (Nat.log 2 n+9)^4) (hL : Nat.log 2 n+1 ≤ L)
    (step : ((L+9)^4)^4 < 198^4*2^j) :
    Nat.log 2 n+1 ≤ j*108 := by
  have t := ht.trans (Nat.pow_le_pow_left (by omega : Nat.log 2 n+9 ≤ L+9) 4)
  have s := (Nat.pow_le_pow_left t 4).trans_lt step
  rw [mul_pow 198] at s
  have low := Nat.lt_of_mul_lt_mul_left s
  apply Nat.log_lt_of_lt_pow hn.ne'
  rw [pow_mul]
  exact hu.trans_lt (by
    rw [show (432:ℕ)=4*108 by decide,pow_mul]
    exact Nat.pow_lt_pow_left low (by decide))

lemma four_bits {n τ : ℕ} (hn : 0 < n) (hu : n ≤ (12*τ)^432)
    (ht : 198*(12*τ) ≤ (Nat.log 2 n+9)^4) (h0 : Nat.log 2 n+1 ≤ 62208) :
    Nat.log 2 n+1 ≤ 21600 := by
  have h1 := bootstrap_four (j:=228) hn hu ht h0 (by decide)
  have h2 := bootstrap_four (j:=203) hn hu ht h1 (by decide)
  have h3 := bootstrap_four (j:=201) hn hu ht h2 (by decide)
  exact bootstrap_four (j:=200) hn hu ht h3 (by decide)

lemma four_range {s : Finset ℕ} {e : ℕ → ℕ} (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e) :
    Nat.log 2 (∏ i ∈ s, i^(e i))+1 ≤ 21600 := by
  have hp (i : ℕ) (u : i ∈ s) := (pr i u).two_le
  have prod := four_product hs two pr he eq
  have pn := prod_power_pos (e:=e) hp
  have d := partial_tau (e:=e) hp hs.le
  have hprod : (∏ i ∈ s, i^(e i)) ≤ (3*4*(∏ i ∈ s, (e i+1)))^432 := by
    rw [show (3:ℕ)*4=12 by decide];exact prod
  have first := log_product (s:=4) (G:=432) pn (by decide) (by decide) d hprod
  have tau : 198*(12*(∏ i ∈ s, (e i+1))) ≤ (Nat.log 2 (∏ i ∈ s, i^(e i))+9)^4 := by
    obtain ⟨b,hb,p,hp',q,hq,b3,bp,pq,r⟩ := ordered_four hs two pr
    have pb := ((pr b hb).eq_two_or_odd).resolve_left (by omega)
    have pp := ((pr p hp').eq_two_or_odd).resolve_left (by omega)
    have qq := ((pr q hq).eq_two_or_odd).resolve_left (by omega)
    rw [r,r]
    exact four_divisors b3 (by omega : 5 ≤ p) (by omega : 7 ≤ q) rfl
  exact four_bits pn prod tau (by
    convert first using 1
    decide +kernel)

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem dyadic_four {n : ℕ} (hn : 0 < n) (two : 2 ∣ n) (hs : n.primeFactors.card=4)
    (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    n < 2^21600 ∧ n ≤ (12*(σ 0 n))^432 ∧
    ∀ t : ℕ, (∃ i ∈ n.primeFactors, t ≤ i^(n.factorization i)) →
      ¬saturated n.primeFactors n.factorization t := by
  have heq : exactSum n.primeFactors n.factorization := by
    have h := identity hn.ne' ha
    rw [← tau_product hn.ne',mul_assoc,← product_scale hn.ne'] at h
    exact h
  have prod := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have pr (i : ℕ) (u : i ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors u
  have he (i : ℕ) (u : i ∈ n.primeFactors) : 0 < n.factorization i :=
    (pr i u).factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors u)
  have m := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hn.ne'⟩
  have low := four_range hs m pr he heq
  have lim := four_product hs m pr he heq
  rw [prod] at low lim
  rw [← tau_product hn.ne'] at lim
  have sm : Nat.log 2 n < 21600 := low
  exact ⟨(Nat.log_lt_iff_lt_pow (b:=2) (x:=21600) (by decide) hn.ne').mp sm,lim,
    fun _ e => four_ordinary hs m pr he heq e⟩

lemma three_count {k m : ℕ} (hk : 0 < k) (hm : Odd m) (three : m.primeFactors.card=3) :
    0 < 2^k*m ∧ 2 ∣ 2^k*m ∧ (2^k*m).primeFactors.card=4 := by
  have two : 2 ∉ m.primeFactors := fun h =>
    (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
  refine ⟨mul_pos (Nat.two_pow_pos _) hm.pos,dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _,?_⟩
  rw [Nat.primeFactors_mul (by positivity) hm.pos.ne',
    Nat.primeFactors_prime_pow hk.ne' Nat.prime_two,singleton_union,card_insert_of_notMem two,three]

theorem three_odd {k m : ℕ} (hk : 0 < k) (hm : Odd m) (three : m.primeFactors.card=3)
    (ha : OeisA245212.a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    2^k*m < 2^21600 ∧ 2^k*m ≤ (12*(σ 0 (2^k*m)))^432 := by
  obtain ⟨hn,two,hs⟩ := three_count hk hm three
  have r := dyadic_four hn two hs ha
  exact ⟨r.1,r.2.1⟩

end EvenFour245212

/- Ordering, the dyadic residual, and a bound on the second odd prime. -/

namespace EvenFour245212
open Finset

open Finset

def fourTerm (k b j p i q f : ℕ) : Prop :=
  moment 2 (k+1)*moment b (j+1)*moment p (i+1)*moment q (f+1) +
  geom 2 (k+1)*geom b (j+1)*geom p (i+1)*geom q (f+1) =
  2*(scale 2 k*scale b j*scale p i*scale q f)

structure OrderedFour (k b j p i q f : ℕ) : Prop where
  kp : 0 < k
  jp : 0 < j
  ip : 0 < i
  fp : 0 < f
  b3 : 3 ≤ b
  bp : b < p
  pq : p < q
  pb : Nat.Prime b
  pp : Nat.Prime p
  qp : Nat.Prime q
  eq : fourTerm k b j p i q f

lemma order_source {s : Finset ℕ} {e : ℕ → ℕ} {b p q : ℕ}
    (_hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (mb : b ∈ s) (mp : p ∈ s) (mq : q ∈ s) (b3 : 3 ≤ b) (bp : b < p) (pq : p < q)
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ s, z x) = z 2*z b*z p*z q) :
    OrderedFour (e 2) b (e b) p (e p) q (e q) := by
  have pb := pr b mb
  have pp := pr p mp
  have qp := pr q mq
  have kp := he 2 two
  have jp := he b mb
  have ip := he p mp
  have fp := he q mq
  refine ⟨kp,jp,ip,fp,b3,bp,pq,pb,pp,qp,?_⟩
  · unfold exactSum at eq
    rw [sel,sel,sel] at eq
    exact eq

lemma expanded {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f) :
    let D := 2^(k+1)
    (k*D+1)*moment b (j+1)*moment p (i+1)*moment q (f+1) +
      (D-1)*geom b (j+1)*geom p (i+1)*geom q (f+1) =
      (k+1)*D*scale b j*scale p i*scale q f := by
  have eq := a.eq
  unfold fourTerm at eq
  have d := dyad a.kp
  have z : moment 2 (k+1)=k*2^(k+1)+1 := by
    have c := d.2.1
    have m := d.1
    unfold scale at m
    rw [pow_succ'] at c ⊢
    linarith only [c,m]
  have r : 2*scale 2 k=(k+1)*2^(k+1) := by unfold scale;rw [pow_succ'];ring
  rw [z,show geom 2 (k+1)=2^(k+1)-1 by have := d.2.1;omega] at eq
  dsimp only
  rw [eq,← r]
  ring

structure FourData (k b j p i q f : ℕ) : Prop where
  a : OrderedFour k b j p i q f
  jh : j < 21600
  ih : i < 21600
  fh : f < 21600

lemma data_source {s : Finset ℕ} {e : ℕ → ℕ} {b p q : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (mb : b ∈ s) (mp : p ∈ s) (mq : q ∈ s) (b3 : 3 ≤ b) (bp : b < p) (pq : p < q)
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ s, z x) = z 2*z b*z p*z q) :
    FourData (e 2) b (e b) p (e p) q (e q) := by
  have cap := four_range hs two pr he eq
  have lo (x : ℕ) (u : x ∈ s) : e x < 21600 := by
    have d : 2^(e x) ≤ ∏ i ∈ s, i^(e i) := by
      apply (Nat.pow_le_pow_left (pr _ u).two_le (e x)).trans
      rw [← mul_prod_erase _ _ u]
      exact Nat.le_mul_of_pos_right _ (prod_pos (fun i hi =>
        pow_pos (pr _ (mem_of_mem_erase hi)).pos _))
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) d
    omega
  refine ⟨order_source hs two pr he eq mb mp mq b3 bp pq sel,lo _ mb,lo _ mp,lo _ mq⟩

lemma dyadic_gap {k D U V R : ℕ} (kp : 0 < k) (dp : 0 < D)
    (gt : V < U) (eq : (k*D+1)*U+(D-1)*V=(k+1)*D*R) :
    D ∣ U-V ∧ D < 2*R := by
  have e : U-V+(k*U+V)*D=((k+1)*R)*D := by
    linarith only [eq,Nat.sub_add_cancel gt.le,congrArg (fun z : ℕ => z*V)
      (Nat.sub_add_cancel (show 1 ≤ D by omega))]
  have dvd := multiple_drop e
  have du := Nat.le_of_dvd (show 0 < U-V by omega) dvd
  have u : U < 2*R := by
    apply Nat.lt_of_mul_lt_mul_left (a:=k*D)
    linarith only [eq,Nat.mul_le_mul_right (D*R) kp,
      Nat.zero_le ((D-1)*V),show 0 < U by omega]
  exact ⟨dvd,by omega⟩

lemma high_bit {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f) :
    2^k < (j+1)*(i+1)*(f+1)*b^j*p^i*q^f := by
  let U := moment b (j+1)*moment p (i+1)*moment q (f+1)
  let V := geom b (j+1)*geom p (i+1)*geom q (f+1)
  let R := scale b j*scale p i*scale q f
  have bp := scale_pos a.pb.two_le j
  have pp := scale_pos a.pp.two_le i
  have qp := scale_pos a.qp.two_le f
  have mb := coarse a.pb.two_le a.jp
  have mp := coarse a.pp.two_le a.ip
  have mq := coarse a.qp.two_le a.fp
  have x : V ≤ R := Nat.mul_le_mul (Nat.mul_le_mul mb.2.2 mp.2.2) mq.2.2
  have y : R < U := Nat.mul_lt_mul_of_pos_right
    ((Nat.mul_lt_mul_of_pos_right mb.1 pp).trans_le
      (Nat.mul_le_mul_left _ mp.1.le)) qp |>.trans_le (Nat.mul_le_mul_left _ mq.1.le)
  have e : (k*2^(k+1)+1)*U+(2^(k+1)-1)*V=(k+1)*2^(k+1)*R := by
    unfold U V R
    linarith only [expanded a]
  have z := (dyadic_gap a.kp (Nat.two_pow_pos _) (x.trans_lt y) e).2
  rw [pow_succ'] at z
  unfold R scale at z
  linarith only [z]

lemma ratio_ceiling {p i a : ℕ} (a2 : 2 ≤ a) (ap : a ≤ p) (e : 0 < i) :
    (a-1)*moment p (i+1) ≤ a*scale p i ∧
    (a-1)*geom p (i+1) ≤ a*p^i := by
  have hp := a2.trans ap
  obtain ⟨g,m⟩ := telescoping hp i
  have t := coarse hp e
  have p1 := Nat.sub_add_cancel (by omega : 1 ≤ p)
  have a1 := Nat.sub_add_cancel (by omega : 1 ≤ a)
  have u := Nat.sub_add_cancel ap
  constructor
  · linarith only [m,Nat.zero_le (geom p (i+1)),Nat.mul_le_mul_left (p-a) t.1.le,
      congrArg (fun z : ℕ => z*moment p (i+1)) p1,congrArg (fun z : ℕ => z*moment p (i+1)) a1,
      congrArg (fun z : ℕ => z*moment p (i+1)) u,congrArg (fun z : ℕ => z*scale p i) u]
  linarith only [g,Nat.mul_le_mul_left (p-a) t.2.1.le,
    congrArg (fun z : ℕ => z*geom p (i+1)) p1,congrArg (fun z : ℕ => z*geom p (i+1)) a1,
    congrArg (fun z : ℕ => z*geom p (i+1)) u,congrArg (fun z : ℕ => z*p^i) u]

lemma geom_fraction {p i : ℕ} (h : 6 ≤ p) (e : 0 < i) :
    5*geom p (i+1) ≤ 3*moment p (i+1) := by
  have m := (coarse (by omega : 2 ≤ p) e).1
  unfold scale at m
  have g : 5*geom p (i+1) ≤ 6*p^i := (ratio_ceiling (by decide : 2 ≤ 6) h e).2
  linarith only [g,m,Nat.mul_le_mul_right (p^i) e]

lemma first_ratio {k b j p i q f B P Q : ℕ}
    (a : OrderedFour k b j p i q f) (lo : 2 ≤ B) (hi : B ≤ b)
    (pl : 6 ≤ P) (ph : P ≤ p) (ql : 6 ≤ Q) (qh : Q ≤ q)
    (allow : 9*(2^(k+1)-1)*(B-1) ≤ 25*(k*2^(k+1)+1)) :
    ((k+1)*2^(k+1))*(B-1)*(P-1)*(Q-1) ≤ (k*2^(k+1)+1)*B*P*Q := by
  let X := k*2^(k+1)+1
  let Y := 2^(k+1)-1
  let Z := (k+1)*2^(k+1)
  have b1 := (coarse a.pb.two_le a.jp).1
  have r : (B-1)*moment b (j+1)+geom b (j+1) ≤ B*scale b j := by
    have v := Nat.sub_add_cancel (by omega : 1 ≤ b)
    have w := Nat.sub_add_cancel (by omega : 1 ≤ B)
    have u := Nat.sub_add_cancel hi
    linarith only [(telescoping a.pb.two_le j).2,Nat.mul_le_mul_left (b-B) b1.le,
      congrArg (fun z : ℕ => z*moment b (j+1)) v,congrArg (fun z : ℕ => z*moment b (j+1)) w,
      congrArg (fun z : ℕ => z*moment b (j+1)) u,congrArg (fun z : ℕ => z*scale b j) u]
  have z : Y*(B-1)*(geom p (i+1)*geom q (f+1)) ≤ X*(moment p (i+1)*moment q (f+1)) := by
    have h := Nat.mul_le_mul (geom_fraction (pl.trans ph) a.ip) (geom_fraction (ql.trans qh) a.fp)
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 25)
    unfold X Y
    linarith only [Nat.mul_le_mul_left ((2^(k+1)-1)*(B-1)) h,
      Nat.mul_le_mul_right (moment p (i+1)*moment q (f+1)) allow]
  have d : Z*(B-1)*(scale p i*scale q f) ≤ X*B*(moment p (i+1)*moment q (f+1)) := by
    apply Nat.le_of_mul_le_mul_right _ (scale_pos a.pb.two_le j)
    have eq : X*moment b (j+1)*moment p (i+1)*moment q (f+1)+
        Y*geom b (j+1)*geom p (i+1)*geom q (f+1) = Z*scale b j*scale p i*scale q f := expanded a
    linarith only [congrArg (fun w : ℕ => w*(B-1)) eq,Nat.mul_le_mul_right (geom b (j+1)) z,
      Nat.mul_le_mul_right (X*moment p (i+1)*moment q (f+1)) r]
  change Z*(B-1)*(P-1)*(Q-1) ≤ X*B*P*Q
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (scale_pos a.pp.two_le i) (scale_pos a.qp.two_le f))
  have h := Nat.mul_le_mul (ratio_ceiling (by omega : 2 ≤ P) ph a.ip).1
    (ratio_ceiling (by omega : 2 ≤ Q) qh a.fp).1
  linarith only [Nat.mul_le_mul_left (X*B) h,Nat.mul_le_mul_right ((P-1)*(Q-1)) d]


lemma lower_power {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f) :
    k < 2*b := by
  let D := 2^(k+1)
  have kp := a.kp
  have bp := a.pb.two_le
  have jp := a.jp
  have v : j*b^j ≤ b*moment b j := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
    unfold moment
    rw [sum_range_succ,pow_succ]
    linarith only [Nat.zero_le (b*∑ x ∈ range n, b^x*(x+1))]
  have m : (2*b+1)*scale b j ≤ 2*b*moment b (j+1) := by
    unfold scale moment at *
    rw [sum_range_succ]
    linarith only [v,Nat.le_mul_of_pos_left (b^j) jp]
  have lt : k*moment b (j+1) < (k+1)*scale b j := by
    have r := expanded a
    have u := (scale_pos a.pb.two_le j).trans (coarse a.pb.two_le a.jp).1
    have x := (coarse a.pp.two_le a.ip).1
    have y := (coarse a.qp.two_le a.fp).1
    have w := Nat.mul_le_mul x.le y.le
    have pos := Nat.mul_pos (Nat.mul_pos u ((scale_pos a.pp.two_le i).trans x))
      ((scale_pos a.qp.two_le f).trans y)
    apply Nat.lt_of_mul_lt_mul_right (a:=2^(k+1)*(scale p i*scale q f))
    dsimp only at r
    linarith only [r,pos,Nat.mul_le_mul_left (k*2^(k+1)*moment b (j+1)) w,
      Nat.zero_le ((2^(k+1)-1)*geom b (j+1)*geom p (i+1)*geom q (f+1))]
  apply Nat.lt_of_mul_lt_mul_right (a:=scale b j)
  linarith only [Nat.mul_le_mul_left k m,Nat.mul_lt_mul_of_pos_left lt
    (by positivity : 0 < 2*b)]

lemma second_cutoff {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (kb : k ≤ 10823) (high : k+2 ≤ b) : p < 2^30 := by
  by_contra! h
  let D := 2^(k+1)
  let P := (2:ℕ)^30
  have kp := a.kp
  have low : 2*(k+1) ≤ D := by
    unfold D
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self)
  have allow : 9*(D-1)*(k+2-1) ≤ 25*(k*D+1) := by
    rw [show k+2-1=k+1 by omega]
    linarith only [Nat.mul_le_mul_right (k+1) (Nat.sub_le D 1),
      Nat.mul_le_mul_right D kp,Nat.zero_le D]
  have w := first_ratio a (by omega : 2 ≤ k+2) high (by decide : 6 ≤ 2^30) h
    (by decide : 6 ≤ 2^30) (h.trans a.pq.le) allow
  rw [show k+2-1=k+1 by omega] at w
  have wide : 4*(k+2) ≤ 3*D := by omega
  have small : 8*(k+1)^2 < P :=
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (show k+1 ≤ 10824 by omega) 2)).trans_lt (by decide)
  have pos : 0 < P*D := by unfold D P; positivity
  have alg : (P-1)*(P-1)+2*P=P^2+1 := by decide
  change (k+1)*D*(k+1)*(P-1)*(P-1) ≤ (k*D+1)*(k+2)*P*P at w
  linarith only [Nat.mul_lt_mul_of_pos_right small pos, Nat.mul_le_mul_right (P^2) wide,
    w,congrArg (fun z : ℕ => D*(k+1)^2*z) alg,Nat.zero_le (D*(k+1)^2)]

end EvenFour245212

/- Weighted denominator bounds for four distinct primes. No enumeration of exponent triples is required. -/

namespace EvenFour245212
open Finset

open Finset

def fee (m x : ℕ) := if x=2 then 1 else if x ≤ m then x^2 else 1

def charge (m x : ℕ) := if x ≤ m then 0 else 2

lemma fee_pos (m : ℕ) {x : ℕ} (h : 2 ≤ x) : 0 < fee m x := by
  unfold fee
  split_ifs <;> positivity

lemma fee_digit (m : ℕ) {x : ℕ} (hx : 2 ≤ x) (e t : ℕ) :
    denom x e t ≤ ((e+1)*fee m x)*((if x<t then x^(charge m x) else 1)*
      (if x^e<t then x^e else 1)) := by
  apply (one_digit hx e t).trans
  rw [mul_assoc (e+1) (fee m x),← mul_assoc (fee m x)]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  unfold fee charge
  have pos : 1 ≤ x^2 := Nat.one_le_pow _ x (by omega)
  split_ifs <;> simp <;> omega

lemma fee_bound {s : Finset ℕ} {e : ℕ → ℕ} {k u : ℕ} (m : ℕ) (hk : 0 < k)
    (hp : ∀ i ∈ s, 2 ≤ i) (h : ∀ t < u, t ≤ k * ∏ i ∈ s, denom i (e i) t) :
    (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
      (k * (∏ i ∈ s, (e i+1)) * (∏ i ∈ s, fee m i))^
      (∏ i ∈ s, ((charge m i+1)*2)) := by
  let r := s ×ˢ ({false,true} : Finset Bool)
  let v : ℕ × Bool → ℕ := fun i => if i.2 then i.1 ^ (e i.1) else i.1
  let w : ℕ × Bool → ℕ := fun i => if i.2 then 1 else charge m i.1
  let K := k * ∏ i ∈ s, ((e i+1)*fee m i)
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
      simpa [v,w] using fee_digit m (hp j hj) (e j) t
  have cut (i : ℕ × Bool) (_ : i ∈ r) (le : v i < u) := (h _ le).trans (wide _)
  have pk : 0 < K := Nat.mul_pos hk (prod_pos fun i hi =>
    Nat.mul_pos (Nat.succ_pos _) (fee_pos m (hp i hi)))
  have b := sorted_prefix r v w pk pos cut
  have right : (∏ j ∈ r, (w j+1)) = ∏ i ∈ s, ((charge m i+1)*2) := by
    unfold r
    rw [prod_product]
    exact prod_congr rfl fun j _ => by simp [w]
  rw [right] at b
  rw [mul_assoc,← prod_mul_distrib]
  refine le_trans ?_ ((Nat.le_mul_of_pos_left _ pk).trans b)
  unfold r
  rw [prod_filter,prod_filter,prod_product]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro j hj
  have := hp j hj
  have h : 0 < j := by omega
  have pos : 0 < (if j<u then j^(charge m j) else 1) := by
    split <;> positivity
  simpa [v,w] using Nat.le_mul_of_pos_left (if j^(e j) < u then j^(e j) else 1) pos

lemma fee_product {s : Finset ℕ} {e : ℕ → ℕ} (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e) (m : ℕ) :
    (∏ i ∈ s, i^(e i)) ≤
      (12 * (∏ i ∈ s, (e i+1)) * (∏ i ∈ s, fee m i))^
      (∏ i ∈ s, ((charge m i+1)*2)) := by
  have sp : 0 < s.card := by omega
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun i => i^(e i)) (card_pos.mp sp)
  have hp (i : ℕ) (u : i ∈ s) := (pr i u).two_le
  have pre := fee_bound (e:=e) (u:=j^(e j)+1) m (k:=12) (by decide) hp (by
    intro t ht
    simpa only [hs,show 3*(4:ℕ)=12 by decide] using ordinary hp he eq
      (four_ordinary hs two pr he eq ⟨j,hj,Nat.le_of_lt_succ ht⟩))
  have full : s.filter (fun i => i^(e i) < j^(e j)+1) = s :=
    filter_true_of_mem fun i hi => Nat.lt_succ_of_le (hmax i hi)
  rw [full] at pre
  exact pre

def productBound (k b j p i q f : ℕ) : Prop :=
  let n := 2^k*b^j*p^i*q^f
  let T := 12*((k+1)*(j+1)*(i+1)*(f+1))
  n ≤ (T*b^2)^144 ∧ n ≤ (T*(b^2*p^2))^48 ∧ n ≤ (T*(b^2*p^2*q^2))^16

lemma known_product {s : Finset ℕ} {e : ℕ → ℕ} {b p q : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (b3 : 3 ≤ b) (bp : b < p) (pq : p < q)
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ s, z x) = z 2*z b*z p*z q) :
    productBound (e 2) b (e b) p (e p) q (e q) := by
  have t := fee_product hs two pr he eq
  have a := t b
  have u := t p
  have w := t q
  simp only [sel,fee,charge,if_pos,le_refl,if_false,
    show 2 ≤ b by omega,show 2 ≤ p by omega,show 2 ≤ q by omega,
    show b ≠ 2 by omega,show p ≠ 2 by omega,show q ≠ 2 by omega,
    show ¬p ≤ b by omega,show ¬ q ≤ b by omega,show ¬q ≤ p by omega,
    show b ≤ p by omega,show b ≤ q by omega,show p ≤ q by omega,one_mul,mul_one] at a u w
  exact ⟨a,u,w⟩

def tauCeiling (N a s t : ℕ) := 12 * ((N+4+a+s+t)/4)^4 / (a*s*t)

lemma tau_ceiling {k b j p i q f a s t N : ℕ}
    (small : 2^k*b^j*p^i*q^f < 2^N) (al : 2^a ≤ b) (pl : 2^s ≤ p) (ql : 2^t ≤ q)
    (apos : 0 < a) (sp : 0 < s) (tp : 0 < t) :
    12*((k+1)*(j+1)*(i+1)*(f+1)) ≤ tauCeiling N a s t := by
  have v : 2^(k+a*j+s*i+t*f) ≤ 2^k*b^j*p^i*q^f := by
    rw [pow_add,pow_add,pow_add,pow_mul,pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left al _))
      (Nat.pow_le_pow_left pl _)) (Nat.pow_le_pow_left ql _)
  have w : k+a*j+s*i+t*f < N :=
    lt_of_not_ge fun r => small.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) r).trans v)
  have m : (k+1)+a*(j+1)+s*(i+1)+t*(f+1) ≤ 4*((N+4+a+s+t)/4) := by
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < a*s*t)).mpr
  linarith only [four_mean m]

def scaleCeiling (N a s t B : ℕ) := tauCeiling N a s t * B^2

lemma scaled_ceiling {k b j p i q f a s t N B : ℕ}
    (small : 2^k*b^j*p^i*q^f < 2^N) (al : 2^a ≤ b) (pl : 2^s ≤ p) (ql : 2^t ≤ q)
    (apos : 0 < a) (sp : 0 < s) (tp : 0 < t) (bh : b ≤ B) :
    12*((k+1)*(j+1)*(i+1)*(f+1))*b^2 ≤ scaleCeiling N a s t B :=
  Nat.mul_le_mul (tau_ceiling small al pl ql apos sp tp) (Nat.pow_le_pow_left bh _)

def heightTest (N L a B S T U : ℕ) : Bool :=
  decide (0 < a ∧ 0 < S ∧ 0 < T ∧ 0 < U) &&
  decide ((scaleCeiling N a a a B * (2^S)^2)^48 < 2^L) &&
  decide ((scaleCeiling N a T T B)^144 < 2^L) &&
  decide ((scaleCeiling N a S U B)^144 < 2^L) &&
  decide ((scaleCeiling N a S S B * (2^T)^2 * (2^U)^2)^16 < 2^L)

theorem height_test {k b j p i q f N L a B S T U : ℕ}
    (d : FourData k b j p i q f) (bounds : productBound k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^N) (al : 2^a ≤ b) (bh : b ≤ B)
    (pass : heightTest N L a B S T U=true) :
    2^k*b^j*p^i*q^f < 2^L := by
  simp only [heightTest,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨apos,sp,tp,up⟩,h1⟩,h2⟩,h3⟩,h4⟩ := pass
  have bp := d.a.bp.le
  have pq := d.a.pq.le
  obtain ⟨z0,z1,z2⟩ := bounds
  by_cases sm : p ≤ 2^S
  · have c := scaled_ceiling small al (al.trans bp) (al.trans (bp.trans pq)) apos apos apos bh
    rw [← mul_assoc] at z1
    exact z1.trans_lt ((Nat.pow_le_pow_left (Nat.mul_le_mul c (Nat.pow_le_pow_left sm 2)) 48).trans_lt h1)
  have ps := (lt_of_not_ge sm).le
  by_cases big : 2^T ≤ p
  · have c := scaled_ceiling small al big (big.trans pq) apos tp tp bh
    exact z0.trans_lt ((Nat.pow_le_pow_left c 144).trans_lt h2)
  by_cases wide : 2^U ≤ q
  · have c := scaled_ceiling small al ps wide apos sp up bh
    exact z0.trans_lt ((Nat.pow_le_pow_left c 144).trans_lt h3)
  have c := scaled_ceiling small al ps (ps.trans pq) apos sp sp bh
  rw [← mul_assoc,← mul_assoc] at z2
  exact z2.trans_lt ((Nat.pow_le_pow_left
    (Nat.mul_le_mul (Nat.mul_le_mul c (Nat.pow_le_pow_left (le_of_not_ge big) 2))
      (Nat.pow_le_pow_left (le_of_not_ge wide) 2)) 16).trans_lt h4)

lemma power_bit {k b j p i q f N : ℕ} (a : FourData k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^N) : 2*k < N+45 := by
  have t := high_bit a.a
  have d : (j+1)*(i+1)*(f+1) ≤ 2^45 := (Nat.mul_le_mul (Nat.mul_le_mul
    (show j+1 ≤ 21600 from a.jh) (show i+1 ≤ 21600 from a.ih))
    (show f+1 ≤ 21600 from a.fh)).trans (by decide)
  have w : 2^(2*k) < 2^(N+45) := by
    rw [two_mul,pow_add,pow_add]
    linarith only [Nat.mul_lt_mul_of_pos_left t (Nat.two_pow_pos k),
      Nat.mul_le_mul_left (2^k*b^j*p^i*q^f) d,
      Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos 45)]
  exact lt_of_not_ge fun g => w.not_ge (Nat.pow_le_pow_right (by decide) g)


lemma high_base_height {k b j p i q f : ℕ}
    (a : FourData k b j p i q f) (bounds : productBound k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^21600) (high : k+2 ≤ b) (bl : 512 < b) :
    2^k*b^j*p^i*q^f < 2^7965 := by
  have kb := power_bit a small
  have bp := a.a.bp
  have pq := a.a.pq
  have ph := second_cutoff a.a (by omega) high
  have c := scaled_ceiling small (by omega : 2^9 ≤ b) (by omega : 2^9 ≤ p)
    (by omega : 2^9 ≤ q) (by decide) (by decide) (by decide) (by omega : b ≤ 2^30)
  have z := bounds.2.1
  rw [← mul_assoc] at z
  exact z.trans_lt ((Nat.pow_le_pow_left (Nat.mul_le_mul c (Nat.pow_le_pow_left ph.le 2)) 48).trans_lt
    (by decide +kernel))

lemma shrink21600 {k b j p i q f : ℕ}
    (d : FourData k b j p i q f) (bounds : productBound k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^21600) (low : b ≤ k+1 ∨ b ≤ 512) :
    2^k*b^j*p^i*q^f < 2^9320 := by
  have h := power_bit d small
  have bl := d.a.b3
  by_cases r3 : b ≤ 512
  · exact height_test d bounds small (by omega : 2^1 ≤ b) (by omega : b ≤ 512)
      (by decide +kernel : heightTest 21600 9320 1 512 61 61 61=true)
  by_cases r9 : b ≤ 2048
  · exact height_test d bounds small (by omega : 2^9 ≤ b) (by omega : b ≤ 2048)
      (by decide +kernel : heightTest 21600 9320 9 2048 55 89 146=true)
  by_cases r11 : b ≤ 4096
  · exact height_test d bounds small (by omega : 2^11 ≤ b) (by omega : b ≤ 4096)
      (by decide +kernel : heightTest 21600 9320 11 4096 57 92 150=true)
  exact height_test d bounds small (by omega : 2^12 ≤ b) (by omega : b ≤ 10823)
      (by decide +kernel : heightTest 21600 9320 12 10823 60 96 156=true)

lemma shrink9320 {k b j p i q f : ℕ}
    (d : FourData k b j p i q f) (bounds : productBound k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^9320) (low : b ≤ k+1 ∨ b ≤ 512) :
    2^k*b^j*p^i*q^f < 2^8160 := by
  have h := power_bit d small
  have bl := d.a.b3
  by_cases r3 : b ≤ 512
  · exact height_test d bounds small (by omega : 2^1 ≤ b) (by omega : b ≤ 512)
      (by decide +kernel : heightTest 9320 8160 1 512 51 51 51=true)
  by_cases r9 : b ≤ 2048
  · exact height_test d bounds small (by omega : 2^9 ≤ b) (by omega : b ≤ 2048)
      (by decide +kernel : heightTest 9320 8160 9 2048 51 83 134=true)
  by_cases r11 : b ≤ 4096
  · exact height_test d bounds small (by omega : 2^11 ≤ b) (by omega : b ≤ 4096)
      (by decide +kernel : heightTest 9320 8160 11 4096 53 85 139=true)
  exact height_test d bounds small (by omega : 2^12 ≤ b) (by omega : b ≤ 4683)
      (by decide +kernel : heightTest 9320 8160 12 4683 53 86 139=true)

lemma shrink8160 {k b j p i q f : ℕ}
    (d : FourData k b j p i q f) (bounds : productBound k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^8160) (low : b ≤ k+1 ∨ b ≤ 512) :
    2^k*b^j*p^i*q^f < 2^8000 := by
  have h := power_bit d small
  have bl := d.a.b3
  by_cases r3 : b ≤ 512
  · exact height_test d bounds small (by omega : 2^1 ≤ b) (by omega : b ≤ 512)
      (by decide +kernel : heightTest 8160 8000 1 512 50 50 50=true)
  by_cases r9 : b ≤ 2048
  · exact height_test d bounds small (by omega : 2^9 ≤ b) (by omega : b ≤ 2048)
      (by decide +kernel : heightTest 8160 8000 9 2048 50 81 133=true)
  by_cases r11 : b ≤ 4096
  · exact height_test d bounds small (by omega : 2^11 ≤ b) (by omega : b ≤ 4096)
      (by decide +kernel : heightTest 8160 8000 11 4096 52 84 137=true)
  exact height_test d bounds small (by omega : 2^12 ≤ b) (by omega : b ≤ 4103)
      (by decide +kernel : heightTest 8160 8000 12 4103 52 84 136=true)

lemma shrink8000 {k b j p i q f : ℕ}
    (d : FourData k b j p i q f) (bounds : productBound k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^8000) (low : b ≤ k+1 ∨ b ≤ 512) :
    2^k*b^j*p^i*q^f < 2^7965 := by
  have h := power_bit d small
  have bl := d.a.b3
  by_cases r3 : b ≤ 512
  · exact height_test d bounds small (by omega : 2^1 ≤ b) (by omega : b ≤ 512)
      (by decide +kernel : heightTest 8000 7965 1 512 50 50 50=true)
  by_cases r9 : b ≤ 2048
  · exact height_test d bounds small (by omega : 2^9 ≤ b) (by omega : b ≤ 2048)
      (by decide +kernel : heightTest 8000 7965 9 2048 50 81 133=true)
  exact height_test d bounds small (by omega : 2^11 ≤ b) (by omega : b ≤ 4023)
      (by decide +kernel : heightTest 8000 7965 11 4023 52 84 136=true)

theorem bit_limit {k b j p i q f : ℕ}
    (a : FourData k b j p i q f) (bounds : productBound k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^21600) :
    2^k*b^j*p^i*q^f < 2^7965 := by
  by_cases low : b ≤ k+1 ∨ b ≤ 512
  case neg => exact high_base_height a bounds small (by omega) (by omega)
  have t := shrink21600 a bounds small low
  have u := shrink9320 a bounds t low
  have v := shrink8160 a bounds u low
  exact shrink8000 a bounds v low

lemma dyadic_limit {k b j p i q f : ℕ} (a : FourData k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^7965) : k < 3995 := by
  by_contra! h
  have kb := lower_power a.a
  have bp := a.a.bp
  have pq := a.a.pq
  have w := tau_ceiling small (by omega : 2^10 ≤ b) (by omega : 2^10 ≤ p)
    (by omega : 2^10 ≤ q) (by decide) (by decide) (by decide)
  have m : (j+1)*(i+1)*(f+1) ≤ 2^25 := by
    have d : tauCeiling 7965 10 10 10 ≤ 12*(3995+1)*2^25 := by decide
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 12*(3995+1))
    linarith only [w,d,Nat.mul_le_mul_right ((j+1)*(i+1)*(f+1)) h]
  have z : 2^(2*k) < 2^(7965+25) := by
    rw [two_mul,pow_add,pow_add]
    linarith only [Nat.mul_lt_mul_of_pos_left (high_bit a.a) (Nat.two_pow_pos k),
      Nat.mul_le_mul_left (2^k*b^j*p^i*q^f) m,
      Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos 25)]
  exact z.not_ge (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma dyadic_inputs {n : ℕ} (hn : 0 < n) (two : 2 ∣ n)
    (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    2 ∈ n.primeFactors ∧ (∀ i ∈ n.primeFactors, Nat.Prime i) ∧
    (∀ i ∈ n.primeFactors, 0 < n.factorization i) ∧ exactSum n.primeFactors n.factorization := by
  have pr (i : ℕ) (u : i ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors u
  have he (i : ℕ) (u : i ∈ n.primeFactors) : 0 < n.factorization i :=
    (pr i u).factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors u)
  have m := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hn.ne'⟩
  have h := identity hn.ne' ha
  rw [← tau_product hn.ne',mul_assoc,← product_scale hn.ne'] at h
  exact ⟨m,pr,he,h⟩

theorem height7965 {n : ℕ} (hn : 0 < n) (two : 2 ∣ n)
    (hs : n.primeFactors.card=4) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    n < 2^7965 ∧ n.factorization 2 < 3995 := by
  obtain ⟨v,pr,he,h⟩ := dyadic_inputs hn two ha
  obtain ⟨b,hb,p,hp,q,hq,b3,bp,pq,r⟩ := ordered_four hs v pr
  have a := data_source hs v pr he h hb hp hq b3 bp pq r
  have bounds := known_product hs v pr he h b3 bp pq r
  have cap := four_range hs v pr he h
  have first := (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
    (∏ x ∈ n.primeFactors, x^(n.factorization x))).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) cap)
  rw [r] at first
  have u := bit_limit a bounds first
  refine ⟨?_,dyadic_limit a u⟩
  have eq := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [r] at eq
  exact eq ▸ u

end EvenFour245212

/- Local threshold costs after the two smallest primes. -/

namespace EvenFour245212
open Finset

def included (v t : ℕ) := if v<t then v else 1
lemma first_cut {k t : ℕ} (hk : 0 < k) :
    denom 2 k t ≤ (k+1)*included (2^k) t := by
  have : 2 ≤ 2^k := Nat.le_self_pow hk.ne' _
  unfold denom scale included
  split_ifs <;> (first | simp | omega) <;> omega

lemma included_le {a t : ℕ} (ha : 0 < a) : included a t ≤ a := by
  unfold included;split <;> omega

lemma coef_bound {b j t : ℕ} (hb : 2 ≤ b) (hj : 0 < j) :
    denom b j t ≤ (j+1)*included b t^j := by
  by_cases a : t ≤ b
  · simp [denom,included,a,not_lt.mpr a]
  have bt : b < t := by omega
  by_cases d : t ≤ b^j
  · have j2 : 2 ≤ j := by
      by_contra! h
      rw [show j=1 by omega,pow_one] at d
      omega
    simp only [denom,if_neg a,if_pos d,included,if_pos bt]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.sub_le b 1) _).trans
      (Nat.pow_le_pow_right (by omega) j2))
  simp [denom,included,a,d,bt,scale]

structure SharpData (k b j p i q f : ℕ) : Prop where
  a : OrderedFour k b j p i q f
  jh : j < 21600
  ih : i < 21600
  fh : f < 21600
  cuts : ∀ t : ℕ, t ≤ b^j ∨ t ≤ p^i ∨ t ≤ q^f →
    t ≤ 12*(k+1)*2^k*denom b j t*denom p i t*denom q f t

lemma sharp_source {s : Finset ℕ} {e : ℕ → ℕ} {b p q : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (mb : b ∈ s) (mp : p ∈ s) (mq : q ∈ s) (b3 : 3 ≤ b) (bp : b < p) (pq : p < q)
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ s, z x) = z 2*z b*z p*z q) :
    SharpData (e 2) b (e b) p (e p) q (e q) := by
  have cap := four_range hs two pr he eq
  have lo (x : ℕ) (u : x ∈ s) : e x < 21600 := by
    have d : 2^(e x) ≤ ∏ i ∈ s, i^(e i) := by
      apply (Nat.pow_le_pow_left (pr _ u).two_le (e x)).trans
      rw [← mul_prod_erase _ _ u]
      exact Nat.le_mul_of_pos_right _ (prod_pos (fun i hi =>
        pow_pos (pr _ (mem_of_mem_erase hi)).pos _))
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) d
    omega
  refine ⟨order_source hs two pr he eq mb mp mq b3 bp pq sel,lo _ mb,lo _ mp,lo _ mq,?_⟩
  intro t h
  have top : ∃ i ∈ s, t ≤ i^(e i) := by
    rcases h with d|d|d
    · exact ⟨b,mb,d⟩
    · exact ⟨p,mp,d⟩
    exact ⟨q,mq,d⟩
  have w := ordinary (t:=t) (fun i hi => (pr i hi).two_le) he eq
    (four_ordinary hs two pr he eq top)
  rw [hs,sel] at w
  have c := (first_cut (t:=t) (he _ two)).trans
    (Nat.mul_le_mul_left _ (included_le (Nat.two_pow_pos _)))
  refine w.trans ?_
  have d := Nat.mul_le_mul_right (denom q (e q) t)
    (Nat.mul_le_mul_right (denom p (e p) t) (Nat.mul_le_mul_right (denom b (e b) t) c))
  linarith only [d]



def localUpper (x r : ℕ) (sel : Bool) :=
  (r+1)*(if sel then x^2 else x^r)
lemma local_upper {x e l r y d : ℕ} (h : 2 ≤ x) (ep : 0 < e)
    (lo : l ≤ e) (hi : e ≤ r) (y1 : x ≤ y) {sel : Bool}
    (test : sel=true → d ≤ x^l) :
    denom x e d ≤ localUpper y r sel := by
  have yp : 0 < y := by omega
  unfold localUpper
  cases sel
  · have t := coef_bound (t:=d) h ep
    apply t.trans
    exact Nat.mul_le_mul (by omega)
      ((Nat.pow_le_pow_left ((included_le (by omega : 0 < x)).trans y1) _).trans
        (Nat.pow_le_pow_right yp hi))
  have top := (test rfl).trans (Nat.pow_le_pow_right (by omega) lo)
  simp only [denom,if_pos top,if_true]
  split
  · exact (show e+1 ≤ r+1 by omega).trans
      (Nat.le_mul_of_pos_right _ (pow_pos yp _))
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

def tailMax (R h : ℕ) := if h=0 then R else min R h

lemma fold_tail {q f t W h : ℕ}
    (hq : 2 ≤ q) (hf : 0 < f) (ht : f ≤ t)
    (hh : h=0 ∨ q ≤ h) :
    let R := W * (t+1)
    let Q := tailMax R h
    (∀ s : ℕ, s ≤ R^2*Q^2+1 → s ≤ W * denom q f s) → False := by
  intro R Q bound
  have wp : 0 < W := Nat.pos_of_mul_pos_right (bound 1 (by omega))
  have rp : 0 < R := Nat.mul_pos wp (Nat.succ_pos _)
  have qp : 0 < Q := by unfold Q tailMax;split <;> omega
  have su : R*Q^2 ≤ R^2*Q^2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) R)
  have sq : R ≤ R*Q^2 := Nat.le_mul_of_pos_right _ (pow_pos qp _)
  have le : W*(f+1) ≤ R := Nat.mul_le_mul_left _ (Nat.succ_le_succ ht)
  have qr : q ≤ R := by
    by_contra! h
    have := bound (R+1) (by omega)
    rw [denom,if_pos (show R+1 ≤ q from h)] at this
    omega
  have qu : q ≤ Q := by unfold Q tailMax;split <;> omega
  have qf : q^f ≤ R*Q^2 := by
    by_contra! high
    have g := bound (R*Q^2+1) (by omega)
    rw [denom,if_neg (by omega),if_pos (show R*Q^2+1 ≤ q^f from high),← mul_assoc] at g
    exact (Nat.not_succ_le_self _) (g.trans (Nat.mul_le_mul le
      (Nat.pow_le_pow_left (by omega) _)))
  have g := (bound _ le_rfl).trans (Nat.mul_le_mul_left _ (coef_bound hq hf))
  have up : included q (R^2*Q^2+1)^f ≤ R*Q^2 :=
    (Nat.pow_le_pow_left (included_le (by omega)) _).trans qf
  rw [← mul_assoc] at g
  have w := g.trans (Nat.mul_le_mul le up)
  rw [← mul_assoc,← pow_two] at w
  exact (Nat.not_succ_le_self _) w

def pairSize (k b j i f : ℕ) := 12*(k+1)*2^k*scale b j*(i+1)*(f+1)

lemma pair_pressure {k b j p i q f : ℕ} (a : SharpData k b j p i q f) :
    let K := pairSize k b j i f
    p^i ≤ (K*p^2)^4 ∧ p^i ≤ (K*p^2)^2*q^2 ∧ q^f ≤ (K*q^2)^2*p^2 := by
  intro K
  let V := 12*(k+1)*2^k*scale b j
  have bnd (s : ℕ) : denom b j s ≤ scale b j :=
    (coef_bound a.a.pb.two_le a.a.jp).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (included_le a.a.pb.pos) _))
  have pbd (s : ℕ) (u : s ≤ p^i) : denom p i s ≤ (i+1)*p^2 :=
    local_upper a.a.pp.two_le a.a.ip le_rfl le_rfl le_rfl (sel:=true) (fun _ => u)
  have qbd (s : ℕ) (u : s ≤ q^f) : denom q f s ≤ (f+1)*q^2 :=
    local_upper a.a.qp.two_le a.a.fp le_rfl le_rfl le_rfl (sel:=true) (fun _ => u)
  have left (h : ℕ) (uh : h=0 ∨ q ≤ h) :
      p^i ≤ (K*p^2)^2*tailMax (K*p^2) h^2 := by
    by_contra! high
    apply fold_tail (W:=V*((i+1)*p^2)) a.a.qp.two_le a.a.fp (le_refl f) uh
    have e : V*((i+1)*p^2)*(f+1)=K*p^2 := by unfold K pairSize V;ring
    rw [e]
    intro s d
    have l := d.trans (show _+1 ≤ p^i from high)
    exact (a.cuts s (.inr (.inl l))).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (bnd s)) (pbd s l)))
  refine ⟨?_,?_,?_⟩
  · have t := left 0 (.inl rfl)
    rw [tailMax,if_pos rfl,← pow_add] at t
    exact t
  · exact (left q (.inr le_rfl)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by unfold tailMax;rw [if_neg a.a.qp.ne_zero];apply min_le_right) _))
  by_contra! high
  apply fold_tail (W:=V*((f+1)*q^2)) a.a.pp.two_le a.a.ip (le_refl i) (h:=p) (.inr le_rfl)
  have e : V*((f+1)*q^2)*(i+1)=K*q^2 := by unfold K pairSize V;ring
  rw [e,tailMax,if_neg a.a.pp.ne_zero]
  intro s d
  have l : s ≤ q^f := d.trans ((Nat.succ_le_succ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (min_le_right _ _) _))).trans high)
  have v := (a.cuts s (.inr (.inr l))).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (bnd s))) (qbd s l))
  unfold V
  linarith only [v]

lemma force_exponent {K x u e v L : ℕ} (a : 1 < x) (xl : L ≤ x)
    (bound : x^e ≤ K*x^u) (check : K*L^u < L^v) (lp : 0 < L) :
    e < v := by
  by_contra! h
  have uv : u ≤ v := by
    by_cases z : K=0
    · rw [z,zero_mul] at bound
      exact False.elim ((not_lt_of_ge bound) (pow_pos (by omega) _))
    by_contra! g
    exact (not_lt_of_ge ((Nat.pow_le_pow_right lp g.le).trans (Nat.le_mul_of_pos_left _
      (by omega : 0 < K)))) check
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le uv
  rw [pow_add,mul_comm] at check
  have h1 := (Nat.lt_of_mul_lt_mul_left check).trans_le (Nat.pow_le_pow_left xl _)
  have h2 := (Nat.pow_le_pow_right (by omega) h).trans bound
  rw [pow_add,mul_comm] at h2
  exact (not_lt_of_ge h2) (Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by omega) _))

lemma pair_mix {k b j p i q f : ℕ} (a : SharpData k b j p i q f) :
    let K := pairSize k b j i f
    p^i ≤ K^3*p^6 ∨ q^f ≤ K*q^4 := by
  intro K
  let V := 12*(k+1)*2^k*scale b j*(i+1)*p^2
  let R := K*p^2
  have e : V*(f+1) = R := by unfold V R K pairSize;ring
  have press (s : ℕ) (u : s ≤ p^i) : s ≤ V*denom q f s := by
    have bnd : denom b j s ≤ scale b j :=
      (coef_bound a.a.pb.two_le a.a.jp).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (included_le a.a.pb.pos) _))
    have pbd : denom p i s ≤ (i+1)*p^2 :=
      local_upper a.a.pp.two_le a.a.ip le_rfl le_rfl le_rfl (sel:=true) (fun _ => u)
    have w := (a.cuts s (.inr (.inl u))).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ bnd) pbd))
    unfold V
    rw [mul_assoc (12*(k+1)*2^k*scale b j)]
    exact w
  by_contra! h
  have g : R^3 < p^i := by rw [show R^3 = K^3*p^6 by unfold R;ring]; exact h.1
  have high : q ≤ R := by
    by_contra! u
    have t := press (R+1) (lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) R) g)
    rw [denom,if_pos (show R+1 ≤ q from u),e] at t
    omega
  have ip : R*q^2 < p^i := by
    apply lt_of_le_of_lt _ g
    rw [show R^3=R*R^2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)
  have fq : R*q^2+1 ≤ q^f := by
    apply lt_of_le_of_lt _ h.2
    unfold R
    rw [show K*q^4=K*q^2*q^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a.a.pq.le _))
  have sub : denom q f (R*q^2+1) ≤ (f+1)*q^2 :=
    local_upper a.a.qp.two_le a.a.fp le_rfl le_rfl le_rfl (sel:=true) (fun _ => fq)
  have t := (press (R*q^2+1) ip).trans (Nat.mul_le_mul_left V sub)
  rw [← mul_assoc,e] at t
  omega

lemma power_transport {L p i K u : ℕ} (pl : 0 < L) (hp : 1 < p) (le : L ≤ p)
    (bound : p^i ≤ K*p^u) : L^i ≤ K*L^u := by
  by_contra! h
  exact (not_lt_of_ge le_rfl) (force_exponent hp le bound h pl)

lemma pair_tests {k b j p i q f L : ℕ} (a : SharpData k b j p i q f) (pl : 0 < L)
    (le : L ≤ p) :
    let K := pairSize k b j i f
    L^i ≤ K^4*L^8 ∧ L^f ≤ K^2*L^6 ∧ (L^i ≤ K^3*L^6 ∨ L^f ≤ K*L^4) := by
  intro K
  obtain ⟨x,_,y⟩ := pair_pressure a
  refine ⟨power_transport pl a.a.pp.one_lt le ?_,
    power_transport pl a.a.qp.one_lt (le.trans a.a.pq.le) ?_,?_⟩
  · convert x using 1
    unfold K
    ring
  · apply y.trans
    have w := Nat.mul_le_mul_left ((K*q^2)^2) (Nat.pow_le_pow_left a.a.pq.le 2)
    exact w.trans_eq (by ring)
  rcases pair_mix a with w|w
  · exact Or.inl (power_transport pl a.a.pp.one_lt le w)
  exact Or.inr (power_transport pl a.a.qp.one_lt (le.trans a.a.pq.le) w)

def intervalTest (x n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive:=fun _ => Bool) true (fun i r => f (x+i) && r) n
lemma intervalTest_true {x n : ℕ} {f : ℕ → Bool} (h : intervalTest x n f=true) :
    ∀ m ∈ List.range' x n, f m = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (f (x+n) && intervalTest x n f)=true at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    intro m hm
    obtain ⟨i,hi,r⟩ := List.mem_range'.mp hm
    by_cases v : i=n
    · rwa [show m=x+n by omega]
    exact ih b _ (List.mem_range'.mpr ⟨i,by omega,r⟩)
lemma interval_ok {x n m : ℕ} {f : ℕ → Bool} (h : intervalTest x n f=true)
    (lo : x ≤ m) (hi : m < x+n) : f m=true :=
  intervalTest_true h m (List.mem_range'.mpr ⟨m-x,by omega,by omega⟩)

end EvenFour245212

/- Transfer a lower bound for the leading remainder to a bound on the second odd prime. -/

namespace EvenFour245212
open Finset

lemma leading_place {b j M N D : ℕ} (hj : 0 < j) (hb : 0 < b) (hm : 0 < M)
    (h : D*b^j=M*moment b j+N*geom b j) :
    0 < D ∧ b=(j*M+N-1)/D+1 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨r,lt,eq,_⟩ := strip_digit hb hm h
  have pos : 0 < D := by omega
  have br : 0 < (l+1)*M+N := by positivity
  have lo : b-1 ≤ ((l+1)*M+N-1)/D := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    have := congrArg (fun z : ℕ => z*D) (Nat.sub_add_cancel (show 1 ≤ b from hb))
    rw [add_mul,one_mul,mul_comm b] at this
    omega
  have hi : ((l+1)*M+N-1)/D < b := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [mul_comm b D]
    omega
  change 0 < D ∧ b=((l+1)*M+N-1)/D+1
  omega

lemma local_pair {p e : ℕ} (p2 : 2 ≤ p) (e1 : 0 < e) :
    (p-1)*moment p (e+1) ≤ ((e+1)*(p-1)+e)*p^e ∧
    (p-1)*geom p (e+1) ≤ ((p-1)+1)*p^e ∧
    ((e+1)*p+e)*p^e ≤ p*moment p (e+1) ∧ (p+1)*p^e ≤ p*geom p (e+1) := by
  obtain ⟨eq1,eq2⟩ := telescoping p2 e
  have v := Nat.sub_add_cancel (by omega : 1 ≤ p)
  unfold scale at eq2
  obtain ⟨_,gt,_⟩ := coarse p2 e1
  refine ⟨?_,?_,?_⟩
  · linarith only [eq2,gt,congrArg (fun z : ℕ => z*((e+1)*p^e)) v]
  · linarith only [eq1,congrArg (fun z : ℕ => z*p^e) v]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e1.ne'
  unfold moment geom
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
  rw [pow_succ]
  constructor
  · linarith only [Nat.zero_le (p*(∑ i ∈ range j, p^i*(i+1)))]
  linarith only [Nat.zero_le (p*(∑ i ∈ range j, p^i))]

def gap (X Y Z u : ℕ) := Z*u-(X*u+Y)

lemma last_place {X Y Z q f : ℕ} (hx : 0 < X) (h : 2 ≤ q) (e : 0 < f)
    (eq : X*moment q (f+1)+Y*geom q (f+1) = Z*scale q f) :
    X*(f+1)+Y < Z*(f+1) ∧ q=(f*X+Y-1)/gap X Y Z (f+1)+1 := by
  have mm : moment q (f+1)=moment q f+q^f*(f+1) := sum_range_succ _ _
  have gg : geom q (f+1)=geom q f+q^f := sum_range_succ _ _
  rw [mm,gg] at eq
  unfold scale at eq
  have strict : X*(f+1)+Y < Z*(f+1) := by
    have mx : 0 < moment q f := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
      unfold moment
      rw [sum_range_succ]
      exact (Nat.mul_pos (pow_pos (by omega : 0 < q) d) (Nat.succ_pos d)).trans_le (Nat.le_add_left _ _)
    apply Nat.lt_of_mul_lt_mul_right (a:=q^f)
    linarith only [eq,Nat.mul_pos hx mx,Nat.zero_le (Y*geom q f)]
  have he : gap X Y Z (f+1)*q^f=X*moment q f+Y*geom q f := by
    unfold gap
    linarith only [eq,congrArg (fun z : ℕ => z*q^f) (Nat.sub_add_cancel strict.le)]
  exact ⟨strict,(leading_place e (by omega) hx he).2⟩

lemma before_last {X Y Z u p i : ℕ} (_hx : 0 < X) (_hu : 0 < u) (hp : 2 ≤ p) (hi : 0 < i)
    (h : X*moment p (i+1)*u + Y*geom p (i+1) < Z*scale p i*u) :
    X*((i+1)*u)+Y < Z*((i+1)*u) ∧
    (X*i*u+Y)/gap X Y Z ((i+1)*u)+1 ≤ p := by
  have W := pow_pos (show 0 < p by omega) i
  have l := local_pair hp hi
  unfold scale at h
  have strict : X*((i+1)*u)+Y < Z*((i+1)*u) := by
    have m := coarse hp hi
    have lt := m.1
    unfold scale at lt
    apply Nat.lt_of_mul_lt_mul_right (a:=p^i)
    linarith only [h,Nat.mul_le_mul_left (X*u) lt.le,Nat.mul_le_mul_left Y m.2.1.le]
  refine ⟨strict,(Nat.div_lt_iff_lt_mul (by unfold gap;omega :
    0 < gap X Y Z ((i+1)*u))).mpr ?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=p^i)
  unfold gap
  linarith only [Nat.mul_lt_mul_of_pos_left h (show 0 < p by omega),
    Nat.mul_le_mul_left (X*u) l.2.2.1,Nat.mul_le_mul_left Y l.2.2.2,
    congrArg (fun z : ℕ => z*(p*p^i)) (Nat.sub_add_cancel strict.le)]

def fastM (b j : ℕ) := (b^(j+1)*((j+1)*(b-1)-1)+1)/(b-1)^2
def fastG (b j : ℕ) := (b^(j+1)-1)/(b-1)
lemma fast_exact {b j : ℕ} (h : 2 ≤ b) :
    fastM b j=moment b (j+1) ∧ fastG b j=geom b (j+1) := by
  have y := (telescoping h j).1
  have x := (closed h j).1
  have mn : b^(j+1)*((j+1)*(b-1)-1)+1=(b-1)^2*moment b (j+1) := by
    rw [pow_succ']
    linarith only [x]
  have gm : b^(j+1)-1=(b-1)*geom b (j+1) := by rw [pow_succ'];omega
  have bp : 0 < b-1 := by omega
  unfold fastM fastG
  rw [mn,gm,Nat.mul_div_cancel_left _ (pow_pos bp 2),Nat.mul_div_cancel_left _ bp]
  exact ⟨rfl,rfl⟩

lemma prime_product_bound {X Y Z p i q f : ℕ} (a : 2 ≤ p) (pq : p ≤ q)
    (hi : 0 < i) (hf : 0 < f)
    (eq : X*moment p (i+1)*moment q (f+1)+Y*geom p (i+1)*geom q (f+1) =
      Z*scale p i*scale q f) :
    let l := (i+1)*(f+1)
    Z*l*(p-1)^2 ≤ (X*l+Y)*p^2 := by
  intro l
  obtain ⟨m,g⟩ := ratio_ceiling a le_rfl hi
  obtain ⟨n,h⟩ := ratio_ceiling a pq hf
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p^i*q^f by positivity)
  unfold l
  unfold scale at eq m n
  linarith only [Nat.mul_le_mul_left X (Nat.mul_le_mul m n),
    Nat.mul_le_mul_left Y (Nat.mul_le_mul g h),congrArg (fun z : ℕ => z*(p-1)^2) eq]

lemma product_barrier {X Y Z L p : ℕ} (hp : 2 ≤ p) (tz : 0 < Z) (lp : 0 < L)
    (eq : Z*L*(p-1)^2 ≤ (X*L+Y)*p^2) :
    Z*L*p < (X*L+Y)*p+2*Z*L := by
  have lower : (p-1)^2+2*p=p^2+1 := by
    have := Nat.sub_add_cancel (by omega : 1 ≤ p)
    nlinarith
  apply Nat.lt_of_mul_lt_mul_right (a:=p)
  linarith only [eq,congrArg (fun w : ℕ => Z*L*w) lower,Nat.mul_pos tz lp]

lemma lift_barrier {X Y Z L p d h : ℕ} (hd : 0 < d) (dl : d ≤ L) (pos : 0 < h)
    (eq : Z*L*p < (X*L+Y)*p+2*Z*L)
    (test : (X*d+Y)*h+2*Z*d ≤ Z*d*h) : p < h := by
  have g : Z*L*p*d < (X*d+Y)*p*L+2*Z*L*d := by
    linarith only [Nat.mul_lt_mul_of_pos_right eq hd,Nat.mul_le_mul_left (Y*p) dl]
  have pre : Z*d*p < (X*d+Y)*p+2*Z*d := by
    apply Nat.lt_of_mul_lt_mul_right (a:=L)
    linarith only [g]
  by_contra! hle
  have m : X*d+Y ≤ Z*d := by
    exact Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans test) pos
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hle
  linarith only [pre,test,Nat.mul_le_mul_right r m]

def firstM (k b j : ℕ) := (k*2^(k+1)+1)*fastM b j
def firstG (k b j : ℕ) := (2^(k+1)-1)*fastG b j
def firstZ (k b j : ℕ) := (k+1)*2^(k+1)*scale b j
lemma two_barriers {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f) :
    let A := firstM k b j
    let B := firstG k b j
    let C := firstZ k b j
    let L := (i+1)*(f+1)
    A < C ∧ A*L+B < C*L ∧ C*L*p < (A*L+B)*p+2*C*L := by
  dsimp only [firstM,firstG,firstZ]
  rw [(fast_exact a.pb.two_le).1,(fast_exact a.pb.two_le).2]
  let X := k*2^(k+1)+1
  let Y := 2^(k+1)-1
  let Z := (k+1)*2^(k+1)
  let A := X*moment b (j+1)
  let B := Y*geom b (j+1)
  let C := Z*scale b j
  let L := (i+1)*(f+1)
  have ap : 0 < A := Nat.mul_pos (Nat.succ_pos _) ((scale_pos a.pb.two_le j).trans
    (coarse a.pb.two_le a.jp).1)
  have cp : 0 < C := Nat.mul_pos (by unfold Z;positivity) (scale_pos a.pb.two_le j)
  have e : A*moment p (i+1)*moment q (f+1)+B*geom p (i+1)*geom q (f+1)=
      C*scale p i*scale q f := expanded a
  have t := (last_place (Nat.mul_pos ap ((scale_pos a.pp.two_le i).trans
    (coarse a.pp.two_le a.ip).1)) a.qp.two_le a.fp e).1
  have u : A*L+B < C*L := (before_last ap (Nat.succ_pos _) a.pp.two_le a.ip t).1
  have v := prime_product_bound a.pp.two_le a.pq.le a.ip a.fp e
  exact ⟨Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_right _ _) u),u,
    product_barrier a.pp.two_le cp (by unfold L;positivity : 0 < L) v⟩
lemma corr {k b j p i q f d z : ℕ} (a : OrderedFour k b j p i q f)
    (hd : 0 < d) (dl : d ≤ (i+1)*(f+1)) (pos : 0 < z)
    (test : (firstM k b j*d+firstG k b j)*z+2*firstZ k b j*d ≤ firstZ k b j*d*z) :
    p < z :=
  lift_barrier hd dl pos (two_barriers a).2.2 test

lemma geom_eleven {p i : ℕ} (h : 11 ≤ p) (e : 0 < i) :
    20*geom p (i+1) ≤ 11*moment p (i+1) := by
  have m := (coarse (by omega : 2 ≤ p) e).1
  unfold scale at m
  have g : 10*geom p (i+1) ≤ 11*p^i := (ratio_ceiling (by decide : 2 ≤ 11) h e).2
  linarith only [g,m,Nat.mul_le_mul_right (p^i) e]

lemma eleven_ratio {k b j p i q f B P Q : ℕ}
    (a : OrderedFour k b j p i q f) (lo : 2 ≤ B) (hi : B ≤ b)
    (pl : 11 ≤ P) (ph : P ≤ p) (ql : 11 ≤ Q) (qh : Q ≤ q)
    (allow : 121*(2^(k+1)-1)*(B-1) ≤ 400*(k*2^(k+1)+1)) :
    ((k+1)*2^(k+1))*(B-1)*(P-1)*(Q-1) ≤ (k*2^(k+1)+1)*B*P*Q := by
  let X := k*2^(k+1)+1
  let Y := 2^(k+1)-1
  let Z := (k+1)*2^(k+1)
  have b1 := (coarse a.pb.two_le a.jp).1
  have r : (B-1)*moment b (j+1)+geom b (j+1) ≤ B*scale b j := by
    have v := Nat.sub_add_cancel (by omega : 1 ≤ b)
    have w := Nat.sub_add_cancel (by omega : 1 ≤ B)
    have u := Nat.sub_add_cancel hi
    linarith only [(telescoping a.pb.two_le j).2,Nat.mul_le_mul_left (b-B) b1.le,
      congrArg (fun z : ℕ => z*moment b (j+1)) v,congrArg (fun z : ℕ => z*moment b (j+1)) w,
      congrArg (fun z : ℕ => z*moment b (j+1)) u,congrArg (fun z : ℕ => z*scale b j) u]
  have z : Y*(B-1)*(geom p (i+1)*geom q (f+1)) ≤ X*(moment p (i+1)*moment q (f+1)) := by
    have h := Nat.mul_le_mul (geom_eleven (pl.trans ph) a.ip) (geom_eleven (ql.trans qh) a.fp)
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 400)
    unfold X Y
    linarith only [Nat.mul_le_mul_left ((2^(k+1)-1)*(B-1)) h,
      Nat.mul_le_mul_right (moment p (i+1)*moment q (f+1)) allow]
  have d : Z*(B-1)*(scale p i*scale q f) ≤ X*B*(moment p (i+1)*moment q (f+1)) := by
    apply Nat.le_of_mul_le_mul_right _ (scale_pos a.pb.two_le j)
    have eq : X*moment b (j+1)*moment p (i+1)*moment q (f+1)+
        Y*geom b (j+1)*geom p (i+1)*geom q (f+1) = Z*scale b j*scale p i*scale q f := expanded a
    linarith only [congrArg (fun w : ℕ => w*(B-1)) eq,Nat.mul_le_mul_right (geom b (j+1)) z,
      Nat.mul_le_mul_right (X*moment p (i+1)*moment q (f+1)) r]
  change Z*(B-1)*(P-1)*(Q-1) ≤ X*B*P*Q
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (scale_pos a.pp.two_le i) (scale_pos a.qp.two_le f))
  have h := Nat.mul_le_mul (ratio_ceiling (by omega : 2 ≤ P) ph a.ip).1
    (ratio_ceiling (by omega : 2 ≤ Q) qh a.fp).1
  linarith only [Nat.mul_le_mul_left (X*B) h,Nat.mul_le_mul_right ((P-1)*(Q-1)) d]

lemma dyadic_factor {t : ℕ} (ht : 6 ≤ t) : 8*t ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ z hz ih =>
    rw [pow_succ]
    omega

lemma triple_bound {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f) (lo : 10 ≤ k) :
    b ≤ 3*k := by
  by_contra! h
  have bp := a.bp
  have pq := a.pq
  have bo := a.pb.eq_two_or_odd.resolve_left (by omega)
  have po := a.pp.eq_two_or_odd.resolve_left (by omega)
  have qo := a.qp.eq_two_or_odd.resolve_left (by omega)
  let D := 2^(k+1)
  have big : 8*(k+1) ≤ D := dyadic_factor (by omega)
  have allow : 121*(D-1)*(3*k+1-1) ≤ 400*(k*D+1) := by
    rw [Nat.add_sub_cancel]
    have w := Nat.mul_le_mul_right (3*k) (Nat.sub_le D 1)
    linarith only [w,Nat.zero_le (D*k)]
  have w := eleven_ratio a (by omega : 2 ≤ 3*k+1) (by omega)
    (by omega : 11 ≤ 3*k+3) (by omega) (by omega : 11 ≤ 3*k+5) (by omega) allow
  rw [show 3*k+1-1=3*k by omega,show 3*k+3-1=3*k+2 by omega,
    show 3*k+5-1=3*k+4 by omega] at w
  have strong : 3*(3*k+1)*(3*k+5) < 9*k*D := by
    linarith only [Nat.mul_le_mul_left (9*k) big,
      Nat.mul_le_mul_left k lo,lo]
  unfold D at strong
  linarith only [w,Nat.mul_lt_mul_of_pos_right strong (Nat.succ_pos k)]

lemma second_from_large {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (lo : 10 ≤ k) (high : k+2 ≤ b) : p < 4*(k+1)^2 := by
  let D := 2^(k+1)
  have big : 8*(k+1) ≤ D := dyadic_factor (by omega)
  have allow : 9*(D-1)*(k+2-1) ≤ 25*(k*D+1) := by
    rw [show k+2-1=k+1 by omega]
    linarith only [Nat.mul_le_mul_right (k+1) (Nat.sub_le D 1),
      Nat.mul_le_mul_right D lo,Nat.zero_le D]
  have hp := a.bp
  have ph : 6 ≤ p := by omega
  have w := first_ratio a (by omega : 2 ≤ k+2) high ph le_rfl ph a.pq.le allow
  rw [show k+2-1=k+1 by omega] at w
  have z : (D-(k+2))*p^2 ≤ 2*D*(k+1)^2*p := by
    have e : D-(k+2)+(k+2) = D := Nat.sub_add_cancel (by omega)
    have t : p*p+1 = (p-1)*(p-1)+2*p := by
      obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero a.pp.ne_zero
      rw [hx,Nat.succ_sub_one,Nat.succ_eq_add_one]; ring
    unfold D at e ⊢
    linarith only [w,congrArg (fun x : ℕ => x*p^2) e,
      congrArg (fun x : ℕ => 2^(k+1)*(k+1)^2*x) t,
      Nat.zero_le (2^(k+1)*(k+1)^2)]
  have hm := Nat.le_of_mul_le_mul_right (a:= (D-(k+2))*p) (b:=2*D*(k+1)^2)
    (by simpa only [pow_two,mul_assoc] using z) a.pp.pos
  have h : D < 2*(D-(k+2)) := by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=D)
  linarith only [Nat.mul_lt_mul_of_pos_right h a.pp.pos,hm]

lemma positive_prefix {D k S M G L : ℕ} (dp : 0 < D) (lp : 0 < L)
    (mc : G ≤ M)
    (top : (k*D+1)*M*L+(D-1)*G < (k+1)*D*S*L) :
    ∃ F H : ℕ, F+k*M=(k+1)*S ∧ F*L=H+G ∧ 0 < H := by
  have pos : k*M*L+G < (k+1)*S*L := by
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    linarith only [top,mc,Nat.le_mul_of_pos_right M lp,
      congrArg (fun x : ℕ => x*G) (Nat.sub_add_cancel dp)]
  have t : k*M < (k+1)*S :=
    Nat.lt_of_mul_lt_mul_right (show k*M*L < (k+1)*S*L by omega)
  obtain ⟨F,u⟩ := Nat.exists_eq_add_of_le t.le
  have v : G < F*L := by
    linarith only [pos,congrArg (fun x : ℕ => x*L) u]
  obtain ⟨H,w⟩ := Nat.exists_eq_add_of_le v.le
  exact ⟨F,H,by omega,by omega,by omega⟩
lemma digit_gap {D k S M G L R : ℕ} (dp : 0 < D) (lp : 0 < L)
    (mc : G ≤ M) (mt : M ≤ 2*S)
    (top : (k*D+1)*M*L+(D-1)*G < (k+1)*D*S*L)
    (digits : ∀ F H : ℕ, F+k*M=(k+1)*S → F*L=H+G → 0 < H → S*L ≤ R*H)
    (wide : 4*R ≤ D) :
    ((k*D+1)*M*L+(D-1)*G)*(4*(k+1)*R)+2*((k+1)*D*S)*L ≤
      ((k+1)*D*S)*L*(4*(k+1)*R) := by
  obtain ⟨F,H,u,v,h⟩ := positive_prefix dp lp mc top
  have s := digits F H u v h
  have e : (k+1)*D*S*L = (k*D+1)*M*L+(D-1)*G+(D*H+G-M*L) := by
    have d : M*L ≤ D*H+G := by
      linarith only [Nat.mul_le_mul_right L mt,s,Nat.mul_le_mul_right H wide,
        Nat.zero_le G,Nat.zero_le (R*H)]
    linarith only [congrArg (fun x : ℕ => D*L*x) u,congrArg (fun x : ℕ => D*x) v,
      congrArg (fun x : ℕ => x*G) (Nat.sub_add_cancel dp),Nat.sub_add_cancel d]
  have z : D*H ≤ 2*(D*H+G-M*L) := by
    have t : 2*(M*L) ≤ D*H := by
      linarith only [Nat.mul_le_mul_right L mt,s,Nat.mul_le_mul_right H wide]
    omega
  linarith only [congrArg (fun x : ℕ => x*(4*(k+1)*R)) e,
    Nat.mul_le_mul_left (2*(k+1)*R) z,Nat.mul_le_mul_left (2*(k+1)*D) s]
def coarseP (k j : ℕ) := 72*k^5*(j+1)

lemma prefix_window {k : ℕ} (h : 50 ≤ k) :
    4*coarseP k 21599 ≤ 2^(k+1) := by
  induction k, h using Nat.le_induction with
  | base => decide +kernel
  | succ z hz ih =>
    rw [pow_succ _ (z+1)]
    have t : 10*(z+1) ≤ 11*z := by omega
    have d : (z+1)^5 ≤ 2*z^5 := by
      linarith only [Nat.pow_le_pow_left t 5,Nat.zero_le (z^5)]
    unfold coarseP at *
    linarith only [d,ih]

end EvenFour245212

/- The leading coefficient yields a cubic estimate up to one exceptional case. -/

namespace EvenFour245212
open Finset

lemma leading_split {b c j r L a T : ℕ} (hc : c+1 = b) (hb : a+r*j = b)
    (ha : 0 < a) (hr : 0 < r)
    (ht : (c*a+r)*L = T+b*c) (hp : 0 < T) :
    L ≤ T ∨ (L < b ∧ j+1 ≤ T) := by
  by_cases high : b ≤ a*L
  · left
    linarith only [ht,Nat.mul_le_mul_left c high,Nat.le_mul_of_pos_left L hr]
  have z : a*L < b := lt_of_not_ge high
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le z.le
  have dp : 0 < d := by omega
  have pos : c*d < r*L := by
    linarith only [ht,hp,congrArg (fun x : ℕ => x*c) hd]
  have le : j*d < L := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right d (show r*j ≤ c by omega)).trans_lt pos
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt le)
  have w : r*j = (a*d)*j + (a*u+d) := by
    linarith only [hb,hd,congrArg (fun x : ℕ => x*a) hu]
  have small : a*d < r :=
    Nat.lt_of_mul_lt_mul_right (show (a*d)*j < r*j by omega)
  have ar : a ≤ r := (Nat.le_mul_of_pos_right _ dp).trans small.le
  right
  refine ⟨(Nat.le_mul_of_pos_left L ha).trans_lt z,?_⟩
  have low : (a*d+1)*(j+1)+a*u ≤ r*(j+1)+r*u :=
    Nat.add_le_add (Nat.mul_le_mul_right (j+1) small) (Nat.mul_le_mul_right u ar)
  linarith only [low,ht,w,congrArg (fun x : ℕ => x*c) hd,
    congrArg (fun x : ℕ => x*d) hb,congrArg (fun x : ℕ => x*d) hc,
    congrArg (fun x : ℕ => x*r) hu]

lemma leading_quotient {b c j r L a T : ℕ} (hc : c+1=b) (hb : a+r*j=b)
    (ha : 0 < a) (hr : 0 < r)
    (ht : (c*a+r)*L = T+b*c) (hp : 0 < T) : (j+1)*L ≤ b*T := by
  rcases leading_split hc hb ha hr ht hp with v|⟨u,v⟩
  · have := Nat.le_mul_of_pos_left j hr
    exact Nat.mul_le_mul (by omega) v
  rw [mul_comm b]
  exact Nat.mul_le_mul v u.le

lemma leading_digits {k b j c r F : ℕ} (h : 2 ≤ b) (hc : c+1 = b) (hk : k=c+r)
    (eq : F+k*moment b (j+1)=(k+1)*scale b j) :
    c^2*F+k+c*(r*j)*b^j=(c*b+r)*b^j := by
  obtain ⟨g,m⟩ := telescoping h j
  rw [show b-1=c by omega] at g m
  unfold scale at eq m
  rw [← hc] at g m eq ⊢
  rw [hk] at eq ⊢
  linarith only [congrArg (fun x : ℕ => c^2*x) eq,
    congrArg (fun x : ℕ => c*(c+r)*x) m,congrArg (fun x : ℕ => (c+r)*x) g]

lemma prefix_length {k b j c r F : ℕ} (h : 5 ≤ b) (hc : c+1=b) (hk : k=c+r)
    (jp : 2 ≤ j) (eq : F+k*moment b (j+1)=(k+1)*scale b j) : r*j ≤ b := by
  by_contra! hi
  have high : c*b+r ≤ c*(r*j) := by
    by_cases small : r ≤ c
    · linarith only [small,Nat.mul_le_mul_left c hi]
    have t : b+r ≤ r*j := by
      have := Nat.mul_le_mul_left r jp
      omega
    have low : 2*r ≤ r*j := by rw [mul_comm];exact Nat.mul_le_mul_left r jp
    linarith only [Nat.mul_le_mul_left c t,Nat.mul_le_mul_right (r*j) (show 4 ≤ c by omega),
      Nat.mul_le_mul_left c low,Nat.mul_le_mul_right r (show 4 ≤ c by omega)]
  have l := leading_digits (by omega : 2 ≤ b) hc hk eq
  linarith only [l,Nat.mul_le_mul_right (b^j) high,Nat.zero_le (c^2*F),
    show 0 < k by omega]

lemma leading_tail {k b j c r F L H a : ℕ} (h : 3 ≤ b) (hc : c+1=b) (hk : k=c+r)
    (hb : a+r*j=b)
    (eq : F+k*moment b (j+1)=(k+1)*scale b j) (he : F*L=H+geom b (j+1))
    (hl : 0 < L) (hp : 0 < H) :
    ∃ T : ℕ, 0 < T ∧ (c*a+r)*L = T+b*c ∧ c^2*H+k*L = T*b^j+c := by
  have z := leading_digits (by omega : 2 ≤ b) hc hk eq
  have u := (telescoping (by omega : 2 ≤ b) j).1
  rw [show b-1=c by omega] at u
  have t : c^2*H+k*L+b*c*b^j=(c*a+r)*L*b^j+c := by
    linarith only [congrArg (fun x : ℕ => x*L) z,congrArg (fun x : ℕ => c*x) u,
      congrArg (fun x : ℕ => c^2*x) he,congrArg (fun x : ℕ => c*x*L*b^j) hb]
  have low : b*c < (c*a+r)*L := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b^j)
    have : 0 < c := by omega
    have := Nat.mul_pos (pow_pos this 2) hp
    have := Nat.le_mul_of_pos_right k hl
    omega
  obtain ⟨T,ht⟩ := Nat.exists_eq_add_of_le low.le
  refine ⟨T,by omega,by omega,?_⟩
  linarith only [t,congrArg (fun x : ℕ => x*b^j) ht]

lemma digit_scale {b k j L T H B c N : ℕ} (hc : c+1=b) (hp : 0 < T)
    (bound : (j+1)*L ≤ N*T) (lo : 2*k*L ≤ T*B)
    (eq : c^2*H+k*L = T*B+c) :
    (j+1)*B*L ≤ 2*N*b^2*H := by
  have high : T*B ≤ 2*b^2*H := by
    linarith only [lo,eq,Nat.zero_le c,Nat.mul_le_mul_right H
      (Nat.pow_le_pow_left (by omega : c ≤ b) 2)]
  apply Nat.le_of_mul_le_mul_right _ hp
  linarith only [Nat.mul_le_mul_left ((j+1)*L) high,Nat.mul_le_mul_right (2*b^2*H) bound]

lemma leading_regular {b k c r a j L H T : ℕ}
    (hc : c+1=b) (hk : k=c+r) (hb : a+r*j=b) (bl : 5 ≤ b) (jl : 2 ≤ j)
    (ha : 0 < a) (hr : 0 < r)
    (ht : (c*a+r)*L = T+b*c) (hp : 0 < T)
    (eq : c^2*H+k*L = T*b^j+c) :
    scale b j*L ≤ 2*b^3*H := by
  have hi : 2*k ≤ 3*b := by
    have := Nat.mul_le_mul_left r jl
    omega
  have bp : 0 < b := by omega
  have low : 2*k*L ≤ T*b^j := by
    rcases leading_split hc hb ha hr ht hp with v|⟨u,v⟩
    · have h : 2*k ≤ b^j :=
        (hi.trans (by nlinarith : 3*b ≤ b^2)).trans (Nat.pow_le_pow_right bp jl)
      rw [mul_comm T]
      exact Nat.mul_le_mul h v
    have h : 3*b*b ≤ T*b^j := by
      rw [mul_assoc,← pow_two]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right bp jl)
    exact (Nat.mul_le_mul hi u.le).trans h
  have w := digit_scale hc hp (leading_quotient hc hb ha hr ht hp) low eq
  unfold scale
  linarith only [w]

lemma leading_center {b k c j L H T : ℕ}
    (hc : c+1=b) (hk : k=c) (bl : 50 ≤ b) (jl : 2 ≤ j) (jh : j < 21600)
    (hl : 2 ≤ L) (ht : (c*b)*L = T+b*c) (hp : 0 < T)
    (eq : c^2*H+k*L = T*b^j+c) :
    scale b j*L ≤ 2*b^3*H := by
  have hi : c*b*L ≤ 2*T := by
    linarith only [ht,Nat.mul_le_mul_left (c*b) hl]
  have low : 2*k*L ≤ T*b^j := by
    have h : 2*k ≤ c*b := by
      linarith only [Nat.mul_le_mul_left c bl,hk,Nat.zero_le c]
    exact (Nat.mul_le_mul_right L h).trans (hi.trans (by
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left T ((show 2 ≤ b by omega).trans
        (Nat.le_self_pow (by omega) b))))
  have m : (j+1)*L ≤ b*T := by
    have v : 2*(j+1) ≤ b*(c*b) := by
      have := Nat.mul_le_mul bl (Nat.mul_le_mul (show 49 ≤ c by omega) bl)
      omega
    linarith only [Nat.mul_le_mul_right L v,Nat.mul_le_mul_left b hi]
  have w := digit_scale hc hp m low eq
  unfold scale
  linarith only [w]

lemma leading_edge {b c L H T : ℕ} (hc : c+1=b) (bl : 5 ≤ b)
    (ht : L = T+b*c) (hp : 0 < T)
    (eq : c^2*H+b*L = T*b^b+c) :
    scale b b*L ≤ 2*((b+1)*b^2)*b^2*H := by
  have high : L ≤ b^2*T := by
    have z : 1+b*c ≤ b^2 := by rw [← hc];nlinarith
    linarith only [ht,Nat.mul_le_mul_right T z,Nat.le_mul_of_pos_right (b*c) hp]
  have low : 2*b*L ≤ T*b^b := by
    have h : 2*b*b^2 ≤ b^b := by
      have := Nat.pow_le_pow_right (by omega : 0 < b) (show 4 ≤ b by omega)
      linarith only [this,Nat.mul_le_mul_right (b^3) (show 2 ≤ b by omega)]
    linarith only [Nat.mul_le_mul_left (2*b) high,Nat.mul_le_mul_right T h]
  apply digit_scale hc hp _ low eq
  rw [mul_assoc (b+1) (b^2)]
  exact Nat.mul_le_mul_left _ high

lemma leading_one {b L F H : ℕ} (bl : 3 ≤ b) (hp : 0 < H)
    (he : F*L=H+geom b (1+1)) :
    scale b 1*L ≤ 2*b^3*H := by
  have v : geom b (1+1)=1+b := by simp [geom,sum_range_succ]
  have fl : 0 < F := Nat.pos_of_mul_pos_right (show 0 < F*L by omega)
  have w : L ≤ b^2*H := by
    have h : 2+b ≤ b^2 := by nlinarith
    linarith only [v,he,Nat.le_mul_of_pos_left L fl,
      Nat.le_mul_of_pos_right (1+b) hp,Nat.mul_le_mul_right H h]
  unfold scale
  rw [pow_one]
  linarith only [Nat.mul_le_mul_left (2*b) w]

lemma leading_alternative {k b j L F H : ℕ}
    (pr : Nat.Prime b) (lo : b ≤ k+1) (kl : 50 ≤ k) (kb : k < 2*b)
    (jl : 0 < j) (jh : j < 21600) (hl : 2 ≤ L)
    (eq : F+k*moment b (j+1)=(k+1)*scale b j) (he : F*L=H+geom b (j+1))
    (h : 0 < H) :
    scale b j*L ≤ 2*b^3*H ∨
    (k=b ∧ j=b ∧ 1+b*(b-1) ≤ L ∧ scale b j*L ≤ 2*((b+1)*b^2)*b^2*H) := by
  have bl : 5 ≤ b := by omega
  by_cases one : j=1
  · subst j
    exact Or.inl (leading_one (by omega) h he)
  let c := b-1
  let r := k-c
  have hc : c+1=b := by unfold c;omega
  have hk : k=c+r := by unfold r;omega
  have jl2 : 2 ≤ j := by omega
  have len := prefix_length bl hc hk jl2 eq
  obtain ⟨a,u⟩ := Nat.exists_eq_add_of_le len
  have hb : a+r*j=b := by omega
  obtain ⟨T,hp,ht,tail⟩ := leading_tail (by omega) hc hk hb eq he (by omega) h
  rcases Nat.eq_zero_or_pos r with z|hr
  · rw [z,zero_mul,add_zero] at hb
    rw [hb,z,add_zero] at ht
    exact Or.inl (leading_center hc (by omega) (by omega) jl2 jh hl ht hp tail)
  rcases Nat.eq_zero_or_pos a with z|ha
  · rw [z,zero_add] at hb
    have rh : r=1 := (Nat.dvd_prime pr).mp (show r ∣ b from ⟨j,hb.symm⟩) |>.resolve_right
      (by have := Nat.mul_le_mul_left r jl2;omega)
    rw [rh,one_mul] at hb
    rw [z,mul_zero,zero_add,rh,one_mul] at ht
    have u : k=b := by omega
    refine Or.inr ⟨u,hb,by change 1+b*c ≤ L;omega,?_⟩
    rw [hb,u] at tail
    rw [hb]
    exact leading_edge hc bl ht hp tail
  exact Or.inl (leading_regular hc hk hb bl jl2 ha hr ht hp tail)

end EvenFour245212

/- Exclusion of the exceptional case and a quartic prime bound. -/

namespace EvenFour245212
open Finset

lemma witness_prime {k b j p i q f R F H : ℕ} (a : OrderedFour k b j p i q f)
    (kl : 50 ≤ k) (rp : 0 < R) (top : R ≤ coarseP k 21599)
    (u : F+k*moment b (j+1)=(k+1)*scale b j)
    (v : F*((i+1)*(f+1))=H+geom b (j+1))
    (lim : scale b j*((i+1)*(f+1)) ≤ R*H) :
    p < 4*(k+1)*R := by
  let L := (i+1)*(f+1)
  have lp : 0 < L := by unfold L;positivity
  have bp := a.pb.two_le
  have c := coarse bp a.jp
  have t := two_barriers a
  dsimp only [firstZ,firstM,firstG] at t
  rw [(fast_exact bp).1,(fast_exact bp).2] at t
  have m : moment b (j+1) ≤ 2*scale b j :=
    by simpa using (ratio_ceiling (by decide : 2 ≤ 2) bp a.jp).1
  apply corr a lp le_rfl (by positivity)
  unfold firstM firstG firstZ
  rw [(fast_exact bp).1,(fast_exact bp).2]
  refine digit_gap (Nat.two_pow_pos _) lp (c.2.2.trans c.1.le) m t.2.1 ?_
    ((Nat.mul_le_mul_left 4 top).trans (prefix_window kl))
  intro F' H' u' v' _
  have fe : F'=F := by omega
  rw [fe] at v'
  rw [show H'=H from Nat.add_right_cancel (v'.symm.trans v)]
  exact lim

lemma admissible_costs {k b : ℕ} (kl : 50 ≤ k) (bl : 3 ≤ b) (lo : b ≤ k+1) :
    2*b^3 ≤ coarseP k 21599 ∧ 2*((b+1)*b^2)*b^2 ≤ coarseP k 21599 := by
  have v : b ≤ 2*k := by omega
  have w : b+1 ≤ 2*k := by omega
  have h : 2*((b+1)*b^2)*b^2 ≤ coarseP k 21599 := by
    unfold coarseP
    have d := Nat.pow_le_pow_left v 4
    linarith only [Nat.mul_le_mul w d,Nat.zero_le (k^5)]
  refine ⟨le_trans ?_ h,h⟩
  have d : 1 ≤ (b+1)*b := Nat.mul_pos (Nat.succ_pos b) (by omega)
  linarith only [Nat.mul_le_mul_right (b^3) d]

theorem fourth_or_sixth {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (kl : 50 ≤ k) (jh : j < 21600) (lo : b ≤ k+1) :
    p < 8*(k+1)*b^3 ∨
    (k=b ∧ j=b ∧ 1+b*(b-1) ≤ (i+1)*(f+1) ∧ p < 8*(b+1)^2*b^4) := by
  have bp := a.pb.two_le
  have c := coarse bp a.jp
  have bl := a.b3
  have t := two_barriers a
  dsimp only [firstZ,firstM,firstG] at t
  rw [(fast_exact bp).1,(fast_exact bp).2] at t
  obtain ⟨F,H,u,v,h⟩ := positive_prefix (Nat.two_pow_pos _) (Nat.mul_pos (Nat.succ_pos _)
    (Nat.succ_pos _)) (c.2.2.trans c.1.le) t.2.1
  have il := a.ip
  have hl : 2 ≤ (i+1)*(f+1) := (show 2 ≤ i+1 by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos f))
  have top := admissible_costs kl bl lo
  rcases leading_alternative a.pb lo kl (lower_power a) a.jp jh hl u v h with m|⟨r,s,w,m⟩
  · left
    exact (witness_prime a kl (by positivity) top.1 u v m).trans_eq (by ring)
  refine Or.inr ⟨r,s,w,?_⟩
  exact (witness_prime a kl (by positivity) top.2 u v m).trans_eq (by rw [r];ring)

lemma second_pressure {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f) :
    let D := 2^(k+1)
    let X := (k*D+1)*moment b (j+1)
    let Z := (k+1)*D*scale b j
    X*(2*p+1) < Z*(2*p) := by
  intro D X Z
  have bpos := (scale_pos a.pb.two_le j).trans (coarse a.pb.two_le a.jp).1
  have xp : 0 < X := Nat.mul_pos (Nat.succ_pos _) bpos
  have pp := (scale_pos a.pp.two_le i).trans (coarse a.pp.two_le a.ip).1
  have wp := pow_pos a.pp.pos i
  have g : X*moment p (i+1) < Z*scale p i := by
    apply Nat.lt_of_mul_lt_mul_right (a:=scale q f)
    have v := Nat.mul_lt_mul_of_pos_left (coarse a.qp.two_le a.fp).1 (Nat.mul_pos xp pp)
    apply lt_of_lt_of_le v
    exact (Nat.le_add_right _ _).trans_eq (expanded a)
  have cut : X*((i+1)*p+i) < Z*(i+1)*p := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p^i)
    unfold scale at g
    linarith only [Nat.mul_lt_mul_of_pos_left g a.pp.pos,
      Nat.mul_le_mul_left X (local_pair a.pp.two_le a.ip).2.2.1]
  apply Nat.lt_of_mul_lt_mul_right (a:=i+1)
  linarith only [cut,Nat.mul_le_mul_left X a.ip]

lemma edge_at_least {b p i q f : ℕ} (a : OrderedFour b b b p i q f) :
    b*(b+1)*(b-1)^2 < 2*p := by
  let D := 2^(b+1)
  let c := b-1
  have bl := a.b3
  have cp : 0 < c := by unfold c;omega
  have hc : c+1=b := by unfold c;omega
  have g := (two_barriers a).1
  unfold firstM firstZ at g
  rw [(fast_exact a.pb.two_le).1] at g
  have lt : b*moment b (b+1) < (b+1)*scale b b := by
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    unfold D
    linarith only [g,Nat.zero_le (moment b (b+1))]
  obtain ⟨F,u⟩ := Nat.exists_eq_add_of_le lt.le
  have eq : F+b*moment b (b+1)=(b+1)*scale b b := by omega
  have dig := leading_digits a.pb.two_le hc (k:=b) (r:=1) hc.symm eq
  have d : c^2*F+b=b^b := by linarith only [dig]
  have z : b*scale b b < 2*p*F := by
    have ep := second_pressure a
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    have w := Nat.mul_le_mul_left (b*D) (coarse a.pb.two_le a.jp).1.le
    unfold D at w ⊢
    dsimp only at ep
    linarith only [ep,w,congrArg (fun x : ℕ => 2*p*2^(b+1)*x) eq,
      Nat.zero_le (moment b (b+1)*(2*p+1))]
  apply Nat.lt_of_mul_lt_mul_right (a:=b^b)
  unfold scale at z
  change b*(b+1)*c^2*b^b < _
  linarith only [Nat.mul_lt_mul_of_pos_right z (pow_pos cp 2),
    congrArg (fun x : ℕ => 2*p*x) d,Nat.zero_le (2*p*b)]

lemma edge_length {b p i q f : ℕ} (a : OrderedFour b b b p i q f)
    (wide : 1+b*(b-1) ≤ (i+1)*(f+1))
    (small : 2^b*b^b*p^i*q^f < 2^21600) : b < 350 := by
  by_contra! h
  have d : 2*b ≤ i+f+2 := by
    have e : b*(b-1)+b=b^2 := by
      linarith only [congrArg (fun x : ℕ => x*b) (Nat.sub_add_cancel (by omega : 1 ≤ b))]
    by_contra! low
    have g : (i+f+2)^2 ≤ (2*b-1)^2 := Nat.pow_le_pow_left (by omega) _
    have z : (2*b-1)^2+4*b=4*b^2+1 := by
      have u : 2*b-1+1=2*b := Nat.sub_add_cancel (by omega)
      linarith only [congrArg (fun x : ℕ => x^2) u,u]
    have m : 4*((i+1)*(f+1)) ≤ (i+f+2)^2 := by nlinarith [sq_nonneg ((i:ℤ)-(f:ℤ))]
    linarith only [g,z,wide,e,m]
  have w : 2^27 ≤ p := by
    have y := Nat.mul_le_mul (Nat.mul_le_mul h (Nat.succ_le_succ h))
      (Nat.pow_le_pow_left (by omega : 349 ≤ b-1) 2)
    have v := y.trans_lt (edge_at_least a)
    omega
  have m : 2^(b+7*b+27*i+27*f) ≤ 2^b*b^b*p^i*q^f := by
    rw [pow_add,pow_add,pow_add,pow_mul,pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left w _))
      (Nat.pow_le_pow_left (w.trans a.pq.le) _)
  have lo : 21600 ≤ b+7*b+27*i+27*f := by omega
  exact small.not_ge ((Nat.pow_le_pow_right (Nat.zero_lt_succ 1) lo).trans m)

def edgePoint (b : ℕ) := b*(b+1)*(b-1)^2/2+1

def edgeBox (b : ℕ) :=
  let P := edgePoint b
  let S := pairSize b b b 21600 21600
  let U := 2*b
  let V := if b ≤ 52 then b-9 else 66*b/100+9
  let X := b+9
  let Y := (b-1)/2
  decide (S^4*P^8 < P^U) && decide (S^2*P^6 < P^V) &&
    decide (S^3*P^6 < P^X) && decide (S*P^4 < P^Y) &&
    decide (X*V ≤ b*(b-1)) && decide (U*Y ≤ b*(b-1))

lemma below_cap {x A B e t : ℕ} (xp : 0 < x)
    (h : x^e ≤ A) (v : A ≤ B) (w : B < x^t) : e+1 ≤ t :=
  lt_of_not_ge (fun z => w.not_ge ((Nat.pow_le_pow_right xp z).trans (h.trans v)))

lemma edge_box_false {b p i q f : ℕ} (a : SharpData b b b p i q f)
    (wide : 1+b*(b-1) ≤ (i+1)*(f+1)) (test : edgeBox b=true) : False := by
  have el : edgePoint b ≤ p := by
    have w := edge_at_least a.a
    unfold edgePoint
    omega
  have ep : 0 < edgePoint b := Nat.succ_pos _
  obtain ⟨x,y,z⟩ := pair_tests a ep el
  have s : pairSize b b b i f ≤ pairSize b b b 21600 21600 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ a.ih.le)) (Nat.succ_le_succ a.fh.le)
  unfold edgeBox at test
  dsimp only at test
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨⟨x1,y1⟩,x2⟩,y2⟩,l⟩,r⟩ := test
  have u := below_cap ep x (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left s 4)) x1
  have v := below_cap ep y (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left s 2)) y1
  have bad : b*(b-1) < (i+1)*(f+1) := by omega
  rcases z with w|w
  · have m := below_cap ep w (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left s 3)) x2
    exact bad.not_ge ((Nat.mul_le_mul m v).trans l)
  have m := below_cap ep w (Nat.mul_le_mul_right _ s) y2
  exact bad.not_ge ((Nat.mul_le_mul u m).trans r)

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 3600 in
lemma all_edges : intervalTest 50 300 edgeBox=true := by decide +kernel

lemma quartic_middle {k b j p i q f : ℕ} (a : SharpData k b j p i q f)
    (kl : 50 ≤ k) (small : 2^k*b^j*p^i*q^f < 2^21600) :
    (b ≤ k+1 → p < 8*(k+1)*b^3) ∧ (k+2 ≤ b → p < 4*(k+1)^2) ∧
    p < 8*(k+1)^4 := by
  have x (lo : b ≤ k+1) : p < 8*(k+1)*b^3 := by
    rcases fourth_or_sixth a.a kl a.jh lo with z|⟨rfl,rfl,v,_⟩
    · exact z
    have d := edge_length a.a v small
    exact False.elim (edge_box_false a v (interval_ok all_edges kl (by omega)))
  have y := second_from_large a.a (by omega)
  refine ⟨x,y,?_⟩
  by_cases lo : b ≤ k+1
  · have w := Nat.pow_le_pow_left lo 3
    exact (x lo).trans_le ((Nat.mul_le_mul_left (8*(k+1)) w).trans_eq (by ring))
  exact (y (by omega)).trans_le (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)))

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem middle_prime {n : ℕ} (hn : 0 < n) (two : 2 ∣ n)
    (hs : n.primeFactors.card=4) (ha : OeisA245212.a n = (σ 1 n : ℤ))
    (kl : 50 ≤ n.factorization 2) :
    ∃ b ∈ n.primeFactors, ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors,
    let k := n.factorization 2
    3 ≤ b ∧ b < p ∧ p < q ∧ k < 2*b ∧ b ≤ 3*k ∧
    (b ≤ k+1 → p < 8*(k+1)*b^3) ∧ (k+2 ≤ b → p < 4*(k+1)^2) ∧
    p < 8*(k+1)^4 := by
  obtain ⟨v,pr,he,h⟩ := dyadic_inputs hn two ha
  obtain ⟨b,hb,p,hp,q,hq,b3,bp,pq,r⟩ := ordered_four hs v pr
  have a := sharp_source hs v pr he h hb hp hq b3 bp pq r
  have cap := four_range hs v pr he h
  have first := (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
    (∏ x ∈ n.primeFactors, x^(n.factorization x))).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) cap)
  rw [r] at first
  exact ⟨b,hb,p,hp,q,hq,b3,bp,pq,lower_power a.a,triple_bound a.a (by omega),
    quartic_middle a kl first⟩

end EvenFour245212

/- A one-sided bound on the leading remainder before the largest prime is reached. -/

namespace EvenFour245212
open Finset

def topM (p e : ℕ) := p*((e+1)*(p-1)-1)
def topG (p : ℕ) := p*(p-1)
def topS (p e : ℕ) := (e+1)*(p-1)^2

lemma threshold_remainder {s : Finset ℕ} {e : ℕ → ℕ} {t R : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (eq : exactSum s e)
    (hr : (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) + R =
      2*(∏ i ∈ s, denom i (e i) t)) :
    t*R ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t) := by
  let a := fun i : ℕ => moment i (e i+1)
  let b := fun i : ℕ => geom i (e i+1)
  let p := fun i : ℕ => scale i (e i)
  let x := fun i : ℕ => numer i (e i) t
  let y := fun i : ℕ => numerG i (e i) t
  let d := fun i : ℕ => denom i (e i) t
  have ha := (two_errors s (fun i => a i*d i) (fun i => x i*p i) (fun i => a i*d i) t
    (fun i hi => (local_estimate (hp i hi) (he i hi) t).1)).1
  have hb := (two_errors s (fun i => b i*d i) (fun i => y i*p i) (fun i => p i*d i) t
    (fun i hi => (local_estimate (hp i hi) (he i hi) t).2)).1
  simp only [prod_mul_distrib] at ha hb
  change (∏ i ∈ s, a i)+(∏ i ∈ s, b i)=2*(∏ i ∈ s, p i) at eq
  change (∏ i ∈ s, x i)+(∏ i ∈ s, y i)+R=2*(∏ i ∈ s, d i) at hr
  have low : (∏ i ∈ s, a i) ≤ 2*(∏ i ∈ s, p i) := by omega
  change t*R ≤ 3*s.card*(∏ i ∈ s, d i)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ i ∈ s, p i from prod_pos
    (fun i hi => scale_pos (hp i hi) _))
  linarith only [ha,hb,Nat.mul_le_mul_right (s.card*(∏ i ∈ s, d i)) low,
    congrArg (fun z : ℕ => t*(z*(∏ i ∈ s, d i))) eq,
    congrArg (fun z : ℕ => z*(t*(∏ i ∈ s, p i))) hr]

lemma top_ratio (p e : ℕ) : topM p e ≤ (e+1)*topG p := by
  unfold topM topG
  linarith only [Nat.mul_le_mul_left p (Nat.sub_le ((e+1)*(p-1)) 1)]

lemma decrease_prefix {x e X Y Z : ℕ} (xl : 2 ≤ x)
    (slope : (x-1)*Y ≤ X)
    (h : X*moment x (e+1)+Y*geom x (e+1) ≤ Z*scale x e) :
    X*topM x e+Y*topG x ≤ Z*topS x e := by
  obtain ⟨m,g⟩ := closed xl e
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < x by omega) e)
  unfold topM topG topS
  unfold scale at h
  linarith only [slope,Nat.mul_le_mul_right ((x-1)^2) h,congrArg (fun w : ℕ => X*w) m,
    congrArg (fun w : ℕ => Y*w) g]

lemma main_below {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f) (near : b ≤ k+1) :
    (topM 2 k*topM b j*(f+1))*moment p (i+1) +
    (topG 2*topG b)*geom p (i+1) ≤
    (2*(topS 2 k*topS b j)*(f+1))*scale p i := by
  let X := moment 2 (k+1)*moment p (i+1)*(f+1)
  let Y := geom 2 (k+1)*geom p (i+1)
  let Z := 2*scale 2 k*scale p i*(f+1)
  have he : X*moment b (j+1)+Y*geom b (j+1) ≤ Z*scale b j := by
    have old := a.eq
    unfold fourTerm at old
    have m := (coarse a.qp.two_le a.fp).1
    unfold scale at m old
    apply Nat.le_of_mul_le_mul_right _ (pow_pos a.qp.pos f)
    unfold X Y Z scale
    linarith only [old,Nat.mul_le_mul_left
      (moment 2 (k+1)*moment b (j+1)*moment p (i+1)) m.le,Nat.mul_le_mul_left
      (geom 2 (k+1)*geom b (j+1)*geom p (i+1)) (coarse a.qp.two_le a.fp).2.1.le]
  have pc := (coarse a.pp.two_le a.ip).2.2.trans (coarse a.pp.two_le a.ip).1.le
  have yb : (b-1)*Y ≤ X := by
    have d : (b-1)*geom 2 (k+1) ≤ moment 2 (k+1) := by
      obtain ⟨m,g,_⟩ := dyad a.kp
      rw [pow_succ'] at g
      unfold scale at m
      linarith only [g,m,congrArg (fun x : ℕ => k*x) g,
        Nat.mul_le_mul_right (geom 2 (k+1)) (show b-1 ≤ k by omega),Nat.succ_pos k]
    unfold X Y
    rw [← mul_assoc]
    exact (Nat.mul_le_mul d pc).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have mid := decrease_prefix a.pb.two_le yb he
  let U := topM b j*moment p (i+1)*(f+1)
  let V := topG b*geom p (i+1)
  let W := 2*topS b j*scale p i*(f+1)
  have old : U*moment 2 (k+1)+V*geom 2 (k+1) ≤ W*scale 2 k := by
    unfold X Y Z at mid
    unfold U V W
    linarith only [mid]
  have vu : (2-1)*V ≤ U := by
    have g : topG b ≤ topM b j := by
      unfold topG topM
      have := a.b3
      have := Nat.mul_le_mul_right (b-1) (show 2 ≤ j+1 by have := a.jp;omega)
      exact Nat.mul_le_mul_left _ (by omega)
    rw [show (2:ℕ)-1=1 by decide,one_mul]
    exact (Nat.mul_le_mul g pc).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have z := decrease_prefix (by decide : 2 ≤ 2) vu old
  unfold U V W at z
  linarith only [z]

lemma residue_choice {i E B C d R L : ℕ} (h : 0 < R) (hi : 0 < i)
    (hd : 0 < d) (hb : E ≤ L*B)
    (eq : R+(i*E+B)*d+((i+1)*E+B)*d^2=C*d^2+E) :
    d ≤ L ∨ d ≤ i*R+B := by
  by_cases z : d ≤ L
  · exact Or.inl z
  right
  have w : (i+1)*E+B < C := by
    by_contra! u
    have le : E ≤ (i*E+B)*d := ((Nat.le_mul_of_pos_left E hi).trans (Nat.le_add_right _ _)).trans
      (Nat.le_mul_of_pos_right _ hd)
    linarith only [eq,h,le,Nat.mul_le_mul_right (d^2) u]
  obtain ⟨A,t⟩ := Nat.exists_eq_add_of_le w.le
  have ap : 0 < A := by omega
  have e : R+(i*E+B)*d=A*d*d+E := by
    linarith only [eq,congrArg (fun x : ℕ => x*d^2) t]
  rcases lt_trichotomy (A*d) (i*E+B) with x|x|x
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le x.le
    have v : E=R+u*d := by linarith only [e,congrArg (fun y : ℕ => y*d) hu]
    have ub : u ≤ B := by
      apply Nat.le_of_mul_le_mul_right _ hd
      linarith only [v,h,hb,Nat.mul_le_mul_right B (le_of_not_ge z)]
    have id : i*R+B+i*u*d=A*d+u := by
      linarith only [hu,congrArg (fun y : ℕ => i*y) v]
    have y : i*u < A := by
      by_contra! u0
      linarith only [id,ub,Nat.mul_pos hi h,Nat.mul_le_mul_right d u0]
    linarith only [id,Nat.mul_le_mul_right d y,Nat.zero_le u]
  · have re : E=R := by linarith only [e,congrArg (fun y : ℕ => y*d) x]
    rw [re] at x
    linarith only [x,Nat.le_mul_of_pos_left d ap]
  have l : d ≤ R := by
    linarith only [e,Nat.mul_le_mul_right d x,Nat.zero_le E]
  have p := Nat.le_mul_of_pos_left R hi
  omega

lemma second_choice {X B C p i f R L : ℕ} (p2 : 2 ≤ p) (hi : 0 < i)
    (h : 0 < R) (hb : X*(f+1) ≤ L*B)
    (eq : X*topM p i*(f+1)+B*topG p+R=C*topS p i*(f+1)) :
    p-1 ≤ L ∨ p-1 ≤ i*R+B := by
  have w : 0 < p-1 := by omega
  have z : ((i+1)*(p-1)-1)+1=(i+1)*(p-1) := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) w)
  apply residue_choice (C:=C*(i+1)*(f+1)) h hi w hb
  unfold topM topG topS at eq
  have g : p=(p-1)+1 := by omega
  have e : X*((p-1)+1)*((i+1)*(p-1)-1)*(f+1)+B*((p-1)+1)*(p-1)+R =
      C*((i+1)*(p-1)^2)*(f+1) := by
    rw [← g]
    linarith only [eq]
  linarith only [e,congrArg (fun x : ℕ => X*((p-1)+1)*x*(f+1)) z]

lemma choice_square {p i B L R : ℕ} (h : 0 < R)
    (alt : p-1 ≤ L ∨ p-1 ≤ i*R+B) :
    p^2 ≤ max ((L+1)^2) (2*i*p+(B+1)^2)*R := by
  rcases alt with a|a
  · exact le_trans ((Nat.pow_le_pow_left (show p ≤ L+1 by omega) 2).trans
      (le_max_left _ _)) (Nat.le_mul_of_pos_right _ h)
  have w : 2*p*(B+1) ≤ p^2+(B+1)^2 := by
    nlinarith [sq_nonneg ((p:ℤ)-(B+1:ℤ))]
  apply le_trans _ (Nat.mul_le_mul_right R (le_max_right _ _))
  linarith only [w,Nat.mul_le_mul_right (2*p) (show p ≤ i*R+B+1 by omega),
    Nat.le_mul_of_pos_right ((B+1)^2) h]

lemma leading_not_above {x e X Y Z : ℕ} (xl : 2 ≤ x) (wide : Y*(x-1) < x^e)
    (h : X*moment x (e+1)+Y*geom x (e+1) ≤ Z*scale x e) :
    X*topM x e+Y*topG x ≤ Z*topS x e := by
  obtain ⟨m,g⟩ := closed xl e
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_right (a:=x^e)
  unfold topM topG topS
  unfold scale at h
  linarith only [wide,Nat.mul_le_mul_right ((x-1)^2) h,congrArg (fun w : ℕ => X*w) m,
    congrArg (fun w : ℕ => Y*w) g,Nat.zero_le X]

def trimmedPrice (T b p I : ℕ) :=
  T*b^2*max ((T/24+1)^2) (2*I*p+(4*b^2+1)^2)

lemma trimmed_mono {T b p I x y z u : ℕ}
    (ht : T ≤ x) (hb : b ≤ y) (hp : p ≤ z) (hu : I ≤ u) :
    trimmedPrice T b p I ≤ trimmedPrice x y z u :=
  Nat.mul_le_mul (Nat.mul_le_mul ht (Nat.pow_le_pow_left hb 2)) (max_le_max
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.div_le_div_right ht)) 2)
    (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hu) hp)
      (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hb 2))) 2)))

lemma low_price {T b p i : ℕ} (ht : 12 ≤ T) (hb : 3 ≤ b) (hi : 0 < i) :
    512 ≤ trimmedPrice T b p i ∧ p ≤ trimmedPrice T b p i := by
  have v := Nat.pow_le_pow_left hb 2
  have big : 512 ≤ (4*b^2+1)^2 :=
    (by decide : 512 ≤ (4*(3:ℕ)^2+1)^2).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_left 4 v)) 2)
  have lp : 0 < T*b^2 := by positivity
  have r : 2*i*p+(4*b^2+1)^2 ≤ trimmedPrice T b p i :=
    (le_max_right _ _).trans (Nat.le_mul_of_pos_left _ lp)
  have := Nat.le_mul_of_pos_left p (show 0 < 2*i by positivity)
  omega

lemma residual_bound {k b j p i q f t T : ℕ} (a : OrderedFour k b j p i q f)
    (tt : T=12*((k+1)*(j+1)*(i+1)*(f+1)))
    (near : b ≤ k+1) (big : T*b^2*p^2 < p^i)
    (nz : topM 2 k*topM b j*topM p i*(f+1)+topG 2*topG b*topG p ≠
      2*(topS 2 k*topS b j*topS p i)*(f+1))
    (bound : ∀ R : ℕ, topM 2 k*topM b j*topM p i*(f+1)+topG 2*topG b*topG p+R =
      2*(topS 2 k*topS b j*topS p i)*(f+1) → t*R ≤ T*b^2*p^2) :
    t ≤ trimmedPrice T b p i := by
  have g : topG 2*topG b ≤ 2*b^2 := by
    change 2*(b*(b-1)) ≤ 2*b^2
    linarith only [Nat.mul_le_mul_left b (Nat.sub_le b 1)]
  have th : 2 ≤ T := by
    rw [tt]
    exact (by decide : 2 ≤ 12).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have wide : topG 2*topG b*(p-1) < p^i := by
    apply lt_of_le_of_lt _ big
    exact Nat.mul_le_mul (g.trans (Nat.mul_le_mul_right _ th)) ((Nat.sub_le p 1).trans
      (Nat.le_self_pow (by decide) _))
  have u := leading_not_above a.pp.two_le wide (main_below a near)
  have le : topM 2 k*topM b j*topM p i*(f+1)+topG 2*topG b*topG p ≤
      2*(topS 2 k*topS b j*topS p i)*(f+1) := by
    linarith only [u]
  obtain ⟨R,hr⟩ := Nat.exists_eq_add_of_le le
  have rp : 0 < R := by omega
  have hb : topM 2 k*topM b j*(f+1) ≤
      ((k+1)*(j+1)*(f+1))*(topG 2*topG b) := by
    linarith only [Nat.mul_le_mul_right (f+1)
      (Nat.mul_le_mul (top_ratio 2 k) (top_ratio b j))]
  have m := second_choice a.pp.two_le a.ip rp hb (C:=2*(topS 2 k*topS b j)) (by
    linarith only [hr])
  have l : (k+1)*(j+1)*(f+1) ≤ T/24 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    linarith only [tt,Nat.mul_le_mul_left ((k+1)*(j+1)*(f+1)) (show 2 ≤ i+1 by have := a.ip;omega)]
  let v := max ((T/24+1)^2) (2*i*p+(4*b^2+1)^2)
  have h : p^2 ≤ v*R := (choice_square rp m).trans (Nat.mul_le_mul_right R
    (max_le_max (Nat.pow_le_pow_left (Nat.succ_le_succ l) 2)
      (Nat.add_le_add (le_refl (2*i*p)) (Nat.pow_le_pow_left (Nat.succ_le_succ
        (show topG 2*topG b ≤ 4*b^2 by omega)) 2))))
  apply Nat.le_of_mul_le_mul_right _ rp
  exact (bound _ hr.symm).trans ((Nat.mul_le_mul_left (T*b^2) h).trans_eq
    (mul_assoc (T*b^2) v R).symm)

def orderStart (k b j p i q f : ℕ) : Prop :=
  let T := 12*((k+1)*(j+1)*(i+1)*(f+1))
  ∀ t : ℕ, t ≤ 2^k → t ≤ b^j → t ≤ p^i → t ≤ q → T*b^2*p^2 < p^i →
    t ≤ trimmedPrice T b p i

set_option maxHeartbeats 1300000 in
lemma order_start {s : Finset ℕ} {e : ℕ → ℕ} {b p q : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ s, z x) = z 2*z b*z p*z q)
    (a : OrderedFour (e 2) b (e b) p (e p) q (e q)) :
    orderStart (e 2) b (e b) p (e p) q (e q) := by
  unfold orderStart
  intro T t qd qb qp tq big
  have b3 := a.b3
  have bp := a.bp
  have th : 12 ≤ T := Nat.le_mul_of_pos_right _ (by positivity)
  have simple := low_price (p:=p) th b3 a.ip
  by_cases kl : e 2 < 10
  · exact (qd.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : e 2 ≤ 9))).trans simple.1
  by_cases small : t ≤ p
  · exact small.trans simple.2
  have mid := four_ordinary hs two pr he eq (t:=t) ⟨2,two,qd⟩
  have den : 3*s.card*(∏ x ∈ s, denom x (e x) t) ≤ T*b^2*p^2 := by
    rw [hs,sel]
    simp only [denom,if_neg (by omega : ¬t ≤ 2),if_neg (by omega : ¬t ≤ b),
      if_neg small,if_pos qd,if_pos qb,if_pos qp,if_pos tq]
    have w := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le b 1) 2)
      (Nat.pow_le_pow_left (Nat.sub_le p 1) 2)
    unfold T
    norm_num
    linarith only [Nat.mul_le_mul_left ((e 2+1)*(e b+1)*(e p+1)*(e q+1)) w]
  by_cases near : b ≤ e 2+1
  · apply residual_bound a rfl near big
    · intro bad
      apply mid
      simp only [saturated,sel,numer,numerG,denom,if_neg (by omega : ¬t ≤ 2),
        if_neg (by omega : ¬t ≤ b),if_neg small,if_pos qd,if_pos qb,if_pos qp,if_pos tq]
      simpa only [topM,topG,topS,mul_one,mul_assoc] using bad
    intro R hr
    apply le_trans _ den
    exact threshold_remainder (t:=t) (R:=R) (fun i hi => (pr i hi).two_le) he eq (by
      simp only [sel,numer,numerG,denom,if_neg (by omega : ¬t ≤ 2),if_neg (by omega : ¬t ≤ b),
        if_neg small,if_pos qd,if_pos qb,if_pos qp,if_pos tq]
      simpa only [topM,topG,topS,mul_one,mul_assoc] using hr)
  have w := second_from_large a (by omega) (by omega)
  have z : p ≤ 4*b^2+1 :=
    w.le.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : e 2+1 ≤ b) 2)).trans
      (Nat.le_succ _))
  apply (ordinary (fun i hi => (pr _ hi).two_le) he eq mid).trans
  apply den.trans
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left z 2).trans
    ((Nat.le_add_left _ _).trans (le_max_right _ _)))

end EvenFour245212

/- Threshold inequalities for all four powers. -/

namespace EvenFour245212
open Finset

lemma approx_strong {p e t m : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p^e)
    (u : m ≤ (e+1)*(p-1)) :
    close (moment p (e+1)*((e+1)*(p-1)^2)) (p*((e+1)*(p-1)-1)*scale p e)
      (moment p (e+1)*((e+1)*(p-1)^2)) (m*t) ∧
    close (geom p (e+1)*((e+1)*(p-1)^2)) (p*(p-1)*scale p e)
      (scale p e*((e+1)*(p-1)^2)) (m*t) := by
  obtain ⟨ca,cb⟩ := closed hp e
  have a := (coarse hp he).1
  have pp : 1 ≤ p-1 := by omega
  have bound : p ≤ (e+1)*(p-1) := by
    have := Nat.mul_le_mul_right (p-1) (show 2 ≤ e+1 by omega)
    omega
  have bound' : p*(p-1) ≤ (e+1)*(p-1)^2 := by
    rw [pow_two,← mul_assoc]
    exact Nat.mul_le_mul_right _ bound
  have r : m*t ≤ scale p e*(p-1) := by
    unfold scale
    linarith only [Nat.mul_le_mul u ht]
  constructor
  · have eq : moment p (e+1)*((e+1)*(p-1)^2) =
        p*((e+1)*(p-1)-1)*scale p e + (e+1) := by
      unfold scale
      linarith only [congrArg (fun z : ℕ => z*(e+1)) ca]
    apply close.direct (by omega) le_rfl
    have h : m*t ≤ moment p (e+1)*(p-1)^2 :=
      r.trans (Nat.mul_le_mul a.le (Nat.le_self_pow (by decide) _))
    linarith only [Nat.mul_le_mul_right (e+1) h,congrArg (fun z : ℕ => m*t*z) eq]
  · have eq : p*(p-1)*scale p e =
        geom p (e+1)*((e+1)*(p-1)^2) + (p-1)*(e+1) := by
      unfold scale
      linarith only [congrArg (fun z : ℕ => z*(e+1)) cb]
    apply close.flip
    apply close.direct (by omega)
    · rw [mul_comm (p*(p-1))]
      exact Nat.mul_le_mul_left _ bound'
    linarith only [Nat.mul_le_mul_right ((p-1)*(e+1)) r,congrArg (fun z : ℕ => m*t*z) eq]

lemma after_ordinary {s : Finset ℕ} {e : ℕ → ℕ} {t m : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (eq : exactSum s e) (h : ¬ saturated s e t)
    (ht : ∀ i ∈ s, i < t) (hm : ∀ i ∈ s, t ≤ i^(e i) → m ≤ (e i+1)*(i-1)) :
    m*t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t) := by
  refine product_estimate s (fun i => moment i (e i+1)) (fun i => geom i (e i+1))
    (fun i => scale i (e i)) (fun i => numer i (e i) t) (fun i => numerG i (e i) t) _
    (m*t) (fun i hi => scale_pos (hp i hi) _) ?_ eq h
  intro i hi
  dsimp only [denom,numer,numerG]
  simp only [if_neg (ht i hi).not_ge]
  by_cases z : t ≤ i^(e i)
  · simpa only [if_pos z] using approx_strong (hp i hi) (he i hi) z (hm i hi z)
  simp only [if_neg z]
  exact ⟨close.self le_rfl, close.self (Nat.mul_le_mul_right _ (coarse (hp i hi) (he i hi)).2.2)⟩

lemma odd_sel {s : Finset ℕ} {b p q : ℕ}
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ s, z x) = z 2*z b*z p*z q)
    {x : ℕ} (u : x ∈ s) (ne : x ≠ 2) : x=b ∨ x=p ∨ x=q := by
  by_contra! h
  let y (a : ℕ) := if a=x then (0 : ℕ) else 1
  have g := sel y
  rw [← mul_prod_erase _ _ u] at g
  simp [y,Ne.symm ne,Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2] at g

def rawThreshold (k b j p i q f t : ℕ) :=
  12*(denom 2 k t*denom b j t*denom p i t*denom q f t)

structure Ranked (k b j p i q f : ℕ) : Prop where
  a : OrderedFour k b j p i q f
  cut : ∀ t : ℕ, t ≤ 2^k ∨ t ≤ b^j ∨ t ≤ p^i ∨ t ≤ q^f →
    t ≤ rawThreshold k b j p i q f t ∧ (q < t → (k+1)*t ≤ rawThreshold k b j p i q f t)

lemma ranked_source {s : Finset ℕ} {e : ℕ → ℕ} {b p q : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s) (pr : ∀ i ∈ s, Nat.Prime i)
    (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (mb : b ∈ s) (mp : p ∈ s) (mq : q ∈ s)
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ s, z x) = z 2*z b*z p*z q)
    (a : OrderedFour (e 2) b (e b) p (e p) q (e q)) :
    Ranked (e 2) b (e b) p (e p) q (e q) := by
  have b3 := a.b3
  have bp := a.bp
  have pq := a.pq
  have kb := lower_power a
  refine ⟨a,?_⟩
  intro t pick
  have top : ∃ i ∈ s, t ≤ i^(e i) := by
    rcases pick with l|l|l|l
    · exact ⟨2,two,l⟩
    · exact ⟨b,mb,l⟩
    · exact ⟨p,mp,l⟩
    exact ⟨q,mq,l⟩
  have hp (x : ℕ) (u : x ∈ s) := (pr _ u).two_le
  have ch := four_ordinary hs two pr he eq top
  constructor
  · have z := ordinary hp he eq ch
    rw [hs,sel] at z
    exact z
  intro hi
  have all (x : ℕ) (u : x ∈ s) : x < t := by
    by_cases h : x=2
    · omega
    rcases odd_sel sel u h with rfl|rfl|rfl <;> omega
  have en (x : ℕ) (u : x ∈ s) (lt : t ≤ x^e x) :
      e 2+1 ≤ (e x+1)*(x-1) := by
    by_cases h : x=2
    · subst x
      simp
    have low : b ≤ x := by rcases odd_sel sel u h with rfl|rfl|rfl <;> omega
    have v := all _ u
    have o : 2 ≤ e x := by
      have ep := he _ u
      by_contra! less
      rw [show e x=1 by omega,pow_one] at lt
      omega
    have := Nat.mul_le_mul_right (x-1) (show 3 ≤ e x+1 by omega)
    omega
  have z := after_ordinary hp he eq ch all en
  rw [hs,sel] at z
  exact z

end EvenFour245212

/- Account for the order in which the primes and powers cross a common threshold. -/

namespace EvenFour245212
open Finset

/-- Zero means that this number has not yet been bounded. -/
def recorded (x u : ℕ) := u=0 ∨ x ≤ u

def paid (x : ℕ) := if x=0 then 1 else x

def chargeAt (a u : ℕ) := if u=0 then (paid a)^2 else u

lemma paid_pos (x : ℕ) : 0 < paid x := by unfold paid;split <;> omega
lemma charged_pos (a u : ℕ) : 0 < chargeAt a u := by
  unfold chargeAt
  split
  · exact pow_pos (paid_pos _) _
  omega

lemma fee_at {x e a u t : ℕ} (xl : 2 ≤ x) (ep : 0 < e)
    (hx : recorded x a) (hu : recorded (x^e) u)
    (xm : a=0 → t ≤ x) (um : u=0 → t ≤ x^e) :
    denom x e t ≤ (e+1)*chargeAt a u := by
  unfold recorded at hx hu
  unfold chargeAt
  split
  · rename_i h
    rw [denom,if_pos (um h)]
    split
    · exact Nat.le_mul_of_pos_right _ (pow_pos (paid_pos _) _)
    rename_i g
    have d : a ≠ 0 := fun r => g (xm r)
    rw [paid,if_neg d]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.sub_le _ _).trans (hx.resolve_left d)) _)
  rename_i h
  have v := hu.resolve_left h
  exact (coef_bound xl ep).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (included_le (by omega)) _).trans v))

lemma fee_known {x e a u t : ℕ} (xl : 2 ≤ x) (ep : 0 < e)
    (hx : x ≤ a) (hu : recorded (x^e) u) (um : u=0 → t ≤ x^e) :
    denom x e t ≤ (e+1)*chargeAt a u :=
  fee_at xl ep (.inr hx) hu (by omega) um

lemma fee_two {k u t : ℕ} (kp : 0 < k) (hu : recorded (2^k) u)
    (um : u=0 → t ≤ 2^k) : denom 2 k t ≤ (k+1)*paid u := by
  unfold recorded at hu
  apply (first_cut kp).trans
  apply Nat.mul_le_mul_left
  by_cases w : u=0
  · rw [paid,if_pos w,included,if_neg (um w).not_gt]
  rw [paid,if_neg w]
  exact (included_le (Nat.two_pow_pos k)).trans (hu.resolve_left w)

structure Ledger where
  d : ℕ
  b : ℕ
  p : ℕ
  q : ℕ
  i : ℕ
  f : ℕ

structure ScaleBox where
  T : ℕ
  L : ℕ
  A : ℕ
  low : ℕ
  high : ℕ

def unitCost (h : ScaleBox) (s : Ledger) :=
  if s.q=0 then h.T else h.L

def priceFor (h : ScaleBox) (s : Ledger) :=
  unitCost h s * paid s.d * chargeAt h.A s.b * chargeAt s.p s.i * chargeAt s.q s.f

def Covers (s : Ledger) (k b j p i q f : ℕ) : Prop :=
  recorded (2^k) s.d ∧ recorded (b^j) s.b ∧ recorded p s.p ∧
  recorded q s.q ∧ recorded (p^i) s.i ∧ recorded (q^f) s.f

structure Fair (h : ScaleBox) (k b j i f : ℕ) : Prop where
  total : 12*((k+1)*(j+1)*(i+1)*(f+1)) ≤ h.T
  lower : 12*((j+1)*(i+1)*(f+1)) ≤ h.L
  base : b ≤ h.A
  lo : h.low ≤ 2^k
  hi : 2^k ≤ h.high

lemma cost_unit_pos {h : ScaleBox} {k b j i f : ℕ}
    (a : Fair h k b j i f) (s : Ledger) : 0 < unitCost h s := by
  unfold unitCost
  split
  · exact lt_of_lt_of_le (by positivity) a.total
  exact lt_of_lt_of_le (by positivity) a.lower

lemma price_pos {h : ScaleBox} {k b j i f : ℕ}
    (a : Fair h k b j i f) (s : Ledger) : 0 < priceFor h s :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (cost_unit_pos a _) (paid_pos _))
    (charged_pos _ _)) (charged_pos _ _)) (charged_pos _ _)

lemma charged_full {x e a u : ℕ} (xl : 0 < x) (ep : 0 < e)
    (hx : x ≤ a) (hu : recorded (x^e) u) : x ≤ chargeAt a u := by
  unfold chargeAt
  split
  · rw [paid,if_neg (by omega)]
    exact hx.trans (Nat.le_self_pow (by decide) _)
  rename_i h
  exact (Nat.le_self_pow ep.ne' _).trans (Or.resolve_left hu h)

lemma cost_covers_q {h : ScaleBox} {s : Ledger} {k b j p i q f : ℕ}
    (r : Ranked k b j p i q f) (a : Fair h k b j i f)
    (c : Covers s k b j p i q f) (qp : s.q ≠ 0) : q ≤ priceFor h s := by
  obtain ⟨_,_,_,x,_,u⟩ := c
  have v := charged_full r.a.qp.pos r.a.fp (Or.resolve_left x qp) u
  exact v.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (cost_unit_pos a _) (paid_pos _)) (charged_pos _ _)) (charged_pos _ _)))

lemma next_required {h : ScaleBox} {s : Ledger} {k b j p i q f : ℕ}
    (r : Ranked k b j p i q f) (a : Fair h k b j i f)
    (c : Covers s k b j p i q f)
    (miss : s.d=0 ∨ s.b=0 ∨ s.i=0 ∨ s.f=0)
    (d0 : s.d=0 → priceFor h s < 2^k)
    (b0 : s.b=0 → priceFor h s < b^j)
    (p0 : s.p=0 → priceFor h s < p)
    (q0 : s.q=0 → priceFor h s < q)
    (i0 : s.i=0 → priceFor h s < p^i)
    (f0 : s.f=0 → priceFor h s < q^f) : False := by
  let t := priceFor h s + 1
  have cut := r.cut t (by
    rcases miss with w|w|w|w
    · exact .inl (d0 w)
    · exact .inr (.inl (b0 w))
    · exact .inr (.inr (.inl (i0 w)))
    exact .inr (.inr (.inr (f0 w))))
  have qp := cost_covers_q r a c
  obtain ⟨d,y,u,v,m,w⟩ := c
  have vd := fee_two r.a.kp d (t:=t) d0
  have vb := fee_known r.a.pb.two_le r.a.jp a.base y (t:=t) b0
  have vp := fee_at r.a.pp.two_le r.a.ip u m (t:=t) p0 i0
  have vq := fee_at r.a.qp.two_le r.a.fp v w (t:=t) q0 f0
  let U := paid s.d * chargeAt h.A s.b * chargeAt s.p s.i * chargeAt s.q s.f
  have high : rawThreshold k b j p i q f t ≤ 12*((k+1)*(j+1)*(i+1)*(f+1))*U := by
    refine (Nat.mul_le_mul_left 12 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul vd vb) vp)
      vq)).trans_eq ?_
    unfold U
    ring
  have le : t ≤ priceFor h s := by
    by_cases qz : s.q=0
    · have z := (cut.1.trans high).trans (Nat.mul_le_mul_right U a.total)
      rw [priceFor,unitCost,if_pos qz]
      exact z.trans_eq (by unfold U;ring)
    have z := (cut.2 (Nat.lt_succ_of_le (qp qz))).trans high
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    rw [priceFor,unitCost,if_neg qz]
    linarith only [z,Nat.mul_le_mul_right ((k+1)*U) a.lower,
      show (k+1)*(h.L*paid s.d*chargeAt h.A s.b*chargeAt s.p s.i*chargeAt s.q s.f)=
        h.L*((k+1)*U) by unfold U;ring]
  exact (Nat.not_succ_le_self _) le

lemma ledger_done {s : Ledger} {k b j p i q f N : ℕ}
    (c : Covers s k b j p i q f) (paid : ¬ (s.d=0 ∨ s.b=0 ∨ s.i=0 ∨ s.f=0))
    (ok : s.d*s.b*s.i*s.f < 2^N) : 2^k*b^j*p^i*q^f < 2^N := by
  obtain ⟨d,y,_,_,m,w⟩ := c
  push Not at paid
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Or.resolve_left d paid.1) (Or.resolve_left y paid.2.1))
    (Or.resolve_left m paid.2.2.1)) (Or.resolve_left w paid.2.2.2)).trans_lt ok

set_option maxHeartbeats 1500000 in

def shortPrice (h : ScaleBox) (s : Ledger) (I : ℕ) :=
  if s.d=0 ∧ s.b=0 ∧ s.i=0 ∧ s.q=0 ∧ s.f=0 ∧ s.p≠0 then
    min (priceFor h s) (trimmedPrice h.T h.A s.p I)
  else priceFor h s

lemma short_le (h : ScaleBox) (s : Ledger) (I : ℕ) :
    shortPrice h s I ≤ priceFor h s := by
  unfold shortPrice
  split
  · exact min_le_left _ _
  exact le_rfl

lemma short_required {h : ScaleBox} {s : Ledger} {k b j p i q f I : ℕ}
    (r : Ranked k b j p i q f) (a : Fair h k b j i f)
    (start : orderStart k b j p i q f) (ih : i ≤ I)
    (c : Covers s k b j p i q f)
    (miss : s.d=0 ∨ s.b=0 ∨ s.i=0 ∨ s.f=0)
    (d0 : s.d=0 → shortPrice h s I < 2^k)
    (b0 : s.b=0 → shortPrice h s I < b^j)
    (p0 : s.p=0 → priceFor h s < p)
    (q0 : s.q=0 → shortPrice h s I < q)
    (i0 : s.i=0 → priceFor h s < p^i)
    (f0 : s.f=0 → s.q≠0 → priceFor h s < q^f) : False := by
  by_cases z : shortPrice h s I=priceFor h s
  · rw [z] at d0 b0 q0
    refine next_required r a c miss d0 b0 p0 q0 i0 ?_
    intro u
    by_cases v : s.q=0
    · exact (q0 v).trans_le (Nat.le_self_pow r.a.fp.ne' _)
    exact f0 u v
  obtain ⟨ds,bs,js,qs,fs,ms⟩ :
      s.d=0 ∧ s.b=0 ∧ s.i=0 ∧ s.q=0 ∧ s.f=0 ∧ s.p≠0 := by
    by_contra v
    apply z
    unfold shortPrice
    rw [if_neg v]
  have pl := Or.resolve_left c.2.2.1 ms
  have bl := a.base
  have b3 := r.a.b3
  have pr : priceFor h s = h.T*h.A^2*s.p^2 := by
    simp [priceFor,unitCost,ds,bs,js,qs,fs,chargeAt,paid,ms,show h.A≠0 by omega]
  have wide := i0 js
  rw [pr] at wide
  have big := (Nat.mul_le_mul (Nat.mul_le_mul a.total (Nat.pow_le_pow_left bl 2))
    (Nat.pow_le_pow_left pl 2)).trans_lt wide
  have pi := (short_le h s I).trans_lt (i0 js)
  have g := start _ (d0 ds) (b0 bs) pi (q0 qs) big
  have cost := g.trans (trimmed_mono a.total bl pl ih)
  have : shortPrice h s I < shortPrice h s I := lt_of_lt_of_le (Nat.lt_succ_self _)
    (show shortPrice h s I+1 ≤ shortPrice h s I from by
      conv_rhs => unfold shortPrice
      rw [if_pos ⟨ds,bs,js,qs,fs,ms⟩]
      exact le_min (lt_of_le_of_ne (short_le _ _ _) z) cost)
  exact lt_irrefl _ this

end EvenFour245212

/- Uniform bounds on the divisor count in each range of the dyadic exponent. -/

namespace EvenFour245212
open Finset

lemma triple_mean {x y z w : ℕ} (h : x+y+z ≤ 3*w) : x*y*z ≤ w^3 := by
  rcases Nat.eq_zero_or_pos w with rfl|u
  · have : x=0 := by omega
    simp [this]
  apply Nat.le_of_mul_le_mul_right _ u
  rw [← pow_succ]
  exact four_mean (by omega)

def threeCeiling (N u a s t : ℕ) :=
  12*((N+3+a+s+t-u)/3)^3/(a*s*t)

lemma three_ceiling {k b j p i q f a s t N u : ℕ}
    (small : 2^k*b^j*p^i*q^f < 2^N) (al : 2^a ≤ b) (pl : 2^s ≤ p) (ql : 2^t ≤ q)
    (apos : 0 < a) (sp : 0 < s) (tp : 0 < t) (kl : u ≤ k) :
    12*((j+1)*(i+1)*(f+1)) ≤ threeCeiling N u a s t := by
  have v : 2^(k+a*j+s*i+t*f) ≤ 2^k*b^j*p^i*q^f := by
    rw [pow_add,pow_add,pow_add,pow_mul,pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left al _))
      (Nat.pow_le_pow_left pl _)) (Nat.pow_le_pow_left ql _)
  have w : k+a*j+s*i+t*f < N :=
    lt_of_not_ge fun r => small.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) r).trans v)
  have m : a*(j+1)+s*(i+1)+t*(f+1) ≤ 3*((N+3+a+s+t-u)/3) := by
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < a*s*t)).mpr
  linarith only [triple_mean m]

def scaleBox (N u v a s t A : ℕ) : ScaleBox :=
  let T := tauCeiling N a s t
  let L := min (threeCeiling N u a s t) (T/(u+1))
  ⟨min T (L*(v+1)),L,A,2^u,2^v⟩

lemma fair_scale {k b j p i q f a s t N u v A : ℕ}
    (small : 2^k*b^j*p^i*q^f < 2^N) (al : 2^a ≤ b) (pl : 2^s ≤ p) (ql : 2^t ≤ q)
    (apos : 0 < a) (sp : 0 < s) (tp : 0 < t) (kl : u ≤ k) (kh : k ≤ v) (bh : b ≤ A) :
    Fair (scaleBox N u v a s t A) k b j i f := by
  have t0 := tau_ceiling small al pl ql apos sp tp
  have t1 := three_ceiling small al pl ql apos sp tp kl
  have w : 12*((j+1)*(i+1)*(f+1)) ≤
      min (threeCeiling N u a s t) (tauCeiling N a s t/(u+1)) := by
    apply le_min t1
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    linarith only [t0,Nat.mul_le_mul_right ((j+1)*(i+1)*(f+1)) kl]
  refine ⟨le_min t0 ?_,w,bh,Nat.pow_le_pow_right (by decide) kl,
    Nat.pow_le_pow_right (by decide) kh⟩
  apply le_trans _ (Nat.mul_le_mul w (Nat.succ_le_succ kh))
  exact le_of_eq (by rw [Nat.succ_eq_add_one]; ring)



def shortStep (h : ScaleBox) (N I : ℕ) (next : Ledger → Bool) (s : Ledger) :=
  let w := priceFor h s
  let z := shortPrice h s I
  if s.d=0 ∨ s.b=0 ∨ s.i=0 ∨ s.f=0 then
    (if s.d=0 ∧ h.low ≤ z then next { s with d := min h.high z } else true) &&
    (if s.b=0 then next { s with b := z } else true) &&
    (if s.p=0 then next { s with p := w } else true) &&
    (if s.i=0 ∧ s.p≠0 then next { s with i := w } else true) &&
    (if s.q=0 ∧ s.p≠0 then next { s with q := z } else true) &&
    (if s.f=0 ∧ s.q≠0 then next { s with f := w } else true)
  else decide (s.d*s.b*s.i*s.f < 2^N)

def shortTest (h : ScaleBox) (N I n : ℕ) : Ledger → Bool :=
  Nat.rec (motive:=fun _ => Ledger → Bool) (fun _ => false)
    (fun _ next => shortStep h N I next) n

set_option maxHeartbeats 1500000 in
lemma short_sound {h : ScaleBox} {s : Ledger} {k b j p i q f N I n : ℕ}
    (r : Ranked k b j p i q f) (a : Fair h k b j i f)
    (start : orderStart k b j p i q f) (il : i ≤ I)
    (c : Covers s k b j p i q f)
    (ok : shortTest h N I n s=true) : 2^k*b^j*p^i*q^f < 2^N := by
  induction n generalizing s with
  | zero => exact False.elim (Bool.false_ne_true ok)
  | succ n ih =>
    change shortStep h N I (shortTest h N I n) s=true at ok
    unfold shortStep at ok
    dsimp only at ok
    split at ok
    case isFalse h0 => exact ledger_done c h0 (of_decide_eq_true ok)
    rename_i unpaid
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨d,y⟩,u⟩,m⟩,v⟩,w⟩ := ok
    have keep := c
    obtain ⟨d',y',u',v',m',w'⟩ := c
    by_contra! contra
    have fail {s : Ledger} (x : shortTest h N I n s=true) (l : Covers s k b j p i q f) :
        False := contra.not_gt (ih l x)
    have d0 (t : s.d=0) : shortPrice h s I < 2^k := by
      by_contra! z
      rw [if_pos (And.intro t (a.lo.trans z))] at d
      exact fail d ⟨Or.inr (le_min a.hi z),y',u',v',m',w'⟩
    have b0 (t : s.b=0) : shortPrice h s I < b^j := by
      by_contra! z
      rw [if_pos t] at y
      exact fail y ⟨d',Or.inr z,u',v',m',w'⟩
    have p0 (t : s.p=0) : priceFor h s < p := by
      by_contra! z
      rw [if_pos t] at u
      exact fail u ⟨d',y',Or.inr z,v',m',w'⟩
    have i0 (t : s.i=0) : priceFor h s < p^i := by
      by_cases ep : s.p=0
      · exact (p0 ep).trans_le (Nat.le_self_pow r.a.ip.ne' _)
      by_contra! z
      rw [if_pos (And.intro t ep)] at m
      exact fail m ⟨d',y',u',v',Or.inr z,w'⟩
    have q0 (t : s.q=0) : shortPrice h s I < q := by
      by_cases ep : s.p=0
      · exact (short_le _ _ _).trans_lt ((p0 ep).trans r.a.pq)
      by_contra! z
      rw [if_pos (And.intro t ep)] at v
      exact fail v ⟨d',y',u',Or.inr z,m',w'⟩
    have f0 (t : s.f=0) (eq : s.q≠0) : priceFor h s < q^f := by
      by_contra! z
      rw [if_pos (And.intro t eq)] at w
      exact fail w ⟨d',y',u',v',m',Or.inr z⟩
    exact short_required r a start il keep unpaid d0 b0 p0 q0 i0 f0

def shortRange (N R u v a s t A P Q : ℕ) :=
  shortTest (scaleBox N u v a s t A) R (N/s) 7 ⟨0,0,P,Q,0,0⟩

lemma passed_range {k b j p i q f N R u v a s t A P Q : ℕ}
    (r : Ranked k b j p i q f) (start : orderStart k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^N) (kl : u ≤ k) (kh : k ≤ v)
    (al : 2^a ≤ b) (pl : 2^s ≤ p) (ql : 2^t ≤ q) (apos : 0 < a) (sp : 0 < s) (tp : 0 < t)
    (bh : b ≤ A) (ph : recorded p P) (qh : recorded q Q)
    (check : shortRange N R u v a s t A P Q=true) :
    2^k*b^j*p^i*q^f < 2^R := by
  have cap : i ≤ N/s := by
    apply (Nat.le_div_iff_mul_le sp).mpr
    rw [mul_comm]
    have w : 2^(s*i) < 2^N := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left pl i).trans_lt (((Nat.le_mul_of_pos_left _
        (Nat.mul_pos (Nat.two_pow_pos k) (pow_pos r.a.pb.pos j))).trans
        (Nat.le_mul_of_pos_right _ (pow_pos r.a.qp.pos f))).trans_lt small)
    exact le_of_not_ge (fun z => w.not_ge (Nat.pow_le_pow_right (by decide) z))
  exact short_sound (n:=7) (s:=⟨0,0,P,Q,0,0⟩) r (fair_scale small al pl ql apos sp tp kl kh bh)
    start cap ⟨Or.inl rfl,Or.inl rfl,ph,qh,Or.inl rfl,Or.inl rfl⟩ check

lemma small_dyad_cutoff {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (kb : k ≤ 49) (high : k+2 ≤ b) : p < 2^15 := by
  by_contra! h
  let D := 2^(k+1)
  let P := (2:ℕ)^15
  have kp := a.kp
  have low : 2*(k+1) ≤ D := by
    unfold D
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self)
  have allow : 9*(D-1)*(k+2-1) ≤ 25*(k*D+1) := by
    rw [show k+2-1=k+1 by omega]
    linarith only [Nat.mul_le_mul_right (k+1) (Nat.sub_le D 1),
      Nat.mul_le_mul_right D kp,Nat.zero_le D]
  have w := first_ratio a (by omega : 2 ≤ k+2) high (by decide : 6 ≤ 2^15) h
    (by decide : 6 ≤ 2^15) (h.trans a.pq.le) allow
  rw [show k+2-1=k+1 by omega] at w
  have wide : 4*(k+2) ≤ 3*D := by omega
  have small : 8*(k+1)^2 < P :=
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (show k+1 ≤ 50 by omega) 2)).trans_lt (by decide)
  have pos : 0 < P*D := by unfold D P; positivity
  have alg : (P-1)*(P-1)+2*P=P^2+1 := by decide
  change (k+1)*D*(k+1)*(P-1)*(P-1) ≤ (k*D+1)*(k+2)*P*P at w
  linarith only [Nat.mul_lt_mul_of_pos_right small pos, Nat.mul_le_mul_right (P^2) wide,
    w,congrArg (fun z : ℕ => D*(k+1)^2*z) alg,Nat.zero_le (D*(k+1)^2)]

def leadingCheck (N R u v a s t : ℕ) :=
  shortRange N R u v a a a (v+1) (2^s) 0 &&
  (if u < 50 then
     shortRange N R u v a s s (v+1) 0 0
   else
     let P := 8*(v+1)^4
     shortRange N R u v a s s (v+1) P (2^t) && shortRange N R u v a s t (v+1) P 0)

def fullCheck (N R u v a s t : ℕ) :=
  decide (0 < a ∧ 0 < s ∧ 0 < t ∧ (a=1 ∨ 2*2^a ≤ u+1) ∧ (10 ≤ u ∨ v ≤ 49)) &&
  leadingCheck N R u v a s t &&
  if u < 10 then shortRange N R u v a a a 32768 32768 0
  else shortRange N R u v a a a (3*v) (4*(v+1)^2) 0

def middleLimit (k _b p : ℕ) :=
  (50 ≤ k → p < 8*(k+1)^4)

lemma leading_check {k b j p i q f N R u v a s t : ℕ}
    (r : Ranked k b j p i q f) (start : orderStart k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^N) (kl : u ≤ k) (kh : k ≤ v)
    (al : 2^a ≤ b) (ap : 0 < a) (sp : 0 < s) (tp : 0 < t)
    (bh : b ≤ k+1) (lim : middleLimit k b p)
    (ok : leadingCheck N R u v a s t=true) :
    2^k*b^j*p^i*q^f < 2^R := by
  obtain ⟨x,g⟩ := Bool.and_eq_true_iff.mp ok
  have pl := al.trans r.a.bp.le
  have ql := pl.trans r.a.pq.le
  by_cases low : p ≤ 2^s
  · exact passed_range r start small kl kh al pl ql ap ap ap (by omega) (Or.inr low)
      (Or.inl rfl) x
  have hi := (lt_of_not_ge low).le
  have qq := hi.trans r.a.pq.le
  split at g
  · exact passed_range r start small kl kh al hi qq ap sp sp (by omega) (Or.inl rfl)
      (Or.inl rfl) g
  rename_i h
  obtain ⟨y,z⟩ := Bool.and_eq_true_iff.mp g
  have pm : p ≤ 8*(v+1)^4 := (lim (by omega)).le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))
  by_cases qs : q ≤ 2^t
  · exact passed_range r start small kl kh al hi qq ap sp sp (by omega) (Or.inr pm)
      (Or.inr qs) y
  exact passed_range r start small kl kh al hi (le_of_not_ge qs) ap sp tp
    (by omega) (Or.inr pm) (Or.inl rfl) z

lemma check_band {k b j p i q f N R u v a s t : ℕ}
    (r : Ranked k b j p i q f) (start : orderStart k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^N) (lim : middleLimit k b p)
    (kl : u ≤ k) (kh : k ≤ v) (ok : fullCheck N R u v a s t=true) :
    2^k*b^j*p^i*q^f < 2^R := by
  unfold fullCheck at ok
  obtain ⟨z,g⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨y,x⟩ := Bool.and_eq_true_iff.mp z
  obtain ⟨ap,sp,tp,e,w⟩ := of_decide_eq_true y
  have bp := r.a.bp
  have b3 := r.a.b3
  have kb := lower_power r.a
  have al : 2^a ≤ b := by
    rcases e with h|h
    · rw [h]; omega
    omega
  by_cases near : b ≤ k+1
  · exact leading_check r start small kl kh al ap sp tp near lim x
  have pl := al.trans bp.le
  have ql := pl.trans r.a.pq.le
  split at g
  · have pm := small_dyad_cutoff r.a (by omega) (by omega)
    exact passed_range r start small kl kh al pl ql ap ap ap (by omega) (Or.inr pm.le)
      (Or.inl rfl) g
  rename_i high
  have pm := (second_from_large r.a (by omega) (by omega)).le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show k+1 ≤ v+1 by omega) 2))
  have bl := triple_bound r.a (by omega)
  exact passed_range r start small kl kh al pl ql ap ap ap (by omega) (Or.inr pm)
    (Or.inl rfl) g

end EvenFour245212

/- From 7965 to 4608 bits and the dyadic exponent bound. -/

namespace EvenFour245212
open Finset

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 12000 in
lemma descend5000 {k b j p i q f : ℕ}
    (r : Ranked k b j p i q f) (start : orderStart k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^7965) (lim : middleLimit k b p) (hi : k < 3995) :
    2^k*b^j*p^i*q^f < 2^5000 := by
  have kp := r.a.kp
  by_cases u40 : k ≤ 40
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 7965 5000 1 40 1 75 75=true)
  by_cases u49 : k ≤ 49
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 7965 5000 41 49 4 59 59=true)
  by_cases u584 : k ≤ 584
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 7965 5000 50 584 4 25 105=true)
  by_cases u1042 : k ≤ 1042
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 7965 5000 585 1042 8 29 105=true)
  by_cases u2211 : k ≤ 2211
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 7965 5000 1043 2211 9 29 105=true)
  exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 7965 5000 2212 3994 10 32 115=true)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 12000 in
lemma descend4650 {k b j p i q f : ℕ}
    (r : Ranked k b j p i q f) (start : orderStart k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^5000) (lim : middleLimit k b p) (hi : k < 3995) :
    2^k*b^j*p^i*q^f < 2^4650 := by
  have kp := r.a.kp
  by_cases u37 : k ≤ 37
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 5000 4650 1 37 1 69 69=true)
  by_cases u46 : k ≤ 46
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 5000 4650 38 46 4 67 67=true)
  by_cases u49 : k ≤ 49
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 5000 4650 47 49 4 41 41=true)
  by_cases u400 : k ≤ 400
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 5000 4650 50 400 4 25 95=true)
  by_cases u638 : k ≤ 638
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 5000 4650 401 638 7 25 95=true)
  by_cases u861 : k ≤ 861
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 5000 4650 639 861 8 25 95=true)
  by_cases u1226 : k ≤ 1226
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 5000 4650 862 1226 8 25 95=true)
  by_cases u1355 : k ≤ 1355
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 5000 4650 1227 1355 9 25 95=true)
  by_cases u2331 : k ≤ 2331
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 5000 4650 1356 2331 9 32 105=true)
  by_cases u2572 : k ≤ 2572
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 5000 4650 2332 2572 10 35 105=true)
  exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 5000 4650 2573 3994 10 25 95=true)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 12000 in
lemma descend4608 {k b j p i q f : ℕ}
    (r : Ranked k b j p i q f) (start : orderStart k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^4650) (lim : middleLimit k b p) (hi : k < 3995) :
    2^k*b^j*p^i*q^f < 2^4608 := by
  have kp := r.a.kp
  by_cases u37 : k ≤ 37
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 4650 4608 1 37 1 69 69=true)
  by_cases u46 : k ≤ 46
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 4650 4608 38 46 4 67 67=true)
  by_cases u49 : k ≤ 49
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 4650 4608 47 49 4 41 41=true)
  by_cases u389 : k ≤ 389
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 4650 4608 50 389 4 25 95=true)
  by_cases u625 : k ≤ 625
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 4650 4608 390 625 7 25 95=true)
  by_cases u725 : k ≤ 725
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 4650 4608 626 725 8 25 95=true)
  by_cases u1204 : k ≤ 1204
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 4650 4608 726 1204 8 25 95=true)
  by_cases u1209 : k ≤ 1209
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 4650 4608 1205 1209 9 29 95=true)
  by_cases u1222 : k ≤ 1222
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 4650 4608 1210 1222 9 25 95=true)
  by_cases u1376 : k ≤ 1376
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 4650 4608 1223 1376 9 25 95=true)
  by_cases u2302 : k ≤ 2302
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 4650 4608 1377 2302 9 32 105=true)
  by_cases u2477 : k ≤ 2477
  · exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 4650 4608 2303 2477 10 35 105=true)
  exact check_band r start small lim (by omega) (by omega)
      (by decide +kernel : fullCheck 4650 4608 2478 3994 10 25 95=true)

lemma dyadic4608 {k b j p i q f : ℕ} (a : FourData k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^4608) : k < 2314 := by
  by_contra! h
  have kb := lower_power a.a
  have bp := a.a.bp
  have pq := a.a.pq
  have w := three_ceiling small (by omega : 2^10 ≤ b) (by omega : 2^10 ≤ p)
    (by omega : 2^10 ≤ q) (by decide) (by decide) (by decide) h
  have m : (j+1)*(i+1)*(f+1) ≤ 2^19 := by
    have d : threeCeiling 4608 2314 10 10 10 ≤ 12*2^19 := by decide
    exact Nat.le_of_mul_le_mul_left (w.trans d) (by decide : 0 < 12)
  have z : 2^(2*k) < 2^(4608+19) := by
    rw [two_mul,pow_add,pow_add]
    linarith only [Nat.mul_lt_mul_of_pos_left (high_bit a.a) (Nat.two_pow_pos k),
      Nat.mul_le_mul_left (2^k*b^j*p^i*q^f) m,
      Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos 19)]
  exact z.not_ge (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem height4608 {n : ℕ} (hn : 0 < n) (two : 2 ∣ n)
    (hs : n.primeFactors.card=4) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    n < 2^4608 ∧ n.factorization 2 < 2314 := by
  obtain ⟨v,pr,he,h⟩ := dyadic_inputs hn two ha
  obtain ⟨b,hb,p,hp,q,hq,b3,bp,pq,r⟩ := ordered_four hs v pr
  have a := data_source hs v pr he h hb hp hq b3 bp pq r
  have bounds := known_product hs v pr he h b3 bp pq r
  have cap := four_range hs v pr he h
  have first := (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
    (∏ x ∈ n.primeFactors, x^(n.factorization x))).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) cap)
  rw [r] at first
  have u := bit_limit a bounds first
  have cap0 := dyadic_limit a u
  have rank := ranked_source hs v pr he h hb hp hq r a.a
  have st := order_start hs v pr he h r a.a
  have d := sharp_source hs v pr he h hb hp hq b3 bp pq r
  have lim : middleLimit (n.factorization 2) b p := fun kl => (quartic_middle d kl first).2.2
  have w := descend5000 rank st u lim cap0
  have z := descend4650 rank st w lim cap0
  have m := descend4608 rank st z lim cap0
  refine ⟨?_,dyadic4608 a m⟩
  have eq := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [r] at eq
  exact eq ▸ m

end EvenFour245212

/- Choose one prime power beyond a threshold and bound it without its own denominator. -/

namespace EvenFour245212
open Finset

def localFee (x e t : ℕ) := if x^e<t then x^e else (x-1)^2

lemma fee_denom {x t : ℕ} (e : ℕ) (ht : x<t) :
    denom x e t = (e+1)*localFee x e t := by
  simp only [denom,if_neg ht.not_ge,localFee,scale]
  split <;> split <;> first | rfl | omega

lemma fee_local {x e t A B : ℕ} (hp : 2 ≤ x) (he : 0 < e) (ht : x < t)
    (pa : t ≤ x^e → A ≤ scale x e*(x-1)^2)
    (pb : t ≤ x^e → B ≤ 2*x^e*(x-1)) :
    let a := moment x (e+1)*denom x e t
    let m := numer x e t*scale x e
    let b := geom x (e+1)*denom x e t
    let g := numerG x e t*scale x e
    let d := 2*x^e*denom x e t
    (m ≤ a ∧ A*a ≤ A*m+a) ∧ (b ≤ g ∧ g ≤ d ∧ B*g ≤ B*b+d) := by
  simp only [denom,numer,numerG,if_neg ht.not_ge]
  have c := closed hp e
  have le : x ≤ 2*(x-1) := by omega
  by_cases z : t ≤ x^e
  · simp only [if_pos z]
    have m : moment x (e+1)*((e+1)*(x-1)^2) =
        x*((e+1)*(x-1)-1)*scale x e+(e+1) := by
      unfold scale
      linarith only [congrArg (fun u : ℕ => u*(e+1)) c.1]
    have g : x*(x-1)*scale x e =
        geom x (e+1)*((e+1)*(x-1)^2)+(x-1)*(e+1) := by
      unfold scale
      linarith only [congrArg (fun u : ℕ => u*(e+1)) c.2]
    have a1 : A ≤ moment x (e+1)*(x-1)^2 :=
      (pa z).trans (Nat.mul_le_mul_right _ (coarse hp he).1.le)
    refine ⟨⟨by omega,?_⟩,by omega,?_,?_⟩
    · linarith only [Nat.mul_le_mul_right (e+1) a1,congrArg (fun u : ℕ => A*u) m]
    · unfold scale
      linarith only [Nat.mul_le_mul_right ((x-1)*((e+1)*x^e)) le]
    linarith only [Nat.mul_le_mul_right ((x-1)*(e+1)) (pb z),congrArg (fun u : ℕ => B*u) g]
  simp only [if_neg z]
  have h : geom x (e+1) ≤ 2*x^e := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by omega)
    linarith only [(telescoping hp e).1,Nat.mul_le_mul_right (x^e) le]
  exact ⟨⟨le_rfl,Nat.le_add_right _ _⟩,le_rfl,Nat.mul_le_mul_right _ h,Nat.le_add_right _ _⟩

lemma fee_gap {a b p x y d B u v : ℕ} (hp : 0 < p) (e : a+b = 2*p)
    (fn : p = u*v) (dn : d = u*B)
    (ma : x*p ≤ a*d) (ga : b*d ≤ y*p)
    (me : (8*d+1)*(a*d) ≤ (8*d+1)*(x*p)+4*(a*d))
    (ge : (64*B+1)*(y*p) ≤ (64*B+1)*(b*d)+4*(2^4*v*d)) :
    x+y=2*d := by
  by_contra ne
  have he := congrArg (fun z : ℕ => z*d) e
  change (a+b)*d = 2*p*d at he
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · have hh := Nat.mul_le_mul_right p (show x+y+1 ≤ 2*d from h)
    have w : x*p+p ≤ a*d := by linarith only [hh,he,ga]
    have w' := Nat.mul_le_mul_left (8*d+1) w
    linarith only [me,w',hp,he,Nat.zero_le (b*d)]
  have hh := Nat.mul_le_mul_right p (show 2*d+1 ≤ x+y from h)
  have w : b*d+p ≤ y*p := by linarith only [hh,he,ma]
  have w' := Nat.mul_le_mul_left (64*B+1) w
  have r : v*d=B*p := by rw [fn,dn];ring
  linarith only [ge,w',hp,r]

lemma component_contradiction {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hs : s.card = 4) (hp : ∀ i ∈ s, 2 ≤ i)
    (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e) (h : ¬ saturated s e t)
    (ht : ∀ i ∈ s, i < t)
    (fa : ∀ i ∈ s, t ≤ i^(e i) →
      8*(∏ x ∈ s, denom x (e x) t) < scale i (e i)*(i-1)^2)
    (fb : ∀ i ∈ s, t ≤ i^(e i) →
      32*(∏ x ∈ s, localFee x (e x) t) < i^(e i)*(i-1)) : False := by
  let A := 8*(∏ x ∈ s, denom x (e x) t)+1
  let B := 64*(∏ x ∈ s, localFee x (e x) t)+1
  have loc (i : ℕ) (u : i ∈ s) :=
    fee_local (A:=A) (B:=B) (hp i u) (he i u) (ht i u) (fa i u)
      (by intro w;unfold B;linarith only [fb i u w])
  let a := fun i => moment i (e i+1)*denom i (e i) t
  let b := fun i => geom i (e i+1)*denom i (e i) t
  let x := fun i => numer i (e i) t*scale i (e i)
  let y := fun i => numerG i (e i) t*scale i (e i)
  let z := fun i => 2*i^(e i)*denom i (e i) t
  have ma := prod_le_prod (s:=s) (f:=x) (g:=a) (fun _ _ => Nat.zero_le _)
    fun i u => (loc i u).1.1
  have ga := prod_le_prod (s:=s) (f:=b) (g:=y) (fun _ _ => Nat.zero_le _)
    fun i u => (loc i u).2.1
  have me := sum_error s a x a A fun i u => ⟨le_rfl,(loc i u).1⟩
  have ge := sum_error s y b z B fun i u =>
    ⟨(loc i u).2.2.1,(loc i u).2.1.trans (loc i u).2.2.1,(loc i u).2.2.2⟩
  simp only [a,b,x,y,z,prod_mul_distrib,prod_const,hs] at ma ga me ge
  apply h
  refine fee_gap (u:=∏ x ∈ s, (e x+1)) (v:=∏ x ∈ s, x^(e x))
    (B:=∏ x ∈ s, localFee x (e x) t) (prod_pos fun i u => scale_pos (hp i u) _) eq
    ?_ ?_ ma ga me ge
  · simp only [scale,prod_mul_distrib]
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i u => fee_denom _ (ht i u)

lemma local_fee_expand {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ} (ht : ∀ i ∈ s, i < t) :
    (∏ x ∈ s, denom x (e x) t) =
      (∏ x ∈ s, (e x+1))*(∏ x ∈ s, localFee x (e x) t) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i u => fee_denom _ (ht i u)

theorem fee_cut {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (ht : ∀ i ∈ s, i < t) (top : ∃ i ∈ s, t ≤ i^(e i)) :
    ∃ x ∈ s, t ≤ x^(e x) ∧ x^(e x) ≤
      max (8*(∏ y ∈ s.erase x, (e y+1))) (32*(x-1)) *
        (∏ y ∈ s.erase x, localFee y (e y) t) := by
  by_contra! h
  refine component_contradiction hs (fun i u => (pr i u).two_le) he eq
    (four_ordinary hs two pr he eq top) ht ?_ ?_ <;> intro i u z
  · have l := lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left _ _)) (h i u z)
    have g : 0 < (e i+1)*(i-1)^2 :=
      Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.sub_pos_of_lt (pr i u).one_lt) _)
    rw [local_fee_expand ht,← mul_prod_erase _ (fun x => e x+1) u,
      ← mul_prod_erase _ (fun x => localFee x (e x) t) u,
      show localFee i (e i) t = (i-1)^2 by simp [localFee,z.not_gt]]
    unfold scale
    linarith only [Nat.mul_lt_mul_of_pos_left l g]
  have l := lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_right _ _)) (h i u z)
  have g : 0 < i-1 := Nat.sub_pos_of_lt (pr i u).one_lt
  rw [← mul_prod_erase _ _ u,
    show localFee i (e i) t = (i-1)^2 by simp [localFee,z.not_gt]]
  linarith only [Nat.mul_lt_mul_of_pos_left l g]

end EvenFour245212

/- Specialize the componentwise estimate and sharpen the remainder before reaching the largest prime. -/

namespace EvenFour245212
open Finset

lemma erase_other {s : Finset ℕ} {a b p q : ℕ}
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ s, z x) = z a*z b*z p*z q)
    (am : a ∈ s) (ab : a ≠ b) (ap : a ≠ p) (aq : a ≠ q) (g : ℕ → ℕ) :
    (∏ x ∈ s.erase a, g x) = g b*g p*g q := by
  let v := fun x => if x=a then 1 else g x
  have e : (∏ x ∈ s, v x) = ∏ x ∈ s.erase a, g x := by
    rw [← mul_prod_erase s v am,show v a=1 by simp [v],one_mul]
    exact prod_congr rfl fun x u => if_neg (mem_erase.mp u).1
  rw [← e,sel]
  simp [v,ab.symm,ap.symm,aq.symm]

def localOrder (k b j p i q f : ℕ) : Prop :=
  ∀ t : ℕ, q < t → (t ≤ 2^k ∨ t ≤ b^j ∨ t ≤ p^i ∨ t ≤ q^f) →
    let d := localFee 2 k t
    let B := localFee b j t
    let P := localFee p i t
    let Q := localFee q f t
    (t ≤ 2^k ∧ 2^k ≤ max (8*((j+1)*(i+1)*(f+1))) 32*(B*P*Q)) ∨
    (t ≤ b^j ∧ b^j ≤ max (8*((k+1)*(i+1)*(f+1))) (32*(b-1))*(d*P*Q)) ∨
    (t ≤ p^i ∧ p^i ≤ max (8*((k+1)*(j+1)*(f+1))) (32*(p-1))*(d*B*Q)) ∨
    (t ≤ q^f ∧ q^f ≤ max (8*((k+1)*(j+1)*(i+1))) (32*(q-1))*(d*B*P))

lemma local_order {s : Finset ℕ} {e : ℕ → ℕ} {b p q : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s) (pr : ∀ i ∈ s, Nat.Prime i)
    (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (mb : b ∈ s) (mp : p ∈ s) (mq : q ∈ s)
    (b3 : 3 ≤ b) (bp : b < p) (pq : p < q)
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ s, z x) = z 2*z b*z p*z q) :
    localOrder (e 2) b (e b) p (e p) q (e q) := by
  intro t qt pick
  have top : ∃ i ∈ s, t ≤ i^(e i) := by
    rcases pick with l|l|l|l
    · exact ⟨2,two,l⟩
    · exact ⟨b,mb,l⟩
    · exact ⟨p,mp,l⟩
    exact ⟨q,mq,l⟩
  have all (x : ℕ) (u : x ∈ s) : x < t := by
    by_cases h : x=2
    · omega
    rcases odd_sel sel u h with rfl|rfl|rfl <;> omega
  obtain ⟨x,hx,c,d⟩ := fee_cut hs two pr he eq all top
  by_cases z : x=2
  · subst x
    rw [erase_other sel two (by omega) (by omega) (by omega),
        erase_other sel two (by omega) (by omega) (by omega)] at d
    exact .inl ⟨c,d⟩
  right
  rcases odd_sel sel hx z with u|u|u <;> subst x
  · have S (g : ℕ → ℕ) : (∏ x ∈ s, g x) = g b*g 2*g p*g q := by rw [sel];ring
    rw [erase_other S mb (by omega) (by omega) (by omega),
        erase_other S mb (by omega) (by omega) (by omega)] at d
    exact .inl ⟨c,d⟩
  · have S (g : ℕ → ℕ) : (∏ x ∈ s, g x) = g p*g 2*g b*g q := by rw [sel];ring
    rw [erase_other S mp (by omega) (by omega) (by omega),
        erase_other S mp (by omega) (by omega) (by omega)] at d
    exact .inr (.inl ⟨c,d⟩)
  have S (g : ℕ → ℕ) : (∏ x ∈ s, g x) = g q*g 2*g b*g p := by rw [sel];ring
  rw [erase_other S mq (by omega) (by omega) (by omega),
      erase_other S mq (by omega) (by omega) (by omega)] at d
  exact .inr (.inr ⟨c,d⟩)

def pairPrice (T b p I W : ℕ) :=
  T*b^2*max ((W+1)^2) (2*I*p+(4*b^2+1)^2)

lemma pair_price_mono {T b p I x y z u W V : ℕ}
    (ht : T ≤ x) (hb : b ≤ y) (hp : p ≤ z) (hu : I ≤ u) (hw : W ≤ V) :
    pairPrice T b p I W ≤ pairPrice x y z u V :=
  Nat.mul_le_mul (Nat.mul_le_mul ht (Nat.pow_le_pow_left hb 2)) (max_le_max
    (Nat.pow_le_pow_left (Nat.succ_le_succ hw) 2)
    (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hu) hp)
      (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hb 2))) 2)))

lemma pair_low_price {T b p i W : ℕ} (ht : 12 ≤ T) (hb : 3 ≤ b) (hi : 0 < i) :
    512 ≤ pairPrice T b p i W ∧ p ≤ pairPrice T b p i W := by
  have v := Nat.pow_le_pow_left hb 2
  have big : 512 ≤ (4*b^2+1)^2 :=
    (by decide : 512 ≤ (4*(3:ℕ)^2+1)^2).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_left 4 v)) 2)
  have lp : 0 < T*b^2 := by positivity
  have r : 2*i*p+(4*b^2+1)^2 ≤ pairPrice T b p i W :=
    (le_max_right _ _).trans (Nat.le_mul_of_pos_left _ lp)
  have := Nat.le_mul_of_pos_left p (show 0 < 2*i by positivity)
  omega

lemma residual_pair_bound {k b j p i q f t T : ℕ} (a : OrderedFour k b j p i q f)
    (tt : T=12*((k+1)*(j+1)*(i+1)*(f+1)))
    (near : b ≤ k+1) (big : T*b^2*p^2 < p^i)
    (nz : topM 2 k*topM b j*topM p i*(f+1)+topG 2*topG b*topG p ≠
      2*(topS 2 k*topS b j*topS p i)*(f+1))
    (bound : ∀ R : ℕ, topM 2 k*topM b j*topM p i*(f+1)+topG 2*topG b*topG p+R =
      2*(topS 2 k*topS b j*topS p i)*(f+1) → t*R ≤ T*b^2*p^2) :
    t ≤ pairPrice T b p i ((k+1)*(j+1)*(f+1)) := by
  have g : topG 2*topG b ≤ 2*b^2 := by
    change 2*(b*(b-1)) ≤ 2*b^2
    linarith only [Nat.mul_le_mul_left b (Nat.sub_le b 1)]
  have th : 2 ≤ T := by
    rw [tt]
    exact (by decide : 2 ≤ 12).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have wide : topG 2*topG b*(p-1) < p^i := by
    apply lt_of_le_of_lt _ big
    exact Nat.mul_le_mul (g.trans (Nat.mul_le_mul_right _ th)) ((Nat.sub_le p 1).trans
      (Nat.le_self_pow (by decide) _))
  have u := leading_not_above a.pp.two_le wide (main_below a near)
  have le : topM 2 k*topM b j*topM p i*(f+1)+topG 2*topG b*topG p ≤
      2*(topS 2 k*topS b j*topS p i)*(f+1) := by
    linarith only [u]
  obtain ⟨R,hr⟩ := Nat.exists_eq_add_of_le le
  have rp : 0 < R := by omega
  have hb : topM 2 k*topM b j*(f+1) ≤
      ((k+1)*(j+1)*(f+1))*(topG 2*topG b) := by
    linarith only [Nat.mul_le_mul_right (f+1)
      (Nat.mul_le_mul (top_ratio 2 k) (top_ratio b j))]
  have m := second_choice a.pp.two_le a.ip rp hb (C:=2*(topS 2 k*topS b j)) (by
    linarith only [hr])
  let v := max (((k+1)*(j+1)*(f+1)+1)^2) (2*i*p+(4*b^2+1)^2)
  have h : p^2 ≤ v*R := (choice_square rp m).trans (Nat.mul_le_mul_right R
    (max_le_max (Nat.pow_le_pow_left (Nat.succ_le_succ (le_refl ((k+1)*(j+1)*(f+1)))) 2)
      (Nat.add_le_add (le_refl (2*i*p)) (Nat.pow_le_pow_left (Nat.succ_le_succ
        (show topG 2*topG b ≤ 4*b^2 by omega)) 2))))
  apply Nat.le_of_mul_le_mul_right _ rp
  exact (bound _ hr.symm).trans ((Nat.mul_le_mul_left (T*b^2) h).trans_eq
    (mul_assoc (T*b^2) v R).symm)

def pairStart (k b j p i q f : ℕ) : Prop :=
  let T := 12*((k+1)*(j+1)*(i+1)*(f+1))
  ∀ t : ℕ, t ≤ 2^k → t ≤ b^j → t ≤ p^i → t ≤ q → T*b^2*p^2 < p^i →
    t ≤ pairPrice T b p i ((k+1)*(j+1)*(f+1))

set_option maxHeartbeats 1300000 in
lemma pair_start {s : Finset ℕ} {e : ℕ → ℕ} {b p q : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ s, z x) = z 2*z b*z p*z q)
    (a : OrderedFour (e 2) b (e b) p (e p) q (e q)) :
    pairStart (e 2) b (e b) p (e p) q (e q) := by
  unfold pairStart
  intro T t qd qb qp tq big
  have b3 := a.b3
  have bp := a.bp
  have th : 12 ≤ T := Nat.le_mul_of_pos_right _ (by positivity)
  have simple := pair_low_price (p:=p) (W:=(e 2+1)*(e b+1)*(e q+1)) th b3 a.ip
  by_cases kl : e 2 < 10
  · exact (qd.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : e 2 ≤ 9))).trans simple.1
  by_cases small : t ≤ p
  · exact small.trans simple.2
  have mid := four_ordinary hs two pr he eq (t:=t) ⟨2,two,qd⟩
  have den : 3*s.card*(∏ x ∈ s, denom x (e x) t) ≤ T*b^2*p^2 := by
    rw [hs,sel]
    simp only [denom,if_neg (by omega : ¬t ≤ 2),if_neg (by omega : ¬t ≤ b),
      if_neg small,if_pos qd,if_pos qb,if_pos qp,if_pos tq]
    have w := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le b 1) 2)
      (Nat.pow_le_pow_left (Nat.sub_le p 1) 2)
    unfold T
    norm_num
    linarith only [Nat.mul_le_mul_left ((e 2+1)*(e b+1)*(e p+1)*(e q+1)) w]
  by_cases near : b ≤ e 2+1
  · apply residual_pair_bound a rfl near big
    · intro bad
      apply mid
      simp only [saturated,sel,numer,numerG,denom,if_neg (by omega : ¬t ≤ 2),
        if_neg (by omega : ¬t ≤ b),if_neg small,if_pos qd,if_pos qb,if_pos qp,if_pos tq]
      simpa only [topM,topG,topS,mul_one,mul_assoc] using bad
    intro R hr
    apply le_trans _ den
    exact threshold_remainder (t:=t) (R:=R) (fun i hi => (pr i hi).two_le) he eq (by
      simp only [sel,numer,numerG,denom,if_neg (by omega : ¬t ≤ 2),if_neg (by omega : ¬t ≤ b),
        if_neg small,if_pos qd,if_pos qb,if_pos qp,if_pos tq]
      simpa only [topM,topG,topS,mul_one,mul_assoc] using hr)
  have w := second_from_large a (by omega) (by omega)
  have z : p ≤ 4*b^2+1 :=
    w.le.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : e 2+1 ≤ b) 2)).trans
      (Nat.le_succ _))
  apply (ordinary (fun i hi => (pr _ hi).two_le) he eq mid).trans
  apply den.trans
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left z 2).trans
    ((Nat.le_add_left _ _).trans (le_max_right _ _)))

end EvenFour245212

/- Bounds for the three factors not selected in the local estimate. -/

namespace EvenFour245212
open Finset

lemma double_mean {x y w : ℕ} (h : x+y ≤ 2*w) : x*y ≤ w^2 := by
  rcases Nat.eq_zero_or_pos w with rfl|u
  · have : x=0 := by omega
    simp [this]
  apply Nat.le_of_mul_le_mul_right _ u
  rw [← pow_succ]
  exact triple_mean (by omega)

def pairCeiling (N u v a s : ℕ) :=
  min ((v+1)*((N+2+a+s-u)/2)^2/(a*s)) (((N+3+a+s)/3)^3/(a*s))

lemma pair_ceiling {N u v k a j s i : ℕ}
    (small : k+a*j+s*i < N) (ap : 0 < a) (sp : 0 < s) (kl : u ≤ k) (kh : k ≤ v) :
    (k+1)*(j+1)*(i+1) ≤ pairCeiling N u v a s := by
  unfold pairCeiling
  have pos := Nat.mul_pos ap sp
  have step : a*(j+1)+s*(i+1) ≤ 2*((N+2+a+s-u)/2) := by
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  have step' : (k+1)+a*(j+1)+s*(i+1) ≤ 3*((N+3+a+s)/3) := by
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  apply le_min <;> apply (Nat.le_div_iff_mul_le pos).mpr
  · linarith only [Nat.mul_le_mul (show k+1 ≤ v+1 by omega) (double_mean step)]
  linarith only [triple_mean step']

structure PriceLimits where
  b : ℕ
  p : ℕ
  q : ℕ

def limitsAt (N u v a s t : ℕ) : PriceLimits :=
  ⟨pairCeiling N u v s t,pairCeiling N u v a t,pairCeiling N u v a s⟩

def allows (z : PriceLimits) (k j i f : ℕ) :=
  (k+1)*(i+1)*(f+1) ≤ z.b ∧ (k+1)*(j+1)*(f+1) ≤ z.p ∧ (k+1)*(j+1)*(i+1) ≤ z.q

lemma pair_fair {k b j p i q f a s t N u v : ℕ}
    (small : 2^k*b^j*p^i*q^f < 2^N) (al : 2^a ≤ b) (pl : 2^s ≤ p) (ql : 2^t ≤ q)
    (apos : 0 < a) (sp : 0 < s) (tp : 0 < t) (kl : u ≤ k) (kh : k ≤ v) :
    allows (limitsAt N u v a s t) k j i f := by
  have v0 : 2^(k+a*j+s*i+t*f) ≤ 2^k*b^j*p^i*q^f := by
    rw [pow_add,pow_add,pow_add,pow_mul,pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left al _))
      (Nat.pow_le_pow_left pl _)) (Nat.pow_le_pow_left ql _)
  have w : k+a*j+s*i+t*f < N :=
    lt_of_not_ge fun r => small.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) r).trans v0)
  exact ⟨pair_ceiling (by omega : k+s*i+t*f < N) sp tp kl kh,
    pair_ceiling (by omega : k+a*j+t*f < N) apos tp kl kh,
    pair_ceiling (by omega : k+a*j+s*i < N) apos sp kl kh⟩

def pairBound (h : ScaleBox) (s : Ledger) (I W : ℕ) :=
  if s.d=0 ∧ s.b=0 ∧ s.i=0 ∧ s.q=0 ∧ s.f=0 ∧ s.p≠0 then
    min (priceFor h s) (pairPrice h.T h.A s.p I W)
  else priceFor h s

lemma pair_le (h : ScaleBox) (s : Ledger) (I W : ℕ) :
    pairBound h s I W ≤ priceFor h s := by
  unfold pairBound
  split
  · exact min_le_left _ _
  exact le_rfl

lemma pair_required {h : ScaleBox} {s : Ledger} {k b j p i q f I W : ℕ}
    (r : Ranked k b j p i q f) (a : Fair h k b j i f)
    (start : pairStart k b j p i q f) (ih : i ≤ I) (wh : (k+1)*(j+1)*(f+1) ≤ W)
    (c : Covers s k b j p i q f)
    (miss : s.d=0 ∨ s.b=0 ∨ s.i=0 ∨ s.f=0)
    (d0 : s.d=0 → pairBound h s I W < 2^k)
    (b0 : s.b=0 → pairBound h s I W < b^j)
    (p0 : s.p=0 → priceFor h s < p)
    (q0 : s.q=0 → pairBound h s I W < q)
    (i0 : s.i=0 → priceFor h s < p^i)
    (f0 : s.f=0 → s.q≠0 → priceFor h s < q^f) : False := by
  by_cases z : pairBound h s I W=priceFor h s
  · rw [z] at d0 b0 q0
    refine next_required r a c miss d0 b0 p0 q0 i0 ?_
    intro u
    by_cases v : s.q=0
    · exact (q0 v).trans_le (Nat.le_self_pow r.a.fp.ne' _)
    exact f0 u v
  obtain ⟨ds,bs,js,qs,fs,ms⟩ :
      s.d=0 ∧ s.b=0 ∧ s.i=0 ∧ s.q=0 ∧ s.f=0 ∧ s.p≠0 := by
    by_contra v
    apply z
    unfold pairBound
    rw [if_neg v]
  have pl := Or.resolve_left c.2.2.1 ms
  have bl := a.base
  have b3 := r.a.b3
  have pr : priceFor h s = h.T*h.A^2*s.p^2 := by
    simp [priceFor,unitCost,ds,bs,js,qs,fs,chargeAt,paid,ms,show h.A≠0 by omega]
  have wide := i0 js
  rw [pr] at wide
  have big := (Nat.mul_le_mul (Nat.mul_le_mul a.total (Nat.pow_le_pow_left bl 2))
    (Nat.pow_le_pow_left pl 2)).trans_lt wide
  have pi := (pair_le h s I W).trans_lt (i0 js)
  have g := start _ (d0 ds) (b0 bs) pi (q0 qs) big
  have cost := g.trans (pair_price_mono a.total bl pl ih wh)
  have : pairBound h s I W < pairBound h s I W := lt_of_lt_of_le (Nat.lt_succ_self _)
    (show pairBound h s I W+1 ≤ pairBound h s I W from by
      conv_rhs => unfold pairBound
      rw [if_pos ⟨ds,bs,js,qs,fs,ms⟩]
      exact le_min (lt_of_le_of_ne (pair_le _ _ _ _) z) cost)
  exact lt_irrefl _ this

def coveredTop (s : Ledger) := max s.d (max s.b (max s.p (max s.q (max s.i s.f))))

def priceD (h : ScaleBox) (s : Ledger) :=
  max (coveredTop s) (max (8*(h.L/12)) 32 *
    (chargeAt h.A s.b*chargeAt s.p s.i*chargeAt s.q s.f))

def priceB (h : ScaleBox) (s : Ledger) (z : PriceLimits) :=
  max (coveredTop s) (max (8*z.b) (32*h.A) * (paid s.d*chargeAt s.p s.i*chargeAt s.q s.f))

def priceP (h : ScaleBox) (s : Ledger) (z : PriceLimits) :=
  max (coveredTop s) (max (8*z.p) (32*s.p) * (paid s.d*chargeAt h.A s.b*chargeAt s.q s.f))

def priceQ (h : ScaleBox) (s : Ledger) (z : PriceLimits) :=
  max (coveredTop s) (max (8*z.q) (32*s.q) * (paid s.d*chargeAt h.A s.b*chargeAt s.p s.i))

lemma fee_known_le {x e a u t : ℕ} (xl : 2 ≤ x) (ep : 0 < e)
    (hx : x ≤ a) (hu : recorded (x^e) u) (um : u=0 → t ≤ x^e) (ht : x<t) :
    localFee x e t ≤ chargeAt a u := by
  have z := fee_known xl ep hx hu um
  rw [fee_denom _ ht] at z
  exact Nat.le_of_mul_le_mul_left z (Nat.succ_pos _)

lemma covered_top (s : Ledger) :
    s.d ≤ coveredTop s ∧ s.b ≤ coveredTop s ∧ s.p ≤ coveredTop s ∧
    s.q ≤ coveredTop s ∧ s.i ≤ coveredTop s ∧ s.f ≤ coveredTop s := by
  unfold coveredTop
  omega

lemma fee_unseen {x t d : ℕ} (u : d ≤ t) (v : recorded x d)
    (w : t+1 ≤ x) : d=0 :=
  Or.resolve_right v fun h => (Nat.not_succ_le_self t) (w.trans (h.trans u))

set_option maxHeartbeats 800000 in
lemma local_required {h : ScaleBox} {s : Ledger} {z : PriceLimits} {k b j p i q f : ℕ}
    (r : Ranked k b j p i q f) (a : Fair h k b j i f) (v : allows z k j i f)
    (ord : localOrder k b j p i q f) (c : Covers s k b j p i q f)
    (sp : s.p ≠ 0) (sq : s.q ≠ 0)
    (miss : s.d=0 ∨ s.b=0 ∨ s.i=0 ∨ s.f=0)
    (hd : s.d=0 → priceD h s < 2^k)
    (hb : s.b=0 → priceB h s z < b^j)
    (hi : s.i=0 → priceP h s z < p^i)
    (hf : s.f=0 → priceQ h s z < q^f) : False := by
  let t := coveredTop s+1
  obtain ⟨ds,bs,_,qs,is0,fs⟩ := covered_top s
  obtain ⟨cd,cb,cp,cq,ci,cf⟩ := c
  have pl := Or.resolve_left cp sp
  have ql := Or.resolve_left cq sq
  have qt : q < t := Nat.lt_succ_of_le (ql.trans qs)
  have bd := r.a.b3
  have bp := r.a.bp
  have pq := r.a.pq
  have ad (u : s.d=0) : t ≤ 2^k := lt_of_le_of_lt (le_max_left _ _) (hd u)
  have ab (u : s.b=0) : t ≤ b^j := lt_of_le_of_lt (le_max_left _ _) (hb u)
  have ai (u : s.i=0) : t ≤ p^i := lt_of_le_of_lt (le_max_left _ _) (hi u)
  have af (u : s.f=0) : t ≤ q^f := lt_of_le_of_lt (le_max_left _ _) (hf u)
  have top : t ≤ 2^k ∨ t ≤ b^j ∨ t ≤ p^i ∨ t ≤ q^f := by
    rcases miss with u|u|u|u
    · exact .inl (ad u)
    · exact .inr (.inl (ab u))
    · exact .inr (.inr (.inl (ai u)))
    exact .inr (.inr (.inr (af u)))
  have d : localFee 2 k t ≤ paid s.d := by
    have e := fee_two r.a.kp cd ad
    rw [fee_denom _ (by omega : 2 < t)] at e
    exact Nat.le_of_mul_le_mul_left e (Nat.succ_pos _)
  have B := fee_known_le r.a.pb.two_le r.a.jp a.base cb ab (by omega)
  have P := fee_known_le r.a.pp.two_le r.a.ip pl ci ai (by omega)
  have Q := fee_known_le r.a.qp.two_le r.a.fp ql cf af qt
  have z0 := ord t qt top
  dsimp only at z0
  rcases z0 with ⟨w,u⟩|⟨w,u⟩|⟨w,u⟩|⟨w,u⟩
  · have l : (j+1)*(i+1)*(f+1) ≤ h.L/12 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr (by rw [mul_comm];exact a.lower)
    apply (hd (fee_unseen ds cd w)).not_ge
    exact u.trans ((Nat.mul_le_mul (max_le_max (Nat.mul_le_mul_left _ l) le_rfl)
      (Nat.mul_le_mul (Nat.mul_le_mul B P) Q)).trans (le_max_right _ _))
  · apply (hb (fee_unseen bs cb w)).not_ge
    exact u.trans ((Nat.mul_le_mul (max_le_max (Nat.mul_le_mul_left _ v.1)
      (Nat.mul_le_mul_left _ ((Nat.sub_le b 1).trans a.base)))
      (Nat.mul_le_mul (Nat.mul_le_mul d P) Q)).trans (le_max_right _ _))
  · apply (hi (fee_unseen is0 ci w)).not_ge
    exact u.trans ((Nat.mul_le_mul (max_le_max (Nat.mul_le_mul_left _ v.2.1)
      (Nat.mul_le_mul_left _ ((Nat.sub_le p 1).trans pl)))
      (Nat.mul_le_mul (Nat.mul_le_mul d B) Q)).trans (le_max_right _ _))
  apply (hf (fee_unseen fs cf w)).not_ge
  exact u.trans ((Nat.mul_le_mul (max_le_max (Nat.mul_le_mul_left _ v.2.2)
    (Nat.mul_le_mul_left _ ((Nat.sub_le q 1).trans ql)))
    (Nat.mul_le_mul (Nat.mul_le_mul d B) P)).trans (le_max_right _ _))

end EvenFour245212

/- Compare the product with the required threshold in every admissible order. -/

namespace EvenFour245212
open Finset

def callD (h : ScaleBox) (s : Ledger) (I : ℕ) (z : PriceLimits) :=
  if s.p≠0 ∧ s.q≠0 then priceD h s else pairBound h s I z.p

def callB (h : ScaleBox) (s : Ledger) (I : ℕ) (z : PriceLimits) :=
  if s.p≠0 ∧ s.q≠0 then priceB h s z else pairBound h s I z.p

def callP (h : ScaleBox) (s : Ledger) (z : PriceLimits) :=
  if s.p≠0 ∧ s.q≠0 then priceP h s z else priceFor h s

def callQ (h : ScaleBox) (s : Ledger) (z : PriceLimits) :=
  if s.p≠0 ∧ s.q≠0 then priceQ h s z else priceFor h s

def directStep (h : ScaleBox) (V : PriceLimits) (N I : ℕ) (next : Ledger → Bool) (s : Ledger) :=
  let w := priceFor h s
  let z := pairBound h s I V.p
  if s.d=0 ∨ s.b=0 ∨ s.i=0 ∨ s.f=0 then
    (if s.d=0 ∧ h.low ≤ callD h s I V then next { s with d := min h.high (callD h s I V) } else true) &&
    (if s.b=0 then next { s with b := callB h s I V } else true) &&
    (if s.p=0 then next { s with p := w } else true) &&
    (if s.i=0 ∧ s.p≠0 then next { s with i := callP h s V } else true) &&
    (if s.q=0 ∧ s.p≠0 then next { s with q := z } else true) &&
    (if s.f=0 ∧ s.q≠0 then next { s with f := callQ h s V } else true)
  else decide (s.d*s.b*s.i*s.f < 2^N)

def directTest (h : ScaleBox) (V : PriceLimits) (N I n : ℕ) : Ledger → Bool :=
  Nat.rec (motive:=fun _ => Ledger → Bool) (fun _ => false)
    (fun _ next => directStep h V N I next) n

set_option maxHeartbeats 1500000 in
lemma direct_sound {h : ScaleBox} {s : Ledger} {V : PriceLimits} {k b j p i q f N I n : ℕ}
    (r : Ranked k b j p i q f) (a : Fair h k b j i f)
    (start : pairStart k b j p i q f) (il : i ≤ I)
    (val : allows V k j i f) (ord : localOrder k b j p i q f)
    (c : Covers s k b j p i q f)
    (ok : directTest h V N I n s=true) : 2^k*b^j*p^i*q^f < 2^N := by
  induction n generalizing s with
  | zero => exact False.elim (Bool.false_ne_true ok)
  | succ n ih =>
    change directStep h V N I (directTest h V N I n) s=true at ok
    unfold directStep at ok
    dsimp only at ok
    split at ok
    case isFalse h0 => exact ledger_done c h0 (of_decide_eq_true ok)
    rename_i unpaid
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨d,y⟩,u⟩,m⟩,v⟩,w⟩ := ok
    have keep := c
    obtain ⟨d',y',u',v',m',w'⟩ := c
    by_contra! contra
    have fail {s : Ledger} (x : directTest h V N I n s=true) (l : Covers s k b j p i q f) :
        False := contra.not_gt (ih l x)
    have d0 (t : s.d=0) : callD h s I V < 2^k := by
      by_contra! z
      rw [if_pos (And.intro t (a.lo.trans z))] at d
      exact fail d ⟨Or.inr (le_min a.hi z),y',u',v',m',w'⟩
    have b0 (t : s.b=0) : callB h s I V < b^j := by
      by_contra! z
      rw [if_pos t] at y
      exact fail y ⟨d',Or.inr z,u',v',m',w'⟩
    have p0 (t : s.p=0) : priceFor h s < p := by
      by_contra! z
      rw [if_pos t] at u
      exact fail u ⟨d',y',Or.inr z,v',m',w'⟩
    have i0 (t : s.i=0) : callP h s V < p^i := by
      by_cases ep : s.p=0
      · rw [callP, if_neg (fun l => l.1 ep)]
        exact (p0 ep).trans_le (Nat.le_self_pow r.a.ip.ne' _)
      by_contra! z
      rw [if_pos (And.intro t ep)] at m
      exact fail m ⟨d',y',u',v',Or.inr z,w'⟩
    have q0 (t : s.q=0) : pairBound h s I V.p < q := by
      by_cases ep : s.p=0
      · exact (pair_le _ _ _ _).trans_lt ((p0 ep).trans r.a.pq)
      by_contra! z
      rw [if_pos (And.intro t ep)] at v
      exact fail v ⟨d',y',u',Or.inr z,m',w'⟩
    have f0 (t : s.f=0) (eq : s.q≠0) : callQ h s V < q^f := by
      by_contra! z
      rw [if_pos (And.intro t eq)] at w
      exact fail w ⟨d',y',u',v',m',Or.inr z⟩
    by_cases ready : s.p≠0 ∧ s.q≠0
    · simp only [callD,callB,callP,callQ,if_pos ready] at d0 b0 i0 f0
      exact local_required r a val ord keep ready.1 ready.2 unpaid d0 b0 i0 (fun t => f0 t ready.2)
    simp only [callD,callB,callP,callQ,if_neg ready] at d0 b0 i0 f0
    exact pair_required r a start il val.2.1 keep unpaid d0 b0 p0 q0 i0 f0

def directRange (N R u v a s t A P Q : ℕ) :=
  directTest (scaleBox N u v a s t A) (limitsAt N u v a s t) R (N/s) 7 ⟨0,0,P,Q,0,0⟩

lemma direct_range {k b j p i q f N R u v a s t A P Q : ℕ}
    (r : Ranked k b j p i q f) (start : pairStart k b j p i q f)
    (ord : localOrder k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^N) (kl : u ≤ k) (kh : k ≤ v)
    (al : 2^a ≤ b) (pl : 2^s ≤ p) (ql : 2^t ≤ q) (apos : 0 < a) (sp : 0 < s) (tp : 0 < t)
    (bh : b ≤ A) (ph : recorded p P) (qh : recorded q Q)
    (check : directRange N R u v a s t A P Q=true) :
    2^k*b^j*p^i*q^f < 2^R := by
  have cap : i ≤ N/s := by
    apply (Nat.le_div_iff_mul_le sp).mpr
    rw [mul_comm]
    have w : 2^(s*i) < 2^N := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left pl i).trans_lt (((Nat.le_mul_of_pos_left _
        (Nat.mul_pos (Nat.two_pow_pos k) (pow_pos r.a.pb.pos j))).trans
        (Nat.le_mul_of_pos_right _ (pow_pos r.a.qp.pos f))).trans_lt small)
    exact le_of_not_ge (fun z => w.not_ge (Nat.pow_le_pow_right (by decide) z))
  exact direct_sound (n:=7) (s:=⟨0,0,P,Q,0,0⟩) r (fair_scale small al pl ql apos sp tp kl kh bh)
    start cap (pair_fair small al pl ql apos sp tp kl kh) ord ⟨Or.inl rfl,Or.inl rfl,ph,qh,Or.inl rfl,Or.inl rfl⟩ check

def leadingDirect (N R u v a s t : ℕ) :=
  directRange N R u v a a a (v+1) (2^s) 0 &&
  (if u < 50 then
     directRange N R u v a s s (v+1) 0 0
   else
     let P := 8*(v+1)^4
     directRange N R u v a s s (v+1) P (2^t) && directRange N R u v a s t (v+1) P 0)

def fullDirect (N R u v a s t : ℕ) :=
  decide (0 < a ∧ 0 < s ∧ 0 < t ∧ (a=1 ∨ 2*2^a ≤ u+1) ∧ (10 ≤ u ∨ v ≤ 49)) &&
  leadingDirect N R u v a s t &&
  if u < 10 then directRange N R u v a a a 32768 32768 0
  else directRange N R u v a a a (3*v) (4*(v+1)^2) 0

lemma leading_direct {k b j p i q f N R u v a s t : ℕ}
    (r : Ranked k b j p i q f) (start : pairStart k b j p i q f)
    (ord : localOrder k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^N) (kl : u ≤ k) (kh : k ≤ v)
    (al : 2^a ≤ b) (ap : 0 < a) (sp : 0 < s) (tp : 0 < t)
    (bh : b ≤ k+1) (lim : middleLimit k b p)
    (ok : leadingDirect N R u v a s t=true) :
    2^k*b^j*p^i*q^f < 2^R := by
  obtain ⟨x,g⟩ := Bool.and_eq_true_iff.mp ok
  have pl := al.trans r.a.bp.le
  have ql := pl.trans r.a.pq.le
  by_cases low : p ≤ 2^s
  · exact direct_range r start ord small kl kh al pl ql ap ap ap (by omega) (Or.inr low)
      (Or.inl rfl) x
  have hi := (lt_of_not_ge low).le
  have qq := hi.trans r.a.pq.le
  split at g
  · exact direct_range r start ord small kl kh al hi qq ap sp sp (by omega) (Or.inl rfl)
      (Or.inl rfl) g
  rename_i h
  obtain ⟨y,z⟩ := Bool.and_eq_true_iff.mp g
  have pm : p ≤ 8*(v+1)^4 := (lim (by omega)).le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))
  by_cases qs : q ≤ 2^t
  · exact direct_range r start ord small kl kh al hi qq ap sp sp (by omega) (Or.inr pm)
      (Or.inr qs) y
  exact direct_range r start ord small kl kh al hi (le_of_not_ge qs) ap sp tp
    (by omega) (Or.inr pm) (Or.inl rfl) z

lemma direct_band {k b j p i q f N R u v a s t : ℕ}
    (r : Ranked k b j p i q f) (start : pairStart k b j p i q f)
    (ord : localOrder k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^N) (lim : middleLimit k b p)
    (kl : u ≤ k) (kh : k ≤ v) (ok : fullDirect N R u v a s t=true) :
    2^k*b^j*p^i*q^f < 2^R := by
  unfold fullDirect at ok
  obtain ⟨z,g⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨y,x⟩ := Bool.and_eq_true_iff.mp z
  obtain ⟨ap,sp,tp,e,w⟩ := of_decide_eq_true y
  have bp := r.a.bp
  have b3 := r.a.b3
  have kb := lower_power r.a
  have al : 2^a ≤ b := by
    rcases e with h|h
    · rw [h]; omega
    omega
  by_cases near : b ≤ k+1
  · exact leading_direct r start ord small kl kh al ap sp tp near lim x
  have pl := al.trans bp.le
  have ql := pl.trans r.a.pq.le
  split at g
  · have pm := small_dyad_cutoff r.a (by omega) (by omega)
    exact direct_range r start ord small kl kh al pl ql ap ap ap (by omega) (Or.inr pm.le)
      (Or.inl rfl) g
  rename_i high
  have pm := (second_from_large r.a (by omega) (by omega)).le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show k+1 ≤ v+1 by omega) 2))
  have bl := triple_bound r.a (by omega)
  exact direct_range r start ord small kl kh al pl ql ap ap ap (by omega) (Or.inr pm)
    (Or.inl rfl) g

end EvenFour245212

/- Two further height reductions and the dyadic exponent bound. -/

namespace EvenFour245212
open Finset

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 12000 in
lemma descend4200 {k b j p i q f : ℕ}
    (r : Ranked k b j p i q f) (start : pairStart k b j p i q f)
    (ord : localOrder k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^4608) (lim : middleLimit k b p) (hi : k < 2314) :
    2^k*b^j*p^i*q^f < 2^4200 := by
  have kp := r.a.kp
  by_cases u38 : k ≤ 38
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4608 4200 1 38 1 71 71=true)
  by_cases u49 : k ≤ 49
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4608 4200 39 49 4 51 51=true)
  by_cases u386 : k ≤ 386
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4608 4200 50 386 4 25 95=true)
  by_cases u710 : k ≤ 710
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4608 4200 387 710 7 29 95=true)
  by_cases u1618 : k ≤ 1618
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4608 4200 711 1618 8 35 95=true)
  exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4608 4200 1619 2313 9 41 105=true)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 12000 in
lemma descend4096 {k b j p i q f : ℕ}
    (r : Ranked k b j p i q f) (start : pairStart k b j p i q f)
    (ord : localOrder k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^4200) (lim : middleLimit k b p) (hi : k < 2314) :
    2^k*b^j*p^i*q^f < 2^4096 := by
  have kp := r.a.kp
  by_cases u37 : k ≤ 37
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4200 4096 1 37 1 69 69=true)
  by_cases u49 : k ≤ 49
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4200 4096 38 49 4 65 65=true)
  by_cases u295 : k ≤ 295
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4200 4096 50 295 4 25 95=true)
  by_cases u298 : k ≤ 298
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4200 4096 296 298 7 25 95=true)
  by_cases u299 : k ≤ 299
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4200 4096 299 299 7 22 89=true)
  by_cases u301 : k ≤ 301
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4200 4096 300 301 7 29 95=true)
  by_cases u338 : k ≤ 338
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4200 4096 302 338 7 29 95=true)
  by_cases u584 : k ≤ 584
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4200 4096 339 584 7 25 95=true)
  by_cases u608 : k ≤ 608
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4200 4096 585 608 8 29 95=true)
  by_cases u910 : k ≤ 910
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4200 4096 609 910 8 32 95=true)
  by_cases u1297 : k ≤ 1297
  · exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4200 4096 911 1297 8 35 95=true)
  exact direct_band r start ord small lim (by omega) (by omega)
      (by decide +kernel : fullDirect 4200 4096 1298 2313 9 41 105=true)

lemma dyadic4096 {k b j p i q f : ℕ} (a : FourData k b j p i q f)
    (small : 2^k*b^j*p^i*q^f < 2^4096) : k < 2058 := by
  by_contra! h
  have kb := lower_power a.a
  have bp := a.a.bp
  have pq := a.a.pq
  have w := three_ceiling small (by omega : 2^10 ≤ b) (by omega : 2^10 ≤ p)
    (by omega : 2^10 ≤ q) (by decide) (by decide) (by decide) h
  have m : (j+1)*(i+1)*(f+1) ≤ 2^19 := by
    have d : threeCeiling 4096 2058 10 10 10 ≤ 12*2^19 := by decide
    exact Nat.le_of_mul_le_mul_left (w.trans d) (by decide : 0 < 12)
  have z : 2^(2*k) < 2^(4096+19) := by
    rw [two_mul,pow_add,pow_add]
    linarith only [Nat.mul_lt_mul_of_pos_left (high_bit a.a) (Nat.two_pow_pos k),
      Nat.mul_le_mul_left (2^k*b^j*p^i*q^f) m,
      Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos 19)]
  exact z.not_ge (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem height4096 {n : ℕ} (hn : 0 < n) (two : 2 ∣ n)
    (hs : n.primeFactors.card=4) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    n < 2^4096 ∧ n.factorization 2 < 2058 := by
  obtain ⟨v,pr,he,h⟩ := dyadic_inputs hn two ha
  obtain ⟨b,hb,p,hp,q,hq,b3,bp,pq,r⟩ := ordered_four hs v pr
  have a := data_source hs v pr he h hb hp hq b3 bp pq r
  have start := height4608 hn two hs ha
  have eq := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [r] at eq
  have u := eq.symm.trans_lt start.1
  have cap0 := start.2
  have rank := ranked_source hs v pr he h hb hp hq r a.a
  have st := pair_start hs v pr he h r a.a
  have ord := local_order hs v pr he h hb hp hq b3 bp pq r
  have d := sharp_source hs v pr he h hb hp hq b3 bp pq r
  have lim : middleLimit (n.factorization 2) b p := fun kl => (quartic_middle d kl (u.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))).2.2
  have w := descend4200 rank st ord u lim cap0
  have m := descend4096 rank st ord w lim cap0
  exact ⟨eq ▸ m,dyadic4096 a m⟩

end EvenFour245212

/- At least one of the three odd exponents is at most 36. -/

namespace EvenFour245212
open Finset

lemma prefix_all {s : Finset ℕ} {e : ℕ → ℕ} (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e) :
    let W := 12*(∏ x ∈ s, (e x+1))*(∏ x ∈ s, if x=2 then 1 else x^2)
    let v := fun x : ℕ => x^(e x)
    ∀ t : ℕ, (∃ i ∈ s, t ≤ v i) → t ≤ W * ∏ x ∈ s.filter (fun x => v x<t), v x := by
  intro W v t top
  have hp (i : ℕ) (u : i ∈ s) := (pr i u).two_le
  have p := ordinary hp he eq (four_ordinary hs two pr he eq top)
  rw [hs,show 3*(4:ℕ)=12 by decide] at p
  apply p.trans
  unfold W v
  rw [prod_filter,mul_assoc 12,← prod_mul_distrib,mul_assoc 12,← prod_mul_distrib]
  apply Nat.mul_le_mul_left
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro x hx
  have d := fee_digit x (hp x hx) (e x) t
  simpa only [fee,charge,if_pos,le_refl,pow_zero,ite_self,one_mul] using d

lemma without_two {s : Finset ℕ} (two : 2 ∈ s) (v : ℕ → ℕ) (t : ℕ) :
    (∏ x ∈ s.filter (fun x => v x<t), v x) =
    (if v 2<t then v 2 else 1)*(∏ x ∈ (s.erase 2).filter (fun x => v x<t), v x) := by
  rw [prod_filter,prod_filter,← mul_prod_erase s _ two]

lemma sorted_ones {s : Finset ℕ} {v : ℕ → ℕ} {W : ℕ} (wp : 0 < W)
    (vp : ∀ x ∈ s, 0 < v x)
    (bound : ∀ x ∈ s, v x ≤ W * ∏ y ∈ s.filter (fun y => v y<v x), v y)
    {m : ℕ} (pow : 2^s.card=m+1) : (∏ x ∈ s, v x) ≤ W^m := by
  have z := sorted_bound s v (fun _ => 1) W vp (by simpa only [pow_one] using bound)
  simp only [pow_one,prod_const,show (1:ℕ)+1=2 by decide,pow] at z
  rw [pow_succ'] at z
  exact Nat.le_of_mul_le_mul_left z wp

lemma sorted_odd {s : Finset ℕ} {v : ℕ → ℕ} {W : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s) (wp : 0 < W) (vp : ∀ x ∈ s, 0 < v x)
    (bound : ∀ t : ℕ, (∃ i ∈ s, t ≤ v i) → t ≤ W * ∏ x ∈ s.filter (fun x => v x<t), v x) :
    let M := ∏ x ∈ s.erase 2, v x
    v 2*M ≤ W^15 ∧ M ≤ (W*v 2)^7 ∧ M ≤ W^14 ∧
    ∀ u : ℕ, (∀ x ∈ s.erase 2, u ≤ v x) → u ≤ W^2 ∧ u ≤ W*v 2 := by
  intro M
  have full : v 2*M ≤ W^15 := by
    unfold M
    rw [mul_prod_erase _ _ two]
    apply sorted_ones wp vp _ (by rw [hs]; decide)
    exact fun x hx => bound _ ⟨x,hx,le_rfl⟩
  have tp := vp 2 two
  have odd : M ≤ (W*v 2)^7 := by
    apply sorted_ones (Nat.mul_pos wp tp) (fun x hx => vp x (mem_of_mem_erase hx))
      _ (by rw [card_erase_of_mem two,hs]; decide)
    intro x hx
    have d := bound _ ⟨x,mem_of_mem_erase hx,le_rfl⟩
    rw [without_two two,← mul_assoc] at d
    exact d.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by split <;> omega)))
  have mid : M ≤ W^14 := by
    by_cases h : v 2 ≤ W
    · exact odd.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 7).trans_eq (by ring))
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ (le_of_not_ge h)).trans
      (full.trans_eq (by ring : W^15=W*W^14))) wp
  refine ⟨full,odd,mid,?_⟩
  intro u low
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (s.erase 2).card by rw [card_erase_of_mem two];omega)
  have cut (t : ℕ) (le : t ≤ u) : t ≤ W * (if v 2<t then v 2 else 1) := by
    have z := bound t ⟨x,mem_of_mem_erase hx,le.trans (low x hx)⟩
    have e : (s.erase 2).filter (fun x => v x<t) = ∅ :=
      filter_eq_empty_iff.mpr fun y hy => not_lt_of_ge (le.trans (low y hy))
    rw [without_two two,e,prod_empty,mul_one] at z
    exact z
  have d := cut u le_rfl
  by_cases h : v 2 < u
  · have g := cut _ h.le
    rw [if_neg (lt_irrefl _),mul_one] at g
    rw [if_pos h] at d
    exact ⟨d.trans ((Nat.mul_le_mul_left _ g).trans_eq (pow_two _).symm),d⟩
  rw [if_neg h,mul_one] at d
  exact ⟨d.trans (Nat.le_self_pow (by decide) _), d.trans (Nat.le_mul_of_pos_right _ tp)⟩

def tripleSize (k j i f : ℕ) := 12*((k+1)*(j+1)*(i+1)*(f+1))

lemma triple_pos (k j i f : ℕ) : 0 < tripleSize k j i f := by
  unfold tripleSize; positivity

def oddPowers (k b j p i q f : ℕ) : Prop :=
  let M := b^j*p^i*q^f
  let W := tripleSize k j i f * (b*p*q)^2
  2^k*M ≤ W^15 ∧ M ≤ (W*2^k)^7 ∧ M ≤ W^14 ∧
  ∀ r : ℕ, r ≤ j → r ≤ i → r ≤ f → b^r ≤ W^2 ∧ b^r ≤ W*2^k

lemma odd_powers {s : Finset ℕ} {e : ℕ → ℕ} {b p q : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (b3 : 3 ≤ b) (bp : b < p) (pq : p < q)
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ s, z x) = z 2*z b*z p*z q) :
    oddPowers (e 2) b (e b) p (e p) q (e q) := by
  let M := b^(e b)*p^(e p)*q^(e q)
  let W := tripleSize (e 2) (e b) (e p) (e q) * (b*p*q)^2
  let v (x : ℕ) := x^(e x)
  have wp : 0 < W := by
    have := triple_pos (e 2) (e b) (e p) (e q)
    have b0 : 0 < b := by omega
    have p0 : 0 < p := by omega
    have q0 : 0 < q := by omega
    unfold W; positivity
  have pm : (∏ x ∈ s.erase 2, v x)=M := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (e 2))
    have z := sel v
    rw [← mul_prod_erase s _ two] at z
    unfold v at *
    unfold M
    simpa only [mul_assoc] using z
  have z : ∀ t : ℕ, (∃ i ∈ s, t ≤ v i) → t ≤ W * ∏ x ∈ s.filter (fun x => v x<t), v x := by
    have d := prefix_all hs two pr he eq
    dsimp only at d
    rw [sel,sel] at d
    simpa only [W,v,tripleSize,if_pos,if_false,show b≠2 by omega,show p≠2 by omega,
      show q≠2 by omega,one_mul,mul_pow] using d
  have u := sorted_odd hs two wp (fun x hx => pow_pos (pr x hx).pos (e x)) z
  dsimp only at u
  rw [pm] at u
  refine ⟨u.1,u.2.1,u.2.2.1,?_⟩
  intro r j i f
  apply u.2.2.2
  intro x hx
  have c := mem_erase.mp hx
  have hit : x=b ∨ x=p ∨ x=q := by
    by_contra! h
    let y (a : ℕ) := if a=x then (0 : ℕ) else 1
    have g := sel y
    rw [← mul_prod_erase _ _ c.2] at g
    simp [y,Ne.symm c.1,Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2] at g
  have low : b ≤ x := by omega
  have pow : r ≤ e x := by rcases hit with rfl|rfl|rfl <;> assumption
  exact (Nat.pow_le_pow_left low r).trans (Nat.pow_le_pow_right (by omega) pow)

lemma power_cancel {A W P r d m : ℕ} (h : W=A*P^2) (pos : 0 < W)
    (bound : P^r ≤ W^d) (split : m+2*d=r) : W^m ≤ A^r := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos (2*d))
  rw [← pow_add,split]
  calc
    W^r = A^r*(P^r)^2 := by rw [h,mul_pow,← pow_mul,← pow_mul,mul_comm 2 r]
    _ ≤ A^r*(W^d)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = _ := by rw [← pow_mul,mul_comm d 2]

lemma cross_power {a b c r m v : ℕ} (rp : 0 < r)
    (h : a^r ≤ b^v) (z : b^m ≤ c^r) :
    a^m ≤ c^v := by
  have t : (a^m)^r ≤ (c^v)^r := calc
    _ = (a^r)^m := by rw [← pow_mul,← pow_mul,mul_comm m]
    _ ≤ (b^v)^m := Nat.pow_le_pow_left h _
    _ = (b^m)^v := by rw [← pow_mul,← pow_mul,mul_comm v]
    _ ≤ (c^r)^v := Nat.pow_le_pow_left z _
    _ = _ := by rw [← pow_mul,← pow_mul,mul_comm r]
  exact le_of_not_gt fun g => t.not_gt (Nat.pow_lt_pow_left g rp.ne')

lemma length_rule {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f) :
    (k+1-b)*j ≤ b+1 := by
  by_cases h : k+1 < b
  · rw [Nat.sub_eq_zero_of_le h.le,zero_mul];omega
  have m : k*moment b (j+1) < (k+1)*scale b j := by
    have r := expanded a
    have u := (scale_pos a.pb.two_le j).trans (coarse a.pb.two_le a.jp).1
    have x := (coarse a.pp.two_le a.ip).1
    have y := (coarse a.qp.two_le a.fp).1
    have w := Nat.mul_le_mul x.le y.le
    have pos := Nat.mul_pos (Nat.mul_pos u ((scale_pos a.pp.two_le i).trans x))
      ((scale_pos a.qp.two_le f).trans y)
    apply Nat.lt_of_mul_lt_mul_right (a:=2^(k+1)*(scale p i*scale q f))
    dsimp only at r
    linarith only [r,pos,Nat.mul_le_mul_left (k*2^(k+1)*moment b (j+1)) w,
      Nat.zero_le ((2^(k+1)-1)*geom b (j+1)*geom p (i+1)*geom q (f+1))]
  have id : moment b (j+1)=moment b j+scale b j := by
    unfold moment scale
    rw [sum_range_succ,mul_comm (b^j)]
  have bp := a.pb.two_le
  have g : (b-1)*moment b j+geom b (j+1)=scale b j := by
    linarith only [(telescoping bp j).2,congrArg (fun x : ℕ => (b-1)*x) id,
      congrArg (fun x : ℕ => x*scale b j) (Nat.sub_add_cancel (by omega : 1 ≤ b))]
  apply thin_length a.b3 a.jp
  linarith only [m,g,congrArg (fun x : ℕ => k*x) id,
    congrArg (fun x : ℕ => x*moment b j) (Nat.sub_add_cancel (le_of_not_gt h)),
    congrArg (fun x : ℕ => x*moment b j) (Nat.sub_add_cancel (by omega : 1 ≤ b))]

lemma common_power {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (c : oddPowers k b j p i q f) (j0 : 37 ≤ j) (i0 : 37 ≤ i) (f0 : 37 ≤ f) :
    let T := tripleSize k j i f
    let n := 2^k*b^j*p^i*q^f
    n^9 ≤ T^555 ∧ b^9 ≤ T^2 ∧ b^23 ≤ T*2^k ∧ k ≤ b-1+(b+1)/37 := by
  intro T n
  let P := b*p*q
  let W := T*P^2
  have wp : 0 < W := Nat.mul_pos (triple_pos _ _ _ _)
    (pow_pos (Nat.mul_pos (Nat.mul_pos a.pb.pos a.pp.pos) a.qp.pos) _)
  have size : P^37 ≤ b^j*p^i*q^f := by
    rw [show P=b*p*q from rfl,mul_pow,mul_pow]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right a.pb.pos j0)
      (Nat.pow_le_pow_right a.pp.pos i0)) (Nat.pow_le_pow_right a.qp.pos f0)
  obtain ⟨x,y,z,t⟩ := c
  obtain ⟨first,last⟩ := t 37 j0 i0 f0
  have one : W^9 ≤ T^37 := power_cancel rfl wp (size.trans z) (by decide)
  have two : (W*2^k)^23 ≤ (T*2^k)^37 :=
    power_cancel (show W*2^k=T*2^k*P^2 by unfold W;ring) (Nat.mul_pos wp (Nat.two_pow_pos _))
      (size.trans y) (by decide)
  have u : n ≤ W^15 := by simpa only [n,W,T,P,mul_assoc] using x
  have len := (Nat.mul_le_mul_left (k+1-b) j0).trans (length_rule a)
  have cap := (Nat.le_div_iff_mul_le (by decide : 0 < 37)).mpr len
  have b3 := a.b3
  refine ⟨?_,cross_power (by decide : 0 < 37) first one,?_,by omega⟩
  · have d := (Nat.pow_le_pow_left u 9)
    rw [← pow_mul,mul_comm 15, pow_mul] at d
    exact d.trans ((Nat.pow_le_pow_left one 15).trans_eq (by rw [← pow_mul]))
  simpa only [pow_one] using cross_power (by decide : 0 < 37)
    (show b^37 ≤ (W*2^k)^1 by rw [pow_one];exact last) two

lemma small_base_bit {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (kb : k ≤ 15) (small : 2^k*b^j*p^i*q^f < 2^7965)
    (c : oddPowers k b j p i q f) (j0 : 37 ≤ j) (i0 : 37 ≤ i) (f0 : 37 ≤ f) :
    2^k*b^j*p^i*q^f < 2^720 := by
  let T := tripleSize k j i f
  let P := b*p*q
  let W := T*P^2
  let D := 2^k
  let M := b^j*p^i*q^f
  have wp : 0 < W := Nat.mul_pos (triple_pos _ _ _ _)
    (pow_pos (Nat.mul_pos (Nat.mul_pos a.pb.pos a.pp.pos) a.qp.pos) _)
  have size : P^37 ≤ M := by
    unfold M P
    rw [mul_pow,mul_pow]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right a.pb.pos j0)
      (Nat.pow_le_pow_right a.pp.pos i0)) (Nat.pow_le_pow_right a.qp.pos f0)
  have m : M ≤ (W*D)^7 := c.2.1
  have two : (W*D)^23 ≤ (T*D)^37 :=
    power_cancel (show W*D=T*D*P^2 by unfold W;ring) (Nat.mul_pos wp (Nat.two_pow_pos _))
      (size.trans m) (by decide)
  have bd : M^23 ≤ (T*D)^259 := by
    have d := Nat.pow_le_pow_left m 23
    rw [← pow_mul,mul_comm 7,pow_mul] at d
    exact d.trans ((Nat.pow_le_pow_left two 7).trans_eq (by rw [← pow_mul]))
  have h := a.b3
  have bp := a.bp
  have pq := a.pq
  have lim : T ≤ tauCeiling 7965 1 1 1 :=
    tau_ceiling small (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
  have dl : D ≤ 2^15 := Nat.pow_le_pow_right (by decide) kb
  have u : (D*M)^23 < (2^720)^23 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left dl _) (bd.trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul lim dl) _))).trans_lt (by decide +kernel)
  have z : D*M < 2^720 :=
    lt_of_not_ge fun r => u.not_ge (Nat.pow_le_pow_left r 23)
  simpa only [D,M,mul_assoc] using z

lemma common_ceiling {k b j p i q f a N L : ℕ} (d : OrderedFour k b j p i q f)
    (low : 2^a ≤ b) (ap : 0 < a)
    (small : 2^k*b^j*p^i*q^f < 2^N)
    (ineq : (2^k*b^j*p^i*q^f)^9 ≤ (tripleSize k j i f)^555)
    (test : (tauCeiling N a a a)^555 < 2^(L*9)) :
    2^k*b^j*p^i*q^f < 2^L := by
  have t := tau_ceiling small low (low.trans d.bp.le) (low.trans (d.bp.trans d.pq).le) ap ap ap
  rw [pow_mul] at test
  have u := (ineq.trans (Nat.pow_le_pow_left t _)).trans_lt test
  exact lt_of_not_ge fun z => u.not_ge (Nat.pow_le_pow_left z 9)

lemma size_check {b k T V l r : ℕ} (low : l ≤ b) (high : b < r)
    (cap : T ≤ V) (z : b^23 ≤ T*2^k) (limit : k ≤ b-1+(b+1)/37)
    (check : intervalTest l (r-l) (fun x => decide (V*2^(x-1+(x+1)/37)<x^23))=true) :
    False := by
  have hit := of_decide_eq_true (interval_ok check low (by omega))
  exact hit.not_ge (z.trans (Nat.mul_le_mul cap (Nat.pow_le_pow_right (by decide) limit)))

theorem no_common {k b j p i q f : ℕ} (d : OrderedFour k b j p i q f)
    (bl : 3 ≤ b) (small : 2^k*b^j*p^i*q^f < 2^7965)
    (c : oddPowers k b j p i q f) :
    j ≤ 36 ∨ i ≤ 36 ∨ f ≤ 36 := by
  by_contra! h
  obtain ⟨prod,base,z,cap⟩ := common_power d c h.1 h.2.1 h.2.2
  have bp := d.bp
  have pq := d.pq
  by_cases smallb : b < 16
  · have below : k ≤ 15 := by omega
    have e := small_base_bit d below small c h.1 h.2.1 h.2.2
    have t := tau_ceiling e (by omega : 2^1 ≤ b) (by omega : 2^1 ≤ p) (by omega : 2^1 ≤ q)
      (by decide) (by decide) (by decide)
    exact size_check (l:=3) bl smallb t z cap (by decide +kernel)
  by_cases h4 : b < 32
  · have low : 2^4 ≤ b := by omega
    have t := tau_ceiling small low (low.trans bp.le) (low.trans (bp.trans pq).le)
      (by decide) (by decide) (by decide)
    exact size_check (l:=16) low h4 t z cap (by decide +kernel)
  by_cases h5 : b < 64
  · have low : 2^5 ≤ b := by omega
    have t := tau_ceiling small low (low.trans bp.le) (low.trans (bp.trans pq).le)
      (by decide) (by decide) (by decide)
    exact size_check (l:=32) low h5 t z cap (by decide +kernel)
  by_cases h6 : b < 128
  · have low : 2^6 ≤ b := by omega
    have e2448 := common_ceiling (L:=2448) d low (by decide) small prod (by decide +kernel)
    have e2030 := common_ceiling (L:=2030) d low (by decide) e2448 prod (by decide +kernel)
    have e1964 := common_ceiling (L:=1964) d low (by decide) e2030 prod (by decide +kernel)
    have t := tau_ceiling e1964 low (low.trans bp.le) (low.trans (bp.trans pq).le)
      (by decide) (by decide) (by decide)
    exact size_check (l:=64) low h6 t z cap (by decide +kernel)
  have low : 2^7 ≤ b := by omega
  have e2407 := common_ceiling (L:=2407) d low (by decide) small prod (by decide +kernel)
  have e1983 := common_ceiling (L:=1983) d low (by decide) e2407 prod (by decide +kernel)
  have t := tau_ceiling e1983 low (low.trans bp.le) (low.trans (bp.trans pq).le)
    (by decide) (by decide) (by decide)
  have u := (Nat.pow_le_pow_left low 9).trans (base.trans (Nat.pow_le_pow_left t _))
  exact (not_le_of_gt (by decide +kernel : (tauCeiling 1983 7 7 7)^2 < (2^7)^9)) u

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem one_short_exponent {n : ℕ} (hn : 0 < n) (two : 2 ∣ n)
    (hs : n.primeFactors.card=4) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    ∃ r ∈ n.primeFactors.erase 2, n.factorization r ≤ 36 := by
  obtain ⟨v,pr,he,h⟩ := dyadic_inputs hn two ha
  obtain ⟨b,hb,p,hp,q,hq,b3,bp,pq,r⟩ := ordered_four hs v pr
  have a := data_source hs v pr he h hb hp hq b3 bp pq r
  have c := odd_powers hs v pr he h b3 bp pq r
  have eq := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [r] at eq
  have low := a.a.b3
  have small := (height7965 hn two hs ha).1
  rcases no_common a.a low (eq.symm.le.trans_lt small) c with u|u|u
  · exact ⟨b,mem_erase.mpr ⟨by omega,hb⟩,u⟩
  · exact ⟨p,mem_erase.mpr ⟨by omega,hp⟩,u⟩
  exact ⟨q,mem_erase.mpr ⟨by omega,hq⟩,u⟩

end EvenFour245212

/- Sharper error bounds and an exponent discount. -/

namespace EvenFour245212
open Finset

lemma strong_ordinary {s : Finset ℕ} {e : ℕ → ℕ} {t m : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (eq : exactSum s e) (h : ¬ saturated s e t)
    (ht : ∀ i ∈ s, i < t) (hm : ∀ i ∈ s, m ≤ (e i+1)*(i-1)) :
    m*t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t) := by
  refine product_estimate s (fun i => moment i (e i+1)) (fun i => geom i (e i+1))
    (fun i => scale i (e i)) (fun i => numer i (e i) t) (fun i => numerG i (e i) t) _
    (m*t) (fun i hi => scale_pos (hp i hi) _) ?_ eq h
  intro i hi
  dsimp only [denom,numer,numerG]
  simp only [if_neg (ht i hi).not_ge]
  by_cases z : t ≤ i^(e i)
  · simpa only [if_pos z] using approx_strong (hp i hi) (he i hi) z (hm i hi)
  simp only [if_neg z]
  exact ⟨close.self le_rfl, close.self (Nat.mul_le_mul_right _ (coarse (hp i hi) (he i hi)).2.2)⟩

def toll (x h t : ℕ) :=
  ((h+1)*(if x=2 then 1 else x^2))*(if x^h<t then x^h else 1)

lemma toll_le {x : ℕ} (h : 2 ≤ x) (e t : ℕ) : denom x e t ≤ toll x e t := by
  simpa only [fee,charge,if_pos,le_refl,pow_zero,ite_self,one_mul,toll] using
    fee_digit x h e t

lemma toll_gain {s : Finset ℕ} {e : ℕ → ℕ} {t m : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (hm : ∀ i ∈ s, m ≤ (e i+1)*(i-1)) (bound : ∀ x ∈ s, x≠2 → m ≤ x^2)
    (big : 2 < t) (top : ∃ i ∈ s, t ≤ i^(e i)) :
    m*t ≤ 12*(∏ x ∈ s, toll x (e x) t) := by
  have hp (i : ℕ) (u : i ∈ s) := (pr i u).two_le
  have g : ¬ saturated s e t := four_ordinary hs two pr he eq top
  by_cases all : ∀ i ∈ s, i < t
  · have z := strong_ordinary hp he eq g all hm
    rw [hs,show 3*(4:ℕ)=12 by decide] at z
    exact z.trans (Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun x hx => toll_le (hp x hx) _ _)))
  push Not at all
  obtain ⟨x,hx,xl⟩ := all
  have x2 : x ≠ 2 := by omega
  have tx : m*denom x (e x) t ≤ toll x (e x) t := by
    have dx : t ≤ x^(e x) := xl.trans (Nat.le_self_pow (he x hx).ne' x)
    rw [denom,if_pos xl,toll,if_neg x2,if_neg (not_lt.mpr dx),mul_one,mul_comm m]
    exact Nat.mul_le_mul_left _ (bound x hx x2)
  have old := ordinary hp he eq g
  rw [hs,show 3*(4:ℕ)=12 by decide,← mul_prod_erase _ _ hx] at old
  rw [← mul_prod_erase _ _ hx]
  have z := Nat.mul_le_mul tx (prod_le_prod (s:=s.erase x)
    (f:=fun i => denom i (e i) t) (g:=fun i => toll i (e i) t) (fun _ _ => Nat.zero_le _)
    (fun i hi => toll_le (hp i (mem_of_mem_erase hi)) _ _))
  linarith only [z,Nat.mul_le_mul_left m old]

lemma strong_prefix {s : Finset ℕ} {e : ℕ → ℕ} (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (hm : ∀ i ∈ s, e 2+1 ≤ (e i+1)*(i-1))
    (bound : ∀ x ∈ s, x≠2 → e 2+1 ≤ x^2) :
    let W := 12*(∏ x ∈ s.erase 2, (e x+1))*(∏ x ∈ s, if x=2 then 1 else x^2)
    let v := fun x : ℕ => x^(e x)
    ∀ t : ℕ, (∃ i ∈ s, t ≤ v i) → t ≤ W * ∏ x ∈ s.filter (fun x => v x<t), v x := by
  intro W v t top
  by_cases h : 2 < t
  · have z := toll_gain hs two pr he eq hm bound h top
    unfold toll at z
    rw [prod_mul_distrib,prod_mul_distrib,← mul_prod_erase s (fun x => e x+1) two] at z
    unfold W v
    rw [prod_filter]
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (e 2))
    linarith only [z]
  have a : 0 < (∏ x ∈ s.erase 2, (e x+1)) := prod_pos fun _ _ => Nat.succ_pos _
  have b : 0 < (∏ x ∈ s, if x=2 then 1 else x^2) := by
    apply prod_pos
    intro x hx
    have := (pr x hx).pos
    split <;> positivity
  have c : 0 < ∏ x ∈ s.filter (fun x => v x<t), v x :=
    prod_pos fun x hx => pow_pos (pr x (mem_filter.mp hx).1).pos _
  exact (show t ≤ 12 by omega).trans
    (((Nat.le_mul_of_pos_right _ a).trans (Nat.le_mul_of_pos_right _ b)).trans
      (Nat.le_mul_of_pos_right _ c))

def thinSize (j i f : ℕ) := 12*((j+1)*(i+1)*(f+1))

def thinPowers (k b j p i q f : ℕ) : Prop :=
  let M := b^j*p^i*q^f
  let W := thinSize j i f * (b*p*q)^2
  2^k*M ≤ W^15 ∧ M ≤ (W*2^k)^7 ∧ M ≤ W^14 ∧
  ∀ r : ℕ, r ≤ j → r ≤ i → r ≤ f → b^r ≤ W^2 ∧ b^r ≤ W*2^k

lemma thin_powers {s : Finset ℕ} {e : ℕ → ℕ} {b p q : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (b3 : 3 ≤ b) (bp : b < p) (pq : p < q)
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ s, z x) = z 2*z b*z p*z q)
    (kb : e 2 < 2*b) (bj : 2 ≤ e b) (pi : 2 ≤ e p) (qf : 2 ≤ e q) :
    thinPowers (e 2) b (e b) p (e p) q (e q) := by
  let M := b^(e b)*p^(e p)*q^(e q)
  let W := thinSize (e b) (e p) (e q) * (b*p*q)^2
  let v (x : ℕ) := x^(e x)
  have wp : 0 < W := by
    have b0 : 0 < b := by omega
    have p0 : 0 < p := by omega
    have q0 : 0 < q := by omega
    unfold W thinSize; positivity
  have pm : (∏ x ∈ s.erase 2, v x)=M := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (e 2))
    have z := sel v
    rw [← mul_prod_erase s _ two] at z
    unfold v at *
    unfold M
    simpa only [mul_assoc] using z
  have h (x : ℕ) (u : x ∈ s) (ne : x≠2) : b ≤ x ∧ 2 ≤ e x := by
    rcases odd_sel sel u ne with rfl|rfl|rfl <;> omega
  have hm (x : ℕ) (u : x ∈ s) : e 2+1 ≤ (e x+1)*(x-1) := by
    by_cases ne : x=2
    · subst x; simp
    obtain ⟨hl,hh⟩ := h x u ne
    have t := Nat.mul_le_mul_right (x-1) (show 3 ≤ e x+1 by omega)
    omega
  have hx (x : ℕ) (u : x ∈ s) (ne : x≠2) : e 2+1 ≤ x^2 := by
    have l := (h x u ne).1
    have t := Nat.mul_le_mul_left x (show 2 ≤ x by omega)
    rw [pow_two]; omega
  have rev : (∏ x ∈ s.erase 2, (e x+1))=(e b+1)*(e p+1)*(e q+1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (e 2))
    have z := sel (fun x => e x+1)
    rw [← mul_prod_erase s _ two] at z
    simpa only [mul_assoc] using z
  have z : ∀ t : ℕ, (∃ i ∈ s, t ≤ v i) → t ≤ W * ∏ x ∈ s.filter (fun x => v x<t), v x := by
    have d := strong_prefix hs two pr he eq hm hx
    dsimp only at d
    rw [rev,sel] at d
    simpa only [W,v,thinSize,if_pos,if_false,show b≠2 by omega,show p≠2 by omega,
      show q≠2 by omega,one_mul,mul_pow] using d
  have u := sorted_odd hs two wp (fun x hx => pow_pos (pr x hx).pos (e x)) z
  dsimp only at u
  rw [pm] at u
  refine ⟨u.1,u.2.1,u.2.2.1,?_⟩
  intro r j i f
  apply u.2.2.2
  intro x hx
  have c := mem_erase.mp hx
  have hit := odd_sel sel c.2 c.1
  have low : b ≤ x := by omega
  have pow : r ≤ e x := by rcases hit with rfl|rfl|rfl <;> assumption
  exact (Nat.pow_le_pow_left low r).trans (Nat.pow_le_pow_right (by omega) pow)

lemma exponent_discount {x r e : ℕ} (xl : 3 ≤ x) (le : r ≤ e)
    (test : (r+2)^r ≤ 3*(r+1)^r) :
    (e+1)^r*x^r ≤ (r+1)^r*x^e := by
  induction e, le using Nat.le_induction with
  | base => exact le_rfl
  | succ e h ih =>
    have step : (r+1)*(e+2) ≤ (r+2)*(e+1) := by linarith only [h]
    have w := Nat.pow_le_pow_left step r
    rw [mul_pow,mul_pow] at w
    have d : (e+2)^r ≤ (e+1)^r*x := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.succ_pos r) r)
      linarith only [w,Nat.mul_le_mul_right ((e+1)^r) test,
        Nat.mul_le_mul_left ((r+1)^r*(e+1)^r) xl]
    rw [pow_succ x e,show e+1+1=e+2 by omega]
    linarith only [Nat.mul_le_mul_right (x^r) d,Nat.mul_le_mul_right x ih]

lemma triple_discount {b j p i q f r : ℕ} (bl : 3 ≤ b) (bp : b < p) (pq : p < q)
    (hj : r ≤ j) (hi : r ≤ i) (hf : r ≤ f) (test : (r+2)^r ≤ 3*(r+1)^r) :
    (thinSize j i f*(b*p*q)^2)^r ≤ (12*(r+1)^3)^r*(b^j*p^i*q^f)^2 := by
  have t := Nat.mul_le_mul (Nat.mul_le_mul
    (exponent_discount bl hj test) (exponent_discount (bl.trans bp.le) hi test))
    (exponent_discount (bl.trans (bp.trans pq).le) hf test)
  have w : (b*p*q)^r ≤ b^j*p^i*q^f := by
    rw [mul_pow,mul_pow]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hj)
      (Nat.pow_le_pow_right (by omega) hi)) (Nat.pow_le_pow_right (by omega) hf)
  have d : (thinSize j i f)^r*(b*p*q)^r ≤ (12*(r+1)^3)^r*(b^j*p^i*q^f) := by
    unfold thinSize
    rw [mul_pow,mul_pow,mul_pow,mul_pow,mul_pow,mul_pow 12,← pow_mul, mul_comm 3 r,pow_mul]
    linarith only [Nat.mul_le_mul_left (12^r) t]
  rw [mul_pow,← pow_mul,mul_comm 2 r,pow_mul]
  linarith only [Nat.mul_le_mul d w]

lemma discount_cancel {W A M r d m : ℕ}
    (pw : 0 < W) (bound : W^r ≤ A^r*M^2)
    (cost : M ≤ W^d) (split : m+2*d=r) : W^m ≤ A^r := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pw (2*d))
  rw [← pow_add,split,mul_comm 2 d,pow_mul]
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cost 2))

lemma discount_limit {k b j p i q f r m u : ℕ} (d : OrderedFour k b j p i q f)
    (t : thinPowers k b j p i q f) (hj : r ≤ j) (hi : r ≤ i) (hf : r ≤ f)
    (rp : 0 < r) (test : (r+2)^r ≤ 3*(r+1)^r)
    (sm : m+28=r) (su : u+14=r) :
    b^m ≤ (12*(r+1)^3)^2 ∧ b^u ≤ 12*(r+1)^3*2^k := by
  let W := thinSize j i f*(b*p*q)^2
  let M := b^j*p^i*q^f
  let A := 12*(r+1)^3
  have wp : 0 < W := by
    have x := d.pb.pos
    have y := d.pp.pos
    have z := d.qp.pos
    unfold W thinSize; positivity
  obtain ⟨_,x,y,h⟩ := t
  obtain ⟨l,w⟩ := h r hj hi hf
  have b1 : W^r ≤ A^r*M^2 := triple_discount d.b3 d.bp d.pq hj hi hf test
  have b2 : (W*2^k)^r ≤ (A*2^k)^r*M^2 := by
    rw [mul_pow W (2^k),mul_pow A (2^k),mul_right_comm (A^r)]
    exact Nat.mul_le_mul_right _ b1
  have c := discount_cancel wp b1 y sm
  have z := discount_cancel (Nat.mul_pos wp (Nat.two_pow_pos k)) b2 x su
  refine ⟨cross_power rp l c,?_⟩
  simpa only [pow_one] using cross_power rp (show b^r ≤ (W*2^k)^1 by rw [pow_one];exact w) z

lemma no_34 {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (t : thinPowers k b j p i q f) (j0 : 34 ≤ j) (i0 : 34 ≤ i) (f0 : 34 ≤ f) :
    False := by
  obtain ⟨base,z⟩ := discount_limit (m:=6) (u:=20) a t j0 i0 f0
    (by decide) (by decide +kernel) (by decide) (by decide)
  have hi : b < 81 := by
    by_contra! h
    exact (not_le_of_gt (by decide : (12*(34+1)^3)^2 < (81:ℕ)^6))
      ((Nat.pow_le_pow_left h 6).trans base)
  have l := (Nat.mul_le_mul_left (k+1-b) j0).trans (length_rule a)
  have r := (Nat.le_div_iff_mul_le (by decide : 0 < 34)).mpr l
  have b3 := a.b3
  have pass : intervalTest 3 78 (fun x => decide (12*(34+1)^3*2^(x-1+(x+1)/34)<x^20))=true :=
    by decide +kernel
  have hit := of_decide_eq_true (interval_ok pass b3 (by omega))
  exact hit.not_ge (z.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem min_thirty_three {n : ℕ} (hn : 0 < n) (two : 2 ∣ n)
    (hs : n.primeFactors.card=4) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    ∃ r ∈ n.primeFactors.erase 2, n.factorization r ≤ 33 := by
  obtain ⟨v,pr,he,h⟩ := dyadic_inputs hn two ha
  obtain ⟨b,hb,p,hp,q,hq,b3,bp,pq,r⟩ := ordered_four hs v pr
  have a := data_source hs v pr he h hb hp hq b3 bp pq r
  by_contra! big
  have j := big b (mem_erase.mpr ⟨by omega,hb⟩)
  have i := big p (mem_erase.mpr ⟨by omega,hp⟩)
  have f := big q (mem_erase.mpr ⟨by omega,hq⟩)
  have t := thin_powers hs v pr he h b3 bp pq r (lower_power a.a)
    (by omega) (by omega) (by omega)
  exact no_34 a.a t j i f

end EvenFour245212

/- At least one of the three odd exponents is at most 31. -/

namespace EvenFour245212
open Finset

def roundPower (B v : ℕ) := (v-1)/B+1

lemma round_le {B v u : ℕ} (bp : 0 < B) (vp : 0 < v) :
    roundPower B v ≤ u ↔ v ≤ B*u := by
  unfold roundPower
  have t : (v-1)/B < u ↔ v-1 < u*B := Nat.div_lt_iff_lt_mul bp
  rw [mul_comm B u]
  omega

def afterPrice (B x h t : ℕ) :=
  if x=2 then (h+1)*2^h else
    ((h+1)*x^2)*(if x^h<t then roundPower B (x^h) else 1)

lemma price_le {B x h : ℕ} (bp : 0 < B) (hx : 2 ≤ x) (eh : 0 < h)
    (lo : x≠2 → B ≤ x^2) (t : ℕ) :
    denom x h t ≤ afterPrice B x h t := by
  by_cases sp : x=2
  · subst x
    have d := toll_le hx h t
    rw [afterPrice,if_pos rfl]
    rw [toll,if_pos rfl,mul_one] at d
    refine d.trans (Nat.mul_le_mul_left _ ?_)
    split
    · exact le_rfl
    exact Nat.one_le_pow _ _ (by decide)
  rw [afterPrice,if_neg sp]
  by_cases high : x^h<t
  · have z := (round_le bp (pow_pos (show 0 < x by omega) h)).mp le_rfl
    have u := z.trans (Nat.mul_le_mul_right _ (lo sp))
    have xl : x<t := (Nat.le_self_pow eh.ne' _).trans_lt high
    rw [denom,if_neg xl.not_ge,if_neg high.not_ge,if_pos high,scale,mul_assoc]
    exact Nat.mul_le_mul_left _ u
  have d := toll_le hx h t
  simpa only [toll,if_neg sp,if_neg high] using d

lemma after_gain {s : Finset ℕ} {e : ℕ → ℕ} {t m B : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (bp : 0 < B) (mb : m ≤ B) (lo : ∀ x ∈ s, x≠2 → B ≤ x^2)
    (hm : ∀ i ∈ s, i≠2 → m ≤ (e i+1)*(i-1))
    (big : 2^(e 2) < t) (top : ∃ i ∈ s, t ≤ i^(e i)) :
    m*t ≤ 12*(∏ x ∈ s, afterPrice B x (e x) t) := by
  have hp (i : ℕ) (u : i ∈ s) := (pr i u).two_le
  have gain (i : ℕ) (u : i ∈ s) := price_le bp (hp i u) (he i u) (lo i u) t
  have g : ¬ saturated s e t := four_ordinary hs two pr he eq top
  by_cases all : ∀ i ∈ s, i < t
  · have z := after_ordinary (m:=m) hp he eq g all (by
      intro i u h
      exact hm i u fun r => big.not_ge (r ▸ h))
    rw [hs,show 3*(4:ℕ)=12 by decide] at z
    exact z.trans (Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _) gain))
  push Not at all
  obtain ⟨x,hx,xl⟩ := all
  have le : 2 ≤ 2^(e 2) := Nat.le_self_pow (he _ two).ne' _
  have x2 : x ≠ 2 := by omega
  have tx : m*denom x (e x) t ≤ afterPrice B x (e x) t := by
    have dx : t ≤ x^(e x) := xl.trans (Nat.le_self_pow (he x hx).ne' x)
    rw [denom,if_pos xl,afterPrice,if_neg x2,if_neg (not_lt.mpr dx),mul_one,mul_comm m]
    exact Nat.mul_le_mul_left _ (mb.trans (lo x hx x2))
  have old := ordinary hp he eq g
  rw [hs,show 3*(4:ℕ)=12 by decide,← mul_prod_erase _ _ hx] at old
  rw [← mul_prod_erase _ _ hx]
  have z := Nat.mul_le_mul tx (prod_le_prod (s:=s.erase x)
    (f:=fun i => denom i (e i) t) (g:=fun i => afterPrice B i (e i) t)
    (fun _ _ => Nat.zero_le _) (fun i hi => gain i (mem_of_mem_erase hi)))
  linarith only [z,Nat.mul_le_mul_left m old]

def afterBound (s : Finset ℕ) (e : ℕ → ℕ) :=
  12*((e 2+1)*2^(e 2))*(∏ x ∈ s.erase 2, ((e x+1)*x^2))

lemma after_rounded {s : Finset ℕ} {e : ℕ → ℕ} {m B R : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (mp : 0 < m) (mb : m ≤ B) (lo : ∀ x ∈ s, x≠2 → B ≤ x^2)
    (hm : ∀ i ∈ s, i≠2 → m ≤ (e i+1)*(i-1))
    (dv : afterBound s e=m*(B*R)) (rl : 2^(e 2) ≤ B*R) :
    (∏ x ∈ s.erase 2, x^(e x)) ≤ B^3*R^7 ∧
    ∀ u : ℕ, (∀ x ∈ s.erase 2, u ≤ x^(e x)) → u ≤ B*R := by
  let v (x : ℕ) := roundPower B (x^(e x))
  have bp := mp.trans_le mb
  have vp (x : ℕ) : 0 < v x := Nat.succ_pos _
  have rp : 0 < R := Nat.pos_of_mul_pos_left ((Nat.two_pow_pos _).trans_le rl)
  have size : (s.erase 2).card=3 := by rw [card_erase_of_mem two,hs]
  have z (t : ℕ) (top : ∃ i ∈ s, t ≤ i^(e i)) :
      t ≤ B*R * ∏ x ∈ (s.erase 2).filter (fun x => x^(e x)<t), v x := by
    by_cases small : t ≤ 2^(e 2)
    · exact (small.trans rl).trans (Nat.le_mul_of_pos_right _ (prod_pos fun x _ => vp x))
    have step := after_gain hs two pr he eq bp mb lo hm (lt_of_not_ge small) top
    have d : 12*(∏ x ∈ s, afterPrice B x (e x) t) =
        afterBound s e * ∏ x ∈ (s.erase 2).filter (fun x => x^(e x)<t), v x := by
      unfold afterBound
      rw [← mul_prod_erase s _ two,prod_filter,mul_assoc 12,mul_assoc,mul_assoc ((e 2+1)*2^(e 2)),← prod_mul_distrib]
      simp only [afterPrice]
      apply congrArg (fun y : ℕ => 12*((e 2+1)*2^(e 2)*y))
      exact prod_congr rfl fun x hx => by rw [if_neg (mem_erase.mp hx).1]
    rw [d,dv,mul_assoc m] at step
    exact Nat.le_of_mul_le_mul_left step mp
  constructor
  · have c : (∏ x ∈ s.erase 2, v x) ≤ R^7 := by
      apply sorted_ones rp (fun x _ => vp x) _ (by rw [size]; decide)
      intro x hx
      let t := B*(v x-1)+1
      have xv := pow_pos (pr x (mem_of_mem_erase hx)).pos (e x)
      have t1 : t ≤ x^(e x) := by
        have u := Nat.div_mul_le_self (x^(e x)-1) B
        unfold t v roundPower
        rw [Nat.add_sub_cancel,mul_comm B]
        omega
      have a := z t ⟨x,mem_of_mem_erase hx,t1⟩
      have same : (s.erase 2).filter (fun y => y^(e y)<t) =
          (s.erase 2).filter (fun y => v y<v x) := by
        apply filter_congr
        intro y hy
        have uv : v y ≤ v x-1 ↔ y^(e y) ≤ B*(v x-1) :=
          round_le bp (pow_pos (pr y (mem_of_mem_erase hy)).pos _)
        have := vp x
        unfold t
        omega
      rw [same,mul_assoc B] at a
      have u := Nat.lt_of_mul_lt_mul_left (show B*(v x-1) < B*(R*∏ y ∈ (s.erase 2).filter
        (fun y => v y<v x), v y) from a)
      omega
    have lim : (∏ x ∈ s.erase 2, x^(e x)) ≤ ∏ x ∈ s.erase 2, B*v x :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun x hx =>
        (round_le bp (pow_pos (pr x (mem_of_mem_erase hx)).pos _)).mp le_rfl
    rw [prod_mul_distrib,prod_const,size] at lim
    exact lim.trans (Nat.mul_le_mul_left _ c)
  intro u low
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (s.erase 2).card by omega)
  have h := z u ⟨x,mem_of_mem_erase hx,low x hx⟩
  have z0 : (s.erase 2).filter (fun x => x^(e x)<u) = ∅ :=
    filter_eq_empty_iff.mpr fun y hy => not_lt_of_ge (low y hy)
  rwa [z0,prod_empty,mul_one] at h

def tierRule (k b j p i q f : ℕ) : Prop :=
  let M := b^j*p^i*q^f
  let W := thinSize j i f*(b*p*q)^2
  (2^k ≤ W ∨ b^32 ≤ W) ∧ 24*b^32 ≤ W*2^k ∧ 24^7*b^8*M ≤ (W*2^k)^7

lemma tier_rule {s : Finset ℕ} {e : ℕ → ℕ} {b p q : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (b3 : 96 ≤ b) (bp : b < p) (pq : p < q)
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ s, z x) = z 2*z b*z p*z q)
    (kb : e 2 < 2*b) (bj : 32 ≤ e b) (pi : 32 ≤ e p) (qf : 32 ≤ e q)
    (extra : 32*(e 2+1-b) ≤ b+1) :
    tierRule (e 2) b (e b) p (e p) q (e q) := by
  let M := b^(e b)*p^(e p)*q^(e q)
  let W := thinSize (e b) (e p) (e q) * (b*p*q)^2
  let v (x : ℕ) := x^(e x)
  have pm : (∏ x ∈ s.erase 2, v x)=M := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (e 2))
    have z := sel v
    rw [← mul_prod_erase s _ two] at z
    unfold v at *
    unfold M
    simpa only [mul_assoc] using z
  have h (x : ℕ) (u : x ∈ s) (ne : x≠2) : b ≤ x ∧ 32 ≤ e x := by
    rcases odd_sel sel u ne with rfl|rfl|rfl <;> omega
  have hm (x : ℕ) (u : x ∈ s) : e 2+1 ≤ (e x+1)*(x-1) := by
    by_cases ne : x=2
    · subst x; simp
    obtain ⟨hl,hh⟩ := h x u ne
    have t := Nat.mul_le_mul_right (x-1) (show 3 ≤ e x+1 by omega)
    omega
  have hx (x : ℕ) (u : x ∈ s) (ne : x≠2) : e 2+1 ≤ x^2 := by
    have l := (h x u ne).1
    have t := Nat.mul_le_mul_left x (show 2 ≤ x by omega)
    rw [pow_two]; omega
  have rev : (∏ x ∈ s.erase 2, (e x+1))=(e b+1)*(e p+1)*(e q+1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (e 2))
    have z := sel (fun x => e x+1)
    rw [← mul_prod_erase s _ two] at z
    simpa only [mul_assoc] using z
  have z : ∀ t : ℕ, (∃ i ∈ s, t ≤ v i) → t ≤ W * ∏ x ∈ s.filter (fun x => v x<t), v x := by
    have d := strong_prefix hs two pr he eq hm hx
    dsimp only at d
    rw [rev,sel] at d
    simpa only [W,v,thinSize,if_pos,if_false,show b≠2 by omega,show p≠2 by omega,
      show q≠2 by omega,one_mul,mul_pow] using d
  have heights (x : ℕ) (u : x ∈ s.erase 2) : b^32 ≤ v x := by
    obtain ⟨hl,hh⟩ := h x (mem_of_mem_erase u) (mem_erase.mp u).1
    exact (Nat.pow_le_pow_left hl 32).trans (Nat.pow_le_pow_right (by omega) hh)
  have cut : 2^(e 2) ≤ W ∨ b^32 ≤ W := by
    by_contra! high
    have low (x : ℕ) (u : x ∈ s) : W+1 ≤ v x := by
      by_cases x2 : x=2
      · subst x; exact high.1
      exact high.2.trans_le (heights x (mem_erase.mpr ⟨x2,u⟩))
    have hit := z _ ⟨2,two,low _ two⟩
    have empty : s.filter (fun x => v x<W+1) = ∅ :=
      filter_eq_empty_iff.mpr fun x u => (low x u).not_gt
    rw [empty,prod_empty,mul_one] at hit
    omega
  have sm : 24*(e 2+1) ≤ b^2 := by
    have u := Nat.mul_le_mul_right b b3
    rw [pow_two]
    omega
  have lo (x : ℕ) (u : x ∈ s) (ne : x≠2) : b^2 ≤ x^2 :=
    Nat.pow_le_pow_left (h x u ne).1 2
  have wide (x : ℕ) (u : x ∈ s) (ne : x≠2) : 24*(e 2+1) ≤ (e x+1)*(x-1) := by
    obtain ⟨a,c⟩ := h x u ne
    have t := Nat.mul_le_mul_right (x-1) (show 33 ≤ e x+1 by omega)
    omega
  let R := (e b+1)*(e p+1)*(e q+1)*p^2*q^2*2^(e 2-1)
  have d2 : 2^(e 2)=2*2^(e 2-1) := by
    conv => lhs;rw [← Nat.sub_add_cancel (he _ two),pow_succ']
  have dr : W*2^(e 2)=24*(b^2*R) := by
    unfold W R thinSize
    rw [d2]
    ring
  have dv : afterBound s e=(24*(e 2+1))*(b^2*R) := by
    have u : (∏ x ∈ s.erase 2, x^2)=b^2*p^2*q^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2:ℕ)^2)
      have t := sel (fun x => x^2)
      rw [← mul_prod_erase s _ two] at t
      simpa only [mul_assoc] using t
    unfold afterBound
    rw [prod_mul_distrib,rev,u]
    refine Eq.trans ?_ (show (e 2+1)*(W*2^(e 2))=24*(e 2+1)*(b^2*R) by rw [dr];ring)
    unfold W thinSize
    ring
  have rl : 2^(e 2) ≤ b^2*R := by
    have v0 : 0 < (e b+1)*(e p+1)*(e q+1)*p^2*q^2 := by
      have : 0 < p := by omega
      have : 0 < q := by omega
      positivity
    unfold R
    rw [d2,← mul_assoc]
    exact Nat.mul_le_mul_right _ ((show 2 ≤ b^2 by omega).trans (Nat.le_mul_of_pos_right _ v0))
  obtain ⟨u,h1⟩ := after_rounded hs two pr he eq (by positivity) sm lo wide dv rl
  change (∏ x ∈ s.erase 2, v x) ≤ (b^2)^3*R^7 at u
  rw [pm] at u
  refine ⟨cut,?_,?_⟩
  · rw [dr]
    exact Nat.mul_le_mul_left _ (h1 _ heights)
  rw [dr]
  exact (Nat.mul_le_mul_left (24^7*b^8) u).trans_eq (by ring)

lemma tier_cancel {C W D b A M : ℕ} (hw : 0 < W)
    (hd : D ≤ W) (u : C * b^32 ≤ W * D) (v : C^7 * b^8 * M ≤ (W * D)^7)
    (y : W^32 ≤ A^32 * M^2) : C^16 * b^80 ≤ A^32 := by
  have t : W*D ≤ W^2 := by rw [pow_two];exact Nat.mul_le_mul_left _ hd
  have a : (C*b^32)^2 ≤ W^4 := (Nat.pow_le_pow_left (u.trans t) 2).trans_eq (by ring)
  have d : (C^7*b^8)^2*M^2 ≤ W^28 := by
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left (v.trans (Nat.pow_le_pow_left t 7)) 2).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hw 28)
  calc
    _ = (C^7*b^8)^2*((C*b^32)^2*W^28) := by ring
    _ ≤ (C^7*b^8)^2*(W^4*W^28) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a)
    _ = (C^7*b^8)^2*W^32 := by ring
    _ ≤ (C^7*b^8)^2*(A^32*M^2) := Nat.mul_le_mul_left _ y
    _ = A^32 * ((C^7*b^8)^2*M^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ d

lemma cut_32 {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (t : thinPowers k b j p i q f) (j0 : 32 ≤ j) (i0 : 32 ≤ i) (f0 : 32 ≤ f) :
    99 ≤ b := by
  obtain ⟨_,z⟩ := discount_limit (m:=4) (u:=18) a t j0 i0 f0
    (by decide) (by decide +kernel) (by decide) (by decide)
  by_contra! h
  have l := (Nat.mul_le_mul_left (k+1-b) j0).trans (length_rule a)
  have r := (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr l
  have b3 := a.b3
  have pass : intervalTest 3 96 (fun x => decide (12*(32+1)^3*2^(x-1+(x+1)/32)<x^18))=true :=
    by decide +kernel
  have hit := of_decide_eq_true (interval_ok pass b3 (by omega))
  exact hit.not_ge (z.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))

lemma no_32 {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (t : thinPowers k b j p i q f) (j0 : 32 ≤ j) (i0 : 32 ≤ i) (f0 : 32 ≤ f)
    (l : 99 ≤ b) (tier : tierRule k b j p i q f) : False := by
  let W := thinSize j i f*(b*p*q)^2
  have wp : 0 < W := by
    have x := a.pb.pos
    have y := a.pp.pos
    have z := a.qp.pos
    unfold W thinSize; positivity
  have g := triple_discount a.b3 a.bp a.pq j0 i0 f0 (by decide +kernel)
  obtain ⟨cut,u,v⟩ := tier
  rcases cut with h|h
  · have d := tier_cancel wp h u v g
    exact (not_le_of_gt (by decide +kernel : (12*(32+1)^3)^32 < 24^16*(99:ℕ)^80))
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 80)).trans d)
  · have h1 : b^32 ≤ W^1 := by rw [pow_one];exact h
    have d := cross_power (by decide : 0 < 32) h1
      (discount_cancel wp g t.2.2.1 (by decide : 4+2*14=32))
    exact (not_le_of_gt (by decide : (12*(32+1)^3)^1 < (99:ℕ)^4))
      ((Nat.pow_le_pow_left l 4).trans d)

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem min_thirty_one {n : ℕ} (hn : 0 < n) (two : 2 ∣ n)
    (hs : n.primeFactors.card=4) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    ∃ r ∈ n.primeFactors.erase 2, n.factorization r ≤ 31 := by
  obtain ⟨v,pr,he,h⟩ := dyadic_inputs hn two ha
  obtain ⟨b,hb,p,hp,q,hq,b3,bp,pq,r⟩ := ordered_four hs v pr
  have a := data_source hs v pr he h hb hp hq b3 bp pq r
  by_contra! big
  have j := big b (mem_erase.mpr ⟨by omega,hb⟩)
  have i := big p (mem_erase.mpr ⟨by omega,hp⟩)
  have f := big q (mem_erase.mpr ⟨by omega,hq⟩)
  have t := thin_powers hs v pr he h b3 bp pq r (lower_power a.a)
    (by omega) (by omega) (by omega)
  have l := cut_32 a.a t j i f
  have le := (Nat.mul_le_mul_left (n.factorization 2+1-b) j).trans (length_rule a.a)
  have le' : 32*(n.factorization 2+1-b) ≤ b+1 := by rw [mul_comm];exact le
  exact no_32 a.a t j i f l (tier_rule hs v pr he h (by omega) bp pq r
    (lower_power a.a) j i f le')

end EvenFour245212

/- At least one of the three odd exponents is at most 30. -/

namespace EvenFour245212
open Finset

lemma error_halve {u v c g : ℕ} (a : g*(8^4*u) ≤ g*(8^4*v)+c) :
    2048*g*u ≤ 2048*g*v+c := by
  linarith only [a,Nat.zero_le c]

lemma product_scaled (s : Finset ℕ) (a b p x y d : ℕ → ℕ) (g : ℕ)
    (hs : s.card = 4) (hp : ∀ i ∈ s, 0 < p i)
    (h : ∀ i ∈ s, close (a i*d i) (x i*p i) (a i*d i) (2048*g) ∧
      close (8*(b i*d i)) (8*(y i*p i)) (p i*d i) g)
    (he : (∏ i ∈ s, a i)+(∏ i ∈ s, b i) = 2*(∏ i ∈ s, p i))
    (hne : (∏ i ∈ s, x i)+(∏ i ∈ s, y i) ≠ 2*(∏ i ∈ s, d i)) :
    2048*g ≤ 3*s.card*(∏ i ∈ s, d i) := by
  have ea := two_errors s (fun i => a i*d i) (fun i => x i*p i) (fun i => a i*d i)
    (2048*g) fun i hi => (h i hi).1
  have eb := two_errors s (fun i => 8*(b i*d i)) (fun i => 8*(y i*p i)) (fun i => p i*d i)
    g fun i hi => (h i hi).2
  simp only [prod_mul_distrib] at ea eb
  rw [prod_const,hs] at eb
  rw [hs] at ea ⊢
  exact discrete_gap (prod_pos hp) he hne ea.1 ea.2 (error_halve eb.1) (error_halve eb.2)

lemma weighted_geom {p e : ℕ} (hp : 2 ≤ p) (e0 : 15 ≤ e) :
    8*geom p (e+1) ≤ scale p e := by
  have u := (telescoping hp e).1
  have v := Nat.mul_le_mul_right (p^e) (show p ≤ 2*(p-1) by omega)
  have w : geom p (e+1) ≤ 2*p^e := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    linarith only [u,v]
  unfold scale
  linarith only [w,Nat.mul_le_mul_right (p^e) e0]

lemma approx_scaled {p e t m : ℕ} (hp : 2 ≤ p) (he : 15 ≤ e) (ht : t ≤ p^e)
    (u : 2048*m ≤ (e+1)*(p-1)^2) (v : 8*m ≤ (e+1)*(p-1)) :
    close (moment p (e+1)*((e+1)*(p-1)^2)) (p*((e+1)*(p-1)-1)*scale p e)
      (moment p (e+1)*((e+1)*(p-1)^2)) (2048*(m*t)) ∧
    close (8*(geom p (e+1)*((e+1)*(p-1)^2))) (8*(p*(p-1)*scale p e))
      (scale p e*((e+1)*(p-1)^2)) (m*t) := by
  obtain ⟨ca,cb⟩ := closed hp e
  have a := (coarse hp (show 0 < e by omega)).1
  have bound : 8*p ≤ (e+1)*(p-1) := by
    have := Nat.mul_le_mul_right (p-1) (show 16 ≤ e+1 by omega)
    omega
  have bound' : 8*(p*(p-1)) ≤ (e+1)*(p-1)^2 := by
    rw [pow_two,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ bound
  constructor
  · have eq : moment p (e+1)*((e+1)*(p-1)^2) =
        p*((e+1)*(p-1)-1)*scale p e + (e+1) := by
      unfold scale
      linarith only [congrArg (fun z : ℕ => z*(e+1)) ca]
    apply close.direct (by omega) le_rfl
    have h : 2048*(m*t) ≤ moment p (e+1)*(p-1)^2 := by
      refine le_trans ?_ (Nat.mul_le_mul_right _ a.le)
      unfold scale
      linarith only [Nat.mul_le_mul u ht]
    linarith only [Nat.mul_le_mul_right (e+1) h,congrArg (fun z : ℕ => 2048*(m*t)*z) eq]
  · have eq : p*(p-1)*scale p e =
        geom p (e+1)*((e+1)*(p-1)^2) + (p-1)*(e+1) := by
      unfold scale
      linarith only [congrArg (fun z : ℕ => z*(e+1)) cb]
    apply close.flip
    apply close.direct (by omega)
    · linarith only [Nat.mul_le_mul_right (scale p e) bound']
    have r : 8*(m*t) ≤ scale p e*(p-1) := by
      unfold scale
      linarith only [Nat.mul_le_mul v ht]
    linarith only [Nat.mul_le_mul_right ((p-1)*(e+1)) r,congrArg (fun z : ℕ => 8*(m*t)*z) eq]

lemma scaled_after {s : Finset ℕ} {e : ℕ → ℕ} {t m : ℕ}
    (hs : s.card = 4) (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 15 ≤ e i)
    (eq : exactSum s e) (h : ¬ saturated s e t)
    (ht : ∀ i ∈ s, i < t)
    (hm : ∀ i ∈ s, t ≤ i^(e i) → 2048*m ≤ (e i+1)*(i-1)^2 ∧ 8*m ≤ (e i+1)*(i-1)) :
    2048*m*t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t) := by
  rw [mul_assoc]
  refine product_scaled s (fun i => moment i (e i+1)) (fun i => geom i (e i+1))
    (fun i => scale i (e i)) (fun i => numer i (e i) t) (fun i => numerG i (e i) t) _
    (m*t) hs (fun i hi => scale_pos (hp i hi) _) ?_ eq h
  intro i hi
  dsimp only [denom,numer,numerG]
  simp only [if_neg (ht i hi).not_ge]
  by_cases z : t ≤ i^(e i)
  · simpa only [if_pos z] using approx_scaled (hp i hi) (he i hi) z (hm i hi z).1 (hm i hi z).2
  simp only [if_neg z]
  refine ⟨close.self le_rfl, close.self ?_⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (weighted_geom (hp i hi) (he i hi))

lemma scaled_gain {s : Finset ℕ} {e : ℕ → ℕ} {t m B : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (h15 : ∀ i ∈ s, 15 ≤ e i) (eq : exactSum s e)
    (bp : 0 < B) (mb : 2048*m ≤ 2^(e 2)) (lo : ∀ x ∈ s, x≠2 → B ≤ x^2)
    (hm : ∀ i ∈ s, i≠2 → 2048*m ≤ (e i+1)*(i-1)^2 ∧ 8*m ≤ (e i+1)*(i-1))
    (big : 2^(e 2) < t) (top : ∃ i ∈ s, t ≤ i^(e i)) :
    2048*m*t ≤ 12*(∏ x ∈ s, afterPrice B x (e x) t) := by
  have hp (i : ℕ) (u : i ∈ s) := (pr i u).two_le
  have gain (i : ℕ) (u : i ∈ s) := price_le bp (hp i u) (he i u) (lo i u) t
  have g : ¬ saturated s e t := four_ordinary hs two pr he eq top
  by_cases all : ∀ i ∈ s, i < t
  · have z := scaled_after (m:=m) hs hp h15 eq g all (by
      intro i u h
      exact hm i u fun r => big.not_ge (r ▸ h))
    rw [hs,show 3*(4:ℕ)=12 by decide] at z
    exact z.trans (Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _) gain))
  push Not at all
  obtain ⟨x,hx,xl⟩ := all
  have le : 2 ≤ 2^(e 2) := Nat.le_self_pow (he _ two).ne' _
  have x2 : x ≠ 2 := by omega
  have tx : 2048*m*denom x (e x) t ≤ afterPrice B x (e x) t := by
    have dx : t ≤ x^(e x) := xl.trans (Nat.le_self_pow (he x hx).ne' x)
    rw [denom,if_pos xl,afterPrice,if_neg x2,if_neg (not_lt.mpr dx),mul_one,mul_comm (2048*m)]
    exact Nat.mul_le_mul_left _ (mb.trans ((big.le.trans xl).trans (Nat.le_self_pow (by decide) _)))
  have old := ordinary hp he eq g
  rw [hs,show 3*(4:ℕ)=12 by decide,← mul_prod_erase _ _ hx] at old
  rw [← mul_prod_erase _ _ hx]
  have z := Nat.mul_le_mul tx (prod_le_prod (s:=s.erase x)
    (f:=fun i => denom i (e i) t) (g:=fun i => afterPrice B i (e i) t)
    (fun _ _ => Nat.zero_le _) (fun i hi => gain i (mem_of_mem_erase hi)))
  linarith only [z,Nat.mul_le_mul_left (2048*m) old]

lemma scaled_rounded {s : Finset ℕ} {e : ℕ → ℕ} {m B R : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (h15 : ∀ i ∈ s, 15 ≤ e i) (eq : exactSum s e)
    (mp : 0 < m) (bp : 0 < B) (mb : 2048*m ≤ 2^(e 2)) (lo : ∀ x ∈ s, x≠2 → B ≤ x^2)
    (hm : ∀ i ∈ s, i≠2 → 2048*m ≤ (e i+1)*(i-1)^2 ∧ 8*m ≤ (e i+1)*(i-1))
    (dv : afterBound s e=2048*m*(B*R)) (rl : 2^(e 2) ≤ B*R) :
    (∏ x ∈ s.erase 2, x^(e x)) ≤ B^3*R^7 ∧
    ∀ u : ℕ, (∀ x ∈ s.erase 2, u ≤ x^(e x)) → u ≤ B*R := by
  let v (x : ℕ) := roundPower B (x^(e x))
  have z0 : 0 < 2048*m := by positivity
  have vp (x : ℕ) : 0 < v x := Nat.succ_pos _
  have rp : 0 < R := Nat.pos_of_mul_pos_left ((Nat.two_pow_pos _).trans_le rl)
  have size : (s.erase 2).card=3 := by rw [card_erase_of_mem two,hs]
  have z (t : ℕ) (top : ∃ i ∈ s, t ≤ i^(e i)) :
      t ≤ B*R * ∏ x ∈ (s.erase 2).filter (fun x => x^(e x)<t), v x := by
    by_cases small : t ≤ 2^(e 2)
    · exact (small.trans rl).trans (Nat.le_mul_of_pos_right _ (prod_pos fun x _ => vp x))
    have step := scaled_gain hs two pr he h15 eq bp mb lo hm (lt_of_not_ge small) top
    have d : 12*(∏ x ∈ s, afterPrice B x (e x) t) =
        afterBound s e * ∏ x ∈ (s.erase 2).filter (fun x => x^(e x)<t), v x := by
      unfold afterBound
      rw [← mul_prod_erase s _ two,prod_filter,mul_assoc 12,mul_assoc,mul_assoc ((e 2+1)*2^(e 2)),← prod_mul_distrib]
      simp only [afterPrice]
      apply congrArg (fun y : ℕ => 12*((e 2+1)*2^(e 2)*y))
      exact prod_congr rfl fun x hx => by rw [if_neg (mem_erase.mp hx).1]
    rw [d,dv,mul_assoc (2048*m)] at step
    exact Nat.le_of_mul_le_mul_left step z0
  constructor
  · have c : (∏ x ∈ s.erase 2, v x) ≤ R^7 := by
      apply sorted_ones rp (fun x _ => vp x) _ (by rw [size]; decide)
      intro x hx
      let t := B*(v x-1)+1
      have xv := pow_pos (pr x (mem_of_mem_erase hx)).pos (e x)
      have t1 : t ≤ x^(e x) := by
        have u := Nat.div_mul_le_self (x^(e x)-1) B
        unfold t v roundPower
        rw [Nat.add_sub_cancel,mul_comm B]
        omega
      have a := z t ⟨x,mem_of_mem_erase hx,t1⟩
      have same : (s.erase 2).filter (fun y => y^(e y)<t) =
          (s.erase 2).filter (fun y => v y<v x) := by
        apply filter_congr
        intro y hy
        have uv : v y ≤ v x-1 ↔ y^(e y) ≤ B*(v x-1) :=
          round_le bp (pow_pos (pr y (mem_of_mem_erase hy)).pos _)
        have := vp x
        unfold t
        omega
      rw [same,mul_assoc B] at a
      have u := Nat.lt_of_mul_lt_mul_left (show B*(v x-1) < B*(R*∏ y ∈ (s.erase 2).filter
        (fun y => v y<v x), v y) from a)
      omega
    have lim : (∏ x ∈ s.erase 2, x^(e x)) ≤ ∏ x ∈ s.erase 2, B*v x :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun x hx =>
        (round_le bp (pow_pos (pr x (mem_of_mem_erase hx)).pos _)).mp le_rfl
    rw [prod_mul_distrib,prod_const,size] at lim
    exact lim.trans (Nat.mul_le_mul_left _ c)
  intro u low
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (s.erase 2).card by omega)
  have h := z u ⟨x,mem_of_mem_erase hx,low x hx⟩
  have z0 : (s.erase 2).filter (fun x => x^(e x)<u) = ∅ :=
    filter_eq_empty_iff.mpr fun y hy => not_lt_of_ge (low y hy)
  rwa [z0,prod_empty,mul_one] at h

lemma dyad_large {k : ℕ} (u : 16 ≤ k) : 2048*(k+1) ≤ 2^k := by
  induction k, u using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ]
    linarith only [ih,Nat.zero_le k]

lemma weighted_seventh (C b R : ℕ) :
    C^7*b^8*((b^2)^3*R^7)=(C*(b^2*R))^7 := by ring

def scaledRule (k b j p i q f : ℕ) : Prop :=
  let M := b^j*p^i*q^f
  let W := thinSize j i f*(b*p*q)^2
  (2^k ≤ W ∨ b^31 ≤ W) ∧ 2048*b^31 ≤ W*2^k ∧ 2048^7*b^8*M ≤ (W*2^k)^7

lemma scaled_rule {s : Finset ℕ} {e : ℕ → ℕ} {b p q : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (b3 : 92 ≤ b) (bp : b < p) (pq : p < q)
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ s, z x) = z 2*z b*z p*z q)
    (kl : 16 ≤ e 2) (kb : e 2 < 2*b) (bj : 31 ≤ e b) (pi : 31 ≤ e p) (qf : 31 ≤ e q)
    (extra : 31*(e 2+1-b) ≤ b+1) :
    scaledRule (e 2) b (e b) p (e p) q (e q) := by
  let M := b^(e b)*p^(e p)*q^(e q)
  let W := thinSize (e b) (e p) (e q) * (b*p*q)^2
  let v (x : ℕ) := x^(e x)
  have pm : (∏ x ∈ s.erase 2, v x)=M := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (e 2))
    have z := sel v
    rw [← mul_prod_erase s _ two] at z
    unfold v at *
    unfold M
    simpa only [mul_assoc] using z
  have h (x : ℕ) (u : x ∈ s) (ne : x≠2) : b ≤ x ∧ 31 ≤ e x := by
    rcases odd_sel sel u ne with rfl|rfl|rfl <;> omega
  have hm (x : ℕ) (u : x ∈ s) : e 2+1 ≤ (e x+1)*(x-1) := by
    by_cases ne : x=2
    · subst x; simp
    obtain ⟨hl,hh⟩ := h x u ne
    have t := Nat.mul_le_mul_right (x-1) (show 3 ≤ e x+1 by omega)
    omega
  have hx (x : ℕ) (u : x ∈ s) (ne : x≠2) : e 2+1 ≤ x^2 := by
    have l := (h x u ne).1
    have t := Nat.mul_le_mul_left x (show 2 ≤ x by omega)
    rw [pow_two]; omega
  have rev : (∏ x ∈ s.erase 2, (e x+1))=(e b+1)*(e p+1)*(e q+1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (e 2))
    have z := sel (fun x => e x+1)
    rw [← mul_prod_erase s _ two] at z
    simpa only [mul_assoc] using z
  have z : ∀ t : ℕ, (∃ i ∈ s, t ≤ v i) → t ≤ W * ∏ x ∈ s.filter (fun x => v x<t), v x := by
    have d := strong_prefix hs two pr he eq hm hx
    dsimp only at d
    rw [rev,sel] at d
    simpa only [W,v,thinSize,if_pos,if_false,show b≠2 by omega,show p≠2 by omega,
      show q≠2 by omega,one_mul,mul_pow] using d
  have heights (x : ℕ) (u : x ∈ s.erase 2) : b^31 ≤ v x := by
    obtain ⟨hl,hh⟩ := h x (mem_of_mem_erase u) (mem_erase.mp u).1
    exact (Nat.pow_le_pow_left hl 31).trans (Nat.pow_le_pow_right (by omega) hh)
  have cut : 2^(e 2) ≤ W ∨ b^31 ≤ W := by
    by_contra! high
    have low (x : ℕ) (u : x ∈ s) : W+1 ≤ v x := by
      by_cases x2 : x=2
      · subst x; exact high.1
      exact high.2.trans_le (heights x (mem_erase.mpr ⟨x2,u⟩))
    have hit := z _ ⟨2,two,low _ two⟩
    have empty : s.filter (fun x => v x<W+1) = ∅ :=
      filter_eq_empty_iff.mpr fun x u => (low x u).not_gt
    rw [empty,prod_empty,mul_one] at hit
    omega
  have h15 (x : ℕ) (u : x ∈ s) : 15 ≤ e x := by
    by_cases ne : x=2
    · subst x; omega
    exact le_trans (by decide : 15 ≤ 31) (h x u ne).2
  have sm := dyad_large kl
  have lo (x : ℕ) (u : x ∈ s) (ne : x≠2) : b^2 ≤ x^2 :=
    Nat.pow_le_pow_left (h x u ne).1 2
  have wide (x : ℕ) (u : x ∈ s) (ne : x≠2) :
      2048*(e 2+1) ≤ (e x+1)*(x-1)^2 ∧ 8*(e 2+1) ≤ (e x+1)*(x-1) := by
    obtain ⟨a,c⟩ := h x u ne
    have t := Nat.mul_le_mul_right (x-1) (show 32 ≤ e x+1 by omega)
    have z := Nat.mul_le_mul_right (x-1) (show 91 ≤ x-1 by omega)
    have v := Nat.mul_le_mul_right ((x-1)^2) (show 32 ≤ e x+1 by omega)
    rw [pow_two] at v ⊢
    have e1 : e 2+1 ≤ e 2+1-b+b := by omega
    have e2 : b ≤ x-1+1 := by omega
    have e3 : 91 ≤ x-1 := by omega
    constructor
    · linarith only [t,z,v,extra,e1,e2,e3,b3]
    · linarith only [t,extra,e1,e2,e3,b3]
  let R := 12*((e b+1)*(e p+1)*(e q+1))*p^2*q^2*2^(e 2-11)
  have d2 : 2^(e 2)=2048*2^(e 2-11) := by
    calc
      _ = 2^(11+(e 2-11)) := by rw [show 11+(e 2-11)=e 2 by omega]
      _ = _ := by rw [pow_add]; rfl
  have dr : W*2^(e 2)=2048*(b^2*R) := by
    unfold W R thinSize
    rw [d2]
    ring
  have dv : afterBound s e=(2048*(e 2+1))*(b^2*R) := by
    have u : (∏ x ∈ s.erase 2, x^2)=b^2*p^2*q^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2:ℕ)^2)
      have t := sel (fun x => x^2)
      rw [← mul_prod_erase s _ two] at t
      simpa only [mul_assoc] using t
    unfold afterBound
    rw [prod_mul_distrib,rev,u]
    refine Eq.trans ?_ (show (e 2+1)*(W*2^(e 2))=2048*(e 2+1)*(b^2*R) by rw [dr];ring)
    unfold W thinSize
    ring
  have rl : 2^(e 2) ≤ b^2*R := by
    have v0 : 0 < 12*((e b+1)*(e p+1)*(e q+1))*p^2*q^2 := by
      have : 0 < p := by omega
      have : 0 < q := by omega
      positivity
    unfold R
    rw [d2,← mul_assoc]
    have ub := Nat.pow_le_pow_left b3 2
    exact Nat.mul_le_mul_right _ ((show 2048 ≤ b^2 by omega).trans (Nat.le_mul_of_pos_right _ v0))
  obtain ⟨u,h1⟩ := scaled_rounded hs two pr he h15 eq (by positivity) (by positivity) sm lo wide dv rl
  change (∏ x ∈ s.erase 2, v x) ≤ (b^2)^3*R^7 at u
  rw [pm] at u
  refine ⟨cut,?_,?_⟩
  · rw [dr]
    exact Nat.mul_le_mul_left _ (h1 _ heights)
  rw [dr]
  exact (Nat.mul_le_mul_left (2048^7*b^8) u).trans_eq (weighted_seventh 2048 b R)

lemma scaled_cancel {C W D b A M : ℕ} (hw : 0 < W)
    (hd : D ≤ W) (u : C * b^31 ≤ W * D) (v : C^7 * b^8 * M ≤ (W * D)^7)
    (y : W^31 ≤ A^31 * M^2) : C^31 * b^125 ≤ A^62 := by
  have t : W*D ≤ W^2 := by rw [pow_two];exact Nat.mul_le_mul_left _ hd
  have a : (C*b^31)^3 ≤ W^6 := (Nat.pow_le_pow_left (u.trans t) 3).trans_eq (by ring)
  have d : (C^7*b^8)^2*M^2 ≤ W^28 := by
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left (v.trans (Nat.pow_le_pow_left t 7)) 2).trans_eq (by ring)
  have z : (C^7*b^8)^2*W^3 ≤ A^31 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hw 28)
    calc
      _ = (C^7*b^8)^2*W^31 := by ring
      _ ≤ (C^7*b^8)^2*(A^31*M^2) := Nat.mul_le_mul_left _ y
      _ = A^31 * ((C^7*b^8)^2*M^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ d
  calc
    _ = ((C^7*b^8)^2)^2*(C*b^31)^3 := by ring
    _ ≤ ((C^7*b^8)^2)^2*W^6 := Nat.mul_le_mul_left _ a
    _ = ((C^7*b^8)^2*W^3)^2 := by ring
    _ ≤ (A^31)^2 := Nat.pow_le_pow_left z 2
    _ = _ := by ring

lemma cut_31 {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (t : thinPowers k b j p i q f) (j0 : 31 ≤ j) (i0 : 31 ≤ i) (f0 : 31 ≤ f) :
    92 ≤ b ∧ 16 ≤ k := by
  obtain ⟨_,z⟩ := discount_limit (m:=3) (u:=17) a t j0 i0 f0
    (by decide) (by decide +kernel) (by decide) (by decide)
  have bl : 92 ≤ b := by
    by_contra! h
    have l := (Nat.mul_le_mul_left (k+1-b) j0).trans (length_rule a)
    have r := (Nat.le_div_iff_mul_le (by decide : 0 < 31)).mpr l
    have b3 := a.b3
    have pass : intervalTest 3 89 (fun x => decide (12*(31+1)^3*2^(x-1+(x+1)/31)<x^17))=true :=
      by decide +kernel
    have hit := of_decide_eq_true (interval_ok pass b3 (by omega))
    exact hit.not_ge (z.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
  refine ⟨bl,?_⟩
  by_contra! low
  exact (not_le_of_gt (by decide +kernel : 12*(31+1)^3*2^15 < (92:ℕ)^17))
    ((Nat.pow_le_pow_left bl 17).trans (z.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega)))))

lemma no_31 {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (t : thinPowers k b j p i q f) (j0 : 31 ≤ j) (i0 : 31 ≤ i) (f0 : 31 ≤ f)
    (l : 92 ≤ b) (tier : scaledRule k b j p i q f) : False := by
  let W := thinSize j i f*(b*p*q)^2
  have wp : 0 < W := by
    have x := a.pb.pos
    have y := a.pp.pos
    have z := a.qp.pos
    unfold W thinSize; positivity
  have g := triple_discount a.b3 a.bp a.pq j0 i0 f0 (by decide +kernel)
  obtain ⟨cut,u,v⟩ := tier
  rcases cut with h|h
  · have d := scaled_cancel wp h u v g
    exact (not_le_of_gt (by decide +kernel : (12*(31+1)^3)^62 < 2048^31*(92:ℕ)^125))
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 125)).trans d)
  · have h1 : b^31 ≤ W^1 := by rw [pow_one];exact h
    have d := cross_power (by decide : 0 < 31) h1
      (discount_cancel wp g t.2.2.1 (by decide : 3+2*14=31))
    exact (not_le_of_gt (by decide : (12*(31+1)^3)^1 < (92:ℕ)^3))
      ((Nat.pow_le_pow_left l 3).trans d)

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem min_thirty {n : ℕ} (hn : 0 < n) (two : 2 ∣ n)
    (hs : n.primeFactors.card=4) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    ∃ r ∈ n.primeFactors.erase 2, n.factorization r ≤ 30 := by
  obtain ⟨v,pr,he,h⟩ := dyadic_inputs hn two ha
  obtain ⟨b,hb,p,hp,q,hq,b3,bp,pq,r⟩ := ordered_four hs v pr
  have a := data_source hs v pr he h hb hp hq b3 bp pq r
  by_contra! big
  have j := big b (mem_erase.mpr ⟨by omega,hb⟩)
  have i := big p (mem_erase.mpr ⟨by omega,hp⟩)
  have f := big q (mem_erase.mpr ⟨by omega,hq⟩)
  have t := thin_powers hs v pr he h b3 bp pq r (lower_power a.a)
    (by omega) (by omega) (by omega)
  obtain ⟨l,kl⟩ := cut_31 a.a t j i f
  have le := (Nat.mul_le_mul_left (n.factorization 2+1-b) j).trans (length_rule a.a)
  have le' : 31*(n.factorization 2+1-b) ≤ b+1 := by rw [mul_comm];exact le
  exact no_31 a.a t j i f l (scaled_rule hs v pr he h l bp pq r kl
    (lower_power a.a) j i f le')

end EvenFour245212

/- Two odd prime factors of exponent one. Necessary arithmetic and size constraints. -/

namespace EvenFour245212
open Finset

/- The local identities are adapted from the valuation work of
   @MattGaiser and also used in our two-odd-prime step #402513. -/
-- Credit: @MattGaiser, local valuation lemmas from the companion step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df73b7cde6c2fee80b690c672b847dfd7dc5db4b/proofs/OeisA245212.conjecture.R1.H2.R2.H2.R1.H1.lean#L14-L257 (via LTS Wiki)
lemma val_add_of_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : padicValNat 2 a < padicValNat 2 b) :
    padicValNat 2 (a+b) = padicValNat 2 a := by
  have hv : padicValRat 2 (a:ℚ) < padicValRat 2 (b:ℚ) := by
    simpa using (show (padicValNat 2 a : ℤ) < padicValNat 2 b by exact_mod_cast h)
  have hh := padicValRat.add_eq_of_lt (p:=2)
    (q:=(a:ℚ)) (r:=(b:ℚ)) (by positivity) (by positivity) (by positivity) hv
  simpa only [← Nat.cast_add, padicValRat.of_nat, Nat.cast_inj] using hh

lemma odd_quotient {a : ℕ} (ha : 0 < a) :
    Odd (a / 2 ^ padicValNat 2 a) := by
  have hd : 2 ^ padicValNat 2 a ∣ a :=
    (padicValNat_dvd_iff_le ha.ne').mpr le_rfl
  have hp : 0 < a / 2 ^ padicValNat 2 a :=
    Nat.div_pos (Nat.le_of_dvd ha hd) (by positivity)
  have hv : padicValNat 2 (a / 2 ^ padicValNat 2 a) = 0 := by
    rw [padicValNat.div_pow hd, Nat.sub_self]
  have hn : ¬ 2 ∣ a / 2 ^ padicValNat 2 a := by
    intro hd'
    have hh := one_le_padicValNat_of_dvd hp.ne' hd'
    omega
  exact Nat.not_even_iff_odd.mp (by simpa only [even_iff_two_dvd] using hn)

lemma val_add_of_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : padicValNat 2 a = padicValNat 2 b) :
    padicValNat 2 a < padicValNat 2 (a+b) := by
  let e := padicValNat 2 a
  have hda : 2^e ∣ a := (padicValNat_dvd_iff_le ha.ne').mpr le_rfl
  have hdb : 2^e ∣ b := (padicValNat_dvd_iff_le hb.ne').mpr he.le
  have hao : Odd (a/2^e) := odd_quotient ha
  have hbo : Odd (b/2^e) := by simpa only [e,he] using odd_quotient hb
  have hs : 2 ∣ a/2^e + b/2^e := (hao.add_odd hbo).two_dvd
  have hd : 2^(e+1) ∣ a+b := by
    rw [pow_succ]
    have hh := Nat.mul_dvd_mul_left (2^e) hs
    simpa only [Nat.mul_add, Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hdb] using hh
  have hh := (padicValNat_dvd_iff_le (show a+b≠0 by omega)).mp hd
  change e < padicValNat 2 (a+b)
  omega

def weighted (a t : ℕ) : ℕ := ∑ j ∈ range t, (j+1)*a^j
def geometric (a t : ℕ) : ℕ := ∑ j ∈ range t, a^j

lemma weighted_pos {a t : ℕ} (ht : 0 < t) : 0 < weighted a t := by
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨0,mem_range.mpr ht,by simp⟩

lemma geometric_pos {a t : ℕ} (ht : 0 < t) : 0 < geometric a t := by
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨0,mem_range.mpr ht,by simp⟩

lemma weighted_double (a t : ℕ) :
    weighted a (2*t) + geometric (a^2) t = 2*(a+1)*weighted (a^2) t := by
  induction t with
  | zero => simp [weighted,geometric]
  | succ t ih =>
    have hw (x n : ℕ) : weighted x (n+1) = weighted x n+(n+1)*x^n := by
      simp [weighted,sum_range_succ]
    have hg (x n : ℕ) : geometric x (n+1) = geometric x n+x^n := by
      simp [geometric,sum_range_succ]
    rw [show 2*(t+1)=2*t+1+1 by omega,hw,hw,hg,hw]
    rw [pow_add,pow_one,←pow_mul]
    nlinarith only [ih]

lemma val_odd {a : ℕ} (ha : a%2=1) : padicValNat 2 a = 0 := by
  exact padicValNat.eq_zero_of_not_dvd (by omega)

lemma val_mod_four {a : ℕ} (ha : a%4=2) : padicValNat 2 a = 1 := by
  have hp : a≠0 := by omega
  have hlow : 1 ≤ padicValNat 2 a := one_le_padicValNat_of_dvd hp (by omega)
  have hhigh : ¬ 2 ≤ padicValNat 2 a := by
    intro h
    have hh := (padicValNat_dvd_iff_le hp).mpr h
    norm_num only [pow_succ,pow_one] at hh
    omega
  omega

lemma geometric_mod_two {a : ℕ} (ha : a%2=1) (t : ℕ) :
    geometric a t % 2 = t%2 := by
  induction t with
  | zero => simp [geometric]
  | succ t ih =>
    simp only [geometric,sum_range_succ] at *
    rw [Nat.add_mod,ih,Nat.pow_mod,ha,one_pow]
    omega

lemma geometric_double (a t : ℕ) :
    geometric a (2*t) = (a^t+1)*geometric a t := by
  unfold geometric
  rw [show 2*t=t+t by omega,sum_range_add]
  simp only [pow_add]
  rw [←mul_sum]
  ring

lemma geometric_val {a : ℕ} (ha : a%4=1) {t : ℕ} (ht : 0 < t) :
    padicValNat 2 (geometric a t) = padicValNat 2 t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases he : t%2=1
    · rw [val_odd he]
      exact val_odd (by simpa only [he] using geometric_mod_two (a:=a) (by omega) t)
    · have ht0 : t%2=0 := by omega
      let r := t/2
      have hr : 0 < r := by dsimp [r]; omega
      have heq : t=2*r := by dsimp [r]; omega
      have hrlt : r < t := by omega
      have hm : (a^r+1)%4=2 := by
        rw [Nat.add_mod,Nat.pow_mod,ha,one_pow]
        norm_num
      have hh := ih r hrlt hr
      rw [heq,geometric_double,
        padicValNat.mul (by omega : a^r+1≠0) (geometric_pos hr).ne',
        val_mod_four hm,hh,
        padicValNat.mul (by decide : 2≠0) hr.ne',padicValNat_self]

lemma square_mod_four {a : ℕ} (ha : Odd a) : a^2%4=1 := by
  have ham : a%2=1 := Nat.odd_iff.mp ha
  have h : a%4=1 ∨ a%4=3 := by omega
  rw [Nat.pow_mod]
  rcases h with h|h <;> norm_num [h]

lemma val_left_of_sum_gt {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : padicValNat 2 b < padicValNat 2 (a+b)) :
    padicValNat 2 a = padicValNat 2 b := by
  rcases lt_trichotomy (padicValNat 2 a) (padicValNat 2 b) with hl|he|hg
  · have hh := val_add_of_lt ha hb hl
    omega
  · exact he
  · have hh := val_add_of_lt hb ha hg
    rw [add_comm] at hh
    omega

lemma val_left_of_sum_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : padicValNat 2 (a+b) < padicValNat 2 b) :
    padicValNat 2 a = padicValNat 2 (a+b) := by
  rcases lt_trichotomy (padicValNat 2 a) (padicValNat 2 b) with hl|he|hg
  · exact (val_add_of_lt ha hb hl).symm
  · have hh := val_add_of_eq ha hb he
    omega
  · have hh := val_add_of_lt hb ha hg
    rw [add_comm] at hh
    omega

lemma val_left_of_sum_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : padicValNat 2 (a+b) = padicValNat 2 b) :
    padicValNat 2 b < padicValNat 2 a := by
  rcases lt_trichotomy (padicValNat 2 a) (padicValNat 2 b) with hl|he|hg
  · have hh := val_add_of_lt ha hb hl
    omega
  · have hh := val_add_of_eq ha hb he
    omega
  · exact hg

lemma weighted_double_val {a r : ℕ} (ha : Odd a) (hr : 0 < r)
    (hsmall : padicValNat 2 (weighted (a^2) r)+1 =
      padicValNat 2 r + padicValNat 2 (r+1)) :
    padicValNat 2 (weighted a (2*r)) = padicValNat 2 r := by
  have heven : 2 ∣ a+1 := ha.add_odd (by decide : Odd (1:ℕ)) |>.two_dvd
  have hlow : 1 ≤ padicValNat 2 (a+1) :=
    one_le_padicValNat_of_dvd (by omega) heven
  have hg := geometric_val (square_mod_four ha) hr
  have hright : padicValNat 2 r < padicValNat 2 (2*(a+1)*weighted (a^2) r) := by
    rw [padicValNat.mul (by positivity) (weighted_pos hr).ne',
      padicValNat.mul (by decide : 2≠0) (by omega : a+1≠0),padicValNat_self]
    omega
  have hsum : padicValNat 2 (geometric (a^2) r) <
      padicValNat 2 (weighted a (2*r)+geometric (a^2) r) := by
    rw [hg,weighted_double]
    exact hright
  exact (val_left_of_sum_gt (weighted_pos (by omega)) (geometric_pos hr) hsum).trans hg

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df73b7cde6c2fee80b690c672b847dfd7dc5db4b/proofs/OeisA245212.conjecture.R1.H2.R2.H2.R1.H1.lean#L185-L223 (via LTS Wiki)
theorem weighted_val (a t : ℕ) (ha : Odd a) (ht : 0 < t) :
    padicValNat 2 (weighted a t)+1 = padicValNat 2 t+padicValNat 2 (t+1) := by
  induction t using Nat.strong_induction_on generalizing a with
  | h t ih =>
    by_cases hone : t=1
    · subst t
      norm_num [weighted,padicValNat_self]
    rcases Nat.mod_two_eq_zero_or_one t with he|ho
    · let r := t/2
      have hr : 0 < r := by dsimp [r]; omega
      have hrlt : r < t := by dsimp [r]; omega
      have heq : t=2*r := by dsimp [r]; omega
      have hsmall := ih r hrlt (a^2) ha.pow hr
      have hw := weighted_double_val ha hr hsmall
      rw [heq,hw,padicValNat.mul (by decide : 2≠0) hr.ne',padicValNat_self,
        val_odd (a:=2*r+1) (by omega)]
      omega
    · let r := (t+1)/2
      have hr : 0 < r := by dsimp [r]; omega
      have hrlt : r < t := by dsimp [r]; omega
      have heq : t+1=2*r := by dsimp [r]; omega
      have hsmall := ih r hrlt (a^2) ha.pow hr
      have hw := weighted_double_val ha hr hsmall
      have hs : weighted a (2*r) = weighted a t+(t+1)*a^t := by
        rw [←heq]
        simp [weighted,sum_range_succ]
      have hp : 0 < a := ha.pos
      have hvpow : padicValNat 2 (a^t)=0 := by
        rw [padicValNat.pow,val_odd (Nat.odd_iff.mp ha),mul_zero]
      have hvterm : padicValNat 2 ((t+1)*a^t)=1+padicValNat 2 r := by
        rw [padicValNat.mul (by omega : t+1≠0) (pow_ne_zero _ hp.ne'),
          hvpow,add_zero,heq,padicValNat.mul (by decide : 2≠0) hr.ne',padicValNat_self]
      have hvs : padicValNat 2 (weighted a t+(t+1)*a^t)=padicValNat 2 r := by
        rw [←hs,hw]
      have hlt : padicValNat 2 (weighted a t+(t+1)*a^t) <
          padicValNat 2 ((t+1)*a^t) := by rw [hvs,hvterm]; omega
      have hwt := (val_left_of_sum_lt (weighted_pos ht) (by positivity) hlt).trans hvs
      rw [hwt,val_odd ho,heq,padicValNat.mul (by decide : 2≠0) hr.ne',padicValNat_self]
      omega

lemma geometric_alternate (a t : ℕ) :
    geometric a (2*t) = (a+1)*geometric (a^2) t := by
  induction t with
  | zero => simp [geometric]
  | succ t ih =>
    have hg (x n : ℕ) : geometric x (n+1)=geometric x n+x^n := by
      simp [geometric,sum_range_succ]
    rw [show 2*(t+1)=2*t+1+1 by omega,hg,hg,hg,ih]
    rw [pow_add,pow_one,←pow_mul]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df73b7cde6c2fee80b690c672b847dfd7dc5db4b/proofs/OeisA245212.conjecture.R1.H2.R2.H2.R1.H1.lean#L236-L257 (via LTS Wiki)
lemma geometric_val_odd_base {a e : ℕ} (ha : Odd a) :
    padicValNat 2 (geometric a (e+1)) = padicValNat 2 (e+1) +
      if Odd e then padicValNat 2 (a+1)-1 else 0 := by
  by_cases he : Odd e
  · let r := (e+1)/2
    have hem : e%2=1 := Nat.odd_iff.mp he
    have hr : 0 < r := by dsimp [r]; omega
    have heq : e+1=2*r := by dsimp [r]; omega
    have hap : 1 ≤ padicValNat 2 (a+1) :=
      one_le_padicValNat_of_dvd (by omega)
        ((ha.add_odd (by decide : Odd (1:ℕ))).two_dvd)
    rw [if_pos he,heq,geometric_alternate,
      padicValNat.mul (by omega : a+1≠0) (geometric_pos hr).ne',
      geometric_val (square_mod_four ha) hr,
      padicValNat.mul (by decide : 2≠0) hr.ne',padicValNat_self]
    omega
  · have hem : (e+1)%2=1 := by
      have := Nat.mod_two_eq_zero_or_one e
      have hn : e%2≠1 := fun h => he (Nat.odd_iff.mpr h)
      omega
    rw [if_neg he,val_odd hem,add_zero]
    exact val_odd (by simpa only [hem] using geometric_mod_two (Nat.odd_iff.mp ha) (e+1))

lemma moment_order {a e : ℕ} (ha : Odd a) :
    padicValNat 2 (moment a (e+1))+1 = padicValNat 2 (e+1)+padicValNat 2 (e+2) := by
  have v := weighted_val a (e+1) ha (Nat.succ_pos _)
  have w : weighted a (e+1) = moment a (e+1) :=
    sum_congr rfl fun j _ => mul_comm _ _
  rw [w] at v
  exact v

def excess (p e : ℕ) := if Odd e then padicValNat 2 (p+1)-1 else 0

lemma linear_law {k b j p i q f : ℕ} (hk : 0 < k)
    (hb : Odd b) (hp : Odd p) (hq : Odd q) (eq : fourTerm k b j p i q f) :
    let U := excess b j + excess p i + excess q f
    let E := padicValNat 2 (j+2)+padicValNat 2 (i+2)+padicValNat 2 (f+2)
    let L := k+1+padicValNat 2 (k+1)
    3+min L U ≤ E ∧ (L≠U → E=3+min L U) ∧ (L=U → 3+U<E) := by
  let T := padicValNat 2 (j+1)+padicValNat 2 (i+1)+padicValNat 2 (f+1)
  let A := moment 2 (k+1)*moment b (j+1)*moment p (i+1)*moment q (f+1)
  let B := geom 2 (k+1)*geom b (j+1)*geom p (i+1)*geom q (f+1)
  intro U E L
  have mp (a e : ℕ) : 0 < moment a (e+1) := by
    have := weighted_pos (a:=a) (Nat.succ_pos e)
    have w : weighted a (e+1) = moment a (e+1) := sum_congr rfl fun _ _ => mul_comm _ _
    exact w ▸ this
  have gp (a e : ℕ) : 0 < geom a (e+1) := geometric_pos (Nat.succ_pos e)
  have br := hb.pos
  have pr := hp.pos
  have qr := hq.pos
  have ma := mp 2 k
  have mb := mp b j
  have mc := mp p i
  have md := mp q f
  have ga := gp 2 k
  have gb := gp b j
  have gc := gp p i
  have gd := gp q f
  have ap : 0 < A := by unfold A; positivity
  have bp : 0 < B := by unfold B; positivity
  have dy := dyad hk
  have g : geom 2 (k+1)%2=1 := by rw [pow_succ'] at dy;omega
  have m : moment 2 (k+1)%2=1 := by omega
  have va : padicValNat 2 A+3=T+E := by
    unfold A T E
    rw [padicValNat.mul (by positivity) md.ne',padicValNat.mul (by positivity) mc.ne',
      padicValNat.mul ma.ne' mb.ne', val_odd m]
    have x := moment_order (e:=j) hb
    have y := moment_order (e:=i) hp
    have z := moment_order (e:=f) hq
    omega
  have vb : padicValNat 2 B=T+U := by
    unfold B T U excess
    rw [padicValNat.mul (by positivity) gd.ne',padicValNat.mul (by positivity) gc.ne',
      padicValNat.mul ga.ne' gb.ne',val_odd g]
    unfold geom
    rw [← show geometric b (j+1) = ∑ n ∈ range (j+1), b^n by rfl,
      ← show geometric p (i+1) = ∑ n ∈ range (i+1), p^n by rfl,
      ← show geometric q (f+1) = ∑ n ∈ range (f+1), q^n by rfl,
      geometric_val_odd_base hb,geometric_val_odd_base hp,geometric_val_odd_base hq]
    omega
  have sc (a e : ℕ) (oa : Odd a) :
      padicValNat 2 (scale a e)=padicValNat 2 (e+1) := by
    have := oa.pos
    rw [scale,padicValNat.mul (by positivity) (by positivity),
      val_odd (Nat.odd_iff.mp (oa.pow : Odd (a^e))),add_zero]
  have sp (a e : ℕ) (ha : 0 < a) : 0 < scale a e := by unfold scale;positivity
  have s1 := sp 2 k (by decide)
  have s2 := sp b j br
  have s3 := sp p i pr
  have s4 := sp q f qr
  have vh : padicValNat 2 (A+B)=T+L := by
    change A+B=2*(scale 2 k*scale b j*scale p i*scale q f) at eq
    unfold L T
    rw [eq,padicValNat.mul (by decide : 2≠0) (by positivity),padicValNat_self,
      padicValNat.mul (by positivity) s4.ne',padicValNat.mul (by positivity) s3.ne',
      padicValNat.mul s1.ne' s2.ne',sc _ _ hb,sc _ _ hp,sc _ _ hq,scale,
      padicValNat.mul (by positivity) (by positivity),padicValNat.prime_pow]
    omega
  rcases lt_trichotomy L U with l|l|l
  · have := val_left_of_sum_lt ap bp (by omega)
    omega
  · have := val_left_of_sum_eq ap bp (by omega)
    omega
  have := val_left_of_sum_gt ap bp (by omega)
  omega

lemma linear_parity {k b j p q : ℕ} (hk : 0 < k)
    (hb : Odd b) (hp : Odd p) (hq : Odd q) (eq : fourTerm k b j p 1 q 1) :
    j%8=6 ∧ (j%16=6 ↔ p%4=1 ∧ q%4=1) ∧
    (j%32=14 ↔ p%4=1 ∧ q%8=3 ∨ q%4=1 ∧ p%8=3) := by
  have h := linear_law hk hb hp hq eq
  dsimp only at h
  have u := val_odd (a:=1+2) (by decide)
  rw [u,add_zero,add_zero] at h
  have dv (a r : ℕ) (nz : a ≠ 0) : 2^r ∣ a ↔ r ≤ padicValNat 2 a :=
    padicValNat_dvd_iff_le nz
  have j3 := dv (j+2) 3 (by omega)
  have j4 := dv (j+2) 4 (by omega)
  have j5 := dv (j+2) 5 (by omega)
  have p1 := dv (p+1) 1 (by omega)
  have p2 := dv (p+1) 2 (by omega)
  have p3 := dv (p+1) 3 (by omega)
  have q1 := dv (q+1) 1 (by omega)
  have q2 := dv (q+1) 2 (by omega)
  have q3 := dv (q+1) 3 (by omega)
  norm_num at j3 j4 j5 p1 p2 p3 q1 q2 q3
  have lj : 3 ≤ padicValNat 2 (j+2) :=
    le_trans (Nat.le_add_right _ _) h.1
  have jm : j%8=6 := by omega
  have no : ¬ Odd j := fun y => by have := Nat.odd_iff.mp y;omega
  unfold excess at h
  rw [if_neg no,if_pos (by decide : Odd (1:ℕ)),if_pos (by decide : Odd (1:ℕ)),
    zero_add] at h
  have vp := Nat.odd_iff.mp hp
  have vq := Nat.odd_iff.mp hq
  have w (i : ℕ) (l : i < 2) :
      padicValNat 2 (j+2)=3+i ↔
      (padicValNat 2 (p+1)-1)+(padicValNat 2 (q+1)-1)=i := by omega
  have w0 := w 0 (by decide)
  have w1 := w 1 (by decide)
  exact ⟨jm,by omega,by omega⟩

lemma square_parity {k b j p i q f : ℕ} (hk : 0 < k)
    (hb : Odd b) (hp : Odd p) (hq : Odd q) (eq : fourTerm k b j p i q f)
    (ej : Even j) (ei : Even i) (ef : Even f) : j%4=0 ∧ i%4=0 ∧ f%4=0 := by
  have h := linear_law hk hb hp hq eq
  dsimp only at h
  unfold excess at h
  rw [if_neg (Nat.not_odd_iff_even.mpr ej),if_neg (Nat.not_odd_iff_even.mpr ei),
    if_neg (Nat.not_odd_iff_even.mpr ef)] at h
  have aux (a : ℕ) (e : Even a) : 1 ≤ padicValNat 2 (a+2) ∧
      (padicValNat 2 (a+2) ≤ 1 → a%4=0) := by
    have d : 2^1 ∣ a+2 ↔ 1 ≤ padicValNat 2 (a+2) := padicValNat_dvd_iff_le (by omega)
    have v : 2^2 ∣ a+2 ↔ 2 ≤ padicValNat 2 (a+2) := padicValNat_dvd_iff_le (by omega)
    norm_num at d v
    have := Nat.even_iff.mp e
    omega
  have u := aux j ej
  have v := aux i ei
  have w := aux f ef
  omega

def prefixBase (b W t : ℕ) := if W<t then W else if b<t then b^2 else 1

def pairCuts (A b W p q T : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ A ∨ t ≤ W ∨ t ≤ p ∨ t ≤ q →
    t ≤ T * prefixBase b W t * included A t *
      included p t * included q t

lemma quotient_cut {x t : ℕ} (_hx : 2 ≤ x) :
    denom x 1 t = 2*included x t := by
  simp only [denom,included,scale,pow_one]
  split_ifs <;> (first | rfl | omega)

lemma second_cut {b : ℕ} (hb : 2 ≤ b) (j t : ℕ) :
    denom b j t ≤ (j+1)*prefixBase b (b^j) t := by
  have pos : 0 < b^j := by positivity
  have pos' : 0 < b^2 := by positivity
  have w : (b-1)^2 ≤ b^2 := Nat.pow_le_pow_left (by omega) _
  unfold denom scale prefixBase
  split_ifs <;> (first | exact le_rfl | exact Nat.mul_le_mul_left _ (by omega) |
    exact Nat.le_mul_of_pos_right _ (by omega))

lemma derive_pair_cuts {s : Finset ℕ} {e : ℕ → ℕ} {k b j p q : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (hk : 0 < k) (bb : 2 ≤ b) (pb : 2 ≤ p) (qb : 2 ≤ q)
    (sel : ∀ f : ℕ → ℕ → ℕ, (∏ x ∈ s, f x (e x)) = f 2 k*f b j*f p 1*f q 1) :
    pairCuts (2^k) b (b^j) p q (48*(k+1)*(j+1)) := by
  intro t h
  have top : ∃ i ∈ s, t ≤ i^(e i) := by
    by_contra! no
    let a (i y : ℕ) := if i^y<t then (1:ℕ) else 0
    have u := sel a
    rw [prod_eq_one (fun i hi => if_pos (no i hi))] at u
    unfold a at u
    simp only [pow_one] at u
    rcases h with m|m|m|m <;> simp [not_lt.mpr m] at u
  have v := ordinary (t:=t) (fun i hi => (pr i hi).two_le) he eq
    (four_ordinary hs two pr he eq top)
  rw [hs,sel (fun x y => denom x y t),quotient_cut pb,quotient_cut qb] at v
  refine v.trans ?_
  have step := Nat.mul_le_mul_right (2*included q t)
    (Nat.mul_le_mul_right (2*included p t)
      (Nat.mul_le_mul (first_cut (t:=t) hk) (second_cut bb j t)))
  linarith only [step]

lemma limit_three {x a b c K : ℕ} (hk : 0 < K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : ∀ t ≤ x, t ≤ K*included a t*included b t*included c t) : x ≤ K^8 := by
  let v : Fin 3 → ℕ := ![a,b,c]
  have pos (i : Fin 3) (_ : i ∈ (univ : Finset (Fin 3))) : 0 < v i := by
    fin_cases i <;> simp [v,ha,hb,hc]
  have sum (t : ℕ) :
      (∏ i ∈ univ.filter (fun i => v i<t), v i ^ (1:ℕ)) =
        included a t*included b t*included c t := by
    rw [prod_filter,Fin.prod_univ_three]
    simp [v,included,mul_assoc]
  have lo (t : ℕ) (u : t ≤ x) :
      t ≤ K*(∏ i ∈ univ.filter (fun i => v i<t), v i ^ (1:ℕ)) := by
    rw [sum,← mul_assoc,← mul_assoc]
    exact h t u
  have r := sorted_prefix (u:=x) univ v (fun _ => 1) hk pos
    (fun i _ w => lo _ w.le)
  rw [prod_const,card_univ,Fintype.card_fin] at r
  exact (lo x le_rfl).trans r

lemma limit_two {x a b K : ℕ} (hk : 0 < K) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ t ≤ x, t ≤ K*included a t*included b t) : x ≤ K^4 := by
  let v : Fin 2 → ℕ := ![a,b]
  have pos (i : Fin 2) (_ : i ∈ (univ : Finset (Fin 2))) : 0 < v i := by
    fin_cases i <;> simp [v,ha,hb]
  have sum (t : ℕ) :
      (∏ i ∈ univ.filter (fun i => v i<t), v i ^ (1:ℕ)) =
        included a t*included b t := by
    rw [prod_filter,Fin.prod_univ_two]
    simp [v,included]
  have lo (t : ℕ) (u : t ≤ x) :
      t ≤ K*(∏ i ∈ univ.filter (fun i => v i<t), v i ^ (1:ℕ)) := by
    rw [sum,← mul_assoc]
    exact h t u
  have r := sorted_prefix (u:=x) univ v (fun _ => 1) hk pos
    (fun i _ w => lo _ w.le)
  rw [prod_const,card_univ,Fintype.card_fin] at r
  exact (lo x le_rfl).trans r

lemma base_le {W t b : ℕ} (hb : 0 < b) : prefixBase b W t ≤ b^2 * included W t := by
  have : 0 < b^2 := by positivity
  unfold prefixBase included
  split_ifs <;> (first | exact Nat.le_mul_of_pos_left _ this | simp <;> omega)

lemma upper_cuts {A b W p q T : ℕ} (ha : 0 < A) (hb : 0 < b) (hw : 0 < W)
    (hp : 0 < p) (hq : 0 < q) (ht : 0 < T) (cuts : pairCuts A b W p q T) :
    max A W ≤ (T*b^2)^8 ∧ max A W ≤ (T*p*b^2)^4 := by
  have left (t : ℕ) (l : t ≤ A) : t ≤ T*b^2*included W t*included p t*included q t := by
    have e := cuts t (Or.inl l)
    rw [show included A t=1 from if_neg (not_lt.mpr l),mul_one] at e
    rw [mul_assoc T (b^2)]
    exact e.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (base_le hb))))
  have right (t : ℕ) (l : t ≤ W) : t ≤ T*b^2*included A t*included p t*included q t := by
    have e := cuts t (Or.inr (Or.inl l))
    have step := base_le (W:=W) (t:=t) hb
    rw [show included W t=1 from if_neg (not_lt.mpr l),mul_one] at step
    exact e.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ step))))
  have tighter (t x : ℕ) (l : t ≤ T*b^2*included x t*included p t*included q t) :
      t ≤ T*p*b^2*included x t*included q t := by
    linarith only [l,Nat.mul_le_mul_left (T*b^2*included x t*included q t)
      (included_le (t:=t) hp)]
  exact ⟨max_le (limit_three (by positivity) hw hp hq left)
    (limit_three (by positivity) ha hp hq right),
    max_le (limit_two (by positivity) hw hq (fun t l => tighter t W (left t l)))
    (limit_two (by positivity) ha hq (fun t l => tighter t A (right t l)))⟩

def pairRegion (A b W L : ℕ) : Prop :=
  A ≤ L*W ∧ W ≤ L*b^2*A ∧ min A W ≤ L*b^2

lemma region_of_cuts {A b W p q T : ℕ} (ha : 0 < A) (hb : 0 < b) (hw : b^2 ≤ W)
    (hp : 0 < p) (hq : 0 < q) (cuts : pairCuts A b W p q T) :
    pairRegion A b W (T*p*q) := by
  have bound (t : ℕ) (u : t ≤ A ∨ t ≤ W) :
      t ≤ T*p*q*prefixBase b W t*included A t := by
    have e := cuts t (by tauto)
    linarith only [e,Nat.mul_le_mul_left (T*prefixBase b W t*included A t)
      (Nat.mul_le_mul (included_le (t:=t) hp) (included_le (t:=t) hq))]
  have pos : 0 < b^2 := by positivity
  have cut (t : ℕ) (l : t ≤ W) : t ≤ T*p*q*b^2*included A t := by
    apply (bound t (Or.inr l)).trans
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    unfold prefixBase
    split_ifs <;> omega
  refine ⟨?_,?_,?_⟩
  · have u := bound A (Or.inl le_rfl)
    rw [show included A A=1 from if_neg (lt_irrefl A),mul_one] at u
    apply u.trans
    apply Nat.mul_le_mul_left
    unfold prefixBase
    split_ifs <;> omega
  · exact (cut W le_rfl).trans (Nat.mul_le_mul_left _ (included_le ha))
  · have u := cut (min A W) (min_le_right _ _)
    rw [show included A (min A W)=1 from if_neg (not_lt.mpr (min_le_left _ _)),mul_one] at u
    exact u

lemma region_square {A b W L : ℕ} (hb : 0 < b) (hl : 0 < L)
    (h : pairRegion A b W L) :
    A ≤ (L*b)^2 ∧ W ≤ (L*b^2)^2 := by
  rcases le_total A W with e|e
  · have a := h.2.2
    rw [min_eq_left e] at a
    refine ⟨?_,h.2.1.trans ((Nat.mul_le_mul_left _ a).trans_eq (sq _).symm)⟩
    linarith only [a,Nat.le_mul_of_pos_left (L*b^2) hl]
  have c := h.2.2
  rw [min_eq_right e] at c
  exact ⟨h.1.trans ((Nat.mul_le_mul_left L c).trans_eq (by ring)),c.trans (Nat.le_self_pow
    (by decide : (2:ℕ)≠0) _)⟩

lemma region_mono {A b W L M : ℕ} (h : pairRegion A b W L) (le : L ≤ M) :
    pairRegion A b W M := by
  have w := Nat.mul_le_mul_right (b^2) le
  exact ⟨h.1.trans (Nat.mul_le_mul_right _ le),h.2.1.trans (Nat.mul_le_mul_right _ w),
    h.2.2.trans w⟩

lemma total_cut {A b W p q T : ℕ} (ha : 0 < A) (hb : 0 < b) (hw : b ≤ W)
    (hp : 0 < p) (hq : 0 < q) (ht : 0 < T) (cuts : pairCuts A b W p q T) :
    b ≤ T^8 := by
  apply limit_three ht ha hp hq
  intro t l
  have h := cuts t (Or.inr (Or.inl (l.trans hw)))
  rwa [show prefixBase b W t=1 from by
    rw [prefixBase,if_neg (not_lt.mpr (l.trans hw)),if_neg (not_lt.mpr l)],mul_one] at h

lemma rank_A {A b W p q T : ℕ} (hb : 0 < b) (hw : 0 < W) (bw : b ≤ W)
    (hp : 0 < p) (hq : 0 < q) (ht : 0 < T) (cuts : pairCuts A b W p q T) :
    A ≤ T^24 := by
  let v : Fin 4 → ℕ := ![b,W,p,q]
  let w : Fin 4 → ℕ := ![2,1,1,1]
  have pos (i : Fin 4) (_ : i ∈ (univ : Finset (Fin 4))) : 0 < v i := by
    fin_cases i <;> simp [v,hb,hw,hp,hq]
  have lo (t : ℕ) (u : t ≤ A) :
      t ≤ T*(∏ i ∈ univ.filter (fun i => v i<t), v i ^ w i) := by
    have d := cuts t (Or.inl u)
    rw [show included A t=1 from if_neg (not_lt.mpr u),mul_one] at d
    have r : prefixBase b W t ≤ (if b<t then b^2 else 1)*(if W<t then W else 1) := by
      have z : 0 < b^2 := by positivity
      by_cases a : W<t
      · rw [prefixBase,if_pos a,if_pos (bw.trans_lt a),if_pos a]
        exact Nat.le_mul_of_pos_left _ z
      simp only [prefixBase,if_neg a,mul_one,le_refl]
    apply d.trans
    have step := Nat.mul_le_mul_right (included q t)
      (Nat.mul_le_mul_right (included p t) (Nat.mul_le_mul_left T r))
    rw [prod_filter,Fin.prod_univ_four]
    simp only [show v 0=b by rfl,show v 1=W by rfl,show v 2=p by rfl,
      show v 3=q by rfl,show w 0=2 by rfl,show w 1=1 by rfl,show w 2=1 by rfl,
      show w 3=1 by rfl,pow_one]
    simpa only [included,mul_assoc] using step
  have r := sorted_prefix (u:=A) univ v w ht pos (fun i _ w => lo _ w.le)
  rw [Fin.prod_univ_four] at r
  exact (lo A le_rfl).trans r

lemma power_length {b j C L R : ℕ} (hb : 1 < b) (h : b^j ≤ C*b^L) (hc : C < b^R) :
    j < R+L := by
  have high : b^j < b^(R+L) := by
    rw [pow_add]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right hc (by positivity))
  exact lt_of_not_ge (fun e => (not_le.mpr high) (Nat.pow_le_pow_right (by omega) e))

lemma pair_lengths {k j b p q : ℕ} (hk : k+1 ≤ 21600) (hj : j+1 ≤ 21600)
    (hb : 3 ≤ b) (hpos : 0 < j) (hp : 0 < p) (hq : 0 < q)
    (cuts : pairCuts (2^k) b (b^j) p q (48*(k+1)*(j+1))) :
    k < 840 ∧ j < 192 := by
  let T := 48*(k+1)*(j+1)
  have short : T ≤ 48*21600*21600 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hj
  have tp : 0 < T := by unfold T; positivity
  have pp : 0 < b^j := by positivity
  have a := rank_A (by omega : 0<b) pp (Nat.le_self_pow hpos.ne' b)
    hp hq tp cuts
  have hi := upper_cuts (Nat.two_pow_pos k) (by omega : 0 < b) pp hp hq tp cuts
  have w : b^j ≤ (T*b^2)^8 := (le_max_right _ _).trans hi.1
  rw [mul_pow,← pow_mul] at w
  have y : T^8 < b^176 := (Nat.pow_le_pow_left short _).trans_lt
    (lt_of_lt_of_le (by decide : (48*21600*21600:ℕ)^8 < 3^176) (Nat.pow_le_pow_left hb 176))
  have z : 2^k < 2^840 := a.trans_lt ((Nat.pow_le_pow_left short _).trans_lt (by decide +kernel))
  exact ⟨lt_of_not_ge (fun e => (not_le.mpr z) (Nat.pow_le_pow_right (by decide) e)),
    power_length (by omega : 1 < b) w y⟩

structure TwoLinear (k b j p q : ℕ) : Prop where
  kp : 0 < k
  jp : 0 < j
  b3 : 3 ≤ b
  p3 : 3 ≤ p
  pq : p < q
  pb : Nat.Prime b
  pp : Nat.Prime p
  qp : Nat.Prime q
  eq : fourTerm k b j p 1 q 1
  kpBound : k < 840
  jpBound : j < 192
  jm : j%8=6
  six : j%16=6 ↔ p%4=1 ∧ q%4=1
  fourteen : j%32=14 ↔ p%4=1 ∧ q%8=3 ∨ q%4=1 ∧ p%8=3
  cuts : pairCuts (2^k) b (b^j) p q (48*(k+1)*(j+1))

lemma linear_source {s : Finset ℕ} {e : ℕ → ℕ} {k b j p q : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (hk : 0 < k) (hj : 0 < j) (bb : 3 ≤ b) (pb : 3 ≤ p) (pq : p < q)
    (bp : Nat.Prime b) (pp : Nat.Prime p) (qp : Nat.Prime q)
    (sel : ∀ f : ℕ → ℕ → ℕ, (∏ x ∈ s, f x (e x)) = f 2 k*f b j*f p 1*f q 1) :
    TwoLinear k b j p q := by
  have cuts := derive_pair_cuts hs two pr he eq hk (by omega) (by omega) (by omega) sel
  have cap := four_range hs two pr he eq
  rw [sel (fun x z => x^z),pow_one,pow_one] at cap
  have kp : k+1 ≤ 21600 := by
    have d : 2^k ≤ 2^k*b^j*p*q := by
      exact ((Nat.le_mul_of_pos_right _ (show 0 < b^j by positivity)).trans
        (Nat.le_mul_of_pos_right _ (show 0 < p by omega))).trans (Nat.le_mul_of_pos_right _
        (show 0 < q by omega))
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) d
    omega
  have jp : j+1 ≤ 21600 := by
    have d : 2^j ≤ 2^k*b^j*p*q := by
      apply (Nat.pow_le_pow_left (by omega : 2 ≤ b) j).trans
      exact ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)).trans
        (Nat.le_mul_of_pos_right _ (show 0 < p by omega))).trans (Nat.le_mul_of_pos_right _
        (show 0 < q by omega))
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) d
    omega
  have ex : fourTerm k b j p 1 q 1 := by
    unfold exactSum at eq
    rw [sel (fun x z => moment x (z+1)),sel (fun x z => geom x (z+1)),sel scale] at eq
    exact eq
  obtain ⟨ku,ju⟩ := pair_lengths kp jp bb hj pp.pos qp.pos cuts
  obtain ⟨jm,j6,j14⟩ := linear_parity hk (bp.odd_of_ne_two (by omega))
    (pp.odd_of_ne_two (by omega)) (qp.odd_of_ne_two (by omega)) ex
  exact ⟨hk,hj,bb,pb,pq,bp,pp,qp,ex,ku,ju,jm,j6,j14,cuts⟩

lemma linear_region {k b j p q : ℕ} (a : TwoLinear k b j p q) :
    pairRegion (2^k) b (b^j) (48*(k+1)*(j+1)*p*q) :=
  region_of_cuts (Nat.two_pow_pos k) a.pb.pos
    (Nat.pow_le_pow_right a.pb.pos (show 2 ≤ j by have := a.jm; omega)) a.pp.pos a.qp.pos a.cuts

lemma linear_caps {k b j p q : ℕ} (a : TwoLinear k b j p q) :
    let T := 48*(k+1)*(j+1)
    max (2^k) (b^j) ≤ (T*b^2)^8 ∧ max (2^k) (b^j) ≤ (T*p*b^2)^4 :=
  upper_cuts (Nat.two_pow_pos k) a.pb.pos (pow_pos a.pb.pos j) a.pp.pos a.qp.pos
    (by positivity) a.cuts

lemma linear_values {k b j p q : ℕ} (a : TwoLinear k b j p q) :
    let A := 2^(k+1)
    ((k*A+1)*moment b (j+1))*(1+2*p)*(1+2*q)+
      ((A-1)*geom b (j+1))*(1+p)*(1+q) =
      4*((k+1)*(j+1)*(A*b^j))*p*q := by
  have eq := a.eq
  unfold fourTerm at eq
  have d := dyad a.kp
  have z : moment 2 (k+1)=k*2^(k+1)+1 := by
    have c := d.2.1
    have m := d.1
    unfold scale at m
    rw [pow_succ'] at c ⊢
    linarith only [c,m]
  have mm (p : ℕ) : moment p (1+1)=1+2*p := by
    simp [moment,sum_range_succ,mul_comm]
  have gg (p : ℕ) : geom p (1+1)=1+p := by simp [geom,sum_range_succ]
  rw [mm p,mm q,gg p,gg q,z,show geom 2 (k+1)=2^(k+1)-1 by omega] at eq
  dsimp only
  rw [eq]
  simp only [scale,pow_one]
  rw [pow_succ' 2 k]
  ring

lemma linear_balance {X Y U p q : ℕ} (hx : 0 < X) (_hp : 0 < p) (_hq : 0 < q)
    (eq : X*(1+2*p)*(1+2*q)+Y*(1+p)*(1+q)=4*U*p*q) :
    let D := 4*U-(4*X+Y)
    let B := 2*X+Y
    let C := X+Y
    0 < D ∧ X < U ∧ D*p*q=B*(p+q)+C := by
  have sm : 4*X+Y < 4*U := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p*q)
    linarith only [eq,hx,Nat.zero_le Y,Nat.zero_le (X*p),Nat.zero_le (X*q),
      Nat.zero_le (Y*p),Nat.zero_le (Y*q)]
  refine ⟨by omega,by omega,?_⟩
  linarith only [eq,congrArg (fun z : ℕ => z*p*q) (Nat.sub_add_cancel sm.le)]

lemma below_axes {k b j p q : ℕ} (a : TwoLinear k b j p q) :
    k*j < b*(j+1) ∧ k < 2*p := by
  let A := 2^(k+1)
  let M := k*A+1
  let W := b^j
  let U := (k+1)*(j+1)*(A*W)
  let X := M*moment b (j+1)
  have wp : 0 < W := pow_pos a.pb.pos _
  have ap : 0 < A := Nat.two_pow_pos _
  have t := (coarse a.pb.two_le a.jp).1
  have xp : 0 < X := Nat.mul_pos (Nat.succ_pos _) ((scale_pos a.pb.two_le _).trans t)
  have eq := linear_values a
  obtain ⟨_,xu,_⟩ := linear_balance xp a.pp.pos a.qp.pos eq
  have side : j*W ≤ b*moment b j := by
    unfold W
    have := a.jp
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero this.ne'
    unfold moment
    rw [sum_range_succ,pow_succ]
    linarith only [Nat.zero_le (b*∑ x ∈ range l, b^x*(x+1))]
  have e : moment b (j+1) = (j+1)*W + moment b j := (odd_forms a.pb.two_le).1
  have lo : k*A*((j+1)*W) ≤ X :=
    Nat.mul_le_mul (Nat.le_succ _) t.le
  change X < U at xu
  constructor
  · have f : k*A*moment b j < (j+1)*(A*W) := by
      have xx : k*A*moment b (j+1) ≤ X :=
        Nat.mul_le_mul_right _ (Nat.le_succ (k*A))
      unfold U at xu
      linarith only [xx,xu,congrArg (fun y : ℕ => k*A*y) e]
    apply Nat.lt_of_mul_lt_mul_right (a:=A*W)
    linarith only [Nat.mul_lt_mul_of_pos_left f a.pb.pos,Nat.mul_le_mul_left (k*A) side]
  · have h : X*(1+2*p)*(2*q) < 4*U*p*q := by
      have w : 0 < X*(1+2*p) := by positivity
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : 2*q < 1+2*q) w)
        ((Nat.le_add_right _ _).trans_eq eq)
    apply Nat.lt_of_mul_lt_mul_right (a:=(j+1)*A*W*q)
    unfold U at h
    linarith only [h,Nat.mul_le_mul_right ((1+2*p)*(2*q)) lo]

lemma pair_window {D B C p q : ℕ} (hp : 0 < p) (pq : p < q) (hb : 0 < B)
    (hd : 0 < D) (eq : D*p*q=B*(p+q)+C) :
    let L := B/D+1
    let R := (2*B+C)/D
    B < D*p ∧ (D*p-B)*q=B*p+C ∧
    L ≤ p ∧ p ≤ R ∧ 0 < D*L-B ∧ q ≤ (B*R+C)/(D*L-B) := by
  intro L R
  have s : B < D*p := by
    apply Nat.lt_of_mul_lt_mul_right (a:=q)
    linarith only [eq,Nat.mul_pos hb hp,Nat.zero_le C]
  have low : L ≤ p := (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [mul_comm p])
  have upper : p ≤ R := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    apply Nat.le_of_mul_le_mul_right _ (hp.trans pq)
    linarith only [eq,Nat.mul_le_mul_left B pq.le,Nat.le_mul_of_pos_right C (hp.trans pq)]
  have l : B < D*L := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have qp : (D*p-B)*q=B*p+C := by
    linarith only [eq,congrArg (fun x : ℕ => x*q) (Nat.sub_add_cancel s.le)]
  refine ⟨s,qp,low,upper,by omega,?_⟩
  apply (Nat.le_div_iff_mul_le (by omega : 0 < D*L-B)).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left D low) B)).trans
    (qp.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left B upper) _))

def segment (x n : ℕ) (f : ℕ → Bool) : Bool :=
  if n < 128 then intervalTest x n f else
    intervalTest 0 (n/64+1) fun i =>
      intervalTest (x+i*64) 64 fun m => decide (x+n ≤ m) || f m

lemma segment_ok {x n m : ℕ} {f : ℕ → Bool} (h : segment x n f=true)
    (lo : x ≤ m) (hi : m < x+n) : f m=true := by
  unfold segment at h
  split at h
  · exact interval_ok h lo hi
  have a := interval_ok h (m:=(m-x)/64) (by omega) (by omega)
  have b := interval_ok a (m:=m) (by omega) (by omega)
  simpa only [decide_eq_false (not_le.mpr hi),Bool.false_or] using b

def clampP (D B C R V J : ℕ) :=
  let d := V*D-J*(B*R+C)
  if d=0 then R else min R (V*B/d)

lemma clamp_bound {D B C R V J p q : ℕ} (u : p ≤ R) (lo : B < D*p)
    (eq : (D*p-B)*q=B*p+C) (lim : V ≤ J*p*q) :
    p ≤ clampP D B C R V J := by
  unfold clampP
  dsimp only
  split
  · exact u
  rename_i h
  have l : J*(B*R+C) ≤ V*D := by omega
  apply le_min u
  apply (Nat.le_div_iff_mul_le (by omega : 0 < V*D-J*(B*R+C))).mpr
  have z : V*(D*p-B) ≤ J*p*(B*R+C) := calc
    _ ≤ J*p*q*(D*p-B) := Nat.mul_le_mul_right _ lim
    _ = J*p*(B*p+C) := by rw [← eq];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ u) _)
  linarith only [z,congrArg (fun x : ℕ => V*x) (Nat.sub_add_cancel lo.le),
    congrArg (fun x : ℕ => p*x) (Nat.sub_add_cancel l)]

def nearCeiling (A b W T D B C R : ℕ) :=
  min (clampP D B C R A (T*W))
    (min (clampP D B C R W (T*b^2*A)) (clampP D B C R (min A W) (T*b^2)))

lemma near_ceiling {A b W T D B C R p q : ℕ} (u : p ≤ R) (lo : B < D*p)
    (eq : (D*p-B)*q=B*p+C) (lim : pairRegion A b W (T*p*q)) :
    p ≤ nearCeiling A b W T D B C R := by
  exact le_min (clamp_bound u lo eq (by linarith only [lim.1]))
    (le_min (clamp_bound u lo eq (by linarith only [lim.2.1]))
      (clamp_bound u lo eq (by linarith only [lim.2.2])))

lemma improve_pair_window {D B C p q : ℕ} (pq : p < q) (hb : 0 < D)
    (eq : D*p*q=B*(p+q)+C) (lo : B/D+1 ≤ p) :
    p ≤ (2*B+C/(B/D+1))/D := by
  have hp : 0 < B/D+1 := Nat.succ_pos (B/D)
  have upper : (D*p-2*B)*(B/D+1) ≤ C := by
    rcases le_total (D*p) (2*B) with u|u
    · rw [Nat.sub_eq_zero_of_le u,zero_mul];omega
    refine le_trans (Nat.mul_le_mul_left _ (lo.trans pq.le)) ?_
    linarith only [eq,Nat.mul_le_mul_left B pq.le,
      congrArg (fun z : ℕ => z*q) (Nat.sub_add_cancel u)]
  have t := (Nat.le_div_iff_mul_le hp).mpr upper
  apply (Nat.le_div_iff_mul_le hb).mpr
  rw [mul_comm]
  omega

lemma far_sums {b j t : ℕ} (ht : 2 ≤ t) (hb : 2*t < b) :
    2*t*geom b (j+1) ≤ (2*t+1)*b^j ∧ moment b (j+1) ≤ (j+1)*geom b (j+1) := by
  constructor
  · have eq := (telescoping (p:=b) (by omega) j).1
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b-1)
    linarith only [Nat.mul_le_mul_right (b^j) (show 2*t ≤ b-1 by omega),
      congrArg (fun z : ℕ => 2*t*z) eq,congrArg (fun z : ℕ => 2*t*z*b^j)
      (Nat.sub_add_cancel (by omega : 1 ≤ b)),Nat.zero_le t]
  unfold moment geom
  rw [mul_sum]
  apply sum_le_sum
  intro i u
  rw [mul_comm (j+1)]
  exact Nat.mul_le_mul_left _ (mem_range.mp u)

lemma far_coeff {k b j : ℕ} (hk : 0 < k) (hb : 2*(k+1) < b) (hj : 6 ≤ j) :
    let A := 2^(k+1)
    let X := (k*A+1)*moment b (j+1)
    let Y := (A-1)*geom b (j+1)
    let R := A*(j+1)*b^j
    16*X+7*R ≤ 16*(k+1)*R ∧ 28*Y ≤ 5*R := by
  intro A X Y R
  let t := k+1
  have t2 : 2 ≤ t := by unfold t; omega
  have low : 2*t ≤ A := by
    unfold A t
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  have key : 16*(k*A+1)*(2*t+1)+7*(2*t)*A ≤ 16*t*(2*t)*A := by
    have d : 4 ≤ t*t := by nlinarith
    have e : 8*(2*t+1) ≤ (t+8)*A := by
      linarith only [d,Nat.mul_le_mul_left (t+8) low]
    unfold t at *
    linarith only [e]
  obtain ⟨g,f⟩ := far_sums (j:=j) t2 hb
  constructor
  · have h : 2*t*moment b (j+1) ≤ (2*t+1)*((j+1)*b^j) := by
      linarith only [Nat.mul_le_mul_left (2*t) f,Nat.mul_le_mul_left (j+1) g]
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*t)
    unfold X R
    change 2*t*(16*((k*A+1)*moment b (j+1))+7*(A*(j+1)*b^j)) ≤
      2*t*(16*t*(A*(j+1)*b^j))
    linarith only [Nat.mul_le_mul_right ((j+1)*b^j) key,Nat.mul_le_mul_left (16*(k*A+1)) h]
  · have u : 4*geom b (j+1) ≤ 5*b^j := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*t)
      linarith only [g,Nat.mul_le_mul_right (b^j) (show 2 ≤ t by omega)]
    unfold Y R
    linarith only [Nat.mul_le_mul_left A u,Nat.mul_le_mul_left (A*b^j) hj,
      Nat.mul_le_mul_right (geom b (j+1)) (Nat.sub_le A 1)]

lemma far_p {k b j p q : ℕ} (a : TwoLinear k b j p q) (hb : 2*(k+1)<b) :
    p ≤ 3*(k+1) := by
  let D := 2^(k+1)
  let X := (k*D+1)*moment b (j+1)
  let Y := (D-1)*geom b (j+1)
  let R := D*(j+1)*b^j
  let U := (k+1)*(j+1)*(D*b^j)
  have xu := (scale_pos a.pb.two_le _).trans (coarse a.pb.two_le a.jp).1
  have xp : 0 < X := Nat.mul_pos (Nat.succ_pos _) xu
  obtain ⟨dx,_,bal⟩ := linear_balance xp a.pp.pos a.qp.pos (linear_values a)
  let Z := 4*U-(4*X+Y)
  change Z*p*q=(2*X+Y)*(p+q)+(X+Y) at bal
  change 0 < Z at dx
  have h : 3*(Z*p) ≤ 13*X+7*Y := by
    apply Nat.le_of_mul_le_mul_right _ a.qp.pos
    linarith only [bal,Nat.mul_le_mul_left (2*X+Y) a.pq.le,
      Nat.mul_le_mul_right (X+Y) (a.p3.trans a.pq.le)]
  obtain ⟨l,r⟩ := far_coeff a.kp hb (show 6 ≤ j by have := a.jm; omega)
  change 16*X+7*R ≤ 16*(k+1)*R at l
  change 28*Y ≤ 5*R at r
  have diff : Z+(4*X+Y)=4*((k+1)*R) := by
    unfold Z
    rw [Nat.sub_add_cancel (by change 0 < 4*U-(4*X+Y) at dx; omega)]
    unfold U R
    ring
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3) dx)
  linarith only [h,l,r,Nat.mul_le_mul_left (k+1) l,Nat.mul_le_mul_left (k+1) r,
    congrArg (fun z : ℕ => (k+1)*z) diff,Nat.zero_le R,Nat.zero_le ((k+1)*R)]

/- Remove a base b by the first carry in its expansion. -/

lemma leading_border {b j q X Y V : ℕ} (hj : 0 < j) (hb : 0 < b) (hx : 0 < X)
    (eq : X*moment b (j+1)*(1+2*q)+Y*geom b (j+1)*(1+q)=V*b^j*q) :
    let G := V-(2*(j+1)*X+Y)
    let H := 2*X*j+Y
    let I := X*(j+1)+Y
    0 < G ∧ I < G*q ∧ H < G*b ∧ G*q*(b-1) ≤ H*q+I*b ∧
    b=(j*(X*(1+2*q))+Y*(1+q)-1)/(G*q-I)+1 := by
  intro G H I
  let M := X*(1+2*q)
  let N := Y*(1+q)
  have mp : 0 < M := by unfold M;positivity
  have eq' : M*moment b (j+1)+N*geom b (j+1) = V*q*b^j := by
    unfold M N
    linarith only [eq]
  have mm : moment b (j+1)=moment b j+b^j*(j+1) := sum_range_succ _ _
  have gg : geom b (j+1)=geom b j+b^j := sum_range_succ _ _
  rw [mm,gg] at eq'
  have strict : (j+1)*M+N < V*q := by
    have mx : 0 < moment b j := by
      have u : weighted b j=moment b j := sum_congr rfl fun _ _ => mul_comm _ _
      rw [← u]
      exact weighted_pos hj
    apply Nat.lt_of_mul_lt_mul_right (a:=b^j)
    linarith only [eq',Nat.mul_pos mp mx,Nat.zero_le (N*geom b j)]
  have l : 2*(j+1)*X+Y < V := by
    apply Nat.lt_of_mul_lt_mul_right (a:=q)
    unfold M N at strict
    linarith only [strict,hx,Nat.zero_le (j*X),Nat.zero_le Y]
  have c : G+(2*(j+1)*X+Y)=V := Nat.sub_add_cancel l.le
  have i : I < G*q := by
    unfold I
    unfold M N at strict
    linarith only [strict,congrArg (fun z : ℕ => z*q) c]
  have d := Nat.sub_add_cancel i.le
  have e : (G*q-I)*b^j=M*moment b j+N*geom b j := by
    have a : G*q-I+((j+1)*M+N)=V*q := by
      unfold M N
      unfold I at d
      linarith only [d,congrArg (fun z : ℕ => z*q) c]
    linarith only [eq',congrArg (fun z : ℕ => z*b^j) a]
  obtain ⟨r,z⟩ := leading_place hj hb mp e
  have br : 0 < j*M+N := by positivity
  have ql : (b-1)*(G*q-I) ≤ j*M+N-1 := by
    apply (Nat.le_div_iff_mul_le r).mp
    omega
  have qu : j*M+N-1 < b*(G*q-I) := (Nat.div_lt_iff_lt_mul r).mp (by omega)
  have idn : j*M+N=H*q+X*j+Y := by unfold H M N;ring
  have il : X*j+Y ≤ I := by unfold I;rw [mul_add,mul_one];omega
  refine ⟨by unfold G;omega,i,?_,?_,z⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=q)
    have z' : H*q+X*j+Y ≤ b*(G*q-I) := by omega
    linarith only [z',congrArg (fun y : ℕ => b*y) d,Nat.mul_pos hx hj,
      Nat.zero_le Y,Nat.zero_le (b*I)]
  · have z' : (b-1)*(G*q-I) ≤ H*q+I := by omega
    linarith only [z',congrArg (fun y : ℕ => (b-1)*y) d,
      congrArg (fun y : ℕ => I*y) (Nat.sub_add_cancel hb)]

lemma linear_border {k b j p q : ℕ} (a : TwoLinear k b j p q) :
    let X := (k*2^(k+1)+1)*(1+2*p)
    let Y := (2^(k+1)-1)*(1+p)
    let V := 4*(k+1)*(j+1)*2^(k+1)*p
    let G := V-(2*(j+1)*X+Y)
    let H := 2*X*j+Y
    let I := X*(j+1)+Y
    0 < G ∧ I < G*q ∧ H < G*b ∧ G*q*(b-1) ≤ H*q+I*b ∧
    b=(j*(X*(1+2*q))+Y*(1+q)-1)/(G*q-I)+1 := by
  intro X Y V
  apply leading_border a.jp a.pb.pos (by unfold X;positivity)
  have eq := linear_values a
  dsimp only at eq
  unfold X Y V
  linarith only [eq]

lemma corner {b q H I G : ℕ} (bg : 0 < b) (qp : 0 < q) (gp : 0 < G)
    (iq : I < G*q) (hb : H < G*b) (eq : G*q*(b-1) ≤ H*q+I*b) :
    let y := (H+I)/G+1
    let r := H/G+2
    let s := I/G+1
    (H/G+1 ≤ b ∧ s ≤ q) ∧ min b q ≤ y ∧
      (b ≤ q → q*(b-r) ≤ y^2) ∧ (q ≤ b → b*(q-s) ≤ y*(y+1)) := by
  intro y r s
  have nr : H < G*(H/G+1) := by
    rw [mul_comm G];exact (Nat.div_lt_iff_lt_mul gp).mp (Nat.lt_succ_self _)
  have ns : I < G*s := by
    rw [mul_comm G];exact (Nat.div_lt_iff_lt_mul gp).mp (Nat.lt_succ_self _)
  have ny : H+I < G*y := by
    rw [mul_comm G];exact (Nat.div_lt_iff_lt_mul gp).mp (Nat.lt_succ_self _)
  have u : G*q*b ≤ (H+G)*q+I*b := by
    linarith only [eq,congrArg (fun z : ℕ => G*q*z) (Nat.sub_add_cancel (show 1 ≤ b from bg))]
  have m : min b q ≤ y := by
    have e : (min b q-1)*G ≤ H+I := by
      rcases le_total b q with le|le
      · rw [min_eq_left le]
        apply Nat.le_of_mul_le_mul_right _ qp
        linarith only [eq,Nat.mul_le_mul_left I le]
      rw [min_eq_right le]
      apply Nat.le_of_mul_le_mul_right _ bg
      linarith only [u,Nat.mul_le_mul_left (H+G) le,
        congrArg (fun z : ℕ => G*b*z) (Nat.sub_add_cancel (show 1 ≤ q from qp))]
    have := (Nat.le_div_iff_mul_le gp).mpr e
    unfold y;omega
  have z : H/G+1 ≤ b := (Nat.div_lt_iff_lt_mul gp).mpr (by rwa [mul_comm b])
  have v : s ≤ q := (Nat.div_lt_iff_lt_mul gp).mpr (by rwa [mul_comm q])
  refine ⟨⟨z,v⟩,m,?_,?_⟩
  · intro l
    rw [min_eq_left l] at m
    by_cases w : r ≤ b
    · have a : H+G ≤ G*r := by
        unfold r
        linarith only [nr.le]
      have i : I ≤ G*y := by omega
      apply Nat.le_of_mul_le_mul_left _ gp
      linarith only [u,Nat.mul_le_mul_right q a,Nat.mul_le_mul i m,
        congrArg (fun z : ℕ => G*q*z) (Nat.sub_add_cancel w)]
    rw [Nat.sub_eq_zero_of_le (by omega),mul_zero]
    omega
  · intro l
    rw [min_eq_right l] at m
    have h : H+G ≤ G*(y+1) := by rw [mul_add,mul_one];omega
    apply Nat.le_of_mul_le_mul_left _ gp
    linarith only [u,Nat.mul_le_mul h m,Nat.mul_le_mul_right b ns.le,
      congrArg (fun z : ℕ => G*b*z) (Nat.sub_add_cancel v)]

lemma cancel_power {j d b C : ℕ} (bj : 0 < b) (jd : d ≤ j)
    (h : b^j ≤ C*b^d) : b^(j-d) ≤ C := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos bj d)
  rw [← pow_add,Nat.sub_add_cancel jd]
  exact h

lemma outer_square {k b j K q : ℕ} (hb : 0 < b) (hj : 6 ≤ j) (kp : 0 < K) (hq : 0 < q)
    (reg : pairRegion (2^k) b (b^j) (K*q)) :
    b^(j-4) ≤ (K*q)^2 ∧ b ≤ K*q ∧ 2^k ≤ (K*q)^4 := by
  obtain ⟨le,lt⟩ := region_square hb (Nat.mul_pos kp hq) reg
  have v := cancel_power (C:=(K*q)^2) (d:=4) hb (by omega : 4 ≤ j)
    (lt.trans_eq (by ring))
  have bx : b ≤ K*q := le_of_not_gt (fun u =>
    (not_lt.mpr ((Nat.pow_le_pow_right hb (show 2 ≤ j-4 by omega)).trans v))
      (Nat.pow_lt_pow_left u (by decide)))
  exact ⟨v,bx,le.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left (K*q) bx) _).trans_eq
    (by ring))⟩

lemma cap_b {k b j K q y r l : ℕ} (hb : 0 < b) (hj : 6 ≤ j)
    (hl : 0 < l) (lb : l ≤ b) (byy : b ≤ y)
    (reg : pairRegion (2^k) b (b^j) (K*q)) (curve : q*(b-r) ≤ y^2) :
    b-r ≤ max (K*y^4/2^k) (K*y^2/l^(j-2)) := by
  rcases le_total (2^k) (b^j) with u|u
  · have h := reg.2.2
    rw [min_eq_left u] at h
    apply le_max_of_le_left
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr
    calc
      _ ≤ (b-r)*(K*q*b^2) := Nat.mul_le_mul_left _ h
      _ = K*(q*(b-r))*b^2 := by ring
      _ ≤ K*y^2*y^2 := Nat.mul_le_mul (Nat.mul_le_mul_left K curve)
        (Nat.pow_le_pow_left byy _)
      _ = _ := by ring
  have h := reg.2.2
  rw [min_eq_right u] at h
  have f := cancel_power hb (by omega : 2 ≤ j) h
  apply le_max_of_le_right
  apply (Nat.le_div_iff_mul_le (pow_pos hl _)).mpr
  calc
    _ ≤ (b-r)*(K*q) := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left lb (j-2)).trans f)
    _ = K*(q*(b-r)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ curve

def qSpan (k j K y L : ℕ) :=
  ((if L^(j-3) ≤ K then K*y else K+y)*y*(y+1))/2^(k/2)

lemma cap_q {k b j K q y L s : ℕ} (hb : 0 < b) (hj : 6 ≤ j)
    (lb : L ≤ b) (qb : q ≤ b) (qy : q ≤ y) (kp : 0 < K) (hq : 0 < q)
    (reg : pairRegion (2^k) b (b^j) (K*q)) (curve : b*(q-s) ≤ y*(y+1)) :
    q-s ≤ qSpan k j K y L := by
  let c := if L^(j-3) ≤ K then K*y else K+y
  have d : 2^k ≤ (c*b)^2 := by
    unfold c
    split
    · have h := (region_square hb (Nat.mul_pos kp hq) reg).1
      exact h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K qy)) _)
    rename_i large
    have low : 2^k ≤ b^j := by
      by_contra! h
      have u := reg.2.2
      rw [min_eq_right h.le] at u
      have a : b^j ≤ K*b^3 := u.trans
        ((Nat.mul_le_mul_right (b^2) (Nat.mul_le_mul_left K qb)).trans_eq (by ring))
      exact large ((Nat.pow_le_pow_left lb _).trans (cancel_power hb (by omega) a))
    have e := reg.2.2
    rw [min_eq_left low] at e
    rw [mul_pow]
    exact e.trans (Nat.mul_le_mul_right _ (by
      linarith only [Nat.mul_le_mul_left K qy,Nat.zero_le (K^2),
        Nat.zero_le (K*y),Nat.zero_le (y^2)]))
  have a : 2^(k/2) ≤ c*b := by
    have z : (2^(k/2))^2 ≤ 2^k := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact le_of_not_gt fun h => (not_lt.mpr (z.trans d)) (Nat.pow_lt_pow_left h (by decide))
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  change (q-s)*2^(k/2) ≤ c*y*(y+1)
  linarith only [Nat.mul_le_mul_right (q-s) a,Nat.mul_le_mul_left c curve]

def yLimit (k j : ℕ) := (6*(j+1)+4)*(k+1)*(1+6*(k+1))+1

lemma limit_y {k j p : ℕ} (pt : p ≤ 3*(k+1))
    (large : 2*(j+1)*(1+6*(k+1)) ≤ 2^k) :
    let X := (k*2^(k+1)+1)*(1+2*p)
    let Y := (2^(k+1)-1)*(1+p)
    let V := 4*(k+1)*(j+1)*2^(k+1)*p
    let G := V-(2*(j+1)*X+Y)
    let H := 2*X*j+Y
    let I := X*(j+1)+Y
    0 < G → (H+I)/G+1 ≤ yLimit k j := by
  intro X Y V G H I gp
  let c := 2*(j+1)*(1+2*p)
  have hc : c ≤ 2^k := (Nat.mul_le_mul_left _ (by omega : 1+2*p ≤ 1+6*(k+1))).trans large
  have cmp : 1+p ≤ c := by
    unfold c
    nlinarith
  have pos : 1 ≤ 2^(k+1) := Nat.two_pow_pos _
  have g : G+(2*(j+1)*X+Y)=V := Nat.sub_add_cancel (by unfold G at gp;omega)
  have main : 2^(k+1) ∣ G+c-(1+p) := by
    have e : (G+c-(1+p))+(2*(j+1)*k*(1+2*p)+(1+p))*2^(k+1) =
        (4*(k+1)*(j+1)*p)*2^(k+1) := by
      have z := Nat.sub_add_cancel (show 1+p ≤ G+c by omega)
      unfold X Y V at g
      unfold c at z ⊢
      linarith only [g,z,congrArg (fun z : ℕ => z*(1+p)) (Nat.sub_add_cancel pos)]
    exact multiple_drop e
  have lo : 2^k ≤ G := by
    have := Nat.le_of_dvd (by omega : 0 < G+c-(1+p)) main
    rw [pow_succ'] at this
    omega
  let M := (k+1)*(1+6*(k+1))*2^(k+1)
  have xm : X ≤ M := calc
    _ ≤ ((k+1)*2^(k+1))*(1+6*(k+1)) :=
      Nat.mul_le_mul (by nlinarith only [pos]) (by omega)
    _ = _ := by unfold M;ring
  have ym : Y ≤ M := calc
    _ ≤ 2^(k+1)*(1+6*(k+1)) := Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
    _ ≤ _ := by
      unfold M
      linarith only [Nat.zero_le (k*2^(k+1)*(1+6*(k+1)))]
  have sum : H+I ≤ (3*(j+1)+2)*M := by
    unfold H I
    linarith only [Nat.mul_le_mul_right j xm,xm,ym,Nat.zero_le M]
  have u : H+I ≤ ((6*(j+1)+4)*(k+1)*(1+6*(k+1)))*G := by
    unfold M at sum
    rw [pow_succ' 2 k] at sum
    linarith only [sum,Nat.mul_le_mul_left ((6*(j+1)+4)*(k+1)*(1+6*(k+1))) lo]
  unfold yLimit
  apply Nat.succ_le_succ
  exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans u) gp

lemma outer_k {k b j p q y : ℕ} (a : TwoLinear k b j p q) (m : min b q ≤ y) :
    let K := 48*(k+1)*(j+1)*p
    2^k ≤ (K*y^2)^4 := by
  intro K
  rcases le_total b q with h|h
  · rw [min_eq_left h] at m
    exact ((le_max_left _ _).trans (linear_caps a).2).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left K (Nat.pow_le_pow_left m _)) _)
  rw [min_eq_right h] at m
  have kp : 0 < K := by have := a.pp.pos;unfold K;positivity
  have z := outer_square a.pb.pos (show 6 ≤ j by have := a.jm;omega) kp a.qp.pos (linear_region a)
  exact z.2.2.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left K
    (m.trans (Nat.le_self_pow (by decide : (2:ℕ)≠0) _))) _)

lemma outer_j {k b j p q : ℕ} (a : TwoLinear k b j p q) (far : 2*(k+1)<b) :
    let K := 48*(k+1)*(j+1)*(3*(k+1))
    (2*(k+1)+1)^(j-8) ≤ K^4 := by
  intro K
  have lim : b^j ≤ (K*b^2)^4 := by
    have step := (le_max_right _ _).trans (linear_caps a).2
    exact step.trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (far_p a far))) _)
  rcases le_total j 8 with h|h
  · rw [Nat.sub_eq_zero_of_le h,pow_zero]
    exact Nat.one_le_pow _ _ (by unfold K;positivity)
  rw [mul_pow,← pow_mul] at lim
  exact (Nat.pow_le_pow_left far _).trans (cancel_power a.pb.pos h lim)

end EvenFour245212

/- Closed interval test in the range b ≤ 2(k+1). All calculations are kernel checked. -/

namespace EvenFour245212
open Finset

def linearTest (A b W T X Y U : ℕ) : Bool :=
  let D := 4*U-(4*X+Y)
  let B := 2*X+Y
  let C := X+Y
  let L := B/D+1
  let R := (2*B+C/L)/D
  let H := nearCeiling A b W T D B C R
  D == 0 || segment L (H+1-L) fun p => (B*p+C)%(D*p-B) != 0

def nearBase (k j b : ℕ) : Bool :=
  let A := 2^k
  let W := b^j
  let T := 48*(k+1)*(j+1)
  let d := b-1
  let X := (k*2^(k+1)+1)*((b*W*((j+1)*d-1)+1)/d^2)
  let Y := (2^(k+1)-1)*((b*W-1)/d)
  let U := (k+1)*(j+1)*(2^(k+1)*W)
  b%2 != 1 || !(screened b) || decide ((T*b^2)^8 < max A W) ||
    linearTest A b W T X Y U

def nearRow (k j : ℕ) : Bool :=
  let top := 2*(k+1)
  let bottom := max 3 (k*j/(j+1)+1)
  let T := 48*(k+1)*(j+1)
  decide ((T*top^2)^8 < 2^k) || decide (T^8 < bottom^(j-16)) ||
    intervalTest bottom (top+1-bottom) (nearBase k j)

def nearK (k : ℕ) : Bool :=
  intervalTest 0 24 fun i => nearRow k (6+8*i)

def nearRun (x n : ℕ) := (List.range' x n).all nearK

lemma near_join {x m n : ℕ} (a : nearRun x m=true) (b : nearRun (x+m) n=true) :
    nearRun x (m+n)=true := by
  unfold nearRun at *
  rw [← List.range'_append,List.all_append,one_mul,a,b]
  rfl

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock0 : nearRun 1 12 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock1 : nearRun 13 9 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock2 : nearRun 22 10 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock3 : nearRun 32 9 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock4 : nearRun 41 4 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock5 : nearRun 45 3 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock6 : nearRun 48 5 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock7 : nearRun 53 7 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock8 : nearRun 60 5 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock9 : nearRun 65 4 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock10 : nearRun 69 6 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock11 : nearRun 75 6 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock12 : nearRun 81 1 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock13 : nearRun 82 6 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock14 : nearRun 88 7 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock15 : nearRun 95 10 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock16 : nearRun 105 12 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock17 : nearRun 117 16 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock18 : nearRun 133 15 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock19 : nearRun 148 12 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock20 : nearRun 160 15 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock21 : nearRun 175 15 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock22 : nearRun 190 15 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock23 : nearRun 205 15 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock24 : nearRun 220 15 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock25 : nearRun 235 15 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock26 : nearRun 250 17 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock27 : nearRun 267 18 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock28 : nearRun 285 24 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock29 : nearRun 309 32 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock30 : nearRun 341 70 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock31 : nearRun 411 100 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma nearBlock32 : nearRun 511 329 = true := by decide +kernel

lemma nearAll : nearRun 1 839 = true :=
  (near_join (n:=735) (near_join (n:=45) (near_join (n:=19) (near_join (n:=19) (near_join (n:=9) nearBlock0 nearBlock1) (near_join (n:=9) nearBlock2 nearBlock3)) (near_join (n:=12) (near_join (n:=3) nearBlock4 nearBlock5) (near_join (n:=7) nearBlock6 nearBlock7))) (near_join (n:=24) (near_join (n:=12) (near_join (n:=4) nearBlock8 nearBlock9) (near_join (n:=6) nearBlock10 nearBlock11)) (near_join (n:=17) (near_join (n:=6) nearBlock12 nearBlock13) (near_join (n:=10) nearBlock14 nearBlock15)))) (near_join (n:=620) (near_join (n:=60) (near_join (n:=27) (near_join (n:=16) nearBlock16 nearBlock17) (near_join (n:=12) nearBlock18 nearBlock19)) (near_join (n:=30) (near_join (n:=15) nearBlock20 nearBlock21) (near_join (n:=15) nearBlock22 nearBlock23))) (near_join (n:=555) (near_join (n:=35) (near_join (n:=15) nearBlock24 nearBlock25) (near_join (n:=18) nearBlock26 nearBlock27)) (near_join (n:=499) (near_join (n:=32) nearBlock28 nearBlock29) (near_join (n:=429) nearBlock30 (near_join (n:=329) nearBlock31 nearBlock32))))))

lemma linearTest_false {X Y U A b W T p q : ℕ} (hx : 0 < X) (hp : 0 < p) (pq : p < q)
    (eq : X*(1+2*p)*(1+2*q)+Y*(1+p)*(1+q)=4*U*p*q)
    (lim : pairRegion A b W (T*p*q)) (test : linearTest A b W T X Y U=true) : False := by
  let D := 4*U-(4*X+Y)
  let B := 2*X+Y
  let C := X+Y
  let L := B/D+1
  let R := (2*B+C/L)/D
  let H := nearCeiling A b W T D B C R
  obtain ⟨hd,_,e⟩ := linear_balance hx hp (hp.trans pq) eq
  have hb : 0 < B := by unfold B;omega
  obtain ⟨lo,ec,lp,_⟩ := pair_window hp pq hb hd e
  have r : p ≤ R := improve_pair_window pq hd e lp
  have h : p ≤ H := near_ceiling r lo ec lim
  change (D == 0 || segment L (H+1-L) fun i => (B*i+C)%(D*i-B) != 0) = true at test
  rw [beq_eq_false_iff_ne.mpr hd.ne',Bool.false_or] at test
  change L ≤ p at lp
  have z := segment_ok test lp (by omega)
  exact (bne_iff_ne.mp z) (Nat.mod_eq_zero_of_dvd ⟨q,ec.symm⟩)

lemma nearBase_false {k b j p q : ℕ} (a : TwoLinear k b j p q)
    (test : nearBase k j b=true) : False := by
  have m := a.pb.eq_two_or_odd.resolve_left (by have := a.b3;omega)
  have lim := (linear_caps a).1
  have h := a.pb.two_le
  have y := (telescoping h j).1
  have x := (closed h j).1
  have mn : b*b^j*((j+1)*(b-1)-1)+1=(b-1)^2*moment b (j+1) := by linarith only [x]
  have gm : b*b^j-1=(b-1)*geom b (j+1) := by omega
  have bp : 0 < b-1 := by omega
  unfold nearBase at test
  dsimp only at test
  rw [m,bne_self_eq_false,screened_prime a.pb,decide_eq_false (not_lt.mpr lim),
    mn,gm,Nat.mul_div_cancel_left _ (pow_pos bp 2),Nat.mul_div_cancel_left _ bp] at test
  simp only [Bool.not_true,Bool.false_or] at test
  have mp : 0 < moment b (j+1) := (scale_pos h _).trans (coarse h a.jp).1
  exact linearTest_false (by positivity) a.pp.pos a.pq (linear_values a) (linear_region a) test

lemma nearRow_false {k b j p q : ℕ} (a : TwoLinear k b j p q) (near : b ≤ 2*(k+1))
    (test : nearRow k j=true) : False := by
  let T := 48*(k+1)*(j+1)
  let l := max 3 (k*j/(j+1)+1)
  have u : l ≤ b := max_le a.b3 ((Nat.div_lt_iff_lt_mul (by omega : 0 < j+1)).mpr
    (below_axes a).1)
  have upper := (linear_caps a).1
  have bound : 2^k ≤ (T*(2*(k+1))^2)^8 :=
    ((le_max_left _ _).trans upper).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left T (Nat.pow_le_pow_left near _)) _)
  have lb : l^(j-16) ≤ T^8 := by
    have d : b^j ≤ (T*b^2)^8 := (le_max_right _ _).trans upper
    rw [mul_pow,← pow_mul] at d
    rcases le_total 16 j with h|h
    · apply (Nat.pow_le_pow_left u _).trans
      apply Nat.le_of_mul_le_mul_right _ (pow_pos a.pb.pos 16)
      rw [← pow_add,Nat.sub_add_cancel h]
      exact d
    rw [Nat.sub_eq_zero_of_le h,pow_zero]
    exact Nat.one_le_pow _ _ (by unfold T;positivity)
  change (decide ((T*(2*(k+1))^2)^8 < 2^k) || decide (T^8 < l^(j-16)) ||
    intervalTest l (2*(k+1)+1-l) (nearBase k j))=true at test
  rw [decide_eq_false (not_lt.mpr bound),decide_eq_false (not_lt.mpr lb),
    Bool.false_or,Bool.false_or] at test
  exact nearBase_false a (interval_ok test u (by omega))

lemma linear_near_impossible {k b j p q : ℕ} (a : TwoLinear k b j p q) (near : b ≤ 2*(k+1)) :
    False := by
  have n := a.kpBound
  have k1 := a.kp
  have m := a.jpBound
  have e := a.jm
  have mem : k ∈ List.range' 1 839 := List.mem_range'.mpr ⟨k-1,by omega,by omega⟩
  have test := List.all_eq_true.mp nearAll k mem
  have t := interval_ok test (m:=j/8) (by omega) (by omega)
  change nearRow k (6+8*(j/8))=true at t
  rw [show 6+8*(j/8)=j by omega] at t
  exact nearRow_false a near t

end EvenFour245212

/- Closed interval test in the complementary range. All calculations are kernel checked. -/

namespace EvenFour245212
open Finset

def farCheck (j X Y V b q : ℕ) : Bool :=
  let d := b-1
  let W := b^j
  let M := X*((b*W*((j+1)*d-1)+1)/d^2)
  let N := Y*((b*W-1)/d)
  let F := V*W-(2*M+N)
  if q = 0 then F == 0 || (M+N)%F != 0 else F*q != M+N

def farB (k j K X Y V H G y L : ℕ) : Bool :=
  let l := max L (H/G+1)
  let r := H/G+2
  let h := min y (r+max (K*y^4/2^k) (K*y^2/l^(j-2)))
  segment l (h+1-l) fun b =>
    b%2 != 1 || farCheck j X Y V b 0

def farQ (k j p K X Y V I G y L : ℕ) : Bool :=
  let s := I/G+1
  let l := max (p+1) s
  let h := min y (s+qSpan k j K y L)
  decide ((K*y)^4 < 2^k) || decide ((K*y)^2 < L^(j-4)) ||
    segment l (h+1-l) fun q =>
      let b := (j*(X*(1+2*q))+Y*(1+q)-1)/(G*q-I)+1
      q%2 != 1 || farCheck j X Y V b q

def farP (k j p : ℕ) : Bool :=
  let L := 2*(k+1)+1
  let K := 48*(k+1)*(j+1)*p
  let X := (k*2^(k+1)+1)*(1+2*p)
  let Y := (2^(k+1)-1)*(1+p)
  let V := 4*(k+1)*(j+1)*2^(k+1)*p
  let G := V-(2*(j+1)*X+Y)
  let H := 2*X*j+Y
  let I := X*(j+1)+Y
  let y := (H+I)/G+1
  p%2 != 1 || (j%16 == 6 && p%4 != 1) || !(screened p) ||
    G == 0 || decide ((K*y^2)^4 < 2^k) ||
    (farB k j K X Y V H G y L && farQ k j p K X Y V I G y L)

def farRow (k j : ℕ) : Bool :=
  let L := 2*(k+1)+1
  let P := 3*(k+1)
  let K := 48*(k+1)*(j+1)*P
  decide (K^4 < L^(j-8)) || (decide (2*(j+1)*(1+6*(k+1)) ≤ 2^k) &&
    decide ((K*(yLimit k j)^2)^4 < 2^k)) ||
    intervalTest (k/2+1) (P+1-(k/2+1)) (farP k j)

def farK (k : ℕ) : Bool :=
  intervalTest 0 24 fun i => farRow k (6+8*i)

def farRun (x n : ℕ) := (List.range' x n).all farK

lemma far_join {x m n : ℕ} (a : farRun x m=true) (b : farRun (x+m) n=true) :
    farRun x (m+n)=true := by
  unfold farRun at *
  rw [← List.range'_append,List.all_append,one_mul,a,b]
  rfl

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock0 : farRun 1 17 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock1 : farRun 18 7 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock2 : farRun 25 4 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock3 : farRun 29 4 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock4 : farRun 33 4 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock5 : farRun 37 1 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock6 : farRun 38 3 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock7 : farRun 41 4 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock8 : farRun 45 1 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock9 : farRun 46 1 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock10 : farRun 47 3 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock11 : farRun 50 3 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock12 : farRun 53 2 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock13 : farRun 55 1 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock14 : farRun 56 2 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock15 : farRun 58 3 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock16 : farRun 61 5 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock17 : farRun 66 5 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock18 : farRun 71 1 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock19 : farRun 72 5 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock20 : farRun 77 4 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock21 : farRun 81 10 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock22 : farRun 91 10 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock23 : farRun 101 10 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock24 : farRun 111 10 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock25 : farRun 121 8 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock26 : farRun 129 8 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock27 : farRun 137 8 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock28 : farRun 145 8 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock29 : farRun 153 8 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock30 : farRun 161 9 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock31 : farRun 170 11 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock32 : farRun 181 16 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock33 : farRun 197 15 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock34 : farRun 212 15 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock35 : farRun 227 14 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock36 : farRun 241 15 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock37 : farRun 256 14 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock38 : farRun 270 13 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock39 : farRun 283 14 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock40 : farRun 297 14 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock41 : farRun 311 13 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock42 : farRun 324 13 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock43 : farRun 337 24 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock44 : farRun 361 40 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock45 : farRun 401 80 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock46 : farRun 481 110 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock47 : farRun 591 110 = true := by decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 18000 in
lemma farBlock48 : farRun 701 139 = true := by decide +kernel

lemma farAll : farRun 1 839 = true :=
  (far_join (n:=729) (far_join (n:=58) (far_join (n:=15) (far_join (n:=9) (far_join (n:=11) farBlock0 (far_join (n:=4) farBlock1 farBlock2)) (far_join (n:=5) farBlock3 (far_join (n:=1) farBlock4 farBlock5))) (far_join (n:=7) (far_join (n:=5) farBlock6 (far_join (n:=1) farBlock7 farBlock8)) (far_join (n:=6) farBlock9 (far_join (n:=3) farBlock10 farBlock11)))) (far_join (n:=40) (far_join (n:=13) (far_join (n:=3) farBlock12 (far_join (n:=2) farBlock13 farBlock14)) (far_join (n:=10) farBlock15 (far_join (n:=5) farBlock16 farBlock17))) (far_join (n:=30) (far_join (n:=9) farBlock18 (far_join (n:=4) farBlock19 farBlock20)) (far_join (n:=20) farBlock21 (far_join (n:=10) farBlock22 farBlock23))))) (far_join (n:=599) (far_join (n:=80) (far_join (n:=24) (far_join (n:=16) farBlock24 (far_join (n:=8) farBlock25 farBlock26)) (far_join (n:=16) farBlock27 (far_join (n:=8) farBlock28 farBlock29))) (far_join (n:=44) (far_join (n:=27) farBlock30 (far_join (n:=16) farBlock31 farBlock32)) (far_join (n:=29) farBlock33 (far_join (n:=14) farBlock34 farBlock35)))) (far_join (n:=516) (far_join (n:=41) (far_join (n:=27) farBlock36 (far_join (n:=13) farBlock37 farBlock38)) (far_join (n:=27) farBlock39 (far_join (n:=13) farBlock40 farBlock41))) (far_join (n:=439) (far_join (n:=64) farBlock42 (far_join (n:=40) farBlock43 farBlock44)) (far_join (n:=249) (far_join (n:=110) farBlock45 farBlock46) (far_join (n:=139) farBlock47 farBlock48))))))

end EvenFour245212

/- An even solution with four prime factors has at most one odd prime of exponent one. -/

namespace EvenFour245212
open Finset

lemma farCheck_false {k b j p q : ℕ} (a : TwoLinear k b j p q) :
    let X := (k*2^(k+1)+1)*(1+2*p)
    let Y := (2^(k+1)-1)*(1+p)
    let V := 4*(k+1)*(j+1)*2^(k+1)*p
    farCheck j X Y V b 0=false ∧ farCheck j X Y V b q=false := by
  intro X Y V
  have h := a.pb.two_le
  have y := (telescoping h j).1
  have x := (closed h j).1
  have mn : b*b^j*((j+1)*(b-1)-1)+1=(b-1)^2*moment b (j+1) := by linarith only [x]
  have gm : b*b^j-1=(b-1)*geom b (j+1) := by omega
  have bp : 0 < b-1 := by omega
  let M := X*moment b (j+1)
  let N := Y*geom b (j+1)
  let F := V*b^j-(2*M+N)
  have mp : 0 < moment b (j+1) := (scale_pos h _).trans (coarse h a.jp).1
  have m : 0 < M := by unfold M X;positivity
  have e : (2*M+N)*q+(M+N)=V*b^j*q := by
    unfold M N X Y V
    linarith only [linear_values a]
  have eq : F*q = M+N := by
    unfold F
    rw [Nat.sub_mul]
    omega
  have hp : F ≠ 0 := by intro hf;rw [hf,zero_mul] at eq;omega
  have d : (M+N)%F=0 := Nat.mod_eq_zero_of_dvd ⟨q,eq.symm⟩
  unfold farCheck
  dsimp only
  rw [mn,gm,Nat.mul_div_cancel_left _ (pow_pos bp 2),Nat.mul_div_cancel_left _ bp]
  simp only [if_neg a.qp.ne_zero]
  change ((F == 0 || (M+N)%F != 0)=false ∧ (F*q != M+N)=false)
  rw [beq_eq_false_iff_ne.mpr hp,d,eq]
  simp

lemma farB_false {k b j p q X Y V H G y : ℕ} (a : TwoLinear k b j p q)
    (far : 2*(k+1) < b) (low : H/G+1 ≤ b) (high : b ≤ y)
    (curve : q*(b-(H/G+2)) ≤ y^2) (no : farCheck j X Y V b 0=false)
    (test : farB k j (48*(k+1)*(j+1)*p) X Y V H G y (2*(k+1)+1)=true) :
    False := by
  let L := 2*(k+1)+1
  let K := 48*(k+1)*(j+1)*p
  let l := max L (H/G+1)
  let r := H/G+2
  let h := min y (r+max (K*y^4/2^k) (K*y^2/l^(j-2)))
  have lb : l ≤ b := max_le far low
  have lp : 0 < l := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left L _)
  have bd := cap_b a.pb.pos (show 6 ≤ j by have := a.jm;omega) lp lb high (linear_region a) curve
  have bh : b ≤ h := le_min high (by unfold r K;omega)
  change (segment l (h+1-l) fun i => i%2 != 1 || farCheck j X Y V i 0)=true at test
  have t := segment_ok test lb (by omega)
  have odd := a.pb.eq_two_or_odd.resolve_left (by have := a.b3;omega)
  simp only [odd,bne_self_eq_false,no,Bool.false_or,Bool.false_eq_true] at t

lemma farQ_false {k b j p q X Y V I G y : ℕ} (a : TwoLinear k b j p q)
    (far : 2*(k+1) < b) (low : I/G+1 ≤ q) (high : q ≤ y) (qb : q ≤ b)
    (curve : b*(q-(I/G+1)) ≤ y*(y+1))
    (eq : b=(j*(X*(1+2*q))+Y*(1+q)-1)/(G*q-I)+1) (no : farCheck j X Y V b q=false)
    (test : farQ k j p (48*(k+1)*(j+1)*p) X Y V I G y (2*(k+1)+1)=true) :
    False := by
  let L := 2*(k+1)+1
  let K := 48*(k+1)*(j+1)*p
  let s := I/G+1
  let l := max (p+1) s
  let h := min y (s+qSpan k j K y L)
  have j6 : 6 ≤ j := by have := a.jm;omega
  have kp : 0 < K := by have := a.pp.pos;unfold K;positivity
  have lb : L ≤ b := far
  have lq : l ≤ q := max_le a.pq low
  have bd := cap_q a.pb.pos j6 lb qb high kp a.qp.pos (linear_region a) curve
  have qh : q ≤ h := le_min high (by unfold s;omega)
  obtain ⟨hb,_,ha⟩ := outer_square a.pb.pos j6 kp a.qp.pos (linear_region a)
  have b1 : 2^k ≤ (K*y)^4 := ha.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left K high) _)
  have b2 : L^(j-4) ≤ (K*y)^2 := (Nat.pow_le_pow_left lb _).trans
    (hb.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left K high) _))
  change (decide ((K*y)^4 < 2^k) || decide ((K*y)^2 < L^(j-4)) ||
    segment l (h+1-l) fun i =>
      i%2 != 1 || farCheck j X Y V ((j*(X*(1+2*i))+Y*(1+i)-1)/(G*i-I)+1) i)=true at test
  rw [decide_eq_false (not_lt.mpr b1),decide_eq_false (not_lt.mpr b2),
    Bool.false_or,Bool.false_or] at test
  have t := segment_ok test lq (by omega)
  have odd := a.qp.eq_two_or_odd.resolve_left (by have := a.p3;have := a.pq;omega)
  rw [eq] at no
  simp only [odd,bne_self_eq_false,no,Bool.false_or,Bool.false_eq_true] at t

lemma farP_false {k b j p q : ℕ} (a : TwoLinear k b j p q) (far : 2*(k+1)<b)
    (test : farP k j p=true) : False := by
  let L := 2*(k+1)+1
  let K := 48*(k+1)*(j+1)*p
  let X := (k*2^(k+1)+1)*(1+2*p)
  let Y := (2^(k+1)-1)*(1+p)
  let V := 4*(k+1)*(j+1)*2^(k+1)*p
  let G := V-(2*(j+1)*X+Y)
  let H := 2*X*j+Y
  let I := X*(j+1)+Y
  let y := (H+I)/G+1
  obtain ⟨gp,iq,hb,bd,e⟩ := linear_border a
  obtain ⟨⟨lowB,lowQ⟩,m,bc,qc⟩ := corner a.pb.pos a.qp.pos gp iq hb bd
  have cap : 2^k ≤ (K*y^2)^4 := outer_k a m
  have odd := a.pp.eq_two_or_odd.resolve_left (by have := a.p3;omega)
  have parity : (j%16 == 6 && p%4 != 1)=false := by
    by_cases h : j%16=6
    · simp [(a.six.mp h).1]
    simp [h]
  change (p%2 != 1 || (j%16 == 6 && p%4 != 1) || !(screened p) ||
    G == 0 || decide ((K*y^2)^4 < 2^k) ||
    (farB k j K X Y V H G y L && farQ k j p K X Y V I G y L))=true at test
  have ng : G ≠ 0 := gp.ne'
  rw [odd,bne_self_eq_false,parity,screened_prime a.pp,
    beq_eq_false_iff_ne.mpr ng,decide_eq_false (not_lt.mpr cap)] at test
  simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true_iff] at test
  obtain ⟨nb,nq⟩ := farCheck_false a
  rcases le_total b q with h|h
  · rw [min_eq_left h] at m
    exact farB_false a far lowB m (bc h) nb test.1
  rw [min_eq_right h] at m
  exact farQ_false a far lowQ m h (qc h) e nq test.2

lemma farRow_false {k b j p q : ℕ} (a : TwoLinear k b j p q) (far : 2*(k+1)<b)
    (test : farRow k j=true) : False := by
  let L := 2*(k+1)+1
  let P := 3*(k+1)
  let K := 48*(k+1)*(j+1)*P
  have pp : p ≤ P := far_p a far
  have pref : (decide (2*(j+1)*(1+6*(k+1)) ≤ 2^k) &&
      decide ((K*(yLimit k j)^2)^4 < 2^k))=false := by
    by_cases t : 2*(j+1)*(1+6*(k+1)) ≤ 2^k
    · obtain ⟨gp,iq,hb,bd,_⟩ := linear_border a
      have m := (corner a.pb.pos a.qp.pos gp iq hb bd).2.1
      have bound : 2^k ≤ (K*(yLimit k j)^2)^4 := (outer_k a (m.trans (limit_y pp t gp))).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pp)) _)
      rw [decide_eq_false (not_lt.mpr bound),Bool.and_false]
    rw [decide_eq_false t,Bool.false_and]
  have jlim : L^(j-8) ≤ K^4 := outer_j a far
  change (decide (K^4 < L^(j-8)) || (decide (2*(j+1)*(1+6*(k+1)) ≤ 2^k) &&
    decide ((K*(yLimit k j)^2)^4 < 2^k)) ||
    intervalTest (k/2+1) (P+1-(k/2+1)) (farP k j))=true at test
  rw [decide_eq_false (not_lt.mpr jlim),pref,Bool.false_or,Bool.false_or] at test
  have pl := (below_axes a).2
  exact farP_false a far (interval_ok test (m:=p) (by omega) (by omega))

lemma single_support {s : Finset ℕ} {e : ℕ → ℕ} (hs : s.card = 4) (two : 2 ∈ s)
    (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
    (elim : ∀ {k b j p q : ℕ}, TwoLinear k b j p q → False) :
    ((s.erase 2).filter fun r => e r = 1).card ≤ 1 := by
  by_contra! h
  let t := s.erase 2
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp h
  have pq' (x y : ℕ) (u : x ∈ t) (v : y ∈ t) (ux : e x = 1) (vy : e y = 1)
      (xy : x < y) : False := by
    have ct : t.card=3 := by rw [show t=s.erase 2 by rfl,card_erase_of_mem two,hs]
    have vy' := mem_erase.mpr ⟨xy.ne',v⟩
    have card : ((t.erase x).erase y).card=1 := by
      rw [card_erase_of_mem vy',card_erase_of_mem u,ct]
    obtain ⟨b,hb⟩ := card_eq_one.mp card
    have m : b ∈ t := mem_of_mem_erase (mem_of_mem_erase (by rw [hb];simp :
      b ∈ (t.erase x).erase y))
    have divs (r : ℕ) (hr : r ∈ t) : r ∈ s ∧ 3 ≤ r ∧ Nat.Prime r := by
      obtain ⟨r2,rs⟩ := mem_erase.mp hr
      have := (pr _ rs).two_le
      exact ⟨rs,by omega,pr _ rs⟩
    obtain ⟨bs,b3,bp⟩ := divs b m
    obtain ⟨_,x3,xp⟩ := divs x u
    obtain ⟨_,_,yp⟩ := divs y v
    apply elim (linear_source hs two pr he eq (he _ two) (he _ bs) b3 x3 xy bp xp yp ?_)
    intro f
    rw [← mul_prod_erase _ _ two]
    change f 2 (e 2) * (∏ i ∈ t, f i (e i)) = _
    rw [← mul_prod_erase _ _ u,← mul_prod_erase _ _ vy',hb,prod_singleton,ux,vy]
    ring
  obtain ⟨pm,pe⟩ := mem_filter.mp hp
  obtain ⟨qm,qe⟩ := mem_filter.mp hq
  rcases pq.lt_or_gt with h|h
  · exact pq' _ _ pm qm pe qe h
  exact pq' _ _ qm pm qe pe h

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma linear_far_impossible {k b j p q : ℕ} (a : TwoLinear k b j p q) (far : 2*(k+1)<b) :
    False := by
  have n := a.kpBound
  have k1 := a.kp
  have m := a.jpBound
  have e := a.jm
  have mem : k ∈ List.range' 1 839 := List.mem_range'.mpr ⟨k-1,by omega,by omega⟩
  have test := List.all_eq_true.mp farAll k mem
  have t := interval_ok test (m:=j/8) (by omega) (by omega)
  change farRow k (6+8*(j/8))=true at t
  rw [show 6+8*(j/8)=j by omega] at t
  exact farRow_false a far t

theorem two_linear_impossible {k b j p q : ℕ} (a : TwoLinear k b j p q) : False := by
  rcases le_or_gt b (2*(k+1)) with h|h
  · exact linear_near_impossible a h
  exact linear_far_impossible a h

theorem noTwoLinear {n : ℕ} (hn : 0 < n) (two : 2 ∣ n) (hs : n.primeFactors.card=4)
    (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    ((n.primeFactors.erase 2).filter fun r => n.factorization r = 1).card ≤ 1 := by
  obtain ⟨m,pr,he,h⟩ := dyadic_inputs hn two ha
  exact single_support hs m pr he h two_linear_impossible

end EvenFour245212

/- Uniform bounds on the middle odd prime, including the case b = k+1. -/

namespace EvenFour245212
open Finset

lemma center_gap_mul {k D W G M J L : ℕ} (kp : 0 < k)
    (jp : 3*J ≤ 2*D) (kl : 10 ≤ k) (ll : 4 ≤ L)
    (gl : W ≤ G) (eq : k*M+G=(k+1)*(J*W)) :
    60*((k*D+1)*M*L+(D-1)*G)+D*L*W ≤ 60*((k+1)*D*(J*W))*L := by
  have t : 15*(k+1)*J ≤ 11*k*D := by
    linarith only [Nat.mul_le_mul_right J kl,Nat.mul_le_mul_left k jp]
  have low : 60*((k+1)*J*W*L + k*(D-1)*G) + k*D*L*W ≤ 60*((k*D+1)*L*G) := by
    have d : 4*(D-1) ≤ D*L := by linarith only [Nat.mul_le_mul_left D ll,Nat.sub_le D 1]
    linarith only [Nat.mul_le_mul_right (L*W) t,Nat.mul_le_mul_right (k*G) d,
      Nat.mul_le_mul_left (k*D*L) gl,Nat.zero_le (L*G)]
  apply Nat.le_of_mul_le_mul_left _ kp
  linarith only [congrArg (fun z : ℕ => z*((k*D+1)*L)) eq,low]

lemma center_bound {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (kl : 10 ≤ k) (be : b=k+1)
    (small : 2^k*b^j*p^i*q^f < 2^4096) : p < 120*(k+1)*(j+1) := by
  subst b
  let D := 2^(k+1)
  have jl : j < 1362 := by
    have g : 2^(k+3*j) < 2^4096 := by
      rw [pow_add,pow_mul]
      exact (Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left (by omega : 2^3 ≤ k+1) j)).trans_lt
        (((Nat.le_mul_of_pos_right _ (pow_pos a.pp.pos i)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos a.qp.pos f))).trans_lt small)
    have h : k+3*j < 4096 := lt_of_not_ge (fun z =>
      g.not_ge (Nat.pow_le_pow_right (by decide) z))
    omega
  have jl' : 3*(j+1) ≤ 2*D := by
    have t : 2^11 ≤ D := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have w := (telescoping a.pb.two_le j).2
  rw [Nat.add_sub_cancel] at w
  have ih := a.ip
  have fh := a.fp
  have ll : 4 ≤ (i+1)*(f+1) :=
    Nat.mul_le_mul (by omega : 2 ≤ i+1) (by omega : 2 ≤ f+1)
  have g := center_gap_mul a.kp jl' kl ll (coarse a.pb.two_le a.jp).2.1.le w
  have b := (two_barriers a).2.2
  dsimp only [firstZ,firstM,firstG,scale] at b
  rw [(fast_exact a.pb.two_le).1,(fast_exact a.pb.two_le).2] at b
  apply Nat.lt_of_mul_lt_mul_left (a:=D*((i+1)*(f+1))*(k+1)^j)
  unfold D at g ⊢
  linarith only [Nat.mul_le_mul_right p g,b]

lemma tiny_high_cutoff {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (kb : k ≤ 9) (high : k+2 ≤ b) : p < 2^10 := by
  by_contra! h
  let D := 2^(k+1)
  let P := (2:ℕ)^10
  have kp := a.kp
  have low : 2*(k+1) ≤ D := by
    unfold D
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self)
  have allow : 9*(D-1)*(k+2-1) ≤ 25*(k*D+1) := by
    rw [show k+2-1=k+1 by omega]
    linarith only [Nat.mul_le_mul_right (k+1) (Nat.sub_le D 1),
      Nat.mul_le_mul_right D kp,Nat.zero_le D]
  have w := first_ratio a (by omega : 2 ≤ k+2) high (by decide : 6 ≤ 2^10) h
    (by decide : 6 ≤ 2^10) (h.trans a.pq.le) allow
  rw [show k+2-1=k+1 by omega] at w
  have wide : 4*(k+2) ≤ 3*D := by omega
  have small : 8*(k+1)^2 < P :=
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (show k+1 ≤ 10 by omega) 2)).trans_lt (by decide)
  have pos : 0 < P*D := by unfold D P; positivity
  have alg : (P-1)*(P-1)+2*P=P^2+1 := by decide
  change (k+1)*D*(k+1)*(P-1)*(P-1) ≤ (k*D+1)*(k+2)*P*P at w
  linarith only [Nat.mul_lt_mul_of_pos_right small pos, Nat.mul_le_mul_right (P^2) wide,
    w,congrArg (fun z : ℕ => D*(k+1)^2*z) alg,Nat.zero_le (D*(k+1)^2)]

def prefixPass (k b j R : ℕ) :=
  let A := firstM k b j
  let B := firstG k b j
  let C := firstZ k b j
  let m := max 4 (B/(C-A)+1)
  decide (C ≤ A ∨ 2*C*m+(A*m+B)*R ≤ C*m*R)

lemma prefix_pass {k b j p i q f R : ℕ} (a : OrderedFour k b j p i q f)
    (test : prefixPass k b j R = true) : p < R := by
  let A := firstM k b j
  let B := firstG k b j
  let C := firstZ k b j
  let L := (i+1)*(f+1)
  let m := max 4 (B/(C-A)+1)
  obtain ⟨small,low,high⟩ := two_barriers a
  change A < C at small
  change A*L+B < C*L at low
  change C*L*p < (A*L+B)*p+2*C*L at high
  have t : 2*C*m+(A*m+B)*R ≤ C*m*R :=
    Or.resolve_left (of_decide_eq_true test) (not_le_of_gt small)
  have ih := a.ip
  have fh := a.fp
  have m0 : 0 < m := (by decide : 0 < 4).trans_le (le_max_left _ _)
  have ml : m ≤ L := by
    refine max_le (Nat.mul_le_mul (by omega : 2 ≤ i+1) (by omega : 2 ≤ f+1)) ?_
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < C-A)).mpr
    rw [Nat.mul_sub]
    rw [mul_comm L C,mul_comm L A]
    omega
  by_contra! h
  have d : 2*C*m+(A*m+B)*p ≤ C*m*p := by
    have e : A*m+B ≤ C*m := by
      by_contra! bad
      have j0 : 0 < C*m := Nat.mul_pos ((Nat.zero_le A).trans_lt small) m0
      linarith only [t,Nat.mul_le_mul_right R bad.le,j0]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    linarith only [t,Nat.mul_le_mul_right u e]
  linarith only [Nat.mul_le_mul_right L d,Nat.mul_lt_mul_of_pos_right high m0,
    Nat.mul_le_mul_right (B*p) ml]

lemma center_length {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (be : b=k+1) : j < 2^(k+1) := by
  subst b
  let M := moment (k+1) (j+1)
  let G := geom (k+1) (j+1)
  let W := (k+1)^j
  let D := 2^(k+1)
  have kp := a.kp
  have wp : 0 < W := pow_pos (Nat.succ_pos k) j
  have c := (two_barriers a).1
  dsimp only [firstZ,firstM] at c
  rw [(fast_exact a.pb.two_le).1] at c
  change (k*D+1)*M < (k+1)*D*((j+1)*W) at c
  obtain ⟨g,m⟩ := telescoping a.pb.two_le j
  rw [Nat.add_sub_cancel] at g m
  change k*G+1=(k+1)*W at g
  change k*M+G=(k+1)*((j+1)*W) at m
  have low : (k+1)*((j+1)*W) < (k*D+1)*G := by
    linarith only [c,congrArg (fun z : ℕ => z*(k*D+1)) m,Nat.mul_lt_mul_of_pos_left c kp]
  have cutoff : k*(j+1) < k*D+1 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=(k+1)*W)
    linarith only [Nat.mul_lt_mul_of_pos_left low kp,congrArg (fun z : ℕ => z*(k*D+1)) g,
      Nat.zero_le (k*D+1)]
  by_contra! h
  change D ≤ j at h
  linarith only [cutoff,Nat.mul_le_mul_left k h,kp]

def lowPrefix (b : ℕ) :=
  intervalTest b (min b (50-b)) fun k =>
    intervalTest 1 (b+1) fun j => prefixPass k b j (2^35)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
lemma low_table : intervalTest 3 47 lowPrefix = true := by decide +kernel

lemma low_bound {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (kb : k < 50) (bl : b ≤ k) : p < 2^35 := by
  have b3 := a.b3
  have hl := length_rule a
  have h := lower_power a
  have t := interval_ok low_table b3 (by omega)
  unfold lowPrefix at t
  have u := interval_ok t bl (by omega)
  have jl := (Nat.le_mul_of_pos_left j (by omega : 0 < k+1-b)).trans hl
  have row := interval_ok (m:=j) u a.jp (by omega)
  exact prefix_pass a row

def tinyCenter (k : ℕ) :=
  intervalTest 1 (2^(k+1)-1) fun j => prefixPass k (k+1) j (2^30)

lemma tiny_table : tinyCenter 2=true ∧ tinyCenter 4=true ∧ tinyCenter 6=true := by
  decide +kernel

lemma tiny_center {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (kb : k < 10) (be : b=k+1) : p < 2^30 := by
  subst b
  have hp := a.pb
  have lo : 2 ≤ k := by have := a.b3;omega
  have h : tinyCenter k = true := by
    interval_cases k
    · exact tiny_table.1
    · exact False.elim ((by decide : ¬ Nat.Prime 4) hp)
    · exact tiny_table.2.1
    · exact False.elim ((by decide : ¬ Nat.Prime 6) hp)
    · exact tiny_table.2.2
    · exact False.elim ((by decide : ¬ Nat.Prime 8) hp)
    · exact False.elim ((by decide : ¬ Nat.Prime 9) hp)
    exact False.elim ((by decide : ¬ Nat.Prime 10) hp)
  unfold tinyCenter at h
  have g := center_length a rfl
  have row := interval_ok (m:=j) h a.jp (by omega)
  exact prefix_pass a row

end EvenFour245212

/- Combine the height, exponent, parity and prime bounds for every ordered support. -/

namespace EvenFour245212
open Finset

lemma row_caps {k b j p i q f : ℕ} (a : OrderedFour k b j p i q f)
    (kb : k < 2058) (small : 2^k*b^j*p^i*q^f < 2^4096)
    (short : min j (min i f) ≤ 30)
    (ji : 3 ≤ j+i) (jf : 3 ≤ j+f) (if0 : 3 ≤ i+f)
    (quart : 50 ≤ k → b ≤ k+1 → p < 8*(k+1)*b^3) :
    k < 2058 ∧ k < 2*b ∧ b ≤ max 1024 (3*k) ∧
    j < 4096 ∧ i < 4096 ∧ f < 4096 ∧ min j (min i f) ≤ 30 ∧
    3 ≤ j+i ∧ 3 ≤ j+f ∧ 3 ≤ i+f ∧ (k+1-b)*j ≤ b+1 ∧
    (b ≤ k → p < if k < 50 then 2^35 else 8*(k+1)*b^3) ∧
    (b = k+1 → p < if k < 10 then 2^30 else 120*(k+1)*(j+1)) ∧
    (k+2 ≤ b → p < if k < 10 then 2^10 else 4*(k+1)^2) ∧
    let extra (x e : ℕ) := if Odd e then padicValNat 2 (x+1)-1 else 0
    let U := extra b j+extra p i+extra q f
    let E := padicValNat 2 (j+2)+padicValNat 2 (i+2)+padicValNat 2 (f+2)
    let L := k+1+padicValNat 2 (k+1)
    3+min L U ≤ E ∧ (L≠U → E=3+min L U) ∧ (L=U → 3+U<E) := by
  have b3 := a.b3
  have bp := a.bp
  have pq := a.pq
  have bl : b ≤ max 1024 (3*k) := by
    by_cases h : 10 ≤ k
    · exact (triple_bound a h).trans (le_max_right _ _)
    by_cases hi : k+2 ≤ b
    · have := tiny_high_cutoff a (by omega) hi
      omega
    omega
  have bj := pow_pos a.pb.pos j
  have pi := pow_pos a.pp.pos i
  have qf := pow_pos a.qp.pos f
  have two := Nat.two_pow_pos k
  have bound {x t : ℕ} (h : 2 ≤ x) (le : x^t ≤ 2^k*b^j*p^i*q^f) : t < 4096 :=
    lt_of_not_ge fun y => small.not_ge (((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) y).trans
      (Nat.pow_le_pow_left h t)).trans le)
  have jl := bound a.pb.two_le (((Nat.le_mul_of_pos_left _ two).trans
    (Nat.le_mul_of_pos_right _ pi)).trans (Nat.le_mul_of_pos_right _ qf) : b^j ≤ _)
  have il := bound a.pp.two_le ((Nat.le_mul_of_pos_left _ (Nat.mul_pos two bj)).trans
    (Nat.le_mul_of_pos_right _ qf) : p^i ≤ _)
  have fl := bound a.qp.two_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos two bj) pi) : q^f ≤ _)
  refine ⟨kb,lower_power a,bl,jl,il,fl,short,ji,jf,if0,length_rule a,?_,?_,?_,?_⟩
  · intro l
    split
    · exact low_bound a (by omega) l
    exact quart (by omega) (by omega)
  · intro r
    split
    · exact tiny_center a (by omega) r
    exact center_bound a (by omega) r small
  · intro r
    split
    · exact tiny_high_cutoff a (by omega) r
    exact second_from_large a (by omega) r
  exact linear_law a.kp (Nat.odd_iff.mpr (a.pb.eq_two_or_odd.resolve_left (by omega)))
    (Nat.odd_iff.mpr (a.pp.eq_two_or_odd.resolve_left (by omega)))
    (Nat.odd_iff.mpr (a.qp.eq_two_or_odd.resolve_left (by omega))) a.eq

lemma small_in_three {s : Finset ℕ} {e : ℕ → ℕ} {b p q : ℕ}
    (hs : s.card = 4) (two : 2 ∈ s)
    (hb : b ∈ s) (hp : p ∈ s) (hq : q ∈ s) (b3 : 3 ≤ b) (bp : b < p) (pq : p < q)
    (short : ∃ t ∈ s.erase 2, e t ≤ 30) :
    min (e b) (min (e p) (e q)) ≤ 30 := by
  have same : ({2,b,p,q} : Finset ℕ)=s := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> assumption
    rw [hs]
    simp [show 2 ≠ b by omega,show 2 ≠ p by omega,show 2 ≠ q by omega,
      bp.ne,pq.ne,show b≠q by omega]
  obtain ⟨t,t0,te⟩ := short
  rw [← same] at t0
  simp only [mem_erase,mem_insert,mem_singleton] at t0
  rcases t0.2 with rfl|rfl|rfl|rfl <;> omega

lemma sum_floor {s : Finset ℕ} {e : ℕ → ℕ} {x y : ℕ}
    (h : ((s.erase 2).filter fun r => e r = 1).card ≤ 1)
    (u : x ∈ s) (v : y ∈ s) (a : 3 ≤ x) (xy : x < y)
    (i : 0 < e x) (j : 0 < e y) : 3 ≤ e x+e y := by
  by_contra! low
  have two := Finset.card_le_one.mp h
  have eq := two (b:=y) (a:=x) (by simp [u,show x≠2 by omega,show e x=1 by omega])
    (by simp [v,show y≠2 by omega,show e y=1 by omega])
  omega

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem finite_parameters : ∀ n : ℕ, 0 < n → 2 ∣ n → n.primeFactors.card=4 →
  OeisA245212.a n = (σ 1 n : ℤ) →
  ∀ b ∈ n.primeFactors, ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors,
  3 ≤ b → b < p → p < q →
  (∀ z : ℕ → ℕ, (∏ x ∈ n.primeFactors, z x) = z 2*z b*z p*z q) →
  let k := n.factorization 2
  let j := n.factorization b
  let i := n.factorization p
  let f := n.factorization q
  n < 2^4096 ∧ k < 2058 ∧ k < 2*b ∧ b ≤ max 1024 (3*k) ∧
  j < 4096 ∧ i < 4096 ∧ f < 4096 ∧ min j (min i f) ≤ 30 ∧
  3 ≤ j+i ∧ 3 ≤ j+f ∧ 3 ≤ i+f ∧ (k+1-b)*j ≤ b+1 ∧
  (b ≤ k → p < if k < 50 then 2^35 else 8*(k+1)*b^3) ∧
  (b = k+1 → p < if k < 10 then 2^30 else 120*(k+1)*(j+1)) ∧
  (k+2 ≤ b → p < if k < 10 then 2^10 else 4*(k+1)^2) ∧
  let extra (x e : ℕ) := if Odd e then padicValNat 2 (x+1)-1 else 0
  let U := extra b j+extra p i+extra q f
  let E := padicValNat 2 (j+2)+padicValNat 2 (i+2)+padicValNat 2 (f+2)
  let L := k+1+padicValNat 2 (k+1)
  3+min L U ≤ E ∧ (L≠U → E=3+min L U) ∧ (L=U → 3+U<E) := by
  intro n hn two hs ha b hb p hp q hq b3 bp pq sel k j i f
  obtain ⟨v,pr,he,h⟩ := dyadic_inputs hn two ha
  have a := data_source hs v pr he h hb hp hq b3 bp pq sel
  have d := sharp_source hs v pr he h hb hp hq b3 bp pq sel
  have ht := height4096 hn two hs ha
  have e := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [sel] at e
  have sm := e.symm.trans_lt ht.1
  have cut := noTwoLinear hn two hs ha
  have short := min_thirty hn two hs ha
  have m := small_in_three hs v hb hp hq b3 bp pq short
  have ji := sum_floor cut hb hp b3 bp (he b hb) (he p hp)
  have jf := sum_floor cut hb hq b3 (bp.trans pq) (he b hb) (he q hq)
  have df := sum_floor cut hp hq (b3.trans bp.le) pq (he p hp) (he q hq)
  refine ⟨ht.1,row_caps a.a ht.2 sm m ji jf df ?_⟩
  intro kl bl
  exact (quartic_middle d kl (sm.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))).1 bl

end EvenFour245212

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H2_R3_H3_R1_H2_R1.H1 := EvenFour245212.finite_parameters
