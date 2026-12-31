import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3
-- Credit: @a458312

/-!
Prime-power bounds for the odd branch of A245212 with no factor of three.

Write M(p,h) = sum (j+1)p^j and G(p,h) = sum p^j for 0 <= j < h.
The equation becomes an identity between a sum of products and twice
the product of h*p^(h-1), where h = e+1 for each prime power p^e.
All four cases retain a nonzero remainder test at every prime and
a recursion on the distinct prime powers in increasing order.

* H1 has just three supports of size seven. The divisor count lies
  between 54 billion and 2^58, with sharper lower bounds at 29 and 31.
* H2 has eight primes. The first seven are in seven short ranges.
  The last prime is at most 2^18816. Beyond 743 the first seven
  belong to just four lists, and beyond 2^294 to just three.
* H3 has at least nine primes. Marking the first seven in advance
  bounds the product of the prime powers in terms of the count alone.
  For nine primes this case uses at most 1,400,832 binary digits.
* H4 captures exact equality at an intermediate cutoff. A prime p
  divides its own h, the initial segment contains at least seven
  primes, and all later primes are at least p^h. For nine primes,
  two successive carries force the final prime to have exponent one.
  There must then be at least 7,632,000,000,002 binary digits.

The fixed-count estimates and local identities build on work in
https://github.com/lefttosolve2/open-math-agents/pull/401677 and
https://github.com/lefttosolve2/open-math-agents/pull/401332 .
For related finiteness results for restricted supports see
Yi Yu, https://aixiv.online/abs/2612.02176 .
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma tau_product {n : ℕ} (hn : n ≠ 0) :
    σ 0 n = ∏ p ∈ n.primeFactors, (n.factorization p+1) := by
  simp [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]

/- Sort implicit bounds without choosing any order among equal values. -/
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

/- Clear all denominators before propagating the local errors. -/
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

/- Single-factor gaps at an exact cutoff control the largest exponent. -/
lemma lift_gain {a b x y c d : ℕ} (ha : x ≤ a)
    (h : x+y < a+b) (hm : d ≤ c) (hd : 0 < d) :
    c*x+d*y < c*a+d*b := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hm
  rw [hu]
  linarith only [Nat.mul_lt_mul_of_pos_left h hd,Nat.mul_le_mul_left u ha]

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

/- Uniform bounds on the exponents and the product. -/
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

/- Finiteness for solutions with a bounded number of distinct prime divisors. -/
lemma odd_factor {n : ℕ} (hn : 0 < n) (h : ¬∃ k : ℕ, n=2^k) :
    ∃ p ∈ n.primeFactors, 3 ≤ p := by
  by_contra no
  apply h
  refine ⟨∑ p ∈ n.primeFactors, n.factorization p,?_⟩
  rw [← Finset.prod_pow_eq_pow_sum]
  have z : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  apply z.symm.trans
  refine prod_congr rfl fun p hp => ?_
  have ph := (Nat.prime_of_mem_primeFactors hp).two_le
  have nh : ¬ 3 ≤ p := fun w => no ⟨p,hp,w⟩
  rw [show p=2 by omega]

-- Local bounds and errors after clearing denominators.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma local_facts :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    let numer (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then p*((e+1)*(p-1)-1)
      else moment p (e+1)
    let numerG (p e t : ℕ) :=
      if t ≤ p then 1
      else if t ≤ p^e then p*(p-1)
      else geom p (e+1)
    let denom (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then (e+1)*(p-1)^2
      else scale p e
    let close (u v c t : ℕ) : Prop :=
      u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c
    (∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
        (p-1)*geom p (e+1) + 1 = p*p^e ∧
        (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e) ∧
    (∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
        0 < scale p e) ∧
    (∀ {p e : ℕ} (_hp : 2 ≤ p) (_he : 0 < e),
        scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e) ∧
    (∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
        (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
        (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e) ∧
    (∀ {p e : ℕ} (_hp : 2 ≤ p) (_he : 0 < e) (t : ℕ),
        close (moment p (e+1)*denom p e t) (numer p e t*scale p e)
          (moment p (e+1)*denom p e t) t ∧
        close (geom p (e+1)*denom p e t) (numerG p e t*scale p e)
          (scale p e*denom p e t) t) ∧
    (∀ (s : Finset ℕ) (a b p x y d : ℕ → ℕ) (t : ℕ)
        (_hp : ∀ i ∈ s, 0 < p i)
        (_h : ∀ i ∈ s, close (a i*d i) (x i*p i) (a i*d i) t ∧
          close (b i*d i) (y i*p i) (p i*d i) t)
        (_he : (∏ i ∈ s, a i)+(∏ i ∈ s, b i) = 2*(∏ i ∈ s, p i))
        (_hne : (∏ i ∈ s, x i)+(∏ i ∈ s, y i) ≠ 2*(∏ i ∈ s, d i)),
        t ≤ 3*s.card*(∏ i ∈ s, d i)) ∧
    (∀ {p : ℕ} (_hp : 2 ≤ p) (e t : ℕ),
        denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1))) ∧
    (∀ {p e t : ℕ} (_hp : 2 ≤ p) (_he : 0 < e) (_ht : t ≤ p),
        numer p e t*scale p e < moment p (e+1)*denom p e t ∧
        numerG p e t*scale p e < geom p (e+1)*denom p e t) ∧
    (∀ {p e t : ℕ} (_hp : 2 ≤ p) (_he : 0 < e)
        (_hn : ¬ (p < t ∧ t ≤ p^e)),
        numer p e t * scale p e ≤ moment p (e+1)*denom p e t ∧
        numerG p e t * scale p e ≤ geom p (e+1)*denom p e t) ∧
    (∀ {p : ℕ} (_hp : 2 ≤ p) (e t : ℕ),
        0 < denom p e t) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let close (u v c t : ℕ) : Prop :=
    u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c

  -- The two telescoping identities also underlie LastDivisor.identities.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbad75bd9108519e917624c8a24d87c542f54638/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean
  have telescoping {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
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

  have scale_pos {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 0 < scale p e := by
    unfold scale
    positivity

  have coarse {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) :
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

  have closed {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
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

  have close_self {u c t : ℕ} (h : u ≤ c) : close u u c t :=
    ⟨h,h,by omega,by omega⟩

  have close_direct {u v c t : ℕ} (h : v ≤ u) (b : u ≤ c)
      (a : t*u ≤ t*v+c) : close u v c t :=
    ⟨b,h.trans b,a,by have := Nat.mul_le_mul_left t h; omega⟩

  have close_flip {u v c t : ℕ} (a : close u v c t) : close v u c t :=
    ⟨a.2.1,a.1,a.2.2.2,a.2.2.1⟩

  have tail {p t a b d c : ℕ} (hp : 2 ≤ p) (ht : t ≤ p)
      (h : (p-1)*a ≤ p*b) (ha : b ≤ a) (hc : a ≤ c) :
      close (a*d) (b*d) (c*d) t := by
    apply close_direct (Nat.mul_le_mul_right d ha) (Nat.mul_le_mul_right d hc)
    have hc' : (p-1)*a+a = p*a := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ p by omega)]
    have he : t*a ≤ t*b+c := by
      have m := Nat.mul_le_mul_right (a-b) ht
      have eq := Nat.sub_add_cancel ha
      linarith only [m,h,hc,hc',congrArg (fun z : ℕ => t*z) eq,congrArg (fun z : ℕ => p*z) eq]
    linarith only [Nat.mul_le_mul_right d he]

  have approx_big {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p) :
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

  have approx_small {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p^e) :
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
      apply close_direct (by omega) le_rfl
      have h : t*(e+1) ≤ scale p e := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ ht
      have b := Nat.mul_le_mul_left (moment p (e+1)) one
      linarith only [a,h,b,congrArg (fun z : ℕ => t*z) eq]
    · have eq : p*(p-1)*scale p e =
          geom p (e+1)*((e+1)*(p-1)^2) + (p-1)*(e+1) := by
        unfold scale
        linarith only [congrArg (fun z : ℕ => z*(e+1)) cb]
      apply close_flip
      apply close_direct (by omega)
      · rw [mul_comm (p*(p-1))]
        exact Nat.mul_le_mul_left _ bound'
      · have h := Nat.mul_le_mul_right ((p-1)*(e+1)) ht
        have g := Nat.mul_le_mul_left (scale p e) ((show p-1 ≤ p*(p-1) from
          Nat.le_mul_of_pos_left _ (by omega)).trans bound')
        unfold scale at eq g ⊢
        linarith only [h,g,congrArg (fun z : ℕ => t*z) eq]

  have local_estimate {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) (t : ℕ) :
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
    exact ⟨close_self le_rfl, close_self (Nat.mul_le_mul_right _ (coarse hp he).2.2)⟩

  have product_estimate (s : Finset ℕ) (a b p x y d : ℕ → ℕ) (t : ℕ)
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

  have upper_denom {p : ℕ} (hp : 2 ≤ p) (e t : ℕ) :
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

  have top_strict {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p) :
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

  have no_middle {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e)
      (hn : ¬ (p < t ∧ t ≤ p^e)) :
      numer p e t * scale p e ≤ moment p (e+1)*denom p e t ∧
      numerG p e t * scale p e ≤ geom p (e+1)*denom p e t := by
    by_cases ht : t ≤ p
    · have a := top_strict hp he ht
      exact ⟨a.1.le,a.2.le⟩
    have ng : ¬ t ≤ p^e := fun h => hn ⟨lt_of_not_ge ht,h⟩
    simp [numer,numerG,denom,ht,ng]

  have dm_pos {p : ℕ} (hp : 2 ≤ p) (e t : ℕ) : 0 < denom p e t := by
    have : 0 < p-1 := by omega
    unfold denom
    split
    · exact Nat.succ_pos _
    split
    · positivity
    exact scale_pos hp _

  exact ⟨@telescoping,@scale_pos,@coarse,@closed,@local_estimate,@product_estimate,@upper_denom,@top_strict,@no_middle,@dm_pos⟩

-- Classification of a cutoff where the approximation is exact.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma exact_cut :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    let numer (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then p*((e+1)*(p-1)-1)
      else moment p (e+1)
    let numerG (p e t : ℕ) :=
      if t ≤ p then 1
      else if t ≤ p^e then p*(p-1)
      else geom p (e+1)
    let denom (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then (e+1)*(p-1)^2
      else scale p e
    let _close (u v c t : ℕ) : Prop :=
      u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c
    let realW (e : ℕ → ℕ) (t i : ℕ) := moment i (e i+1)*denom i (e i) t
    let realG (e : ℕ → ℕ) (t i : ℕ) := geom i (e i+1)*denom i (e i) t
    let nearW (e : ℕ → ℕ) (t i : ℕ) := numer i (e i) t*scale i (e i)
    let nearG (e : ℕ → ℕ) (t i : ℕ) := numerG i (e i) t*scale i (e i)
    let middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)
    let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
      (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))
    let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
      (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
        2*(∏ i ∈ s, denom i (e i) t)
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i) (_he : ∀ i ∈ s, 0 < e i)
        (_oddFactor : ∃ i ∈ s, 3 ≤ i) (_ht : ∃ i ∈ s, t ≤ i^(e i)) (_eq : exactSum s e) (_h : saturated s e t),
        ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ p ≤ e p+1 ∧
          (∀ i ∈ s.erase p, e i+1 < p ∧ ¬ middle e t i) ∧
          (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t)) ∧
    (∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
        e * geom p (e+1) < moment p (e+1)) ∧
    (∀ {p : ℕ} (_hp : 2 ≤ p) (e t : ℕ),
        0 < numerG p e t ∧ e * numerG p e t ≤ numer p e t ∧
        (e * numerG p e t = numer p e t → p=2 ∧ p<t ∧ t≤p^e)) ∧
    (∀ {e : ℕ → ℕ} {t i : ℕ} (_hi : 2 ≤ i) (_hm : middle e t i),
        realW e t i = nearW e t i + (e i+1) ∧
        realG e t i + (i-1)*(e i+1) = nearG e t i) ∧
    (∀ {e : ℕ → ℕ} {t i : ℕ} (_hm : middle e t i),
        nearW e t i = (e i+1)*i^(e i+1)*((e i+1)*(i-1)-1) ∧
        nearG e t i = (e i+1)*i^(e i+1)*(i-1)) ∧
    (∀ {e : ℕ → ℕ} {t i : ℕ} (_hi : 2 ≤ i),
        0 < nearG e t i ∧ e i * nearG e t i ≤ nearW e t i ∧
        (e i * nearG e t i = nearW e t i → i=2 ∧ middle e t i)) ∧
    (∀ {e : ℕ → ℕ} {t i : ℕ} (_hi : 2 ≤ i) (_he : 0 < e i),
        nearW e t i ≤ realW e t i) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
        (_eq : exactSum s e) (_h : saturated s e t),
        (∏ i ∈ s, nearW e t i)+(∏ i ∈ s, nearG e t i) =
        (∏ i ∈ s, realW e t i)+(∏ i ∈ s, realG e t i)) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i) (_he : ∀ i ∈ s, 0 < e i)
        (_oddFactor : ∃ i ∈ s, 3 ≤ i) (_ht : ∃ i ∈ s, t ≤ i^(e i)) (_eq : exactSum s e) (_h : saturated s e t),
        ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ (∀ i ∈ s, middle e t i → i ≤ e p+1) ∧
          (∀ i ∈ s.erase p, e i+1 < p) ∧
          (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t)) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t p q : ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
        (_pi : 2 ≤ p) (_qi : 2 ≤ q) (_ep : 0 < e p) (_eq : 0 < e q)
        (_hm : ∀ i ∈ s, middle e t i → i ≤ e p+1)
        (_g : nearW e t p * nearW e t q + nearG e t p * nearG e t q <
          realW e t p * realW e t q + realG e t p * realG e t q),
        nearW e t p * (nearW e t q * ∏ i ∈ s, nearW e t i) +
          nearG e t p * (nearG e t q * ∏ i ∈ s, nearG e t i) <
        realW e t p * (realW e t q * ∏ i ∈ s, realW e t i) +
          realG e t p * (realG e t q * ∏ i ∈ s, realG e t i)) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let close (u v c t : ℕ) : Prop :=
    u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c
  let realW (e : ℕ → ℕ) (t i : ℕ) := moment i (e i+1)*denom i (e i) t
  let realG (e : ℕ → ℕ) (t i : ℕ) := geom i (e i+1)*denom i (e i) t
  let nearW (e : ℕ → ℕ) (t i : ℕ) := numer i (e i) t*scale i (e i)
  let nearG (e : ℕ → ℕ) (t i : ℕ) := numerG i (e i) t*scale i (e i)
  let middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
    (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
      2*(∏ i ∈ s, denom i (e i) t)

  obtain ⟨telescoping,scale_pos,coarse,closed,local_estimate,product_estimate,upper_denom,top_strict,no_middle,dm_pos⟩ :
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          (p-1)*geom p (e+1) + 1 = p*p^e ∧
          (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          0 < scale p e) ∧
      (∀ {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e),
          scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
          (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e) ∧
      (∀ {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) (t : ℕ),
          close (moment p (e+1)*denom p e t) (numer p e t*scale p e)
            (moment p (e+1)*denom p e t) t ∧
          close (geom p (e+1)*denom p e t) (numerG p e t*scale p e)
            (scale p e*denom p e t) t) ∧
      (∀ (s : Finset ℕ) (a b p x y d : ℕ → ℕ) (t : ℕ)
          (hp : ∀ i ∈ s, 0 < p i)
          (h : ∀ i ∈ s, close (a i*d i) (x i*p i) (a i*d i) t ∧
            close (b i*d i) (y i*p i) (p i*d i) t)
          (he : (∏ i ∈ s, a i)+(∏ i ∈ s, b i) = 2*(∏ i ∈ s, p i))
          (hne : (∏ i ∈ s, x i)+(∏ i ∈ s, y i) ≠ 2*(∏ i ∈ s, d i)),
          t ≤ 3*s.card*(∏ i ∈ s, d i)) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e t : ℕ),
          denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1))) ∧
      (∀ {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p),
          numer p e t*scale p e < moment p (e+1)*denom p e t ∧
          numerG p e t*scale p e < geom p (e+1)*denom p e t) ∧
      (∀ {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e)
          (hn : ¬ (p < t ∧ t ≤ p^e)),
          numer p e t * scale p e ≤ moment p (e+1)*denom p e t ∧
          numerG p e t * scale p e ≤ geom p (e+1)*denom p e t) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e t : ℕ),
          0 < denom p e t) := local_facts

  have ratio_real {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
      e * geom p (e+1) < moment p (e+1) := by
    obtain ⟨hb,ha⟩ := telescoping hp e
    have z : geom p (e+1) < p*p^e := by
      have := Nat.le_mul_of_pos_left (geom p (e+1)) (show 0 < p-1 by omega)
      omega
    apply Nat.lt_of_mul_lt_mul_left (a := p-1)
    unfold scale at ha
    linarith only [ha,z,congrArg (fun u : ℕ => e*u) hb,Nat.zero_le e]

  have ratio_near {p : ℕ} (hp : 2 ≤ p) (e t : ℕ) :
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

  have corrections {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (hm : middle e t i) :
      realW e t i = nearW e t i + (e i+1) ∧
      realG e t i + (i-1)*(e i+1) = nearG e t i := by
    obtain ⟨hw,hg⟩ := closed hi (e i)
    unfold realW nearW realG nearG
    simp only [denom,numer,numerG,scale,if_neg (not_le.mpr hm.1),if_pos hm.2]
    constructor
    · linarith only [congrArg (fun z : ℕ => z*(e i+1)) hw]
    · linarith only [congrArg (fun z : ℕ => z*(e i+1)) hg]

  have mid_geometry {e : ℕ → ℕ} {t i : ℕ} (hm : middle e t i) :
      nearW e t i = (e i+1)*i^(e i+1)*((e i+1)*(i-1)-1) ∧
      nearG e t i = (e i+1)*i^(e i+1)*(i-1) := by
    simp only [nearW,nearG,numer,numerG,scale,if_neg (not_le.mpr hm.1),if_pos hm.2,pow_succ i]
    constructor <;> ring

  have near_ratio {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) :
      0 < nearG e t i ∧ e i * nearG e t i ≤ nearW e t i ∧
      (e i * nearG e t i = nearW e t i → i=2 ∧ middle e t i) := by
    obtain ⟨hg,h,h'⟩ := ratio_near hi (e i) t
    unfold nearG nearW
    rw [← mul_assoc (e i) (numerG i (e i) t) (scale i (e i))]
    exact ⟨Nat.mul_pos hg (scale_pos hi _),Nat.mul_le_mul_right _ h,
      fun z => h' (Nat.eq_of_mul_eq_mul_right (scale_pos hi _) z)⟩

  have real_ratio {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (he : 0 < e i) :
      0 < realG e t i ∧ e i * realG e t i < realW e t i := by
    have he' := (coarse hi he).2.1
    unfold realG realW
    rw [← mul_assoc]
    exact ⟨Nat.mul_pos (lt_trans (by positivity) he') (dm_pos hi _ _),
      Nat.mul_lt_mul_of_pos_right (ratio_real hi _) (dm_pos hi _ _)⟩

  have monoW {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (he : 0 < e i) :
      nearW e t i ≤ realW e t i :=
    (local_estimate hi he t).1.2.1

  have near_le {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (he : 0 < e i) :
      nearG e t i ≤ nearW e t i :=
    le_trans (Nat.le_mul_of_pos_left _ he) (near_ratio hi).2.1

  have real_le {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (he : 0 < e i) :
      realG e t i ≤ realW e t i :=
    le_trans (Nat.le_mul_of_pos_left _ he) (real_ratio hi he).2.le

  have compensated {e : ℕ → ℕ} {t i k : ℕ} (hi : 2 ≤ i) (he : 0 < e i)
      (h : middle e t i → i-1 ≤ k) :
      k*nearW e t i+nearG e t i ≤ k*realW e t i+realG e t i := by
    by_cases hm : middle e t i
    · obtain ⟨hw,hg⟩ := corrections hi hm
      rw [hw,mul_add,← hg]
      have := Nat.mul_le_mul_right (e i+1) (h hm)
      omega
    obtain ⟨hx,hy⟩ := no_middle hi he hm
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) hy

  have compensated_prod {s : Finset ℕ} {e : ℕ → ℕ} {t k : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (h : ∀ i ∈ s, middle e t i → i-1 ≤ k) :
      k*(∏ i ∈ s, nearW e t i)+(∏ i ∈ s, nearG e t i) ≤
      k*(∏ i ∈ s, realW e t i)+(∏ i ∈ s, realG e t i) := by
    apply chain
    intro i hi
    exact ⟨monoW (hp i hi) (he i hi),near_le (hp i hi) (he i hi),
      real_le (hp i hi) (he i hi),compensated (hp i hi) (he i hi) (h i hi)⟩

  have prod_monoW {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) :
      (∏ i ∈ s, nearW e t i) ≤ ∏ i ∈ s, realW e t i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => monoW (hp i hi) (he i hi)

  have prod_strictW {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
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

  have prod_dominates {s : Finset ℕ} {e : ℕ → ℕ} {t i : ℕ}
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

  have balanced {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (eq : exactSum s e) (h : saturated s e t) :
      (∏ i ∈ s, nearW e t i)+(∏ i ∈ s, nearG e t i) =
      (∏ i ∈ s, realW e t i)+(∏ i ∈ s, realG e t i) := by
    unfold exactSum at eq
    unfold saturated at h
    simp only [nearW,nearG,realW,realG,prod_mul_distrib,← add_mul,eq,h]
    ring

  have largest {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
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

  have some_middle {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t) :
      ∃ i ∈ s, middle e t i := by
    by_contra hn
    have g : (∏ i ∈ s, nearG e t i) ≤ ∏ i ∈ s, realG e t i :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi =>
        (no_middle (hp i hi) (he i hi) (fun z => hn ⟨i,hi,z⟩)).2
    exact (Nat.add_lt_add_of_lt_of_le (prod_strictW hp he ht) g).ne (balanced eq h)

  have after_one {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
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

  have driver_middle {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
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

  have negative {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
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

  have driver {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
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

  have pair_gain {e : ℕ → ℕ} {t p q : ℕ} (hp : 3 ≤ p) (hq : 2 ≤ q)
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

  have pair_compare {s : Finset ℕ} {e : ℕ → ℕ} {t p q : ℕ}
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

  /- An exact cut can cross just one prime power. Its exponent is strictly largest. -/
  have unique_middle {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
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

  exact ⟨@unique_middle,@ratio_real,@ratio_near,@corrections,@mid_geometry,@near_ratio,@monoW,@balanced,@driver,@pair_compare⟩

-- At the first exact cutoff, bound all exponents using only the preceding powers.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma thresholds :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    let numer (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then p*((e+1)*(p-1)-1)
      else moment p (e+1)
    let numerG (p e t : ℕ) :=
      if t ≤ p then 1
      else if t ≤ p^e then p*(p-1)
      else geom p (e+1)
    let denom (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then (e+1)*(p-1)^2
      else scale p e
    let _close (u v c t : ℕ) : Prop :=
      u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c
    let _realW (e : ℕ → ℕ) (t i : ℕ) := moment i (e i+1)*denom i (e i) t
    let _realG (e : ℕ → ℕ) (t i : ℕ) := geom i (e i+1)*denom i (e i) t
    let _nearW (e : ℕ → ℕ) (t i : ℕ) := numer i (e i) t*scale i (e i)
    let _nearG (e : ℕ → ℕ) (t i : ℕ) := numerG i (e i) t*scale i (e i)
    let middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)
    let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
      (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))
    let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
      (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
        2*(∏ i ∈ s, denom i (e i) t)
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {k u : ℕ} (_hk : 0 < k)
        (_hp : ∀ i ∈ s, 2 ≤ i) (_h : ∀ t < u, t ≤ k * ∏ i ∈ s, denom i (e i) t),
        k * (∏ i ∈ s, denom i (e i) u) ≤
          (k * ∏ i ∈ s, (e i+1))^(6^s.card) ∧
        (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
          (k * ∏ i ∈ s, (e i+1))^(6^s.card)) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
        (_eq : exactSum s e) (_h : ¬ saturated s e t),
        t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t)) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {u : ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i) (_hs : 0 < s.card)
        (_eq : exactSum s e) (_hr : ∀ t < u, ¬ saturated s e t),
        (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
          (3*s.card * ∏ i ∈ s, (e i+1))^(6^s.card)) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i) (_he : ∀ i ∈ s, 0 < e i)
        (_oddFactor : ∃ i ∈ s, 3 ≤ i) (_ht : ∃ i ∈ s, t ≤ i^(e i)) (_eq : exactSum s e) (_h : saturated s e t),
        let m := s.filter (fun i => i^(e i) < t)
        let k := 3*s.card*(∏ i ∈ m, (e i+1))
        ∃ p ∈ s, middle e t p ∧ p ≤ e p+1 ∧
          (∀ i ∈ s, e i+1 ≤ e p+1) ∧ e p+1 ≤ k^((6^s.card+1)*6^s.card)) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let close (u v c t : ℕ) : Prop :=
    u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c
  let realW (e : ℕ → ℕ) (t i : ℕ) := moment i (e i+1)*denom i (e i) t
  let realG (e : ℕ → ℕ) (t i : ℕ) := geom i (e i+1)*denom i (e i) t
  let nearW (e : ℕ → ℕ) (t i : ℕ) := numer i (e i) t*scale i (e i)
  let nearG (e : ℕ → ℕ) (t i : ℕ) := numerG i (e i) t*scale i (e i)
  let middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
    (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
      2*(∏ i ∈ s, denom i (e i) t)

  obtain ⟨telescoping,scale_pos,coarse,closed,local_estimate,product_estimate,upper_denom,top_strict,no_middle,dm_pos⟩ :
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          (p-1)*geom p (e+1) + 1 = p*p^e ∧
          (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          0 < scale p e) ∧
      (∀ {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e),
          scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
          (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e) ∧
      (∀ {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) (t : ℕ),
          close (moment p (e+1)*denom p e t) (numer p e t*scale p e)
            (moment p (e+1)*denom p e t) t ∧
          close (geom p (e+1)*denom p e t) (numerG p e t*scale p e)
            (scale p e*denom p e t) t) ∧
      (∀ (s : Finset ℕ) (a b p x y d : ℕ → ℕ) (t : ℕ)
          (hp : ∀ i ∈ s, 0 < p i)
          (h : ∀ i ∈ s, close (a i*d i) (x i*p i) (a i*d i) t ∧
            close (b i*d i) (y i*p i) (p i*d i) t)
          (he : (∏ i ∈ s, a i)+(∏ i ∈ s, b i) = 2*(∏ i ∈ s, p i))
          (hne : (∏ i ∈ s, x i)+(∏ i ∈ s, y i) ≠ 2*(∏ i ∈ s, d i)),
          t ≤ 3*s.card*(∏ i ∈ s, d i)) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e t : ℕ),
          denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1))) ∧
      (∀ {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p),
          numer p e t*scale p e < moment p (e+1)*denom p e t ∧
          numerG p e t*scale p e < geom p (e+1)*denom p e t) ∧
      (∀ {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e)
          (hn : ¬ (p < t ∧ t ≤ p^e)),
          numer p e t * scale p e ≤ moment p (e+1)*denom p e t ∧
          numerG p e t * scale p e ≤ geom p (e+1)*denom p e t) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e t : ℕ),
          0 < denom p e t) := local_facts

  have unique_middle : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t),
      ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ p ≤ e p+1 ∧
        (∀ i ∈ s.erase p, e i+1 < p ∧ ¬ middle e t i) ∧
        (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t) := exact_cut.1

  have monoW {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (he : 0 < e i) :
      nearW e t i ≤ realW e t i :=
    (local_estimate hi he t).1.2.1

  have prod_monoW {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) :
      (∏ i ∈ s, nearW e t i) ≤ ∏ i ∈ s, realW e t i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => monoW (hp i hi) (he i hi)

  have one_threshold {s : Finset ℕ} {e : ℕ → ℕ} {B b u : ℕ}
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

  have up_to {s : Finset ℕ} {e : ℕ → ℕ} {k u : ℕ} (hk : 0 < k)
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

  /- A single product never overshoots, so every smaller threshold has a strict gap. -/
  have one_product {s : Finset ℕ} {e : ℕ → ℕ} {B b u : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) (hb : 0 < b)
      (hl : b*(∏ i ∈ s, moment i (e i+1)) < B*(∏ i ∈ s, scale i (e i)))
      (hu : B ≤ 2*b)
      (hq : u*(B*(∏ i ∈ s, scale i (e i))) ≤
        u*(b*(∏ i ∈ s, moment i (e i+1))) + 3*b*(∏ i ∈ s, scale i (e i))) :
      u ≤ ((2*s.card+3)*b*(∏ i ∈ s, (e i+1)))^(6^s.card) := by
    have all := one_threshold hp he hl hu hq
    have z := up_to (u := u) (k := (2*s.card+3)*b) (by positivity) hp
      (fun t l => all t l.le)
    exact (all u le_rfl).trans z.1

  have ordinary {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (eq : exactSum s e) (h : ¬ saturated s e t) :
      t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t) :=
    product_estimate s (fun i => moment i (e i+1)) (fun i => geom i (e i+1))
      (fun i => scale i (e i)) (fun i => numer i (e i) t) (fun i => numerG i (e i) t) _
      t (fun i hi => scale_pos (hp i hi) _) (fun i hi => local_estimate (hp i hi) (he i hi) _) eq h

  have prefix_size {s : Finset ℕ} {e : ℕ → ℕ} {u : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) (hs : 0 < s.card)
      (eq : exactSum s e) (hr : ∀ t < u, ¬ saturated s e t) :
      (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
        (3*s.card * ∏ i ∈ s, (e i+1))^(6^s.card) :=
    (up_to (u := u) (k := 3*s.card) (by positivity) hp
      (fun t lt => ordinary hp he eq (hr t lt))).2

  have indivisible {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (hp : 3 ≤ p) (pp : Nat.Prime p)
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

  have splits {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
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

  have two_levels {m : Finset ℕ} {e : ℕ → ℕ} {p h H : ℕ}
      (hp : 3 ≤ p) (pp : Nat.Prime p) (hh : p ≤ h) (hH : 0 < H)
      (hi : ∀ i ∈ m, 2 ≤ i) (pr : ∀ i ∈ m, Nat.Prime i) (he : ∀ i ∈ m, 0 < e i)
      (hl : ∀ i ∈ m, i ≠ p ∧ e i+1 < p)
      (hneg : (∏ i ∈ m, moment i (e i+1))*H ≤ (p-1)*(∏ i ∈ m, geom i (e i+1)))
      (hs : p*(h*(p-1)-1)*((∏ i ∈ m, moment i (e i+1))*H) +
        p*(p-1)*(∏ i ∈ m, geom i (e i+1)) =
        2*(h*(p-1)^2)*((∏ i ∈ m, scale i (e i))*H)) :
      let k := (2*m.card+3)*(∏ i ∈ m, (e i+1))
      h ≤ k^((6^m.card+1)*6^m.card) := by
    let k := (2*m.card+3)*(∏ i ∈ m, (e i+1))
    have hg : (∏ i ∈ m, geom i (e i+1)) ≤ ∏ i ∈ m, scale i (e i) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i h' => (coarse (hi i h') (he i h')).2.2
    obtain ⟨hl1,hu1,hl2,hu2⟩ :=
      saturated_gaps hp hh hH hneg hg (indivisible hp pp pr hl) hs
    have hp0 : 0 < p := by omega
    have pbd : p ≤ k^(6^m.card) := by
      have z := one_product (e := e) (B := 2) (b := 1) (u := p) hi he (by decide)
        (by simpa only [one_mul] using hl2) (by decide)
        (by simpa only [one_mul,mul_one] using hu2)
      simpa only [k,mul_one] using z
    have hbd := one_product (u := h) hi he hp0 hl1
      (Nat.mul_le_mul_left 2 (Nat.sub_le p 1))
      (hu1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_left p (by decide : 0 < 3))) _))
    apply hbd.trans
    rw [pow_mul,pow_succ]
    apply Nat.pow_le_pow_left
    calc
      _ = p*k := by unfold k; ring
      _ ≤ _ := Nat.mul_le_mul_right k pbd

  have peak {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t) :
      let m := s.filter (fun i => i^(e i) < t)
      let k := 3*s.card*(∏ i ∈ m, (e i+1))
      ∃ p ∈ s, middle e t p ∧ p ≤ e p+1 ∧
        (∀ i ∈ s, e i+1 ≤ e p+1) ∧ e p+1 ≤ k^((6^s.card+1)*6^s.card) := by
    let m := s.filter (fun i => i^(e i) < t)
    obtain ⟨p,pp,p3,mp,hl,hr,hn⟩ := unique_middle hp pr he oddFactor ht eq h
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
    have bd := two_levels (m := m) (e := e) p3 (pr p pp) hl hH
      (fun i hi => hp i (sub i hi)) (fun i hi => pr i (sub i hi))
      (fun i hi => he i (sub i hi)) (fun i hi => ⟨(mem_erase.mp (sm i hi)).1,(hr i (sm i hi)).1⟩)
      hn h
    have lt : m.card < s.card :=
      card_lt_card ⟨filter_subset _ _,fun f => not_lt_of_ge mp.2 (mem_filter.mp (f pp)).2⟩
    have l := Nat.pow_le_pow_right (by decide : 0 < 6) lt.le
    refine ⟨p,pp,mp,hl,highest,bd.trans ?_⟩
    apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
      (show 2*m.card+3 ≤ 3*s.card by omega)) _)
    exact Nat.pow_le_pow_right (Nat.mul_pos (by omega) (prod_pos fun _ _ => Nat.succ_pos _))
      (Nat.mul_le_mul (Nat.add_le_add_right l 1) l)

  exact ⟨@up_to,@ordinary,@prefix_size,@peak⟩

-- This bound also applies to the even solutions outside powers of two.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma general_bound : ∀ {n : ℕ}, 0 < n → (¬∃ k : ℕ, n=2^k) →
    OeisA245212.a n = (σ 1 n : ℤ) →
    let s := n.primeFactors
    let r := s.card
    let e := n.factorization
    let N := 6^r
    let E := (N+1)*N
    let D := r*((1+E*r)*N)*2
    let L := 2*(Nat.log 3 (3*D)+1)*D
    let T := (3*r*L^r)^E
    n ≤ ((3*r+T^T)*T^r)^N ∧ (∀ p ∈ s, e p+1 ≤ T) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let close (u v c t : ℕ) : Prop :=
    u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c
  let realW (e : ℕ → ℕ) (t i : ℕ) := moment i (e i+1)*denom i (e i) t
  let realG (e : ℕ → ℕ) (t i : ℕ) := geom i (e i+1)*denom i (e i) t
  let nearW (e : ℕ → ℕ) (t i : ℕ) := numer i (e i) t*scale i (e i)
  let nearG (e : ℕ → ℕ) (t i : ℕ) := numerG i (e i) t*scale i (e i)
  let middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
    (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
      2*(∏ i ∈ s, denom i (e i) t)
  let horizon (r : ℕ) :=
    let N := 6^r
    let E := (N+1)*N
    let D := r*((1+E*r)*N)*2
    let L := 2*(Nat.log 3 (3*D)+1)*D
    (3*r*L^r)^E
  let ceilingAll (r : ℕ) :=
    let T := horizon r
    ((3*r+T^T)*T^r)^(6^r)

  obtain ⟨telescoping,scale_pos,coarse,closed,local_estimate,product_estimate,upper_denom,top_strict,no_middle,dm_pos⟩ :
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          (p-1)*geom p (e+1) + 1 = p*p^e ∧
          (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          0 < scale p e) ∧
      (∀ {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e),
          scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
          (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e) ∧
      (∀ {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) (t : ℕ),
          close (moment p (e+1)*denom p e t) (numer p e t*scale p e)
            (moment p (e+1)*denom p e t) t ∧
          close (geom p (e+1)*denom p e t) (numerG p e t*scale p e)
            (scale p e*denom p e t) t) ∧
      (∀ (s : Finset ℕ) (a b p x y d : ℕ → ℕ) (t : ℕ)
          (hp : ∀ i ∈ s, 0 < p i)
          (h : ∀ i ∈ s, close (a i*d i) (x i*p i) (a i*d i) t ∧
            close (b i*d i) (y i*p i) (p i*d i) t)
          (he : (∏ i ∈ s, a i)+(∏ i ∈ s, b i) = 2*(∏ i ∈ s, p i))
          (hne : (∏ i ∈ s, x i)+(∏ i ∈ s, y i) ≠ 2*(∏ i ∈ s, d i)),
          t ≤ 3*s.card*(∏ i ∈ s, d i)) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e t : ℕ),
          denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1))) ∧
      (∀ {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p),
          numer p e t*scale p e < moment p (e+1)*denom p e t ∧
          numerG p e t*scale p e < geom p (e+1)*denom p e t) ∧
      (∀ {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e)
          (hn : ¬ (p < t ∧ t ≤ p^e)),
          numer p e t * scale p e ≤ moment p (e+1)*denom p e t ∧
          numerG p e t * scale p e ≤ geom p (e+1)*denom p e t) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e t : ℕ),
          0 < denom p e t) := local_facts

  have unique_middle : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t),
      ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ p ≤ e p+1 ∧
        (∀ i ∈ s.erase p, e i+1 < p ∧ ¬ middle e t i) ∧
        (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t) := exact_cut.1

  obtain ⟨up_to,ordinary,prefix_size,peak⟩ :
      (∀ {s : Finset ℕ} {e : ℕ → ℕ} {k u : ℕ} (hk : 0 < k)
          (hp : ∀ i ∈ s, 2 ≤ i) (h : ∀ t < u, t ≤ k * ∏ i ∈ s, denom i (e i) t),
          k * (∏ i ∈ s, denom i (e i) u) ≤
            (k * ∏ i ∈ s, (e i+1))^(6^s.card) ∧
          (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
            (k * ∏ i ∈ s, (e i+1))^(6^s.card)) ∧
      (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
          (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
          (eq : exactSum s e) (h : ¬ saturated s e t),
          t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t)) ∧
      (∀ {s : Finset ℕ} {e : ℕ → ℕ} {u : ℕ}
          (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) (hs : 0 < s.card)
          (eq : exactSum s e) (hr : ∀ t < u, ¬ saturated s e t),
          (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
            (3*s.card * ∏ i ∈ s, (e i+1))^(6^s.card)) ∧
      (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
          (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
          (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t),
          let m := s.filter (fun i => i^(e i) < t)
          let k := 3*s.card*(∏ i ∈ m, (e i+1))
          ∃ p ∈ s, middle e t p ∧ p ≤ e p+1 ∧
            (∀ i ∈ s, e i+1 ≤ e p+1) ∧ e p+1 ≤ k^((6^s.card+1)*6^s.card)) := thresholds

  have moment_product {n : ℕ} (hn : n ≠ 0) :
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

  have sigma_product {n : ℕ} (hn : n ≠ 0) :
      σ 1 n = ∏ p ∈ n.primeFactors, geom p (n.factorization p+1) := by
    simp only [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
      mul_one,geom]

  -- The proper divisor split is also used in the parent reduction, a_eq_sigma_iff.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb74912043ce2329f3881289b7e88fd0ea7bb917/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.lean
  have identity {n : ℕ} (hn : n ≠ 0) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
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

  have product_scale {n : ℕ} (hn : n ≠ 0) :
      (∏ p ∈ n.primeFactors, scale p (n.factorization p)) = n*σ 0 n := by
    have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    simp only [scale,prod_mul_distrib,hn',← tau_product hn,mul_comm]

  have eventually_exact {s : Finset ℕ} {e : ℕ → ℕ}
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

  have first_exact {s : Finset ℕ} {e : ℕ → ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (hs : 0 < s.card) (oddFactor : ∃ i ∈ s, 3 ≤ i) (eq : exactSum s e) :
      ∃ m ⊆ s, (∏ i ∈ m, i^(e i)) ≤
          (3*s.card*(∏ i ∈ s, (e i+1)))^(6^s.card) ∧
        ∀ i ∈ s, e i+1 ≤ (3*s.card*(∏ j ∈ m, (e j+1)))^((6^s.card+1)*6^s.card) := by
    classical
    have ev := eventually_exact hp he hs eq
    let t := Nat.find ev
    have h : saturated s e t := Nat.find_spec ev
    refine ⟨s.filter (fun i => i^(e i) < t),filter_subset _ _,
      prefix_size hp he hs eq (fun _ lt => Nat.find_min ev lt),?_⟩
    by_cases ht : ∃ i ∈ s, t ≤ i^(e i)
    · obtain ⟨p,_,_,_,highest,bd⟩ := peak hp pr he oddFactor ht eq h
      exact fun i hi => (highest i hi).trans bd
    have full : s.filter (fun i => i^(e i) < t) = s :=
      filter_true_of_mem fun i hi => lt_of_not_ge (fun z => ht ⟨i,hi,z⟩)
    rw [full]
    intro i hi
    have hi' : e i+1 ≤ ∏ j ∈ s, (e j+1) :=
      Nat.le_of_dvd (tau_pos s e) (dvd_prod_of_mem _ hi)
    have hk : 0 < 3*s.card := by positivity
    have eh : 1 ≤ (6^s.card+1)*6^s.card := by
      exact Nat.mul_pos (Nat.succ_pos _) (by positivity)
    have pk := Nat.mul_pos hk (tau_pos s e)
    exact (hi'.trans (Nat.le_mul_of_pos_left _ hk)).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right pk eh)

  have uniform {s : Finset ℕ} {e : ℕ → ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (hs : 0 < s.card) (oddFactor : ∃ i ∈ s, 3 ≤ i) (eq : exactSum s e) :
      ∀ i ∈ s, e i+1 ≤ horizon s.card := by
    obtain ⟨m,sub,h₁,h₂⟩ := first_exact hp pr he hs oddFactor eq
    let r := s.card
    let N := 6^r
    let E := (N+1)*N
    let G := (1+E*r)*N
    let M := ∏ i ∈ m, i^(e i)
    let d := ∏ i ∈ m, (e i+1)
    let k := 3*r*d
    have hr : 0 < r := hs
    have hk : 3*r ≤ k := Nat.le_mul_of_pos_right _ (tau_pos m e)
    have hg : 0 < G := by unfold G N; positivity
    have h₃ : (∏ i ∈ s, (e i+1)) ≤ k^(E*r) := by
      rw [pow_mul]
      exact tau_of_max h₂
    have small : M ≤ k^G := by
      apply h₁.trans
      unfold G
      rw [pow_mul,pow_add,pow_one]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul hk h₃) _
    have hp' (i : ℕ) (hi : i ∈ m) := hp i (sub hi)
    have small' : d ≤ (Nat.log 2 M+1)^r := partial_tau hp' (card_le_card sub)
    have log := log_product (prod_power_pos hp') hr hg small' small
    intro i hi
    exact (h₂ i hi).trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (small'.trans (Nat.pow_le_pow_left log _))) _)

  have all_cuts {s : Finset ℕ} {e : ℕ → ℕ} {T : ℕ}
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

  have support_bound {s : Finset ℕ} {e : ℕ → ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (hs : 0 < s.card) (oddFactor : ∃ i ∈ s, 3 ≤ i) (eq : exactSum s e) :
      (∏ i ∈ s, i^(e i)) ≤ ceilingAll s.card :=
    all_cuts hp pr he hs oddFactor eq (uniform hp pr he hs oddFactor eq)

  /- Every solution outside the powers of two is bounded in terms of ω(n) alone. -/
  have bounds {n : ℕ} (hn : 0 < n) (h : ¬∃ k : ℕ, n=2^k)
      (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
      n ≤ ceilingAll n.primeFactors.card ∧
      ∀ p ∈ n.primeFactors, n.factorization p+1 ≤ horizon n.primeFactors.card := by
    have oddFactor := odd_factor hn h
    obtain ⟨q,hq,_⟩ := odd_factor hn h
    have hs := Finset.card_pos.mpr (show n.primeFactors.Nonempty from ⟨q,hq⟩)
    have heq := identity hn.ne' ha
    rw [← tau_product hn.ne',mul_assoc,← product_scale hn.ne'] at heq
    have pr (i : ℕ) (hi : i ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors hi
    have hp (i : ℕ) (hi : i ∈ n.primeFactors) := (pr i hi).two_le
    have he (i : ℕ) (hi : i ∈ n.primeFactors) : 0 < n.factorization i :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (show i ∈ n.factorization.support from by simpa only [Nat.support_factorization] using hi))
    have b := support_bound hp pr he hs oddFactor heq
    have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
    rw [hn'] at b
    exact ⟨b,uniform hp pr he hs oddFactor heq⟩

  intro n hn h ha
  exact bounds hn h ha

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

lemma product_omit (s : Finset ℕ) {p : ℕ} (hp : p ∈ s)
    (u v w : ℕ → ℕ) (c : ℕ) (hc : c ≤ ∏ i ∈ s.erase p, w i) (h : ∀ i ∈ s, w i*u i ≤ v i) :
    c*(∏ i ∈ s, u i)*v p ≤ u p*(∏ i ∈ s, v i) := by
  have b : (∏ i ∈ s.erase p, w i*u i) ≤ (∏ i ∈ s.erase p, v i) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => h i (mem_of_mem_erase hi)
  rw [prod_mul_distrib] at b
  have d := (Nat.mul_le_mul_right _ hc).trans b
  rw [← mul_prod_erase s u hp,← mul_prod_erase s v hp]
  linarith only [Nat.mul_le_mul_left (u p*v p) d]

lemma high_deficit_core {A B P r f c p z a b : ℕ} (hz : 0 < P)
    (h : 2*P ≤ A+B) (he : a+b=p*z) (h₁ : f*A*(p*z) ≤ a*(r*P))
    (h₂ : c*(f*B)*(p*z) ≤ (p-1)*b*(r*P)) :
    r*(c-(p-1))*b ≤ c*(r-2*f)*p*z := by
  by_cases hc : c ≤ p-1
  · rw [Nat.sub_eq_zero_of_le hc,mul_zero,zero_mul]
    exact Nat.zero_le _
  have g : c*(2*f)*p*z + r*(c-(p-1))*b ≤ c*r*p*z := by
    apply Nat.le_of_mul_le_mul_right _ hz
    have q := Nat.sub_add_cancel (le_of_not_ge hc)
    linarith only [Nat.mul_le_mul_left c h₁,h₂,Nat.mul_le_mul_left (c*f*(p*z)) h,
      congrArg (fun x : ℕ => c*(r*P)*x) he,congrArg (fun x : ℕ => (r*P)*x*b) q]
  have u := Nat.mul_le_mul_left c (show r ≤ r-2*f+2*f by omega)
  linarith only [g,Nat.mul_le_mul_right (p*z) u]

lemma high_deficit (s : Finset ℕ) {p : ℕ} (hp : p ∈ s) (a b z w : ℕ → ℕ)
    {c : ℕ} (hc : c ≤ ∏ i ∈ s.erase p, w i)
    (h : ∀ i ∈ s, 0 < z i ∧ (i-1)*a i+b i=i*z i ∧ w i*((i-1)*b i) ≤ i*z i)
    (e : 2*(∏ i ∈ s, z i) ≤ (∏ i ∈ s, a i)+(∏ i ∈ s, b i)) :
    (∏ i ∈ s, i)*(c-(p-1))*b p ≤
      c*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1)))*p*z p := by
  have left := product_omit s hp (fun i => (i-1)*a i) (fun i => i*z i) (fun _ => 1) 1 (by simp)
    fun i hi => by rw [one_mul]; have u := (h i hi).2.1; omega
  have right := product_omit s hp (fun i => (i-1)*b i) (fun i => i*z i) w c hc
    fun i hi => (h i hi).2.2
  simp only [one_mul,prod_mul_distrib] at left right
  exact high_deficit_core (prod_pos fun i hi => (h i hi).1) e
    (h p hp).2.1 left right

lemma pop {s : Finset ℕ} {k : ℕ} (h : s.card = k+1) :
    ∃ (p : ℕ) (u : Finset ℕ), p ∉ u ∧ s = insert p u ∧ u.card = k ∧ ∀ q ∈ u, p < q := by
  obtain ⟨p,hp,hm⟩ := s.exists_min_image (fun x => x) (card_pos.mp (by omega))
  refine ⟨p,s.erase p,notMem_erase _ _,(insert_erase hp).symm,?_,?_⟩
  · rw [card_erase_of_mem hp,h,Nat.add_sub_cancel]
  intro q hq
  obtain ⟨ne,mem⟩ := mem_erase.mp hq
  exact lt_of_le_of_ne (hm q mem) ne.symm

lemma ratio_step {p q : ℕ} (h : 1 ≤ p) (e : p ≤ q) :
    (p-1)*q ≤ (q-1)*p := by
  have hh : 1 ≤ q := h.trans e
  have eq := Nat.sub_add_cancel h
  have eq' := Nat.sub_add_cancel hh
  linarith only [e,congrArg (fun z : ℕ => z*q) eq,congrArg (fun z : ℕ => z*p) eq']

lemma odd_tau {m : Finset ℕ} {e : ℕ → ℕ} {s : ℕ}
    (hp : ∀ i ∈ m, 3 ≤ i) (hs : m.card ≤ s) :
    (∏ i ∈ m, (e i+1)) ≤ (Nat.log 3 (∏ i ∈ m, i^(e i))+1)^s := by
  refine le_trans ?_ (Nat.pow_le_pow_right (Nat.succ_pos _) hs)
  rw [← prod_const]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i hi
  apply Nat.add_le_add_right
  have z : i^(e i) ≤ (∏ j ∈ m, j^(e j)) :=
    Nat.le_of_dvd (prod_power_pos fun i hi => le_trans (by decide : 2 ≤ 3) (hp i hi)) (dvd_prod_of_mem _ hi)
  exact Nat.le_log_of_pow_le (by decide : 1 < 3) ((Nat.pow_le_pow_left (hp i hi) _).trans z)

lemma totient_gap {n : ℕ} (ht : 2*n.totient<n) :
    2*(∏ p ∈ n.primeFactors, (p-1)) < (∏ p ∈ n.primeFactors, p) := by
  have pos : 0 < (∏ p ∈ n.primeFactors, p) := prod_pos fun i hi =>
    (Nat.prime_of_mem_primeFactors hi).pos
  have h := Nat.mul_lt_mul_of_pos_right ht pos
  rw [mul_assoc, Nat.totient_mul_prod_primeFactors, mul_left_comm] at h
  exact Nat.lt_of_mul_lt_mul_left h

lemma ordered_seven {s : Finset ℕ} (h : s.card = 7) :
    ∃ a b c d t u v : ℕ, a < b ∧ b < c ∧ c < d ∧ d < t ∧ t < u ∧ u < v ∧
      s = {a,b,c,d,t,u,v} ∧ (∏ i ∈ s, i) = a*(b*(c*(d*(t*(u*v))))) ∧
      (∏ i ∈ s, (i-1)) = (a-1)*((b-1)*((c-1)*((d-1)*((t-1)*((u-1)*(v-1)))))) := by
  obtain ⟨a,u₁,ha,rfl,h₁,am⟩ := pop (k:=6) h
  obtain ⟨b,u₂,hb,rfl,h₂,bm⟩ := pop (k:=5) h₁
  obtain ⟨c,u₃,hc,rfl,h₃,cm⟩ := pop (k:=4) h₂
  obtain ⟨d,u₄,hd,rfl,h₄,dm⟩ := pop (k:=3) h₃
  obtain ⟨t,u₅,ht,rfl,h₅,tm⟩ := pop (k:=2) h₄
  obtain ⟨u,u₆,hu,rfl,h₆,um⟩ := pop (k:=1) h₅
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp h₆
  refine ⟨a,b,c,d,t,u,v,am _ (mem_insert_self _ _),bm _ (mem_insert_self _ _),
    cm _ (mem_insert_self _ _),dm _ (mem_insert_self _ _),tm _ (mem_insert_self _ _),
    um _ (mem_singleton_self _),rfl,?_,?_⟩ <;>
    rw [prod_insert ha,prod_insert hb,prod_insert hc,prod_insert hd,prod_insert ht,
      prod_insert hu,prod_singleton]

lemma seven_set {s : Finset ℕ} (hs : s.card = 7)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
    (phi : 2 * (∏ p ∈ s, (p-1)) < ∏ p ∈ s, p) :
    ∃ q ∈ ({23,29,31,37} : Finset ℕ), s = {5,7,11,13,17,19,q} := by
  obtain ⟨a,b,c,d,t,u,v,ab,bc,cd,dt,tu,uv,ls,r,f⟩ := ordered_seven hs
  have step (i : ℕ) (hi : i ∈ s) :
      5 ≤ i ∧ (5 < i → 7 ≤ i) ∧ (7 < i → 11 ≤ i) ∧ (11 < i → 13 ≤ i) ∧ (13 < i → 17 ≤ i) ∧
      (17 < i → 19 ≤ i) ∧ (19 < i → 23 ≤ i) ∧ (23 < i → 29 ≤ i) := by
    have hu := pr i hi
    by_cases h : 29 ≤ i
    · omega
    have short : ∀ j : Fin 29, Nat.Prime j.val → 5 ≤ j.val →
        j.val=5 ∨ j.val=7 ∨ j.val=11 ∨ j.val=13 ∨ j.val=17 ∨ j.val=19 ∨ j.val=23 := by decide
    have sn := short ⟨i,by omega⟩ hu.1 hu.2
    dsimp only at sn
    omega
  have ha := step a (by rw [ls]; simp)
  have hb := step b (by rw [ls]; simp)
  have hc := step c (by rw [ls]; simp)
  have hd := step d (by rw [ls]; simp)
  have ht := step t (by rw [ls]; simp)
  have hu := step u (by rw [ls]; simp)
  have hv := step v (by rw [ls]; simp)
  have ga := ha.1
  have gb := hb.2.1 (lt_of_le_of_lt ga ab)
  have gc := hc.2.2.1 (lt_of_le_of_lt gb bc)
  have gd := hd.2.2.2.1 (lt_of_le_of_lt gc cd)
  have gt := ht.2.2.2.2.1 (lt_of_le_of_lt gd dt)
  have gu := hu.2.2.2.2.2.1 (lt_of_le_of_lt gt tu)
  have gv := hv.2.2.2.2.2.2.1 (lt_of_le_of_lt gu uv)
  rw [r,f] at phi
  have bound : u ≤ 19 := by
    by_contra! h
    have gu' := hu.2.2.2.2.2.2.1 h
    have gv' := hv.2.2.2.2.2.2.2 (lt_of_le_of_lt gu' uv)
    have cmp := Nat.mul_le_mul (ratio_step (by decide) ga) (Nat.mul_le_mul (ratio_step (by decide) gb)
      (Nat.mul_le_mul (ratio_step (by decide) gc) (Nat.mul_le_mul (ratio_step (by decide) gd)
        (Nat.mul_le_mul (ratio_step (by decide) gt)
          (Nat.mul_le_mul (ratio_step (by decide) gu') (ratio_step (by decide) gv'))))))
    norm_num only [Nat.reduceSub] at cmp
    have pos := Nat.zero_le ((a-1)*((b-1)*((c-1)*((d-1)*((t-1)*((u-1)*(v-1)))))))
    linarith only [pos,cmp,phi]
  have stu : t=17 := by omega
  have sd : d=13 := by omega
  have sc : c=11 := by omega
  have sb : b=7 := by omega
  have sa : a=5 := by omega
  have su : u=19 := by omega
  rw [sa,sb,sc,sd,stu,su] at phi ls
  have bnd : v < 40 := by omega
  have last : ∀ j : Fin 40, Nat.Prime j.val → 23≤j.val →
      j.val ∈ ({23,29,31,37} : Finset ℕ) := by decide
  exact ⟨v,last ⟨v,bnd⟩ (pr v (by rw [ls]; simp)).1 gv,ls⟩

lemma light_seven {n τ f : ℕ} (hn : 0 < n) (hf : f ≤ 29859840)
    (ht : τ ≤ (Nat.log 3 n+1)^7) (hk : n ≤ (3*7*τ*f^2)^(2^7-1)) :
    n < 3^14000 ∧ 3*7*τ*f^2 ≤ 2^151 := by
  let u := Nat.log 3 n
  have a : 3*7*τ*f^2 ≤ (3*(u+1))^35 := by
    have q : 3*7*f^2 ≤ 3^35 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf 2)).trans (by decide)
    rw [mul_pow,mul_right_comm]
    exact Nat.mul_le_mul q (ht.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))
  have b : 3^u ≤ (3*(u+1))^4445 := by
    have j := hk.trans (Nat.pow_le_pow_left a _)
    rw [← pow_mul,show 35*(2^7-1)=4445 by decide] at j
    exact (Nat.pow_log_le_self _ hn.ne').trans j
  have c : u+1 ≤ 100000 := (log_cut (by decide) b).trans (by decide +kernel)
  have g : 3*7*τ*f^2 ≤ 3^110 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (ht.trans (Nat.pow_le_pow_left c 7)))
      (Nat.pow_le_pow_left hf 2)).trans (by decide)
  have to_log (k : ℕ) (hb : 110*(2^7-1) < k) : n < 3^k := by
    have j := hk.trans (Nat.pow_le_pow_left g _)
    rw [← pow_mul] at j
    exact j.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 3) hb)
  have l := to_log 14000 (by decide)
  have shrink (k : ℕ) (b : n < 3^k) : Nat.log 3 n+1 ≤ k := Nat.log_lt_of_lt_pow hn.ne' b
  have top := shrink 14000 l
  exact ⟨l,(Nat.mul_le_mul (Nat.mul_le_mul_left _ (ht.trans (Nat.pow_le_pow_left top 7)))
    (Nat.pow_le_pow_left hf 2)).trans (by decide)⟩

lemma first_pair {s : Finset ℕ} {a : ℕ → ℕ} {k : ℕ} (hk : 0 < k) (hs : 2 ≤ s.card)
    (h : ∀ i ∈ s, a i ≤ k * ∏ j ∈ s.filter (fun j => a j < a i), a j) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ a i ≤ k ∧ a j ≤ k^2 := by
  obtain ⟨i,hi,mi⟩ := s.exists_min_image a (card_pos.mp (by omega))
  have ne : (s.erase i).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hi]
    omega
  obtain ⟨j,hj,mj⟩ := (s.erase i).exists_min_image a ne
  obtain ⟨hne,hjs⟩ := mem_erase.mp hj
  have empty : s.filter (fun r => a r < a i) = ∅ :=
    filter_eq_empty_iff.mpr fun r hr => not_lt_of_ge (mi r hr)
  have ki := h i hi
  rw [empty,prod_empty,mul_one] at ki
  refine ⟨i,hi,j,hjs,hne.symm,ki,?_⟩
  have bound : (∏ r ∈ s.filter (fun r => a r < a j), a r) ≤ k := by
    by_cases q : a i < a j
    · have eq : s.filter (fun r => a r < a j) = {i} := by
        ext r
        simp only [mem_filter,mem_singleton]
        constructor
        · rintro ⟨hr,lt⟩
          by_contra ng
          exact (not_lt_of_ge (mj r (mem_erase.mpr ⟨ng,hr⟩))) lt
        · rintro rfl
          exact ⟨hi,q⟩
      rw [eq,prod_singleton]
      exact ki
    have em : s.filter (fun r => a r < a j) = ∅ := by
      exact filter_eq_empty_iff.mpr fun r hr z => q ((mi r hr).trans_lt z)
    rw [em,prod_empty]
    exact hk
  rw [_root_.pow_two]
  exact (h j hjs).trans (Nat.mul_le_mul_left _ bound)

lemma scale_both {s : Finset ℕ} {p q x y : ℕ} (u v : ℕ → ℕ)
    (hp : p ∈ s) (hq : q ∈ s) (hn : p ≠ q) (h : ∀ i ∈ s, u i ≤ v i)
    (hx : x * u p ≤ (x - 1) * v p) (hy : y * u q ≤ (y - 1) * v q) :
    x*y*(∏ i ∈ s, u i) ≤ (x-1)*(y-1)*(∏ i ∈ s, v i) := by
  have mq := mem_erase.mpr ⟨hn.symm,hq⟩
  have tail : (∏ i ∈ (s.erase p).erase q, u i) ≤ ∏ i ∈ (s.erase p).erase q, v i :=
    prod_le_prod (fun _ _ => Nat.zero_le _)
      fun i hi => h i (mem_of_mem_erase (mem_of_mem_erase hi))
  rw [← mul_prod_erase s u hp, ← mul_prod_erase s v hp,
    ← mul_prod_erase (s.erase p) u mq, ← mul_prod_erase (s.erase p) v mq]
  linarith only [Nat.mul_le_mul (Nat.mul_le_mul hx hy) tail]

lemma small_weight {p x k e : ℕ} (hp : 1 < p) (b : p^e ≤ k) (t : k < p^(x/p)) :
    p*(e+1) ≤ x := by
  have l : e+1 ≤ x/p := (Nat.pow_lt_pow_iff_right hp).mp (b.trans_lt t)
  exact (Nat.mul_le_mul_left _ l).trans (Nat.mul_div_le x p)

lemma total_rank (s : Finset ℕ) (v : ℕ → ℕ) :
    2 * (∑ i ∈ s, (s.filter fun j => v j < v i).card) + s.card ≤ s.card*s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|hne
    · simp [h0]
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image v hne
    have same (j : ℕ) (hj : j ∈ s) :
        s.filter (fun a => v a < v j) = (s.erase i).filter (fun a => v a < v j) := by
      ext l
      simp only [mem_filter,mem_erase]
      refine ⟨fun z => ⟨⟨?_,z.1⟩,z.2⟩,fun z => ⟨z.1.2,z.2⟩⟩
      intro he
      exact (not_lt.mpr (hmax j hj)) (he ▸ z.2)
    have steps : (∑ j ∈ s.erase i, (s.filter fun a => v a < v j).card) =
        ∑ j ∈ s.erase i, ((s.erase i).filter fun a => v a < v j).card :=
      sum_congr rfl fun j hj => congrArg card (same j (mem_of_mem_erase hj))
    have top := card_filter_le (s.erase i) (fun j => v j < v i)
    have smaller := ih (s.erase i) (erase_ssubset hi)
    have n : s.card = (s.erase i).card+1 := by rw [card_erase_of_mem hi]; have := card_pos.mpr hne; omega
    rw [← add_sum_erase _ _ hi,steps,same i hi,n]
    nlinarith only [smaller,top]

lemma rank_ceiling {s : Finset ℕ} (v : ℕ → ℕ) {k : ℕ} (hp : ∀ i ∈ s, 0 < v i)
    (h : ∀ i ∈ s, v i ≤ k * ∏ j ∈ s.filter (fun j => v j < v i), v j)
    (i : ℕ) (hi : i ∈ s) :
    v i ≤ k^(2^((s.filter fun j => v j < v i).card)) := by
  let r := s.filter (fun j => v j < v i)
  have cut (j : ℕ) (hj : j ∈ r) :
      v j ≤ k * ∏ l ∈ r.filter (fun l => v l < v j), v l := by
    obtain ⟨mj,lt⟩ := mem_filter.mp hj
    have same : r.filter (fun l => v l < v j) = s.filter (fun l => v l < v j) := by
      ext l
      simp only [r,mem_filter]
      exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.trans lt⟩,a.2⟩⟩
    rw [same]
    exact h j mj
  have b := sorted_bound r v (fun _ => 1) k (fun j hj => hp j (mem_filter.mp hj).1)
    fun j hj => by simpa only [pow_one] using cut j hj
  simp only [pow_one,prod_const] at b
  exact (h i hi).trans b

lemma height_product {s : Finset ℕ} {e : ℕ → ℕ} {k : ℕ} (hs : s.card=7)
    (hp : ∀ i ∈ s, 2 ≤ i ∧ i < 32)
    (h : ∀ i ∈ s, i^e i ≤ 2^k * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) :
    (∏ i ∈ s, (e i+1))*(∏ i ∈ s, Nat.log 2 i) ≤ (k+4)^7*2^21 := by
  let v (i : ℕ) := i^e i
  let rank (i : ℕ) := (s.filter fun j => v j < v i).card
  have pos (i : ℕ) (hi : i ∈ s) : 0 < v i := pow_pos (by have := (hp i hi).1; omega) _
  have aux (i : ℕ) (hi : i ∈ s) : (e i+1)*Nat.log 2 i ≤ (k+4)*2^rank i := by
    have large : 0 < i := by have := (hp i hi).1; omega
    have b : i^(e i) ≤ (2^k)^(2^rank i) := rank_ceiling v pos h i hi
    have c := (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 large.ne') (e i)).trans b
    rw [← pow_mul, ← pow_mul] at c
    have u := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp c
    have four : Nat.log 2 i < 5 := Nat.log_lt_of_lt_pow large.ne' (hp i hi).2
    have one : 0 < 2^rank i := by positivity
    rw [add_mul,add_mul,mul_comm (e i),one_mul]
    omega
  have a : (∏ i ∈ s, (e i+1)*Nat.log 2 i) ≤ ∏ i ∈ s, (k+4)*2^rank i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) aux
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,Finset.prod_pow_eq_pow_sum,hs] at a
  have b : 2*(∑ i ∈ s, rank i)+s.card ≤ s.card*s.card := total_rank s v
  rw [hs] at b
  exact a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

lemma small_six {s : Finset ℕ} (hne : s.Nonempty)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (hs : s.card ≤ 6) :
    (2^s.card + 1)*(∏ i ∈ s, i) < 2*2^s.card*(∏ i ∈ s, (i-1)) := by
  let f (i : ℕ) := ([5,7,11,13,17,19] : List ℕ)[i]?.getD 23
  have few : ∀ j : Fin 6, ((range (f j.val)).filter (fun i => Nat.Prime i ∧ 5 ≤ i)).card ≤ j.val := by
    unfold f
    decide +kernel
  have cmp (t : Finset ℕ) (u : ∀ i ∈ t, Nat.Prime i ∧ 5 ≤ i) (ht : t.card ≤ 6) :
      (∏ i ∈ range t.card, (f i-1))*(∏ i ∈ t, i) ≤
      (∏ i ∈ range t.card, f i)*(∏ i ∈ t, (i-1)) := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      rcases t.eq_empty_or_nonempty with h0|ne
      · simp [h0]
      obtain ⟨p,hp,mx⟩ := t.exists_max_image (fun x => x) ne
      let k := (t.erase p).card
      have l : t.card=k+1 := by unfold k; rw [card_erase_of_mem hp]; have := card_pos.mpr ne; omega
      have bd : f k ≤ p := by
        by_contra! h
        have sub : t ⊆ (range (f k)).filter (fun i => Nat.Prime i ∧ 5 ≤ i) :=
          fun i hi => mem_filter.mpr ⟨mem_range.mpr ((mx i hi).trans_lt h),u i hi⟩
        have z : t.card ≤ k := (card_le_card sub).trans (few ⟨k,by omega⟩)
        omega
      have good : ∀ j : Fin 6, 1 ≤ f j.val := by unfold f; decide
      have step := ratio_step (good ⟨k,by omega⟩) bd
      have small := ih (t.erase p) (erase_ssubset hp) (fun i hi => u i (mem_of_mem_erase hi))
        (by change k ≤ 6; omega)
      rw [l,prod_range_succ,prod_range_succ,← mul_prod_erase t (fun i => i) hp,
        ← mul_prod_erase t (fun i => i-1) hp]
      change (f k-1)*p ≤ (p-1)*f k at step
      unfold k at *
      linarith only [Nat.mul_le_mul small step]
  have front : ∀ j : Fin 7, 0 < j.val →
      (2^j.val+1)*(∏ i ∈ range j.val, f i) < 2*2^j.val*(∏ i ∈ range j.val, (f i-1)) := by
    unfold f
    decide +kernel
  have an := cmp s pr hs
  have last : (2^s.card+1)*(∏ i ∈ range s.card, f i) <
      2*2^s.card*(∏ i ∈ range s.card, (f i-1)) :=
    front ⟨s.card,by omega⟩ (card_pos.mpr hne)
  have fpos : 0 < ∏ i ∈ s, (i-1) := prod_pos fun i hi => by have := (pr i hi).2; omega
  suffices (∏ i ∈ range s.card, (f i-1))*((2^s.card+1)*(∏ i ∈ s, i)) <
      (∏ i ∈ range s.card, (f i-1))*(2*2^s.card*(∏ i ∈ s, (i-1))) from Nat.lt_of_mul_lt_mul_left this
  linarith only [Nat.mul_le_mul_left (2^s.card+1) an, Nat.mul_lt_mul_of_pos_right last fpos]

lemma transfer_eight {a b c d t u v r : ℕ} (htop : 2*((a-1)*((b-1)*((c-1)*((d-1)*((t-1)*((u-1)*((v-1)*(r-1)))))))) < (a*(b*(c*(d*(t*(u*(v*r))))))))
    (A B C D T U V R : ℕ)
    (hpos : 1 < A ∧ 1 < B ∧ 1 < C ∧ 1 < D ∧ 1 < T ∧ 1 < U ∧ 1 < V ∧ 1 < R)
    (hA : A ≤ a) (hB : B ≤ b) (hC : C ≤ c) (hD : D ≤ d)
    (hT : T ≤ t) (hU : U ≤ u) (hV : V ≤ v) (hR : R ≤ r) :
    2*((A-1)*((B-1)*((C-1)*((D-1)*((T-1)*((U-1)*((V-1)*(R-1)))))))) < (A*(B*(C*(D*(T*(U*(V*R))))))) := by
  have cmp := (Nat.mul_le_mul (ratio_step (show 1 ≤ A by omega) hA)
      (Nat.mul_le_mul (ratio_step (show 1 ≤ B by omega) hB)
        (Nat.mul_le_mul (ratio_step (show 1 ≤ C by omega) hC)
          (Nat.mul_le_mul (ratio_step (show 1 ≤ D by omega) hD)
            (Nat.mul_le_mul (ratio_step (show 1 ≤ T by omega) hT)
              (Nat.mul_le_mul (ratio_step (show 1 ≤ U by omega) hU)
                (Nat.mul_le_mul (ratio_step (show 1 ≤ V by omega) hV)
                  (ratio_step (show 1 ≤ R by omega) hR))))))))
  have cmp' : ((A-1)*((B-1)*((C-1)*((D-1)*((T-1)*((U-1)*((V-1)*(R-1)))))))) * (a*(b*(c*(d*(t*(u*(v*r))))))) ≤ (A*(B*(C*(D*(T*(U*(V*R))))))) * ((a-1)*((b-1)*((c-1)*((d-1)*((t-1)*((u-1)*((v-1)*(r-1)))))))) := by
    convert cmp using 1 <;> ac_rfl
  have pos : 0 < ((A-1)*((B-1)*((C-1)*((D-1)*((T-1)*((U-1)*((V-1)*(R-1)))))))) := by
    obtain ⟨ha,hb,hc,hd,ht,hu,hv,hr⟩ := hpos
    repeat' first | apply Nat.mul_pos | omega
  have m := (Nat.mul_lt_mul_of_pos_left htop pos).trans_le cmp'
  rw [← mul_assoc,mul_comm _ 2] at m
  exact Nat.lt_of_mul_lt_mul_right m

lemma regular_prime {p : ℕ} (pr : Nat.Prime p) :
    (5 < p → 7 ≤ p) ∧ (7 < p → 11 ≤ p) ∧ (11 < p → 13 ≤ p) ∧
    (13 < p → 17 ≤ p) ∧ (17 < p → 19 ≤ p) ∧ (19 < p → 23 ≤ p) ∧
    (23 < p → 29 ≤ p) ∧ (29 < p → 31 ≤ p) ∧ (31 < p → 37 ≤ p) ∧
    (37 < p → 41 ≤ p) ∧ (41 < p → 43 ≤ p) ∧ (43 < p → 47 ≤ p) ∧
    (47 < p → 53 ≤ p) ∧ (53 < p → 59 ≤ p) ∧ (59 < p → 61 ≤ p) ∧
    (73 < p → 79 ≤ p) := by
  by_cases b : p < 79
  · have all : ∀ i : Fin 79, Nat.Prime i.val →
        (5 < i.val → 7 ≤ i.val) ∧ (7 < i.val → 11 ≤ i.val) ∧ (11 < i.val → 13 ≤ i.val) ∧
        (13 < i.val → 17 ≤ i.val) ∧ (17 < i.val → 19 ≤ i.val) ∧ (19 < i.val → 23 ≤ i.val) ∧
        (23 < i.val → 29 ≤ i.val) ∧ (29 < i.val → 31 ≤ i.val) ∧ (31 < i.val → 37 ≤ i.val) ∧
        (37 < i.val → 41 ≤ i.val) ∧ (41 < i.val → 43 ≤ i.val) ∧ (43 < i.val → 47 ≤ i.val) ∧
        (47 < i.val → 53 ≤ i.val) ∧ (53 < i.val → 59 ≤ i.val) ∧ (59 < i.val → 61 ≤ i.val) ∧
        (73 < i.val → 79 ≤ i.val) := by decide +kernel
    exact all ⟨p,b⟩ pr
  omega

lemma range_eight {a b c d t u v r : ℕ}
    (htop : 2*((a-1)*((b-1)*((c-1)*((d-1)*((t-1)*((u-1)*((v-1)*(r-1)))))))) < (a*(b*(c*(d*(t*(u*(v*r))))))))
    (ga : 5 ≤ a) (pa : Nat.Prime a) (pb : Nat.Prime b) (pc : Nat.Prime c) (pd : Nat.Prime d) (pt : Nat.Prime t) (pu : Nat.Prime u) (pv : Nat.Prime v) (pr : Nat.Prime r)
    (l0 : a < b) (l1 : b < c) (l2 : c < d) (l3 : d < t) (l4 : t < u) (l5 : u < v) (l6 : v < r) :
    a = 5 ∧ b = 7 ∧ c = 11 ∧ 13 ≤ d ∧ d ≤ 17 ∧ 17 ≤ t ∧ t ≤ 19 ∧
    19 ≤ u ∧ u ≤ 31 ∧ 23 ≤ v ∧ v ≤ 73 ∧ (3010 ≤ r → u=19 ∧ v ≤ 37) := by
  have gb := (regular_prime pb).1 (lt_of_le_of_lt ga l0)
  have gc := (regular_prime pc).2.1 (lt_of_le_of_lt gb l1)
  have gd := (regular_prime pd).2.2.1 (lt_of_le_of_lt gc l2)
  have gt := (regular_prime pt).2.2.2.1 (lt_of_le_of_lt gd l3)
  have gu := (regular_prime pu).2.2.2.2.1 (lt_of_le_of_lt gt l4)
  have gv := (regular_prime pv).2.2.2.2.2.1 (lt_of_le_of_lt gu l5)
  have gr := (regular_prime pr).2.2.2.2.2.2.1 (lt_of_le_of_lt gv l6)
  have bc : c ≤ 11 := by
    by_contra! bad
    have wc := (regular_prime pc).2.2.1 bad
    have wd := (regular_prime pd).2.2.2.1 (lt_of_le_of_lt wc l2)
    have wt := (regular_prime pt).2.2.2.2.1 (lt_of_le_of_lt wd l3)
    have wu := (regular_prime pu).2.2.2.2.2.1 (lt_of_le_of_lt wt l4)
    have wv := (regular_prime pv).2.2.2.2.2.2.1 (lt_of_le_of_lt wu l5)
    have wr := (regular_prime pr).2.2.2.2.2.2.2.1 (lt_of_le_of_lt wv l6)
    have z := transfer_eight htop 5 7 13 17 19 23 29 31 (by decide)
      ga gb wc wd wt wu wv wr
    norm_num at z
  have bd : d ≤ 17 := by
    by_contra! bad
    have wd := (regular_prime pd).2.2.2.2.1 bad
    have wt := (regular_prime pt).2.2.2.2.2.1 (lt_of_le_of_lt wd l3)
    have wu := (regular_prime pu).2.2.2.2.2.2.1 (lt_of_le_of_lt wt l4)
    have wv := (regular_prime pv).2.2.2.2.2.2.2.1 (lt_of_le_of_lt wu l5)
    have wr := (regular_prime pr).2.2.2.2.2.2.2.2.1 (lt_of_le_of_lt wv l6)
    have z := transfer_eight htop 5 7 11 19 23 29 31 37 (by decide)
      ga gb gc wd wt wu wv wr
    norm_num at z
  have bt : t ≤ 19 := by
    by_contra! bad
    have wt := (regular_prime pt).2.2.2.2.2.1 bad
    have wu := (regular_prime pu).2.2.2.2.2.2.1 (lt_of_le_of_lt wt l4)
    have wv := (regular_prime pv).2.2.2.2.2.2.2.1 (lt_of_le_of_lt wu l5)
    have wr := (regular_prime pr).2.2.2.2.2.2.2.2.1 (lt_of_le_of_lt wv l6)
    have z := transfer_eight htop 5 7 11 13 23 29 31 37 (by decide)
      ga gb gc gd wt wu wv wr
    norm_num at z
  have bu : u ≤ 31 := by
    by_contra! bad
    have wu := (regular_prime pu).2.2.2.2.2.2.2.2.1 bad
    have wv := (regular_prime pv).2.2.2.2.2.2.2.2.2.1 (lt_of_le_of_lt wu l5)
    have wr := (regular_prime pr).2.2.2.2.2.2.2.2.2.2.1 (lt_of_le_of_lt wv l6)
    have z := transfer_eight htop 5 7 11 13 17 37 41 43 (by decide)
      ga gb gc gd gt wu wv wr
    norm_num at z
  have bv : v ≤ 73 := by
    by_contra! bad
    have wv := (regular_prime pv).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 bad
    have z := transfer_eight htop 5 7 11 13 17 19 79 79 (by decide)
      ga gb gc gd gt gu wv (le_trans wv l6.le)
    norm_num at z
  have ur : 3010 ≤ r → u ≤ 19 := by
    intro lx
    by_contra! bad
    have wu := (regular_prime pu).2.2.2.2.2.1 bad
    have wv := (regular_prime pv).2.2.2.2.2.2.1 (lt_of_le_of_lt wu l5)
    have z := transfer_eight htop 5 7 11 13 17 23 29 3010 (by decide)
      ga gb gc gd gt wu wv lx
    norm_num at z
  have vr : 3010 ≤ r → v ≤ 37 := by
    intro lx
    by_contra! bad
    have wv := (regular_prime pv).2.2.2.2.2.2.2.2.2.1 bad
    have z := transfer_eight htop 5 7 11 13 17 19 41 3010 (by decide)
      ga gb gc gd gt gu wv lx
    norm_num at z
  have bb := (regular_prime pb).2.1
  have ba := (regular_prime pa).1
  omega

lemma split_eight {a b c d t u v r : ℕ}
    (htop : 2*((a-1)*((b-1)*((c-1)*((d-1)*((t-1)*((u-1)*((v-1)*(r-1)))))))) < (a*(b*(c*(d*(t*(u*(v*r))))))))
    (ga : 5 ≤ a) (pa : Nat.Prime a) (pb : Nat.Prime b) (pc : Nat.Prime c) (pd : Nat.Prime d) (pt : Nat.Prime t) (pu : Nat.Prime u) (pv : Nat.Prime v) (pr : Nat.Prime r)
    (l0 : a < b) (l1 : b < c) (l2 : c < d) (l3 : d < t) (l4 : t < u) (l5 : u < v) (l6 : v < r) :
    ((d=13 ∧ t=17 ∧ u=19 ∧ v ≤ 73) ∨
      (d=13 ∧ t=17 ∧ u=23 ∧ v ≤ 53) ∨
      (d=13 ∧ t=17 ∧ u=29 ∧ v ≤ 43) ∨
      (d=13 ∧ t=17 ∧ u=31 ∧ v ≤ 41) ∨
      (d=13 ∧ t=19 ∧ u=23 ∧ v ≤ 43) ∨
      (d=13 ∧ t=19 ∧ u=29 ∧ v ≤ 37) ∨
      (d=17 ∧ t=19 ∧ u=23 ∧ v ≤ 29)) := by
  have gb := (regular_prime pb).1 (lt_of_le_of_lt ga l0)
  have gc := (regular_prime pc).2.1 (lt_of_le_of_lt gb l1)
  have gd := (regular_prime pd).2.2.1 (lt_of_le_of_lt gc l2)
  have gt := (regular_prime pt).2.2.2.1 (lt_of_le_of_lt gd l3)
  have gu := (regular_prime pu).2.2.2.2.1 (lt_of_le_of_lt gt l4)
  have gv := (regular_prime pv).2.2.2.2.2.1 (lt_of_le_of_lt gu l5)
  have gr := (regular_prime pr).2.2.2.2.2.2.1 (lt_of_le_of_lt gv l6)
  have rng := range_eight htop ga pa pb pc pd pt pu pv pr l0 l1 l2 l3 l4 l5 l6
  have v23 : 23 ≤ u → v ≤ 53 := by
    intro wu
    by_contra! bad
    have wv := (regular_prime pv).2.2.2.2.2.2.2.2.2.2.2.2.2.1 bad
    have wr := (regular_prime pr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (lt_of_le_of_lt wv l6)
    have z := transfer_eight htop 5 7 11 13 17 23 59 61 (by decide)
      ga gb gc gd gt wu wv wr
    norm_num at z
  have v29 : 29 ≤ u → v ≤ 43 := by
    intro wu
    by_contra! bad
    have wv := (regular_prime pv).2.2.2.2.2.2.2.2.2.2.2.1 bad
    have wr := (regular_prime pr).2.2.2.2.2.2.2.2.2.2.2.2.1 (lt_of_le_of_lt wv l6)
    have z := transfer_eight htop 5 7 11 13 17 29 47 53 (by decide)
      ga gb gc gd gt wu wv wr
    norm_num at z
  have v31 : 31 ≤ u → v ≤ 41 := by
    intro wu
    by_contra! bad
    have wv := (regular_prime pv).2.2.2.2.2.2.2.2.2.2.1 bad
    have wr := (regular_prime pr).2.2.2.2.2.2.2.2.2.2.2.1 (lt_of_le_of_lt wv l6)
    have z := transfer_eight htop 5 7 11 13 17 31 43 47 (by decide)
      ga gb gc gd gt wu wv wr
    norm_num at z
  have v1923 : 19 ≤ t → 23 ≤ u → v ≤ 43 := by
    intro wt wu
    by_contra! bad
    have wv := (regular_prime pv).2.2.2.2.2.2.2.2.2.2.2.1 bad
    have wr := (regular_prime pr).2.2.2.2.2.2.2.2.2.2.2.2.1 (lt_of_le_of_lt wv l6)
    have z := transfer_eight htop 5 7 11 13 19 23 47 53 (by decide)
      ga gb gc gd wt wu wv wr
    norm_num at z
  have v1929 : 19 ≤ t → 29 ≤ u → v ≤ 37 := by
    intro wt wu
    by_contra! bad
    have wv := (regular_prime pv).2.2.2.2.2.2.2.2.2.1 bad
    have wr := (regular_prime pr).2.2.2.2.2.2.2.2.2.2.1 (lt_of_le_of_lt wv l6)
    have z := transfer_eight htop 5 7 11 13 19 29 41 43 (by decide)
      ga gb gc gd wt wu wv wr
    norm_num at z
  have v17 : 17 ≤ d → 19 ≤ t → 23 ≤ u → v ≤ 29 := by
    intro wd wt wu
    by_contra! bad
    have wv := (regular_prime pv).2.2.2.2.2.2.2.1 bad
    have wr := (regular_prime pr).2.2.2.2.2.2.2.2.1 (lt_of_le_of_lt wv l6)
    have z := transfer_eight htop 5 7 11 17 19 23 31 37 (by decide)
      ga gb gc wd wt wu wv wr
    norm_num at z
  have u19 : 19 ≤ t → u ≤ 29 := by
    intro wt
    by_contra! bad
    have wu := (regular_prime pu).2.2.2.2.2.2.2.1 bad
    have wv := (regular_prime pv).2.2.2.2.2.2.2.2.1 (lt_of_le_of_lt wu l5)
    have wr := (regular_prime pr).2.2.2.2.2.2.2.2.2.1 (lt_of_le_of_lt wv l6)
    have z := transfer_eight htop 5 7 11 13 19 31 37 41 (by decide)
      ga gb gc gd wt wu wv wr
    norm_num at z
  have u17 : 17 ≤ d → 19 ≤ t → u ≤ 23 := by
    intro wd wt
    by_contra! bad
    have wu := (regular_prime pu).2.2.2.2.2.2.1 bad
    have wv := (regular_prime pv).2.2.2.2.2.2.2.1 (lt_of_le_of_lt wu l5)
    have wr := (regular_prime pr).2.2.2.2.2.2.2.2.1 (lt_of_le_of_lt wv l6)
    have z := transfer_eight htop 5 7 11 17 19 29 31 37 (by decide)
      ga gb gc wd wt wu wv wr
    norm_num at z
  have dp := (regular_prime pd).2.2.2.1
  have tp := (regular_prime pt).2.2.2.2.1
  have up1 := (regular_prime pu).2.2.2.2.2.1
  have up2 := (regular_prime pu).2.2.2.2.2.2.1
  have up3 := (regular_prime pu).2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,bd,_,bt,_,bu,_,bv,_⟩ := rng
  have ds : d = 13 ∨ d = 17 := by clear * - dp gd bd; omega
  have ts : t = 17 ∨ t = 19 := by clear * - tp gt bt; omega
  have us : u=19 ∨ u=23 ∨ u=29 ∨ u=31 := by clear * - up1 up2 up3 gu bu; omega
  rcases ds with ed|ed
  · rcases ts with et|et
    · rcases us with eu|eu|eu|eu
      · exact Or.inl ⟨ed,et,eu,bv⟩
      · exact Or.inr (Or.inl ⟨ed,et,eu,v23 eu.ge⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨ed,et,eu,v29 eu.ge⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ed,et,eu,v31 eu.ge⟩)))
    · have l := up1 (et ▸ l4)
      have h := u19 et.ge
      have d' : u=23 ∨ u=29 := by clear * - l h up2; omega
      rcases d' with eu|eu
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ed,et,eu,v1923 et.ge eu.ge⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ed,et,eu,v1929 et.ge eu.ge⟩)))))
  · have et := le_antisymm bt (tp (ed ▸ l3))
    have eu := le_antisymm (u17 ed.ge et.ge) (up1 (et ▸ l4))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ed,et,eu,v17 ed.ge et.ge eu.ge⟩)))))

lemma support_eight {s : Finset ℕ} {r : ℕ} (hs : s.card=8)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
    (phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
    (hr : r ∈ s) (mx : ∀ i ∈ s, i ≤ r) :
    (∃ d t u v : ℕ, s.erase r = {5,7,11,d,t,u,v} ∧ 11 < d ∧ d < t ∧ t < u ∧ u < v ∧ v < r ∧
      ((d=13 ∧ t=17 ∧ u=19 ∧ v ≤ 73) ∨
      (d=13 ∧ t=17 ∧ u=23 ∧ v ≤ 53) ∨
      (d=13 ∧ t=17 ∧ u=29 ∧ v ≤ 43) ∨
      (d=13 ∧ t=17 ∧ u=31 ∧ v ≤ 41) ∨
      (d=13 ∧ t=19 ∧ u=23 ∧ v ≤ 43) ∨
      (d=13 ∧ t=19 ∧ u=29 ∧ v ≤ 37) ∨
      (d=17 ∧ t=19 ∧ u=23 ∧ v ≤ 29))) ∧
    (∏ i ∈ s.erase r, (i-1)) ≤ 59719680 ∧
    (∀ i ∈ s.erase r, i ≤ 73) ∧
    (3010 ≤ r → ∃ q ∈ ({23,29,31,37} : Finset ℕ), s.erase r = {5,7,11,13,17,19,q}) := by
  have hc : (s.erase r).card=7 := by rw [card_erase_of_mem hr,hs]
  obtain ⟨a,b,c,d,t,u,v,l0,l1,l2,l3,l4,l5,ls,prod,f⟩ := ordered_seven hc
  have vr : v ∈ s.erase r := by rw [ls]; simp
  have l6 := lt_of_le_of_ne (mx v (mem_of_mem_erase vr)) (mem_erase.mp vr).1
  have pm (i : ℕ) (h : i ∈ s.erase r) := pr i (mem_of_mem_erase h)
  have pa := pm a (by rw [ls]; simp)
  have pb := pm b (by rw [ls]; simp)
  have pc := pm c (by rw [ls]; simp)
  have pd := pm d (by rw [ls]; simp)
  have pt := pm t (by rw [ls]; simp)
  have pu := pm u (by rw [ls]; simp)
  have pv := pm v (by rw [ls]; simp)
  rw [← prod_erase_mul s (fun i => (i-1)) hr,← prod_erase_mul s (fun i => i) hr,prod,f] at phi
  simp only [mul_assoc] at phi
  have sh := split_eight phi pa.2 pa.1 pb.1 pc.1 pd.1 pt.1 pu.1 pv.1 (pr r hr).1 l0 l1 l2 l3 l4 l5 l6
  obtain ⟨ea,eb,ec,_,_,_,_,_,_,gv,bv,large⟩ :=
    range_eight phi pa.2 pa.1 pb.1 pc.1 pd.1 pt.1 pu.1 pv.1 (pr r hr).1 l0 l1 l2 l3 l4 l5 l6
  subst a b c
  refine ⟨⟨d,t,u,v,ls,l2,l3,l4,l5,l6,sh⟩,?_,?_,?_⟩
  · rw [f]
    rcases sh with ⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩
    all_goals norm_num only [Nat.reduceSub]; omega
  · intro j hj
    rw [ls] at hj
    simp only [mem_insert,mem_singleton] at hj
    clear * - hj l2 l3 l4 l5 bv
    omega
  intro hi
  obtain ⟨eu,small⟩ := large hi
  have dg : d=13 ∧ t=17 := by
    clear * - sh l4 eu
    rcases sh with h|h|h|h|h|h|h <;> omega
  have four : ∀ j : Fin 38, Nat.Prime j.val → 23 ≤ j.val →
      j.val ∈ ({23,29,31,37} : Finset ℕ) := by decide
  refine ⟨v,four ⟨v,by omega⟩ pv.1 gv,?_⟩
  rw [ls,dg.1,dg.2,eu]

lemma marked_product {s : Finset ℕ} (x : ℕ → ℕ) {r k : ℕ} (zero : 0 ∉ s)
    (hp : ∀ i ∈ s, 0 < x i) (rp : 0 < r)
    (hr : ∃ i ∈ s, r ≤ x i)
    (h : ∀ t : ℕ, (∃ i ∈ s, t ≤ x i) →
      t ≤ k * (if r < t then r^2 else 1) * ∏ j ∈ s.filter (fun j => x j < t), x j) :
    ∀ u : ℕ, k * (if r < u then r^2 else 1) * (∏ j ∈ s.filter (fun j => x j < u), x j) ≤
      k^((if r < u then 3 else 1) * 2^((s.filter fun j => x j < u).card)) := by
  let v (i : ℕ) := if i=0 then r else x i
  let w (i : ℕ) := if i=0 then 2 else 1
  let l := insert 0 s
  have pos (i : ℕ) (hi : i ∈ l) : 0 < v i := by
    rcases mem_insert.mp hi with rfl|a
    · exact rp
    have ne : i≠0 := fun z => zero (z ▸ a)
    simpa only [v,if_neg ne] using hp i a
  have prod (t : ℕ) : (∏ j ∈ l.filter (fun j => v j < t), v j^w j) =
      (if r < t then r^2 else 1) * ∏ j ∈ s.filter (fun j => x j < t), x j := by
    rw [prod_filter,prod_filter,prod_insert zero]
    congr 1
    apply prod_congr rfl
    intro i hi
    have ne : i≠0 := fun z => zero (z ▸ hi)
    simp only [v,w,if_neg ne,pow_one]
  have count (t : ℕ) : (∏ j ∈ l.filter (fun j => v j < t), (w j+1)) =
      (if r < t then 3 else 1)*2^((s.filter fun j => x j < t).card) := by
    rw [← prod_const,prod_filter,prod_filter,prod_insert zero]
    congr 1
    apply prod_congr rfl
    intro i hi
    have ne : i≠0 := fun z => zero (z ▸ hi)
    simp only [v,w,if_neg ne]
  have rule (i : ℕ) (hi : i ∈ l) :
      v i ≤ k * ∏ j ∈ l.filter (fun j => v j < v i), v j ^ w j := by
    rw [prod,← mul_assoc]
    apply h
    rcases mem_insert.mp hi with rfl|a
    · exact hr
    have ne : i≠0 := fun z => zero (z ▸ a)
    exact ⟨i,a,by simp only [v,if_neg ne,le_refl]⟩
  intro u
  let m := l.filter (fun i => v i < u)
  have cut (i : ℕ) (hi : i ∈ m) : v i ≤ k * ∏ j ∈ m.filter (fun j => v j < v i), v j^w j := by
    obtain ⟨hi',lt⟩ := mem_filter.mp hi
    have same : m.filter (fun j => v j < v i) = l.filter (fun j => v j < v i) := by
      ext j
      simp only [m,mem_filter]
      exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.trans lt⟩,a.2⟩⟩
    rw [same]
    exact rule i hi'
  have b := sorted_bound m v w k (fun i hi => pos i (mem_filter.mp hi).1) cut
  unfold m at b
  rw [prod,count,← mul_assoc] at b
  exact b

lemma marked_size {s : Finset ℕ} (x : ℕ → ℕ) {r k : ℕ} (zero : 0 ∉ s)
    (hp : ∀ i ∈ s, 0 < x i) (rp : 0 < r)
    (hr : ∃ i ∈ s, r ≤ x i) (hk : 0 < k)
    (h : ∀ t : ℕ, (∃ i ∈ s, t ≤ x i) →
      t ≤ k * (if r < t then r^2 else 1) * ∏ j ∈ s.filter (fun j => x j < t), x j) :
    r ≤ k^(2^(s.card-1)) ∧ (∏ i ∈ s, x i) ≤ k^(3*2^s.card) ∧
    ∀ i ∈ s, x i ≤ k^(3*2^((s.filter fun j => x j < x i).card)) := by
  have m := marked_product x zero hp rp hr h
  obtain ⟨i,hi,top⟩ := hr
  have ex := h r ⟨i,hi,top⟩
  have le := ex.trans (m r)
  rw [if_neg (lt_irrefl _),one_mul] at le
  have sub : s.filter (fun j => x j < r) ⊆ s.erase i := by
    intro j hj
    obtain ⟨hj,lt⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨fun e => (not_lt_of_ge top) (e ▸ lt),hj⟩
  have l := card_le_card sub
  rw [card_erase_of_mem hi] at l
  refine ⟨le.trans (Nat.pow_le_pow_right hk (Nat.pow_le_pow_right (by decide) l)),?_,?_⟩
  · obtain ⟨a,ha,ma⟩ := s.exists_max_image x ⟨i,hi⟩
    have b := m (x a+1)
    have f : s.filter (fun j => x j < x a+1) = s :=
      filter_eq_self.mpr fun j hj => Nat.lt_succ_of_le (ma j hj)
    have sr : r < x a+1 := Nat.lt_succ_of_le (top.trans (ma i hi))
    rw [f,if_pos sr,if_pos sr] at b
    exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos hk (pow_pos rp 2))).trans b
  intro a ha
  have b := (h (x a) ⟨a,ha,le_rfl⟩).trans (m (x a))
  apply b.trans
  exact Nat.pow_le_pow_right hk (Nat.mul_le_mul_right _ (by split <;> decide))

lemma light_eight {n τ f : ℕ} (hn : 0 < n) (hf : f ≤ 59719680)
    (ht : τ ≤ (Nat.log 3 n+1)^8) (hk : n ≤ (24*τ*f^2)^(3*2^8)) :
    24*τ*f^2 ≤ 2^211 := by
  let u := Nat.log 3 n
  have a : 24*τ*f^2 ≤ (3*(u+1))^36 := by
    have q : 24*f^2 ≤ 3^36 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf 2)).trans (by decide)
    rw [mul_pow,mul_right_comm]
    exact Nat.mul_le_mul q (ht.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))
  have b : 3^u ≤ (3*(u+1))^27648 := by
    have j := hk.trans (Nat.pow_le_pow_left a _)
    rw [← pow_mul,show 36*(3*2^8)=27648 by decide] at j
    exact (Nat.pow_log_le_self _ hn.ne').trans j
  have c : u+1 ≤ 630000 := (log_cut (by decide) b).trans (by decide +kernel)
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (ht.trans (Nat.pow_le_pow_left c 8)))
    (Nat.pow_le_pow_left hf 2)).trans (by decide)

lemma eight_tau {s : Finset ℕ} {e : ℕ → ℕ} {k : ℕ} (hs : s.card = 8)
    (hp : ∀ i ∈ s, 5 ≤ i)
    (b : ∀ i ∈ s, i^e i ≤ (2^k)^(3*2^((s.filter fun j => j^e j < i^e i).card))) :
    (∏ i ∈ s, (e i+1)) ≤ (3*k+2)^8 * 2^20 := by
  let rank (i : ℕ) := (s.filter fun j => j^e j < i^e i).card
  have aux (i : ℕ) (hi : i ∈ s) : (e i+1)*2 ≤ (3*k+2)*2^rank i := by
    have u : (2^2)^(e i) ≤ (2^k)^(3*2^rank i) :=
      (Nat.pow_le_pow_left (by have := hp i hi; omega : 2^2 ≤ i) _).trans (b i hi)
    rw [← pow_mul,← pow_mul] at u
    have v := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp u
    have one : 0 < 2^rank i := by positivity
    rw [mul_left_comm k 3 _] at v
    rw [add_mul,add_mul,mul_assoc 3 k]
    omega
  have a : (∏ i ∈ s, (e i+1)*2) ≤ ∏ i ∈ s, (3*k+2)*2^rank i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) aux
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,prod_pow_eq_pow_sum,hs] at a
  have m : 2*(∑ i ∈ s, rank i)+s.card ≤ s.card*s.card := total_rank s (fun j => j^e j)
  rw [hs] at m
  have c := a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : (∑ i ∈ s, rank i) ≤ 28)))
  omega

lemma clipped_pair {s : Finset ℕ} (x : ℕ → ℕ) {k r : ℕ} (hk : 0 < k)
    (hs : 2 ≤ s.card) (big : k^2 < r)
    (h : ∀ t : ℕ, t ≤ r → (∃ i ∈ s, t ≤ x i) →
      t ≤ k * ∏ j ∈ s.filter (fun j => x j < t), x j) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ x i ≤ k ∧ x j ≤ k^2 := by
  let a (i : ℕ) := min (x i) r
  have rule (i : ℕ) (hi : i ∈ s) :
      a i ≤ k * ∏ j ∈ s.filter (fun j => a j < a i), a j := by
    have le : a i ≤ r := min_le_right _ _
    have c := h (a i) le ⟨i,hi,min_le_left _ _⟩
    have f : s.filter (fun j => a j < a i) = s.filter (fun j => x j < a i) := by
      ext j
      simp only [mem_filter]
      have lo : a j = min (x j) r := rfl
      rw [lo,min_lt_iff,or_iff_left (not_lt.mpr le)]
    rw [f]
    refine c.trans_eq (congrArg (fun z : ℕ => k*z) (prod_congr rfl ?_))
    intro j hj
    exact (min_eq_left ((mem_filter.mp hj).2.le.trans le)).symm
  have kr : k < r := lt_of_le_of_lt (by rw [_root_.pow_two]; exact Nat.le_mul_of_pos_right _ hk) big
  obtain ⟨i,hi,j,hj,d,xi,yj⟩ := first_pair hk hs rule
  unfold a at xi yj
  exact ⟨i,hi,j,hj,d,by omega,by omega⟩

lemma weight_both {i j : ℕ} (e : ℕ → ℕ)
    (hi : i ∈ ({5,7,11,13,17,19,37} : Finset ℕ))
    (hj : j ∈ ({5,7,11,13,17,19,37} : Finset ℕ))
    (pi : 2 ≤ i) (pj : 2 ≤ j) (d : i ≠ j)
    (xi : i^e i ≤ 2^147) (yj : j^e j ≤ (2^147)^2) :
    (i*(e i+1) ≤ 1100 ∧ j*(e j+1) ≤ 1400) ∨ (i*(e i+1) ≤ 700 ∧ j*(e j+1) ≤ 2200) := by
  by_cases z : i=37
  · left
    refine ⟨small_weight pi xi (by rw [z]; decide),small_weight pj yj ?_⟩
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | decide +kernel | exact (d z).elim
  right
  refine ⟨small_weight pi xi ?_, small_weight pj yj ?_⟩
  · simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | decide +kernel | exact (z rfl).elim
  · simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma exponent_cap {s : Finset ℕ} {e : ℕ → ℕ} (hs : s.card = 8)
    (hp : ∀ i ∈ s, 5 ≤ i)
    (b : ∀ i ∈ s, i^e i ≤ (2^147)^(3*2^((s.filter fun j => j^e j < i^e i).card))) :
    ∀ i ∈ s, e i ≤ 28224 := by
  intro i hi
  have sub : s.filter (fun j => j^e j < i^e i) ⊆ s.erase i := by
    intro j hj
    obtain ⟨hj,lt⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨fun z => (lt_irrefl (i^e i)) (z ▸ lt),hj⟩
  have l := card_le_card sub
  rw [card_erase_of_mem hi,hs] at l
  have m := (Nat.pow_le_pow_left (by have := hp i hi; omega : 2^2 ≤ i) _).trans (b i hi)
  rw [← pow_mul,← pow_mul] at m
  have v := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp m
  have f := Nat.pow_le_pow_right (by decide : 0 < 2) l
  omega

lemma ranks_add {s : Finset ℕ} (x : ℕ → ℕ) (hs : s.card = 8)
    (t : Finset ℕ) (ht : t ⊆ s) :
    2^t.card ≤ 1 + ∑ i ∈ t, 2^(7 - (s.filter fun j => x j < x i).card) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with h0|hne
    · simp [h0]
    obtain ⟨i,hi,mi⟩ := t.exists_min_image x hne
    have m := ih (t.erase i) (erase_ssubset hi) ((erase_subset i t).trans ht)
    have sub : s.filter (fun j => x j < x i) ⊆ s \ t := by
      intro j hj
      obtain ⟨mem,lt⟩ := mem_filter.mp hj
      exact mem_sdiff.mpr ⟨mem,fun a => not_lt_of_ge (mi j a) lt⟩
    have le := card_le_card sub
    rw [card_sdiff_of_subset ht,hs] at le
    have l := card_le_card ht
    rw [hs] at l
    have ne := card_pos.mpr hne
    have b : (t.erase i).card ≤ 7-(s.filter fun j => x j < x i).card := by
      rw [card_erase_of_mem hi]
      omega
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) b
    have eq : t.card=(t.erase i).card+1 := by rw [card_erase_of_mem hi];omega
    rw [eq,pow_succ,← add_sum_erase t _ hi]
    omega

lemma rank_fee {s : Finset ℕ} {e : ℕ → ℕ} (hs : s.card = 8)
    {i a c : ℕ} (hi : i ∈ s) (pi : 5 ≤ i)
    (b : i^e i ≤ (2^159)^(2^((s.filter fun j => j^e j < i^e i).card)))
    (h : 2^159 < i^(a/i)) (ca : c*a ≤ 1000000) :
    c * 2^(7 - (s.filter fun j => j^e j < i^e i).card) ≤
      128000000/(i*(e i+1)) := by
  let r := (s.filter fun j => j^e j < i^e i).card
  have sub : s.filter (fun j => j^e j < i^e i) ⊆ s.erase i := by
    intro j hj
    obtain ⟨hj,lt⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨fun z => (lt_irrefl (i^e i)) (z ▸ lt),hj⟩
  have le : r ≤ 7 := (card_le_card sub).trans_eq (by rw [card_erase_of_mem hi,hs])
  have u : i^e i < (i^(a/i))^(2^r) := b.trans_lt
    (Nat.pow_lt_pow_left h (by positivity))
  rw [← pow_mul] at u
  have t : e i+1 ≤ a/i * 2^r := (Nat.pow_lt_pow_iff_right (by omega : 1 < i)).mp u
  have v := Nat.mul_le_mul_left i t
  rw [← mul_assoc] at v
  have w := v.trans (Nat.mul_le_mul_right _ (Nat.mul_div_le a i))
  refine (Nat.le_div_iff_mul_le (by positivity : 0 < i*(e i+1))).mpr ?_
  have z : 2^(7-r)*2^r=128 := by rw [← pow_add,Nat.sub_add_cancel le]; decide
  calc
    _ ≤ c*2^(7-r)*(a*2^r) := Nat.mul_le_mul_left _ w
    _ = c*a*(2^(7-r)*2^r) := by ring
    _ ≤ 128000000 := by rw [z];omega

lemma oct_le_29 {p : ℕ} (h : Nat.Prime p) (a : 5 ≤ p) (b : p ≤ 29) :
    2^159 < p^(957/p) := by
  have t : ∀ i : Fin 30, Nat.Prime i.val → 5 ≤ i.val → 2^159 < i.val^(957/i.val) := by
    decide +kernel
  exact t ⟨p,by omega⟩ h a

lemma oct_le_37 {p : ℕ} (h : Nat.Prime p) (a : 5 ≤ p) (b : p ≤ 37) :
    2^159 < p^(1147/p) := by
  have t : ∀ i : Fin 38, Nat.Prime i.val → 5 ≤ i.val → 2^159 < i.val^(1147/i.val) := by
    decide +kernel
  exact t ⟨p,by omega⟩ h a

lemma oct_le_41 {p : ℕ} (h : Nat.Prime p) (a : 5 ≤ p) (b : p ≤ 41) :
    2^159 < p^(1230/p) := by
  have t : ∀ i : Fin 42, Nat.Prime i.val → 5 ≤ i.val → 2^159 < i.val^(1230/i.val) := by
    decide +kernel
  exact t ⟨p,by omega⟩ h a

lemma oct_le_43 {p : ℕ} (h : Nat.Prime p) (a : 5 ≤ p) (b : p ≤ 43) :
    2^159 < p^(1290/p) := by
  have t : ∀ i : Fin 44, Nat.Prime i.val → 5 ≤ i.val → 2^159 < i.val^(1290/i.val) := by
    decide +kernel
  exact t ⟨p,by omega⟩ h a

lemma oct_le_53 {p : ℕ} (h : Nat.Prime p) (a : 5 ≤ p) (b : p ≤ 53) :
    2^159 < p^(1484/p) := by
  have t : ∀ i : Fin 54, Nat.Prime i.val → 5 ≤ i.val → 2^159 < i.val^(1484/i.val) := by
    decide +kernel
  exact t ⟨p,by omega⟩ h a

lemma oct_le_73 {p : ℕ} (h : Nat.Prime p) (a : 5 ≤ p) (b : p ≤ 73) :
    2^159 < p^(1898/p) := by
  have t : ∀ i : Fin 74, Nat.Prime i.val → 5 ≤ i.val → 2^159 < i.val^(1898/i.val) := by
    decide +kernel
  exact t ⟨p,by omega⟩ h a

lemma oct_pay {x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 : ℕ}
    (h0 : 1 ≤ x0)
    (h1 : 3 ≤ x0+x1)
    (h2 : 7 ≤ x0+x1+x2)
    (h3 : 15 ≤ x0+x1+x2+x3)
    (h4 : 31 ≤ x0+x1+x2+x3+x4)
    (h5 : 63 ≤ x0+x1+x2+x3+x4+x5)
    (h6 : 127 ≤ x0+x1+x2+x3+x4+x5+x6)
    (m0 m1 m2 m3 m4 m5 m6 : ℕ)
    (b0 : (m0+m1+m2+m3+m4+m5+m6)*x0 ≤ y0)
    (b1 : (m1+m2+m3+m4+m5+m6)*x1 ≤ y1)
    (b2 : (m2+m3+m4+m5+m6)*x2 ≤ y2)
    (b3 : (m3+m4+m5+m6)*x3 ≤ y3)
    (b4 : (m4+m5+m6)*x4 ≤ y4)
    (b5 : (m5+m6)*x5 ≤ y5)
    (b6 : (m6)*x6 ≤ y6) :
    1*m0+3*m1+7*m2+15*m3+31*m4+63*m5+127*m6 ≤ y0+y1+y2+y3+y4+y5+y6 := by
  linarith only [Nat.mul_le_mul_left m0 h0,
    Nat.mul_le_mul_left m1 h1,
    Nat.mul_le_mul_left m2 h2,
    Nat.mul_le_mul_left m3 h3,
    Nat.mul_le_mul_left m4 h4,
    Nat.mul_le_mul_left m5 h5,
    Nat.mul_le_mul_left m6 h6,
    b0,b1,b2,b3,b4,b5,b6]

lemma oct_prefix {s : Finset ℕ} (x y : ℕ → ℕ)
    (h : ∀ a : Finset ℕ, a ⊆ s → 2^a.card ≤ 1 + ∑ i ∈ a, x i)
    {d t u v : ℕ} (sub : ({5,7,11,d,t,u,v} : Finset ℕ) ⊆ s)
    (od : 11<d) (ot : d<t) (ou : t<u) (ov : u<v) :
    (1 ≤ x 5) ∧
    (3 ≤ x 5+x 7) ∧
    (7 ≤ x 5+x 7+x 11) ∧
    (15 ≤ x 5+x 7+x 11+x d) ∧
    (31 ≤ x 5+x 7+x 11+x d+x t) ∧
    (63 ≤ x 5+x 7+x 11+x d+x t+x u) ∧
    (127 ≤ x 5+x 7+x 11+x d+x t+x u+x v) ∧
    (y 5+y 7+y 11+y d+y t+y u+y v ≤ ∑ i ∈ s, y i) := by
  have a0 : 5 ∈ s := sub (by simp)
  have s0 : ({5} : Finset ℕ) ⊆ s := singleton_subset_iff.mpr a0
  have t0 := h _ s0
  have a1 : 7 ∈ s := sub (by simp)
  have s1 : ({7,5} : Finset ℕ) ⊆ s := insert_subset_iff.mpr ⟨a1,s0⟩
  have t1 := h _ s1
  have m1 : 7 ∉ ({5} : Finset ℕ) := by
    simp only [mem_singleton]
    omega
  have a2 : 11 ∈ s := sub (by simp)
  have s2 : ({11,7,5} : Finset ℕ) ⊆ s := insert_subset_iff.mpr ⟨a2,s1⟩
  have t2 := h _ s2
  have m2 : 11 ∉ ({7,5} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    omega
  have a3 : d ∈ s := sub (by simp)
  have s3 : ({d,11,7,5} : Finset ℕ) ⊆ s := insert_subset_iff.mpr ⟨a3,s2⟩
  have t3 := h _ s3
  have m3 : d ∉ ({11,7,5} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    omega
  have a4 : t ∈ s := sub (by simp)
  have s4 : ({t,d,11,7,5} : Finset ℕ) ⊆ s := insert_subset_iff.mpr ⟨a4,s3⟩
  have t4 := h _ s4
  have m4 : t ∉ ({d,11,7,5} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    omega
  have a5 : u ∈ s := sub (by simp)
  have s5 : ({u,t,d,11,7,5} : Finset ℕ) ⊆ s := insert_subset_iff.mpr ⟨a5,s4⟩
  have t5 := h _ s5
  have m5 : u ∉ ({t,d,11,7,5} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    omega
  have a6 : v ∈ s := sub (by simp)
  have s6 : ({v,u,t,d,11,7,5} : Finset ℕ) ⊆ s := insert_subset_iff.mpr ⟨a6,s5⟩
  have t6 := h _ s6
  have m6 : v ∉ ({u,t,d,11,7,5} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    omega
  have z : ∑ i ∈ {v,u,t,d,11,7,5}, y i ≤ ∑ i ∈ s, y i :=
    sum_le_sum_of_subset_of_nonneg s6 (fun i _ _ => Nat.zero_le _)
  simp only [sum_insert,card_insert_of_notMem,card_singleton,sum_singleton,
    m1,m2,m3,m4,m5,m6,not_false_eq_true] at t0 t1 t2 t3 t4 t5 t6 z
  norm_num at t0 t1 t2 t3 t4 t5 t6
  omega

lemma additive_loss (s : Finset ℕ) (a b z : ℕ → ℕ) (U : ℕ)
    (h : ∀ i ∈ s, a i ≤ b i) (hz : ∀ i ∈ s, (U + z i) * a i ≤ U * b i) :
    (U + ∑ i ∈ s, z i) * (∏ i ∈ s, a i) ≤ U * ∏ i ∈ s, b i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have sm : ∀ j ∈ t, a j ≤ b j := fun j hj => h j (mem_insert_of_mem hj)
    have cmp : (∏ j ∈ t, a j) ≤ ∏ j ∈ t, b j :=
      prod_le_prod (fun _ _ => Nat.zero_le _) sm
    have old := ih sm (fun j hj => hz j (mem_insert_of_mem hj))
    have step := hz i (mem_insert_self _ _)
    rw [sum_insert hi,prod_insert hi,prod_insert hi]
    linarith only [Nat.mul_le_mul_left (a i) old,
      Nat.mul_le_mul_left (∏ j ∈ t, b j) step,Nat.mul_le_mul_left (z i * a i) cmp]

lemma move_cut {r F R : ℕ} (h : 2000 * (F * (r-1)) < 999 * (R * r))
    (hr : 751 ≤ r) : 2000 * F * 750 < 999 * R * 751 := by
  have b := Nat.mul_le_mul_left (2000*F) (show 750*r ≤ 751*(r-1) by omega)
  have f := Nat.mul_lt_mul_of_pos_left h (show 0 < 751 by decide)
  apply Nat.lt_of_mul_lt_mul_right (a:=r)
  linarith only [b,f]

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

lemma thin_support (s : Finset ℕ) {k : ℕ} (hk : 0 < k) (h : ∀ i ∈ s, k ≤ i) :
    k * (∏ i ∈ s, i) ≤ k * (∏ i ∈ s, (i-1)) + s.card * (∏ i ∈ s, i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t ht ih =>
    have u := h p (mem_insert_self _ _)
    have v := ih (fun i hi => h i (mem_insert_of_mem hi))
    have low : (∏ i ∈ t, (i-1)) ≤ ∏ i ∈ t, i :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => Nat.sub_le i 1
    have d := Nat.sub_add_cancel (hk.trans_le u : 1 ≤ p)
    rw [prod_insert ht,prod_insert ht,card_insert_of_notMem ht]
    linarith only [Nat.mul_le_mul u low,Nat.mul_le_mul_left p v,
      congrArg (fun z : ℕ => k*z*(∏ i ∈ t, (i-1))) d]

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

lemma six_tight {s : Finset ℕ}
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (hs : s.card = 6) :
    829440*(∏ i ∈ s, i) ≤ 1616615*(∏ i ∈ s, (i-1)) := by
  let f (i : ℕ) := ([5,7,11,13,17,19] : List ℕ)[i]?.getD 23
  have few : ∀ j : Fin 6, ((range (f j.val)).filter (fun i => Nat.Prime i ∧ 5 ≤ i)).card ≤ j.val := by
    unfold f
    decide +kernel
  have cmp (t : Finset ℕ) (u : ∀ i ∈ t, Nat.Prime i ∧ 5 ≤ i) (ht : t.card ≤ 6) :
      (∏ i ∈ range t.card, (f i-1))*(∏ i ∈ t, i) ≤
      (∏ i ∈ range t.card, f i)*(∏ i ∈ t, (i-1)) := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      rcases t.eq_empty_or_nonempty with h0|ne
      · simp [h0]
      obtain ⟨p,hp,mx⟩ := t.exists_max_image (fun x => x) ne
      let k := (t.erase p).card
      have l : t.card=k+1 := by unfold k; rw [card_erase_of_mem hp]; have := card_pos.mpr ne; omega
      have bd : f k ≤ p := by
        by_contra! h
        have sub : t ⊆ (range (f k)).filter (fun i => Nat.Prime i ∧ 5 ≤ i) :=
          fun i hi => mem_filter.mpr ⟨mem_range.mpr ((mx i hi).trans_lt h),u i hi⟩
        have z : t.card ≤ k := (card_le_card sub).trans (few ⟨k,by omega⟩)
        omega
      have good : ∀ j : Fin 6, 1 ≤ f j.val := by unfold f; decide
      have step := ratio_step (good ⟨k,by omega⟩) bd
      have small := ih (t.erase p) (erase_ssubset hp) (fun i hi => u i (mem_of_mem_erase hi))
        (by change k ≤ 6; omega)
      rw [l,prod_range_succ,prod_range_succ,← mul_prod_erase t (fun i => i) hp,
        ← mul_prod_erase t (fun i => i-1) hp]
      change (f k-1)*p ≤ (p-1)*f k at step
      unfold k at *
      linarith only [Nat.mul_le_mul small step]
  have le := cmp s pr hs.le
  rw [hs] at le
  have a : (∏ i ∈ range 6, f i)=1616615 := by unfold f; decide +kernel
  have b : (∏ i ∈ range 6, (f i-1))=829440 := by unfold f; decide +kernel
  rwa [a,b] at le

lemma seven_small {s : Finset ℕ} (hs : 7 ≤ s.card)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
    (h : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i)) :
    ∃ t ⊆ s, t.card=7 ∧ ∀ i ∈ t, 42265*i < 1658880*(s.card-6) := by
  let m := s.filter (fun i => 42265*i < 1658880*(s.card-6))
  suffices 7 ≤ m.card by
    obtain ⟨t,mt,sz⟩ := exists_subset_card_eq this
    exact ⟨t,mt.trans (filter_subset _ _),sz,fun i hi => (mem_filter.mp (mt hi)).2⟩
  by_contra! no
  obtain ⟨a,ma,sa,ha⟩ := exists_subsuperset_card_eq
    (show m ⊆ s from filter_subset _ _) (show m.card ≤ 6 by omega) (by omega)
  let t := s \ a
  have ht : t.card=s.card-6 := by unfold t; rw [card_sdiff_of_subset sa,ha]
  let k := (1658880*t.card+42264)/42265
  have big (i : ℕ) (hi : i ∈ t) : k ≤ i := by
    obtain ⟨si,ai⟩ := mem_sdiff.mp hi
    have d : 1658880*(s.card-6) ≤ 42265*i :=
      le_of_not_gt (fun z => ai (ma (mem_filter.mpr ⟨si,z⟩)))
    unfold k
    omega
  have kp : 0 < k := by unfold k; omega
  have low := thin_support t kp big
  have step : 1616615*(∏ i ∈ t, i) ≤ 1658880*(∏ i ∈ t, (i-1)) := by
    have g : (∏ i ∈ t, (i-1)) ≤ ∏ i ∈ t, i :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => Nat.sub_le i 1
    have b : 1658880*t.card ≤ 42265*k := by unfold k; omega
    apply Nat.le_of_mul_le_mul_left _ (show 0<t.card by omega)
    obtain ⟨d,w⟩ := Nat.exists_eq_add_of_le g
    have v := Nat.mul_le_mul_right d b
    rw [w] at low ⊢
    linarith only [v,low]
  have base := six_tight (fun i hi => pr i (sa hi)) ha
  have ex := Nat.mul_le_mul step base
  rw [← prod_sdiff sa,← prod_sdiff sa (f:=fun i => i)] at h
  change 2*((∏ i ∈ t, (i-1))*(∏ i ∈ a, (i-1))) < (∏ i ∈ t, i)*(∏ i ∈ a, i) at h
  linarith only [ex,h]

lemma marked_height {n s G t L : ℕ} (hn : 0 < n) (hs : 7 ≤ s)
    (hg : 2^s ≤ G) (hl : L ≤ 40*s)
    (ht : t ≤ (Nat.log 2 n+1)^s)
    (hu : n ≤ (3*s*t*L^14)^G) :
    let d := (s+15)*G*2
    Nat.log 2 n+1 ≤ 2*(Nat.log 3 (3*d)+1)*d := by
  intro d
  have large := (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans hg
  have gp : 0 < G := by omega
  by_cases sm : Nat.log 2 n+1 < 40*s
  · have a := Nat.mul_le_mul_left (s+15) (show 128 ≤ G from large)
    have b := Nat.le_mul_of_pos_left d (show 0<2*(Nat.log 3 (3*d)+1) by positivity)
    unfold d at *
    omega
  apply log_cut (by unfold d; positivity)
  have sq : 3^(Nat.log 2 n) ≤ (2^(Nat.log 2 n))^2 := by
    rw [← pow_mul,mul_comm (Nat.log 2 n),pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  let v := 3*(Nat.log 2 n+1)
  have b : 3*s*t*L^14 ≤ v^(s+15) := by
    rw [show s+15=1+s+14 by omega,pow_add,pow_add,pow_one]
    have big : 40*s ≤ Nat.log 2 n+1 := le_of_not_gt sm
    unfold v
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega)
      (ht.trans (Nat.pow_le_pow_left (by omega) _))) (Nat.pow_le_pow_left (by omega) _)
  apply sq.trans
  unfold d
  rw [pow_mul _ ((s+15)*G) 2,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_log_le_self _ hn.ne').trans
    (hu.trans (Nat.pow_le_pow_left b _))) 2

lemma product_at_most_mean (w : ℕ) (s : Finset ℕ) (y : ℕ → ℕ)
    (bound : (∑ i ∈ s, y i) ≤ s.card*w) : (∏ i ∈ s, y i) ≤ w^s.card := by
  induction s using Finset.strongInductionOn generalizing y with
  | _ s ih =>
    by_cases small : ∀ i ∈ s, y i ≤ w
    · rw [← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) small
    push Not at small
    obtain ⟨i,hi,lt⟩ := small
    have low : ∃ j ∈ s, y j ≤ w := by
      by_contra! h
      have u : (∑ _j ∈ s, w) < ∑ j ∈ s, y j :=
        sum_lt_sum_of_nonempty (show s.Nonempty from ⟨i,hi⟩) h
      rw [sum_const,smul_eq_mul] at u
      omega
    obtain ⟨j,hj,le⟩ := low
    have hj' : j ∈ s.erase i := mem_erase.mpr ⟨by rintro rfl; omega,hj⟩
    let t := (s.erase i).erase j
    let z (x : ℕ) := if x=j then y i+y j-w else y x
    have eq (x : ℕ) (hx : x ∈ t) : z x = y x := if_neg (mem_erase.mp hx).1
    have cnt : s.card = (s.erase i).card + 1 := by
      rw [card_erase_of_mem hi]
      have := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
      omega
    have sm : (∑ x ∈ s.erase i, z x) ≤ (s.erase i).card*w := by
      rw [← add_sum_erase _ _ hj',sum_congr rfl eq]
      rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ hj',cnt,add_mul] at bound
      change z j+(∑ x ∈ t, y x) ≤ _
      simp only [z,if_pos rfl]
      unfold t
      omega
    have prev := ih _ (erase_ssubset hi) z sm
    rw [← mul_prod_erase _ _ hj',prod_congr rfl eq] at prev
    have step : y i*y j ≤ z j*w := by
      simp only [z,if_pos rfl]
      have a := Nat.sub_add_cancel (by omega : w ≤ y i+y j)
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le lt.le
      linarith only [congrArg (fun x : ℕ => x*w) a,congrArg (fun x : ℕ => x*w) hb,
        congrArg (fun x : ℕ => x*y j) hb,Nat.mul_le_mul_left b le]
    rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ _ hj',cnt,pow_succ]
    unfold t at prev
    linarith only [Nat.mul_le_mul_right w prev,Nat.mul_le_mul_right
      (∏ x ∈ (s.erase i).erase j, y x) step]

lemma factor_mean {s : Finset ℕ} {e : ℕ → ℕ} {u w : ℕ}
    (hp : ∀ i ∈ s, 2 ≤ i)
    (bound : (∑ i ∈ s, u/((i-1)*(e i+1)))+s.card ≤ s.card*w) :
    u^s.card ≤ (∏ i ∈ s, (i-1))*(∏ i ∈ s, (e i+1))*w^s.card := by
  let z (i : ℕ) := u/((i-1)*(e i+1))+1
  have sm : (∑ i ∈ s, z i) ≤ s.card*w := by
    simpa only [z,sum_add_distrib,sum_const,smul_eq_mul,mul_one] using bound
  have est : (∏ _i ∈ s, u) ≤ ∏ i ∈ s, ((i-1)*(e i+1))*z i := by
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro i hi
    have : 0 < i-1 := by have := hp i hi; omega
    unfold z
    exact (Nat.lt_mul_div_succ u (by positivity : 0 < (i-1)*(e i+1))).le
  rw [prod_const,prod_mul_distrib,prod_mul_distrib] at est
  exact est.trans (Nat.mul_le_mul_left _ (product_at_most_mean w s z sm))

lemma nine_binary_low {s b : Finset ℕ} {e : ℕ → ℕ} (hs : s.card=9)
    (normal : let G := 2^s.card*3^(s.card-7)
              let d := (s.card+15)*G*2
              let T := 2*(Nat.log 3 (3*d)+1)*d
              let L := (1658880*(s.card-6)-1)/42265
              (∏ i ∈ s, i^(e i)) ≤
                (3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ b, i)^2)^G ∧
              (∏ i ∈ s, i^(e i)) ≤ (3*s.card*T^s.card*L^14)^G ∧
              (∏ i ∈ s, (e i+1)) ≤ T^s.card) :
    Nat.log 2 (∏ i ∈ s, i^(e i)) < 1400832 := by
  dsimp only at normal
  have a := normal.2.1
  rw [hs] at a
  have r : 2^9*3^(9-7) = 4608 := by decide
  rw [r] at a
  have v : 3*9*(2*(Nat.log 3 (3*((9+15)*4608*2))+1)*((9+15)*4608*2))^9*
      ((1658880*(9-6)-1)/42265)^14 < 2^304 := by decide +kernel
  have step (x t k d : ℕ) (u : x ≤ t^k) (w : t < 2^d) (hk : k ≠ 0) (hd : d ≠ 0) :
      Nat.log 2 x < d*k :=
    Nat.log_lt_of_lt_pow' (Nat.mul_ne_zero hd hk)
      ((u.trans_lt (Nat.pow_lt_pow_left w hk)).trans_eq (pow_mul 2 d k).symm)
  exact step _ _ 4608 304 a v (by decide) (by decide)

-- Moments of divisors, the omitted prime identity and the power recursion.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma scales :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    let numer (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then p*((e+1)*(p-1)-1)
      else moment p (e+1)
    let numerG (p e t : ℕ) :=
      if t ≤ p then 1
      else if t ≤ p^e then p*(p-1)
      else geom p (e+1)
    let denom (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then (e+1)*(p-1)^2
      else scale p e
    let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
      (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))
    let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
      (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
        2*(∏ i ∈ s, denom i (e i) t)
    (∀ {n : ℕ} (_hn : n ≠ 0) (_ha : OeisA245212.a n = (σ 1 n : ℤ)),
        (∏ p ∈ n.primeFactors, moment p (n.factorization p+1)) +
          (∏ p ∈ n.primeFactors, geom p (n.factorization p+1)) =
          2*n*(∏ p ∈ n.primeFactors, (n.factorization p+1))) ∧
    (∀ {n : ℕ} (_hn : n ≠ 0),
        (∏ p ∈ n.primeFactors, scale p (n.factorization p)) = n*σ 0 n) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (_hp : 3 ≤ p) (_pp : Nat.Prime p)
        (_pr : ∀ i ∈ s, Nat.Prime i) (_hl : ∀ i ∈ s, i ≠ p ∧ e i+1 < p),
        ¬ p ∣ 2*(p-1)*(∏ i ∈ s, scale i (e i))) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i) (_he : ∀ i ∈ s, 0 < e i)
        (_oddFactor : ∃ i ∈ s, 3 ≤ i) (_ht : ∃ i ∈ s, t ≤ i^(e i))
        (_eq : exactSum s e) (_past : ∀ i ∈ s, i < t),
        ¬ saturated s e t) ∧
    (∀ {p t e : ℕ} (_h : 2 ≤ p),
        denom p e t ≤ ((e+1)*(p-1)^2)*(if p^e < t then p^e else 1)) ∧
    (∀ (s : Finset ℕ) (e : ℕ → ℕ) (_hs : s.Nonempty)
        (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i)
        (_he : ∀ i ∈ s, 0 < e i) (_oddFactor : ∃ i ∈ s, 3 ≤ i)
        (_eq : (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
          2*(∏ i ∈ s, scale i (e i))),
        let k := 3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2
        (∏ i ∈ s, i^(e i)) ≤ k^(2^s.card-1) ∧
          (∀ i ∈ s, i^e i ≤ k * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j)) ∧
    (∀ (s : Finset ℕ) (e : ℕ → ℕ)
        (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
        (_eq : 2*(∏ i ∈ s, scale i (e i)) ≤
          (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))) {p c : ℕ} (_hm : p ∈ s) (_hc : c ≤ ∏ i ∈ s.erase p, (e i+1)),
        (∏ i ∈ s, i)*(c-(p-1)) ≤
          c*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1)))*p*(e p+1)) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {p q x y w : ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i) (_eq : exactSum s e)
        (_hm : p ∈ s) (_hn : q ∈ s) (_hne : p ≠ q) (_hx : p*(e p+1) ≤ x)
        (_hy : q*(e q+1) ≤ y) (_hw : w ≤ ∏ i ∈ s, (e i+1)),
        2*(∏ i ∈ s, (i-1))*x*y*w ≤ ((x-1)*(y-1)*w+x*y)*(∏ i ∈ s, i)) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} (_hs : 7 ≤ s.card)
        (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
        (_eq : 2*(∏ i ∈ s, scale i (e i)) ≤
          (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))),
        (2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i)) ∧ ∃ i ∈ s, i ≤ 3*s.card) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
        (_eq : 2*(∏ i ∈ s, scale i (e i)) ≤
          (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))),
        2*2^s.card*(∏ i ∈ s, (i-1)) ≤ (2^s.card+1)*(∏ i ∈ s, i)) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
    (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
      2*(∏ i ∈ s, denom i (e i) t)

  have telescoping : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      (p-1)*geom p (e+1) + 1 = p*p^e ∧
      (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e := local_facts.1
  have scale_pos : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      0 < scale p e := local_facts.2.1
  have coarse : ∀ {p e : ℕ} (_hp : 2 ≤ p) (_he : 0 < e),
      scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e := local_facts.2.2.1
  have closed : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
      (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e := local_facts.2.2.2.1
  have unique_middle : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i) (_he : ∀ i ∈ s, 0 < e i)
      (_oddFactor : ∃ i ∈ s, 3 ≤ i) (_ht : ∃ i ∈ s, t ≤ i^(e i)) (_eq : exactSum s e) (_h : saturated s e t),
      ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ p ≤ e p+1 ∧
        (∀ i ∈ s.erase p, e i+1 < p ∧ ¬ middle e t i) ∧
        (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t) := exact_cut.1
  have ordinary : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_eq : exactSum s e) (_h : ¬ saturated s e t),
      t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t) := thresholds.2.1

  have moment_product {n : ℕ} (hn : n ≠ 0) :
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

  have sigma_product {n : ℕ} (hn : n ≠ 0) :
      σ 1 n = ∏ p ∈ n.primeFactors, geom p (n.factorization p+1) := by
    simp only [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
      mul_one,geom]

  have identity {n : ℕ} (hn : n ≠ 0) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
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

  have product_scale {n : ℕ} (hn : n ≠ 0) :
      (∏ p ∈ n.primeFactors, scale p (n.factorization p)) = n*σ 0 n := by
    have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    simp only [scale,prod_mul_distrib,hn',← tau_product hn,mul_comm]

  have indivisible {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (hp : 3 ≤ p) (pp : Nat.Prime p)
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

  have past_support {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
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

  have smaller {p t e : ℕ} (h : 2 ≤ p) :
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

  have staircase (s : Finset ℕ) (e : ℕ → ℕ) (hs : s.Nonempty)
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i)
      (he : ∀ i ∈ s, 0 < e i) (oddFactor : ∃ i ∈ s, 3 ≤ i)
      (eq : (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))) :
      let k := 3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2
      (∏ i ∈ s, i^(e i)) ≤ k^(2^s.card-1) ∧
        (∀ i ∈ s, i^e i ≤ k * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) := by
    let k := 3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2
    have h (i : ℕ) (hi : i ∈ s) :
        i^e i ≤ k * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j := by
      by_cases h : ∀ j ∈ s, j < i^e i
      · have hnot := past_support hp pr he oddFactor ⟨i,hi,le_rfl⟩ eq h
        apply (ordinary hp he eq hnot).trans
        have q := Finset.prod_le_prod (s := s) (f := fun j => denom j (e j) (i^e i))
          (fun _ _ => Nat.zero_le _) fun j hj => smaller (hp j hj)
        rw [prod_mul_distrib,prod_mul_distrib,prod_pow,← prod_filter] at q
        unfold k
        rw [mul_assoc (3*s.card) (∏ i ∈ s, (e i+1)),mul_assoc (3*s.card)]
        exact Nat.mul_le_mul_left _ q
      push Not at h
      obtain ⟨j,hj,hij⟩ := h
      have z := hp j hj
      have sp : 0 < s.card := card_pos.mpr hs
      have fp : 0 < ∏ p ∈ s, (p-1) := prod_pos fun l hl => by have := hp l hl; omega
      have jm : j-1 ≤ ∏ p ∈ s, (p-1) := Nat.le_of_dvd fp (dvd_prod_of_mem _ hj)
      have pow : (∏ p ∈ s, (p-1)) ≤ (∏ p ∈ s, (p-1))^2 := by
        rw [_root_.pow_two]
        exact Nat.le_mul_of_pos_right _ fp
      have m : 2 ≤ 3*s.card*(∏ p ∈ s, (e p+1)) :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (tau_pos s e))
      have top : j ≤ k := le_trans (show j ≤ 2*(j-1) by omega)
        (Nat.mul_le_mul m (jm.trans pow))
      refine hij.trans (top.trans (Nat.le_mul_of_pos_right _ ?_))
      exact prod_pos fun l hl => by have := hp l (mem_filter.mp hl).1; positivity
    have pos (i : ℕ) (hi : i ∈ s) : 0 < i^e i := pow_pos (by have := hp i hi; omega) _
    refine ⟨?_,h⟩
    have u := sorted_bound s (fun i => i^e i) (fun _ => 1) k pos
        (fun i hi => by simpa only [pow_one] using h i hi)
    simp only [pow_one,prod_const] at u
    have fpos : 0 < ∏ i ∈ s, (i-1) := prod_pos fun i hi => by have := hp i hi; omega
    have tpos := tau_pos s e
    have sp := card_pos.mpr hs
    have kp : 0 < k := by unfold k; positivity
    apply Nat.le_of_mul_le_mul_left _ kp
    rw [← pow_succ',Nat.sub_add_cancel (by positivity : 0 < 2^s.card)]
    exact u

  have high_at_prime (s : Finset ℕ) (e : ℕ → ℕ)
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))) {p c : ℕ} (hm : p ∈ s) (hc : c ≤ ∏ i ∈ s.erase p, (e i+1)) :
      (∏ i ∈ s, i)*(c-(p-1)) ≤
        c*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1)))*p*(e p+1) := by
    have h (i : ℕ) (hi : i ∈ s) :
        0 < scale i (e i) ∧ (i-1)*moment i (e i+1)+geom i (e i+1)=i*scale i (e i) ∧
          (e i+1)*((i-1)*geom i (e i+1)) ≤ i*scale i (e i) := by
      obtain ⟨b,a⟩ := telescoping (hp i hi) (e i)
      refine ⟨scale_pos (hp i hi) _,a,?_⟩
      have m := Nat.mul_le_mul_left (e i+1) (show (i-1)*geom i (e i+1) ≤ i*i^(e i) by omega)
      unfold scale
      linarith only [m,b]
    have u := high_deficit s hm (fun i => moment i (e i+1)) (fun i => geom i (e i+1))
      (fun i => scale i (e i)) (fun i => e i+1) hc h eq
    have tmp := hp p hm
    have gt := (coarse tmp (show 0 < e p by have := he p hm; omega)).2.1
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^e p by positivity)
    rw [mul_assoc _ (e p+1)]
    exact (Nat.mul_le_mul_left _ gt.le).trans u

  have shrink {p x e : ℕ} (hp : 2 ≤ p) (he : 0 < e) (hw : p*(e+1) ≤ x) :
      x*((p-1)*moment p (e+1)) ≤ (x-1)*(p*scale p e) := by
    have mx := (coarse hp he).2.1
    have pos : 0 < x := lt_of_lt_of_le (by positivity) hw
    have m : p*scale p e ≤ x*geom p (e+1) := by
      unfold scale
      rw [← mul_assoc]
      exact Nat.mul_le_mul hw mx.le
    linarith only [m,congrArg (fun z : ℕ => x*z) (telescoping hp e).2,
      congrArg (fun z : ℕ => z*(p*scale p e)) (Nat.sub_add_cancel pos)]

  have pair_gap {s : Finset ℕ} {e : ℕ → ℕ} {p q x y w : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
      (hm : p ∈ s) (hn : q ∈ s) (hne : p ≠ q) (hx : p*(e p+1) ≤ x)
      (hy : q*(e q+1) ≤ y) (hw : w ≤ ∏ i ∈ s, (e i+1)) :
      2*(∏ i ∈ s, (i-1))*x*y*w ≤ ((x-1)*(y-1)*w+x*y)*(∏ i ∈ s, i) := by
    have a := scale_both (fun i => (i-1)*moment i (e i+1)) (fun i => i*scale i (e i))
      hm hn hne (fun i hi => by have := (telescoping (hp i hi) (e i)).2; omega)
      (shrink (hp p hm) (he p hm) hx) (shrink (hp q hn) (he q hn) hy)
    have b : (∏ i ∈ s, (e i+1)*((i-1)*geom i (e i+1))) ≤ ∏ i ∈ s, i*scale i (e i) := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro i hi
      have z := (telescoping (hp i hi) (e i)).1
      unfold scale
      rw [mul_left_comm i]
      exact Nat.mul_le_mul_left _ (by omega)
    simp only [prod_mul_distrib] at a b
    have c := (Nat.mul_le_mul_right _ hw).trans b
    apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ i ∈ s, scale i (e i) from
      prod_pos fun i hi => scale_pos (hp i hi) _)
    unfold exactSum at eq
    linarith only [Nat.mul_le_mul_left w a,Nat.mul_le_mul_left (x*y) c,
      congrArg (fun z : ℕ => (∏ i ∈ s, (i-1))*x*y*w*z) eq]

  have above_support {s : Finset ℕ} {e : ℕ → ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))) :
      2*2^s.card*(∏ i ∈ s, (i-1)) ≤ (2^s.card+1)*(∏ i ∈ s, i) := by
    have a : (∏ i ∈ s, (i-1)*moment i (e i+1)) ≤ ∏ i ∈ s, i*scale i (e i) := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => ?_
      have := (telescoping (hp i hi) (e i)).2
      omega
    have b : (∏ i ∈ s, 2*((i-1)*geom i (e i+1))) ≤ ∏ i ∈ s, i*scale i (e i) := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => ?_
      have z := (telescoping (hp i hi) (e i)).1
      have m := Nat.mul_le_mul_right (i*i^(e i)) (show 2 ≤ e i+1 by have := he i hi; omega)
      unfold scale
      linarith only [z,m,Nat.zero_le (i*i^(e i))]
    simp only [prod_mul_distrib,prod_const] at a b
    apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ i ∈ s, scale i (e i) from
      prod_pos fun i hi => scale_pos (hp i hi) _)
    linarith only [b,Nat.mul_le_mul_left (2^s.card) a,
      Nat.mul_le_mul_left (2^s.card*(∏ i ∈ s, (i-1))) eq]

  have high_gap {s : Finset ℕ} {e : ℕ → ℕ} (hs : 7 ≤ s.card)
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))) :
      (2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i)) ∧ ∃ i ∈ s, i ≤ 3*s.card := by
    have pos : 0 < ∏ i ∈ s, i := prod_pos fun i hi => by have := hp i hi; omega
    have ex : ∃ i ∈ s, i ≤ 3*s.card := by
      by_contra! h
      have thin := thin_support s (show 0 < 3*s.card by omega) (fun i hi => (h i hi).le)
      have bot : 2*(∏ i ∈ s, i) ≤ 3*(∏ i ∈ s, (i-1)) := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < s.card by omega)
        linarith only [thin]
      have top := above_support hp he eq
      have scale := Nat.mul_le_mul_right (∏ i ∈ s, i)
        (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
      linarith only [Nat.mul_le_mul_left (2^s.card) bot,top,scale,pos]
    refine ⟨?_,ex⟩
    obtain ⟨i,hi,sm⟩ := ex
    have exp (m : ℕ) (h : 7 ≤ m) : 3*m ≤ 2^(m-1) := by
      induction m, h using Nat.le_induction with
      | base => decide
      | succ k h ih =>
        rw [show k+1-1=k-1+1 by omega,pow_succ]
        omega
    have few := exp _ hs
    have h : 2^(s.card-1) ≤ ∏ j ∈ s.erase i, (e j+1) := by
      rw [← card_erase_of_mem hi,← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _)
        fun j hj => Nat.succ_le_succ (he j (mem_of_mem_erase hj))
    have top := high_at_prime s e hp he eq hi h
    by_contra! low
    rw [Nat.sub_eq_zero_of_le low,mul_zero,zero_mul,zero_mul] at top
    exact (Nat.not_le_of_lt (Nat.mul_pos pos (by omega))) top

  exact ⟨@identity,@product_scale,@indivisible,@past_support,@smaller,@staircase,@high_at_prime,@pair_gap,@high_gap,@above_support⟩

-- Seven prime divisors and bounds along the ordered powers.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma count_seven :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
      (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))
    ∀ {s : Finset ℕ} {e : ℕ → ℕ} (_hs : s.card=7)
        (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
        (_eq : exactSum s e),
        (∃ q ∈ ({23,29,31} : Finset ℕ), s={5,7,11,13,17,19,q}) ∧
        (∏ i ∈ s, (e i+1)) ≤ 2^58 ∧
        (∀ i ∈ s, i^e i ≤ 2^112 * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) ∧
        (∀ i ∈ s, i^e i ≤ 21*(∏ j ∈ s, (e j+1))*
          (∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j)*
          (∏ j ∈ s.filter (fun j => i^e i ≤ j^e j), (j-1))^2) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
    (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
      2*(∏ i ∈ s, denom i (e i) t)

  have ordinary : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_eq : exactSum s e) (_h : ¬ saturated s e t),
      t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t) := thresholds.2.1
  have past_support : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i) (_he : ∀ i ∈ s, 0 < e i)
      (_oddFactor : ∃ i ∈ s, 3 ≤ i) (_ht : ∃ i ∈ s, t ≤ i^(e i))
      (_eq : exactSum s e) (_past : ∀ i ∈ s, i < t),
      ¬ saturated s e t := scales.2.2.2.1
  have staircase : ∀ (s : Finset ℕ) (e : ℕ → ℕ) (_hs : s.Nonempty)
      (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i)
      (_he : ∀ i ∈ s, 0 < e i) (_oddFactor : ∃ i ∈ s, 3 ≤ i)
      (_eq : (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))),
      let k := 3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2
      (∏ i ∈ s, i^(e i)) ≤ k^(2^s.card-1) ∧
        (∀ i ∈ s, i^e i ≤ k * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) := scales.2.2.2.2.2.1
  have high_at_prime : ∀ (s : Finset ℕ) (e : ℕ → ℕ)
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))) {p c : ℕ} (_hm : p ∈ s) (_hc : c ≤ ∏ i ∈ s.erase p, (e i+1)),
      (∏ i ∈ s, i)*(c-(p-1)) ≤
        c*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1)))*p*(e p+1) := scales.2.2.2.2.2.2.1
  have pair_gap : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {p q x y w : ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i) (_eq : exactSum s e)
      (_hm : p ∈ s) (_hn : q ∈ s) (_hne : p ≠ q) (_hx : p*(e p+1) ≤ x)
      (_hy : q*(e q+1) ≤ y) (_hw : w ≤ ∏ i ∈ s, (e i+1)),
      2*(∏ i ∈ s, (i-1))*x*y*w ≤ ((x-1)*(y-1)*w+x*y)*(∏ i ∈ s, i) := scales.2.2.2.2.2.2.2.1
  have high_gap : ∀ {s : Finset ℕ} {e : ℕ → ℕ} (_hs : 7 ≤ s.card)
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))),
      (2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i)) ∧ ∃ i ∈ s, i ≤ 3*s.card := scales.2.2.2.2.2.2.2.2.1

  have last_pair {s : Finset ℕ} {e : ℕ → ℕ}
      (ls : s = {5,7,11,13,17,19,37}) (hs : s.card=7)
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (t : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ i^e i ≤ 2^151 ∧ j^e j ≤ (2^151)^2)
      (eq : exactSum s e) : False := by
    have r : (∏ i ∈ s, i) = 59814755 := by rw [ls]; decide +kernel
    have f : (∏ i ∈ s, (i-1)) = 29859840 := by rw [ls]; decide +kernel
    have sm (i : ℕ) (hi : i ∈ s) : i ≤ 37 := by
      rw [ls] at hi
      simp only [mem_insert,mem_singleton] at hi
      omega
    have lo (i : ℕ) (hi : i ∈ s) : 5 ≤ e i+1 := by
      have low : 2^(s.card-1) ≤ ∏ j ∈ s.erase i, (e j+1) := by
        rw [← card_erase_of_mem hi,← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _)
          fun j hj => Nat.succ_le_succ (he j (mem_of_mem_erase hj))
      have top := high_at_prime s e hp he (le_of_eq eq.symm) hi low
      rw [r,f,hs] at top
      have ht := top.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sm i hi)))
      have := sm i hi
      omega
    have large : 5^7 ≤ ∏ i ∈ s, (e i+1) := by
      rw [← hs,← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) lo
    obtain ⟨i,hi,j,hj,d,xi,yj⟩ := t
    by_cases z : i=37
    · have l : i*(e i+1) ≤ 1100 :=
        small_weight (hp i hi) xi (by rw [z]; decide)
      have m : j*(e j+1) ≤ 1400 := by
        apply small_weight (hp j hj) yj
        rw [ls] at hj
        simp only [mem_insert,mem_singleton] at hj
        rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals first | decide +kernel | exact (d z).elim
      have h := pair_gap hp he eq hi hj d l m large
      rw [r,f] at h
      exact (by decide : ¬(2*29859840*1100*1400*5^7 ≤
        ((1100-1)*(1400-1)*5^7+1100*1400)*59814755)) h
    have l : i*(e i+1) ≤ 700 := by
      apply small_weight (hp i hi) xi
      rw [ls] at hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | decide +kernel | exact (z rfl).elim
    have m : j*(e j+1) ≤ 2200 := by
      apply small_weight (hp j hj) yj
      rw [ls] at hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have h := pair_gap hp he eq hi hj d l m large
    rw [r,f] at h
    exact (by decide : ¬(2*29859840*700*2200*5^7 ≤
      ((700-1)*(2200-1)*5^7+700*2200)*59814755)) h

  have three_sets {s : Finset ℕ} {e : ℕ → ℕ} (hs : s.card=7)
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (eq : exactSum s e) :
      (∃ q ∈ ({23,29,31} : Finset ℕ), s={5,7,11,13,17,19,q}) ∧
      (∏ i ∈ s, i^e i) < 3^14000 ∧
      (∀ i ∈ s, i^e i ≤ 2^151 * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) := by
    have hp (i : ℕ) (hi : i ∈ s) := (pr i hi).1.two_le
    have hh (i : ℕ) (hi : i ∈ s) : 3 ≤ i := le_trans (by decide) (pr i hi).2
    obtain ⟨q,hq,l⟩ := seven_set hs pr (high_gap hs.ge hp he (le_of_eq eq.symm)).1
    have f : (∏ i ∈ s, (i-1)) ≤ 29859840 := by
      rw [l]
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
    obtain ⟨j,hj⟩ := card_pos.mp (show 0<s.card by omega)
    have steps := staircase s e ⟨j,hj⟩ hp (fun i hi => (pr i hi).1) he ⟨j,hj,hh j hj⟩ eq
    dsimp only at steps
    rw [hs] at steps
    have upper := light_seven (prod_power_pos hp) f (odd_tau hh hs.le) steps.1
    have stair (i : ℕ) (hi : i ∈ s) := (steps.2 i hi).trans (Nat.mul_le_mul_right _ upper.2)
    refine ⟨⟨q,?_,l⟩,upper.1,stair⟩
    have pq := first_pair (a:=fun i => i^e i) (by positivity : 0<2^151) (by omega : 2 ≤ s.card) stair
    have no : q ≠ 37 := fun h => last_pair (by rwa [h] at l) hs hp he pq eq
    simp only [mem_insert,mem_singleton] at hq ⊢
    omega

  have tail_step {s : Finset ℕ} {e : ℕ → ℕ}
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ i < 32)
      (he : ∀ i ∈ s, 0 < e i) (hs : s.card = 7) (eq : exactSum s e)
      (i : ℕ) (hi : i ∈ s) :
      i^e i ≤ 21*(∏ j ∈ s, (e j+1))*
        (∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j)*
        (∏ j ∈ s.filter (fun j => i^e i ≤ j^e j), (j-1))^2 := by
    let t := i^e i
    have hp (j : ℕ) (hj : j ∈ s) := (pr j hj).1.two_le
    have m (j : ℕ) (hj : j ∈ s) : 3 ≤ j := le_trans (by decide) (pr j hj).2.1
    by_cases big : ∀ j ∈ s, j < t
    · have no := past_support hp (fun j hj => (pr j hj).1) he ⟨i,hi,m i hi⟩ ⟨i,hi,le_rfl⟩ eq big
      have d (j : ℕ) (hj : j ∈ s) : denom j (e j) t =
          (e j+1)*(if j^e j < t then j^e j else 1)*(if t ≤ j^e j then j-1 else 1)^2 := by
        unfold denom scale
        rw [if_neg (not_le_of_gt (big j hj))]
        by_cases h : t ≤ j^e j
        · simp only [if_pos h,if_neg (not_lt.mpr h),mul_one]
        · simp only [if_neg h,if_pos (lt_of_not_ge h),one_pow,mul_one]
      have lim := ordinary hp he eq no
      rw [prod_congr rfl d,prod_mul_distrib,prod_mul_distrib,prod_pow,← prod_filter,← prod_filter,
        hs,← mul_assoc,← mul_assoc] at lim
      exact lim
    push Not at big
    obtain ⟨j,hj,b⟩ := big
    have q : 0 < ∏ l ∈ s.filter (fun l => l^e l < i^e i), l^e l :=
      prod_pos fun l hl => pow_pos (pr l (mem_filter.mp hl).1).1.pos _
    have f : 0 < (∏ l ∈ s.filter (fun l => i^e i ≤ l^e l), (l-1))^2 :=
      pow_pos (prod_pos fun l hl => by have := hp l (mem_filter.mp hl).1; omega) _
    have tm : 2^s.card ≤ ∏ l ∈ s, (e l+1) := by
      rw [← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) fun l hl => Nat.succ_le_succ (he l hl)
    rw [hs] at tm
    have uj := (pr j hj).2.2
    exact b.trans ((show j ≤ 21*(∏ l ∈ s, (e l+1)) by omega).trans
      ((Nat.le_mul_of_pos_right _ q).trans (Nat.le_mul_of_pos_right _ f)))

  have rank_bound {s : Finset ℕ} {e : ℕ → ℕ} (a : ∃ q ∈ ({23,29,31} : Finset ℕ),
        s={5,7,11,13,17,19,q}) (hs : s.card=7)
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (eq : exactSum s e) :
      (∏ i ∈ s, (e i+1)) ≤ 2^58 ∧
      21*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2 ≤ 2^112 := by
    obtain ⟨q,hq,l⟩ := a
    have small : (∏ i ∈ s, (i-1)) ≤ 24883200 ∧ (∏ i ∈ s, Nat.log 2 i)=2304 ∧
        (∀ j ∈ s, j<32) := by
      rw [l]
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl <;> decide +kernel
    have hp (i : ℕ) (hi : i ∈ s) := (pr i hi).1.two_le
    have pos (i : ℕ) (hi : i ∈ s) := And.intro (hp i hi) (small.2.2 i hi)
    have st := (three_sets hs pr he eq).2.2
    have b := staircase s e ⟨5,by rw [l];simp⟩ hp (fun i hi => (pr i hi).1) he
      ⟨5,by rw [l];simp,by decide⟩ eq
    dsimp only at b
    rw [hs] at b
    let τ := ∏ i ∈ s, (e i+1)
    let K := 21*τ*(∏ i ∈ s, (i-1))^2
    have lim (k : ℕ) (h : K ≤ 2^k) : τ*2304 ≤ (k+4)^7*2^21 := by
      have u := height_product (e:=e) (k:=k) hs pos
        (fun i hi => (b.2 i hi).trans (Nat.mul_le_mul_right _ h))
      rw [small.2.1] at u
      exact u
    have basic := height_product (e:=e) hs pos st
    rw [small.2.1] at basic
    have f : K ≤ 21*τ*24883200^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small.1 2)
    change τ*2304 ≤ _ at basic
    have b1 : K ≤ 2^115 := by omega
    have c1 := lim 115 b1
    have b2 : K ≤ 2^112 := by omega
    have c2 := lim 112 b2
    exact ⟨show τ ≤ 2^58 by omega,b2⟩

  have search_region {s : Finset ℕ} {e : ℕ → ℕ} (hs : s.card=7)
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (eq : exactSum s e) :
      (∃ q ∈ ({23,29,31} : Finset ℕ), s={5,7,11,13,17,19,q}) ∧
      (∏ i ∈ s, (e i+1)) ≤ 2^58 ∧
      (∀ i ∈ s, i^e i ≤ 2^112 * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) ∧
      (∀ i ∈ s, i^e i ≤ 21*(∏ j ∈ s, (e j+1))*
        (∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j)*
        (∏ j ∈ s.filter (fun j => i^e i ≤ j^e j), (j-1))^2) := by
    have a := (three_sets hs pr he eq).1
    have b := rank_bound a hs pr he eq
    have sm : ∀ i ∈ s, i<32 := by
      obtain ⟨q,hq,l⟩ := a
      rw [l]
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl <;> decide +kernel
    obtain ⟨j,hj⟩ := card_pos.mp (show 0<s.card by omega)
    have st := staircase s e ⟨j,hj⟩ (fun i hi => (pr i hi).1.two_le) (fun i hi => (pr i hi).1)
      he ⟨j,hj,le_trans (by decide) (pr j hj).2⟩ eq
    dsimp only at st
    rw [hs] at st
    refine ⟨a,b.1,fun i hi => (st.2 i hi).trans (Nat.mul_le_mul_right _ b.2),?_⟩
    exact tail_step (fun i hi => ⟨(pr i hi).1,(pr i hi).2,sm i hi⟩) he hs eq

  exact @search_region

-- Eight prime divisors and an extra marker for the largest prime.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma eight_levels :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    let numer (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then p*((e+1)*(p-1)-1)
      else moment p (e+1)
    let numerG (p e t : ℕ) :=
      if t ≤ p then 1
      else if t ≤ p^e then p*(p-1)
      else geom p (e+1)
    let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
      (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))
    (∀ {p e t : ℕ} (_hp : 5 ≤ p) (_he : 0 < e),
        7*numerG p e t ≤ 4*numer p e t) ∧
    (∀ {s : Finset ℕ} {r : ℕ} (_hs : s.card=8)
        (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
        (_phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
        (_hr : r ∈ s) (_mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
        (_he : ∀ i ∈ s, 0 < e i) (_eq : exactSum s e),
        let k := 24*(∏ i ∈ s, (e i+1))*(∏ i ∈ s.erase r, (i-1))^2
        ∀ t : ℕ, (∃ i ∈ s, t ≤ i^e i) →
          t ≤ k * (if r < t then r^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j) ∧
    (∀ {s : Finset ℕ} {r : ℕ} (_hs : s.card=8)
        (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
        (_phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
        (_hr : r ∈ s) (_mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
        (_he : ∀ i ∈ s, 0 < e i) (_eq : exactSum s e),
        let k := 24*(∏ i ∈ s, (e i+1))*(∏ i ∈ s.erase r, (i-1))^2
        k ≤ 2^147 ∧ (∏ i ∈ s, (e i+1)) ≤ 2^91 ∧ r ≤ (2^147)^128 ∧
        (∏ i ∈ s, i^e i) ≤ (2^147)^(3*2^8) ∧
        (∀ i ∈ s, i^e i ≤ (2^147)^(3*2^((s.filter fun j => j^e j < i^e i).card)))) ∧
    (∀ {s : Finset ℕ} {r : ℕ} (_hs : s.card=8)
        (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
        (_phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
        (_hr : r ∈ s) (_mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
        (_he : ∀ i ∈ s, 0 < e i) (_eq : exactSum s e) (_far : 2^294 < r),
        ∃ q ∈ ({23,29,31} : Finset ℕ), s.erase r = {5,7,11,13,17,19,q}) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
    (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
      2*(∏ i ∈ s, denom i (e i) t)

  have ratio_near : ∀ {p : ℕ} (_hp : 2 ≤ p) (e t : ℕ),
      0 < numerG p e t ∧ e * numerG p e t ≤ numer p e t ∧
      (e * numerG p e t = numer p e t → p=2 ∧ p<t ∧ t≤p^e) := exact_cut.2.2.1
  have driver : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i) (_he : ∀ i ∈ s, 0 < e i)
      (_oddFactor : ∃ i ∈ s, 3 ≤ i) (_ht : ∃ i ∈ s, t ≤ i^(e i)) (_eq : exactSum s e) (_h : saturated s e t),
      ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ (∀ i ∈ s, middle e t i → i ≤ e p+1) ∧
        (∀ i ∈ s.erase p, e i+1 < p) ∧
        (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t) := exact_cut.2.2.2.2.2.2.2.2.1
  have ordinary : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_eq : exactSum s e) (_h : ¬ saturated s e t),
      t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t) := thresholds.2.1
  have past_support : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i) (_he : ∀ i ∈ s, 0 < e i)
      (_oddFactor : ∃ i ∈ s, 3 ≤ i) (_ht : ∃ i ∈ s, t ≤ i^(e i))
      (_eq : exactSum s e) (_past : ∀ i ∈ s, i < t),
      ¬ saturated s e t := scales.2.2.2.1
  have smaller : ∀ {p t e : ℕ} (_h : 2 ≤ p),
      denom p e t ≤ ((e+1)*(p-1)^2)*(if p^e < t then p^e else 1) := scales.2.2.2.2.1
  have high_at_prime : ∀ (s : Finset ℕ) (e : ℕ → ℕ)
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))) {p c : ℕ} (_hm : p ∈ s) (_hc : c ≤ ∏ i ∈ s.erase p, (e i+1)),
      (∏ i ∈ s, i)*(c-(p-1)) ≤
        c*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1)))*p*(e p+1) := scales.2.2.2.2.2.2.1
  have pair_gap : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {p q x y w : ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i) (_eq : exactSum s e)
      (_hm : p ∈ s) (_hn : q ∈ s) (_hne : p ≠ q) (_hx : p*(e p+1) ≤ x)
      (_hy : q*(e q+1) ≤ y) (_hw : w ≤ ∏ i ∈ s, (e i+1)),
      2*(∏ i ∈ s, (i-1))*x*y*w ≤ ((x-1)*(y-1)*w+x*y)*(∏ i ∈ s, i) := scales.2.2.2.2.2.2.2.1

  have near_five {p e t : ℕ} (hp : 5 ≤ p) (he : 0 < e) :
      7*numerG p e t ≤ 4*numer p e t := by
    by_cases many : 2 ≤ e
    · have h := (ratio_near (by omega : 2 ≤ p) e t).2.1
      have le := (Nat.mul_le_mul_right (numerG p e t) many).trans h
      omega
    have eq : e=1 := by omega
    subst e
    unfold numerG numer
    split
    · decide
    split
    · rw [mul_left_comm 7 p, mul_left_comm 4 p]
      exact Nat.mul_le_mul_left _ (by omega)
    simp only [geom,moment,sum_range_succ,sum_range_zero,pow_zero,pow_one]
    omega

  have no_small_middle {s : Finset ℕ} {e : ℕ → ℕ} {r t : ℕ}
      (hs : s.card=8) (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (eq : exactSum s e) (hr : r ∈ s) (small : ∀ i ∈ s.erase r, i ≤ 37)
      (ht : t ≤ r) (htop : ∃ i ∈ s, t ≤ i^e i) :
      ¬ saturated s e t := by
    intro sat
    have hp (i : ℕ) (hi : i ∈ s) := (pr i hi).1.two_le
    obtain ⟨p,hp',_,mid,_,_,bad⟩ :=
      driver hp (fun i hi => (pr i hi).1) he ⟨r,hr,le_trans (by decide) (pr r hr).2⟩ htop eq sat
    have bound := small p (mem_erase.mpr ⟨(mid.1.trans_le ht).ne,hp'⟩)
    have cmp : (∏ i ∈ s.erase p, 7*numerG i (e i) t) ≤ ∏ i ∈ s.erase p, 4*numer i (e i) t := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro i hi
      have h := mem_of_mem_erase hi
      exact near_five (pr i h).2 (he i h)
    rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_erase_of_mem hp',hs] at cmp
    have pos : 0 < ∏ i ∈ s.erase p, numerG i (e i) t :=
      prod_pos fun i hi => (ratio_near (hp i (mem_of_mem_erase hi)) _ _).1
    have lim := bad.trans (Nat.mul_le_mul_right _ (show p-1 ≤ 36 by omega))
    omega

  have marker_local {p t e : ℕ} (hp : 2 ≤ p) :
      denom p e t ≤ ((e+1)*(if p < t then p^2 else 1))*(if p^e < t then p^e else 1) := by
    have a : 0 < p^e := by positivity
    have b : 0 < (if p^e < t then p^e else 1) := by split <;> omega
    by_cases h : p < t
    · rw [if_pos h]
      exact (smaller hp).trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)))
    rw [if_neg h,mul_one]
    unfold denom
    rw [if_pos (le_of_not_gt h)]
    exact Nat.le_mul_of_pos_right _ b

  have marker_denom {s : Finset ℕ} {e : ℕ → ℕ} {r t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (hr : r ∈ s) :
      (∏ i ∈ s, denom i (e i) t) ≤
        (∏ i ∈ s, (e i+1))*(∏ i ∈ s.erase r, (i-1))^2*(if r < t then r^2 else 1)*
        (∏ i ∈ s.filter (fun i => i^e i < t), i^e i) := by
    have h := Finset.prod_le_prod (s:=s.erase r) (f:=fun i => denom i (e i) t)
      (fun _ _ => Nat.zero_le _) fun i hi => smaller (hp i (mem_of_mem_erase hi))
    rw [prod_mul_distrib,prod_mul_distrib,prod_pow] at h
    rw [prod_filter,← mul_prod_erase s (fun i => denom i (e i) t) hr,
      ← mul_prod_erase s (fun i => e i+1) hr,
      ← mul_prod_erase s (fun i => if i^e i < t then i^e i else 1) hr]
    exact (Nat.mul_le_mul (marker_local (hp r hr)) h).trans_eq (by ac_rfl)

  have marker_step {s : Finset ℕ} {r : ℕ} (hs : s.card=8)
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
      (phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
      (hr : r ∈ s) (mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
      (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e) :
      let k := 24*(∏ i ∈ s, (e i+1))*(∏ i ∈ s.erase r, (i-1))^2
      ∀ t : ℕ, (∃ i ∈ s, t ≤ i^e i) →
        t ≤ k * (if r < t then r^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j := by
    intro k t ht
    have hp (i : ℕ) (hi : i ∈ s) := (pr i hi).1.two_le
    by_cases tiny : t ≤ 3009
    · have low : 2^s.card ≤ ∏ j ∈ s, (e j+1) := by
        rw [← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => Nat.succ_le_succ (he i hi)
      rw [hs] at low
      have f : 0 < ∏ i ∈ s.erase r, (i-1) :=
        prod_pos fun i hi => by have := hp i (mem_of_mem_erase hi); omega
      have rp := (pr r hr).1.pos
      have m : 0 < if r < t then r^2 else 1 := by split <;> positivity
      have pos : 0 < ∏ j ∈ s.filter (fun j => j^e j < t), j^e j :=
        prod_pos fun i hi => pow_pos (pr i (mem_filter.mp hi).1).1.pos _
      have b : t ≤ k := le_trans (show t ≤ 24*(∏ j ∈ s, (e j+1)) by omega)
        (Nat.le_mul_of_pos_right _ (pow_pos f _))
      exact b.trans ((Nat.le_mul_of_pos_right _ m).trans (Nat.le_mul_of_pos_right _ pos))
    have no : ¬ saturated s e t := by
      by_cases small : t ≤ r
      · obtain ⟨q,hq,l⟩ := (support_eight hs pr phi hr mx).2.2.2 (by omega)
        apply no_small_middle hs pr he eq hr _ small ht
        intro i hi
        rw [l] at hi
        simp only [mem_insert,mem_singleton] at hq hi
        omega
      exact past_support hp (fun i hi => (pr i hi).1) he ⟨r,hr,le_trans (by decide) (pr r hr).2⟩
        ht eq fun i hi => (mx i hi).trans_lt (lt_of_not_ge small)
    have limit := (ordinary hp he eq no).trans (Nat.mul_le_mul_left _ (marker_denom hp hr))
    rw [hs] at limit
    unfold k
    simpa only [mul_assoc,show 3*8=24 by decide] using limit

  have compact_eight {s : Finset ℕ} {r : ℕ} (hs : s.card=8)
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
      (phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
      (hr : r ∈ s) (mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
      (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e) :
      let k := 24*(∏ i ∈ s, (e i+1))*(∏ i ∈ s.erase r, (i-1))^2
      k ≤ 2^147 ∧ (∏ i ∈ s, (e i+1)) ≤ 2^91 ∧ r ≤ (2^147)^128 ∧
      (∏ i ∈ s, i^e i) ≤ (2^147)^(3*2^8) ∧
      (∀ i ∈ s, i^e i ≤ (2^147)^(3*2^((s.filter fun j => j^e j < i^e i).card))) := by
    intro k
    have h := marker_step hs pr phi hr mx he eq
    have hp (i : ℕ) (hi : i ∈ s) := (pr i hi).1.two_le
    have hh (i : ℕ) (hi : i ∈ s) : 3 ≤ i := le_trans (by decide) (pr i hi).2
    have f := (support_eight hs pr phi hr mx).2.1
    have pos : 0 < k := by
      have fp : 0 < ∏ i ∈ s.erase r, (i-1) :=
        prod_pos fun i hi => by have := hp i (mem_of_mem_erase hi); omega
      have t := tau_pos s e
      unfold k
      positivity
    have zero : 0 ∉ s := fun z => by have := hp 0 z; omega
    have rx : r ≤ r^e r := Nat.le_self_pow (he r hr).ne' _
    have ext := marked_size (s:=s) (k:=k) (r:=r) (fun i => i^e i) zero
      (fun i hi => pow_pos (pr i hi).1.pos _) (pr r hr).1.pos ⟨r,hr,rx⟩ pos h
    rw [hs] at ext
    have lim : k ≤ 2^211 := light_eight (prod_power_pos hp) f (odd_tau hh hs.le) ext.2.1
    have upper (l : ℕ) (hk : k ≤ 2^l) :
        (∏ i ∈ s, (e i+1)) ≤ (3*l+2)^8*2^20 :=
      eight_tau hs (fun i hi => (pr i hi).2) fun i hi =>
        (ext.2.2 i hi).trans (Nat.pow_le_pow_left hk _)
    have size : k ≤ 24*(∏ i ∈ s, (e i+1))*59719680^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f 2)
    have c0 := upper 211 lim
    have k1 : k ≤ 2^151 := by omega
    have c1 := upper 151 k1
    have k2 : k ≤ 2^147 := by omega
    refine ⟨k2,by omega,?_,?_,?_⟩
    · exact ext.1.trans (Nat.pow_le_pow_left k2 _)
    · have step (x y v n : ℕ) (h : x ≤ y) (le : n ≤ x^v) : n ≤ y^v :=
        le.trans (Nat.pow_le_pow_left h v)
      exact step _ _ _ _ k2 ext.2.1
    · exact fun i hi => (ext.2.2 i hi).trans (Nat.pow_le_pow_left k2 _)

  have exclude_eight_far {s : Finset ℕ} {r : ℕ} (hs : s.card=8)
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
      (phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
      (hr : r ∈ s) (mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
      (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e) (far : (2^147)^2 < r)
      (ls : s.erase r = {5,7,11,13,17,19,37}) : False := by
    have hp (i : ℕ) (hi : i ∈ s) := (pr i hi).1.two_le
    have large : 1000000 ≤ r := le_trans (by decide +kernel : 1000000 ≤ (2^147)^2) far.le
    have R : (∏ i ∈ s, i) = 59814755*r := by
      rw [← prod_erase_mul s (fun i => i) hr,ls]
      exact congrArg (fun w : ℕ => w*r) (by decide +kernel :
        (∏ i ∈ ({5,7,11,13,17,19,37} : Finset ℕ), i) = 59814755)
    have F : (∏ i ∈ s, (i-1)) = 29859840*(r-1) := by
      rw [← prod_erase_mul s (fun i => i-1) hr,ls]
      exact congrArg (fun w : ℕ => w*(r-1)) (by decide +kernel :
        (∏ i ∈ ({5,7,11,13,17,19,37} : Finset ℕ), (i-1)) = 29859840)
    have lo (i : ℕ) (hi : i ∈ s.erase r) : 5 ≤ e i+1 := by
      have mi := mem_of_mem_erase hi
      have low : 2^(s.card-1) ≤ ∏ j ∈ s.erase i, (e j+1) := by
        rw [← card_erase_of_mem mi,← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _)
          fun j hj => Nat.succ_le_succ (he j (mem_of_mem_erase hj))
      have top := high_at_prime s e hp he (le_of_eq eq.symm) mi low
      rw [R,F,hs] at top
      have sm : i ≤ 37 := by
        rw [ls] at hi
        simp only [mem_insert,mem_singleton] at hi
        omega
      by_contra! h
      have bad := top.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ sm)
        (show e i+1 ≤ 4 by omega))
      have lower := Nat.mul_le_mul_left (59814755*r) (show 92 ≤ 2^(8-1)-(i-1) by omega)
      have cmp := lower.trans bad
      omega
    have high : 5^7 ≤ ∏ i ∈ s, (e i+1) := by
      rw [← prod_erase_mul s (fun i => e i+1) hr]
      refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      rw [show 7 = (s.erase r).card by rw [card_erase_of_mem hr,hs],← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) lo
    have k := (compact_eight hs pr phi hr mx he eq).1
    have bound (t : ℕ) (ht : t ≤ r) (ha : ∃ i ∈ s, t ≤ i^e i) :
        t ≤ 2^147 * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j := by
      have step := marker_step hs pr phi hr mx he eq t ha
      rw [if_neg (not_lt.mpr ht),mul_one] at step
      exact step.trans (Nat.mul_le_mul_right _ k)
    obtain ⟨i,hi,j,hj,d,xi,yj⟩ := clipped_pair (fun i => i^e i)
      (by decide : 0 < 2^147) (by omega : 2 ≤ s.card) far bound
    have sm (i : ℕ) (h : i ∈ s) (b : i^e i ≤ (2^147)^2) : i ∈ s.erase r := by
      refine mem_erase.mpr ⟨?_,h⟩
      intro z
      subst i
      exact (not_le_of_gt far) ((Nat.le_self_pow (he r hr).ne' _).trans b)
    have mi := sm i hi (xi.trans (by decide +kernel))
    have mj := sm j hj yj
    rw [ls] at mi mj
    rcases weight_both e mi mj (hp i hi) (hp j hj) d xi yj with ⟨l,m⟩ | ⟨l,m⟩
    · have h := pair_gap hp he eq hi hj d l m high
      rw [R,F] at h
      omega
    · have h := pair_gap hp he eq hi hj d l m high
      rw [R,F] at h
      omega

  have after_eight_far {s : Finset ℕ} {r : ℕ} (hs : s.card=8)
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
      (phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
      (hr : r ∈ s) (mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
      (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e) (far : 2^294 < r) :
      ∃ q ∈ ({23,29,31} : Finset ℕ), s.erase r = {5,7,11,13,17,19,q} := by
    have big : 3010 ≤ r := le_trans (by decide +kernel : 3010 ≤ 2^294) far.le
    obtain ⟨q,hq,l⟩ := (support_eight hs pr phi hr mx).2.2.2 big
    have bx : (2^147)^2 < r := by rw [← pow_mul,show 147*2=294 by decide]; exact far
    have ne : q ≠ 37 := fun h => exclude_eight_far hs pr phi hr mx he eq bx (by rwa [h] at l)
    refine ⟨q,?_,l⟩
    simp only [mem_insert,mem_singleton] at hq ⊢
    omega

  exact ⟨@near_five,@marker_step,@compact_eight,@after_eight_far⟩

-- Summing the rank weights improves the totient inequality.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma eight_margin :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
      (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))
    (∀ {s : Finset ℕ} {r : ℕ} (_hs : s.card=8)
        (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
        (_phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
        (_hr : r ∈ s) (_mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
        (_he : ∀ i ∈ s, 0 < e i) (_eq : exactSum s e),
        2000*(∏ i ∈ s, (i-1)) < 999*(∏ i ∈ s, i)) ∧
    (∀ {s : Finset ℕ} {r : ℕ} (_hs : s.card=8)
        (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
        (_phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
        (_hr : r ∈ s) (_mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
        (_he : ∀ i ∈ s, 0 < e i) (_eq : exactSum s e) (_far : 743 < r),
        ∃ q ∈ ({23,29,31,37} : Finset ℕ), s.erase r = {5,7,11,13,17,19,q}) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))

  have telescoping : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      (p-1)*geom p (e+1) + 1 = p*p^e ∧
      (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e := local_facts.1
  have scale_pos : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      0 < scale p e := local_facts.2.1
  have coarse : ∀ {p e : ℕ} (_hp : 2 ≤ p) (_he : 0 < e),
      scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e := local_facts.2.2.1
  have staircase : ∀ (s : Finset ℕ) (e : ℕ → ℕ) (_hs : s.Nonempty)
      (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i)
      (_he : ∀ i ∈ s, 0 < e i) (_oddFactor : ∃ i ∈ s, 3 ≤ i)
      (_eq : (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))),
      let k := 3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2
      (∏ i ∈ s, i^(e i)) ≤ k^(2^s.card-1) ∧
        (∀ i ∈ s, i^e i ≤ k * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) := scales.2.2.2.2.2.1
  have high_at_prime : ∀ (s : Finset ℕ) (e : ℕ → ℕ)
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))) {p c : ℕ} (_hm : p ∈ s) (_hc : c ≤ ∏ i ∈ s.erase p, (e i+1)),
      (∏ i ∈ s, i)*(c-(p-1)) ≤
        c*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1)))*p*(e p+1) := scales.2.2.2.2.2.2.1
  have compact_eight : ∀ {s : Finset ℕ} {r : ℕ} (_hs : s.card=8)
      (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
      (_phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
      (_hr : r ∈ s) (_mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
      (_he : ∀ i ∈ s, 0 < e i) (_eq : exactSum s e),
      let k := 24*(∏ i ∈ s, (e i+1))*(∏ i ∈ s.erase r, (i-1))^2
      k ≤ 2^147 ∧ (∏ i ∈ s, (e i+1)) ≤ 2^91 ∧ r ≤ (2^147)^128 ∧
      (∏ i ∈ s, i^e i) ≤ (2^147)^(3*2^8) ∧
      (∀ i ∈ s, i^e i ≤ (2^147)^(3*2^((s.filter fun j => j^e j < i^e i).card))) := eight_levels.2.2.1

  have x_power_eight {s : Finset ℕ} {r : ℕ} (hs : s.card=8)
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
      (phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
      (hr : r ∈ s) (mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
      (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e) (hr' : r ≤ 3009) :
      ∀ i ∈ s, i^e i ≤ (2^159)^(2^((s.filter fun j => j^e j < i^e i).card)) := by
    let k := 24*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2
    have hp (i : ℕ) (hi : i ∈ s) := (pr i hi).1.two_le
    have hk : k ≤ 2^171 := by
      have low := (compact_eight hs pr phi hr mx he eq).1
      unfold k
      rw [← prod_erase_mul s (fun i => i-1) hr,mul_pow,← mul_assoc]
      exact (Nat.mul_le_mul low
        (Nat.pow_le_pow_left (show r-1 ≤ 3008 by omega) 2)).trans (by decide)
    have st := staircase s e ⟨r,hr⟩ hp (fun i hi => (pr i hi).1) he
      ⟨r,hr,le_trans (by decide) (pr r hr).2⟩ eq
    dsimp only at st
    rw [hs] at st
    have b (i : ℕ) (hi : i ∈ s) := rank_ceiling (fun j => j^e j)
      (k:=k) (fun j hj => pow_pos (pr j hj).1.pos _) st.2 i hi
    have ht := eight_tau (e:=e) (k:=57) hs (fun i hi => (pr i hi).2) fun i hi => by
      have z := (b i hi).trans (Nat.pow_le_pow_left hk _)
      rw [← pow_mul] at z ⊢
      rw [← mul_assoc]
      exact z
    have f : (∏ i ∈ s, (i-1)) ≤ 59719680*3008 := by
      rw [← prod_erase_mul s (fun i => i-1) hr]
      exact Nat.mul_le_mul (support_eight hs pr phi hr mx).2.1 (by omega)
    have h : k ≤ 2^159 := (Nat.mul_le_mul (Nat.mul_le_mul_left 24 ht)
      (Nat.pow_le_pow_left f 2)).trans (by decide)
    exact fun i hi => (b i hi).trans (Nat.pow_le_pow_left h _)

  have oct_total {s : Finset ℕ} {r : ℕ} (hs : s.card=8)
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
      (phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
      (hr : r ∈ s) (mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
      (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e) (hr' : r ≤ 3009) :
      132000 ≤ ∑ i ∈ s, 128000000/(i*(e i+1)) := by
    let x (i : ℕ) := 2^(7 - (s.filter fun j => j^e j < i^e i).card)
    let y (i : ℕ) := 128000000/(i*(e i+1))
    have b := x_power_eight hs pr phi hr mx he eq hr'
    have fee (i : ℕ) (hi : i ∈ s) (a c : ℕ) (ha : 2^159 < i^(a/i)) (hc : c*a ≤ 1000000) :
        c*x i ≤ y i := rank_fee hs hi (pr i hi).2 (b i hi) ha hc
    obtain ⟨d,t,u,v,sr,od,ot,ou,ov,_,sh⟩ := (support_eight hs pr phi hr mx).1
    have sub : ({5,7,11,d,t,u,v} : Finset ℕ) ⊆ s := sr ▸ erase_subset r s
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,large⟩ :=
      oct_prefix x y (ranks_add (fun j => j^e j) hs) sub od ot ou ov
    have a0 : 5 ∈ s := sub (by simp)
    have a1 : 7 ∈ s := sub (by simp)
    have a2 : 11 ∈ s := sub (by simp)
    have a3 : d ∈ s := sub (by simp)
    have a4 : t ∈ s := sub (by simp)
    have a5 : u ∈ s := sub (by simp)
    have a6 : v ∈ s := sub (by simp)
    obtain ⟨pv,lv⟩ := pr v a6
    have f0 := fee 5 a0 345 2898 (by decide +kernel) (by decide)
    have f1 := fee 7 a1 399 2506 (by decide +kernel) (by decide)
    have f2 := fee 11 a2 506 1976 (by decide +kernel) (by decide)
    rcases sh with ⟨rfl,rfl,rfl,hv⟩|
      ⟨rfl,rfl,rfl,hv⟩|
      ⟨rfl,rfl,rfl,hv⟩|
      ⟨rfl,rfl,rfl,hv⟩|
      ⟨rfl,rfl,rfl,hv⟩|
      ⟨rfl,rfl,rfl,hv⟩|
      ⟨rfl,rfl,rfl,hv⟩
    · have b := oct_pay h0 h1 h2 h3 h4 h5 h6
        392 530 188 280 123 859 526 f0 f1 f2
        (fee 13 a3 559 1788 (by decide +kernel) (by decide))
        (fee 17 a4 663 1508 (by decide +kernel) (by decide))
        (fee 19 a5 722 1385 (by decide +kernel) (by decide))
        (fee v a6 1898 526 (oct_le_73 pv lv hv) (by decide))
      exact le_trans (by decide : 132000 ≤ 132230) (b.trans large)
    · have b := oct_pay h0 h1 h2 h3 h4 h5 h6
        392 530 188 280 301 534 673 f0 f1 f2
        (fee 13 a3 559 1788 (by decide +kernel) (by decide))
        (fee 17 a4 663 1508 (by decide +kernel) (by decide))
        (fee 23 a5 828 1207 (by decide +kernel) (by decide))
        (fee v a6 1484 673 (oct_le_53 pv lv hv) (by decide))
      exact le_trans (by decide : 132000 ≤ 135942) (b.trans large)
    · have b := oct_pay h0 h1 h2 h3 h4 h5 h6
        392 530 188 280 464 269 775 f0 f1 f2
        (fee 13 a3 559 1788 (by decide +kernel) (by decide))
        (fee 17 a4 663 1508 (by decide +kernel) (by decide))
        (fee 29 a5 957 1044 (by decide +kernel) (by decide))
        (fee v a6 1290 775 (oct_le_43 pv lv hv) (by decide))
      exact le_trans (by decide : 132000 ≤ 137254) (b.trans large)
    · have b := oct_pay h0 h1 h2 h3 h4 h5 h6
        392 530 188 280 531 164 813 f0 f1 f2
        (fee 13 a3 559 1788 (by decide +kernel) (by decide))
        (fee 17 a4 663 1508 (by decide +kernel) (by decide))
        (fee 31 a5 1023 977 (by decide +kernel) (by decide))
        (fee v a6 1230 813 (oct_le_41 pv lv hv) (by decide))
      exact le_trans (by decide : 132000 ≤ 137542) (b.trans large)
    · have b := oct_pay h0 h1 h2 h3 h4 h5 h6
        392 530 188 403 178 432 775 f0 f1 f2
        (fee 13 a3 559 1788 (by decide +kernel) (by decide))
        (fee 19 a4 722 1385 (by decide +kernel) (by decide))
        (fee 23 a5 828 1207 (by decide +kernel) (by decide))
        (fee v a6 1290 775 (oct_le_43 pv lv hv) (by decide))
      exact le_trans (by decide : 132000 ≤ 140502) (b.trans large)
    · have b := oct_pay h0 h1 h2 h3 h4 h5 h6
        392 530 188 403 341 173 871 f0 f1 f2
        (fee 13 a3 559 1788 (by decide +kernel) (by decide))
        (fee 19 a4 722 1385 (by decide +kernel) (by decide))
        (fee 29 a5 957 1044 (by decide +kernel) (by decide))
        (fee v a6 1147 871 (oct_le_37 pv lv hv) (by decide))
      exact le_trans (by decide : 132000 ≤ 141430) (b.trans large)
    · have b := oct_pay h0 h1 h2 h3 h4 h5 h6
        392 530 468 123 178 163 1044 f0 f1 f2
        (fee 17 a3 663 1508 (by decide +kernel) (by decide))
        (fee 19 a4 722 1385 (by decide +kernel) (by decide))
        (fee 23 a5 828 1207 (by decide +kernel) (by decide))
        (fee v a6 957 1044 (oct_le_29 pv lv hv) (by decide))
      exact le_trans (by decide : 132000 ≤ 155478) (b.trans large)

  have joint_loss {s : Finset ℕ} {e : ℕ → ℕ} {U Z W : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e)
      (hz : Z ≤ ∑ i ∈ s, U/(i*(e i+1))) (hw : W ≤ ∏ i ∈ s, (e i+1)) :
      2*(U+Z)*W*(∏ i ∈ s, (i-1)) ≤ (U*W+U+Z)*(∏ i ∈ s, i) := by
    have cmp (i : ℕ) (hi : i ∈ s) : (i-1)*moment i (e i+1) ≤ i*scale i (e i) := by
      have := (telescoping (hp i hi) (e i)).2
      omega
    have p := additive_loss s (fun i => (i-1)*moment i (e i+1)) (fun i => i*scale i (e i))
      (fun i => U/(i*(e i+1))) U cmp (by
        intro i hi
        have z := (telescoping (hp i hi) (e i)).2
        have v : U/(i*(e i+1))*(i*scale i (e i)) ≤ U*geom i (e i+1) := by
          unfold scale
          rw [← mul_assoc i,← mul_assoc]
          exact Nat.mul_le_mul (Nat.div_mul_le_self _ _) (coarse (hp i hi) (he i hi)).2.1.le
        linarith only [v,Nat.mul_le_mul_left (U/(i*(e i+1))) (cmp i hi),
          congrArg (fun x : ℕ => U*x) z])
    have a := (Nat.mul_le_mul_right _ (Nat.add_le_add_left hz U)).trans p
    have b : (∏ i ∈ s, (e i+1)*((i-1)*geom i (e i+1))) ≤ ∏ i ∈ s, i*scale i (e i) := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro i hi
      have z := (telescoping (hp i hi) (e i)).1
      unfold scale
      rw [mul_left_comm i]
      exact Nat.mul_le_mul_left _ (by omega)
    simp only [prod_mul_distrib] at a b
    have c := (Nat.mul_le_mul_right _ hw).trans b
    apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ i ∈ s, scale i (e i) from
      prod_pos fun i hi => scale_pos (hp i hi) _)
    unfold exactSum at eq
    linarith only [Nat.mul_le_mul_left W a,Nat.mul_le_mul_left (U+Z) c,
      congrArg (fun z : ℕ => (U+Z)*W*(∏ i ∈ s, (i-1))*z) eq]

  have oct_margin {s : Finset ℕ} {r : ℕ} (hs : s.card=8)
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
      (phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
      (hr : r ∈ s) (mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
      (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e) :
      2000*(∏ i ∈ s, (i-1)) < 999*(∏ i ∈ s, i) := by
    have hp (i : ℕ) (hi : i ∈ s) := (pr i hi).1.two_le
    by_cases far : 3010 ≤ r
    · have old : 2000*(∏ i ∈ s.erase r, (i-1)) < 999*(∏ i ∈ s.erase r, i) := by
        obtain ⟨q,hq,l⟩ := (support_eight hs pr phi hr mx).2.2.2 far
        rw [l]
        simp only [mem_insert,mem_singleton] at hq
        rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
      rw [← prod_erase_mul s (fun i => i-1) hr,← prod_erase_mul s (fun i => i) hr,
        ← mul_assoc,← mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le r 1)).trans_lt
        (Nat.mul_lt_mul_of_pos_right old (pr r hr).1.pos)
    have z := oct_total hs pr phi hr mx he eq (by omega)
    by_contra! small
    have lo (i : ℕ) (hi : i ∈ s.erase r) : 5 ≤ e i+1 := by
      have mi := mem_of_mem_erase hi
      have low : 2^(s.card-1) ≤ ∏ j ∈ s.erase i, (e j+1) := by
        rw [← card_erase_of_mem mi,← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _)
          fun j hj => Nat.succ_le_succ (he j (mem_of_mem_erase hj))
      have top := high_at_prime s e hp he (le_of_eq eq.symm) mi low
      rw [hs] at top
      have sm := (support_eight hs pr phi hr mx).2.2.1 i hi
      by_contra! h
      have bad := top.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ sm)
        (show e i+1 ≤ 4 by omega))
      have lower := Nat.mul_le_mul_left (∏ i ∈ s, i) (show 56 ≤ 2^(8-1)-(i-1) by omega)
      have cmp := lower.trans bad
      omega
    have high : 5^7 ≤ ∏ i ∈ s, (e i+1) := by
      rw [← prod_erase_mul s (fun i => e i+1) hr]
      refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      rw [show 7 = (s.erase r).card by rw [card_erase_of_mem hr,hs],← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) lo
    have le := joint_loss hp he eq z high
    omega

  have oct_cut {s : Finset ℕ} {r : ℕ} (hs : s.card=8)
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
      (phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
      (hr : r ∈ s) (mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
      (he : ∀ i ∈ s, 0 < e i) (eq : exactSum s e) (far : 743 < r) :
      ∃ q ∈ ({23,29,31,37} : Finset ℕ), s.erase r = {5,7,11,13,17,19,q} := by
    have large : 751 ≤ r := by
      have test : ∀ i : Fin 7, ¬ Nat.Prime (744+i.val) := by decide +kernel
      by_contra! h
      have z := test ⟨r-744,by omega⟩
      change ¬ Nat.Prime (744+(r-744)) at z
      rw [Nat.add_sub_of_le far] at z
      exact z (pr r hr).1
    obtain ⟨d,t,u,v,ls,od,ot,ou,ov,_,sh⟩ := (support_eight hs pr phi hr mx).1
    have pv := (pr v (mem_of_mem_erase (show v ∈ s.erase r by rw [ls]; simp))).1
    have h := oct_margin hs pr phi hr mx he eq
    rw [← prod_erase_mul s (fun i => (i-1)) hr,← prod_erase_mul s (fun i => i) hr,ls] at h
    have small := move_cut h large
    rcases sh with ⟨rfl,rfl,rfl,hv⟩|
      ⟨rfl,rfl,rfl,hv⟩|
      ⟨rfl,rfl,rfl,hv⟩|
      ⟨rfl,rfl,rfl,hv⟩|
      ⟨rfl,rfl,rfl,hv⟩|
      ⟨rfl,rfl,rfl,hv⟩|
      ⟨rfl,rfl,rfl,hv⟩
    · have step : ∀ i : Fin 74, Nat.Prime i.val → 19 < i.val →
          2000*(∏ k ∈ ({5,7,11,13,17,19,i.val} : Finset ℕ), (k-1))*750 <
              999*(∏ k ∈ ({5,7,11,13,17,19,i.val} : Finset ℕ), k)*751 →
            i.val ∈ ({23,29,31,37} : Finset ℕ) := by decide +kernel
      exact ⟨v,step ⟨v,by omega⟩ pv ov small,ls⟩
    · have step : ∀ i : Fin 54, Nat.Prime i.val → 23 < i.val →
          2000*(∏ k ∈ ({5,7,11,13,17,23,i.val} : Finset ℕ), (k-1))*750 <
              999*(∏ k ∈ ({5,7,11,13,17,23,i.val} : Finset ℕ), k)*751 →
            False := by decide +kernel
      exact False.elim (step ⟨v,by omega⟩ pv ov small)
    · have step : ∀ i : Fin 44, Nat.Prime i.val → 29 < i.val →
          2000*(∏ k ∈ ({5,7,11,13,17,29,i.val} : Finset ℕ), (k-1))*750 <
              999*(∏ k ∈ ({5,7,11,13,17,29,i.val} : Finset ℕ), k)*751 →
            False := by decide +kernel
      exact False.elim (step ⟨v,by omega⟩ pv ov small)
    · have step : ∀ i : Fin 42, Nat.Prime i.val → 31 < i.val →
          2000*(∏ k ∈ ({5,7,11,13,17,31,i.val} : Finset ℕ), (k-1))*750 <
              999*(∏ k ∈ ({5,7,11,13,17,31,i.val} : Finset ℕ), k)*751 →
            False := by decide +kernel
      exact False.elim (step ⟨v,by omega⟩ pv ov small)
    · have step : ∀ i : Fin 44, Nat.Prime i.val → 23 < i.val →
          2000*(∏ k ∈ ({5,7,11,13,19,23,i.val} : Finset ℕ), (k-1))*750 <
              999*(∏ k ∈ ({5,7,11,13,19,23,i.val} : Finset ℕ), k)*751 →
            False := by decide +kernel
      exact False.elim (step ⟨v,by omega⟩ pv ov small)
    · have step : ∀ i : Fin 38, Nat.Prime i.val → 29 < i.val →
          2000*(∏ k ∈ ({5,7,11,13,19,29,i.val} : Finset ℕ), (k-1))*750 <
              999*(∏ k ∈ ({5,7,11,13,19,29,i.val} : Finset ℕ), k)*751 →
            False := by decide +kernel
      exact False.elim (step ⟨v,by omega⟩ pv ov small)
    · have step : ∀ i : Fin 30, Nat.Prime i.val → 23 < i.val →
          2000*(∏ k ∈ ({5,7,11,17,19,23,i.val} : Finset ℕ), (k-1))*750 <
              999*(∏ k ∈ ({5,7,11,17,19,23,i.val} : Finset ℕ), k)*751 →
            False := by decide +kernel
      exact False.elim (step ⟨v,by omega⟩ pv ov small)

  exact ⟨@oct_margin,@oct_cut⟩

-- When the approximation is exact there is a gap and a smaller prefix above the target.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma jump_facts :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    let numer (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then p*((e+1)*(p-1)-1)
      else moment p (e+1)
    let numerG (p e t : ℕ) :=
      if t ≤ p then 1
      else if t ≤ p^e then p*(p-1)
      else geom p (e+1)
    let denom (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then (e+1)*(p-1)^2
      else scale p e
    let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
      (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))
    let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
      (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
        2*(∏ i ∈ s, denom i (e i) t)
    ∀ {s : Finset ℕ} {e : ℕ → ℕ}
        (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
        (_hs : 0 < s.card) (_eq : exactSum s e)
        {t : ℕ} (_ht : ∃ i ∈ s, t ≤ i^(e i)) (_h : saturated s e t),
        ∃ p ∈ s, p ∣ e p+1 ∧ p ≤ e p+1 ∧ 7^(s.card-1) ≤ 4^(s.card-1)*(p-1) ∧
          (∀ i ∈ s.erase p, e i+1 < p) ∧
          ∃ m ⊆ s.erase p, 7 ≤ m.card ∧ m.card+2 ≤ s.card ∧
            (∀ i ∈ m, i^e i < p^e p) ∧
            (∀ i ∈ (s.erase p) \ m, p^(e p+1) ≤ i) ∧
            (2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i)) ∧
            (m.card = 7 → ∃ q ∈ ({23,29,31,37} : Finset ℕ), m = {5,7,11,13,17,19,q}) ∧
            let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
            let X := ∏ i ∈ m, moment i (e i+1)
            let Y := ∏ i ∈ m, geom i (e i+1)
            let Z := ∏ i ∈ m, scale i (e i)
            2 ≤ H ∧ X < 2*Z ∧ 2*Z*H < X*H + Y ∧ X*H ≤ (p-1)*Y ∧
            p*((e p+1)*(p-1)-1)*(X*H) + p*(p-1)*Y = 2*((e p+1)*(p-1)^2)*(Z*H) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let realW (e : ℕ → ℕ) (t i : ℕ) := moment i (e i+1)*denom i (e i) t
  let realG (e : ℕ → ℕ) (t i : ℕ) := geom i (e i+1)*denom i (e i) t
  let nearW (e : ℕ → ℕ) (t i : ℕ) := numer i (e i) t*scale i (e i)
  let nearG (e : ℕ → ℕ) (t i : ℕ) := numerG i (e i) t*scale i (e i)
  let middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
    (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
      2*(∏ i ∈ s, denom i (e i) t)

  have telescoping : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      (p-1)*geom p (e+1) + 1 = p*p^e ∧
      (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e := local_facts.1
  have coarse : ∀ {p e : ℕ} (_hp : 2 ≤ p) (_he : 0 < e),
      scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e := local_facts.2.2.1
  have top_strict : ∀ {p e t : ℕ} (_hp : 2 ≤ p) (_he : 0 < e) (_ht : t ≤ p),
      numer p e t*scale p e < moment p (e+1)*denom p e t ∧
      numerG p e t*scale p e < geom p (e+1)*denom p e t := local_facts.2.2.2.2.2.2.2.1
  have unique_middle : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i) (_he : ∀ i ∈ s, 0 < e i)
      (_oddFactor : ∃ i ∈ s, 3 ≤ i) (_ht : ∃ i ∈ s, t ≤ i^(e i)) (_eq : exactSum s e) (_h : saturated s e t),
      ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ p ≤ e p+1 ∧
        (∀ i ∈ s.erase p, e i+1 < p ∧ ¬ middle e t i) ∧
        (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t) := exact_cut.1
  have ratio_near : ∀ {p : ℕ} (_hp : 2 ≤ p) (e t : ℕ),
      0 < numerG p e t ∧ e * numerG p e t ≤ numer p e t ∧
      (e * numerG p e t = numer p e t → p=2 ∧ p<t ∧ t≤p^e) := exact_cut.2.2.1
  have corrections : ∀ {e : ℕ → ℕ} {t i : ℕ} (_hi : 2 ≤ i) (_hm : middle e t i),
      realW e t i = nearW e t i + (e i+1) ∧
      realG e t i + (i-1)*(e i+1) = nearG e t i := exact_cut.2.2.2.1
  have mid_geometry : ∀ {e : ℕ → ℕ} {t i : ℕ} (_hm : middle e t i),
      nearW e t i = (e i+1)*i^(e i+1)*((e i+1)*(i-1)-1) ∧
      nearG e t i = (e i+1)*i^(e i+1)*(i-1) := exact_cut.2.2.2.2.1
  have near_ratio : ∀ {e : ℕ → ℕ} {t i : ℕ} (_hi : 2 ≤ i),
      0 < nearG e t i ∧ e i * nearG e t i ≤ nearW e t i ∧
      (e i * nearG e t i = nearW e t i → i=2 ∧ middle e t i) := exact_cut.2.2.2.2.2.1
  have monoW : ∀ {e : ℕ → ℕ} {t i : ℕ} (_hi : 2 ≤ i) (_he : 0 < e i),
      nearW e t i ≤ realW e t i := exact_cut.2.2.2.2.2.2.1
  have balanced : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (_eq : exactSum s e) (_h : saturated s e t),
      (∏ i ∈ s, nearW e t i)+(∏ i ∈ s, nearG e t i) =
      (∏ i ∈ s, realW e t i)+(∏ i ∈ s, realG e t i) := exact_cut.2.2.2.2.2.2.2.1
  have pair_compare : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t p q : ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_pi : 2 ≤ p) (_qi : 2 ≤ q) (_ep : 0 < e p) (_eq : 0 < e q)
      (_hm : ∀ i ∈ s, middle e t i → i ≤ e p+1)
      (_g : nearW e t p * nearW e t q + nearG e t p * nearG e t q <
        realW e t p * realW e t q + realG e t p * realG e t q),
      nearW e t p * (nearW e t q * ∏ i ∈ s, nearW e t i) +
        nearG e t p * (nearG e t q * ∏ i ∈ s, nearG e t i) <
      realW e t p * (realW e t q * ∏ i ∈ s, realW e t i) +
        realG e t p * (realG e t q * ∏ i ∈ s, realG e t i) := exact_cut.2.2.2.2.2.2.2.2.2
  have indivisible : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (_hp : 3 ≤ p) (_pp : Nat.Prime p)
      (_pr : ∀ i ∈ s, Nat.Prime i) (_hl : ∀ i ∈ s, i ≠ p ∧ e i+1 < p),
      ¬ p ∣ 2*(p-1)*(∏ i ∈ s, scale i (e i)) := scales.2.2.1
  have past_support : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i) (_he : ∀ i ∈ s, 0 < e i)
      (_oddFactor : ∃ i ∈ s, 3 ≤ i) (_ht : ∃ i ∈ s, t ≤ i^(e i))
      (_eq : exactSum s e) (_past : ∀ i ∈ s, i < t),
      ¬ saturated s e t := scales.2.2.2.1
  have high_gap : ∀ {s : Finset ℕ} {e : ℕ → ℕ} (_hs : 7 ≤ s.card)
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))),
      (2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i)) ∧ ∃ i ∈ s, i ≤ 3*s.card := scales.2.2.2.2.2.2.2.2.1
  have above_support : ∀ {s : Finset ℕ} {e : ℕ → ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))),
      2*2^s.card*(∏ i ∈ s, (i-1)) ≤ (2^s.card+1)*(∏ i ∈ s, i) := scales.2.2.2.2.2.2.2.2.2
  have near_five : ∀ {p e t : ℕ} (_hp : 5 ≤ p) (_he : 0 < e),
      7*numerG p e t ≤ 4*numer p e t := eight_levels.1

  have jump_gain {e : ℕ → ℕ} {t p q : ℕ}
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

  have jump_divides {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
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

  have jump_separation {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t) :
      ∃ p ∈ s, middle e t p ∧ p ∣ e p+1 ∧ p ≤ e p+1 ∧
        (∀ i ∈ s.erase p, e i+1 < p ∧ (i^e i < t ∨ p^(e p+1) ≤ i)) ∧
        (∃ i ∈ s.erase p, p^(e p+1) ≤ i) ∧
        (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t) := by
    obtain ⟨p,pp,p3,mp,hm,hl,hr⟩ := unique_middle hp pr he oddFactor ht eq h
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
    refine ⟨p,pp,mp,jump_divides pr h pp p3 mp hl,hm,?_,?_,hr⟩
    · intro i hi
      refine ⟨(hl i hi).1,?_⟩
      by_cases cut : t ≤ i
      · exact Or.inr (far i hi cut)
      exact Or.inl (lt_of_not_ge (fun z => (hl i hi).2 ⟨lt_of_not_ge cut,z⟩))
    by_contra! no
    apply past_support hp pr he oddFactor ht eq _ h
    intro i hi
    by_contra! cut
    have m : i ∈ s.erase p := mem_erase.mpr ⟨(mp.1.trans_le cut).ne',hi⟩
    exact (not_lt_of_ge (far i m cut)) (no i m)

  have split_tail {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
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

  have jump_floor {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (he : ∀ i ∈ s, 0 < e i) (pp : p ∈ s)
      (bound : (∏ i ∈ s.erase p, numer i (e i) t) ≤
        (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t)) :
      7^(s.card-1) ≤ 4^(s.card-1)*(p-1) := by
    have cmp : (∏ i ∈ s.erase p, 7*numerG i (e i) t) ≤ ∏ i ∈ s.erase p, 4*numer i (e i) t := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro i hi
      have h := mem_of_mem_erase hi
      exact near_five (pr i h).2 (he i h)
    rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_erase_of_mem pp] at cmp
    have pos : 0 < ∏ i ∈ s.erase p, numerG i (e i) t :=
      prod_pos fun i hi => (ratio_near (pr i (mem_of_mem_erase hi)).1.two_le _ _).1
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [mul_assoc]
    exact cmp.trans (Nat.mul_le_mul_left _ bound)

  have jump_structure {s : Finset ℕ} {e : ℕ → ℕ}
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (hs : 0 < s.card) (eq : exactSum s e)
      {t : ℕ} (ht : ∃ i ∈ s, t ≤ i^(e i)) (h : saturated s e t) :
      ∃ p ∈ s, p ∣ e p+1 ∧ p ≤ e p+1 ∧ 7^(s.card-1) ≤ 4^(s.card-1)*(p-1) ∧
        (∀ i ∈ s.erase p, e i+1 < p) ∧
        ∃ m ⊆ s.erase p, 7 ≤ m.card ∧ m.card+2 ≤ s.card ∧
          (∀ i ∈ m, i^e i < p^e p) ∧
          (∀ i ∈ (s.erase p) \ m, p^(e p+1) ≤ i) ∧
          (2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i)) ∧
          (m.card = 7 → ∃ q ∈ ({23,29,31,37} : Finset ℕ), m = {5,7,11,13,17,19,q}) ∧
          let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
          let X := ∏ i ∈ m, moment i (e i+1)
          let Y := ∏ i ∈ m, geom i (e i+1)
          let Z := ∏ i ∈ m, scale i (e i)
          2 ≤ H ∧ X < 2*Z ∧ 2*Z*H < X*H + Y ∧ X*H ≤ (p-1)*Y ∧
          p*((e p+1)*(p-1)-1)*(X*H) + p*(p-1)*Y = 2*((e p+1)*(p-1)^2)*(Z*H) := by
    have hp (i : ℕ) (hi : i ∈ s) := (pr i hi).1.two_le
    obtain ⟨j,hj⟩ := card_pos.mp hs
    obtain ⟨p,pp,mp,dv,pe,hl,⟨q,hq,gap⟩,bd⟩ := jump_separation hp
      (fun i hi => (pr i hi).1) he ⟨j,hj,le_trans (by decide) (pr j hj).2⟩ ht eq h
    have low := jump_floor pr he pp bd
    have p3 : 3 ≤ p := le_trans (by decide) (pr p pp).2
    have big : t < p^(e p+1) := mp.2.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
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
    have top (i : ℕ) (hi : i ∈ s.erase p) (gt : p^(e p+1) ≤ i) : t ≤ i^e i :=
      (big.le.trans gt).trans (Nat.le_self_pow (he i (mem_of_mem_erase hi)).ne' _)
    have no (i : ℕ) (hi : i ∈ s.erase p) : ¬ middle e t i := by
      intro u
      rcases (hl i hi).2 with a|b
      · exact (not_lt.mpr u.2) a
      exact (not_lt.mpr (big.le.trans b)) u.1
    have nq : q ∉ m := fun z => (not_lt.mpr (top q hq gap)) (mem_filter.mp z).2
    have lt := card_lt_card (show m ⊂ s.erase p from ⟨sub,fun a => nq (a hq)⟩)
    rw [card_erase_of_mem pp] at lt
    have pf (i : ℕ) (hi : i ∈ m) := pr i (sel hi)
    have small (i : ℕ) (hi : i ∈ m) := hp i (sel hi)
    have exp (i : ℕ) (hi : i ∈ m) := he i (sel hi)
    have hu : (∏ i ∈ m, geom i (e i+1)) ≤ ∏ i ∈ m, scale i (e i) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => (coarse (small i hi) (exp i hi)).2.2
    have nd := indivisible (s:=m) (e:=e) p3 (pr p pp).1 (fun i hi => (pf i hi).1)
      (fun i hi => ⟨(mem_erase.mp (incl i hi)).1,(hl i (incl i hi)).1⟩)
    obtain ⟨hH,x,y,z⟩ := split_tail hp he mp no
    have hh : 2 ≤ H := le_trans (show 2 ≤ e q+1 by have := he q (mem_of_mem_erase hq); omega)
      (Nat.le_of_dvd hH (dvd_prod_of_mem _ (mem_sdiff.mpr ⟨hq,nq⟩)))
    rw [x,y] at bd
    unfold saturated at h
    rw [← mul_prod_erase s _ pp,← mul_prod_erase s (fun i => numerG i (e i) t) pp,
      ← mul_prod_erase s (fun i => denom i (e i) t) pp,x,y,z] at h
    simp only [numer,numerG,denom,if_neg (not_le.mpr mp.1),if_pos mp.2] at h
    rw [← mul_assoc 2] at h
    obtain ⟨tl,gtail⟩ := exceeds_at_prefix p3 pe hH bd hu nd h
    have high : 2*(∏ i ∈ m, scale i (e i)) <
        (∏ i ∈ m, moment i (e i+1)) + (∏ i ∈ m, geom i (e i+1)) := by
      apply Nat.lt_of_mul_lt_mul_right (a:=H)
      rw [add_mul]
      exact gtail.trans_le (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hH) _)
    have size : 7 ≤ m.card := by
      have ne : m.Nonempty := by
        by_contra v
        rw [not_nonempty_iff_eq_empty.mp v] at high
        simp at high
      by_contra! a
      exact (not_lt_of_ge (above_support small exp high.le)) (small_six ne pf (by omega))
    have phi := (high_gap size small exp high.le).1
    refine ⟨p,pp,dv,pe,low,fun i hi => (hl i hi).1,m,sub,size,by omega,?_,?_,
      phi,fun n => seven_set n pf phi,hh,tl,gtail,bd,h⟩
    · exact fun i hi => (mem_filter.mp hi).2.trans_le mp.2
    intro i hi
    obtain ⟨hi,nm⟩ := mem_sdiff.mp hi
    exact (hl i hi).2.resolve_left (fun g => nm (mem_filter.mpr ⟨mem_of_mem_erase hi,g⟩))

  exact @jump_structure

-- A single prime beyond a seven-prime prefix has exponent one.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma two_carries :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
      (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))
    ∀ {s : Finset ℕ} {e : ℕ → ℕ}
        (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
        (_hs : s.card = 9) (_eq : exactSum s e)
        (_jump : ∃ p ∈ s, p ∣ e p+1 ∧ p ≤ e p+1 ∧ 7^(s.card-1) ≤ 4^(s.card-1)*(p-1) ∧
                  (∀ i ∈ s.erase p, e i+1 < p) ∧
                  ∃ m ⊆ s.erase p, 7 ≤ m.card ∧ m.card+2 ≤ s.card ∧
                    (∀ i ∈ m, i^e i < p^e p) ∧
                    (∀ i ∈ (s.erase p) \ m, p^(e p+1) ≤ i) ∧
                    (2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i)) ∧
                    (m.card = 7 → ∃ q ∈ ({23,29,31,37} : Finset ℕ), m = {5,7,11,13,17,19,q}) ∧
                    let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
                    let X := ∏ i ∈ m, moment i (e i+1)
                    let Y := ∏ i ∈ m, geom i (e i+1)
                    let Z := ∏ i ∈ m, scale i (e i)
                    2 ≤ H ∧ X < 2*Z ∧ 2*Z*H < X*H + Y ∧ X*H ≤ (p-1)*Y ∧
                    p*((e p+1)*(p-1)-1)*(X*H) + p*(p-1)*Y = 2*((e p+1)*(p-1)^2)*(Z*H)),
        ∃ p ∈ s, ∃ q ∈ s, ∃ a ∈ ({23,29,31,37} : Finset ℕ),
          (s.erase p).erase q = {5,7,11,13,17,19,a} ∧
          89 ≤ p ∧ p ∣ e p+1 ∧ p ≤ e p+1 ∧ p^(e p+1) ≤ q ∧ e q = 1 ∧
          let m := (s.erase p).erase q
          let X := ∏ i ∈ m, moment i (e i+1)
          let Y := ∏ i ∈ m, geom i (e i+1)
          ∃ D : ℕ, 0 < D ∧ (p-1)^2*D+2*X=(p-1)*Y ∧ D*q=X*moment p (e p+1)+Y*geom p (e p+1) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))

  have telescoping : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      (p-1)*geom p (e+1) + 1 = p*p^e ∧
      (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e := local_facts.1
  have coarse : ∀ {p e : ℕ} (_hp : 2 ≤ p) (_he : 0 < e),
      scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e := local_facts.2.2.1
  have closed : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
      (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e := local_facts.2.2.2.1
  have ratio_real : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      e * geom p (e+1) < moment p (e+1) := exact_cut.2.1
  have near_five : ∀ {p e t : ℕ} (_hp : 5 ≤ p) (_he : 0 < e),
      7*numerG p e t ≤ 4*numer p e t := eight_levels.1

  have shorten_moment (q l : ℕ) :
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

  have strip_digit {q l D A B : ℕ} (hq : 0 < q) (ha : 0 < A)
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

  have tail_remainder {q f A B W : ℕ} (hq : 0 < q)
      (eq : A*moment q (f+1) + B*geom q (f+1) = 2*W*scale q f) :
      ∃ D : ℕ, D+((f+1)*A+B)=2*W*(f+1) ∧ D*q^f=A*moment q f+B*geom q f := by
    have m : moment q (f+1) = moment q f + q^f*(f+1) := sum_range_succ _ _
    have g : geom q (f+1) = geom q f + q^f := sum_range_succ _ _
    rw [m,g] at eq
    dsimp only [scale] at eq
    have le : (f+1)*A+B ≤ 2*W*(f+1) := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < q^f)
      linarith only [eq,Nat.zero_le (A*moment q f),Nat.zero_le (B*geom q f)]
    obtain ⟨D,h⟩ := Nat.exists_eq_add_of_le le
    refine ⟨D,by omega,?_⟩
    linarith only [eq,congrArg (fun z : ℕ => z*q^f) h]

  have residual_equation {p m f X Y Z D A B W : ℕ}
      (hh : D+((f+1)*A+B)=2*W*(f+1))
      (ha : (p-1)^2*A=((m+1)*(p-1)-1)*X*p^(m+1)+X)
      (hb : (p-1)^2*B+(p-1)*Y=(p-1)*Y*p^(m+1))
      (hw : W=Z*scale p m)
      (sat : p*((m+1)*(p-1)-1)*(X*(f+1)) + p*(p-1)*Y =
        2*((m+1)*(p-1)^2)*(Z*(f+1))) :
      (p-1)^2*D+(f+1)*X=(p-1)*Y := by
    rw [pow_succ' p m] at ha hb
    rw [hw] at hh
    dsimp only [scale] at hh
    linarith only [congrArg (fun z : ℕ => (p-1)^2*z) hh,
      congrArg (fun z : ℕ => (f+1)*z) ha,hb,congrArg (fun z : ℕ => p^m*z) sat]

  have terminal_prime {p q m f X Y Z : ℕ} (hp : 2 ≤ p) (hq : 0 < q)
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

  have light_prefix {m : Finset ℕ} {e : ℕ → ℕ} {p : ℕ}
      (hm : m.card=7) (hp : 2 ≤ p) (h : ∀ i ∈ m, 5 ≤ i ∧ i ≤ p ∧ 0 < e i)
      (hs : (∏ i ∈ m, moment i (e i+1)) ≤ (p-1) * (∏ i ∈ m, geom i (e i+1))) :
      (∏ i ∈ m, geom i (e i+1))^2 < p^p := by
    have two (i : ℕ) (hi : i ∈ m) : 2 ≤ i := le_trans (by decide) (h i hi).1
    have pg : 0 < ∏ i ∈ m, geom i (e i+1) := by
      refine prod_pos fun i hi => ?_
      exact lt_of_le_of_lt (Nat.zero_le _) (coarse (two i hi) (h i hi).2.2).2.1
    have wt (i : ℕ) (hi : i ∈ m) : 7*geom i (e i+1) ≤ 4*moment i (e i+1) := by
      have big := Nat.le_self_pow (h i hi).2.2.ne' i
      have t : ¬ i^e i+1 ≤ i := by omega
      simpa only [numer,numerG,if_neg t,if_neg (Nat.not_succ_le_self (i^e i))]
        using near_five (t:=i^e i+1) (h i hi).1 (h i hi).2.2
    have bound (i : ℕ) (hi : i ∈ m) : 14*(e i+1) ≤ p-1 := by
      have cmp : (∏ j ∈ m.erase i, 7*geom j (e j+1)) ≤
          ∏ j ∈ m.erase i, 4*moment j (e j+1) :=
        prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => wt j (mem_of_mem_erase hj)
      rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_erase_of_mem hi,hm] at cmp
      have r : 7^6*e i ≤ 4^6*(p-1) := by
        apply Nat.le_of_mul_le_mul_right _ pg
        rw [← mul_prod_erase m (fun j => geom j (e j+1)) hi] at hs ⊢
        rw [← mul_prod_erase m (fun j => moment j (e j+1)) hi] at hs
        change 7^6*_ ≤ 4^6*_ at cmp
        linarith only [Nat.mul_le_mul (ratio_real (two i hi) (e i)).le cmp,
          Nat.mul_le_mul_left (4^6) hs]
      have := (h i hi).2.2
      omega
    have len : 2*(∑ i ∈ m, (e i+1)) < p := by
      have sm : (∑ i ∈ m, 14*(e i+1)) ≤ ∑ _ ∈ m, (p-1) := sum_le_sum bound
      rw [← Finset.mul_sum,sum_const,smul_eq_mul,hm] at sm
      omega
    have b : (∏ i ∈ m, geom i (e i+1)) ≤ ∏ i ∈ m, p^(e i+1) := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i hi
      have t := two i hi
      have z := (telescoping t (e i)).1
      refine le_trans ?_ (Nat.pow_le_pow_left (h i hi).2.1 _)
      rw [pow_succ']
      have step := Nat.le_mul_of_pos_left (geom i (e i+1)) (show 0 < i-1 by omega)
      omega
    rw [prod_pow_eq_pow_sum] at b
    apply lt_of_le_of_lt (Nat.pow_le_pow_left b 2)
    rw [← pow_mul,mul_comm _ 2]
    exact Nat.pow_lt_pow_right (by omega) len

  have jump_nine {s : Finset ℕ} {e : ℕ → ℕ}
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (hs : s.card = 9) (eq : exactSum s e)
      (jump : ∃ p ∈ s, p ∣ e p+1 ∧ p ≤ e p+1 ∧ 7^(s.card-1) ≤ 4^(s.card-1)*(p-1) ∧
                (∀ i ∈ s.erase p, e i+1 < p) ∧
                ∃ m ⊆ s.erase p, 7 ≤ m.card ∧ m.card+2 ≤ s.card ∧
                  (∀ i ∈ m, i^e i < p^e p) ∧
                  (∀ i ∈ (s.erase p) \ m, p^(e p+1) ≤ i) ∧
                  (2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i)) ∧
                  (m.card = 7 → ∃ q ∈ ({23,29,31,37} : Finset ℕ), m = {5,7,11,13,17,19,q}) ∧
                  let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
                  let X := ∏ i ∈ m, moment i (e i+1)
                  let Y := ∏ i ∈ m, geom i (e i+1)
                  let Z := ∏ i ∈ m, scale i (e i)
                  2 ≤ H ∧ X < 2*Z ∧ 2*Z*H < X*H + Y ∧ X*H ≤ (p-1)*Y ∧
                  p*((e p+1)*(p-1)-1)*(X*H) + p*(p-1)*Y = 2*((e p+1)*(p-1)^2)*(Z*H)) :
      ∃ p ∈ s, ∃ q ∈ s, ∃ a ∈ ({23,29,31,37} : Finset ℕ),
        (s.erase p).erase q = {5,7,11,13,17,19,a} ∧
        89 ≤ p ∧ p ∣ e p+1 ∧ p ≤ e p+1 ∧ p^(e p+1) ≤ q ∧ e q = 1 ∧
        let m := (s.erase p).erase q
        let X := ∏ i ∈ m, moment i (e i+1)
        let Y := ∏ i ∈ m, geom i (e i+1)
        ∃ D : ℕ, 0 < D ∧ (p-1)^2*D+2*X=(p-1)*Y ∧ D*q=X*moment p (e p+1)+Y*geom p (e p+1) := by
    obtain ⟨p,pp,dv,ph,large,_,m,sub,size,top,_,far,_,shape,rest⟩ := jump
    rw [hs] at large top
    have huge : 89 ≤ p := by omega
    have count : m.card=7 := by omega
    obtain ⟨a,ha,ls⟩ := shape count
    have last : ((s.erase p) \ m).card=1 := by
      rw [card_sdiff_of_subset sub,card_erase_of_mem pp,hs,count]
    obtain ⟨q,hq⟩ := card_eq_one.mp last
    have hq' : q ∈ (s.erase p) \ m := hq.symm ▸ mem_singleton_self q
    obtain ⟨qp,nq⟩ := mem_sdiff.mp hq'
    have qq := mem_of_mem_erase qp
    have set : (s.erase p).erase q = m := by
      symm
      refine eq_of_subset_of_card_le (fun i hi => mem_erase.mpr ⟨?_,sub hi⟩) ?_
      · intro z
        exact nq (z ▸ hi)
      rw [card_erase_of_mem qp,card_erase_of_mem pp,hs,count]
    have z (f : ℕ → ℕ) : (∏ i ∈ s, f i) = (∏ i ∈ m, f i)*f p*f q := by
      rw [← prod_erase_mul s f pp,← prod_erase_mul _ f qp,set,mul_right_comm]
    unfold exactSum at eq
    rw [z,z (fun i => geom i (e i+1)),z (fun i => scale i (e i)),← mul_assoc 2] at eq
    dsimp only at rest
    rw [hq,prod_singleton] at rest
    obtain ⟨hk,_,_,bound,sat⟩ := rest
    have small : ∀ i ∈ m, 5 ≤ i ∧ i ≤ p ∧ 0 < e i := by
      intro i hi
      have mem := mem_of_mem_erase (sub hi)
      refine ⟨(pr i mem).2,?_,he i mem⟩
      rw [ls] at hi
      simp only [mem_insert,mem_singleton] at hi ha
      omega
    have sz := light_prefix count (by omega : 2 ≤ p) small
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans bound)
    have cut := sz.trans_le (Nat.pow_le_pow_right (pr p pp).1.pos ph)
    have mx : 0 < ∏ i ∈ m, moment i (e i+1) := prod_pos fun i hi =>
      lt_of_le_of_lt (Nat.zero_le _) (ratio_real (pr i (mem_of_mem_erase (sub hi))).1.two_le _)
    have r := (terminal_prime (pr p pp).1.two_le (pr q qq).1.pos mx (he q qq) eq sat).resolve_right
      (not_le_of_gt cut)
    refine ⟨p,pp,q,qq,a,ha,set.trans ls,huge,dv,ph,far q hq',r.1,?_⟩
    rw [set]
    exact r.2

  exact @jump_nine

-- The first seven prime divisors cost no variable markers.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma seven_markers :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    let numer (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then p*((e+1)*(p-1)-1)
      else moment p (e+1)
    let numerG (p e t : ℕ) :=
      if t ≤ p then 1
      else if t ≤ p^e then p*(p-1)
      else geom p (e+1)
    let denom (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then (e+1)*(p-1)^2
      else scale p e
    let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
      (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))
    let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
      (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
        2*(∏ i ∈ s, denom i (e i) t)
    ∀ {s : Finset ℕ} {e : ℕ → ℕ}
        (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
        (_hs : 7 ≤ s.card) (_eq : exactSum s e) {b : Finset ℕ}
        (_sub : b ⊆ s) (_hb : b.card = 7) (_low : ∀ i ∈ b, 42265*i < 1658880*(s.card-6))
        (_ok : ∀ t : ℕ, (∃ i ∈ s, t ≤ i^(e i)) → ¬ saturated s e t),
        let G := 2^s.card*3^(s.card-7)
        let d := (s.card+15)*G*2
        let T := 2*(Nat.log 3 (3*d)+1)*d
        let L := (1658880*(s.card-6)-1)/42265
        (∏ i ∈ s, i^(e i)) ≤
          (3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ b, i)^2)^G ∧
        (∏ i ∈ s, i^(e i)) ≤ (3*s.card*T^s.card*L^14)^G ∧
        (∏ i ∈ s, (e i+1)) ≤ T^s.card := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
    (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
      2*(∏ i ∈ s, denom i (e i) t)

  have upper_denom : ∀ {p : ℕ} (_hp : 2 ≤ p) (e t : ℕ),
      denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1)) := local_facts.2.2.2.2.2.2.1
  have ordinary : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_eq : exactSum s e) (_h : ¬ saturated s e t),
      t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t) := thresholds.2.1

  have pinned_seven {s b : Finset ℕ} {e : ℕ → ℕ} {k : ℕ} (hk : 0 < k)
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (sub : b ⊆ s) (hb : b.card=7)
      (h : ∀ t : ℕ, (∃ i ∈ s, t ≤ i^(e i)) → t ≤ k * ∏ i ∈ s, denom i (e i) t) :
      (∏ i ∈ s, i^(e i)) ≤
        (k*(∏ i ∈ s, (e i+1))*(∏ i ∈ b, i)^2)^(2^s.card*3^(s.card-7)) := by
    let r := s ×ˢ ({false,true} : Finset Bool)
    let v : ℕ × Bool → ℕ := fun i => if i.2 then i.1 ^ (e i.1) else i.1
    let w : ℕ × Bool → ℕ := fun i => if i.2 then 1 else if i.1 ∈ b then 0 else 2
    let d (i : ℕ) := if i ∈ b then i^2 else 1
    let K := k*(∏ i ∈ s, (e i+1))*(∏ i ∈ b, i)^2
    have pos (i : ℕ × Bool) (hi : i ∈ r) : 0 < v i := by
      have := hp i.1 (mem_product.mp hi).1
      unfold v
      split <;> positivity
    have ds : (∏ i ∈ b, i)^2=∏ i ∈ s, d i := by
      have a : s.filter (fun i => i ∈ b) = b := by
        ext i
        exact mem_filter.trans (and_iff_right_of_imp fun hi => sub hi)
      unfold d
      rw [← prod_filter,a,prod_pow]
    have wide (t : ℕ) : k * (∏ i ∈ s, denom i (e i) t) ≤
        K * ∏ i ∈ r.filter (fun i => v i < t), v i ^ w i := by
      unfold K r
      rw [ds,prod_filter,prod_product,mul_assoc (k*_),
        mul_assoc k,← prod_mul_distrib,← prod_mul_distrib]
      apply Nat.mul_le_mul_left
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i hi
      apply (upper_denom (hp i hi) (e i) t).trans
      have b0 := hp i hi
      by_cases h : i ∈ b
      · by_cases lt : i < t
        · simp [w,v,d,h,lt]
        have lg : ¬ i^e i < t := not_lt.mpr ((le_of_not_gt lt).trans
          (Nat.le_self_pow (he _ hi).ne' _))
        simpa [w,v,d,h,lt,lg] using Nat.le_mul_of_pos_right (e i+1)
          (by positivity : 0 < i^2)
      · simp [w,v,d,h]
    have cut (i : ℕ × Bool) (hi : i ∈ r) : v i ≤
        K * ∏ j ∈ r.filter (fun j => v j < v i), v j ^ w j := by
      have m := (mem_product.mp hi).1
      refine (h _ ⟨i.1,m,?_⟩).trans (wide _)
      unfold v
      split
      · exact le_rfl
      · exact Nat.le_self_pow (he _ m).ne' _
    have small : 0 < ∏ i ∈ b, i := prod_pos fun i hi => by have := hp i (sub hi); omega
    have pk : 0 < K := Nat.mul_pos (Nat.mul_pos hk (tau_pos s e)) (pow_pos small _)
    have bd := sorted_bound r v w K pos cut
    have right : (∏ j ∈ r, (w j+1)) = 2^s.card*3^(s.card-7) := by
      unfold r
      rw [prod_product,← prod_sdiff sub]
      have a : (∏ x ∈ s \ b, ∏ y ∈ ({false,true} : Finset Bool), (w (x,y)+1)) =
          ∏ _x ∈ s \ b, (3*2 : ℕ) :=
        prod_congr rfl fun x hx => by simp [w,(mem_sdiff.mp hx).2]
      have f : (∏ x ∈ b, ∏ y ∈ ({false,true} : Finset Bool), (w (x,y)+1)) =
          ∏ _x ∈ b, (2 : ℕ) :=
        prod_congr rfl fun x hx => by simp [w,hx]
      rw [a,f,prod_const,prod_const,mul_pow,card_sdiff_of_subset sub,hb]
      have le := card_le_card sub
      rw [hb] at le
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel le,mul_comm]
    rw [right] at bd
    refine le_trans ?_ ((Nat.le_mul_of_pos_left _ pk).trans bd)
    unfold r
    rw [prod_product]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    have := hp i hi
    by_cases m : i ∈ b
    · simp [v,w,m]
    simpa [v,w,m] using Nat.le_mul_of_pos_left (i^e i) (by positivity : 0 < i^2)

  have normal_bound {s : Finset ℕ} {e : ℕ → ℕ}
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (hs : 7 ≤ s.card) (eq : exactSum s e) {b : Finset ℕ}
      (sub : b ⊆ s) (hb : b.card = 7) (low : ∀ i ∈ b, 42265*i < 1658880*(s.card-6))
      (ok : ∀ t : ℕ, (∃ i ∈ s, t ≤ i^(e i)) → ¬ saturated s e t) :
      let G := 2^s.card*3^(s.card-7)
      let d := (s.card+15)*G*2
      let T := 2*(Nat.log 3 (3*d)+1)*d
      let L := (1658880*(s.card-6)-1)/42265
      (∏ i ∈ s, i^(e i)) ≤
        (3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ b, i)^2)^G ∧
      (∏ i ∈ s, i^(e i)) ≤ (3*s.card*T^s.card*L^14)^G ∧
      (∏ i ∈ s, (e i+1)) ≤ T^s.card := by
    intro G d T L
    have hp (i : ℕ) (hi : i ∈ s) := (pr i hi).1.two_le
    have small := pinned_seven (e:=e) (show 0 < 3*s.card by omega) hp he sub hb
      (fun t ht => ordinary hp he eq (ok t ht))
    have bnd : (∏ i ∈ b, i)^2 ≤ L^14 := by
      have le : (∏ i ∈ b, i) ≤ ∏ _i ∈ b, L :=
        prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => by
          have := low i hi
          unfold L
          omega
      rw [prod_const,hb] at le
      exact (Nat.pow_le_pow_left le 2).trans_eq (by rw [← pow_mul])
    have n0 := small.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ bnd) _)
    have length := marked_height (prod_power_pos hp) hs
      (show 2^s.card ≤ G from Nat.le_mul_of_pos_right _ (by positivity))
      (show L ≤ 40*s.card by unfold L; omega) (partial_tau hp le_rfl) n0
    have tau : (∏ i ∈ s, (e i+1)) ≤ T^s.card :=
      (partial_tau hp le_rfl).trans (Nat.pow_le_pow_left length _)
    exact ⟨small,n0.trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ tau)) _),tau⟩

  exact @normal_bound

-- A lower bound on the number of divisors in a seven-prime prefix.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma divisor_weight :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {q : ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
        (_hs : s.card=7) (_hq : q ∈ ({23,29,31,37} : Finset ℕ)) (_ls : s={5,7,11,13,17,19,q})
        (_eq : 2*(∏ i ∈ s, scale i (e i)) ≤
          (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))),
        let T := ∏ i ∈ s, (e i+1)
        54000000000 ≤ T ∧ (q=29 → 5700000000000 ≤ T) ∧ (q=31 → 39000000000000 ≤ T) ∧
        (q=37 → 1000000000000000000 ≤ T) ∧
        106000000000*(∏ i ∈ s, i) ≤ 4*(∏ i ∈ s, (i-1))*T) ∧
    (∀ {m : Finset ℕ} {e : ℕ → ℕ} {p q H : ℕ}
        (_hp : ∀ i ∈ m, 2 ≤ i) (_he : ∀ i ∈ m, 0 < e i)
        (_hs : m.card=7) (_hq : q ∈ ({23,29,31,37} : Finset ℕ)) (_ls : m={5,7,11,13,17,19,q})
        (_ph : 2 ≤ p) (_hh : 2 ≤ H)
        (_up : (∏ i ∈ m, moment i (e i+1))*H ≤ (p-1)*(∏ i ∈ m, geom i (e i+1)))
        (_high : 2*(∏ i ∈ m, scale i (e i))*H <
          (∏ i ∈ m, moment i (e i+1))*H + (∏ i ∈ m, geom i (e i+1))),
        106000000000 < p) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e

  have telescoping : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      (p-1)*geom p (e+1) + 1 = p*p^e ∧
      (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e := local_facts.1
  have scale_pos : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      0 < scale p e := local_facts.2.1

  have moment_loss {s : Finset ℕ} {e : ℕ → ℕ} {U Z W : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i)
      (eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)))
      (hz : Z ≤ ∑ i ∈ s, U/((i-1)*(e i+1))) (hw : W ≤ ∏ i ∈ s, (e i+1)) :
      2*(U+Z)*W*(∏ i ∈ s, (i-1)) ≤ (U*W+U+Z)*(∏ i ∈ s, i) := by
    have cmp (i : ℕ) (hi : i ∈ s) : (i-1)*moment i (e i+1) ≤ i*scale i (e i) := by
      have := (telescoping (hp i hi) (e i)).2
      omega
    have p := additive_loss s (fun i => (i-1)*moment i (e i+1)) (fun i => i*scale i (e i))
      (fun i => U/((i-1)*(e i+1))) U cmp (by
        intro i hi
        have z := (telescoping (hp i hi) (e i)).2
        have low : moment i (e i+1) ≤ (e i+1)*geom i (e i+1) := by
          unfold moment geom
          rw [mul_sum]
          apply sum_le_sum
          intro j hj
          rw [mul_comm (e i+1)]
          exact Nat.mul_le_mul_left _ (mem_range.mp hj)
        let w := U/((i-1)*(e i+1))
        have v := Nat.mul_le_mul_left (w*(i-1)) low
        have g := Nat.mul_le_mul_right (geom i (e i+1))
          (show w*((i-1)*(e i+1)) ≤ U from Nat.div_mul_le_self _ _)
        change (U+w)*_ ≤ _
        linarith only [v,g,congrArg (fun x : ℕ => U*x) z])
    have a := (Nat.mul_le_mul_right _ (Nat.add_le_add_left hz U)).trans p
    have b : (∏ i ∈ s, (e i+1)*((i-1)*geom i (e i+1))) ≤ ∏ i ∈ s, i*scale i (e i) := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro i hi
      have z := (telescoping (hp i hi) (e i)).1
      unfold scale
      rw [mul_left_comm i]
      exact Nat.mul_le_mul_left _ (by omega)
    simp only [prod_mul_distrib] at a b
    have c := (Nat.mul_le_mul_right _ hw).trans b
    apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ i ∈ s, scale i (e i) from
      prod_pos fun i hi => scale_pos (hp i hi) _)
    linarith only [Nat.mul_le_mul_left W a,Nat.mul_le_mul_left (U+Z) c,
      Nat.mul_le_mul_left ((U+Z)*W*(∏ i ∈ s, (i-1))) eq]

  have mass_seven {s : Finset ℕ} {e : ℕ → ℕ} {q : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (hs : s.card=7) (hq : q ∈ ({23,29,31,37} : Finset ℕ)) (ls : s={5,7,11,13,17,19,q})
      (eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))) :
      let T := ∏ i ∈ s, (e i+1)
      54000000000 ≤ T ∧ (q=29 → 5700000000000 ≤ T) ∧ (q=31 → 39000000000000 ≤ T) ∧
      (q=37 → 1000000000000000000 ≤ T) ∧
      106000000000*(∏ i ∈ s, i) ≤ 4*(∏ i ∈ s, (i-1))*T := by
    intro T
    have step (c w : ℕ) (hc : c ≤ T)
        (cap : ∀ z : ℕ, 2*(1000000000+z)*c*(∏ i ∈ s, (i-1)) ≤
          (1000000000*c+1000000000+z)*(∏ i ∈ s, i) → z+7 ≤ 7*w) :
        1000000000^7 ≤ (∏ i ∈ s, (i-1))*T*w^7 := by
      have z := moment_loss (e:=e) (U:=1000000000) hp eq le_rfl hc
      have g := cap _ z
      have m := factor_mean (e:=e) (u:=1000000000) (w:=w) hp (by rw [hs]; exact g)
      rw [hs] at m
      exact m
    have first : 128 ≤ T := by
      rw [show 128 = 2^s.card by rw [hs]; decide,← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => Nat.succ_le_succ (he i hi)
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · have R : (∏ i ∈ s, i)=37182145 := by rw [ls]; decide +kernel
      have F : (∏ i ∈ s, (i-1))=18247680 := by rw [ls]; decide +kernel
      rw [R,F] at step ⊢
      have fst := step 128 3856114 first (by intro z hz; omega)
      have snd := step 1000000000 2688347 (by omega) (by intro z hz; omega)
      omega
    · have R : (∏ i ∈ s, i)=46881835 := by rw [ls]; decide +kernel
      have F : (∏ i ∈ s, (i-1))=23224320 := by rw [ls]; decide +kernel
      rw [R,F] at step ⊢
      have fst := step 128 2478356 first (by intro z hz; omega)
      have snd := step 1000000000 1332333 (by omega) (by intro z hz; omega)
      omega
    · have R : (∏ i ∈ s, i)=50115065 := by rw [ls]; decide +kernel
      have F : (∏ i ∈ s, (i-1))=24883200 := by rw [ls]; decide +kernel
      rw [R,F] at step ⊢
      have fst := step 128 2141602 first (by intro z hz; omega)
      have snd := step 1000000000 1000863 (by omega) (by intro z hz; omega)
      omega
    · have R : (∏ i ∈ s, i)=59814755 := by rw [ls]; decide +kernel
      have F : (∏ i ∈ s, (i-1))=29859840 := by rw [ls]; decide +kernel
      rw [R,F] at step ⊢
      have fst := step 128 1355891 first (by intro z hz; omega)
      have snd := step 1000000000 227433 (by omega) (by intro z hz; omega)
      omega

  have jump_prime_height {m : Finset ℕ} {e : ℕ → ℕ} {p q H : ℕ}
      (hp : ∀ i ∈ m, 2 ≤ i) (he : ∀ i ∈ m, 0 < e i)
      (hs : m.card=7) (hq : q ∈ ({23,29,31,37} : Finset ℕ)) (ls : m={5,7,11,13,17,19,q})
      (ph : 2 ≤ p) (hh : 2 ≤ H)
      (up : (∏ i ∈ m, moment i (e i+1))*H ≤ (p-1)*(∏ i ∈ m, geom i (e i+1)))
      (high : 2*(∏ i ∈ m, scale i (e i))*H <
        (∏ i ∈ m, moment i (e i+1))*H + (∏ i ∈ m, geom i (e i+1))) :
      106000000000 < p := by
    have above : 2*(∏ i ∈ m, scale i (e i)) ≤
        (∏ i ∈ m, moment i (e i+1)) + (∏ i ∈ m, geom i (e i+1)) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < H by omega)
      rw [add_mul]
      exact high.le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _)
    have size := (mass_seven hp he hs hq ls above).2.2.2.2
    have strong : 4*(∏ i ∈ m, scale i (e i)) < p*(∏ i ∈ m, geom i (e i+1)) := by
      linarith only [up,high,Nat.mul_le_mul_left (2*(∏ i ∈ m, scale i (e i))) hh,
        congrArg (fun z : ℕ => z*(∏ i ∈ m, geom i (e i+1))) (Nat.sub_add_cancel (by omega : 1 ≤ p))]
    have b : (∏ i ∈ m, (e i+1)*((i-1)*geom i (e i+1))) ≤ ∏ i ∈ m, i*scale i (e i) := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro i hi
      have z := (telescoping (hp i hi) (e i)).1
      unfold scale
      rw [mul_left_comm i]
      exact Nat.mul_le_mul_left _ (by omega)
    simp only [prod_mul_distrib] at b
    have w : 0 < (∏ i ∈ m, (i-1))*(∏ i ∈ m, (e i+1)) :=
      Nat.mul_pos (prod_pos fun i hi => by have := hp i hi; omega) (tau_pos m e)
    apply Nat.lt_of_mul_lt_mul_left (a := (∏ i ∈ m, i)*(∏ i ∈ m, scale i (e i)))
    linarith only [Nat.mul_lt_mul_of_pos_left strong w,Nat.mul_le_mul_left p b,
      Nat.mul_le_mul_right (∏ i ∈ m, scale i (e i)) size]

  exact ⟨@mass_seven,@jump_prime_height⟩

-- The exceptional case requires at least 7632000000002 binary digits.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma nine_cases :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
      (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))
    (∀ {s : Finset ℕ} {e : ℕ → ℕ}
        (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
        (_hs : s.card = 9) (_eq : exactSum s e)
        (_jump : ∃ p ∈ s, p ∣ e p+1 ∧ p ≤ e p+1 ∧ 7^(s.card-1) ≤ 4^(s.card-1)*(p-1) ∧
                  (∀ i ∈ s.erase p, e i+1 < p) ∧
                  ∃ m ⊆ s.erase p, 7 ≤ m.card ∧ m.card+2 ≤ s.card ∧
                    (∀ i ∈ m, i^e i < p^e p) ∧
                    (∀ i ∈ (s.erase p) \ m, p^(e p+1) ≤ i) ∧
                    (2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i)) ∧
                    (m.card = 7 → ∃ q ∈ ({23,29,31,37} : Finset ℕ), m = {5,7,11,13,17,19,q}) ∧
                    let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
                    let X := ∏ i ∈ m, moment i (e i+1)
                    let Y := ∏ i ∈ m, geom i (e i+1)
                    let Z := ∏ i ∈ m, scale i (e i)
                    2 ≤ H ∧ X < 2*Z ∧ 2*Z*H < X*H + Y ∧ X*H ≤ (p-1)*Y ∧
                    p*((e p+1)*(p-1)-1)*(X*H) + p*(p-1)*Y = 2*((e p+1)*(p-1)^2)*(Z*H)),
        ∃ p ∈ s, ∃ q ∈ s, ∃ a ∈ ({23,29,31,37} : Finset ℕ),
          (s.erase p).erase q = {5,7,11,13,17,19,a} ∧
          106000000000 < p ∧ p ∣ e p+1 ∧ p ≤ e p+1 ∧ p^(e p+1) ≤ q ∧ e q = 1 ∧
          let m := (s.erase p).erase q
          let X := ∏ i ∈ m, moment i (e i+1)
          let Y := ∏ i ∈ m, geom i (e i+1)
          ∃ D : ℕ, 0 < D ∧ (p-1)^2*D+2*X=(p-1)*Y ∧ D*q=X*moment p (e p+1)+Y*geom p (e p+1)) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i)
        (_hi : ∃ p ∈ s, ∃ q ∈ s, ∃ a ∈ ({23,29,31,37} : Finset ℕ),
                  (s.erase p).erase q = {5,7,11,13,17,19,a} ∧
                  106000000000 < p ∧ p ∣ e p+1 ∧ p ≤ e p+1 ∧ p^(e p+1) ≤ q ∧ e q = 1 ∧
                  let m := (s.erase p).erase q
                  let X := ∏ i ∈ m, moment i (e i+1)
                  let Y := ∏ i ∈ m, geom i (e i+1)
                  ∃ D : ℕ, 0 < D ∧ (p-1)^2*D+2*X=(p-1)*Y ∧ D*q=X*moment p (e p+1)+Y*geom p (e p+1)),
        7632000000000 < Nat.log 2 (∏ i ∈ s, i^(e i))) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))

  have jump_nine : ∀ {s : Finset ℕ} {e : ℕ → ℕ}
      (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_hs : s.card = 9) (_eq : exactSum s e)
      (_jump : ∃ p ∈ s, p ∣ e p+1 ∧ p ≤ e p+1 ∧ 7^(s.card-1) ≤ 4^(s.card-1)*(p-1) ∧
                (∀ i ∈ s.erase p, e i+1 < p) ∧
                ∃ m ⊆ s.erase p, 7 ≤ m.card ∧ m.card+2 ≤ s.card ∧
                  (∀ i ∈ m, i^e i < p^e p) ∧
                  (∀ i ∈ (s.erase p) \ m, p^(e p+1) ≤ i) ∧
                  (2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i)) ∧
                  (m.card = 7 → ∃ q ∈ ({23,29,31,37} : Finset ℕ), m = {5,7,11,13,17,19,q}) ∧
                  let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
                  let X := ∏ i ∈ m, moment i (e i+1)
                  let Y := ∏ i ∈ m, geom i (e i+1)
                  let Z := ∏ i ∈ m, scale i (e i)
                  2 ≤ H ∧ X < 2*Z ∧ 2*Z*H < X*H + Y ∧ X*H ≤ (p-1)*Y ∧
                  p*((e p+1)*(p-1)-1)*(X*H) + p*(p-1)*Y = 2*((e p+1)*(p-1)^2)*(Z*H)),
      ∃ p ∈ s, ∃ q ∈ s, ∃ a ∈ ({23,29,31,37} : Finset ℕ),
        (s.erase p).erase q = {5,7,11,13,17,19,a} ∧
        89 ≤ p ∧ p ∣ e p+1 ∧ p ≤ e p+1 ∧ p^(e p+1) ≤ q ∧ e q = 1 ∧
        let m := (s.erase p).erase q
        let X := ∏ i ∈ m, moment i (e i+1)
        let Y := ∏ i ∈ m, geom i (e i+1)
        ∃ D : ℕ, 0 < D ∧ (p-1)^2*D+2*X=(p-1)*Y ∧ D*q=X*moment p (e p+1)+Y*geom p (e p+1) := two_carries
  have jump_prime_height : ∀ {m : Finset ℕ} {e : ℕ → ℕ} {p q H : ℕ}
      (_hp : ∀ i ∈ m, 2 ≤ i) (_he : ∀ i ∈ m, 0 < e i)
      (_hs : m.card=7) (_hq : q ∈ ({23,29,31,37} : Finset ℕ)) (_ls : m={5,7,11,13,17,19,q})
      (_ph : 2 ≤ p) (_hh : 2 ≤ H)
      (_up : (∏ i ∈ m, moment i (e i+1))*H ≤ (p-1)*(∏ i ∈ m, geom i (e i+1)))
      (_high : 2*(∏ i ∈ m, scale i (e i))*H <
        (∏ i ∈ m, moment i (e i+1))*H + (∏ i ∈ m, geom i (e i+1))),
      106000000000 < p := divisor_weight.2

  have tall_nine {s : Finset ℕ} {e : ℕ → ℕ}
      (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (hs : s.card = 9) (eq : exactSum s e)
      (jump : ∃ p ∈ s, p ∣ e p+1 ∧ p ≤ e p+1 ∧ 7^(s.card-1) ≤ 4^(s.card-1)*(p-1) ∧
                (∀ i ∈ s.erase p, e i+1 < p) ∧
                ∃ m ⊆ s.erase p, 7 ≤ m.card ∧ m.card+2 ≤ s.card ∧
                  (∀ i ∈ m, i^e i < p^e p) ∧
                  (∀ i ∈ (s.erase p) \ m, p^(e p+1) ≤ i) ∧
                  (2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i)) ∧
                  (m.card = 7 → ∃ q ∈ ({23,29,31,37} : Finset ℕ), m = {5,7,11,13,17,19,q}) ∧
                  let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
                  let X := ∏ i ∈ m, moment i (e i+1)
                  let Y := ∏ i ∈ m, geom i (e i+1)
                  let Z := ∏ i ∈ m, scale i (e i)
                  2 ≤ H ∧ X < 2*Z ∧ 2*Z*H < X*H + Y ∧ X*H ≤ (p-1)*Y ∧
                  p*((e p+1)*(p-1)-1)*(X*H) + p*(p-1)*Y = 2*((e p+1)*(p-1)^2)*(Z*H)) :
      ∃ p ∈ s, ∃ q ∈ s, ∃ a ∈ ({23,29,31,37} : Finset ℕ),
        (s.erase p).erase q = {5,7,11,13,17,19,a} ∧
        106000000000 < p ∧ p ∣ e p+1 ∧ p ≤ e p+1 ∧ p^(e p+1) ≤ q ∧ e q = 1 ∧
        let m := (s.erase p).erase q
        let X := ∏ i ∈ m, moment i (e i+1)
        let Y := ∏ i ∈ m, geom i (e i+1)
        ∃ D : ℕ, 0 < D ∧ (p-1)^2*D+2*X=(p-1)*Y ∧ D*q=X*moment p (e p+1)+Y*geom p (e p+1) := by
    obtain ⟨u,uu,q,qq,z,hz,t,f⟩ := jump_nine pr he hs eq jump
    obtain ⟨un,du,uh,uq,one,d⟩ := f
    obtain ⟨p,pp,_,ph,_,_,m,sub,size,top,_,_,_,shape,rest⟩ := jump
    have count : m.card=7 := by omega
    obtain ⟨a,ha,ls⟩ := shape count
    obtain ⟨hh,_,high,up,_⟩ := rest
    have sel : m ⊆ s := sub.trans (erase_subset _ _)
    have big := jump_prime_height (fun i hi => (pr i (sel hi)).1.two_le) (fun i hi => he i (sel hi))
      count ha ls (pr p pp).1.two_le hh up high
    have same : p=u := by
      by_contra v
      have ne : p ≠ q := by intro h; rw [h,one] at ph; omega
      have mem : p ∈ (s.erase u).erase q := mem_erase.mpr ⟨ne,mem_erase.mpr ⟨v,pp⟩⟩
      rw [t] at mem
      simp only [mem_insert,mem_singleton] at mem hz
      omega
    exact ⟨u,uu,q,qq,z,hz,t,same ▸ big,du,uh,uq,one,d⟩

  have nine_binary_high {s : Finset ℕ} {e : ℕ → ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i)
      (hi : ∃ p ∈ s, ∃ q ∈ s, ∃ a ∈ ({23,29,31,37} : Finset ℕ),
                (s.erase p).erase q = {5,7,11,13,17,19,a} ∧
                106000000000 < p ∧ p ∣ e p+1 ∧ p ≤ e p+1 ∧ p^(e p+1) ≤ q ∧ e q = 1 ∧
                let m := (s.erase p).erase q
                let X := ∏ i ∈ m, moment i (e i+1)
                let Y := ∏ i ∈ m, geom i (e i+1)
                ∃ D : ℕ, 0 < D ∧ (p-1)^2*D+2*X=(p-1)*Y ∧ D*q=X*moment p (e p+1)+Y*geom p (e p+1)) :
      7632000000000 < Nat.log 2 (∏ i ∈ s, i^(e i)) := by
    obtain ⟨p,pp,q,qq,_,_,_,big,_,ph,uq,one,_⟩ := hi
    have ne : q ≠ p := by intro z; rw [z] at one; omega
    have qp := mem_erase.mpr ⟨ne,qq⟩
    have rest : 0 < ∏ i ∈ (s.erase p).erase q, i^(e i) :=
      prod_power_pos fun i hi => hp i (mem_of_mem_erase (mem_of_mem_erase hi))
    rw [← mul_prod_erase s _ pp,← mul_prod_erase _ (fun i => i^e i) qp,one,pow_one]
    have low : 2^36 ≤ p := by omega
    refine lt_of_lt_of_le (by omega : 7632000000000 < 36*(e p+(e p+1)))
      (Nat.le_log_of_pow_le (by decide : 1 < 2) ?_)
    calc
      _ = (2^36)^(e p+(e p+1)) := pow_mul _ _ _
      _ ≤ p^(e p+(e p+1)) := Nat.pow_le_pow_left low _
      _ ≤ _ := by
        rw [pow_add]
        exact Nat.mul_le_mul_left _ (uq.trans (Nat.le_mul_of_pos_right _ rest))

  exact ⟨@tall_nine,@nine_binary_high⟩

def H1 : Prop :=
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  ∀ (s : Finset ℕ) (e : ℕ → ℕ), s.card = 7 →
  (∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) →
  (let R := ∏ i ∈ s, i
    let F := ∏ i ∈ s, (i-1)
    let K := 3*s.card*(∏ i ∈ s, (e i+1))*F^2
    2*F < R ∧
    (∏ i ∈ s, i^e i) ≤ K^(2^s.card-1) ∧
    (∀ i ∈ s, i^e i ≤ K * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) ∧
    (∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)), R*(c-(p-1)) ≤ c*(R-2*F)*p*(e p+1)) ∧
    (∀ p ∈ s,
      let W := ∏ i ∈ s.erase p, moment i (e i+1)
      let Y := ∏ i ∈ s.erase p, geom i (e i+1)
      W ≠ (p-1)*Y ∧ W ≡ (p-1)*Y+2*(p-1)^2*(∏ i ∈ s, scale i (e i)) [MOD p^(e p+1)])) →
  (∃ q ∈ ({23,29,31} : Finset ℕ), s={5,7,11,13,17,19,q} ∧
    let T := ∏ i ∈ s, (e i+1)
    54000000000 ≤ T ∧ (q=29 → 5700000000000 ≤ T) ∧ (q=31 → 39000000000000 ≤ T) ∧
    106000000000*(∏ i ∈ s, i) ≤ 4*(∏ i ∈ s, (i-1))*T) →
  (∏ i ∈ s, (e i+1)) ≤ 2^58 →
  (∀ i ∈ s, i^e i ≤ 2^112 * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) →
  (∀ i ∈ s, i^e i ≤ 21*(∏ j ∈ s, (e j+1))*
    (∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j)*
    (∏ j ∈ s.filter (fun j => i^e i ≤ j^e j), (j-1))^2) →
  (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) ≠
    2*(∏ i ∈ s, scale i (e i))

def H2 : Prop :=
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  ∀ (s : Finset ℕ) (e : ℕ → ℕ), s.card = 8 →
  (∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) →
  (let R := ∏ i ∈ s, i
    let F := ∏ i ∈ s, (i-1)
    let K := 3*s.card*(∏ i ∈ s, (e i+1))*F^2
    2*F < R ∧
    (∏ i ∈ s, i^e i) ≤ K^(2^s.card-1) ∧
    (∀ i ∈ s, i^e i ≤ K * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) ∧
    (∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)), R*(c-(p-1)) ≤ c*(R-2*F)*p*(e p+1)) ∧
    (∀ p ∈ s,
      let W := ∏ i ∈ s.erase p, moment i (e i+1)
      let Y := ∏ i ∈ s.erase p, geom i (e i+1)
      W ≠ (p-1)*Y ∧ W ≡ (p-1)*Y+2*(p-1)^2*(∏ i ∈ s, scale i (e i)) [MOD p^(e p+1)])) →
  ∀ r ∈ s, (∀ i ∈ s, i ≤ r) →
  2000*(∏ i ∈ s, (i-1)) < 999*(∏ i ∈ s, i) →
  (∃ d t u v : ℕ, s.erase r = {5,7,11,d,t,u,v} ∧ 11 < d ∧ d < t ∧ t < u ∧ u < v ∧ v < r ∧
    ((d=13 ∧ t=17 ∧ u=19 ∧ v ≤ 73) ∨
    (d=13 ∧ t=17 ∧ u=23 ∧ v ≤ 53) ∨
    (d=13 ∧ t=17 ∧ u=29 ∧ v ≤ 43) ∨
    (d=13 ∧ t=17 ∧ u=31 ∧ v ≤ 41) ∨
    (d=13 ∧ t=19 ∧ u=23 ∧ v ≤ 43) ∨
    (d=13 ∧ t=19 ∧ u=29 ∧ v ≤ 37) ∨
    (d=17 ∧ t=19 ∧ u=23 ∧ v ≤ 29))) →
  (∏ i ∈ s.erase r, (i-1)) ≤ 59719680 →
  (∀ i ∈ s.erase r, i ≤ 73) →
  (743 < r → ∃ q ∈ ({23,29,31,37} : Finset ℕ), s.erase r = {5,7,11,13,17,19,q}) →
  (2^294 < r → ∃ q ∈ ({23,29,31} : Finset ℕ), s.erase r = {5,7,11,13,17,19,q}) →
  let k := 24*(∏ i ∈ s, (e i+1))*(∏ i ∈ s.erase r, (i-1))^2
  k ≤ 2^147 → (∏ i ∈ s, (e i+1)) ≤ 2^91 → r ≤ (2^147)^128 →
  (∏ i ∈ s, i^e i) ≤ (2^147)^(3*2^8) →
  (∀ i ∈ s, e i ≤ 28224) →
  (∀ i ∈ s, i^e i ≤ (2^147)^(3*2^((s.filter fun j => j^e j < i^e i).card))) →
  (∀ t : ℕ, (∃ i ∈ s, t ≤ i^e i) →
    t ≤ k * (if r < t then r^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j) →
  (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) ≠
    2*(∏ i ∈ s, scale i (e i))

def H3 : Prop :=
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  ∀ (s : Finset ℕ) (e : ℕ → ℕ), 9 ≤ s.card →
  (∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) →
  (let R := ∏ i ∈ s, i
    let F := ∏ i ∈ s, (i-1)
    let K := 3*s.card*(∏ i ∈ s, (e i+1))*F^2
    2*F < R ∧
    (∏ i ∈ s, i^e i) ≤ K^(2^s.card-1) ∧
    (∀ i ∈ s, i^e i ≤ K * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) ∧
    (∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)), R*(c-(p-1)) ≤ c*(R-2*F)*p*(e p+1)) ∧
    (∀ p ∈ s,
      let W := ∏ i ∈ s.erase p, moment i (e i+1)
      let Y := ∏ i ∈ s.erase p, geom i (e i+1)
      W ≠ (p-1)*Y ∧ W ≡ (p-1)*Y+2*(p-1)^2*(∏ i ∈ s, scale i (e i)) [MOD p^(e p+1)])) →
  ∀ b ⊆ s, b.card = 7 → (∀ i ∈ b, 42265*i < 1658880*(s.card-6)) →
  (let G := 2^s.card*3^(s.card-7)
    let d := (s.card+15)*G*2
    let T := 2*(Nat.log 3 (3*d)+1)*d
    let L := (1658880*(s.card-6)-1)/42265
    (∏ i ∈ s, i^(e i)) ≤
      (3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ b, i)^2)^G ∧
    (∏ i ∈ s, i^(e i)) ≤ (3*s.card*T^s.card*L^14)^G ∧
    (∏ i ∈ s, (e i+1)) ≤ T^s.card) →
  (s.card=9 → Nat.log 2 (∏ i ∈ s, i^(e i)) < 1400832) →
  (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) ≠
    2*(∏ i ∈ s, scale i (e i))

def H4 : Prop :=
  ∀ (s : Finset ℕ) (e : ℕ → ℕ), 9 ≤ s.card →
  (∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) →
  let h i := e i+1
  let M p := ∑ j ∈ range (h p), p^j*(j+1)
  let G p := ∑ j ∈ range (h p), p^j
  let X (b : Finset ℕ) := ∏ i ∈ b, M i
  let Y (b : Finset ℕ) := ∏ i ∈ b, G i
  let Z (b : Finset ℕ) := ∏ i ∈ b, h i*i^e i
  let n := ∏ i ∈ s, i^e i
  let r := s.card
  let R := ∏ i ∈ s, i
  let F := ∏ i ∈ s, (i-1)
  let K := 3*r*(∏ i ∈ s, h i)*F^2
  (2*F < R ∧ n ≤ K^(2^r-1) ∧
   (∀ i ∈ s, i^e i ≤ K * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) ∧
   (∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, h i), R*(c-(p-1)) ≤ c*(R-2*F)*p*h p) ∧
   (∀ p ∈ s,
     let W := X (s.erase p)
     let B := (p-1)*Y (s.erase p)
     W ≠ B ∧ W ≡ B+2*(p-1)^2*Z s [MOD p^h p])) →
  (∃ b ⊆ s, b.card=7 ∧ ∀ i ∈ b, 42265*i < 1658880*(r-6)) →
  (let N := 6^r
   let E := (N+1)*N
   let D := r*((1+E*r)*N)*2
   let L := 2*(Nat.log 3 (3*D)+1)*D
   let T := (3*r*L^r)^E
   n ≤ ((3*r+T^T)*T^r)^N ∧ ∀ p ∈ s, h p ≤ T) →
  (∃ p ∈ s, p ∣ h p ∧ p ≤ h p ∧ 7^(r-1) ≤ 4^(r-1)*(p-1) ∧
    (∀ i ∈ s.erase p, h i < p) ∧
    ∃ m ⊆ s.erase p, 7 ≤ m.card ∧ m.card+2 ≤ r ∧
      (∀ i ∈ m, i^e i < p^e p) ∧
      (∀ i ∈ (s.erase p) \ m, p^h p ≤ i) ∧
      (2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i)) ∧
      (m.card = 7 → ∃ q ∈ ({23,29,31,37} : Finset ℕ), m = {5,7,11,13,17,19,q}) ∧
      let H := ∏ i ∈ (s.erase p) \ m, h i
      2 ≤ H ∧ X m < 2*Z m ∧ 2*Z m*H < X m*H + Y m ∧ X m*H ≤ (p-1)*Y m ∧
      p*(h p*(p-1)-1)*(X m*H) + p*(p-1)*Y m = 2*(h p*(p-1)^2)*(Z m*H)) →
  (r=9 → 7632000000000 < Nat.log 2 n ∧
    ∃ p ∈ s, ∃ q ∈ s, ∃ a ∈ ({23,29,31,37} : Finset ℕ),
      (s.erase p).erase q = {5,7,11,13,17,19,a} ∧
      106000000000 < p ∧ p ∣ h p ∧ p ≤ h p ∧ p^h p ≤ q ∧ e q = 1 ∧
      let m := (s.erase p).erase q
      ∃ D : ℕ, 0 < D ∧ (p-1)^2*D+2*X m=(p-1)*Y m ∧ D*q=X m*M p+Y m*G p) →
  X s + Y s ≠ 2*Z s

lemma next_digit {p e A B W G P : ℕ}
    (hl : (p-1)^2*A = p*((e+1)*(p-1)-1)*p^e+1)
    (hg : (p-1)^2*B+(p-1) = p*(p-1)*p^e)
    (eq : A*W+B*G=2*((e+1)*p^e*P)) :
    W ≡ (p-1)*G+2*(p-1)^2*((e+1)*p^e*P) [MOD p^(e+1)] := by
  let m := ((e+1)*(p-1)-1)*W+(p-1)*G
  have t : W+p^(e+1)*m = (p-1)*G+2*(p-1)^2*((e+1)*p^e*P) := by
    unfold m
    rw [pow_succ]
    linarith only [congrArg (fun z : ℕ => z*W) hl,congrArg (fun z : ℕ => z*G) hg,
      congrArg (fun z : ℕ => (p-1)^2*z) eq]
  rw [← t]
  unfold Nat.ModEq
  rw [Nat.add_mul_mod_self_left]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3600 in
lemma checks :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    ∀ {s : Finset ℕ} {e : ℕ → ℕ},
    (∀ i ∈ s, 3 ≤ i) → (∀ i ∈ s, Nat.Prime i) → (∀ i ∈ s, 0 < e i) →
    7 ≤ s.card →
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i)) →
    let R := ∏ i ∈ s, i
    let F := ∏ i ∈ s, (i-1)
    let K := 3*s.card*(∏ i ∈ s, (e i+1))*F^2
    2*F < R ∧
    (∏ i ∈ s, i^e i) ≤ K^(2^s.card-1) ∧
    (∀ i ∈ s, i^e i ≤ K * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) ∧
    (∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)), R*(c-(p-1)) ≤ c*(R-2*F)*p*(e p+1)) ∧
    (∀ p ∈ s,
      let W := ∏ i ∈ s.erase p, moment i (e i+1)
      let Y := ∏ i ∈ s.erase p, geom i (e i+1)
      W ≠ (p-1)*Y ∧ W ≡ (p-1)*Y+2*(p-1)^2*(∏ i ∈ s, scale i (e i)) [MOD p^(e p+1)]) := by
  intro moment geom scale
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  have telescoping : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      (p-1)*geom p (e+1) + 1 = p*p^e ∧
      (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e := local_facts.1
  have scale_pos : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      0 < scale p e := local_facts.2.1
  have coarse : ∀ {p e : ℕ} (_hp : 2 ≤ p) (_he : 0 < e),
      scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e := local_facts.2.2.1
  have closed : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
      (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e := local_facts.2.2.2.1
  have ratio_real : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      e * geom p (e+1) < moment p (e+1) := exact_cut.2.1
  have indivisible : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (_hp : 3 ≤ p) (_pp : Nat.Prime p)
      (_pr : ∀ i ∈ s, Nat.Prime i) (_hl : ∀ i ∈ s, i ≠ p ∧ e i+1 < p),
      ¬ p ∣ 2*(p-1)*(∏ i ∈ s, scale i (e i)) := scales.2.2.1
  have staircase : ∀ (s : Finset ℕ) (e : ℕ → ℕ) (_hs : s.Nonempty)
      (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i)
      (_he : ∀ i ∈ s, 0 < e i) (_oddFactor : ∃ i ∈ s, 3 ≤ i)
      (_eq : (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))),
      let k := 3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2
      (∏ i ∈ s, i^(e i)) ≤ k^(2^s.card-1) ∧
        (∀ i ∈ s, i^e i ≤ k * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) := scales.2.2.2.2.2.1
  have high_at_prime : ∀ (s : Finset ℕ) (e : ℕ → ℕ)
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))) {p c : ℕ} (_hm : p ∈ s) (_hc : c ≤ ∏ i ∈ s.erase p, (e i+1)),
      (∏ i ∈ s, i)*(c-(p-1)) ≤
        c*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1)))*p*(e p+1) := scales.2.2.2.2.2.2.1
  have high_gap : ∀ {s : Finset ℕ} {e : ℕ → ℕ} (_hs : 7 ≤ s.card)
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))),
      (2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i)) ∧ ∃ i ∈ s, i ≤ 3*s.card := scales.2.2.2.2.2.2.2.2.1

  have ratio_real {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
      e * geom p (e+1) < moment p (e+1) := by
    obtain ⟨hb,ha⟩ := telescoping hp e
    have z : geom p (e+1) < p*p^e := by
      have := Nat.le_mul_of_pos_left (geom p (e+1)) (show 0 < p-1 by omega)
      omega
    apply Nat.lt_of_mul_lt_mul_left (a := p-1)
    unfold scale at ha
    linarith only [ha,z,congrArg (fun u : ℕ => e*u) hb,Nat.zero_le e]

  have unequal {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (eq : exactSum s e) (pp : p ∈ s) (p3 : 3 ≤ p) :
      (∏ i ∈ s.erase p, moment i (e i+1)) ≠ (p-1)*(∏ i ∈ s.erase p, geom i (e i+1)) := by
    intro tie
    have gp (i : ℕ) (hi : i ∈ s) : 0 < geom i (e i+1) :=
      lt_trans (pow_pos (pr i hi).pos _) (coarse (hp i hi) (he i hi)).2.1
    have other (i : ℕ) (hi : i ∈ s.erase p) : i ≠ p ∧ e i+1 < p := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      have d : e i * (∏ j ∈ s.erase p, geom j (e j+1)) <
          ∏ j ∈ s.erase p, moment j (e j+1) := by
        rw [← mul_prod_erase _ (fun j => geom j (e j+1)) hi,
          ← mul_prod_erase _ (fun j => moment j (e j+1)) hi,← mul_assoc]
        have sub (j : ℕ) (hj : j ∈ (s.erase p).erase i) :=
          (mem_erase.mp (mem_erase.mp hj).2).2
        have z : 0 < ∏ j ∈ (s.erase p).erase i, geom j (e j+1) :=
          prod_pos fun j hj => gp j (sub j hj)
        refine (Nat.mul_lt_mul_of_pos_right (ratio_real (hp i mem) (e i)) z).trans_le ?_
        exact Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _)
          fun j hj => le_trans (Nat.le_mul_of_pos_left _ (he j (sub j hj)))
            (ratio_real (hp j (sub j hj)) _).le)
      rw [tie] at d
      have := Nat.lt_of_mul_lt_mul_right d
      exact ⟨ne,by omega⟩
    have nd := indivisible p3 (pr p pp) (fun i hi => pr i (mem_of_mem_erase hi)) other
    unfold exactSum at eq
    rw [← mul_prod_erase s _ pp,← mul_prod_erase s (fun i => geom i (e i+1)) pp,
      ← mul_prod_erase s (fun i => scale i (e i)) pp] at eq
    apply nd
    refine ⟨∏ i ∈ s.erase p, moment i (e i+1),?_⟩
    apply Nat.eq_of_mul_eq_mul_left (scale_pos (hp p pp) (e p))
    have a := (telescoping (hp p pp) (e p)).2
    linarith only [congrArg (fun z : ℕ => z*(∏ i ∈ s.erase p, moment i (e i+1))) a,
      congrArg (fun z : ℕ => geom p (e p+1)*z) tie,congrArg (fun z : ℕ => (p-1)*z) eq]

  intro s e hp pr he hs eq
  have two (i : ℕ) (hi : i ∈ s) : 2 ≤ i := le_trans (by decide) (hp i hi)
  have heq : exactSum s e := eq
  have ne := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨i,hi⟩ := ne
  have oddFactor : ∃ i ∈ s, 3 ≤ i := ⟨i,hi,hp i hi⟩
  have box := staircase s e ⟨i,hi⟩ two pr he oddFactor eq
  have phi := (high_gap hs two he (le_of_eq eq.symm)).1
  refine ⟨phi,box.1,box.2,?_,?_⟩
  · intro p h c l
    exact high_at_prime s e two he (le_of_eq eq.symm) h l
  intro p pp
  refine ⟨unequal two pr he heq pp (hp p pp),?_⟩
  unfold exactSum at heq
  rw [← mul_prod_erase s _ pp,← mul_prod_erase s (fun i => geom i (e i+1)) pp,
    ← mul_prod_erase s (fun i => scale i (e i)) pp] at heq
  rw [← mul_prod_erase s (fun i => scale i (e i)) pp]
  obtain ⟨l,r⟩ := closed (two p pp) (e p)
  exact next_digit l r heq

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 3600 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2.H3 := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
    (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
      2*(∏ i ∈ s, denom i (e i) t)
  have identity : ∀ {n : ℕ} (_hn : n ≠ 0) (_ha : OeisA245212.a n = (σ 1 n : ℤ)),
      (∏ p ∈ n.primeFactors, moment p (n.factorization p+1)) +
        (∏ p ∈ n.primeFactors, geom p (n.factorization p+1)) =
        2*n*(∏ p ∈ n.primeFactors, (n.factorization p+1)) := scales.1
  have search_region : ∀ {s : Finset ℕ} {e : ℕ → ℕ} (_hs : s.card=7)
      (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_eq : exactSum s e),
      (∃ q ∈ ({23,29,31} : Finset ℕ), s={5,7,11,13,17,19,q}) ∧
      (∏ i ∈ s, (e i+1)) ≤ 2^58 ∧
      (∀ i ∈ s, i^e i ≤ 2^112 * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j) ∧
      (∀ i ∈ s, i^e i ≤ 21*(∏ j ∈ s, (e j+1))*
        (∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j)*
        (∏ j ∈ s.filter (fun j => i^e i ≤ j^e j), (j-1))^2) := count_seven
  have marker_step : ∀ {s : Finset ℕ} {r : ℕ} (_hs : s.card=8)
      (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
      (_phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
      (_hr : r ∈ s) (_mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
      (_he : ∀ i ∈ s, 0 < e i) (_eq : exactSum s e),
      let k := 24*(∏ i ∈ s, (e i+1))*(∏ i ∈ s.erase r, (i-1))^2
      ∀ t : ℕ, (∃ i ∈ s, t ≤ i^e i) →
        t ≤ k * (if r < t then r^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j := eight_levels.2.1
  have compact_eight : ∀ {s : Finset ℕ} {r : ℕ} (_hs : s.card=8)
      (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
      (_phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
      (_hr : r ∈ s) (_mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
      (_he : ∀ i ∈ s, 0 < e i) (_eq : exactSum s e),
      let k := 24*(∏ i ∈ s, (e i+1))*(∏ i ∈ s.erase r, (i-1))^2
      k ≤ 2^147 ∧ (∏ i ∈ s, (e i+1)) ≤ 2^91 ∧ r ≤ (2^147)^128 ∧
      (∏ i ∈ s, i^e i) ≤ (2^147)^(3*2^8) ∧
      (∀ i ∈ s, i^e i ≤ (2^147)^(3*2^((s.filter fun j => j^e j < i^e i).card))) := eight_levels.2.2.1
  have after_eight_far : ∀ {s : Finset ℕ} {r : ℕ} (_hs : s.card=8)
      (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
      (_phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
      (_hr : r ∈ s) (_mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
      (_he : ∀ i ∈ s, 0 < e i) (_eq : exactSum s e) (_far : 2^294 < r),
      ∃ q ∈ ({23,29,31} : Finset ℕ), s.erase r = {5,7,11,13,17,19,q} := eight_levels.2.2.2
  have oct_margin : ∀ {s : Finset ℕ} {r : ℕ} (_hs : s.card=8)
      (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
      (_phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
      (_hr : r ∈ s) (_mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
      (_he : ∀ i ∈ s, 0 < e i) (_eq : exactSum s e),
      2000*(∏ i ∈ s, (i-1)) < 999*(∏ i ∈ s, i) := eight_margin.1
  have oct_cut : ∀ {s : Finset ℕ} {r : ℕ} (_hs : s.card=8)
      (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i)
      (_phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i))
      (_hr : r ∈ s) (_mx : ∀ i ∈ s, i ≤ r) {e : ℕ → ℕ}
      (_he : ∀ i ∈ s, 0 < e i) (_eq : exactSum s e) (_far : 743 < r),
      ∃ q ∈ ({23,29,31,37} : Finset ℕ), s.erase r = {5,7,11,13,17,19,q} := eight_margin.2
  have jump_structure : ∀ {s : Finset ℕ} {e : ℕ → ℕ}
      (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_hs : 0 < s.card) (_eq : exactSum s e)
      {t : ℕ} (_ht : ∃ i ∈ s, t ≤ i^(e i)) (_h : saturated s e t),
      ∃ p ∈ s, p ∣ e p+1 ∧ p ≤ e p+1 ∧ 7^(s.card-1) ≤ 4^(s.card-1)*(p-1) ∧
        (∀ i ∈ s.erase p, e i+1 < p) ∧
        ∃ m ⊆ s.erase p, 7 ≤ m.card ∧ m.card+2 ≤ s.card ∧
          (∀ i ∈ m, i^e i < p^e p) ∧
          (∀ i ∈ (s.erase p) \ m, p^(e p+1) ≤ i) ∧
          (2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i)) ∧
          (m.card = 7 → ∃ q ∈ ({23,29,31,37} : Finset ℕ), m = {5,7,11,13,17,19,q}) ∧
          let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
          let X := ∏ i ∈ m, moment i (e i+1)
          let Y := ∏ i ∈ m, geom i (e i+1)
          let Z := ∏ i ∈ m, scale i (e i)
          2 ≤ H ∧ X < 2*Z ∧ 2*Z*H < X*H + Y ∧ X*H ≤ (p-1)*Y ∧
          p*((e p+1)*(p-1)-1)*(X*H) + p*(p-1)*Y = 2*((e p+1)*(p-1)^2)*(Z*H) := jump_facts
  have normal_bound : ∀ {s : Finset ℕ} {e : ℕ → ℕ}
      (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_hs : 7 ≤ s.card) (_eq : exactSum s e) {b : Finset ℕ}
      (_sub : b ⊆ s) (_hb : b.card = 7) (_low : ∀ i ∈ b, 42265*i < 1658880*(s.card-6))
      (_ok : ∀ t : ℕ, (∃ i ∈ s, t ≤ i^(e i)) → ¬ saturated s e t),
      let G := 2^s.card*3^(s.card-7)
      let d := (s.card+15)*G*2
      let T := 2*(Nat.log 3 (3*d)+1)*d
      let L := (1658880*(s.card-6)-1)/42265
      (∏ i ∈ s, i^(e i)) ≤
        (3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ b, i)^2)^G ∧
      (∏ i ∈ s, i^(e i)) ≤ (3*s.card*T^s.card*L^14)^G ∧
      (∏ i ∈ s, (e i+1)) ≤ T^s.card := seven_markers
  have mass_seven : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {q : ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_hs : s.card=7) (_hq : q ∈ ({23,29,31,37} : Finset ℕ)) (_ls : s={5,7,11,13,17,19,q})
      (_eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1))),
      let T := ∏ i ∈ s, (e i+1)
      54000000000 ≤ T ∧ (q=29 → 5700000000000 ≤ T) ∧ (q=31 → 39000000000000 ≤ T) ∧
      (q=37 → 1000000000000000000 ≤ T) ∧
      106000000000*(∏ i ∈ s, i) ≤ 4*(∏ i ∈ s, (i-1))*T := divisor_weight.1
  have tall_nine : ∀ {s : Finset ℕ} {e : ℕ → ℕ}
      (_pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
      (_hs : s.card = 9) (_eq : exactSum s e)
      (_jump : ∃ p ∈ s, p ∣ e p+1 ∧ p ≤ e p+1 ∧ 7^(s.card-1) ≤ 4^(s.card-1)*(p-1) ∧
                (∀ i ∈ s.erase p, e i+1 < p) ∧
                ∃ m ⊆ s.erase p, 7 ≤ m.card ∧ m.card+2 ≤ s.card ∧
                  (∀ i ∈ m, i^e i < p^e p) ∧
                  (∀ i ∈ (s.erase p) \ m, p^(e p+1) ≤ i) ∧
                  (2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i)) ∧
                  (m.card = 7 → ∃ q ∈ ({23,29,31,37} : Finset ℕ), m = {5,7,11,13,17,19,q}) ∧
                  let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
                  let X := ∏ i ∈ m, moment i (e i+1)
                  let Y := ∏ i ∈ m, geom i (e i+1)
                  let Z := ∏ i ∈ m, scale i (e i)
                  2 ≤ H ∧ X < 2*Z ∧ 2*Z*H < X*H + Y ∧ X*H ≤ (p-1)*Y ∧
                  p*((e p+1)*(p-1)-1)*(X*H) + p*(p-1)*Y = 2*((e p+1)*(p-1)^2)*(Z*H)),
      ∃ p ∈ s, ∃ q ∈ s, ∃ a ∈ ({23,29,31,37} : Finset ℕ),
        (s.erase p).erase q = {5,7,11,13,17,19,a} ∧
        106000000000 < p ∧ p ∣ e p+1 ∧ p ≤ e p+1 ∧ p^(e p+1) ≤ q ∧ e q = 1 ∧
        let m := (s.erase p).erase q
        let X := ∏ i ∈ m, moment i (e i+1)
        let Y := ∏ i ∈ m, geom i (e i+1)
        ∃ D : ℕ, 0 < D ∧ (p-1)^2*D+2*X=(p-1)*Y ∧ D*q=X*moment p (e p+1)+Y*geom p (e p+1) := nine_cases.1
  have nine_binary_high : ∀ {s : Finset ℕ} {e : ℕ → ℕ}
      (_hp : ∀ i ∈ s, 2 ≤ i)
      (_hi : ∃ p ∈ s, ∃ q ∈ s, ∃ a ∈ ({23,29,31,37} : Finset ℕ),
                (s.erase p).erase q = {5,7,11,13,17,19,a} ∧
                106000000000 < p ∧ p ∣ e p+1 ∧ p ≤ e p+1 ∧ p^(e p+1) ≤ q ∧ e q = 1 ∧
                let m := (s.erase p).erase q
                let X := ∏ i ∈ m, moment i (e i+1)
                let Y := ∏ i ∈ m, geom i (e i+1)
                ∃ D : ℕ, 0 < D ∧ (p-1)^2*D+2*X=(p-1)*Y ∧ D*q=X*moment p (e p+1)+Y*geom p (e p+1)),
      7632000000000 < Nat.log 2 (∏ i ∈ s, i^(e i)) := nine_cases.2

  intro h₁ h₂ h₃ h₄ n ho h3 hs _ ha
  have hn := ho.pos.ne'
  let s := n.primeFactors
  let e : ℕ → ℕ := n.factorization
  change 7 ≤ s.card at hs
  have ne : s.Nonempty := card_pos.mp (by omega)
  have he (i : ℕ) (hi : i ∈ s) : 0 < e i :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (show i ∈ n.factorization.support from by simpa only [Nat.support_factorization] using hi))
  have pr (i : ℕ) (hi : i ∈ s) := Nat.prime_of_mem_primeFactors (n:=n) hi
  have hp (i : ℕ) (hi : i ∈ s) : 5 ≤ i := by
    have d := Nat.dvd_of_mem_primeFactors (n:=n) hi
    have hne : i ≠ 3 := fun z => h3 (z ▸ d)
    have := (pr i hi).two_le
    have := Nat.odd_iff.mp (Odd.of_dvd_nat ho d)
    omega
  have pair (i : ℕ) (hi : i ∈ s) := And.intro (pr i hi) (hp i hi)
  have facts (i : ℕ) (hi : i ∈ s) := And.intro (pr i hi) (And.intro (hp i hi) (he i hi))
  have two (i : ℕ) (hi : i ∈ s) : 2 ≤ i := (pr i hi).two_le
  have z : (∏ i ∈ s, i^e i) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have eq : exactSum s e := by
    unfold exactSum scale
    rw [identity hn ha,prod_mul_distrib,z]
    change 2*n*(∏ i ∈ s, (e i+1)) = 2*((∏ i ∈ s, (e i+1))*n)
    ring
  have core := checks (s:=s) (e:=e) (fun i hi => le_trans (by decide) (hp i hi)) pr he hs eq
  have phi := core.1
  by_cases a : s.card = 7
  · obtain ⟨⟨q,hq,shape⟩,lim,rank,mul⟩ := search_region a pair he eq
    have hq' : q ∈ ({23,29,31,37} : Finset ℕ) := by
      simp only [mem_insert,mem_singleton] at hq ⊢
      tauto
    obtain ⟨lo,v,w,_,weight⟩ := mass_seven two he a hq' shape (le_of_eq eq.symm)
    exact h₁ s e a facts core ⟨q,hq,shape,lo,v,w,weight⟩ lim rank mul eq
  by_cases a' : s.card = 8
  · let r := s.max' ne
    have hr : r ∈ s := max'_mem _ _
    have mx (i : ℕ) (hi : i ∈ s) : i ≤ r := le_max' s i hi
    obtain ⟨shape,sm,cap,_⟩ := support_eight a' pair phi hr mx
    obtain ⟨k,tau,rt,num,base⟩ := compact_eight a' pair phi hr mx he eq
    exact h₂ s e a' facts core r hr mx (oct_margin a' pair phi hr mx he eq) shape sm cap
      (oct_cut a' pair phi hr mx he eq) (after_eight_far a' pair phi hr mx he eq)
      k tau rt num (exponent_cap a' hp base) base (marker_step a' pair phi hr mx he eq) eq
  have nine : 9 ≤ s.card := by omega
  have small := seven_small hs pair phi
  by_cases hit : ∃ t : ℕ, (∃ i ∈ s, t ≤ i^(e i)) ∧ saturated s e t
  · obtain ⟨t,ht,cut⟩ := hit
    have jump := jump_structure pair he (by omega) eq ht cut
    have no : ¬∃ k : ℕ, n=2^k := by
      rintro ⟨k,hk⟩
      obtain ⟨i,hi⟩ := ne
      have dv := Nat.dvd_of_mem_primeFactors (n:=n) hi
      rw [hk] at dv
      have := Nat.le_of_dvd (by decide : 0 < 2) ((pr i hi).dvd_of_dvd_pow dv)
      have := hp i hi
      omega
    refine h₄ s e nine facts core small ?_ jump ?_ eq
    · rw [z]
      exact general_bound ho.pos no ha
    intro eq9
    have tall := tall_nine pair he eq9 eq jump
    exact ⟨nine_binary_high two tall,tall⟩
  have ok (t : ℕ) (ht : ∃ i ∈ s, t ≤ i^(e i)) : ¬ saturated s e t := fun h => hit ⟨t,ht,h⟩
  obtain ⟨b,sub,hb,low⟩ := small
  have normal := normal_bound pair he hs eq sub hb low ok
  exact h₃ s e nine facts core b sub hb low normal
    (fun h => nine_binary_low (e:=e) (b:=b) h normal) eq

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2
