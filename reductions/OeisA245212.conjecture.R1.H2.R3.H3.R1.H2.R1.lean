import OMAReductions.R_OeisA245212_conjecture_R1_H2_R3_H3_R1

-- Reduction OeisA245212.conjecture.R1.H2.R3.H3.R1.H2.R1 of step OeisA245212.conjecture.R1.H2.R3.H3.R1.H2
-- Credit: @a458312

/-
Bounded integer reduction for a dyadic factor and three odd prime powers.

H1 asks for uniform size and valuation restrictions on the ordered support,
independent of the original cutoff. H2, H3 and H4 are finite arithmetic
questions with six inputs k,b,j,p,i,f. The largest prime q is computed,
not searched. V is the leading coefficient left after the top digit
is removed. The other division recovers f from q; the apparent 0/0
case is impossible by primality and the strict prefix ratio. The last
equality to exclude is exactly the remainder after this second division
times q^f. Both of the smaller odd prime powers and the dyadic factor
also impose divisibility tests.

The divisor identity and carries are shared with the companion work
in #402298 and #404558. This file proves the implication only.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H2_R3_H3_R1_H2_R1

namespace RowCuts

open Finset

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

lemma three_count {k m : ℕ} (hk : 0 < k) (hm : Odd m) (three : m.primeFactors.card=3) :
    0 < 2^k*m ∧ 2 ∣ 2^k*m ∧ (2^k*m).primeFactors.card=4 := by
  have two : 2 ∉ m.primeFactors := fun h =>
    (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
  refine ⟨mul_pos (Nat.two_pow_pos _) hm.pos,dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _,?_⟩
  rw [Nat.primeFactors_mul (by positivity) hm.pos.ne',
    Nat.primeFactors_prime_pow hk.ne' Nat.prime_two,singleton_union,card_insert_of_notMem two,three]

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma tau_product {n : ℕ} (hn : n ≠ 0) :
    σ 0 n = ∏ p ∈ n.primeFactors, (n.factorization p+1) := by
  simp [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]

lemma sigma_product {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ p ∈ n.primeFactors, (∑ t ∈ range (n.factorization p+1), p^t) := by
  simp only [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
    mul_one]

-- For the proper-divisor split see also a_eq_sigma_iff in the odd branch.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb74912043ce2329f3881289b7e88fd0ea7bb917/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.lean

lemma moment_product {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, d * σ 0 d) =
      ∏ p ∈ n.primeFactors, (∑ t ∈ range (n.factorization p+1), p^t*(t+1)) := by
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

lemma identity {n : ℕ} (hn : n ≠ 0) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    (∏ p ∈ n.primeFactors, (∑ t ∈ range (n.factorization p+1), p^t*(t+1))) +
      (∏ p ∈ n.primeFactors, (∑ t ∈ range (n.factorization p+1), p^t)) =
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
    (∏ p ∈ n.primeFactors, (((n.factorization p)+1)*p^(n.factorization p))) = n*σ 0 n := by
  have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  simp only [prod_mul_distrib,hn',← tau_product hn,mul_comm]

lemma telescoping {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (p-1)*(∑ t ∈ range (e+1), p^t) + 1 = p*p^e ∧
    (p-1)*(∑ t ∈ range (e+1), p^t*(t+1)) + (∑ t ∈ range (e+1), p^t) = p*((e+1)*p^e) := by
  obtain ⟨q,hq⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
  subst p
  simp only [Nat.add_sub_cancel]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,sum_range_succ (fun i => (q+1)^i*(i+1)),pow_succ]
    constructor
    · linarith only [ih.1]
    · linarith only [ih.2]

lemma coarse {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) :
    ((e+1)*p^e) < (∑ t ∈ range (e+1), p^t*(t+1)) ∧ p^e < (∑ t ∈ range (e+1), p^t) ∧ (∑ t ∈ range (e+1), p^t) ≤ ((e+1)*p^e) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have qa : 0 < (∑ t ∈ range (j+1), p^t*(t+1)) := by
    rw [sum_range_succ]
    positivity
  have qb : 0 < (∑ t ∈ range (j+1), p^t) := by
    rw [sum_range_succ]
    positivity
  have qb' : (∑ t ∈ range (j+1+1), p^t) ≤ (((j+1)+1)*p^(j+1)) := by
    obtain ⟨b,_⟩ := telescoping hp (j+1)
    have h := Nat.mul_le_mul_right (p^(j+1)) (show p ≤ (p-1)*(j+1+1) by
      have := Nat.mul_le_mul_left (p-1) (show 2 ≤ j+1+1 by omega)
      omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    linarith only [h,b]
  refine ⟨?_,?_,qb'⟩
  · rw [sum_range_succ,mul_comm _ (j+1+1)]
    exact Nat.lt_add_of_pos_left qa
  · rw [sum_range_succ]
    exact Nat.lt_add_of_pos_left qb

lemma dyad {k : ℕ} (hk : 0 < k) :
    (∑ t ∈ range (k+1), 2^t*(t+1)) + (∑ t ∈ range (k+1), 2^t) = 2*((k+1)*2^k) ∧
    (∑ t ∈ range (k+1), 2^t)+1 = 2^(k+1) ∧ k+1 ≤ (∑ t ∈ range (k+1), 2^t) := by
  obtain ⟨a,b⟩ := telescoping (p:=2) (by decide) k
  rw [pow_succ']
  have c := (coarse (p:=2) (by decide) hk).2.1
  have d : k < 2^k := Nat.lt_two_pow_self
  simp only [show (2:ℕ)-1=1 by decide,one_mul] at a b
  omega

lemma shorten_moment (q l : ℕ) :
    q*(∑ t ∈ range l, q^t*(t+1)) < (∑ t ∈ range (l+1), q^t*(t+1)) ∧ q*(∑ t ∈ range l, q^t) < (∑ t ∈ range (l+1), q^t) := by
  constructor
  · rw [sum_range_succ',mul_sum]
    refine lt_of_le_of_lt (sum_le_sum ?_) (Nat.lt_add_of_pos_right (by simp))
    intro j _
    rw [pow_succ',← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  · rw [sum_range_succ',mul_sum]
    simp only [pow_succ',pow_zero]
    omega

lemma strip_digit {q l D A B : ℕ} (hq : 0 < q) (ha : 0 < A)
    (ht : D*q^(l+1) = A*(∑ t ∈ range (l+1), q^t*(t+1)) + B*(∑ t ∈ range (l+1), q^t)) :
    ∃ a : ℕ, a < D ∧ D*q=(l+1)*A+B+a ∧ a*q^l=A*(∑ t ∈ range l, q^t*(t+1))+B*(∑ t ∈ range l, q^t) := by
  have large := ht
  have m : (∑ t ∈ range (l+1), q^t*(t+1)) = (∑ t ∈ range l, q^t*(t+1)) + q^l*(l+1) := sum_range_succ _ _
  have g : (∑ t ∈ range (l+1), q^t) = (∑ t ∈ range l, q^t) + q^l := sum_range_succ _ _
  rw [m,g,pow_succ'] at ht
  have le : (l+1)*A+B ≤ D*q := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < q^l)
    linarith only [ht,Nat.zero_le (A*(∑ t ∈ range l, q^t*(t+1))),Nat.zero_le (B*(∑ t ∈ range l, q^t))]
  obtain ⟨a,r⟩ := Nat.exists_eq_add_of_le le
  have t : a*q^l=A*(∑ t ∈ range l, q^t*(t+1))+B*(∑ t ∈ range l, q^t) := by
    linarith only [ht,congrArg (fun z : ℕ => z*q^l) r]
  refine ⟨a,?_,r,t⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=q^(l+1))
  rw [large,pow_succ,← mul_assoc a,t]
  obtain ⟨u,v⟩ := shorten_moment q l
  linarith only [Nat.mul_lt_mul_of_pos_left u ha,Nat.mul_le_mul_left B v.le]

lemma leading_place {b j M N D : ℕ} (hj : 0 < j) (hb : 0 < b) (hm : 0 < M)
    (h : D*b^j=M*(∑ t ∈ range j, b^t*(t+1))+N*(∑ t ∈ range j, b^t)) :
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

lemma last_place {X Y Z q f : ℕ} (hx : 0 < X) (h : 2 ≤ q) (e : 0 < f)
    (eq : X*(∑ t ∈ range (f+1), q^t*(t+1))+Y*(∑ t ∈ range (f+1), q^t) = Z*((f+1)*q^f)) :
    X*(f+1)+Y < Z*(f+1) ∧ q=(f*X+Y-1)/(Z*(f+1)-(X*(f+1)+Y))+1 := by
  have mm : (∑ t ∈ range (f+1), q^t*(t+1))=(∑ t ∈ range f, q^t*(t+1))+q^f*(f+1) := sum_range_succ _ _
  have gg : (∑ t ∈ range (f+1), q^t)=(∑ t ∈ range f, q^t)+q^f := sum_range_succ _ _
  rw [mm,gg] at eq
  have strict : X*(f+1)+Y < Z*(f+1) := by
    have mx : 0 < (∑ t ∈ range f, q^t*(t+1)) := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
      rw [sum_range_succ]
      exact (Nat.mul_pos (pow_pos (by omega : 0 < q) d) (Nat.succ_pos d)).trans_le (Nat.le_add_left _ _)
    apply Nat.lt_of_mul_lt_mul_right (a:=q^f)
    linarith only [eq,Nat.mul_pos hx mx,Nat.zero_le (Y*(∑ t ∈ range f, q^t))]
  have he : (Z*(f+1)-(X*(f+1)+Y))*q^f=X*(∑ t ∈ range f, q^t*(t+1))+Y*(∑ t ∈ range f, q^t) := by
    linarith only [eq,congrArg (fun z : ℕ => z*q^f) (Nat.sub_add_cancel strict.le)]
  exact ⟨strict,(leading_place e (by omega) hx he).2⟩

lemma smaller_base {n x e : ℕ} (h : 2 ≤ n) (hx : n ≤ x) (ep : 0 < e) :
    (n-1)*(e+1)*(∑ t ∈ range (e+1), x^t) ≤ n*(∑ t ∈ range (e+1), x^t*(t+1)) := by
  obtain ⟨b,_,_⟩ := coarse (h.trans hx) ep
  have g : (n-1)*(∑ t ∈ range (e+1), x^t) ≤ n*x^e := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x-1 by omega)
    have nn := Nat.sub_add_cancel (show 1 ≤ n by omega)
    have xx := Nat.sub_add_cancel (show 1 ≤ x by omega)
    have k : (n-1)*x ≤ n*(x-1) := by
      linarith only [hx,congrArg (fun z : ℕ => z*x) nn,congrArg (fun z : ℕ => n*z) xx]
    have w := (telescoping (h.trans hx) e).1
    linarith only [Nat.mul_le_mul_right (x^e) k,congrArg (fun z : ℕ => (n-1)*z) w,Nat.zero_le (n-1)]
  linarith only [Nat.mul_le_mul_left n b.le,Nat.mul_le_mul_left (e+1) g]

lemma prefix_ratio {k b j p i : ℕ} (b3 : 3 ≤ b) (bp : b < p)
    (hj : 0 < j) (hi : 0 < i) :
    k*(j+1)*(i+1)*((2^(k+1)-1)*(∑ t ∈ range (j+1), b^t)*(∑ t ∈ range (i+1), p^t)) <
      2*((k*2^(k+1)+1)*(∑ t ∈ range (j+1), b^t*(t+1))*(∑ t ∈ range (i+1), p^t*(t+1))) := by
  have u := smaller_base (e:=j) (by decide : 2 ≤ 3) b3 hj
  have v := smaller_base (e:=i) (by decide : 2 ≤ 4) (by omega : 4 ≤ p) hi
  norm_num only [Nat.reduceSub] at u v
  have x := (coarse (by omega : 2 ≤ b) hj).1
  have y := (coarse (by omega : 2 ≤ p) hi).1
  have h : 0 < (∑ t ∈ range (j+1), b^t*(t+1))*(∑ t ∈ range (i+1), p^t*(t+1)) := Nat.mul_pos
    ((Nat.zero_le _).trans_lt x) ((Nat.zero_le _).trans_lt y)
  have g : k*(2^(k+1)-1) < k*2^(k+1)+1 :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_left k (Nat.sub_le _ _))
  linarith only [Nat.mul_le_mul_left (k*(2^(k+1)-1)) (Nat.mul_le_mul u v),
    Nat.mul_lt_mul_of_pos_right g h]

lemma avoids_scale {k j i b p q : ℕ} (hk : 0 < k) (hj : 0 < j) (hi : 0 < i)
    (pb : b.Prime) (pp : p.Prime) (pq : q.Prime) (q3 : 3 ≤ q)
    (bq : b ≠ q) (ne : p ≠ q) (large : k*(j+1)*(i+1) < 2*(q-1)) :
    ¬ q ∣ (k+1)*2^(k+1)*((j+1)*b^j)*((i+1)*p^i) := by
  have a : k+1 < q := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left k (show 2 ≤ j+1 by omega)) (show 2 ≤ i+1 by omega)
    omega
  have d : j+1 < q := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_right (j+1) hk) (show 2 ≤ i+1 by omega)
    omega
  have z : i+1 < q := by
    have := Nat.mul_le_mul_right (i+1) (Nat.mul_le_mul hk (show 2 ≤ j+1 by omega))
    omega
  intro dv
  have avoid {x : ℕ} (pr : x.Prime) (n : x ≠ q) (e : ℕ) : ¬ q ∣ x^e :=
    fun h => n ((Nat.prime_dvd_prime_iff_eq pq pr).mp (pq.dvd_of_dvd_pow h)).symm
  simp only [pq.dvd_mul] at dv
  rcases dv with ((u|u)|(u|u))|(u|u)
  · exact a.not_ge (Nat.le_of_dvd (by omega) u)
  · exact avoid Nat.prime_two (by omega) _ u
  · exact d.not_ge (Nat.le_of_dvd (by omega) u)
  · exact avoid pb bq _ u
  · exact z.not_ge (Nat.le_of_dvd (by omega) u)
  exact avoid pp ne _ u

lemma prefix_separated {k b j p i q : ℕ} (hk : 0 < k) (hj : 0 < j) (hi : 0 < i)
    (pb : b.Prime) (pp : p.Prime) (pq : q.Prime)
    (b3 : 3 ≤ b) (bp : b < p) (q3 : 3 ≤ q) (bq : b ≠ q) (ne : p ≠ q) :
    let A := (k*2^(k+1)+1)*(∑ t ∈ range (j+1), b^t*(t+1))*(∑ t ∈ range (i+1), p^t*(t+1))
    let B := (2^(k+1)-1)*(∑ t ∈ range (j+1), b^t)*(∑ t ∈ range (i+1), p^t)
    let C := (k+1)*2^(k+1)*((j+1)*b^j)*((i+1)*p^i)
    ¬ (Nat.dist (A*q) (C*(q-1))=0 ∧ Nat.dist A (B*(q-1))=0) := by
  intro A B C bad
  have one : A*q=C*(q-1) := by
    have := bad.1
    unfold Nat.dist at this
    omega
  have two : A=B*(q-1) := by
    have := bad.2
    unfold Nat.dist at this
    omega
  have big : k*(j+1)*(i+1) < 2*(q-1) := by
    have r : k*(j+1)*(i+1)*B < 2*A := prefix_ratio b3 bp hj hi
    apply Nat.lt_of_mul_lt_mul_right (a:=B)
    rw [two] at r
    linarith only [r]
  have div : q ∣ C*(q-1) := one ▸ dvd_mul_left q A
  exact avoids_scale hk hj hi pb pp pq q3 bq ne big
    ((pq.dvd_mul.mp div).resolve_right (fun h => (show q-1 < q by omega).not_ge
      (Nat.le_of_dvd (by omega) h)))

lemma exponent_exact {x e X Y Z : ℕ} (h : 3 ≤ x)
    (nz : ¬ (Nat.dist (X*x) (Z*(x-1))=0 ∧ Nat.dist X (Y*(x-1))=0))
    (eq : X*(∑ t ∈ range (e+1), x^t*(t+1))+Y*(∑ t ∈ range (e+1), x^t)=Z*((e+1)*x^e)) :
    let D := Nat.dist (X*x) (Z*(x-1))
    let N := Nat.dist X (Y*(x-1))
    0 < D ∧ 0 < N ∧ N*x/(D*(x-1))=e+1 ∧
      (N*x-D*(x-1)*(e+1))*x^e=N := by
  intro D N
  obtain ⟨g,m⟩ := telescoping (by omega : 2 ≤ x) e
  have sm : e+1 ≤ (∑ t ∈ range (e+1), x^t) := by
    have d : (∑ _n ∈ range (e+1), (1:ℕ)) ≤ ∑ n ∈ range (e+1), x^n :=
      sum_le_sum fun i _ => Nat.one_le_pow _ _ (by omega)
    simpa using d
  have gp : 0 < (∑ t ∈ range (e+1), x^t) := by omega
  have wp := pow_pos (show 0 < x by omega) e
  have z : D*((e+1)*x^e)=N*(∑ t ∈ range (e+1), x^t) := by
    unfold D N
    rw [← Nat.dist_mul_right,← Nat.dist_mul_right]
    apply Nat.dist_eq_intro
    linarith only [congrArg (fun v : ℕ => v*(x-1)) eq,congrArg (fun v : ℕ => X*v) m]
  rcases Nat.eq_zero_or_pos D with dz|dp
  · rw [dz,zero_mul] at z
    exact False.elim (nz ⟨dz,(mul_eq_zero.mp z.symm).resolve_right gp.ne'⟩)
  have bd : N ≤ D*x^e := by
    apply Nat.le_of_mul_le_mul_right _ gp
    rw [← z]
    linarith only [Nat.mul_le_mul_left (D*x^e) sm]
  let S := D*(x-1)
  have sp : 0 < S := by unfold S;exact Nat.mul_pos dp (by omega)
  have small : N < S*x^e := bd.trans_lt
    (Nat.mul_lt_mul_of_pos_right (show D < S from lt_mul_of_one_lt_right dp (by omega)) wp)
  have idn : N*x*x^e=S*(e+1)*x^e+N := by
    unfold S
    linarith only [congrArg (fun v : ℕ => v*(x-1)) z,congrArg (fun v : ℕ => N*v) g]
  have np : 0 < N := by
    have hh := Nat.mul_pos dp (Nat.mul_pos (Nat.succ_pos e) wp)
    rw [show D*((e+1)*x^e)=N*(∑ t ∈ range (e+1), x^t) from z] at hh
    exact (Nat.pos_of_ne_zero (fun hn => by rw [hn,zero_mul] at hh;omega))
  have full : (N*x-D*(x-1)*(e+1))*x^e=N := by
    rw [Nat.sub_mul,idn,Nat.add_sub_cancel_left]
  refine ⟨dp,np,Nat.le_antisymm ?_ ?_,full⟩
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul sp).mpr
    apply Nat.lt_of_mul_lt_mul_right (a:=x^e)
    linarith only [idn,small]
  apply (Nat.le_div_iff_mul_le sp).mpr
  apply Nat.le_of_mul_le_mul_right _ wp
  linarith only [idn,Nat.zero_le N]

lemma residual_sign {x e A B C : ℕ} (h : 2 ≤ x) (ep : 0 < e)
    (eq : A*(∑ t ∈ range (e+1), x^t*(t+1))+B*(∑ t ∈ range (e+1), x^t)=C*((e+1)*x^e)) :
    (A*x<C*(x-1) ↔ A<B*(x-1)) ∧ x ∣ A+B := by
  obtain ⟨_,m⟩ := telescoping h e
  have v : 0 < (e+1)*x^e := Nat.mul_pos (Nat.succ_pos e) (pow_pos (by omega) _)
  have g : 0 < (∑ t ∈ range (e+1), x^t) := (pow_pos (by omega : 0 < x) _).trans (coarse h ep).2.1
  have gap : A*x*((e+1)*x^e)+B*(x-1)*(∑ t ∈ range (e+1), x^t) =
      C*(x-1)*((e+1)*x^e)+A*(∑ t ∈ range (e+1), x^t) := by
    linarith only [congrArg (fun z : ℕ => z*(x-1)) eq,congrArg (fun z : ℕ => A*z) m]
  constructor
  · rw [← Nat.mul_lt_mul_right v]
    conv_rhs => rw [← Nat.mul_lt_mul_right g]
    omega
  have cut : x ∣ C*((e+1)*x^e) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ ep.ne') _) _
  rw [← eq, sum_range_succ',sum_range_succ'] at cut
  simp only [pow_zero,mul_one,zero_add] at cut
  have dl : x ∣ A*(∑ t ∈ range e, x^(t+1)*(t+1+1)) := by
    apply dvd_mul_of_dvd_right
    apply dvd_sum
    intro t _
    exact dvd_mul_of_dvd_left (dvd_pow_self x (Nat.succ_ne_zero t)) _
  have dr : x ∣ B*(∑ t ∈ range e, x^(t+1)) := by
    apply dvd_mul_of_dvd_right
    apply dvd_sum
    intro t _
    exact dvd_pow_self x (Nat.succ_ne_zero t)
  rw [mul_add A _ 1,mul_add B _ 1,mul_one,mul_one,add_add_add_comm] at cut
  exact (Nat.dvd_add_iff_right (dvd_add dl dr)).mpr cut

lemma multiple_drop {M u v z : ℕ} (h : u+v*M=z*M) : M ∣ u :=
  (Nat.dvd_add_left (dvd_mul_left M v)).mp (by rw [h];exact dvd_mul_left M z : M ∣ u+v*M)

lemma scale_pos {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 0 < ((e+1)*p^e) := by
  positivity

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

lemma high_bit {k b j p i q f : ℕ} (hk : 0 < k)
    (hj : 0 < j) (hi : 0 < i) (hf : 0 < f)
    (hb : b.Prime) (hp : p.Prime) (hq : q.Prime)
    (eq : (k*2^(k+1)+1)*(∑ t ∈ range (j+1), b^t*(t+1))*(∑ t ∈ range (i+1), p^t*(t+1))*(∑ t ∈ range (f+1), q^t*(t+1))+
      (2^(k+1)-1)*(∑ t ∈ range (j+1), b^t)*(∑ t ∈ range (i+1), p^t)*(∑ t ∈ range (f+1), q^t) =
      (k+1)*2^(k+1)*((j+1)*b^j)*((i+1)*p^i)*((f+1)*q^f)) :
    2^k < (j+1)*(i+1)*(f+1)*b^j*p^i*q^f ∧
    2^(k+1) ∣ (∑ t ∈ range (j+1), b^t*(t+1))*(∑ t ∈ range (i+1), p^t*(t+1))*(∑ t ∈ range (f+1), q^t*(t+1))-
      (∑ t ∈ range (j+1), b^t)*(∑ t ∈ range (i+1), p^t)*(∑ t ∈ range (f+1), q^t) := by
  let U := (∑ t ∈ range (j+1), b^t*(t+1))*(∑ t ∈ range (i+1), p^t*(t+1))*(∑ t ∈ range (f+1), q^t*(t+1))
  let V := (∑ t ∈ range (j+1), b^t)*(∑ t ∈ range (i+1), p^t)*(∑ t ∈ range (f+1), q^t)
  let R := ((j+1)*b^j)*((i+1)*p^i)*((f+1)*q^f)
  have bp := scale_pos hb.two_le j
  have pp := scale_pos hp.two_le i
  have qp := scale_pos hq.two_le f
  have mb := coarse hb.two_le hj
  have mp := coarse hp.two_le hi
  have mq := coarse hq.two_le hf
  have x : V ≤ R := Nat.mul_le_mul (Nat.mul_le_mul mb.2.2 mp.2.2) mq.2.2
  have y : R < U := Nat.mul_lt_mul_of_pos_right
    ((Nat.mul_lt_mul_of_pos_right mb.1 pp).trans_le
      (Nat.mul_le_mul_left _ mp.1.le)) qp |>.trans_le (Nat.mul_le_mul_left _ mq.1.le)
  have e : (k*2^(k+1)+1)*U+(2^(k+1)-1)*V=(k+1)*2^(k+1)*R := by
    unfold U V R
    linarith only [eq]
  obtain ⟨d,z⟩ := dyadic_gap hk (Nat.two_pow_pos _) (x.trans_lt y) e
  refine ⟨?_,d⟩
  rw [pow_succ'] at z
  unfold R at z
  linarith only [z]

lemma product_equation {n b p q : ℕ} (hn : 0 < n)
    (ha : OeisA245212.a n = (σ 1 n : ℤ)) (hk : 0 < n.factorization 2)
    (sel : ∀ z : ℕ → ℕ, (∏ x ∈ n.primeFactors, z x) = z 2*z b*z p*z q) :
    let k := n.factorization 2
    let j := n.factorization b
    let i := n.factorization p
    let f := n.factorization q
    (k*2^(k+1)+1)*(∑ t ∈ range (j+1), b^t*(t+1))*(∑ t ∈ range (i+1), p^t*(t+1))*(∑ t ∈ range (f+1), q^t*(t+1))+
      (2^(k+1)-1)*(∑ t ∈ range (j+1), b^t)*(∑ t ∈ range (i+1), p^t)*(∑ t ∈ range (f+1), q^t) =
      (k+1)*2^(k+1)*((j+1)*b^j)*((i+1)*p^i)*((f+1)*q^f) := by
  intro k j i f
  have h := identity hn.ne' ha
  rw [← tau_product hn.ne', mul_assoc, ← product_scale hn.ne',sel,sel,sel] at h
  have d := dyad hk
  have z : (∑ t ∈ range (k+1), 2^t*(t+1))=k*2^(k+1)+1 := by
    have c := d.2.1
    have m := d.1
    change (∑ t ∈ range (k+1), 2^t)+1=2^(k+1) at c
    change (∑ t ∈ range (k+1), 2^t*(t+1))+(∑ t ∈ range (k+1), 2^t)=2*((k+1)*2^k) at m
    rw [pow_succ'] at c ⊢
    linarith only [c,m]
  have r : 2*((k+1)*2^k)=(k+1)*2^(k+1) := by rw [pow_succ'];ring
  have gg : (∑ t ∈ range (k+1), 2^t) = 2^(k+1)-1 :=
    (Nat.eq_sub_of_add_eq d.2.1)
  rw [← z, ← gg, ← r]
  change (∑ t ∈ range (k+1), 2^t*(t+1))*(∑ t ∈ range (j+1), b^t*(t+1))*(∑ t ∈ range (i+1), p^t*(t+1))*(∑ t ∈ range (f+1), q^t*(t+1))+
    (∑ t ∈ range (k+1), 2^t)*(∑ t ∈ range (j+1), b^t)*(∑ t ∈ range (i+1), p^t)*(∑ t ∈ range (f+1), q^t) =
    2*(((k+1)*2^k)*((j+1)*b^j)*((i+1)*p^i)*((f+1)*q^f)) at h
  rw [h]
  ring

lemma odd_divisor_test {k b j p i q f : ℕ} (hk : 0 < k)
    (hj : 0 < j) (hi : 0 < i)
    (pb : b.Prime) (pp : p.Prime) (pq : q.Prime)
    (b3 : 3 ≤ b) (bp : b < p) (q3 : 3 ≤ q) (bq : b ≠ q) (ne : p ≠ q)
    (eq : (k*2^(k+1)+1)*(∑ t ∈ range (j+1), b^t*(t+1))*(∑ t ∈ range (i+1), p^t*(t+1))*(∑ t ∈ range (f+1), q^t*(t+1))+
      (2^(k+1)-1)*(∑ t ∈ range (j+1), b^t)*(∑ t ∈ range (i+1), p^t)*(∑ t ∈ range (f+1), q^t) =
      (k+1)*2^(k+1)*((j+1)*b^j)*((i+1)*p^i)*((f+1)*q^f)) :
    q^f ∣ Nat.dist ((k*2^(k+1)+1)*(∑ t ∈ range (j+1), b^t*(t+1))*(∑ t ∈ range (i+1), p^t*(t+1)))
      ((2^(k+1)-1)*(∑ t ∈ range (j+1), b^t)*(∑ t ∈ range (i+1), p^t)*(q-1)) := by
  have u := prefix_separated hk hj hi pb pp pq b3 bp q3 bq ne
  exact dvd_of_mul_left_eq _ (exponent_exact q3 u eq).2.2.2

end RowCuts

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Uniform bounds for the even argument and its ordered prime support. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 2 ∣ n → n.primeFactors.card=4 →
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
  3+min L U ≤ E ∧ (L≠U → E=3+min L U) ∧ (L=U → 3+U<E)

/-- The smallest odd prime is at most the dyadic exponent. -/
def H2 : Prop := ∀ k b j p i f : ℕ,
  0 < k → k < 2058 → k < 2*b → 3 ≤ b → b < p → b.Prime → p.Prime →
  b ≤ max 1024 (3*k) → b ≤ k → (k+1-b)*j ≤ b+1 → p < (if k < 50 then 2^35 else 8*(k+1)*b^3) →
  0 < j → j < 4096 → 0 < i → i < 4096 → 0 < f → f < 4096 →
  min j (min i f) ≤ 30 → 3 ≤ j+i → 3 ≤ j+f → 3 ≤ i+f →
  let D := 2^(k+1)
  let X := k*D+1
  let Y := D-1
  let M (x e : ℕ) := ∑ t ∈ range (e+1), x^t*(t+1)
  let G (x e : ℕ) := ∑ t ∈ range (e+1), x^t
  let A := X*M b j*M p i
  let B := Y*G b j*G p i
  let C := (k+1)*D*((j+1)*b^j)*((i+1)*p^i)
  let V := C*(f+1)-(A*(f+1)+B)
  let q := (f*A+B-1)/V+1
  let R := Nat.dist A (B*(q-1))
  let T := Nat.dist (A*q) (C*(q-1))
  0 < V → p < q → q.Prime → q ∣ A+B → 2^k*b^j*p^i*q^f < 2^4096 →
  0 < T → 0 < R → (A*q<C*(q-1) ↔ A<B*(q-1)) →
  R*q/(T*(q-1))=f+1 →
  b^j ∣ Nat.dist (X*M p i*M q f) (Y*G p i*G q f*(b-1)) →
  p^i ∣ Nat.dist (X*M b j*M q f) (Y*G b j*G q f*(p-1)) →
  2^k < (j+1)*(i+1)*(f+1)*b^j*p^i*q^f →
  D ∣ M b j*M p i*M q f-G b j*G p i*G q f →
  (let extra (x e : ℕ) := if Odd e then padicValNat 2 (x+1)-1 else 0
  let U := extra b j+extra p i+extra q f
  let E := padicValNat 2 (j+2)+padicValNat 2 (i+2)+padicValNat 2 (f+2)
  let L := k+1+padicValNat 2 (k+1)
  3+min L U ≤ E ∧ (L≠U → E=3+min L U) ∧ (L=U → 3+U<E)) →
  (R*q-T*(q-1)*(f+1))*q^f ≠ R

/-- The boundary b=k+1, with a bound linear in j+1. -/
def H3 : Prop := ∀ k b j p i f : ℕ,
  0 < k → k < 2058 → k < 2*b → 3 ≤ b → b < p → b.Prime → p.Prime →
  b ≤ max 1024 (3*k) → b=k+1 → p < (if k < 10 then 2^30 else 120*(k+1)*(j+1)) →
  0 < j → j < 4096 → 0 < i → i < 4096 → 0 < f → f < 4096 →
  min j (min i f) ≤ 30 → 3 ≤ j+i → 3 ≤ j+f → 3 ≤ i+f →
  let D := 2^(k+1)
  let X := k*D+1
  let Y := D-1
  let M (x e : ℕ) := ∑ t ∈ range (e+1), x^t*(t+1)
  let G (x e : ℕ) := ∑ t ∈ range (e+1), x^t
  let A := X*M b j*M p i
  let B := Y*G b j*G p i
  let C := (k+1)*D*((j+1)*b^j)*((i+1)*p^i)
  let V := C*(f+1)-(A*(f+1)+B)
  let q := (f*A+B-1)/V+1
  let R := Nat.dist A (B*(q-1))
  let T := Nat.dist (A*q) (C*(q-1))
  0 < V → p < q → q.Prime → q ∣ A+B → 2^k*b^j*p^i*q^f < 2^4096 →
  0 < T → 0 < R → (A*q<C*(q-1) ↔ A<B*(q-1)) →
  R*q/(T*(q-1))=f+1 →
  b^j ∣ Nat.dist (X*M p i*M q f) (Y*G p i*G q f*(b-1)) →
  p^i ∣ Nat.dist (X*M b j*M q f) (Y*G b j*G q f*(p-1)) →
  2^k < (j+1)*(i+1)*(f+1)*b^j*p^i*q^f →
  D ∣ M b j*M p i*M q f-G b j*G p i*G q f →
  (let extra (x e : ℕ) := if Odd e then padicValNat 2 (x+1)-1 else 0
  let U := extra b j+extra p i+extra q f
  let E := padicValNat 2 (j+2)+padicValNat 2 (i+2)+padicValNat 2 (f+2)
  let L := k+1+padicValNat 2 (k+1)
  3+min L U ≤ E ∧ (L≠U → E=3+min L U) ∧ (L=U → 3+U<E)) →
  (R*q-T*(q-1)*(f+1))*q^f ≠ R

/-- The smallest odd prime is at least k+2. -/
def H4 : Prop := ∀ k b j p i f : ℕ,
  0 < k → k < 2058 → k < 2*b → 3 ≤ b → b < p → b.Prime → p.Prime →
  b ≤ max 1024 (3*k) → k+2 ≤ b → p < (if k < 10 then 2^10 else 4*(k+1)^2) →
  0 < j → j < 4096 → 0 < i → i < 4096 → 0 < f → f < 4096 →
  min j (min i f) ≤ 30 → 3 ≤ j+i → 3 ≤ j+f → 3 ≤ i+f →
  let D := 2^(k+1)
  let X := k*D+1
  let Y := D-1
  let M (x e : ℕ) := ∑ t ∈ range (e+1), x^t*(t+1)
  let G (x e : ℕ) := ∑ t ∈ range (e+1), x^t
  let A := X*M b j*M p i
  let B := Y*G b j*G p i
  let C := (k+1)*D*((j+1)*b^j)*((i+1)*p^i)
  let V := C*(f+1)-(A*(f+1)+B)
  let q := (f*A+B-1)/V+1
  let R := Nat.dist A (B*(q-1))
  let T := Nat.dist (A*q) (C*(q-1))
  0 < V → p < q → q.Prime → q ∣ A+B → 2^k*b^j*p^i*q^f < 2^4096 →
  0 < T → 0 < R → (A*q<C*(q-1) ↔ A<B*(q-1)) →
  R*q/(T*(q-1))=f+1 →
  b^j ∣ Nat.dist (X*M p i*M q f) (Y*G p i*G q f*(b-1)) →
  p^i ∣ Nat.dist (X*M b j*M q f) (Y*G b j*G q f*(p-1)) →
  2^k < (j+1)*(i+1)*(f+1)*b^j*p^i*q^f →
  D ∣ M b j*M p i*M q f-G b j*G p i*G q f →
  (let extra (x e : ℕ) := if Odd e then padicValNat 2 (x+1)-1 else 0
  let U := extra b j+extra p i+extra q f
  let E := padicValNat 2 (j+2)+padicValNat 2 (i+2)+padicValNat 2 (f+2)
  let L := k+1+padicValNat 2 (k+1)
  3+min L U ≤ E ∧ (L≠U → E=3+min L U) ∧ (L=U → 3+U<E)) →
  (R*q-T*(q-1)*(f+1))*q^f ≠ R

open RowCuts

set_option maxHeartbeats 3200000 in
lemma finite_exclusion (bounds : H1) (low : H2) (middle : H3) (high : H4)
    {n : ℕ} (hn : 0 < n) (two : 2 ∣ n) (hs : n.primeFactors.card=4)
    (ha : OeisA245212.a n = (σ 1 n : ℤ)) : False := by
  have twoMem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hn.ne'⟩
  have pr (x : ℕ) (u : x ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors u
  have exp (x : ℕ) (u : x ∈ n.primeFactors) : 0 < n.factorization x :=
    (pr x u).factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors u)
  obtain ⟨b,hb,p,hp,q,hq,b3,bp,pq,r⟩ := ordered_four hs twoMem pr
  let k := n.factorization 2
  let j := n.factorization b
  let i := n.factorization p
  let f := n.factorization q
  have hk : 0 < k := exp _ twoMem
  have hj : 0 < j := exp _ hb
  have hi : 0 < i := exp _ hp
  have hf : 0 < f := exp _ hq
  have pb := pr b hb
  have pp := pr p hp
  have qp := pr q hq
  have q3 := b3.trans (bp.trans pq).le
  obtain ⟨nh,kh,kb,bl,jh,ih,fh,sh,ji,jf,ip,jb,h₁,h₂,h₃,par⟩ :=
    bounds n hn two hs ha b hb p hp q hq b3 bp pq r
  have product := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [r] at product
  have small : 2^k*b^j*p^i*q^f < 2^4096 := product.symm.trans_lt nh
  let D := 2^(k+1)
  let X := k*D+1
  let Y := D-1
  let M (x e : ℕ) := ∑ t ∈ range (e+1), x^t*(t+1)
  let G (x e : ℕ) := ∑ t ∈ range (e+1), x^t
  let A := X*M b j*M p i
  let B := Y*G b j*G p i
  let C := (k+1)*D*((j+1)*b^j)*((i+1)*p^i)
  let V := C*(f+1)-(A*(f+1)+B)
  have eq : A*M q f+B*G q f=C*((f+1)*q^f) := product_equation hn ha hk r
  have a0 : 0 < A := Nat.mul_pos
    (Nat.mul_pos (Nat.succ_pos _) ((scale_pos pb.two_le j).trans (coarse pb.two_le hj).1))
    ((scale_pos pp.two_le i).trans (coarse pp.two_le hi).1)
  obtain ⟨g,last⟩ := last_place a0 qp.two_le hf eq
  have v0 : 0 < V := Nat.sub_pos_of_lt g
  have forb := prefix_separated hk hj hi pb pp qp b3 bp q3 (bp.trans pq).ne pq.ne
  obtain ⟨t0,r0,quot,check⟩ := exponent_exact q3 forb eq
  obtain ⟨sign,dvd⟩ := residual_sign qp.two_le hf eq
  obtain ⟨bit,cong⟩ := high_bit hk hj hi hf pb pp qp eq
  have core : X*M b j*M p i*M q f+Y*G b j*G p i*G q f =
      (k+1)*D*((j+1)*b^j)*((i+1)*p^i)*((f+1)*q^f) := eq
  have divb := odd_divisor_test (q:=b) (f:=j) hk hi hf pp qp pb (b3.trans bp.le)
    pq b3 bp.ne' (bp.trans pq).ne' (by
      change X*M p i*M q f*M b j+Y*G p i*G q f*G b j =
        (k+1)*D*((i+1)*p^i)*((f+1)*q^f)*((j+1)*b^j)
      simpa only [mul_assoc,mul_comm,mul_left_comm] using core)
  have divp := odd_divisor_test (q:=p) (f:=i) hk hj hf pb qp pp b3 (bp.trans pq)
    (b3.trans bp.le) bp.ne pq.ne' (by
      change X*M b j*M q f*M p i+Y*G b j*G q f*G p i =
        (k+1)*D*((j+1)*b^j)*((f+1)*q^f)*((i+1)*p^i)
      simpa only [mul_assoc,mul_comm,mul_left_comm] using core)
  have close (x :
      let q := (f*A+B-1)/V+1
      let R := Nat.dist A (B*(q-1))
      let T := Nat.dist (A*q) (C*(q-1))
      0 < V → p < q → q.Prime → q ∣ A+B → 2^k*b^j*p^i*q^f < 2^4096 →
      0 < T → 0 < R → (A*q<C*(q-1) ↔ A<B*(q-1)) →
      R*q/(T*(q-1))=f+1 →
      b^j ∣ Nat.dist (X*M p i*M q f) (Y*G p i*G q f*(b-1)) →
      p^i ∣ Nat.dist (X*M b j*M q f) (Y*G b j*G q f*(p-1)) →
      2^k < (j+1)*(i+1)*(f+1)*b^j*p^i*q^f →
      D ∣ M b j*M p i*M q f-G b j*G p i*G q f →
      (let extra (x e : ℕ) := if Odd e then padicValNat 2 (x+1)-1 else 0
      let U := extra b j+extra p i+extra q f
      let E := padicValNat 2 (j+2)+padicValNat 2 (i+2)+padicValNat 2 (f+2)
      let L := k+1+padicValNat 2 (k+1)
      3+min L U ≤ E ∧ (L≠U → E=3+min L U) ∧ (L=U → 3+U<E)) →
      (R*q-T*(q-1)*(f+1))*q^f ≠ R) : False := by
    dsimp only at x
    rw [← last] at x
    exact x v0 pq qp dvd small t0 r0 sign quot divb divp bit cong par check
  rcases lt_trichotomy b (k+1) with l|m|h
  · have x := low k b j p i f hk kh kb b3 bp pb pp bl (Nat.le_of_lt_succ l) jb
      (h₁ (Nat.le_of_lt_succ l)) hj jh hi ih hf fh sh ji jf ip
    exact close x
  · have x := middle k b j p i f hk kh kb b3 bp pb pp bl m (h₂ m)
      hj jh hi ih hf fh sh ji jf ip
    exact close x
  have x := high k b j p i f hk kh kb b3 bp pb pp bl h (h₃ h) hj jh hi ih hf fh sh ji jf ip
  exact close x

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H2_R3_H3_R1.H2 := by
  intro bounds low middle high
  intro k m hk hm _hm1 three _cut ha
  obtain ⟨hn,two,hs⟩ := three_count hk hm three
  exact finite_exclusion bounds low middle high hn two hs ha

end OMA.R_OeisA245212_conjecture_R1_H2_R3_H3_R1_H2_R1
