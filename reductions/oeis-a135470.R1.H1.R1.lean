import OMAReductions.R_oeis_a135470_R1
import Mathlib

namespace GuyTwoPrimes
open OMA.S_oeis_a135470 ArithmeticFunction
open OMA.R_oeis_a135470_R1 (abundance)

private theorem geom_bound {p d : ℕ} (hd : 2 ≤ d) (hp : d ≤ p) (r : ℕ) :
    (d-1)*(∑ i ∈ Finset.range (r+1), p^i) < d*p^r := by
  induction r with
  | zero => simp; omega
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    have step : d*p^r ≤ p^(r+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hp
    have de : d-1+1=d := by omega
    nlinarith only [ih,step,congrArg (fun x => x*p^(r+1)) de]

private theorem sum_shift (q s : ℕ) :
    q*(∑ i ∈ Finset.range s, q^i)+1 = q^s+(∑ i ∈ Finset.range s, q^i) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, pow_succ']; nlinarith only [ih]

private theorem lower_sum (q t : ℕ) (hq : 1 ≤ q) :
    1+t*q ≤ ∑ i ∈ Finset.range (t+1), q^i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have step : q ≤ q^(t+1) := by simpa using (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 1) hq) (show 1 ≤ t+1 by omega))
    nlinarith only [ih,step]

private theorem three_growth (r : ℕ) (hr : 2 ≤ r) : 6*(r+1)+3 ≤ 3*3^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ]; nlinarith only [ih]

private theorem gap (r s q g : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) (hq : 1 ≤ q)
    (hg : 1+(s-1)*q ≤ g)
    (eq : (3*3^r)*g = q*g+(r+1)*(s+1)+1) : False := by
  have lt : q < 3*3^r := by
    by_contra! h
    have := Nat.mul_le_mul_right g h
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ 3*3^r by omega)
  have product : (1+d)*g=(r+1)*(s+1)+1 := by rw [hd] at eq; nlinarith only [eq]
  have grow := three_growth r hr
  rw [hd] at grow
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hs
  have hs' : s-1=t+1 := by omega
  rw [hs'] at hg
  have first := Nat.mul_le_mul_left (2*(1+d)) hg
  have second : q+1+d ≤ 2*(1+d)*q := by nlinarith [Nat.mul_le_mul_left d hq]
  have third := Nat.mul_le_mul_left (t+1) (grow.trans second)
  rw [ht] at product
  nlinarith only [first,third,product,Nat.zero_le (r*t),Nat.zero_le t,Nat.zero_le d]

private theorem quotient_three {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) (odd : Odd p) (oq : Odd q)
    (h : IsTerm (p^r*q^s)) :
    2*(sigma 1 (p^r)*sigma 1 (q^s))=3*(p^r*q^s)+(r+1)*(s+1) ∧ p=3 := by
  have cop := ((Nat.coprime_primes hp hq).mpr (ne_of_lt lt)).pow_left r |>.pow_right s
  have tau (v i : ℕ) (prime : v.Prime) : (v^i).divisors.card=i+1 := by
    rw [← sigma_zero_apply]; exact sigma_zero_apply_prime_pow prime
  have p3 : 3 ≤ p := by have := hp.two_le; obtain ⟨_,hh⟩ := odd; omega
  have q5 : 5 ≤ q := by obtain ⟨_,hh⟩ := oq; omega
  have est {v d : ℕ} (prime : v.Prime) (hd : 2 ≤ d) (hv : d ≤ v) (i : ℕ) :
      (d-1)*sigma 1 (v^i) < d*v^i := by
    rw [sigma_one_apply_prime_pow prime]; exact geom_bound hd hv i
  have bd := Nat.mul_lt_mul_of_lt_of_le (est hp (by decide : 2 ≤ 3) p3 r)
    (Nat.le_of_lt (est hq (by decide : 2 ≤ 5) q5 s)) (by positivity)
  have lower := abundance h
  obtain ⟨_,_,k,hk⟩ := h
  rw [isMultiplicative_sigma.map_mul_of_coprime cop, cop.card_divisors_mul,tau p r hp,tau q s hq] at lower hk
  have exactsum : 2*(sigma 1 (p^r)*sigma 1 (q^s))=(p^r*q^s)*k+(r+1)*(s+1) := by omega
  have pos : 0 < p^r*q^s := by positivity
  have k3 : k=3 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with small|large
    · have := Nat.mul_le_mul_left (p^r*q^s) (show k ≤ 2 by omega)
      nlinarith only [this,exactsum,lower,pos]
    · have := Nat.mul_le_mul_left (p^r*q^s) (show 4 ≤ k by omega)
      norm_num at bd
      nlinarith only [this,exactsum,bd,pos]
  rw [k3] at exactsum
  refine ⟨by nlinarith only [exactsum],?_⟩
  by_contra hpne
  have p5 : 5 ≤ p := by obtain ⟨_,hh⟩ := odd; omega
  have q7 : 7 ≤ q := by obtain ⟨_,hh⟩ := oq; omega
  have stronger := Nat.mul_lt_mul_of_lt_of_le (est hp (by decide : 2 ≤ 5) p5 r)
    (Nat.le_of_lt (est hq (by decide : 2 ≤ 7) q7 s)) (by positivity)
  norm_num at stronger
  nlinarith only [stronger,lower,pos]


theorem no_two {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) (op : Odd p) (oq : Odd q) (rp : 0 < r) (sp : 0 < s) :
    ¬ IsTerm (p^r*q^s) := by
  intro h
  obtain ⟨eq,rfl⟩ := quotient_three hp hq lt op oq h
  have onum : Odd (3^r*q^s) := op.pow.mul oq.pow
  obtain ⟨v,hv⟩ := onum
  have hr : 2 ≤ r := by
    by_contra! low
    have one : r=1 := by omega
    have he : (r+1)*(s+1)=2*(s+1) := by rw [one]
    rw [hv,he] at eq
    omega
  have hs : 2 ≤ s := by
    by_contra! low
    have one : s=1 := by omega
    have he : (r+1)*(s+1)=2*(r+1) := by rw [one]; ring
    rw [hv,he] at eq
    omega
  let g := ∑ i ∈ Finset.range s, q^i
  have sq : sigma 1 (q^s) = g+q^s := by rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ]
  have th : 2*sigma 1 (3^r)+1=3*3^r := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    have hh := sum_shift 3 (r+1)
    rw [pow_succ'] at hh
    omega
  have ident : 3*3^r*g=q*g+(r+1)*(s+1)+1 := by
    rw [sq] at eq
    have hqg := sum_shift q s
    change q*g+1=q^s+g at hqg
    rw [← th]
    have mul := congrArg (fun z => z*q^s) th
    nlinarith only [eq,mul,hqg]
  have hg := lower_sum q (s-1) hq.one_lt.le
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hg
  exact gap r s q g hr hs hq.one_lt.le hg ident

theorem three_factors {n : ℕ} (h : IsTerm n) (od : Odd n)
    (np : ∀ p k : ℕ, p.Prime → 3 ≤ p → n≠p^k) : 3 ≤ n.primeFactors.card := by
  have hn := h.1
  have decomp := Nat.prod_primeFactors_pow_factorization (by omega : n≠0)
  have info (p : ℕ) (hp : p∈n.primeFactors) :
      p.Prime ∧ Odd p ∧ 0 < n.factorization p := by
    obtain ⟨prime,dv,nz⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨prime,od.of_dvd_nat dv,prime.factorization_pos_of_dvd nz dv⟩
  by_contra! small
  interval_cases hcard : n.primeFactors.card
  · rw [Finset.card_eq_zero.mp hcard] at decomp; simp at decomp; omega
  · obtain ⟨p,hs⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨pp,⟨z,hz⟩,_⟩ := info p (by simp [hs])
    have p3 : 3 ≤ p := by have := pp.two_le; omega
    apply np p _ pp p3
    simpa [hs] using decomp
  · obtain ⟨p,q,pq,hs⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨pp,op,ep⟩ := info p (by simp [hs])
    obtain ⟨qq,oq,eq⟩ := info q (by simp [hs])
    rw [hs] at decomp
    simp [pq] at decomp
    rw [decomp] at h
    rcases lt_or_gt_of_ne pq with lt|gt
    · exact no_two pp qq lt op oq ep eq h
    · rw [Nat.mul_comm] at h
      exact no_two qq pp gt oq op eq ep h

end GuyTwoPrimes

namespace OMA.R_oeis_a135470_R1_H1_R1
open OMA.S_oeis_a135470

/-- Odd squares with at least three distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, Odd n → IsSquare n → 3 ≤ n.primeFactors.card → ¬ IsTerm n

/-- Odd nonsquares with at least three distinct prime factors. -/
def H2 : Prop := ∀ n : ℕ, Odd n → ¬ IsSquare n → 3 ≤ n.primeFactors.card → ¬ IsTerm n

theorem main : H1 → H2 → OMA.R_oeis_a135470_R1.H1 := by
  intro sq nonsq n big comp odd np _ dv
  have term : IsTerm n := ⟨big,comp,dv⟩
  have count := GuyTwoPrimes.three_factors term odd np
  by_cases hs : IsSquare n
  · exact sq n odd hs count term
  · exact nonsq n odd hs count term

end OMA.R_oeis_a135470_R1_H1_R1
