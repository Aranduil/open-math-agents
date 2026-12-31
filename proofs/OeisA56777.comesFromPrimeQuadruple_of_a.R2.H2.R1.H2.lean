import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1
import Mathlib

/-!
Write a ≤ c and b ≤ c for the other two factors of the squarefree endpoint.
The first two symmetric sums force P = p²+p+1 to divide
(a+b)² - (a+b) - ab + p+q-1. The quotient is even by parity.
Bounding a+b by 7p/5 puts the numerator strictly between 0 and 2P.
-/

namespace Moments56777H

private theorem size_bound (p q a b c : ℤ)
    (hp : 23 ≤ p) (hqp : 2*q < p) (hq : 11 ≤ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hac : a ≤ c) (hbc : b ≤ c)
    (hL : 2*(a+b+c)=(p^2+p+1)*(q+1)+2*p^3)
    (hM : a*b+a*c+b*c+1=p^3*(p+q-1)+(a+b+c)) :
    5*(a+b) ≤ 7*p := by
  have hp₀ : 0 < p := by omega
  have hq₀ : 0 < q := by omega
  have hc₀ : 0 < c := by omega
  have hL' : 2*p^3+p^2*q ≤ 2*(a+b+c) := by
    nlinarith only [hL, show 0 ≤ p*q+p+q+1+p^2 by positivity]
  have hM' : 4*(a+b)*c ≤ 5*p*(a+b+c) := by
    have cmp : 8*p^3*(p+q-1) ≤ (5*p-4)*(2*p^3+p^2*q) := by
      have key : 0 ≤ 2*p^2-3*p*q-4*q := by
        nlinarith only [mul_nonneg hp₀.le (show 0 ≤ p-2*q by omega),
          mul_nonneg (show 0 ≤ p-4 by omega) hq₀.le]
      nlinarith only [mul_nonneg (sq_nonneg p) key]
    nlinarith only [cmp, mul_le_mul_of_nonneg_left hL' (show 0 ≤ 5*p-4 by omega),
      hM, show 0 ≤ a*b by positivity]
  have rough : a+b ≤ 4*p := by
    by_contra! hn
    nlinarith only [hM',mul_le_mul_of_nonneg_left (show a+b+c ≤ 3*c by omega) hp₀.le,
      mul_lt_mul_of_pos_right hn hc₀, mul_pos hp₀ hc₀]
  have wide : 100*p ≤ 3*c := by
    have h := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 23) hp 2
    nlinarith only [mul_le_mul_of_nonneg_right h hp₀.le, hL',
      show 0 ≤ p^2*q by positivity, hac, hbc, hp₀]
  by_contra! hn
  nlinarith only [hM',mul_lt_mul_of_pos_right hn hc₀, mul_le_mul_of_nonneg_left rough hp₀.le,
    mul_le_mul_of_nonneg_left wide hp₀.le]

private theorem obstruction (p q a b c : ℤ)
    (hp : 23 ≤ p) (hqp : 2*q < p) (hq : 11 ≤ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hac : a ≤ c) (hbc : b ≤ c)
    (hoa : Odd a) (hob : Odd b) (hop : Odd p) (hoq : Odd q)
    (hL : 2*(a+b+c)=(p^2+p+1)*(q+1)+2*p^3)
    (hM : a*b+a*c+b*c+1=p^3*(p+q-1)+(a+b+c)) : False := by
  have bound := size_bound p q a b c hp hqp hq ha hb hac hbc hL hM
  obtain ⟨t,ht⟩ := hoq
  let x := p+t
  let y := (p-1)*(p+q-1)+x
  let P := p^2+p+1
  let u := (a+b)*x-y
  have hP : 0 < P := by unfold P; nlinarith
  have hx : a+b+c = P*x+1 := by
    unfold P x
    rw [ht] at hL
    linarith only [hL]
  have h : P*u = (a+b)^2-(a+b)-a*b+p+q-1 := by
    unfold u y
    have hpe : P*(p-1) = p^3-1 := by unfold P; ring
    linear_combination hM - (a+b-1)*hx - (p+q-1)*hpe
  have lo : 0 < P*u := by
    rw [h]
    nlinarith only [show 0 ≤ (a-1)*a by exact mul_nonneg (by omega) (by omega),
      show 0 ≤ (b-1)*b by exact mul_nonneg (by omega) (by omega),
      show 0 ≤ a*b by positivity, hp, hq]
  have hi : P*u < P*2 := by
    rw [h]
    unfold P
    nlinarith only [pow_le_pow_left₀ (by omega : 0 ≤ 5*(a+b)) bound 2, sq_nonneg p,
      show 0 ≤ a*b by positivity, ha, hb, hqp, hp]
  have hu : u = 1 := by
    have h₁ := pos_of_mul_pos_right lo hP.le
    have h₂ := lt_of_mul_lt_mul_left hi hP.le
    omega
  have hodd : Odd P := by
    obtain ⟨v,hv⟩ := hop
    refine ⟨2*v^2+3*v+1, ?_⟩
    unfold P
    rw [hv]
    ring
  rw [hu,mul_one] at h
  obtain ⟨i,hi'⟩ := hoa
  obtain ⟨j,hj⟩ := hob
  obtain ⟨l,hl⟩ := hop
  obtain ⟨w,hw⟩ := hodd
  rw [hi',hj,hl,ht,hw] at h
  ring_nf at h
  omega

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

private theorem exclude_pair {n m : ℕ} (hl : n.primeFactorsList.length = 3)
    (ho : Odd n) (hs : Squarefree n)
    (hφ : n.totient + m = m.totient + n) (hσ : σ 1 n + m = σ 1 m + n)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hd : p ≠ q)
    (hq11 : 11 ≤ q) (hsep : 2*q < p) (hm : m = p^4*q) : False := by
  obtain ⟨a,b,c,hlist⟩ : ∃ a b c, n.primeFactorsList = [a,b,c] := by
    generalize n.primeFactorsList = L at hl ⊢
    match L with
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl
  have hsort := (Nat.primeFactorsList_sorted n).pairwise
  have hnodup := hs.nodup_primeFactorsList
  rw [hlist] at hsort hnodup
  simp at hsort
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hnodup
  have hpri : ∀ x ∈ [a,b,c], Nat.Prime x := by
    rw [← hlist]
    exact fun _ hx => Nat.prime_of_mem_primeFactorsList hx
  have ha := hpri a (by simp)
  have hb := hpri b (by simp)
  have hc := hpri c (by simp)
  have hprod : a*b*c=n := by
    simpa [hlist,mul_assoc] using Nat.prod_primeFactorsList hs.ne_zero
  rw [← hprod] at ho hφ hσ
  rw [hm] at hφ hσ
  have hab := (Nat.coprime_primes ha hb).mpr hnodup.1.1
  have habc := ((Nat.coprime_primes ha hc).mpr hnodup.1.2).mul_left
    ((Nat.coprime_primes hb hc).mpr hnodup.2)
  have hpq := ((Nat.coprime_primes hp hq).mpr hd).pow_left 4
  rw [Nat.totient_mul habc, Nat.totient_mul hab, Nat.totient_mul hpq, Nat.totient_prime ha,
    Nat.totient_prime hb, Nat.totient_prime hc, Nat.totient_prime_pow_succ hp 3,
    Nat.totient_prime hq] at hφ
  have sig (r : ℕ) (hr : r.Prime) : σ 1 r = r+1 := by
    simpa using sigma_one_apply_prime_pow (i:=1) hr
  rw [isMultiplicative_sigma.map_mul_of_coprime habc,
    isMultiplicative_sigma.map_mul_of_coprime hab, sig a ha, sig b hb, sig c hc,
    isMultiplicative_sigma.map_mul_of_coprime hpq, sig q hq, sigma_one_apply_prime_pow hp] at hσ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_one, pow_zero, zero_add] at hσ
  have ha1 := ha.pos
  have hb1 := hb.pos
  have hc1 := hc.pos
  have hp1 := hp.pos
  have hq1 := hq.pos
  zify [ha1,hb1,hc1,hp1,hq1] at hφ hσ
  have oddZ (r : ℕ) (hr : Odd r) : Odd (r:ℤ) := by
    obtain ⟨i,hi⟩ := hr
    exact ⟨i,by exact_mod_cast hi⟩
  have hod := Nat.odd_mul.mp (Nat.odd_mul.mp ho).1
  refine obstruction p q a b c (by omega) (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast hsort.1.2) (by exact_mod_cast hsort.2)
    (oddZ a hod.1) (oddZ b hod.2) (oddZ p (hp.odd_of_ne_two (by omega)))
    (oddZ q (hq.odd_of_ne_two (by omega))) ?_ ?_
  · linarith only [hφ,hσ]
  · linarith only [hφ]

end Moments56777H

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1.H2 := by
  rintro n m hl _ ho hs _ hφ hσ ⟨p,q,hp,hq,hd,_,_,hq11,hsep,_,_,_,_,hm⟩
  exact Moments56777H.exclude_pair hl ho hs hφ hσ p q hp hq hd hq11 hsep hm
