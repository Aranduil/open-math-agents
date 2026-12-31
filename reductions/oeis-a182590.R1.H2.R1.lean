import OMAReductions.R_oeis_a182590_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A182590 (Thomas Ordowski, 2017)

namespace OMA.R_oeis_a182590_R1_H2_R1
open OMA.S_oeis_a182590 Finset

/-!
# A two-prime criterion for the odd exponents

Write M(d) = 2^d - 1. A counterexample n has the property that every
divisor of M(d), for every positive d dividing n, is 1 modulo n.
In particular it descends to each product pq dividing n, allowing p = q.

Conversely to check a candidate pq it suffices to look at M(p) and M(q).
Factors first occurring at exponent pq have order pq automatically.
This eliminates M(pq) entirely. A further necessary test is
pq dividing M(gcd(p-1,q-1)), with the full p² in the diagonal case.
-/

theorem positive {d : ℕ} (hd : 0 < d) : 0 < 2^d-1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow hd.ne' (by decide))

theorem counts {n : ℕ} (hn : 0 < n) :
    a n = (2^n-1).primeFactors.card ↔
    ∀ r : ℕ, r.Prime → r ∣ 2^n-1 → n ∣ r-1 := by
  unfold a
  rw [card_filter_eq_iff]
  exact ⟨fun h r hr dr => h r (Nat.mem_primeFactors.mpr ⟨hr,dr,(positive hn).ne'⟩),
    fun h r hr => h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)⟩

theorem every_divisor {n d r : ℕ} (hn : 0 < n) (e : a n = (2^n-1).primeFactors.card)
    (dn : d ∣ n) (rd : r ∣ 2^d-1) : n ∣ r-1 := by
  have rr := rd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 dn)
  have hr := Nat.pos_of_dvd_of_pos rr (positive hn)
  have each (v : ℕ) (hv : v ∈ r.primeFactors) : 1 ≡ v [MOD n] := by
    have pv := Nat.prime_of_mem_primeFactors hv
    exact (Nat.modEq_iff_dvd' pv.one_lt.le).mpr
      ((counts hn).mp e v pv ((Nat.dvd_of_mem_primeFactors hv).trans rr))
  have h := Nat.ModEq.prod (s:=r.primeFactors)
    (f:=fun _ => 1) (g:=fun v => v^r.factorization v) (n:=n)
    (fun v hv => by simpa only [one_pow] using (each v hv).pow (r.factorization v))
  rw [prod_const_one,← Nat.prod_primeFactors_pow_factorization hr.ne'] at h
  exact (Nat.modEq_iff_dvd' hr).mp h

theorem descend {n d : ℕ} (hn : 0 < n) (e : a n = (2^n-1).primeFactors.card)
    (hd : 0 < d) (dn : d ∣ n) : a d = (2^d-1).primeFactors.card :=
  (counts hd).mpr (fun _ _ h => dn.trans (every_divisor hn e dn h))

theorem residue (r n : ℕ) :
    r ∣ 2^n-1 ↔ (2 : ZMod r)^n = 1 := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow n 2 (by decide)),
    ← ZMod.natCast_eq_natCast_iff,eq_comm]
  simp

theorem two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    a (p*q) = (2^(p*q)-1).primeFactors.card ↔
      ∀ r : ℕ, r ∣ 2^p-1 ∨ r ∣ 2^q-1 → p*q ∣ r-1 := by
  have pos := Nat.mul_pos hp.pos hq.pos
  constructor
  · rintro e r (h|h)
    · exact every_divisor pos e (dvd_mul_right p q) h
    · exact every_divisor pos e (dvd_mul_left q p) h
  · intro test
    apply (counts pos).mpr
    intro r hr dr
    let _ : Fact r.Prime := ⟨hr⟩
    have pow := (residue _ _).mp dr
    have nz : (2 : ZMod r) ≠ 0 := by
      intro zero
      rw [zero,zero_pow pos.ne'] at pow
      exact zero_ne_one pow
    have small (m : ℕ) (div : orderOf (2 : ZMod r) ∣ m) : r ∣ 2^m-1 :=
      (residue r m).mpr (orderOf_dvd_iff_pow_eq_one.mp div)
    obtain ⟨u,v,hu,hv,e⟩ := Nat.dvd_mul.mp (orderOf_dvd_of_pow_eq_one pow)
    rcases (Nat.dvd_prime hp).mp hu with rfl|rfl
    · rw [one_mul] at e
      exact test r (.inr (small q (e ▸ hv)))
    rcases (Nat.dvd_prime hq).mp hv with rfl|rfl
    · rw [mul_one] at e
      exact test r (.inl (small _ (e ▸ dvd_refl _)))
    · rw [e]
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

theorem drop_two {d n : ℕ} (odd : n%2 ≠ 0) (hd : 0 < d) (h : n ∣ (2^d-1)-1) :
    n ∣ 2^(d-1)-1 := by
  have hc : n.Coprime 2 := Nat.coprime_comm.mp (Nat.coprime_two_left.mpr
    (Nat.odd_iff.mpr (by omega)))
  apply hc.dvd_of_dvd_mul_left
  rw [Nat.mul_sub_left_distrib,mul_one,← pow_succ',Nat.sub_add_cancel hd]
  rwa [Nat.sub_sub] at h

theorem short_test {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (odd : (p*q)%2 ≠ 0)
    (e : a (p*q) = (2^(p*q)-1).primeFactors.card) :
    p*q ∣ 2^((p-1).gcd (q-1))-1 := by
  have h := (two_primes hp hq).mp e
  rw [residue,pow_gcd_eq_one,← residue,← residue]
  exact ⟨drop_two odd hp.pos (h _ (.inl (dvd_refl _))),
    drop_two odd hq.pos (h _ (.inr (dvd_refl _)))⟩

/-!
For fixed p one divisor w of M(p) already forces q to divide
gcd(w-1,M(p)-1)/p. The certificate gives this quotient as a short
product. For each factor at least p it exhibits an incompatible divisor
of M(q). None of the displayed divisors of M(p) or M(q) has to be prime.
-/

theorem exclude {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (le : p ≤ q)
    (h : ∀ r : ℕ, r ∣ 2^p-1 ∨ r ∣ 2^q-1 → p*q ∣ r-1)
    (w : ℕ) (l : List ℕ)
    (cert : w ∣ 2^p-1 ∧ (w-1).gcd ((2^p-1)-1) = p*l.prod ∧
      ∀ r ∈ l, 0 < r ∧ (r < p ∨ (r.Prime ∧
        ∃ v ∈ [2^r-1,439,18121,535006138814359,16937389168607,7927],
          v ∣ 2^r-1 ∧ ¬p*r ∣ v-1))) : False := by
  have a := Nat.dvd_gcd (h w (.inl cert.1)) (h _ (.inl (dvd_refl _)))
  rw [cert.2.1] at a
  obtain ⟨r,hr,qr⟩ := hq.prime.dvd_prod_iff.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos a)
  obtain ⟨rp,small|⟨prime,v,_,dv,no⟩⟩ := cert.2.2 r hr
  · exact small.not_ge (le.trans (Nat.le_of_dvd rp qr))
  · have eq := (Nat.prime_dvd_prime_iff_eq hq prime).mp qr
    subst r
    exact no (h v (.inr dv))

theorem lower {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (le : p ≤ q)
    (e : a (p*q) = (2^(p*q)-1).primeFactors.card) : 89 ≤ p := by
  by_contra! small
  have h := (two_primes hp hq).mp e
  have possible : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨
      p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨
      p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 := by
    have check : ∀ u : Fin 89, (u:ℕ).Prime → (u:ℕ) ∈
        ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83] : List ℕ) := by
      decide +kernel
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using check ⟨p,small⟩ hp
  rcases possible with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude hp hq le h 3 [] (by decide +kernel)
  · exact exclude hp hq le h 7 [2] (by decide +kernel)
  · exact exclude hp hq le h 31 [2, 3] (by decide +kernel)
  · exact exclude hp hq le h 127 [2, 3, 3] (by decide +kernel)
  · exact exclude hp hq le h 23 [2] (by decide +kernel)
  · exact exclude hp hq le h 8191 [2, 3, 3, 5, 7] (by decide +kernel)
  · exact exclude hp hq le h 131071 [2, 3, 5, 257] (by decide +kernel)
  · exact exclude hp hq le h 524287 [2, 3, 3, 3, 7, 73] (by decide +kernel)
  · exact exclude hp hq le h 47 [2] (by decide +kernel)
  · exact exclude hp hq le h 233 [2] (by decide +kernel)
  · exact exclude hp hq le h 2147483647 [2, 3, 3, 7, 11, 151, 331] (by decide +kernel)
  · exact exclude hp hq le h 223 [2, 3] (by decide +kernel)
  · exact exclude hp hq le h 13367 [2] (by decide +kernel)
  · exact exclude hp hq le h 431 [2] (by decide +kernel)
  · exact exclude hp hq le h 2351 [2] (by decide +kernel)
  · exact exclude hp hq le h 69431 [2, 5] (by decide +kernel)
  · exact exclude hp hq le h 179951 [2] (by decide +kernel)
  · exact exclude hp hq le h 2305843009213693951 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 151, 331, 1321] (by decide +kernel)
  · exact exclude hp hq le h 193707721 [2, 3, 3] (by decide +kernel)
  · exact exclude hp hq le h 228479 [2] (by decide +kernel)
  · exact exclude hp hq le h 439 [2, 3] (by decide +kernel)
  · exact exclude hp hq le h 2687 [2] (by decide +kernel)
  · exact exclude hp hq le h 167 [2] (by decide +kernel)

set_option maxHeartbeats 800000 in
/-- For a square, the short test is the base-two Wieferich congruence. -/
theorem diagonal {p : ℕ} (hp : p.Prime)
    (e : a (p*p) = (2^(p*p)-1).primeFactors.card) : 10000 ≤ p := by
  have low := lower hp hp le_rfl e
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have sh := short_test hp hp (by rw [Nat.mul_mod,odd]; decide) e
  rw [Nat.gcd_self] at sh
  by_contra! b
  have scan : ∀ i j : Fin 100, let k : ℕ := 100*i.val+j.val
      2 < k → ¬ k*k ∣ 2^(k-1)-1 ∨ k = 1093 ∨ k = 3511 := by decide +kernel
  have cases : ¬p*p ∣ 2^(p-1)-1 ∨ p = 1093 ∨ p = 3511 := by
    have z := scan ⟨p/100,by omega⟩ ⟨p%100,by omega⟩
    change let k := 100*(p/100)+p%100
           2 < k → ¬ k*k ∣ 2^(k-1)-1 ∨ k = 1093 ∨ k = 3511 at z
    rw [show 100*(p/100)+p%100=p by omega] at z
    exact z (by omega)
  have test := (two_primes hp hp).mp e
  rcases cases with no|rfl|rfl
  · exact no sh
  · exact (by decide +kernel : ¬1093*1093 ∣ 43721-1) (test _ (.inl (by decide +kernel)))
  · exact (by decide +kernel : ¬3511*3511 ∣ 35111-1) (test _ (.inl (by decide +kernel)))

set_option maxHeartbeats 1600000 in
/-- The 14 distinct-prime pairs remaining up to 100000 after the short test
share some witnesses. Each is checked directly against the two short exponents. -/
theorem pair_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (le : p ≤ q)
    (e : a (p*q) = (2^(p*q)-1).primeFactors.card) : 100000 < p*q := by
  have low := lower hp hq le e
  have op := hp.eq_two_or_odd.resolve_left (by omega)
  have oq := hq.eq_two_or_odd.resolve_left (by omega)
  have sh := short_test hp hq (by rw [Nat.mul_mod,op,oq]; decide) e
  by_contra! b
  have hi : p < 317 := by nlinarith
  have hiq : q < 1124 := by nlinarith
  have scan :
      ∀ i : Fin 114, let u := 89+2*i.val
        u.Prime → ∀ j k : Fin 23, let v := 89+2*(23*j.val+k.val)
        u ≤ v → u*v ≤ 100000 → u*v ∣ 2^((u-1).gcd (v-1))-1 → v.Prime →
        ∃ r ∈ ([931921,2383,1367,11447,3607,2550183799,18199,104369,18121,
          10960009,2349023] : List ℕ),
          (r ∣ 2^u-1 ∨ r ∣ 2^v-1) ∧ ¬u*v ∣ r-1 := by decide +kernel
  let i : Fin 114 := ⟨(p-89)/2,by omega⟩
  let j : Fin 23 := ⟨((q-89)/2)/23,by omega⟩
  let k : Fin 23 := ⟨((q-89)/2)%23,by omega⟩
  have x : 89+2*i.val = p := by dsimp [i]; omega
  have y : 89+2*(23*j.val+k.val) = q := by dsimp [j,k]; omega
  have f := scan i
  dsimp only at f
  rw [x] at f
  have g := f hp j k
  rw [y] at g
  obtain ⟨r,_,d,no⟩ := g le b sh hq
  exact no ((two_primes hp hq).mp e r d)

/-- A composite counterexample contains a two-prime counterexample, and
the smaller prime can always be chosen to be the least factor of n. -/
theorem find_pair {n : ℕ} (hn : 1 < n) (bad : ¬ n.Prime)
    (e : a n = (2^n-1).primeFactors.card) :
    ∃ q : ℕ, q.Prime ∧ n.minFac ≤ q ∧ n.minFac*q ∣ n ∧
      a (n.minFac*q) = (2^(n.minFac*q)-1).primeFactors.card := by
  have hp := Nat.minFac_prime (n:=n) hn.ne'
  obtain ⟨d,hd⟩ := Nat.minFac_dvd n
  have diff : d ≠ 1 := by
    intro one
    rw [one,mul_one] at hd
    exact bad (hd.symm ▸ hp)
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd diff
  have dv : n.minFac*q ∣ n := by
    calc
      n.minFac*q ∣ n.minFac*d := mul_dvd_mul_left _ qd
      _ = n := hd.symm
  exact ⟨q,hq,Nat.minFac_le_of_dvd hq.two_le ((dvd_mul_left q _).trans dv),
    dv,descend (by omega) e (Nat.mul_pos hp.pos hq.pos) dv⟩

theorem finite_range {n : ℕ} (hn : 1 < n)
    (e : a n = (2^n-1).primeFactors.card) (small : n ≤ 100000 ∨ n.minFac < 89) :
    n.Prime := by
  by_contra bad
  obtain ⟨q,hq,le,dv,h⟩ := find_pair hn bad e
  have hp := Nat.minFac_prime hn.ne'
  have := lower hp hq le h
  have := pair_bound hp hq le h
  have := Nat.le_of_dvd (show 0 < n by omega) dv
  omega

/-- Diagonal candidates are confined to base-two Wieferich primes.
One need only exhibit a single divisor at the prime exponent. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 10000 ≤ p → p*p ∣ 2^(p-1)-1 →
    ∃ r : ℕ, r ∣ 2^p-1 ∧ ¬p*p ∣ r-1

/-- Distinct primes must pass the single congruence at the gcd exponent.
It suffices to find a divisor at either of the two individual exponents. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 89 ≤ p → p < q → 100000 < p*q →
    p*q ∣ 2^((p-1).gcd (q-1))-1 →
    ∃ r : ℕ, (r ∣ 2^p-1 ∨ r ∣ 2^q-1) ∧ ¬p*q ∣ r-1

theorem main : H1 → H2 → OMA.R_oeis_a182590_R1.H2 := by
  intro diag off n _ hn e
  by_contra bad
  obtain ⟨q,hq,le,_,eq⟩ := find_pair hn bad e
  have hp := Nat.minFac_prime hn.ne'
  have lo := lower hp hq le eq
  have op := hp.eq_two_or_odd.resolve_left (by omega)
  have oq := hq.eq_two_or_odd.resolve_left (by omega)
  have cut := short_test hp hq (by rw [Nat.mul_mod,op,oq]; decide) eq
  have test := (two_primes hp hq).mp eq
  rcases le.eq_or_lt with rfl|lt
  · rw [Nat.gcd_self] at cut
    obtain ⟨r,hr,no⟩ := diag _ hp (diagonal hp eq) cut
    exact no (test r (.inl hr))
  · obtain ⟨r,hr,no⟩ := off _ _ hp hq lo lt (pair_bound hp hq le eq) cut
    exact no (test r hr)

/-- In particular a failure of either test refutes the original statement. -/
theorem necessary (h : OMA.R_oeis_a182590_R1.H2) : H1 ∧ H2 := by
  have fails (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (lp : 2 < p) (lq : 2 < q)
      (all : ∀ r : ℕ, r ∣ 2^p-1 ∨ r ∣ 2^q-1 → p*q ∣ r-1) : False := by
    have op := hp.eq_two_or_odd.resolve_left (by omega)
    have oq := hq.eq_two_or_odd.resolve_left (by omega)
    exact (Nat.not_prime_mul hp.ne_one hq.ne_one)
      (h _ (by rw [Nat.mul_mod,op,oq]; decide) (by nlinarith) ((two_primes hp hq).mpr all))
  constructor
  · intro p hp lo _
    by_contra! no
    exact fails p p hp hp (by omega) (by omega) (fun r hr => no r (or_self_iff.mp hr))
  · intro p q hp hq lo lt _ _
    by_contra! no
    exact fails p q hp hq (by omega) (by omega) no

end OMA.R_oeis_a182590_R1_H2_R1
