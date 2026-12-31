import OMAReductions.R_oeis_a055234_R2

-- Reduction oeis-a055234.R2.H1.R1
-- Prime numerator certificates for A055234, starting from @Aranduil’s R2.
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A055234

/-!
For p prime with 2p−1 composite, products of two distinct odd primes
work exactly when the bounded (k,d) test succeeds. The test is complete
because one half-successor must be a multiple kp of the numerator, and
the other half-predecessor must then be a multiple kd of k. We prove
the sharp transition at 1063. All smaller odd primes need at most two
prime factors, but 1063 needs three among squarefree products.

This leaves only the primes above 1063 failing the pair test. We propose
a stronger three-prime conjecture for those exceptions. For each
prime Q=2kp−1, try another prime 2a+1, then look among the divisors u
of (kp−1)a for which 2u−1 is prime. There is just one divisibility
test on the complementary divisor v. The two residue classes have
different admissible k modulo 3, since kp cannot be 2 modulo 3.
-/

namespace OMA.R_oeis_a055234_R2_H1_R1
open ArithmeticFunction

/-- Exceptional primes p congruent to 1 modulo three. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1063 < p → p % 3 = 1 → ¬ (2*p-1).Prime →
    (∀ k d : ℕ, 2 ≤ k → 0 < d → d*(k-1) ≤ p-1 → k*d+1 ∣ k*p-1 →
      (2*k*d+1).Prime → ¬(2*k*p-1).Prime) →
    ∃ k a u v : ℕ, 0 < k ∧ 0 < a ∧ 1 < u ∧ 0 < v ∧
      (2*k*p-1).Prime ∧ (2*a+1).Prime ∧ (2*u-1).Prime ∧
      2*k*p-1 ≠ 2*a+1 ∧ 2*k*p-1 ≠ 2*u-1 ∧ 2*a+1 ≠ 2*u-1 ∧
      (k*p-1)*a = u*v ∧ k*(a+1) ∣ v*(u-1)

/-- Exceptional primes p congruent to 2 modulo three. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1063 < p → p % 3 = 2 → ¬ (2*p-1).Prime →
    (∀ k d : ℕ, 2 ≤ k → 0 < d → d*(k-1) ≤ p-1 → k*d+1 ∣ k*p-1 →
      (2*k*d+1).Prime → ¬(2*k*p-1).Prime) →
    ∃ k a u v : ℕ, 0 < k ∧ 0 < a ∧ 1 < u ∧ 0 < v ∧
      (2*k*p-1).Prime ∧ (2*a+1).Prime ∧ (2*u-1).Prime ∧
      2*k*p-1 ≠ 2*a+1 ∧ 2*k*p-1 ≠ 2*u-1 ∧ 2*a+1 ≠ 2*u-1 ∧
      (k*p-1)*a = u*v ∧ k*(a+1) ∣ v*(u-1)

lemma odd_evaluation {a b t p : ℕ} (ha : (2*a+1).Prime) (hb : (2*b+1).Prime)
    (hn : 2*a+1 ≠ 2*b+1) :
    t * sigma 1 ((2*a+1)*(2*b+1)) = p * ((2*a+1)*(2*b+1)).totient ↔
    t * ((a+1)*(b+1)) = p * (a*b) := by
  have hc := (Nat.coprime_primes ha hb).mpr hn
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc,
    sigma_one_apply, sigma_one_apply, ha.divisors, hb.divisors,
    Finset.sum_pair ha.ne_one.symm, Finset.sum_pair hb.ne_one.symm,
    Nat.totient_prime ha, Nat.totient_prime hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
  constructor <;> intro h <;> nlinarith only [h]

/-- The multiplier and auxiliary prime are bounded simultaneously. -/
lemma extract {p a b t : ℕ} (hp : p.Prime) (hq : ¬(2*p-1).Prime)
    (ha : (2*a+1).Prime) (hb : (2*b+1).Prime) (hd : p ∣ a+1)
    (he : t * ((a+1)*(b+1)) = p * (a*b)) :
    ∃ k d : ℕ, 2 ≤ k ∧ 0 < d ∧ d*(k-1) ≤ p-1 ∧
      k*d+1 ∣ k*p-1 ∧ (2*k*d+1).Prime ∧ (2*k*p-1).Prime := by
  obtain ⟨k, hk⟩ := hd
  rw [Nat.mul_comm p] at hk
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k
    · simp at hk
    · rw [one_mul] at hk
      exact hq (by rwa [show 2*p-1 = 2*a+1 by omega])
  have he' : k * (t*(b+1)) = a*b := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← he, hk]
    ring
  have hka : k.Coprime a := by
    apply Nat.Coprime.of_dvd_left (show k ∣ a+1 from hk ▸ Nat.dvd_mul_right k p)
    rw [Nat.add_comm, Nat.coprime_add_self_left]
    exact Nat.coprime_one_left _
  have hbu : (b+1).Coprime b := by
    rw [Nat.add_comm, Nat.coprime_add_self_left]
    exact Nat.coprime_one_left _
  have hdiv : b+1 ∣ a := hbu.dvd_of_dvd_mul_right (by
    rw [← he', ← mul_assoc]; exact Nat.dvd_mul_left _ _)
  obtain ⟨d, rfl⟩ := hka.dvd_of_dvd_mul_left (show k ∣ a*b from ⟨_, he'.symm⟩)
  have hdpos : 0 < d := by
    by_contra! h
    have h' := hb.two_le
    simp [show d = 0 by omega] at h'
  refine ⟨k,d,hk2,hdpos,?_,by rwa [show k*p-1 = a by omega],
    by rwa [mul_assoc],by rwa [mul_assoc, show 2*(k*p)-1 = 2*a+1 by omega]⟩
  obtain ⟨n,hn⟩ := hdiv
  have hkn : k ∣ n+1 := by
    have hh : k ∣ k*d*n+(n+1) := by
      rw [show k*d*n+(n+1) = a+1 by rw [hn];ring, hk]
      exact Nat.dvd_mul_right _ _
    exact (Nat.dvd_add_iff_right (by rw [mul_assoc]; exact Nat.dvd_mul_right _ _)).mpr hh
  have hle := Nat.le_of_dvd (by omega : 0 < n+1) hkn
  have hmul : k * (d*(k-1)+1) ≤ k*p := by
    calc
      _ = (k*d+1)*(k-1)+1 := by
        have hk' : k-1+1=k := by omega
        nlinarith only [hk']
      _ ≤ (k*d+1)*n+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      _ = k*p := by rw [← hn, hk]
  have := Nat.le_of_mul_le_mul_left hmul (by omega)
  omega

/-- A successful pair in the search constructs a witness without a further search for t. -/
lemma realize {p k d : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hd : 0 < d)
    (hdiv : k*d+1 ∣ k*p-1) (hr : (2*k*d+1).Prime) (hq : (2*k*p-1).Prime) :
    ∃ t q r : ℕ, 0 < t ∧ t < p ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧
      t * sigma 1 (q*r) = p * (q*r).totient := by
  have hkp : 2 ≤ k*p := le_trans hk (Nat.le_mul_of_pos_right k hp.pos)
  have ha : (2*(k*p-1)+1).Prime := by
    rw [mul_assoc] at hq
    rwa [show 2*(k*p-1)+1 = 2*(k*p)-1 by omega]
  rw [mul_assoc] at hr
  have hn : 2*(k*p-1)+1 ≠ 2*(k*d)+1 := by
    have := Nat.le_of_dvd (by omega : 0 < k*p-1) hdiv
    omega
  obtain ⟨n, he⟩ := hdiv
  have hn0 : 0 < n := Nat.pos_of_mul_pos_left (by omega : 0 < (k*d+1)*n)
  refine ⟨d*n, _, _, Nat.mul_pos hd hn0, ?_, ha, hr, hn, (odd_evaluation ha hr hn).mpr ?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := k)
    nlinarith [show (k*d+1)*n+1 = k*p by omega]
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ k*p), he]
    ring

lemma necessary {p t q r : ℕ} (hp : p.Prime) (hx : ¬(2*p-1).Prime)
    (hq : q.Prime) (hr : r.Prime) (hoq : q ≠ 2) (hor : r ≠ 2) (hn : q ≠ r)
    (he : t * sigma 1 (q*r) = p * (q*r).totient) (ht : 0 < t) (hlt : t < p) :
    ∃ k d : ℕ, 2 ≤ k ∧ 0 < d ∧ d*(k-1) ≤ p-1 ∧
      k*d+1 ∣ k*p-1 ∧ (2*k*d+1).Prime ∧ (2*k*p-1).Prime := by
  obtain ⟨a, rfl⟩ := hq.odd_of_ne_two hoq
  obtain ⟨b, rfl⟩ := hr.odd_of_ne_two hor
  replace he := (odd_evaluation hq hr hn).mp he
  have hh := hp.dvd_mul.mp (show p ∣ t * ((a+1)*(b+1)) from ⟨_,he⟩)
  rcases hp.dvd_mul.mp (hh.resolve_left (Nat.not_dvd_of_pos_of_lt ht hlt)) with h|h
  · exact extract hp hx hq hr h he
  · rw [mul_comm (a+1), mul_comm a b] at he
    exact extract hp hx hr hq h he
lemma primality (n : ℕ) :
    ((2 ≤ n ∧ (List.range (n.sqrt+1)).all (fun i => decide (2 ≤ i → ¬i ∣ n)) = true)) ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]
  exact and_congr_right' ⟨fun h i hi hl => h i hl hi,fun h i hl hi => h i hi hl⟩
/- The two low-order 11-bit fields at offset 22p store k and d.
Only the entries at odd primes with 2p-1 composite have to be read. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 2048 in
lemma below : ∀ p < 1063, 2 < p → p.Prime → ¬(2*p-1).Prime →
    ∃ t q r : ℕ, 0 < t ∧ t < p ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧
      t * sigma 1 (q*r) = p * (q*r).totient := by
  let data : ℕ := 0x200800000000000000000000000000000000000000000000000000200180000000205000000000000000000000000000000000000000000000000000020240000000000000000000000000000040100000000804400000000000000000000000000000000000000000000000000020180000000200c000000000000000000000000000002008000000000000000000000400000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000014a01c0000000000000000000000000000000000000000200800000000000000000000000000000200800000000000000000000000000002c03c0000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000003b800c00000000000000000000000000000e03c00000000000000000000000000001205400000000000000000000040000000000000000000000000000000000000000400c000000000000000000000000000000000000000000000000000a01000000000000000000000000000000000000000002008000000000000000000200c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002008000000000000000000200c0000000602c000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000002014000000000000000000200c00000002054000000000000000000401000000000000000000000000000000000000000000000000000000000000000000000000002014000000000000000000000000000000000000000000000000000000400000002008000000000000000000200c00000002014000000000000000000000000000000000000000000000000000000400000002014000000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000200c0000000000000000000000000000000000000000000000000000000000000000000000000c00c00000000000000000660100000000000000000000000000000000000000000e024000000000000000003402800000000000000000000000000000a01000000000000000000000000000000000000000002008000000000000000000a01800000000000000000000000000000400c00000000000000000000000000000000400000000000000000000000000000000000000006018000000000000000000000000000000000000000000000000000258800000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000002008000000000000000000000000000002008000000000000000000401c0000000000000000000000000000000000000000000000000000000000000000040000000203800000000000000000000000000000e00c00000000000000000000000000000200c000000000000000000401c00000008080000000000000000000000000000000000000000000000000002204c00000000000000000000000000000000000000000000000000000000000000000400000002008000000000000000001c0100000000000000000000000000000000040000000000000000000000000000000040000000200c000000000000000000000000000002008000000000000000000000000000002008000000000000000000000000000000000000000000000000000000400000000000000000000000000000a01c00000002014000000000000000000000000000002008000000000000000000000000000002014000000000000000000000000000000000000000000000000000000400000000000000000000000000000a01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200c00000002008000000000000000000000000000000000000000000000000000000000000002024000000000000000000000000000002008000000000000000000000400000000000000000000000000000000000000002014000000000000000000604000000000000000000000000000000000000000002014000000000000000000000000000000000000000000000000000000000000002008000000000000000000200c00000002018000000000000000000600c0000000000000000000000000000000000000000202400000000000000000000000000000200c00000000000000000000040000000000000000000000000001200100000000200800000000000000000000000000000000000000000000000000a801800000002024000000000000000000000000000000000000000000000000001c0280000000000000000000000000000000000000000802c000000000000000000400c0000000000000000000000000000000000000000e00c000000000000000000000000000002008000000000000000000000400000000000000000000000000017400c0000000000000000000000000000000040000000000000000000000000000000000000000200c00000000000000000000000000000201400000000000000000040100000000200c00000000000000000000000000000000000000000000000000000040000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000600c000000000000000000400c00000002014000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000200c00000002008000000000000000001001c0000000000000000000000000000000040000001400c000000000000000000000000000002008000000000000000000000000000006044000000000000000000000000000002018000000000000000000000000000000000000000000000000003c0240000000200c00000000000000000000000000000202000000000000000000000040000000200800000000000000000040100000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000040000000200800000000000000000100640000000202c000000000000000000000000000000000000000000000000000802400000002014000000000000000000000000000002008000000000000000000000000000002014000000000000000000200c00000000000000000000000000000000400000000000000000000000000000601c00000002014000000000000000000000000000000000000000000000000000000400000002008000000000000000000000000000002008000000000000000000200c0000000000000000000000000000000000000000000000000000000000000000000000007000c00000000000000000180280000000200c000000000000000000200c00000002014000000000000000000000400000000000000000000000000000000000000002020000000000000000000000000000002008000000000000000000000400000000000000000000000000000401c00000002008000000000000000000200c0000000000000000000000000000040100000000200c00000000000000000000000000000200800000000000000000000000000000200c000000000000000000200c0000000200800000000000000000000040000000000000000000000000000000040000000202400000000000000000000000000000200c000000000000000000000400000002008000000000000000000401c00000002008000000000000000000000400000002008000000000040000000000000000
  have check : ∀ p < 1063, 2 < p → p.Prime → ¬(2*p-1).Prime →
      let k := (data >>> (22*p)) % 2048
      let d := (data >>> (22*p+11)) % 2048
      2 ≤ k ∧ 0 < d ∧ k*d+1 ∣ k*p-1 ∧ (2*k*d+1).Prime ∧ (2*k*p-1).Prime := by
    simp only [← primality]
    decide +kernel
  intro p h hp hp' hn
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := check p h hp hp' hn
  exact realize hp' h₁ h₂ h₃ h₄ h₅
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
lemma rule_out_1063 : ∀ i < 1062, ∀ j < 1062/(i+1), (i+2)*(j+1)+1 ∣ (i+2)*1063-1 →
    (2*(i+2)*(j+1)+1).Prime → ¬(2*(i+2)*1063-1).Prime := by
  simp only [← primality]
  decide +kernel

lemma single_impossible {p q t : ℕ} (hp : p.Prime) (hx : ¬ (2*p-1).Prime)
    (hq : q.Prime) (ho : q ≠ 2) (he : t * sigma 1 q = p * q.totient) : False := by
  obtain ⟨a,rfl⟩ := hq.odd_of_ne_two ho
  rw [sigma_one_apply, hq.divisors, Finset.sum_pair hq.ne_one.symm, Nat.totient_prime hq,
      Nat.add_sub_cancel] at he
  have he' : p*a = t*(a+1) := by nlinarith only [he]
  have hc : (a+1).Coprime a := by
    rw [add_comm, Nat.coprime_add_self_left]
    exact Nat.coprime_one_left _
  have hd : a+1 ∣ p := hc.dvd_of_dvd_mul_right (by rw [he'];exact Nat.dvd_mul_left _ _)
  have := hq.two_le
  have hh := (Nat.dvd_prime hp).mp hd
  exact hx (by rwa [show 2*p-1=2*a+1 by omega])

lemma two_left {p q t : ℕ} (hp : p.Prime) (hx : ¬ (2*p-1).Prime)
    (hq : q.Prime) (ho : q ≠ 2) (he : t * sigma 1 (2*q) = p * (2*q).totient) : False := by
  have hc := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm ho)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc,
      Nat.totient_prime Nat.prime_two, show (2:ℕ)-1=1 by decide, one_mul, ← mul_assoc] at he
  exact single_impossible hp hx hq ho he

theorem sharp_two {t q r : ℕ} (ht : 0 < t) (hlt : t < 1063)
    (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    t * sigma 1 (q*r) ≠ 1063 * (q*r).totient := by
  intro he
  have hp : Nat.Prime 1063 := by norm_num
  have hx : ¬ (2*1063-1).Prime := by norm_num
  by_cases hq2 : q = 2
  · subst q
    exact two_left hp hx hr hne.symm he
  by_cases hr2 : r = 2
  · subst r
    rw [mul_comm q 2] at he
    exact two_left hp hx hq hne he
  obtain ⟨k,d,hk,hd,hle,hdv,hr',hq'⟩ := necessary hp hx hq hr hq2 hr2 hne he ht hlt
  have hkk := Nat.le_mul_of_pos_left (k-1) hd
  have hi : k-2 < 1062 := by omega
  have hj : d-1 < 1062 / (k-2+1) := by
    rw [show k-2+1=k-1 by omega]
    have : d ≤ 1062/(k-1) := (Nat.le_div_iff_mul_le (by omega)).mpr hle
    omega
  have hn := rule_out_1063 _ hi _ hj
  rw [Nat.sub_add_cancel hk, Nat.sub_add_cancel hd] at hn
  exact hn hdv hr' hq'

lemma triple {p t q r s : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (he : t * ((1+q)*((1+r)*(1+s))) = p * ((q-1)*((r-1)*(s-1)))) :
    t * sigma 1 (q*(r*s)) = p * (q*(r*s)).totient := by
  have cr := (Nat.coprime_primes hr hs).mpr hrs
  have cq := ((Nat.coprime_primes hq hr).mpr hqr).mul_right ((Nat.coprime_primes hq hs).mpr hqs)
  rw [isMultiplicative_sigma.map_mul_of_coprime cq, isMultiplicative_sigma.map_mul_of_coprime cr,
    Nat.totient_mul cq, Nat.totient_mul cr, sigma_one_apply, sigma_one_apply, sigma_one_apply,
    hq.divisors, hr.divisors, hs.divisors, Finset.sum_pair hq.ne_one.symm,
    Finset.sum_pair hr.ne_one.symm, Finset.sum_pair hs.ne_one.symm,
    Nat.totient_prime hq, Nat.totient_prime hr, Nat.totient_prime hs]
  exact he

theorem three_at_1063 :
    1030 * sigma 1 (53149*(71*601)) = 1063 * (53149*(71*601) : ℕ).totient := by
  apply triple <;> norm_num

theorem sharp_one {t q : ℕ} (hq : q.Prime) :
    t * sigma 1 q ≠ 1063 * q.totient := by
  intro he
  by_cases ho : q = 2
  · subst q
    rw [sigma_one_apply, Nat.prime_two.divisors, Finset.sum_pair (by decide : 1 ≠ (2 : ℕ)),
      Nat.totient_prime Nat.prime_two] at he
    omega
  exact single_impossible (by norm_num : Nat.Prime 1063) (by norm_num) hq ho he

lemma realize_three {p k a u v : ℕ} (hp : p.Prime) (hk : 0 < k) (ha : 0 < a)
    (hu : 1 < u) (hv : 0 < v) (hq : (2*k*p-1).Prime) (hr : (2*a+1).Prime)
    (hs : (2*u-1).Prime) (hqr : 2*k*p-1 ≠ 2*a+1)
    (hqs : 2*k*p-1 ≠ 2*u-1) (hrs : 2*a+1 ≠ 2*u-1)
    (hprod : (k*p-1)*a = u*v) (hd : k*(a+1) ∣ v*(u-1)) :
    ∃ t x : ℕ, 0 < t ∧ t < p ∧ 0 < x ∧ t * sigma 1 x = p * x.totient := by
  obtain ⟨t,ht⟩ := hd
  have hkp : 1 < k*p := hp.one_lt.trans_le (Nat.le_mul_of_pos_left _ hk)
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ Nat.mul_pos hv (by omega : 0 < u-1))
  have hc : t * (k*(a+1)*u) = (k*p-1)*a*(u-1) := by
    rw [hprod]
    calc
      _ = k*(a+1)*t*u := by ring
      _ = _ := by rw [← ht]; ring
  refine ⟨t, _, ht0, ?_, Nat.mul_pos hq.pos (Nat.mul_pos hr.pos hs.pos),
    triple hq hr hs hqr hqs hrs ?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := k*(a+1)*u)
    rw [hc]
    calc
      _ < k*p*a*(u-1) := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right (by omega) ha) (by omega)
      _ ≤ k*p*(a+1)*u := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = _ := by ring
  · rw [mul_assoc 2 k p, show 1+(2*(k*p)-1)=2*(k*p) by omega,
      show 1+(2*u-1)=2*u by omega, show 2*(k*p)-1-1=2*(k*p-1) by omega,
      show 2*u-1-1=2*(u-1) by omega, Nat.add_sub_cancel]
    linear_combination (norm := ring) 8 * p * hc

theorem main : H1 → H2 → OMA.R_oeis_a055234_R2.H1 := by
  intro h₁ h₂ p hp hx _
  have hp2 : 2 < p := by
    have := hp.two_le
    by_contra! h
    interval_cases p
    exact hx (by norm_num)
  have pair : (∃ t q r : ℕ, 0 < t ∧ t < p ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧
       t * sigma 1 (q*r) = p * (q*r).totient) →
      ∃ t x : ℕ, 0 < t ∧ t < p ∧ 0 < x ∧ t * sigma 1 x = p * x.totient := by
    rintro ⟨t,q,r,ht,hl,hq,hr,_,eq⟩
    exact ⟨t,_,ht,hl,Nat.mul_pos hq.pos hr.pos,eq⟩
  rcases lt_trichotomy p 1063 with hl|rfl|hl
  · exact pair (below p hl hp2 hp hx)
  · exact ⟨1030, _, by decide, by decide, by decide, three_at_1063⟩
  by_cases hb : ∀ k d : ℕ, 2 ≤ k → 0 < d → d*(k-1) ≤ p-1 → k*d+1 ∣ k*p-1 →
      (2*k*d+1).Prime → ¬(2*k*p-1).Prime
  · have hn : p % 3 ≠ 0 := by
      intro hz
      have he := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
      omega
    have h : p % 3 = 1 ∨ p % 3 = 2 := by omega
    obtain ⟨k,a,u,v,hk,ha,hu,hv,hq,hr,hs,hqr,hqs,hrs,hprod,hd⟩ :=
      h.elim (fun h' => h₁ p hp hl h' hx hb) (fun h' => h₂ p hp hl h' hx hb)
    exact realize_three hp hk ha hu hv hq hr hs hqr hqs hrs hprod hd
  · push Not at hb
    obtain ⟨k,d,hk,hd,_,hdv,hr,hq⟩ := hb
    exact pair (realize hp hk hd hdv hr hq)

end OMA.R_oeis_a055234_R2_H1_R1
