import OMAReductions.R_oeis_a351538_R2_H2_R1_H2_R1

namespace OddTriple
open OMA.S_oeis_a351538

private lemma avoidPair (k a b c u : ℕ)
    (h : InSeq k) (he : k = 2*(a*b*c*u))
    (ha : a.Prime) (hb : b.Prime) (hoa : a % 2 = 1) (hob : b % 2 = 1)
    (cab : a.Coprime b) (cac : a.Coprime c) (cbc : b.Coprime c)
    (hu : ¬ a ∣ u) (hv : ¬ b ∣ u) : False := by
  have hk := h.1
  have h2 : Nat.Coprime 2 (a*b*(c*u)) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    rw [← Nat.mul_assoc]
    omega
  have ch := (cac.mul_left cbc).mul_right
    ((ha.coprime_iff_not_dvd.mpr hu).mul_left (hb.coprime_iff_not_dvd.mpr hv))
  have sp (t : ℕ) (ht : t.Prime) : ArithmeticFunction.sigma 1 t = 1+t := by
    simpa [Finset.sum_range_succ] using (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) ht)
  have hd : 4 ∣ ArithmeticFunction.sigma 1 k := by
    rw [he,Nat.mul_assoc (a*b), ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h2,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ch,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cab, sp a ha, sp b hb]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (Nat.mul_dvd_mul (show 2 ∣ 1+a by omega) (show 2 ∣ 1+b by omega)) _) _
  have he' : ArithmeticFunction.sigma 1 k % 4 = 2 := h.2.1
  omega

private lemma twoDivide (u a b : ℕ) (hu : 0 < u) (hu' : u < 28) (ho : u % 2 = 1)
    (ha : a.Prime) (hb : b.Prime) (h3a : 3 ≤ a) (h3b : 3 ≤ b) (hne : a ≠ b)
    (hd : a ∣ u) (he : b ∣ u) : u = 15 ∨ u = 21 := by
  have na := Nat.le_of_dvd hu hd
  have nb := Nat.le_of_dvd hu he
  have small : ∀ x : Fin 28, x.val % 2 = 1 → ∀ i : Fin 28, 3 ≤ i.val → i.val ∣ x.val → i.val.Prime →
      ∀ j : Fin 28, 3 ≤ j.val → j.val ∣ x.val → j.val.Prime → i.val ≠ j.val →
        x.val = 15 ∨ x.val = 21 := by decide +kernel
  exact small ⟨u,hu'⟩ ho ⟨a,by omega⟩ h3a hd ha ⟨b,by omega⟩ h3b he hb hne

private lemma prune (u p q r : ℕ) (ht : u = 15 ∨ u = 21)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hlt : p*q*r*u < 2925) : p*q*r*u = 1575 ∨ p*q*r*u = 2205 ∨ p*q*r*u = 2475 := by
  have hs : p*q*r < 195 := by
    by_contra! hh
    have : 2925 ≤ p*q*r*u := Nat.mul_le_mul hh (by omega : 15 ≤ u)
    omega
  have small (x y z : ℕ) (hx : 3 ≤ x) (hy : 3 ≤ y) (hp : x.Prime) (hq : y.Prime)
      (hne : x ≠ y) (hs : x*y*z < 195) : z < 13 := by
    have hxo := hp.eq_two_or_odd
    have hyo := hq.eq_two_or_odd
    have h : 15 ≤ x*y := by
      rcases (show 5 ≤ x ∨ 5 ≤ y by omega) with h|h
      · exact Nat.mul_le_mul h hy
      · exact Nat.mul_le_mul hx h
    by_contra! hz
    exact hs.not_ge (Nat.mul_le_mul h hz)
  have hr' := small p q r hp hq pp pq hpq hs
  have hp' := small q r p hq hr pq pr hqr (by rw [show q*r*p=p*q*r by ac_rfl];exact hs)
  have hq' := small p r q hp hr pp pr hpr (by rw [show p*r*q=p*q*r by ac_rfl];exact hs)
  have enum : ∀ a : Fin 13, 3 ≤ a.val → a.val.Prime → ∀ b : Fin 13, 3 ≤ b.val → b.val.Prime →
      ∀ c : Fin 13, 3 ≤ c.val → c.val.Prime → a.val ≠ b.val → a.val ≠ c.val → b.val ≠ c.val →
      a.val*b.val*c.val < 195 → a.val*b.val*c.val=105 ∨ a.val*b.val*c.val=165 := by decide +kernel
  have hc : p*q*r=105 ∨ p*q*r=165 :=
    enum ⟨p,hp'⟩ hp pp ⟨q,hq'⟩ hq pq ⟨r,hr'⟩ hr pr hpq hpr hqr hs
  rcases ht with rfl|rfl <;> omega

/- The first possible term whose odd part has at least three distinct prime
factors is 5850. Below it the leftover odd factor u is less than 28. Two
of the three primes would contribute even divisor sums unless u = 15 or 21.
Those two cases leave just three small checks. -/
set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem threshold (k : ℕ) (hk' : InSeq k)
    (hcard : 3 ≤ (k / 2).primeFactors.card) : 5850 ≤ k := by
  by_contra! hsmall
  have hk := hk'.1
  let n := k / 2
  have hn : n % 2 = 1 := by dsimp [n]; omega
  have hnlt : n < 2925 := by dsimp [n]; omega
  have hkn : k = 2 * n := by dsimp [n]; omega
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩ := Finset.two_lt_card_iff.mp hcard
  obtain ⟨pp,dp,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨pr,dr,_⟩ := Nat.mem_primeFactors.mp hr
  have odd (a : ℕ) (ha : a.Prime) (hd : a ∣ n) : 3 ≤ a ∧ a % 2 = 1 := by
    have ha2 : a ≠ 2 := by rintro rfl; omega
    have hh := ha.eq_two_or_odd.resolve_left ha2
    have := ha.two_le
    omega
  obtain ⟨hpa,hpo⟩ := odd p pp dp
  obtain ⟨hqa,hqo⟩ := odd q pq dq
  obtain ⟨hra,hro⟩ := odd r pr dr
  have bound (x y z : ℕ) (hx : 3 ≤ x) (hy : 5 ≤ y) (hz : 7 ≤ z) :
      105 ≤ x*y*z := Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz
  have low : 105 ≤ p*q*r := by
    have cases3 : (5 ≤ q ∧ 7 ≤ r) ∨ (5 ≤ r ∧ 7 ≤ q) ∨ (5 ≤ p ∧ 7 ≤ r) ∨
        (5 ≤ r ∧ 7 ≤ p) ∨ (5 ≤ p ∧ 7 ≤ q) ∨ (5 ≤ q ∧ 7 ≤ p) := by omega
    rcases cases3 with h|h|h|h|h|h
    · exact bound p q r hpa h.1 h.2
    · rw [show p*q*r = p*r*q by ac_rfl]; exact bound p r q hpa h.1 h.2
    · rw [show p*q*r = q*p*r by ac_rfl]; exact bound q p r hqa h.1 h.2
    · rw [show p*q*r = q*r*p by ac_rfl]; exact bound q r p hqa h.1 h.2
    · rw [show p*q*r = r*p*q by ac_rfl]; exact bound r p q hra h.1 h.2
    · rw [show p*q*r = r*q*p by ac_rfl]; exact bound r q p hra h.1 h.2
  have cpq := (Nat.coprime_primes pp pq).mpr hpq
  have cpr := (Nat.coprime_primes pp pr).mpr hpr
  have cqr := (Nat.coprime_primes pq pr).mpr hqr
  have c := cpr.mul_left cqr
  obtain ⟨u,hu⟩ : p*q*r ∣ n :=
    c.mul_dvd_of_dvd_of_dvd (cpq.mul_dvd_of_dvd_of_dvd dp dq) dr
  have hlt : p*q*r*u < 2925 := by omega
  have hut : u < 28 := by
    by_contra! hlarge
    have : 2940 ≤ p*q*r*u := Nat.mul_le_mul low hlarge
    omega
  have huo : u % 2 = 1 := by
    by_contra hh
    have hd : 2 ∣ u := by omega
    have hd' : 2 ∣ n := hu.symm ▸ dvd_mul_of_dvd_right hd _
    omega
  have hu0 : 0 < u := by omega
  have hk2 : k = 2*(p*q*r*u) := by rw [hkn,hu]
  have hbad : u = 15 ∨ u = 21 := by
    by_cases hpu : p ∣ u
    · by_cases hqu : q ∣ u
      · exact twoDivide u p q hu0 hut huo pp pq hpa hqa hpq hpu hqu
      by_cases hru : r ∣ u
      · exact twoDivide u p r hu0 hut huo pp pr hpa hra hpr hpu hru
      exact (avoidPair k q r p u hk' (by rw [hk2]; ac_rfl) pq pr hqo hro cqr cpq.symm
        cpr.symm hqu hru).elim
    by_cases hqu : q ∣ u
    · by_cases hru : r ∣ u
      · exact twoDivide u q r hu0 hut huo pq pr hqa hra hqr hqu hru
      exact (avoidPair k p r q u hk' (by rw [hk2]; ac_rfl) pp pr hpo hro cpr cpq cqr.symm hpu hru).elim
    exact (avoidPair k p q r u hk' hk2 pp pq hpo hqo cpq cpr cqr hpu hqu).elim
  have he := prune u p q r hbad pp pq pr hpa hqa hra hpq hpr hqr hlt
  have ek : k = 3150 ∨ k = 4410 ∨ k = 4950 := by omega
  rcases ek with rfl|rfl|rfl
  · have hh : ArithmeticFunction.sigma 1 3150 % 4 = 2 := hk'.2.1
    exact (by decide +kernel : ¬ ArithmeticFunction.sigma 1 3150 % 4 = 2) hh
  · have hh : (ArithmeticFunction.sigma 1 4410).factorization 3 = 1 := hk'.2.2
    exact (by decide +kernel : ¬ (ArithmeticFunction.sigma 1 4410).factorization 3 = 1) hh
  · have hh : ArithmeticFunction.sigma 1 4950 % 4 = 2 := hk'.2.1
    exact (by decide +kernel : ¬ ArithmeticFunction.sigma 1 4950 % 4 = 2) hh

theorem sharp : InSeq 5850 ∧ 3 ≤ (5850 / 2 : ℕ).primeFactors.card := by
  unfold InSeq OMA.S_oeis_a351538.sigma
  decide +kernel

end OddTriple

theorem OMA.solution : OMA.R_oeis_a351538_R2_H2_R1_H2_R1.H1 := by
  intro k _ hhi hseq hc
  have := OddTriple.threshold k hseq hc
  omega
