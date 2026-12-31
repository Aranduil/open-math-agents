import OMAReductions.R_oeis_a114887_R1_H2_R1
import Mathlib

open Finset ArithmeticFunction OMA.S_oeis_a114887
open scoped ArithmeticFunction.sigma

/-!
For an even multiperfect number with exactly three distinct primes and
multiplier different from two, the geometric sum bounds force multiplier
three and support {2, 3, q}. A geometric sum with base at least two and
prime divisors confined to {2, 3} has at most two terms. Applying this to
the q-part forces its exponent to equal one. The sums for 2 and 3 cannot
both absorb a factor q, so at least one further exponent equals one.
These restrictions give the uniform bound 864 without the additional
hypothesis on the sum of the prime divisors.
-/

namespace ThreeSupportE

def g (q k : ℕ) : ℕ := ∑ i ∈ range k, q^i

theorem geq {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    g q k * (q-1) + 1 = q^k := by
  obtain ⟨x,h⟩ := Nat.exists_eq_add_of_le hq
  rw [h, Nat.add_sub_cancel_left]
  unfold g
  rw [add_comm 1 x]
  exact geom_sum_mul_add x k

theorem succ (q k : ℕ) : g q (k+1) = g q k + q^k := by
  exact Finset.sum_range_succ _ _

theorem gdvd {q i j : ℕ} (h : i ∣ j) : g q i ∣ g q j := by
  obtain ⟨r,rfl⟩ := h
  induction r with
  | zero => simp [g]
  | succ r ih =>
    rw [Nat.mul_succ]
    unfold g at *
    rw [Finset.sum_range_add]
    simp_rw [pow_add, ← Finset.mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

theorem small {d p a : ℕ} (hp : p.Prime) (hd : d ∣ p^a) (h : ¬ p^2 ∣ d) :
    d ≤ p := by
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hi : i < 2 := by by_contra! hi; exact h (Nat.pow_dvd_pow p hi)
  interval_cases i <;> simp [hp.one_le]

theorem no3 {q a b : ℕ} (hq : 2 ≤ q) (h : g q 3 ∣ 2^a * 3^b) : False := by
  let d := 1 + q + q^2
  have he : g q 3 = d := by simp [g, Finset.sum_range_succ, d]
  rw [he] at h
  have two : ¬ 2 ∣ d := by
    rw [Nat.dvd_iff_mod_eq_zero]
    unfold d
    rw [Nat.add_mod, Nat.add_mod 1, Nat.pow_mod]
    have := Nat.mod_lt q (by decide : 0 < 2)
    interval_cases q % 2 <;> decide
  have nine : ¬ 3^2 ∣ d := by
    rw [Nat.dvd_iff_mod_eq_zero]
    unfold d
    rw [Nat.add_mod, Nat.add_mod 1, Nat.pow_mod]
    have := Nat.mod_lt q (by decide : 0 < 3^2)
    interval_cases q % (3^2) <;> decide
  have hd := ((Nat.prime_two.coprime_iff_not_dvd.mpr two).symm.pow_right a).dvd_of_dvd_mul_left h
  have hs := small Nat.prime_three hd nine
  unfold d at hs
  nlinarith

theorem no4 {q a b : ℕ} (hq : 2 ≤ q) (h : g q 4 ∣ 2^a * 3^b) : False := by
  let d := 1 + q^2
  have hd : d ∣ 2^a * 3^b := by
    apply dvd_trans _ h
    refine ⟨1+q, ?_⟩
    simp [g, Finset.sum_range_succ, d]
    ring
  have three : ¬ 3 ∣ d := by
    rw [Nat.dvd_iff_mod_eq_zero]
    unfold d
    rw [Nat.add_mod, Nat.pow_mod]
    have := Nat.mod_lt q (by decide : 0 < 3)
    interval_cases q % 3 <;> decide
  have four : ¬ 2^2 ∣ d := by
    rw [Nat.dvd_iff_mod_eq_zero]
    unfold d
    rw [Nat.add_mod, Nat.pow_mod]
    have := Nat.mod_lt q (by decide : 0 < 2^2)
    interval_cases q % (2^2) <;> decide
  have hp := ((Nat.prime_three.coprime_iff_not_dvd.mpr three).symm.pow_right b).dvd_of_dvd_mul_right hd
  have hs := small Nat.prime_two hp four
  unfold d at hs
  nlinarith

theorem gone {q k p : ℕ} (h : q % p = 1 % p) : g q k ≡ k [MOD p] := by
  have he : q ≡ 1 [MOD p] := h
  have hl : g q k ≡ ∑ i ∈ range k, (1 : ℕ)^i [MOD p] :=
    Nat.ModEq.sum (fun i _ => he.pow i)
  simpa using hl

theorem gprime {q k p : ℕ} (hq : 2 ≤ q) (hk : 0 < k) (hp : p.Prime)
    (hd : p ∣ g q k) : ¬ p ∣ q := by
  intro h
  have h1 : p ∣ q^k := dvd_pow h hk.ne'
  rw [← geq (by omega : 1 ≤ q) k] at h1
  have h2 := Nat.dvd_sub h1 (dvd_mul_of_dvd_left hd (q-1))
  exact hp.not_dvd_one (by simpa using h2)

theorem noOdd {q d a b : ℕ} (hq : 2 ≤ q) (hd : 1 < d) (odd : ¬ 2 ∣ d)
    (ht : ¬ 3 ∣ d) (h : g q d ∣ 2^a * 3^b) : False := by
  have n2 : ¬ 2 ∣ g q d := by
    intro he
    have hh := gprime hq (by omega) Nat.prime_two he
    exact odd (((gone (q:=q) (k:=d) (p:=2) (by omega)).dvd_iff (dvd_refl _)).mp he)
  have n3 : ¬ 3 ∣ g q d := by
    intro he
    have hh := gprime hq (by omega) Nat.prime_three he
    by_cases hr : q % 3 = 1
    · exact ht (((gone (q:=q) (k:=d) (p:=3) hr).dvd_iff (dvd_refl _)).mp he)
    have hq2 : q ≡ 2 [MOD 3] := by show q % 3 = 2; omega
    have hpow : q^d ≡ 2 [MOD 3] := by
      have hs : q^2 ≡ 1 [MOD 3] := (hq2.pow 2).trans (by decide)
      rw [show d = 2*(d/2)+1 by omega, pow_succ, pow_mul]
      simpa using (hs.pow (d/2)).mul hq2
    have eq : q^d % 3 = 2 := hpow
    rw [← geq (by omega : 1 ≤ q) d] at eq
    have := dvd_mul_of_dvd_left he (q-1)
    omega
  have cp := ((Nat.prime_two.coprime_iff_not_dvd.mpr n2).symm.pow_right a).mul_right
    ((Nat.prime_three.coprime_iff_not_dvd.mpr n3).symm.pow_right b)
  have he := cp.eq_one_of_dvd h
  have hl : q^1 ≤ g q d := single_le_sum (f:=fun i => q^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hd)
  rw [pow_one, he] at hl
  omega

theorem smooth {q k a b : ℕ} (hq : 2 ≤ q) (h : g q k ∣ 2^a * 3^b) : k ≤ 2 := by
  by_contra! hk
  have h3 : ¬ 3 ∣ k := fun hd => no3 hq ((gdvd hd).trans h)
  have h4 : ¬ 4 ∣ k := fun hd => no4 hq ((gdvd hd).trans h)
  by_cases h2 : 2 ∣ k
  · obtain ⟨d,rfl⟩ := h2
    exact noOdd hq (by omega : 1 < d) (by omega) (by omega) ((gdvd (dvd_mul_left d 2)).trans h)
  · exact noOdd hq (by omega : 1 < k) h2 h3 h

theorem ltg {q a : ℕ} (ha : 0 < a) : q^a < g q (a+1) := by
  have hp : q^0 ≤ g q a := single_le_sum (f:=fun i => q^i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr ha)
  rw [pow_zero] at hp
  rw [succ]
  omega

theorem upper {q r a : ℕ} (hr : 2 ≤ r) (hq : r ≤ q) (ha : 0 < a) :
    (r-1) * g q (a+1) < r * q^a := by
  have h := geq (show 1 ≤ q by omega) (a+1)
  rw [pow_succ] at h
  have hl := ltg (q:=q) ha
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ r)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hq
  subst q
  subst r
  rw [show 1+x+y-1 = x+y by omega] at h
  rw [Nat.add_sub_cancel_left]
  nlinarith

theorem ratio {p q a b c k r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : 2 ≤ r) (hp : r ≤ p) (hq : r+1 ≤ q)
    (h : g 2 (a+1) * g p (b+1) * g q (c+1) = k * (2^a * p^b * q^c)) :
    (r-1)*r*k < 2*r*(r+1) := by
  have h₂ : g 2 (a+1) < 2*2^a := by simpa using upper (q:=2) (by decide : 2 ≤ 2) le_rfl ha
  have hp' := upper hr hp hb
  have hq' := upper (by omega : 2 ≤ r+1) hq hc
  rw [Nat.add_sub_cancel] at hq'
  have hmul := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h₂ hp') hq'
  suffices (r-1)*r*k*(2^a*p^b*q^c) < 2*r*(r+1)*(2^a*p^b*q^c) from Nat.lt_of_mul_lt_mul_right this
  calc
    _ = g 2 (a+1) * ((r-1) * g p (b+1)) * (r * g q (c+1)) := by
      rw [show (r-1)*r*k*(2^a*p^b*q^c) = (r-1)*r*(k*(2^a*p^b*q^c)) by ring, ← h]
      ring
    _ < _ := hmul
    _ = _ := by ring

theorem extract {p q a b c k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : p.Prime) (hp2 : 2 < p) (hq : p < q)
    (hne : k ≠ 2) (h : g 2 (a+1) * g p (b+1) * g q (c+1) = k * (2^a * p^b * q^c)) :
    k = 3 ∧ p = 3 := by
  have hh := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (ltg (q:=2) ha) (ltg (q:=p) hb)) (ltg (q:=q) hc)
  rw [h] at hh
  have hlo : 1 < k := by
    by_contra! hk
    have := Nat.mul_le_mul_right (2^a*p^b*q^c) hk
    rw [one_mul] at this
    omega
  have hu := ratio ha hb hc (by decide : 2 ≤ 3) hp2 (by omega) h
  have hodd := (hp.eq_two_or_odd).resolve_left (by omega)
  have hh5 : p < 5 := by
    by_contra! hp5
    have := ratio ha hb hc (by decide : 2 ≤ 5) hp5 (by omega) h
    omega
  constructor <;> omega

theorem exponent {a b c q : ℕ} (hc : 0 < c) (hq : q.Prime)
    (h : g 2 (a+1) * g 3 (b+1) * g q (c+1) = 3 * (2^a * 3^b * q^c)) : c = 1 := by
  have cp : q.Coprime (g q (c+1)) := hq.coprime_iff_not_dvd.mpr
    (fun hd => gprime hq.two_le (by omega) hq hd (dvd_refl _))
  have hd : g q (c+1) ∣ 2^a * 3^(b+1) * q^c := by
    rw [show 2^a * 3^(b+1) * q^c = 3 * (2^a * 3^b * q^c) by ring, ← h]
    exact dvd_mul_left _ _
  have ht := smooth hq.two_le ((cp.symm.pow_right c).dvd_of_dvd_mul_right hd)
  omega

theorem either {a b q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hq : q.Prime) (h3 : 3 < q)
    (h : g 2 (a+1) * g 3 (b+1) * (q+1) = 3 * (2^a * 3^b * q)) : a = 1 ∨ b = 1 := by
  have he : g 2 (a+1) * g 3 (b+1) * (q+1) = 2^a * 3^(b+1) * q := by rw [h]; ring
  by_contra! hne
  have hA : q ∣ g 2 (a+1) := by
    by_contra hn
    have hd : g 2 (a+1) ∣ 2^a * 3^(b+1) * q := by rw [← he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have := smooth (by decide : 2 ≤ 2) ((hq.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_right hd)
    omega
  have hB : q ∣ g 3 (b+1) := by
    by_contra hn
    have hd : g 3 (b+1) ∣ 2^a * 3^(b+1) * q := by rw [← he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have := smooth (by decide : 2 ≤ 3) ((hq.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_right hd)
    omega
  have hd : q*q ∣ 2^a * 3^(b+1) * q := by
    rw [← he]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hA hB) _
  have hq' := Nat.dvd_of_mul_dvd_mul_right hq.pos hd
  have h2 := (Nat.coprime_primes hq Nat.prime_two).mpr (by omega)
  have h3' := (Nat.coprime_primes hq Nat.prime_three).mpr (by omega)
  exact hq.ne_one (((h2.pow_right a).mul_right (h3'.pow_right (b+1))).eq_one_of_dvd hq')

theorem bound {a b q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hq : q.Prime) (h3 : 3 < q)
    (h : g 2 (a+1) * g 3 (b+1) * (q+1) = 3 * (2^a * 3^b * q)) :
    2^a * 3^b * q ≤ 864 := by
  rcases either ha hb hq h3 h with ha' | hb'
  · subst a
    have u := upper (q:=3) (by decide : 2 ≤ 3) le_rfl hb
    have hmul := Nat.mul_lt_mul_of_pos_right u (Nat.succ_pos q)
    rw [show g 2 (1+1) = 3 by decide, pow_one] at h
    have hq4 := Nat.mul_le_mul_left (3^b) (show 4 ≤ q by omega)
    norm_num at hmul
    nlinarith
  · subst b
    have u : g 2 (a+1) < 2*2^a := by simpa using upper (q:=2) (by decide : 2 ≤ 2) le_rfl ha
    rw [show g 3 (1+1) = 4 by decide, pow_one] at h
    have hq8 : q ≤ 8 := by
      by_contra! hbad
      have hmul := Nat.mul_lt_mul_of_pos_right u (Nat.succ_pos q)
      have hq9 := Nat.mul_le_mul_left (2^a) (show 9 ≤ q by omega)
      nlinarith
    have cp : Nat.Coprime 2 (g 2 (a+1)) := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun hd => gprime (by decide : 2 ≤ 2) (by omega) Nat.prime_two hd (dvd_refl _))
    have hd : 2^a ∣ g 2 (a+1) * (4 * (q+1)) := by
      rw [← mul_assoc,h]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have hsmall := Nat.le_of_dvd (by positivity) ((cp.pow_left a).dvd_of_dvd_mul_left hd)
    rw [pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right 3 (by omega : 2^a ≤ 36)) hq8)

theorem g2 (q : ℕ) : g q 2 = q + 1 := by
  simp [g, Finset.sum_range_succ, add_comm]

theorem prod_g {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hpq : p < q) :
    σ 1 (2^a * p^b * q^c) = g 2 (a+1) * g p (b+1) * g q (c+1) := by
  have h2p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.ne
  have h2q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have hpq' := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hab : Nat.Coprime (2^a) (p^b) := (h2p.pow_left a).pow_right b
  have hc : Nat.Coprime (2^a * p^b) (q^c) :=
    ((h2q.pow_left a).mul_left (hpq'.pow_left b)).pow_right c
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,
    isMultiplicative_sigma.map_mul_of_coprime hab, sigma_apply_prime_pow Nat.prime_two,
    sigma_apply_prime_pow hp, sigma_apply_prime_pow hq]
  simp [g]

theorem supportBound {n p q : ℕ} (hn : 0 < n) (hp2 : 2 < p) (hpq : p < q)
    (hs : n.primeFactors = {2,p,q}) (hne : σ 1 n ≠ 2*n) (hm : IsMultiperfect n) :
    n ≤ 864 := by
  obtain ⟨k,hk⟩ := hm
  have hk2 : k ≠ 2 := by rintro rfl; exact hne hk
  obtain ⟨hp,hdp,_⟩ := Nat.mem_primeFactors.mp (show p ∈ n.primeFactors by simp [hs])
  obtain ⟨hq,hdq,_⟩ := Nat.mem_primeFactors.mp (show q ∈ n.primeFactors by simp [hs])
  have hd2 := (Nat.mem_primeFactors.mp (show 2 ∈ n.primeFactors by simp [hs])).2.1
  have ha := Nat.prime_two.factorization_pos_of_dvd hn.ne' hd2
  have hb := hp.factorization_pos_of_dvd hn.ne' hdp
  have hc := hq.factorization_pos_of_dvd hn.ne' hdq
  have eq := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [hs, prod_insert (by simp; omega), prod_insert (by simp; omega), prod_singleton,
    ← mul_assoc] at eq
  rw [eq, prod_g hp hq hp2 hpq] at hk
  obtain ⟨rfl,rfl⟩ := extract ha hb hc hp hp2 hpq hk2 hk
  have e := exponent hc hq hk
  rw [e, pow_one, g2] at hk
  rw [eq, e, pow_one]
  exact bound ha hb hq hpq hk

end ThreeSupportE

theorem OMA.solution : OMA.R_oeis_a114887_R1_H2_R1.H1 := by
  apply (Set.finite_Iic 864).subset
  rintro n ⟨_, _, hne, ⟨hn, hm, _⟩, p, q, hp, hq, hs, _⟩
  exact ThreeSupportE.supportBound hn hp hq hs hne hm
