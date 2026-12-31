import OMAReductions.R_oeis_a064709_R2_H3_R1_H1_R1

/-!
Prime powers adjacent to large 3-smooth numbers, with applications to
the five cofactors at offsets −4, ±2, ±3 in a hypothetical run.
The near_powers lemma below is taken from the upstream reduction
oeis-a064709.R3 (in a separate branch of the proof tree).
-/
namespace OMA.R_oeis_a064709_R2_H3_R1_H1_R1_H2_R1

-- Consecutive powers of two and three can be handled modulo eight.
-- In the square case the two factors differ by two, so they cannot
-- both be multiples of four.
lemma near_powers (a b : ℕ) (h : 2^a + 1 = 3^b ∨ 3^b + 1 = 2^a) :
    2^a ≤ 8 ∧ 3^b ≤ 9 := by
  by_cases ha : a < 3
  · have : (2 : ℕ)^a ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ha8 : 2^a % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (show 8 ∣ 2^a from pow_dvd_pow 2 (show 3 ≤ a by omega))
  have evenPow (k : ℕ) : 3^(2*k) ≡ 1 [MOD 8] := by
    rw [pow_mul]
    simpa only [one_pow] using (show (3 : ℕ)^2 ≡ 1 [MOD 8] by decide).pow k
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' b
  · have hm := evenPow k
    unfold Nat.ModEq at hm
    have e : 2^a + 1 = 3^(2*k) := by omega
    rw [Nat.mul_comm 2 k, pow_mul] at e
    let w : ℕ := 3^k
    change 2^a + 1 = w^2 at e
    have fac : (w - 1) * (w + 1) = 2^a := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, ← sq, ← e]
      omega
    have four {d : ℕ} (hd : d ∣ 2^a) (hbig : 2 < d) : 4 ∣ d := by
      obtain ⟨t, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      have ht : 2 ≤ t := by
        by_contra ht
        have : (2 : ℕ)^t ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact pow_dvd_pow 2 ht
    have hw : w ≤ 3 := by
      by_contra hw
      have h₁ := four (d := w - 1) (by rw [← fac]; exact Nat.dvd_mul_right _ _) (by omega)
      have h₂ := four (d := w + 1) (by rw [← fac]; exact Nat.dvd_mul_left _ _) (by omega)
      omega
    have : w^2 ≤ 3^2 := Nat.pow_le_pow_left hw 2
    omega
  · have hm := (evenPow k).mul_right 3
    rw [pow_succ] at h
    unfold Nat.ModEq at hm
    omega

lemma twoOrThree {d u v : ℕ} (hd : d ∣ 2^u*3^v) (h : d > 1) :
    2 ∣ d ∨ 3 ∣ d := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  rcases hp.dvd_mul.mp (hpd.trans hd) with hl | hr
  · have := hp.dvd_of_dvd_pow hl
    have := hp.two_le
    have : p = 2 := by have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hl); omega
    exact Or.inl (this ▸ hpd)
  · have hl := Nat.prime_three.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hr)
    exact Or.inr ((hl.resolve_left hp.ne_one) ▸ hpd)

lemma noConsecutive {k u v : ℕ} (hk : 9 < k) (he : k*(k+1) = 2^u*3^v) : False := by
  have ha : k ∣ 2^u*3^v := he ▸ Nat.dvd_mul_right _ _
  have hb : k+1 ∣ 2^u*3^v := he ▸ Nat.dvd_mul_left _ _
  have := twoOrThree ha (by omega)
  have := twoOrThree hb (by omega)
  have t {n : ℕ} (h : n ∣ 2^u*3^v) (hn : ¬3 ∣ n) : ∃ i, n = 2^i := by
    have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm.pow_right v
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hc.dvd_of_dvd_mul_right h)
    exact ⟨i, hi⟩
  have s {n : ℕ} (h : n ∣ 2^u*3^v) (hn : ¬2 ∣ n) : ∃ i, n = 3^i := by
    have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hn).symm.pow_right u
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (hc.dvd_of_dvd_mul_left h)
    exact ⟨i, hi⟩
  by_cases ht : 2 ∣ k
  · obtain ⟨i, hi⟩ := t ha (by omega)
    obtain ⟨j, hj⟩ := s hb (by omega)
    have := near_powers i j (by omega)
    omega
  · obtain ⟨i, hi⟩ := t hb (by omega)
    obtain ⟨j, hj⟩ := s ha (by omega)
    have := near_powers i j (by omega)
    omega

lemma large {u v : ℕ} (hu : 10 ≤ u) : 1024 ≤ 2^u*3^v := by
  simpa using Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
    (show 1 ≤ 3^v by exact Nat.one_le_pow _ _ (by decide))

lemma noSquare {u v x : ℕ} (hu : 10 ≤ u)
    (h : x^2 + 1 = 2^u*3^v ∨ x^2 = 2^u*3^v+1) : False := by
  have hbig := large (v := v) hu
  have hd : 4 ∣ 2^u*3^v := dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ u by omega)) _
  obtain ⟨k,hk|hk⟩ := Nat.even_or_odd' x
  · rw [hk,mul_pow] at h
    omega
  · have eq : x^2 = 4 * (k*(k+1)) + 1 := by rw [hk]; ring
    have hhi : 9 < k := by
      by_contra! hc
      have : x^2 ≤ 19^2 := Nat.pow_le_pow_left (by omega) _
      omega
    have hu' : 2^u*3^v = 4 * (2^(u-2)*3^v) := by
      rw [← mul_assoc, show (4 : ℕ) = 2^2 by decide, ← pow_add, show 2+(u-2)=u by omega]
    exact noConsecutive (u := u-2) (v := v) hhi (by omega)

lemma smallOdd {d u v : ℕ} (hd : d ∣ 2^u*3^v) (ho : ¬ 2 ∣ d) (hn : ¬ 9 ∣ d) :
    d ≤ 3 := by
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm.pow_right u
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (hc.dvd_of_dvd_mul_left hd)
  have hi : i ≤ 1 := by
    by_contra! h
    exact hn (pow_dvd_pow 3 (show 2 ≤ i by omega))
  exact Nat.pow_le_pow_right (by decide : 0 < 3) hi

lemma noCube {u v x : ℕ} (hu : 10 ≤ u)
    (h : x^3 + 1 = 2^u*3^v ∨ x^3 = 2^u*3^v+1) : False := by
  have hx : x > 2 := by
    by_contra! hc
    have := Nat.pow_le_pow_left hc 3
    have := large (v := v) hu
    omega
  have aux (z : ℕ) (hz : 0 < z) (hd : z*z+z+1 ∣ 2^u*3^v) : z ≤ 1 := by
    have h2 : ¬ 2 ∣ z*z+z+1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (z*z), Nat.mul_mod]
      have : z%2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases (z%2) <;> decide
    have h9 : ¬ 9 ∣ z*z+z+1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (z*z), Nat.mul_mod]
      have : z%9 < 9 := Nat.mod_lt _ (by decide)
      interval_cases (z%9) <;> decide
    have := smallOdd hd h2 h9
    nlinarith
  rcases h with h|h
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    have h' := aux z (by omega) (by rw [← h, Nat.succ_eq_add_one]; exact ⟨z+2, by ring⟩)
    omega
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    have h' := aux (z+1) (by omega) (by
      refine ⟨z, ?_⟩
      apply Nat.add_right_cancel (m := 1)
      rw [← h, Nat.succ_eq_add_one]
      ring)
    omega

/-- If a large multiple of 1024 with no prime divisors besides 2 and 3
is adjacent to a perfect power, its exponent must be one. -/
lemma exponentOne {u v x e : ℕ} (hu : 10 ≤ u) (hx : 1 < x)
    (h : x^e + 1 = 2^u*3^v ∨ x^e = 2^u*3^v+1) : e = 1 := by
  have h2 : ¬ 2 ∣ e := by
    rintro ⟨k,rfl⟩
    rw [mul_comm 2 k, pow_mul] at h
    exact noSquare hu h
  have h3 : ¬ 3 ∣ e := by
    rintro ⟨k,rfl⟩
    rw [mul_comm 3 k, pow_mul] at h
    exact noCube hu h
  let M := 2^u*3^v
  have hM : 1024 ≤ M := large hu
  change x^e + 1 = M ∨ x^e = M+1 at h
  have hc : e.Coprime M.totient := by
    have h2' := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    have h3' := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    have hd := Nat.totient_dvd_of_dvd (show M ∣ 2^u*3^(v+1) from
      Nat.mul_dvd_mul_left _ (pow_dvd_pow 3 (by omega)))
    apply Nat.Coprime.of_dvd_right hd
    rw [Nat.totient_mul (((by decide : Nat.Coprime 2 3).pow_left u).pow_right (v+1)),
        Nat.totient_prime_pow Nat.prime_two (show 0 < u by omega),
        Nat.totient_prime_pow Nat.prime_three (by omega)]
    exact ((h2'.pow_right _).mul_right (by simp)).mul_right ((h3'.pow_right _).mul_right h2')
  have hsq : (x^2)^e ≡ 1 [MOD M] := by
    rw [← pow_mul, mul_comm, pow_mul]
    rcases h with h|h
    · have hp : x^e > 0 := by omega
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' (by nlinarith)).mpr
      obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [hz, Nat.succ_eq_add_one] at h ⊢
      refine ⟨z, ?_⟩
      rw [← h]
      apply Nat.sub_eq_of_eq_add (by ring)
    · rw [h]
      simpa using ((show M+1 ≡ 1 [MOD M] by simp [Nat.ModEq]).pow 2)
  have cop : (x^2).Coprime M := by
    have hc' : ((x^2)^e).Coprime M := by
      rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec, show (x^2)^e % M = 1 % M from hsq]
      simp [Nat.mod_eq_of_lt (show 1 < M by omega)]
    exact (Nat.Coprime.of_dvd_right (dvd_pow_self _ (show e ≠ 0 by omega)) hc'.symm).symm
  have z (t : ℕ) (ht : (x^2)^t ≡ 1 [MOD M]) : ((x^2 : ℕ) : ZMod M)^t = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  have hz := pow_gcd_eq_one.mpr ⟨z e hsq, z _ (Nat.ModEq.pow_totient cop)⟩
  rw [hc.gcd_eq_one, pow_one] at hz
  have hmod := (ZMod.natCast_eq_natCast_iff (x^2) 1 M).mp (by simpa using hz)
  by_contra hne
  have hlow := Nat.pow_le_pow_right (show x > 0 by omega) (show 3 ≤ e by omega)
  have hsmall : x^2 < M := by
    have hle : x^3 ≤ M+1 := by omega
    have hy : 2^2 ≤ x^2 := Nat.pow_le_pow_left hx _
    nlinarith [Nat.mul_le_mul_left (x^2) hx]
  have := hmod.eq_of_lt_of_lt hsmall (by omega)
  nlinarith

/-- In c * t the prime factors of c consist of a single prime d.
If this product has exactly two distinct prime factors, the large
3-smooth neighbour t must itself be prime. -/
lemma cofactorPrime {c d t u v : ℕ} (hc : c.primeFactors = {d})
    (hc0 : c ≠ 0) (ht : ¬ d ∣ t) (hu : 10 ≤ u)
    (he : t + 1 = 2^u*3^v ∨ t = 2^u*3^v+1) (h : (c*t).primeFactors.card = 2) :
    t.Prime := by
  have hbig := large (v := v) hu
  have ht0 : t ≠ 0 := by omega
  rw [Nat.primeFactors_mul hc0 ht0, hc, Finset.singleton_union, Finset.card_insert_of_notMem
    (by simp [Nat.mem_primeFactors,ht])] at h
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show t.primeFactors.card = 1 by omega)
  have hx' : x ∈ t.primeFactors := by simp [hx]
  have hxP := (Nat.mem_primeFactors.mp hx').1
  have ht' := Nat.eq_prime_pow_of_unique_prime_dvd (p := x) ht0 (by
    intro p hp hp'
    have : p ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hp',ht0⟩
    simpa [hx] using this)
  rw [ht'] at he
  rw [ht', exponentOne hu hxP.one_lt he, pow_one]
  exact hxP

lemma huge {u v : ℕ} (hu : 16 ≤ u) : 65536 ≤ 2^u*3^v := by
  simpa using Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
    (show 1 ≤ 3^v by exact Nat.one_le_pow _ _ (by decide))

lemma period {x m T : ℕ} (hx : x^T ≡ 1 [MOD m]) (b : ℕ) :
    x^b ≡ x^(b%T) [MOD m] := by
  have h := (hx.pow (b/T)).mul_left (x^(b%T))
  rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at h

lemma oddPow (a : ℕ) (ha : a%2=1) : 2^a % 3 = 2 := by
  have := period (show 2^2 ≡ 1 [MOD 3] by decide) a
  rw [ha] at this
  exact this

lemma avoidOne {a : ℕ} (ha : 150 < a) (ha' : a ≤ 300) (ha₁ : a % 12 = 1)
    (m2 : (2^(a-1)*3^1 - 1).Prime) (p2 : (2^(a-1)*3^1 + 1).Prime)
    (m4 : (2^(a-2)*3^1 - 1).Prime) (m3 : (2^a*3^(1-1) - 1).Prime) : False := by
  have h₂ := huge (v := 1) (u := a-1) (by omega)
  have h₃ := huge (v := 1-1) (u := a) (by omega)
  have h₄ := huge (v := 1) (u := a-2) (by omega)
  have aux {n p : ℕ} (h : n.Prime) (h' : 50000 < n) (hp : 1 < p)
      (hs : p ≤ 50000) (hd : p ∣ n) : False := by
    rcases h.eq_one_or_self_of_dvd _ hd with e|e <;> omega
  have ha'' : a=157 ∨ a=169 ∨ a=181 ∨ a=193 ∨ a=205 ∨ a=217 ∨
      a=229 ∨ a=241 ∨ a=253 ∨ a=265 ∨ a=277 ∨ a=289 := by omega
  rcases ha'' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact aux (p := 439) p2 (by omega) (by decide) (by decide) (by decide)
  · exact aux (p := 19) m4 (by omega) (by decide) (by decide) (by decide)
  · exact aux (p := 23) m4 (by omega) (by decide) (by decide) (by decide)
  · exact aux (p := 11) m2 (by omega) (by decide) (by decide) (by decide)
  · exact aux (p := 19) m4 (by omega) (by decide) (by decide) (by decide)
  · exact aux (p := 127) m3 (by omega) (by decide) (by decide) (by decide)
  · exact aux (p := 49741) p2 (by omega) (by decide) (by decide) (by decide)
  · exact aux (p := 19) m4 (by omega) (by decide) (by decide) (by decide)
  · exact aux (p := 11) m2 (by omega) (by decide) (by decide) (by decide)
  · exact aux (p := 31) m3 (by omega) (by decide) (by decide) (by decide +kernel)
  · exact aux (p := 19) m4 (by omega) (by decide) (by decide) (by decide +kernel)
  · exact aux (p := 431) m2 (by omega) (by decide) (by decide) (by decide +kernel)

lemma pairSieve {x p r : ℕ} (hl : 65536 ≤ x) (hm : (x-1).Prime) (hp : (x+1).Prime)
    (h₁ : 1 < p) (h₂ : p ≤ 50000) (hx : x ≡ r [MOD p])
    (hr : r ≡ 1 [MOD p] ∨ r+1 ≡ 0 [MOD p]) : False := by
  rcases hr with hr|hr
  · have hd := (Nat.modEq_iff_dvd' (show 1 ≤ x by omega)).mp (hx.trans hr).symm
    rcases hm.eq_one_or_self_of_dvd p hd with h|h <;> omega
  · have hd := Nat.modEq_zero_iff_dvd.mp ((hx.add_right 1).trans hr)
    rcases hp.eq_one_or_self_of_dvd p hd with h|h <;> omega

/-- 17 covers half the b classes and 193 covers the other half.
41 alone covers the second family. -/
lemma sixClasses {a b : ℕ} (ha : 150 < a) (hb : b%12=7)
    (m2 : (2^(a-1)*3^b - 1).Prime) (p2 : (2^(a-1)*3^b + 1).Prime)
    (m3 : (2^a*3^(b-1) - 1).Prime) (p3 : (2^a*3^(b-1) + 1).Prime) :
    a%48 ≠ 19 ∧ a%60 ≠ 55 := by
  have h₂ := huge (v := b) (u := a-1) (by omega)
  have h₃ := huge (v := b-1) (u := a) (by omega)
  constructor
  · intro hh
    have ha₁ : a%8=3 := by omega
    have h17 := (period (show 2^8 ≡ 1 [MOD 17] by decide) a).mul
      (period (show 3^48 ≡ 1 [MOD 17] by decide) (b-1))
    rw [ha₁] at h17
    have h193 := (period (show 2^96 ≡ 1 [MOD 193] by decide) (a-1)).mul
      (period (show 3^48 ≡ 1 [MOD 193] by decide) b)
    have tests : (b-1)%48=6 ∨ (b-1)%48=30 ∨ (b%48=19 ∨ b%48=43) := by omega
    rcases tests with he|he|he
    · rw [he] at h17
      exact pairSieve h₃ m3 p3 (by decide) (by decide) h17 (by decide)
    · rw [he] at h17
      exact pairSieve h₃ m3 p3 (by decide) (by decide) h17 (by decide)
    · have he' : (a-1)%96=18 ∨ (a-1)%96=66 := by omega
      rcases he with h|h <;> rcases he' with g|g <;>
        rw [h,g] at h193 <;>
        exact pairSieve h₂ m2 p2 (by decide) (by decide) h193 (by decide)
  · intro hh
    have ha₁ : a%20=15 := by omega
    have h41 := (period (show 2^20 ≡ 1 [MOD 41] by decide) a).mul
      (period (show 3^24 ≡ 1 [MOD 41] by decide) (b-1))
    have he : (b-1)%24=6 ∨ (b-1)%24=18 := by omega
    rcases he with h|h <;> rw [ha₁,h] at h41 <;>
      exact pairSieve h₃ m3 p3 (by decide) (by decide) h41 (by decide)

/-- Remaining simultaneous primality and factor-count conditions when b ≡ 1 mod 12. -/
def H1 : Prop :=
  ∀ a b : ℕ, 150 < a → a ≤ 300 → a%12=1 → b%12=1 → 13 ≤ b →
    (2^(a-2)*3^b-1).Prime → (2^(a-1)*3^b-1).Prime → (2^(a-1)*3^b+1).Prime →
    (2^a*3^(b-1)-1).Prime → (2^a*3^(b-1)+1).Prime →
    (2^a*3^b-5).primeFactors.card = 2 → (2^a*3^b-1).primeFactors.card = 2 →
    (2^a*3^b+1).primeFactors.card = 2 → False

/-- The other family has only seven possible values of a. -/
def H2 : Prop :=
  ∀ a b : ℕ, (a=151 ∨ a=187 ∨ a=199 ∨ a=223 ∨ a=247 ∨ a=271 ∨ a=283) →
    b%12=7 →
    (2^(a-2)*3^b-1).Prime → (2^(a-1)*3^b-1).Prime → (2^(a-1)*3^b+1).Prime →
    (2^a*3^(b-1)-1).Prime → (2^a*3^(b-1)+1).Prime →
    (2^a*3^b-5).primeFactors.card = 2 → (2^a*3^b-1).primeFactors.card = 2 →
    (2^a*3^b+1).primeFactors.card = 2 → False

theorem main : H1 → H2 → OMA.R_oeis_a064709_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 a b ha ha' he hr hN
  by_contra! run
  have hb : 1 ≤ b := by omega
  have n₂ : 2^a*3^b = 2*(2^(a-1)*3^b) := by
    rw [← mul_assoc, ← pow_succ', show a-1+1=a by omega]
  have n₄ : 2^a*3^b = 4*(2^(a-2)*3^b) := by
    rw [← mul_assoc, show (4 : ℕ) = 2^2 by decide, ← pow_add, show 2+(a-2)=a by omega]
  have n₃ : 2^a*3^b = 3*(2^a*3^(b-1)) := by
    rw [mul_left_comm, ← pow_succ', show b-1+1=b by omega]
  have e₂ : 2 ∣ 2^(a-1)*3^b := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have e₄ : 2 ∣ 2^(a-2)*3^b := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have e₃ : b ≠ 1 → 3 ∣ 2^a*3^(b-1) := by
    intro h
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have em : ¬ 3 ∣ (2^a*3^(b-1)-1) := by
    by_cases hb' : b=1
    · rw [hb', Nat.sub_self, pow_zero, mul_one]
      have := oddPow a (by omega)
      have hpos : 0 < 2^a := by positivity
      omega
    · have := e₃ hb'
      omega
  have good (x : ℕ) (lo : 2^a*3^b ≤ x+5) (hi : x ≤ 2^a*3^b+3) :
      x.primeFactors.card = 2 := by
    have := run (x-(2^a*3^b-5)) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at this
  have pm₄ : (2^(a-2)*3^b-1).Prime :=
    cofactorPrime (c:=4) (d:=2) (Nat.primeFactors_prime_pow (k:=2) (by decide) Nat.prime_two) (by decide) (by omega)
      (show 10 ≤ a-2 by omega) (v := b) (Or.inl (by omega)) (good _ (by omega) (by omega))
  have pm₂ : (2^(a-1)*3^b-1).Prime :=
    cofactorPrime Nat.prime_two.primeFactors (by decide) (by omega)
      (show 10 ≤ a-1 by omega) (v := b) (Or.inl (by omega)) (good _ (by omega) (by omega))
  have pp₂ : (2^(a-1)*3^b+1).Prime :=
    cofactorPrime Nat.prime_two.primeFactors (by decide) (by omega)
      (show 10 ≤ a-1 by omega) (v := b) (Or.inr rfl) (good _ (by omega) (by omega))
  have pm₃ : (2^a*3^(b-1)-1).Prime :=
    cofactorPrime Nat.prime_three.primeFactors (by decide) em
      (show 10 ≤ a by omega) (v := b-1) (Or.inl (by omega)) (good _ (by omega) (by omega))
  have hne : b ≠ 1 := by
    rintro rfl
    exact avoidOne ha ha' (by omega) pm₂ pp₂ pm₄ pm₃
  have := e₃ hne
  have pp₃ : (2^a*3^(b-1)+1).Prime :=
    cofactorPrime Nat.prime_three.primeFactors (by decide) (by omega)
      (show 10 ≤ a by omega) (v := b-1) (Or.inr rfl) (good _ (by omega) (by omega))
  rcases hr with hr|hr
  · exact h1 a b ha ha' hr (by omega) (by omega) pm₄ pm₂ pp₂ pm₃ pp₃
      (good _ (by omega) (by omega)) (good _ (by omega) (by omega)) (good _ (by omega) (by omega))
  · have hv : b%12=7 := by omega
    obtain ⟨hs,ht⟩ := sixClasses ha hv pm₂ pp₂ pm₃ pp₃
    have left : a=151 ∨ a=187 ∨ a=199 ∨ a=223 ∨ a=247 ∨ a=271 ∨ a=283 := by
      clear * - ha ha' hr hs ht
      omega
    exact h2 a b left hv pm₄ pm₂ pp₂ pm₃ pp₃
      (good _ (by omega) (by omega)) (good _ (by omega) (by omega)) (good _ (by omega) (by omega))

end OMA.R_oeis_a064709_R2_H3_R1_H1_R1_H2_R1
