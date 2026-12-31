import OMAStatements.S_wp_sister_beiter_conjecture

-- Source: https://github.com/jorisesch/math/tree/main/lean/Math/NumberTheory/Cyclotomic/TernaryTwoThirds
-- Source: Juran, Moree, Riekert, Schmitz and Völlmecke, arXiv:2304.09250
-- Credit: CydeWeys, PR 170262, for the prime-power case and the repeated-prime case split.
-- Modified from the accepted proof. The strict case now uses the Juran et al.
-- argument. The binary estimate is shared with the repeated-prime proof.
open Polynomial Finset
open OMA.S_wp_sister_beiter_conjecture

namespace OMA.S_wp_sister_beiter_conjecture_Proof


/-! # Coefficients of ternary cyclotomic polynomials

Bricks B1–B7: product identities, Lam–Leung, the ternary coefficient formula, Bzdęga's bound,
the Zhao–Zhang χ form, the Dirichlet reduction to the chain case, and Lemmas 3.2, 3.3, 3.8.
-/

open Polynomial Finset


/-- Divisors of a product of two distinct primes. -/
lemma dt_divisors_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p * q).divisors = {1, p, q, p * q} := by
  ext d
  simp only [Nat.mem_divisors, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hd, _⟩
    rcases (Nat.dvd_mul.mp hd) with ⟨a, b, ha, hb, rfl⟩
    rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
      rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨one_dvd _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
    · exact ⟨dvd_mul_right _ _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
    · exact ⟨dvd_mul_left _ _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
    · exact ⟨dvd_rfl, mul_ne_zero hp.ne_zero hq.ne_zero⟩

/-- Φ_pq · (X^p − 1)(X^q − 1) = (X^pq − 1)(X − 1). -/
lemma dt_cyclotomic_pq_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (R : Type*)
    [CommRing R] :
    cyclotomic (p * q) R * ((X ^ p - 1) * (X ^ q - 1)) = (X ^ (p * q) - 1) * (X - 1) := by
  have h1p : (1 : ℕ) ≠ p := hp.one_lt.ne
  have h1q : (1 : ℕ) ≠ q := hq.one_lt.ne
  have hp2 : p ≠ p * q := by
    intro h; have := hq.one_lt; nlinarith [hp.pos, Nat.eq_of_mul_eq_mul_left hp.pos (h.symm.trans (mul_one p).symm)]
  have hq2 : q ≠ p * q := by
    intro h; have := hp.one_lt
    have : q * 1 = q * p := by rw [mul_one, mul_comm]; exact h
    have := Nat.eq_of_mul_eq_mul_left hq.pos this; omega
  have h1pq : (1 : ℕ) ≠ p * q := by
    have := Nat.mul_le_mul hp.two_le hq.two_le; omega
  have hpqn : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have e1 : (X : R[X]) ^ (p * q) - 1
      = cyclotomic 1 R * (cyclotomic p R * (cyclotomic q R * cyclotomic (p * q) R)) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hpqn, dt_divisors_mul_primes hp hq hpq,
      Finset.prod_insert (by simp [h1p, h1q, h1pq]),
      Finset.prod_insert (by simp [hpq, hp2]),
      Finset.prod_insert (by simp [hq2]), Finset.prod_singleton]
  have e2 : (X : R[X]) ^ p - 1 = cyclotomic 1 R * cyclotomic p R := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hp.pos, hp.divisors,
      Finset.prod_insert (by simp [h1p]), Finset.prod_singleton]
  have e3 : (X : R[X]) ^ q - 1 = cyclotomic 1 R * cyclotomic q R := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hq.pos, hq.divisors,
      Finset.prod_insert (by simp [h1q]), Finset.prod_singleton]
  rw [e1, e2, e3, cyclotomic_one]
  ring

/-- Brick 1: Φ_pqr · (X^pq − 1)(X − 1) = Φ_pq(X^r) · (X^p − 1)(X^q − 1). -/
theorem dt_cyclotomic_pqr_identity {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (R : Type*) [CommRing R] :
    cyclotomic (p * q * r) R * ((X ^ (p * q) - 1) * (X - 1))
      = expand R r (cyclotomic (p * q) R) * ((X ^ p - 1) * (X ^ q - 1)) := by
  have hndvd : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).1 h)
    · exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).1 h)
  rw [cyclotomic_expand_eq_cyclotomic_mul hr hndvd R, mul_assoc (cyclotomic (p * q * r) R),
    dt_cyclotomic_pq_mul hp hq hpq R]

/-- the second difference operator for (X^n − 1)(X − 1) acting on ℤ → ℤ. -/
def dtΔ (n : ℕ) (f : ℤ → ℤ) (t : ℤ) : ℤ := f t - f (t - 1) - f (t - n) + f (t - n - 1)

/-- uniqueness: functions vanishing on negatives are determined by dtΔ. -/
lemma dt_delta_unique {n : ℕ} (hn : 1 ≤ n) {f g : ℤ → ℤ} (hf : ∀ t < 0, f t = 0)
    (hg : ∀ t < 0, g t = 0) (h : ∀ t, dtΔ n f t = dtΔ n g t) : ∀ t, f t = g t := by
  intro t
  rcases lt_or_ge t 0 with ht | ht
  · rw [hf t ht, hg t ht]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ht
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have key : ∀ s : ℤ, s < k → f s = g s := by
        intro s hs
        rcases lt_or_ge s 0 with h0 | h0
        · rw [hf s h0, hg s h0]
        · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
          exact ih j (by exact_mod_cast hs) (by positivity)
      have := h k
      unfold dtΔ at this
      have e1 := key ((k : ℤ) - 1) (by omega)
      have e2 := key ((k : ℤ) - n) (by omega)
      have e3 := key ((k : ℤ) - n - 1) (by omega)
      linarith

/-- N(t) = ⌊t/n⌋ + 1 for t ≥ 0, else 0: the coefficients of 1/((1−X)(1−X^n)). -/
def dtN (n : ℕ) (t : ℤ) : ℤ := if t < 0 then 0 else t / n + 1

lemma dt_N_delta {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    dtΔ n (dtN n) t = if t = 0 then 1 else 0 := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  unfold dtΔ dtN
  rcases lt_trichotomy t 0 with ht | ht | ht
  · simp [ht, show t - 1 < 0 by omega, show t - n < 0 by omega, show t - n - 1 < 0 by omega,
      ht.ne]
  · subst ht
    simp [show -(n:ℤ) < 1 by omega]
    omega
  · rw [if_neg (ne_of_gt ht)]
    rcases lt_or_ge t n with h1 | h1
    · have a1 : t / n = 0 := Int.ediv_eq_zero_of_lt (by omega) h1
      have a2 : (t - 1) / n = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      simp [show ¬ t < 0 by omega, show ¬ t - 1 < 0 by omega, show t - n < 0 by omega,
        show t - n - 1 < 0 by omega, a1, a2]
    · rcases eq_or_lt_of_le h1 with h2 | h2
      · subst h2
        have a1 : ((n : ℤ) - 1) / n = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
        simp [show ¬ (n : ℤ) < 0 by omega, show ¬ (n : ℤ) - 1 < 0 by omega,
          show (n : ℤ) - n - 1 < 0 by omega, a1, Int.ediv_self hn'.ne']
      · have b1 : (t - n) / n = t / n - 1 := by
          rw [show t - n = t + n * (-1) by ring, Int.add_mul_ediv_left _ _ hn'.ne']; ring
        have b2 : (t - n - 1) / n = (t - 1) / n - 1 := by
          rw [show t - n - 1 = (t - 1) + n * (-1) by ring, Int.add_mul_ediv_left _ _ hn'.ne']; ring
        simp [show ¬ t < 0 by omega, show ¬ t - 1 < 0 by omega, show ¬ t - n < 0 by omega,
          show ¬ t - n - 1 < 0 by omega, b1, b2]

/-- coefficients of an integer polynomial as a function on ℤ, zero on negatives. -/
def dtcz (P : ℤ[X]) (t : ℤ) : ℤ := if t < 0 then 0 else P.coeff t.toNat

lemma dtcz_neg (P : ℤ[X]) {t : ℤ} (ht : t < 0) : dtcz P t = 0 := by simp [dtcz, ht]

lemma dtcz_add (P Q : ℤ[X]) (t : ℤ) : dtcz (P + Q) t = dtcz P t + dtcz Q t := by
  unfold dtcz; split_ifs <;> simp

lemma dtcz_sub (P Q : ℤ[X]) (t : ℤ) : dtcz (P - Q) t = dtcz P t - dtcz Q t := by
  unfold dtcz; split_ifs <;> simp

lemma dtcz_C_mul (c : ℤ) (P : ℤ[X]) (t : ℤ) : dtcz (C c * P) t = c * dtcz P t := by
  unfold dtcz; split_ifs <;> simp

lemma dtcz_sum (s : Finset ℕ) (P : ℕ → ℤ[X]) (t : ℤ) :
    dtcz (∑ m ∈ s, P m) t = ∑ m ∈ s, dtcz (P m) t := by
  unfold dtcz; split_ifs <;> simp

lemma dtcz_mul_X_pow (P : ℤ[X]) (k : ℕ) (t : ℤ) : dtcz (P * X ^ k) t = dtcz P (t - k) := by
  unfold dtcz
  rw [coeff_mul_X_pow']
  by_cases h1 : t < 0
  · simp [h1, show t - k < 0 by omega]
  · by_cases h2 : t - k < 0
    · simp [h1, h2, show ¬ k ≤ t.toNat by omega]
    · simp [h1, h2, show k ≤ t.toNat by omega, show (t - k).toNat = t.toNat - k by omega]

lemma dtcz_one (t : ℤ) : dtcz 1 t = if t = 0 then 1 else 0 := by
  unfold dtcz
  by_cases h1 : t < 0
  · simp [h1, show t ≠ 0 by omega]
  · by_cases h2 : t = 0
    · simp [h2]
    · simp [h1, h2, coeff_one, show t.toNat ≠ 0 by omega]

lemma dtcz_delta (G : ℤ[X]) (n : ℕ) (t : ℤ) :
    dtΔ n (dtcz G) t = dtcz (G * ((X ^ n - 1) * (X - 1))) t := by
  have e : G * ((X ^ n - 1) * (X - 1)) = G * X ^ (n + 1) - G * X ^ n - G * X ^ 1 + G := by ring
  rw [e, dtcz_add, dtcz_sub, dtcz_sub, dtcz_mul_X_pow, dtcz_mul_X_pow, dtcz_mul_X_pow]
  unfold dtΔ
  push_cast
  ring_nf

lemma dtcz_V (p q : ℕ) (t : ℤ) :
    dtcz ((X ^ p - 1) * (X ^ q - 1)) t
      = (if t - p - q = 0 then 1 else 0) - (if t - p = 0 then 1 else 0)
        - (if t - q = 0 then 1 else 0) + (if t = 0 then 1 else 0) := by
  have e : ((X : ℤ[X]) ^ p - 1) * (X ^ q - 1) = 1 * X ^ q * X ^ p - 1 * X ^ p - 1 * X ^ q + 1 := by ring
  rw [e, dtcz_add, dtcz_sub, dtcz_sub, dtcz_mul_X_pow, dtcz_mul_X_pow, dtcz_mul_X_pow,
    dtcz_mul_X_pow, dtcz_one, dtcz_one, dtcz_one, dtcz_one]

/-- dtΔ commutes with shifted linear combinations. -/
lemma dt_delta_sum (n : ℕ) (s : Finset ℕ) (c : ℕ → ℤ) (a : ℕ → ℤ) (g : ℤ → ℤ) (t : ℤ) :
    dtΔ n (fun t => ∑ m ∈ s, c m * g (t - a m)) t = ∑ m ∈ s, c m * dtΔ n g (t - a m) := by
  unfold dtΔ
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  ring_nf

/-- w(t) = N(t) − N(t−p) − N(t−q) + N(t−p−q): the coefficients of (1−X^p)(1−X^q)/((1−X)(1−X^pq)). -/
def dtw (p q : ℕ) (t : ℤ) : ℤ :=
  dtN (p * q) t - dtN (p * q) (t - p) - dtN (p * q) (t - q) + dtN (p * q) (t - p - q)

lemma dtw_neg (p q : ℕ) {t : ℤ} (ht : t < 0) : dtw p q t = 0 := by
  unfold dtw dtN
  simp [ht, show t - p < 0 by omega, show t - q < 0 by omega, show t - p - q < 0 by omega]

lemma dtw_delta {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (t : ℤ) :
    dtΔ (p * q) (dtw p q) t = dtcz ((X ^ p - 1) * (X ^ q - 1)) t := by
  have hn : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : dtΔ (p * q) (dtw p q) t = dtΔ (p * q) (dtN (p * q)) t - dtΔ (p * q) (dtN (p * q)) (t - p)
      - dtΔ (p * q) (dtN (p * q)) (t - q) + dtΔ (p * q) (dtN (p * q)) (t - p - q) := by
    unfold dtΔ dtw; ring_nf
  rw [e, dt_N_delta hn, dt_N_delta hn, dt_N_delta hn, dt_N_delta hn, dtcz_V]
  ring

/-- Brick 3: the ternary coefficient formula.
a_pqr(k) = Σ_m a_pq(m) · w(k − m r), with w as above. -/
theorem dt_ternary_coeff {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (k : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff k
      = ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
          (cyclotomic (p * q) ℤ).coeff m * dtw p q ((k : ℤ) - (m * r : ℕ)) := by
  set F := cyclotomic (p * q) ℤ
  set G := cyclotomic (p * q * r) ℤ
  set M := F.natDegree + 1
  have hn : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have hexp : expand ℤ r F = ∑ m ∈ range M, C (F.coeff m) * X ^ (m * r) := by
    conv_lhs => rw [F.as_sum_range' M (Nat.lt_succ_self _)]
    simp only [map_sum, map_mul, expand_C, map_pow, expand_X]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial]
  have key := dt_delta_unique (n := p * q) (f := dtcz G)
    (g := fun t => ∑ m ∈ range M, F.coeff m * dtw p q (t - (m * r : ℕ))) hn
    (fun t ht => dtcz_neg G ht)
    (fun t ht => Finset.sum_eq_zero (fun m _ => by rw [dtw_neg p q (by omega), mul_zero]))
    (by
      intro t
      rw [dtcz_delta, dt_cyclotomic_pqr_identity hp hq hr hpq hrp hrq ℤ, hexp,
        dt_delta_sum, Finset.sum_mul, dtcz_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [dtw_delta hp.one_lt.le hq.one_lt.le, mul_assoc, dtcz_C_mul, mul_comm (X ^ (m * r)),
        dtcz_mul_X_pow])
  have := key k
  simp only [dtcz, show ¬ ((k : ℤ) < 0) by omega, ite_false, Int.toNat_natCast] at this
  exact this

/-- Bloom's polynomial identity:
Φ_pqr (X−1)(X^qr−1)(X^rp−1)(X^pq−1) = (X^pqr−1)(X^p−1)(X^q−1)(X^r−1). -/
theorem dt_bloom_identity {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    cyclotomic (p * q * r) ℤ * ((X - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1))
      = (X ^ (p * q * r) - 1) * (X ^ p - 1) * (X ^ q - 1) * (X ^ r - 1) := by
  have hndvd : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).1 h)
    · exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).1 h)
  have e1 := dt_cyclotomic_pq_mul hp hq hpq ℤ
  have e2 := congrArg (expand ℤ r) e1
  simp only [map_mul, map_sub, map_pow, expand_X, map_one] at e2
  rw [cyclotomic_expand_eq_cyclotomic_mul hr hndvd] at e2
  -- e2 : Φ_pqr Φ_pq ((X^r)^p − 1)((X^r)^q − 1) = ((X^r)^(pq) − 1)(X^r − 1)
  have e3 : cyclotomic (p * q * r) ℤ * ((X - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1))
      = cyclotomic (p * q * r) ℤ * (cyclotomic (p * q) ℤ * (((X : ℤ[X]) ^ r) ^ p - 1) * ((X ^ r) ^ q - 1))
        * ((X ^ p - 1) * (X ^ q - 1)) := by
    rw [← pow_mul, ← pow_mul, mul_comm r p, mul_comm r q]
    have : cyclotomic (p * q) ℤ * ((X ^ p - 1) * (X ^ q - 1)) = (X ^ (p * q) - 1) * (X - 1) := e1
    linear_combination (cyclotomic (p * q * r) ℤ * (X ^ (p * r) - 1) * (X ^ (q * r) - 1)) * this.symm
      + 0 * e1
  rw [e3]
  have e4 : cyclotomic (p * q * r) ℤ * (cyclotomic (p * q) ℤ * (((X : ℤ[X]) ^ r) ^ p - 1) * ((X ^ r) ^ q - 1))
      = ((X ^ r) ^ (p * q) - 1) * (X ^ r - 1) := by rw [← e2]; ring
  rw [e4, ← pow_mul, mul_comm r (p * q)]
  ring

lemma dtcz_mul_X_pow_sub_one_small (P : ℤ[X]) {m : ℕ} {t : ℤ} (ht : t < m) :
    dtcz (P * (X ^ m - 1)) t = - dtcz P t := by
  rw [mul_sub, mul_one, dtcz_sub, dtcz_mul_X_pow, dtcz_neg P (by omega)]; ring

lemma dt_geom_X (L m : ℕ) :
    (∑ a ∈ range L, (X : ℤ[X]) ^ (a * m)) * (X ^ m - 1) = X ^ (L * m) - 1 := by
  have := geom_sum_mul ((X : ℤ[X]) ^ m) L
  simpa [← pow_mul, mul_comm] using this

/-- the generating polynomial of representations a·qr + b·rp + c·pq with a, b, c < L. -/
noncomputable def dtS (p q r L : ℕ) : ℤ[X] :=
  (∑ a ∈ range L, (X : ℤ[X]) ^ (a * (q * r))) * (∑ b ∈ range L, (X : ℤ[X]) ^ (b * (r * p)))
    * (∑ c ∈ range L, (X : ℤ[X]) ^ (c * (p * q)))

/-- Brick 4a (Bloom's formula, with R = coefficients of dtS):
for k < pqr, a_pqr(k) = Σ_{j<p} (R(k−j) − R(k−j−q) − R(k−j−r) + R(k−j−q−r)). -/
theorem dt_bloom_coeff {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) {k : ℕ} (hk : k < p * q * r) :
    (cyclotomic (p * q * r) ℤ).coeff k
      = ∑ j ∈ range p, (dtcz (dtS p q r (p * q * r)) ((k : ℤ) - j)
          - dtcz (dtS p q r (p * q * r)) ((k : ℤ) - j - q)
          - dtcz (dtS p q r (p * q * r)) ((k : ℤ) - j - r)
          + dtcz (dtS p q r (p * q * r)) ((k : ℤ) - j - q - r)) := by
  set L := p * q * r
  set S := dtS p q r L
  set Φ := cyclotomic (p * q * r) ℤ
  set G := ∑ j ∈ range p, (X : ℤ[X]) ^ j
  have hG : G * (X - 1) = X ^ p - 1 := geom_sum_mul X p
  have hS : S * ((X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1))
      = (X ^ (L * (q * r)) - 1) * (X ^ (L * (r * p)) - 1) * (X ^ (L * (p * q)) - 1) := by
    rw [← dt_geom_X L (q * r), ← dt_geom_X L (r * p), ← dt_geom_X L (p * q)]
    simp only [S, dtS]; ring
  have hB := dt_bloom_identity hp hq hr hpq hrp hrq
  have key : Φ * ((X ^ (L * (q * r)) - 1) * (X ^ (L * (r * p)) - 1) * (X ^ (L * (p * q)) - 1))
      = (G * (X ^ q - 1) * (X ^ r - 1) * S) * (X ^ (p * q * r) - 1) := by
    have hX1 : (X - 1 : ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
    apply mul_left_cancel₀ hX1
    rw [← hS]
    linear_combination (S : ℤ[X]) * hB - (X ^ (p * q * r) - 1) * (X ^ q - 1) * (X ^ r - 1) * S * hG
  have hL : ∀ m : ℕ, 1 ≤ m → (k : ℤ) < (L * m : ℕ) := by
    intro m hm; have : k < L * m := lt_of_lt_of_le hk (Nat.le_mul_of_pos_right _ hm); exact_mod_cast this
  have hqr : 1 ≤ q * r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq.ne_zero hr.ne_zero)
  have hrp' : 1 ≤ r * p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hr.ne_zero hp.ne_zero)
  have hpq' : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have c1 := congrArg (fun P => dtcz P k) key
  rw [← mul_assoc, ← mul_assoc, dtcz_mul_X_pow_sub_one_small _ (hL _ hpq'),
    dtcz_mul_X_pow_sub_one_small _ (hL _ hrp'), dtcz_mul_X_pow_sub_one_small _ (hL _ hqr),
    dtcz_mul_X_pow_sub_one_small _ (by exact_mod_cast hk)] at c1
  have c2 : dtcz Φ k = dtcz (G * (X ^ q - 1) * (X ^ r - 1) * S) k := by linarith
  have hk0 : ¬ ((k : ℤ) < 0) := by omega
  have lhs : dtcz Φ k = Φ.coeff k := by simp [dtcz, hk0]
  rw [← lhs, c2]
  have e : G * (X ^ q - 1) * (X ^ r - 1) * S
      = ∑ j ∈ range p, (S * X ^ (j + q + r) - S * X ^ (j + q) - S * X ^ (j + r) + S * X ^ j) := by
    simp only [G, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [e, dtcz_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dtcz_add, dtcz_sub, dtcz_sub, dtcz_mul_X_pow, dtcz_mul_X_pow, dtcz_mul_X_pow, dtcz_mul_X_pow]
  push_cast
  ring_nf

/-! ## Brick 4b: Bzdęga's residues a_k, b_k, c_k and the defect E_k = pqr·F_k -/

/-- a_k: the residue in [0,p) with a_k·qr ≡ k (mod p). -/
def dtA (p q r : ℕ) (k : ℤ) : ℕ := ((k : ZMod p) * ((q * r : ℕ) : ZMod p)⁻¹).val

/-- E_k = a_k qr + b_k rp + c_k pq − k  (this is pqr·F_k in Bzdęga's notation). -/
def dtE (p q r : ℕ) (k : ℤ) : ℤ :=
  (dtA p q r k : ℤ) * (q * r : ℕ) + (dtA q r p k : ℤ) * (r * p : ℕ) + (dtA r p q k : ℤ) * (p * q : ℕ) - k

lemma dtA_lt {p : ℕ} [NeZero p] (q r : ℕ) (k : ℤ) : dtA p q r k < p := ZMod.val_lt _

lemma dtA_spec {p q r : ℕ} [NeZero p] (hcop : Nat.Coprime p (q * r)) (k : ℤ) :
    (((dtA p q r k : ℤ) * (q * r : ℕ) : ℤ) : ZMod p) = (k : ZMod p) := by
  have hu : IsUnit ((q * r : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime _ _).2 hcop.symm
  unfold dtA
  push_cast
  rw [ZMod.natCast_zmod_val, mul_assoc]
  have : (((q : ZMod p) * r)⁻¹ * ((q : ZMod p) * r)) = 1 := by
    have := ZMod.inv_mul_of_unit _ hu; push_cast at this; exact this
  rw [this, mul_one]

/-- E_k ≡ 0 mod p (and by symmetry mod q, r). -/
lemma dtE_zmod {p q r : ℕ} [NeZero p] (hcop : Nat.Coprime p (q * r)) (k : ℤ) :
    ((dtE p q r k : ℤ) : ZMod p) = 0 := by
  unfold dtE
  have h1 := dtA_spec (q := q) (r := r) hcop k
  have h2 : (((r * p : ℕ) : ℤ) : ZMod p) = 0 := by
    push_cast; simp
  have h3 : (((p * q : ℕ) : ℤ) : ZMod p) = 0 := by
    push_cast; simp
  push_cast at h1 h2 h3 ⊢
  rw [h1]
  simp

lemma dtE_perm (p q r : ℕ) (k : ℤ) : dtE p q r k = dtE q r p k := by
  unfold dtE; push_cast; ring

/-- the standing hypotheses: p, q, r pairwise coprime and ≥ 2. -/
structure DtTriple (p q r : ℕ) : Prop where
  hp : 2 ≤ p
  hq : 2 ≤ q
  hr : 2 ≤ r
  cpq : Nat.Coprime p q
  cqr : Nat.Coprime q r
  crp : Nat.Coprime r p

lemma DtTriple.rot {p q r : ℕ} (h : DtTriple p q r) : DtTriple q r p :=
  ⟨h.hq, h.hr, h.hp, h.cqr, h.crp, h.cpq⟩

lemma DtTriple.cop1 {p q r : ℕ} (h : DtTriple p q r) : Nat.Coprime p (q * r) :=
  Nat.Coprime.mul_right h.cpq h.crp.symm

lemma dtE_dvd_p {p q r : ℕ} (h : DtTriple p q r) (k : ℤ) : (p : ℤ) ∣ dtE p q r k := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (dtE_zmod h.cop1 k)

lemma dtE_dvd {p q r : ℕ} (h : DtTriple p q r) (k : ℤ) : ((p * q * r : ℕ) : ℤ) ∣ dtE p q r k := by
  have d1 := dtE_dvd_p h k
  have d2 := dtE_dvd_p h.rot k
  have d3 := dtE_dvd_p h.rot.rot k
  rw [← dtE_perm] at d2
  rw [← dtE_perm, ← dtE_perm] at d3
  push_cast
  have c1 : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 h.cpq
  have c2 : IsCoprime ((p : ℤ) * q) (r : ℤ) := by
    apply IsCoprime.mul_left
    · exact (Nat.isCoprime_iff_coprime.2 h.crp).symm
    · exact Nat.isCoprime_iff_coprime.2 h.cqr
  exact c2.mul_dvd (c1.mul_dvd d1 d2) d3

lemma dtE_lower {p q r : ℕ} (h : DtTriple p q r) {k : ℤ} (hk : k < (p * q * r : ℕ)) :
    0 ≤ dtE p q r k := by
  obtain ⟨m, hm⟩ := dtE_dvd h k
  have hpos : (0 : ℤ) < (p * q * r : ℕ) := by
    have := h.hp; have := h.hq; have := h.hr; positivity
  have : -((p * q * r : ℕ) : ℤ) < dtE p q r k := by
    unfold dtE
    have a1 : (0:ℤ) ≤ (dtA p q r k : ℤ) * (q * r : ℕ) := by positivity
    have a2 : (0:ℤ) ≤ (dtA q r p k : ℤ) * (r * p : ℕ) := by positivity
    have a3 : (0:ℤ) ≤ (dtA r p q k : ℤ) * (p * q : ℕ) := by positivity
    linarith
  rw [hm] at this ⊢
  have : -1 < m := by
    by_contra hc; push Not at hc
    have : ((p * q * r : ℕ) : ℤ) * m ≤ ((p * q * r : ℕ) : ℤ) * (-1) := mul_le_mul_of_nonneg_left hc hpos.le
    linarith
  have : 0 ≤ m := by omega
  positivity

lemma dtE_upper {p q r : ℕ} (h : DtTriple p q r) {k : ℤ}
    (hk : -((q * r + r * p + p * q : ℕ) : ℤ) < k) :
    dtE p q r k < 3 * (p * q * r : ℕ) := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have : NeZero q := ⟨by have := h.hq; omega⟩
  have : NeZero r := ⟨by have := h.hr; omega⟩
  have a1 : (dtA p q r k : ℤ) ≤ p - 1 := by have := dtA_lt (p := p) q r k; omega
  have a2 : (dtA q r p k : ℤ) ≤ q - 1 := by have := dtA_lt (p := q) r p k; omega
  have a3 : (dtA r p q k : ℤ) ≤ r - 1 := by have := dtA_lt (p := r) p q k; omega
  unfold dtE
  push_cast at hk ⊢
  have hqr : (0:ℤ) ≤ (q:ℤ) * r := by positivity
  have hrp : (0:ℤ) ≤ (r:ℤ) * p := by positivity
  have hpq : (0:ℤ) ≤ (p:ℤ) * q := by positivity
  nlinarith [mul_le_mul_of_nonneg_right a1 hqr, mul_le_mul_of_nonneg_right a2 hrp,
    mul_le_mul_of_nonneg_right a3 hpq]

/-- a residue a < p with a·qr ≡ t (mod p) is a_t. -/
lemma dtA_unique {p q r : ℕ} [NeZero p] (hcop : Nat.Coprime p (q * r)) {a : ℕ} (ha : a < p)
    {t : ℤ} (h : (((a * (q * r) : ℕ) : ℤ) : ZMod p) = (t : ZMod p)) : a = dtA p q r t := by
  have hu : IsUnit ((q * r : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime _ _).2 hcop.symm
  unfold dtA
  have e : (a : ZMod p) = (t : ZMod p) * ((q * r : ℕ) : ZMod p)⁻¹ := by
    rw [← h]; push_cast
    rw [mul_assoc]
    have : ((q : ZMod p) * r) * ((q : ZMod p) * r)⁻¹ = 1 := by
      have := ZMod.mul_inv_of_unit _ hu; push_cast at this; exact this
    rw [this, mul_one]
  rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt ha]

lemma dt_coeff_triple_sum (L m1 m2 m3 t : ℕ) :
    ((∑ a ∈ range L, (X : ℤ[X]) ^ (a * m1)) * (∑ b ∈ range L, (X : ℤ[X]) ^ (b * m2))
      * (∑ c ∈ range L, (X : ℤ[X]) ^ (c * m3))).coeff t
      = ((range L ×ˢ range L ×ˢ range L).filter
          (fun x => x.1 * m1 + x.2.1 * m2 + x.2.2 * m3 = t)).card := by
  rw [mul_assoc, Finset.sum_mul_sum (range L) (range L), ← Finset.sum_product',
    Finset.sum_mul_sum, ← Finset.sum_product', finsetSum_coeff]
  simp_rw [← pow_add, coeff_X_pow]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs <;> first | rfl | (exfalso; omega)

/-- the first component of a representation t = a qr + b rp + c pq (t < pqr) is a_t. -/
lemma dt_rep_fst {p q r : ℕ} (h : DtTriple p q r) {a b c t : ℕ}
    (he : a * (q * r) + b * (r * p) + c * (p * q) = t) (ht : t < p * q * r) :
    a = dtA p q r t := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have hqr : 0 < q * r := by have := h.hq; have := h.hr; positivity
  have ha : a < p := by
    by_contra hc; push Not at hc
    have : p * (q * r) ≤ a * (q * r) := Nat.mul_le_mul_right _ hc
    have : p * q * r = p * (q * r) := by ring
    omega
  apply dtA_unique h.cop1 ha
  have e := congrArg (fun n : ℕ => ((n : ℤ) : ZMod p)) he

  push_cast at e ⊢
  rw [← e]
  simp

lemma dt_rep_eq {p q r : ℕ} (h : DtTriple p q r) {a b c t : ℕ}
    (he : a * (q * r) + b * (r * p) + c * (p * q) = t) (ht : t < p * q * r) :
    a = dtA p q r t ∧ b = dtA q r p t ∧ c = dtA r p q t := by
  refine ⟨dt_rep_fst h he ht, dt_rep_fst h.rot (a := b) (b := c) (c := a) ?_ ?_,
    dt_rep_fst h.rot.rot (a := c) (b := a) (c := b) ?_ ?_⟩
  · rw [← he]; ring
  · have : q * r * p = p * q * r := by ring
    omega
  · rw [← he]; ring
  · have : r * p * q = p * q * r := by ring
    omega

/-- Brick 4b core: R(t) = [E_t = 0] for t < pqr (L ≥ p, q, r). -/
theorem dtR_eq {p q r : ℕ} (h : DtTriple p q r) {L : ℕ} (hLp : p ≤ L) (hLq : q ≤ L) (hLr : r ≤ L)
    {t : ℤ} (ht : t < (p * q * r : ℕ)) :
    dtcz (dtS p q r L) t = if dtE p q r t = 0 then 1 else 0 := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have : NeZero q := ⟨by have := h.hq; omega⟩
  have : NeZero r := ⟨by have := h.hr; omega⟩
  rcases lt_or_ge t 0 with h0 | h0
  · rw [dtcz_neg _ h0, if_neg]
    unfold dtE
    have a1 : (0:ℤ) ≤ (dtA p q r t : ℤ) * (q * r : ℕ) := by positivity
    have a2 : (0:ℤ) ≤ (dtA q r p t : ℤ) * (r * p : ℕ) := by positivity
    have a3 : (0:ℤ) ≤ (dtA r p q t : ℤ) * (p * q : ℕ) := by positivity
    linarith
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hn : n < p * q * r := by exact_mod_cast ht
  simp only [dtcz, show ¬ ((n : ℤ) < 0) by omega, if_false, Int.toNat_natCast, dtS]
  rw [dt_coeff_triple_sum]
  set A := dtA p q r n
  set B := dtA q r p n
  set C := dtA r p q n
  have hsub : (range L ×ˢ range L ×ˢ range L).filter
      (fun x => x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q) = n) ⊆ {(A, B, C)} := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨e1, e2, e3⟩ := dt_rep_eq h hx.2 hn
    simp [Prod.ext_iff, e1, e2, e3, A, B, C]
  by_cases hE : dtE p q r n = 0
  · rw [if_pos hE]
    have hmem : (A, B, C) ∈ (range L ×ˢ range L ×ˢ range L).filter
        (fun x => x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q) = n) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨lt_of_lt_of_le (dtA_lt _ _ _) hLp, lt_of_lt_of_le (dtA_lt _ _ _) hLq,
        lt_of_lt_of_le (dtA_lt _ _ _) hLr⟩, ?_⟩
      unfold dtE at hE
      have : ((A * (q * r) + B * (r * p) + C * (p * q) : ℕ) : ℤ) = n := by push_cast at hE ⊢; linarith
      exact_mod_cast this
    rw [Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.2 hmem)]
    simp
  · rw [if_neg hE]
    have : (range L ×ˢ range L ×ˢ range L).filter
        (fun x => x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q) = n) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hx' := hx
      simp only [Finset.mem_filter] at hx'
      obtain ⟨e1, e2, e3⟩ := dt_rep_eq h hx'.2 hn
      apply hE
      unfold dtE
      have := hx'.2
      rw [e1, e2, e3] at this
      have : ((A * (q * r) + B * (r * p) + C * (p * q) : ℕ) : ℤ) = n := by exact_mod_cast this
      push_cast at this ⊢; linarith
    rw [this]; simp
lemma dt_zmod_val_sub {n : ℕ} [NeZero n] (a b : ZMod n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else a.val + n - b.val := by
  split_ifs with h
  · exact ZMod.val_sub h
  · push Not at h
    have hb := ZMod.val_lt b
    have : (a - b) = ((a.val + n - b.val : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega)]; push_cast; simp
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt a; omega)]

lemma dtA_sub (p q r : ℕ) [NeZero p] (k d : ℤ) :
    dtA p q r (k - d) = if dtA p q r d ≤ dtA p q r k then dtA p q r k - dtA p q r d
      else dtA p q r k + p - dtA p q r d := by
  unfold dtA; push_cast; rw [sub_mul]; exact dt_zmod_val_sub _ _

lemma dtA_self_zero (p q r : ℕ) [NeZero p] (k : ℤ) (hk : (p : ℤ) ∣ k) : dtA p q r k = 0 := by
  unfold dtA
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd k p).2 hk, zero_mul, ZMod.val_zero]

/-- two-sided Bezout with given inverses: x r ≡ 1 (p), y p ≡ 1 (r), x < p, y < r ⇒ x r + y p = p r + 1. -/
lemma dt_bezout_unique {p r x y : ℕ} (hp : 2 ≤ p) (hr : 2 ≤ r) (hcop : Nat.Coprime p r)
    (hx : x < p) (hy : y < r) (h1 : x * r ≡ 1 [MOD p]) (h2 : y * p ≡ 1 [MOD r]) :
    x * r + y * p = p * r + 1 := by
  have m1 : x * r + y * p ≡ 1 [MOD p] := by
    have : y * p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_left p y)
    simpa using h1.add this
  have m2 : x * r + y * p ≡ 1 [MOD r] := by
    have : x * r ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_left r x)
    simpa using this.add h2
  have m : x * r + y * p ≡ 1 [MOD p * r] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨m1, m2⟩
  have x1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · subst h0
      have := h1; simp [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < p by omega)] at this
    · exact h0
  have y1 : 1 ≤ y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0
      have := h2; simp [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < r by omega)] at this
    · exact h0
  have hlt : x * r + y * p < 2 * (p * r) := by nlinarith
  have hgt : 1 < x * r + y * p := by nlinarith
  unfold Nat.ModEq at m
  rw [Nat.mod_eq_of_lt (show 1 < p * r by nlinarith)] at m
  have := Nat.div_add_mod (x * r + y * p) (p * r)
  rw [m] at this
  have hd : (x * r + y * p) / (p * r) = 1 := by
    have h3 : (x * r + y * p) / (p * r) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by nlinarith)]; linarith
    have h4 : 0 < (x * r + y * p) / (p * r) := by
      rcases Nat.eq_zero_or_pos ((x * r + y * p) / (p * r)) with h | h
      · rw [h] at this; omega
      · exact h
    omega
  rw [hd] at this; linarith

/-- integer form of dtA_sub. -/
lemma dtA_sub_int (p q r : ℕ) [NeZero p] (k d : ℤ) :
    (dtA p q r (k - d) : ℤ) = dtA p q r k - dtA p q r d
      + (if dtA p q r k < dtA p q r d then (p : ℤ) else 0) := by
  rw [dtA_sub]
  split_ifs with h1 h2 h2
  · omega
  · rw [Nat.cast_sub h1]; ring
  · rw [Nat.cast_sub (by have := dtA_lt (p := p) q r d; omega)]; push_cast; ring
  · omega

/-- r' := dtA p q r q is the inverse of r mod p. -/
lemma dtA_inv {p q r : ℕ} (h : DtTriple p q r) :
    dtA p q r q * r ≡ 1 [MOD p] := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have hs := dtA_spec h.cop1 (q : ℤ)
  have hu : IsUnit ((q : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime _ _).2 h.cpq.symm
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast at hs ⊢
  have : ((dtA p q r q : ZMod p) * r) * q = 1 * q := by
    calc ((dtA p q r q : ZMod p) * r) * q = (dtA p q r q : ZMod p) * (q * r) := by ring
      _ = q := hs
      _ = 1 * q := by ring
  exact hu.mul_right_cancel this

/-- Bzdęga's Lemma 2 in E-form: E_k − E_{k−q} = pqr(1 − [a_k < r'] − [c_k < p'_r]). -/
theorem dtE_lemma2 {p q r : ℕ} (h : DtTriple p q r) (k : ℤ) :
    dtE p q r k - dtE p q r (k - q)
      = (p * q * r : ℕ) - (if dtA p q r k < dtA p q r q then ((p * q * r : ℕ) : ℤ) else 0)
        - (if dtA r p q k < dtA r p q q then ((p * q * r : ℕ) : ℤ) else 0) := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have : NeZero q := ⟨by have := h.hq; omega⟩
  have : NeZero r := ⟨by have := h.hr; omega⟩
  have hA := dtA_sub_int p q r k q
  have hC := dtA_sub_int r p q k q
  have hB : dtA q r p (k - q) = dtA q r p k := by
    rw [dtA_sub, dtA_self_zero q r p q (dvd_refl _)]; simp
  -- Bezout: r'·r + p'·p = p r + 1
  have hb1 := dtA_inv h
  have h' : DtTriple r q p := ⟨h.hr, h.hq, h.hp, h.cqr.symm, h.cpq.symm, h.crp.symm⟩
  have hb2 := dtA_inv h'
  have hsw : dtA r q p q = dtA r p q q := by unfold dtA; rw [mul_comm q p]
  rw [hsw] at hb2
  have hbz := dt_bezout_unique h.hp h.hr h.crp.symm (dtA_lt (p := p) q r q) (dtA_lt (p := r) p q q)
    hb1 hb2
  have hbz' : ((dtA p q r q : ℕ) : ℤ) * r + (dtA r p q q : ℤ) * p = p * r + 1 := by
    exact_mod_cast hbz
  unfold dtE
  rw [hB, hA, hC]
  push_cast
  split_ifs <;> linear_combination (q : ℤ) * hbz'

/-- Bzdęga's Lemma 3 in E-form. With a = a_k, q' = q⁻¹ mod p, r' = r⁻¹ mod p:
E_k − E_{k−q} − E_{k−r} + E_{k−q−r} = pqr([a+p < q'+r'] − [a < q'] − [a < r'] + [a < q'+r']). -/
theorem dtE_lemma3 {p q r : ℕ} (h : DtTriple p q r) (k : ℤ) :
    dtE p q r k - dtE p q r (k - q) - dtE p q r (k - r) + dtE p q r (k - q - r)
      = ((p * q * r : ℕ) : ℤ) *
        ((if dtA p q r k + p < dtA p q r r + dtA p q r q then 1 else 0)
          - (if dtA p q r k < dtA p q r r then 1 else 0)
          - (if dtA p q r k < dtA p q r q then 1 else 0)
          + (if dtA p q r k < dtA p q r r + dtA p q r q then 1 else 0)) := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have : NeZero r := ⟨by have := h.hr; omega⟩
  have L1 := dtE_lemma2 h k
  have L2 := dtE_lemma2 h (k - r)
  have e : k - r - q = k - q - r := by ring
  rw [e] at L2
  have hC : dtA r p q (k - r) = dtA r p q k := by
    rw [dtA_sub, dtA_self_zero r p q r (dvd_refl _)]; simp
  have hA := dtA_sub_int p q r k r
  have hlt := dtA_lt (p := p) q r q
  have hlt2 := dtA_lt (p := p) q r r
  have hlt3 := dtA_lt (p := p) q r k
  rw [hC] at L2
  have goal_eq : dtE p q r k - dtE p q r (k - q) - dtE p q r (k - r) + dtE p q r (k - q - r)
      = (dtE p q r k - dtE p q r (k - q)) - (dtE p q r (k - r) - dtE p q r (k - q - r)) := by ring
  rw [goal_eq, L1, L2]
  set P := ((p * q * r : ℕ) : ℤ)
  clear_value P
  split_ifs at hA ⊢ <;> first | ring1 | (exfalso; clear L1 L2 goal_eq; omega)

lemma dtE_swap (p q r : ℕ) (k : ℤ) : dtE p r q k = dtE p q r k := by
  unfold dtE dtA
  simp only [mul_comm r q, mul_comm q p, mul_comm p r]
  push_cast; ring

lemma DtTriple.swap {p q r : ℕ} (h : DtTriple p q r) : DtTriple p r q :=
  ⟨h.hp, h.hr, h.hq, h.crp.symm, h.cqr.symm, h.cpq.symm⟩

lemma dtA_swap (p q r : ℕ) (k : ℤ) : dtA p r q k = dtA p q r k := by
  unfold dtA; rw [mul_comm r q]

/-- Lemma 2 for the r-shift. -/
theorem dtE_lemma2_r {p q r : ℕ} (h : DtTriple p q r) (k : ℤ) :
    dtE p q r k - dtE p q r (k - r)
      = (p * q * r : ℕ) - (if dtA p q r k < dtA p q r r then ((p * q * r : ℕ) : ℤ) else 0)
        - (if dtA q r p k < dtA q r p r then ((p * q * r : ℕ) : ℤ) else 0) := by
  have := dtE_lemma2 h.swap k
  rw [dtE_swap p q r k, dtE_swap p q r (k - r), dtA_swap p q r k, dtA_swap p q r (r : ℤ),
    show p * r * q = p * q * r by ring] at this
  have e : dtA q p r k = dtA q r p k := by unfold dtA; rw [mul_comm p r]
  have e2 : dtA q p r r = dtA q r p r := by unfold dtA; rw [mul_comm p r]
  rw [e, e2] at this
  exact this

/-- F-values: E_k ∈ {0, P, 2P} on the range −(qr+rp+pq) < k < pqr. -/
lemma dtE_cases {p q r : ℕ} (h : DtTriple p q r) {k : ℤ}
    (hk1 : -((q * r + r * p + p * q : ℕ) : ℤ) < k) (hk2 : k < (p * q * r : ℕ)) :
    dtE p q r k = 0 ∨ dtE p q r k = (p * q * r : ℕ) ∨ dtE p q r k = 2 * (p * q * r : ℕ) := by
  obtain ⟨m, hm⟩ := dtE_dvd h k
  have lo := dtE_lower h hk2
  have hi := dtE_upper h hk1
  have hP : (0 : ℤ) < (p * q * r : ℕ) := by
    have := h.hp; have := h.hq; have := h.hr; positivity
  rw [hm] at lo hi ⊢
  have m0 : 0 ≤ m := by
    by_contra hc; push Not at hc
    nlinarith
  have m3 : m < 3 := by
    by_contra hc; push Not at hc
    nlinarith
  interval_cases m
  · left; ring
  · right; left; ring
  · right; right; ring

/-- Lemma 1 (E form): E_k = 0 ⇒ a_k·qr ≤ k. -/
lemma dt_lemma1_zero {p q r : ℕ} {k : ℤ} (hE : dtE p q r k = 0) :
    (dtA p q r k : ℤ) * (q * r : ℕ) ≤ k := by
  unfold dtE at hE
  have a2 : (0:ℤ) ≤ (dtA q r p k : ℤ) * (r * p : ℕ) := by positivity
  have a3 : (0:ℤ) ≤ (dtA r p q k : ℤ) * (p * q : ℕ) := by positivity
  linarith

/-- Lemma 1 (E form): E_k = 2P ⇒ a_k·qr ≥ k + rp + pq. -/
lemma dt_lemma1_two {p q r : ℕ} (h : DtTriple p q r) {k : ℤ}
    (hE : dtE p q r k = 2 * (p * q * r : ℕ)) :
    k + (r * p : ℕ) + (p * q : ℕ) ≤ (dtA p q r k : ℤ) * (q * r : ℕ) := by
  have : NeZero q := ⟨by have := h.hq; omega⟩
  have : NeZero r := ⟨by have := h.hr; omega⟩
  have b1 : (dtA q r p k : ℤ) ≤ q - 1 := by have := dtA_lt (p := q) r p k; omega
  have c1 : (dtA r p q k : ℤ) ≤ r - 1 := by have := dtA_lt (p := r) p q k; omega
  unfold dtE at hE
  push_cast at hE ⊢
  have hrp : (0:ℤ) ≤ (r:ℤ) * p := by positivity
  have hpq : (0:ℤ) ≤ (p:ℤ) * q := by positivity
  nlinarith [mul_le_mul_of_nonneg_right b1 hrp, mul_le_mul_of_nonneg_right c1 hpq]
/-- the pure arithmetic heart of Bzdęga's case table. -/
lemma dt_core (w x y z : ℤ) (a q' r' p : ℕ)
    (hw : 0 ≤ w ∧ w ≤ 2) (hx : 0 ≤ x ∧ x ≤ 2) (hy : 0 ≤ y ∧ y ≤ 2) (hz : 0 ≤ z ∧ z ≤ 2)
    -- Lemma 2, q-shift at k: w − x = 1 − [a < r'] − [c]
    (L2a : (w - x = -1 ∧ a < r') ∨ (w - x = 0) ∨ (w - x = 1 ∧ r' ≤ a))
    -- Lemma 2, r-shift at k
    (L2c : (w - y = -1 ∧ a < q') ∨ (w - y = 0) ∨ (w - y = 1 ∧ q' ≤ a))
    -- Lemma 2 at the other corners: only |·| ≤ 1
    (L2b : -1 ≤ y - z ∧ y - z ≤ 1) (L2d : -1 ≤ x - z ∧ x - z ≤ 1)
    -- Lemma 3
    (L3 : w - x - y + z = (if a + p < q' + r' then 1 else 0) - (if a < q' then 1 else 0)
          - (if a < r' then 1 else 0) + (if a < q' + r' then 1 else 0))
    (hq' : q' < p) (hr' : r' < p) :
    let D : ℤ := (if w = 0 then 1 else 0) - (if x = 0 then 1 else 0) - (if y = 0 then 1 else 0)
      + (if z = 0 then 1 else 0)
    D ≤ 1 ∧ (D = 1 → (a < q' ∧ a < r' ∧ q' + r' ≤ a + p)
      ∨ (w = 0 ∧ z = 2 ∧ a < q' ∧ a < r' ∧ a + p < q' + r')
      ∨ (w = 2 ∧ z = 0 ∧ q' ≤ a ∧ r' ≤ a ∧ q' + r' ≤ a)) := by
  intro D
  simp only [D]
  split_ifs at L3 ⊢ <;> omega

lemma dt_cancel2 {P u : ℤ} (hP : 0 < P) (c1 c2 : Prop) [Decidable c1] [Decidable c2]
    (h : P * u = P - (if c1 then P else 0) - (if c2 then P else 0)) :
    (u = -1 ∧ c1) ∨ u = 0 ∨ (u = 1 ∧ ¬ c1) := by
  have hP0 : P ≠ 0 := hP.ne'
  by_cases h1 : c1 <;> by_cases h2 : c2 <;> simp only [h1, h2, if_true, if_false] at h
  · left; refine ⟨mul_left_cancel₀ hP0 (by linarith), h1⟩
  · right; left; exact mul_left_cancel₀ hP0 (by linarith)
  · right; left; exact mul_left_cancel₀ hP0 (by linarith)
  · right; right; exact ⟨mul_left_cancel₀ hP0 (by linarith), h1⟩

lemma dt_fval {p q r : ℕ} (h : DtTriple p q r) {k : ℤ}
    (hk1 : -((q * r + r * p + p * q : ℕ) : ℤ) < k) (hk2 : k < (p * q * r : ℕ)) :
    ∃ w : ℤ, dtE p q r k = (p * q * r : ℕ) * w ∧ 0 ≤ w ∧ w ≤ 2 := by
  rcases dtE_cases h hk1 hk2 with e | e | e
  · exact ⟨0, by rw [e]; ring, le_refl _, by norm_num⟩
  · exact ⟨1, by rw [e]; ring, by norm_num, by norm_num⟩
  · exact ⟨2, by rw [e]; ring, by norm_num, le_refl _⟩

/-- Z_t = [E_t = 0], the representability indicator, and D_k (Bloom's summand). -/
def dtZ (p q r : ℕ) (t : ℤ) : ℤ := if dtE p q r t = 0 then 1 else 0

def dtD (p q r : ℕ) (k : ℤ) : ℤ :=
  dtZ p q r k - dtZ p q r (k - q) - dtZ p q r (k - r) + dtZ p q r (k - q - r)

/-- Bzdęga's case table, per k. -/
theorem dt_case_k {p q r : ℕ} (h : DtTriple p q r) {k : ℤ}
    (hk1 : -((q * r + r * p + p * q : ℕ) : ℤ) < k - q - r) (hk2 : k < (p * q * r : ℕ)) :
    dtD p q r k ≤ 1 ∧ (dtD p q r k = 1 →
      (dtA p q r k < dtA p q r r ∧ dtA p q r k < dtA p q r q ∧ dtA p q r r + dtA p q r q ≤ dtA p q r k + p)
      ∨ (dtE p q r k = 0 ∧ dtE p q r (k - q - r) = 2 * (p * q * r : ℕ) ∧ dtA p q r k < dtA p q r r ∧
          dtA p q r k < dtA p q r q ∧ dtA p q r k + p < dtA p q r r + dtA p q r q)
      ∨ (dtE p q r k = 2 * (p * q * r : ℕ) ∧ dtE p q r (k - q - r) = 0 ∧ dtA p q r r ≤ dtA p q r k ∧
          dtA p q r q ≤ dtA p q r k ∧ dtA p q r r + dtA p q r q ≤ dtA p q r k)) := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have hP : (0 : ℤ) < (p * q * r : ℕ) := by
    have := h.hp; have := h.hq; have := h.hr; positivity
  have hq0 : (0:ℤ) ≤ q := by positivity
  have hr0 : (0:ℤ) ≤ r := by positivity
  obtain ⟨w, ew, hw⟩ := dt_fval h (k := k) (by omega) hk2
  obtain ⟨x, ex, hx⟩ := dt_fval h (k := k - q) (by omega) (by omega)
  obtain ⟨y, ey, hy⟩ := dt_fval h (k := k - r) (by omega) (by omega)
  obtain ⟨z, ez, hz⟩ := dt_fval h (k := k - q - r) hk1 (by omega)
  set P := ((p * q * r : ℕ) : ℤ) with hPdef
  have L2a := dtE_lemma2 h k
  have L2c := dtE_lemma2_r h k
  have L2b := dtE_lemma2 h (k - r)
  have L2d := dtE_lemma2_r h (k - q)
  have L3 := dtE_lemma3 h k
  rw [show k - r - q = k - q - r by ring] at L2b
  rw [← hPdef] at L2a L2b L2c L2d L3
  rw [ew, ex, ← mul_sub] at L2a
  rw [ew, ey, ← mul_sub] at L2c
  rw [ey, ez, ← mul_sub] at L2b
  rw [ex, ez, ← mul_sub] at L2d
  rw [ew, ex, ey, ez, show P * w - P * x - P * y + P * z = P * (w - x - y + z) by ring] at L3
  have L3' := mul_left_cancel₀ hP.ne' L3
  have A := dt_cancel2 hP _ _ L2a
  have C := dt_cancel2 hP _ _ L2c
  have B := dt_cancel2 hP _ _ L2b
  have D' := dt_cancel2 hP _ _ L2d
  have core := dt_core w x y z (dtA p q r k) (dtA p q r r) (dtA p q r q) p hw hx hy hz
    (by rcases A with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩
        · left; exact ⟨h1, h2⟩
        · right; left; exact h1
        · right; right; exact ⟨h1, by omega⟩)
    (by rcases C with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩
        · left; exact ⟨h1, h2⟩
        · right; left; exact h1
        · right; right; exact ⟨h1, by omega⟩)
    (by rcases B with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> omega)
    (by rcases D' with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> omega)
    L3' (dtA_lt _ _ _) (dtA_lt _ _ _)
  have hZ : ∀ (t : ℤ) (u : ℤ), dtE p q r t = P * u → dtZ p q r t = if u = 0 then 1 else 0 := by
    intro t u e
    unfold dtZ; rw [e]
    by_cases hu : u = 0 <;> simp [hu, hP.ne']
  unfold dtD
  rw [hZ _ _ ew, hZ _ _ ex, hZ _ _ ey, hZ _ _ ez]
  refine ⟨core.1, fun hD => ?_⟩
  rcases core.2 hD with c | ⟨h1, h2, c⟩ | ⟨h1, h2, c⟩
  · left; exact c
  · right; left; exact ⟨by rw [ew, h1]; ring, by rw [ez, h2]; ring, c⟩
  · right; right; exact ⟨by rw [ew, h1]; ring, by rw [ez, h2]; ring, c⟩

lemma dt_core_neg (w x y z : ℤ) (a q' r' p : ℕ)
    (hw : 0 ≤ w ∧ w ≤ 2) (hx : 0 ≤ x ∧ x ≤ 2) (hy : 0 ≤ y ∧ y ≤ 2) (hz : 0 ≤ z ∧ z ≤ 2)
    (L2a : (w - x = -1 ∧ a < r') ∨ (w - x = 0) ∨ (w - x = 1 ∧ r' ≤ a))
    (L2c : (w - y = -1 ∧ a < q') ∨ (w - y = 0) ∨ (w - y = 1 ∧ q' ≤ a))
    (L2b : -1 ≤ y - z ∧ y - z ≤ 1) (L2d : -1 ≤ x - z ∧ x - z ≤ 1)
    (L3 : w - x - y + z = (if a + p < q' + r' then 1 else 0) - (if a < q' then 1 else 0)
          - (if a < r' then 1 else 0) + (if a < q' + r' then 1 else 0))
    (hq' : q' < p) (hr' : r' < p) :
    let D : ℤ := ((if w = 0 then 1 else 0) - (if x = 0 then 1 else 0) - (if y = 0 then 1 else 0)
      + (if z = 0 then 1 else 0))
    D ≥ -1 ∧ (D = -1 → (q' ≤ a ∧ r' ≤ a ∧ a < q' + r')
      ∨ (x = 0 ∧ y = 2 ∧ r' ≤ a ∧ a < q' ∧ q' + r' ≤ a + p)
      ∨ (x = 2 ∧ y = 0 ∧ q' ≤ a ∧ a < r' ∧ q' + r' ≤ a + p)) := by
  intro D
  simp only [D]
  split_ifs at L3 ⊢ <;> omega

/-- Bzdęga's case table for D = −1, per k. -/
theorem dt_case_k_neg {p q r : ℕ} (h : DtTriple p q r) {k : ℤ}
    (hk1 : -((q * r + r * p + p * q : ℕ) : ℤ) < k - q - r) (hk2 : k < (p * q * r : ℕ)) :
    dtD p q r k ≥ -1 ∧ (dtD p q r k = -1 →
      (dtA p q r r ≤ dtA p q r k ∧ dtA p q r q ≤ dtA p q r k ∧ dtA p q r k < dtA p q r r + dtA p q r q)
      ∨ (dtE p q r (k - q) = 0 ∧ dtE p q r (k - r) = 2 * (p * q * r : ℕ) ∧ dtA p q r q ≤ dtA p q r k ∧
          dtA p q r k < dtA p q r r ∧ dtA p q r r + dtA p q r q ≤ dtA p q r k + p)
      ∨ (dtE p q r (k - q) = 2 * (p * q * r : ℕ) ∧ dtE p q r (k - r) = 0 ∧ dtA p q r r ≤ dtA p q r k ∧
          dtA p q r k < dtA p q r q ∧ dtA p q r r + dtA p q r q ≤ dtA p q r k + p)) := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have hP : (0 : ℤ) < (p * q * r : ℕ) := by
    have := h.hp; have := h.hq; have := h.hr; positivity
  have hq0 : (0:ℤ) ≤ q := by positivity
  have hr0 : (0:ℤ) ≤ r := by positivity
  obtain ⟨w, ew, hw⟩ := dt_fval h (k := k) (by omega) hk2
  obtain ⟨x, ex, hx⟩ := dt_fval h (k := k - q) (by omega) (by omega)
  obtain ⟨y, ey, hy⟩ := dt_fval h (k := k - r) (by omega) (by omega)
  obtain ⟨z, ez, hz⟩ := dt_fval h (k := k - q - r) hk1 (by omega)
  set P := ((p * q * r : ℕ) : ℤ) with hPdef
  have L2a := dtE_lemma2 h k
  have L2c := dtE_lemma2_r h k
  have L2b := dtE_lemma2 h (k - r)
  have L2d := dtE_lemma2_r h (k - q)
  have L3 := dtE_lemma3 h k
  rw [show k - r - q = k - q - r by ring] at L2b
  rw [← hPdef] at L2a L2b L2c L2d L3
  rw [ew, ex, ← mul_sub] at L2a
  rw [ew, ey, ← mul_sub] at L2c
  rw [ey, ez, ← mul_sub] at L2b
  rw [ex, ez, ← mul_sub] at L2d
  rw [ew, ex, ey, ez, show P * w - P * x - P * y + P * z = P * (w - x - y + z) by ring] at L3
  have L3' := mul_left_cancel₀ hP.ne' L3
  have A := dt_cancel2 hP _ _ L2a
  have C := dt_cancel2 hP _ _ L2c
  have B := dt_cancel2 hP _ _ L2b
  have D' := dt_cancel2 hP _ _ L2d
  have core := dt_core_neg w x y z (dtA p q r k) (dtA p q r r) (dtA p q r q) p hw hx hy hz
    (by rcases A with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩
        · left; exact ⟨h1, h2⟩
        · right; left; exact h1
        · right; right; exact ⟨h1, by omega⟩)
    (by rcases C with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩
        · left; exact ⟨h1, h2⟩
        · right; left; exact h1
        · right; right; exact ⟨h1, by omega⟩)
    (by rcases B with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> omega)
    (by rcases D' with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> omega)
    L3' (dtA_lt _ _ _) (dtA_lt _ _ _)
  have hZ : ∀ (t : ℤ) (u : ℤ), dtE p q r t = P * u → dtZ p q r t = if u = 0 then 1 else 0 := by
    intro t u e
    unfold dtZ; rw [e]
    by_cases hu : u = 0 <;> simp [hu, hP.ne']
  unfold dtD
  rw [hZ _ _ ew, hZ _ _ ex, hZ _ _ ey, hZ _ _ ez]
  refine ⟨core.1, fun hD => ?_⟩
  rcases core.2 hD with c | ⟨h1, h2, c⟩ | ⟨h1, h2, c⟩
  · left; exact c
  · right; left; exact ⟨by rw [ex, h1]; ring, by rw [ey, h2]; ring, c⟩
  · right; right; exact ⟨by rw [ex, h1]; ring, by rw [ey, h2]; ring, c⟩

/-- Bloom's formula in terms of D: a_pqr(n) = Σ_{j<p} D(n − j) for n < pqr. -/
theorem dt_coeff_eq_sum_D {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (h : DtTriple p q r) {n : ℕ} (hn : n < p * q * r) :
    (cyclotomic (p * q * r) ℤ).coeff n = ∑ j ∈ range p, dtD p q r ((n : ℤ) - j) := by
  rw [dt_bloom_coeff hp hq hr hpq hrp hrq hn]
  have hL : p ≤ p * q * r ∧ q ≤ p * q * r ∧ r ≤ p * q * r := by
    have := h.hp; have := h.hq; have := h.hr
    have e1 : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
    have e2 : q ≤ p * q := Nat.le_mul_of_pos_left q (by omega)
    have e3 : p * q ≤ p * q * r := Nat.le_mul_of_pos_right _ (by omega)
    have e4 : r ≤ p * q * r := Nat.le_mul_of_pos_left r (by positivity)
    omega
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hnZ : (n : ℤ) < (p * q * r : ℕ) := by exact_mod_cast hn
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have hq0 : (0 : ℤ) ≤ q := by positivity
  have hr0 : (0 : ℤ) ≤ r := by positivity
  unfold dtD dtZ
  rw [dtR_eq h hL.1 hL.2.1 hL.2.2 (by omega), dtR_eq h hL.1 hL.2.1 hL.2.2 (by omega),
    dtR_eq h hL.1 hL.2.1 hL.2.2 (by omega), dtR_eq h hL.1 hL.2.1 hL.2.2 (by omega)]

/-- k ↦ a_k is injective on a window of p consecutive integers. -/
lemma dtA_inj_window {p q r : ℕ} (h : DtTriple p q r) (n : ℤ) {i j : ℕ} (hi : i < p) (hj : j < p)
    (e : dtA p q r (n - i) = dtA p q r (n - j)) : i = j := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have hu : IsUnit ((q * r : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime _ _).2 h.cop1.symm
  have h1 := dtA_spec h.cop1 (n - i)
  have h2 := dtA_spec h.cop1 (n - j)
  rw [e, h2] at h1
  push_cast at h1
  have : ((i : ℤ) : ZMod p) = ((j : ℤ) : ZMod p) := by
    have := congrArg (fun x => (n : ZMod p) - x) h1; simp at this; exact_mod_cast this.symm
  have := (ZMod.intCast_eq_intCast_iff' (i : ℤ) j p).1 this
  have hi' : ((i : ℤ) % p) = i := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hi)
  have hj' : ((j : ℤ) % p) = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)
  rw [hi', hj'] at this; exact_mod_cast this

lemma dt_gamma_lt {x n m : ℕ} (hm : 0 < m) {k : ℤ} (hk : k ≤ n) (h : (x : ℤ) * m ≤ k) :
    x < n / m + 1 := by
  have : x * m ≤ n := by exact_mod_cast h.trans hk
  have := (Nat.le_div_iff_mul_le hm).2 this
  omega

lemma dt_gamma_ge {x n m : ℕ} (hm : 0 < m) {k : ℤ} (hk : (n : ℤ) < k) (h : k ≤ (x : ℤ) * m) :
    n / m + 1 ≤ x := by
  have : n < x * m := by exact_mod_cast lt_of_lt_of_le hk h
  have := (Nat.div_lt_iff_lt_mul hm).2 this
  omega

/-- the residue sets of Bzdęga's cases 1, 3a, 3b. -/
def dtS1 (p q' r' : ℕ) : Finset ℕ := (range p).filter (fun a => a < q' ∧ a < r' ∧ q' + r' ≤ a + p)
def dtS3a (p q' r' γ : ℕ) : Finset ℕ :=
  (range p).filter (fun a => a < γ ∧ γ + q' + r' ≤ a + 2 * p ∧ a + p < q' + r')
def dtS3b (p q' r' γ : ℕ) : Finset ℕ :=
  (range p).filter (fun a => γ ≤ a ∧ a < γ + q' + r' ∧ q' + r' ≤ a)

/-- membership: if D(k) = 1 then a_k lies in S1 ∪ S3a ∪ S3b (window k ∈ [n−p+1, n]). -/
lemma dt_mem_S {p q r : ℕ} (h : DtTriple p q r) {n : ℕ} (hn : n < p * q * r) {j : ℕ} (hj : j < p)
    (hD : dtD p q r ((n : ℤ) - j) = 1) :
    dtA p q r ((n : ℤ) - j) ∈ dtS1 p (dtA p q r r) (dtA p q r q)
      ∪ dtS3a p (dtA p q r r) (dtA p q r q) (n / (q * r) + 1)
      ∪ dtS3b p (dtA p q r r) (dtA p q r q) (n / (q * r) + 1) := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have hp2 := h.hp; have hq2 := h.hq; have hr2 := h.hr
  have hqr : 0 < q * r := by positivity
  set k : ℤ := (n : ℤ) - j with hk
  have hrange : -((q * r + r * p + p * q : ℕ) : ℤ) < k - q - r := by
    push_cast
    have : (0:ℤ) ≤ n := by positivity
    have : (j : ℤ) < p := by exact_mod_cast hj
    nlinarith
  have hk2 : k < (p * q * r : ℕ) := by
    have : (n : ℤ) < (p * q * r : ℕ) := by exact_mod_cast hn
    have : (0:ℤ) ≤ j := by positivity
    omega
  obtain ⟨_, hcase⟩ := dt_case_k h hrange hk2
  set a := dtA p q r k
  set q' := dtA p q r r
  set r' := dtA p q r q
  have ha : a < p := dtA_lt _ _ _
  have hknn : k ≤ n := by have : (0:ℤ) ≤ j := by positivity
                          omega
  have hkn : (n : ℤ) < k + p := by have : (j : ℤ) < p := by exact_mod_cast hj
                                   omega
  -- a_{k-q-r} via two subtraction steps
  have s1 := dtA_sub_int p q r k q
  have s2 := dtA_sub_int p q r (k - q) r
  have big : (p : ℤ) + q + r < (r * p : ℕ) + (p * q : ℕ) + 1 := by push_cast; nlinarith
  rcases hcase hD with c | ⟨e0, e2, c1, c2, c3⟩ | ⟨e2, e0, c1, c2, c3⟩
  · simp only [dtS1, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    left; left; exact ⟨ha, c⟩
  · -- case 3a
    have l0 := dt_lemma1_zero e0
    have l2 := dt_lemma1_two h e2
    have g1 : a < n / (q * r) + 1 := dt_gamma_lt hqr hknn l0
    rw [if_pos c2] at s1
    have hlt : dtA p q r (k - q) < q' := by
      have : (dtA p q r (k - q) : ℤ) = a - r' + p := s1
      omega
    rw [if_pos hlt, s1] at s2
    have g2 : n / (q * r) + 1 ≤ dtA p q r (k - q - r) :=
      dt_gamma_ge hqr (k := k - q - r + (r * p : ℕ) + (p * q : ℕ)) (by omega) l2
    simp only [dtS3a, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    left; right
    refine ⟨ha, g1, ?_, c3⟩
    have : (dtA p q r (k - q - r) : ℤ) = a - r' + p - q' + p := s2
    omega
  · -- case 3b
    have l0 := dt_lemma1_zero e0
    have l2 := dt_lemma1_two h e2
    have g1 : n / (q * r) + 1 ≤ a := dt_gamma_ge hqr (k := k + (r * p : ℕ) + (p * q : ℕ)) (by omega) l2
    rw [if_neg (by omega)] at s1
    have hge : ¬ dtA p q r (k - q) < q' := by
      have : (dtA p q r (k - q) : ℤ) = a - r' := by rw [s1]; ring
      omega
    rw [if_neg hge] at s2
    have g2 : dtA p q r (k - q - r) < n / (q * r) + 1 := dt_gamma_lt hqr (k := k - q - r) (by omega) l0
    simp only [dtS3b, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    right
    refine ⟨ha, g1, ?_, c3⟩
    have : (dtA p q r (k - q - r) : ℤ) = a - r' + 0 - q' + 0 := by rw [s2, s1]
    omega

lemma dt_card_S1 (p q' r' : ℕ) :
    (dtS1 p q' r').card ≤ min (min q' r') (min (p - q') (p - r')) := by
  have : dtS1 p q' r' ⊆ Ico (q' + r' - p) (min q' r') := by
    intro a ha; simp only [dtS1, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha ⊢
    omega
  have := Finset.card_le_card this
  rw [Nat.card_Ico] at this
  omega

lemma dt_card_S3a (p q' r' γ : ℕ) :
    (dtS3a p q' r' γ).card ≤ if p < q' + r' then min (q' + r' - p) (2 * p - q' - r') else 0 := by
  split_ifs with hc
  · have : dtS3a p q' r' γ ⊆ Ico (γ + q' + r' - 2 * p) (min γ (q' + r' - p)) := by
      intro a ha; simp only [dtS3a, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha ⊢
      omega
    have := Finset.card_le_card this
    rw [Nat.card_Ico] at this
    omega
  · have : dtS3a p q' r' γ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha; simp only [dtS3a, Finset.mem_filter, Finset.mem_range] at ha
      omega
    rw [this]; simp

lemma dt_card_S3b (p q' r' γ : ℕ) :
    (dtS3b p q' r' γ).card ≤ if p < q' + r' then 0 else min (q' + r') (p - q' - r') := by
  split_ifs with hc
  · have : dtS3b p q' r' γ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha; simp only [dtS3b, Finset.mem_filter, Finset.mem_range] at ha
      omega
    rw [this]; simp
  · have : dtS3b p q' r' γ ⊆ Ico (max γ (q' + r')) (min p (γ + q' + r')) := by
      intro a ha; simp only [dtS3b, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha ⊢
      omega
    have := Finset.card_le_card this
    rw [Nat.card_Ico] at this
    omega

/-- **Bzdęga's Theorem 1, upper half.** With q' = q⁻¹ mod p, r' = r⁻¹ mod p and
α = min(q', r', p−q', p−r'):
a_pqr(n) ≤ α + (if p < q'+r' then min(q'+r'−p, 2p−q'−r') else min(q'+r', p−q'−r')),
which equals Bzdęga's min(2α+β, p−β). -/
theorem dt_bzdega_upper {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (n : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff n
      ≤ ((min (min (dtA p q r r) (dtA p q r q)) (min (p - dtA p q r r) (p - dtA p q r q))
          + (if p < dtA p q r r + dtA p q r q
              then min (dtA p q r r + dtA p q r q - p) (2 * p - dtA p q r r - dtA p q r q)
              else min (dtA p q r r + dtA p q r q) (p - dtA p q r r - dtA p q r q)) : ℕ) : ℤ) := by
  have h : DtTriple p q r :=
    ⟨hp.two_le, hq.two_le, hr.two_le, (Nat.coprime_primes hp hq).2 hpq,
      (Nat.coprime_primes hq hr).2 (Ne.symm hrq), (Nat.coprime_primes hr hp).2 hrp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hn : n < p * q * r
  swap
  · rw [coeff_eq_zero_of_natDegree_lt]
    · positivity
    · rw [natDegree_cyclotomic]
      have h8 := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
      have : (p * q * r).totient < p * q * r := Nat.totient_lt _ (by omega)
      omega
  rw [dt_coeff_eq_sum_D hp hq hr hpq hrp hrq h hn]
  set q' := dtA p q r r
  set r' := dtA p q r q
  set γ := n / (q * r) + 1
  have step1 : ∑ j ∈ range p, dtD p q r ((n : ℤ) - j)
      ≤ ∑ j ∈ range p, (if dtD p q r ((n : ℤ) - j) = 1 then (1 : ℤ) else 0) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j < p := Finset.mem_range.1 hj
    have hrange : -((q * r + r * p + p * q : ℕ) : ℤ) < (n : ℤ) - j - q - r := by
      push_cast
      have : (0:ℤ) ≤ n := by positivity
      have : (j : ℤ) < p := by exact_mod_cast hj'
      have := hp.two_le; have := hq.two_le; have := hr.two_le
      nlinarith
    have hk2 : (n : ℤ) - j < (p * q * r : ℕ) := by
      have : (n : ℤ) < (p * q * r : ℕ) := by exact_mod_cast hn
      have : (0:ℤ) ≤ j := by positivity
      omega
    have := (dt_case_k h hrange hk2).1
    split_ifs with hc <;> omega
  rw [Finset.sum_boole] at step1
  have step2 : ((range p).filter (fun j : ℕ => dtD p q r ((n : ℤ) - j) = 1)).card
      ≤ (dtS1 p q' r' ∪ dtS3a p q' r' γ ∪ dtS3b p q' r' γ).card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => dtA p q r ((n : ℤ) - j))
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
      exact dt_mem_S h hn hj.1 hj.2
    · intro i hi j hj e
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
      exact dtA_inj_window h n hi.1 hj.1 e
  have step3 : (dtS1 p q' r' ∪ dtS3a p q' r' γ ∪ dtS3b p q' r' γ).card
      ≤ (dtS1 p q' r').card + (dtS3a p q' r' γ).card + (dtS3b p q' r' γ).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have c1 := dt_card_S1 p q' r'
  have c2 := dt_card_S3a p q' r' γ
  have c3 := dt_card_S3b p q' r' γ
  have total : ((range p).filter (fun j : ℕ => dtD p q r ((n : ℤ) - j) = 1)).card
      ≤ min (min q' r') (min (p - q') (p - r'))
        + (if p < q' + r' then min (q' + r' - p) (2 * p - q' - r')
           else min (q' + r') (p - q' - r')) := by
    split_ifs at c2 c3 ⊢ <;> omega
  calc ∑ j ∈ range p, dtD p q r ((n : ℤ) - j)
      ≤ (((range p).filter (fun j : ℕ => dtD p q r ((n : ℤ) - j) = 1)).card : ℤ) := by
        simpa using step1
    _ ≤ _ := by exact_mod_cast total

/-- the residue sets of Bzdęga's cases 2, 4a, 4b (where D = −1). -/
def dtS2 (p q' r' : ℕ) : Finset ℕ := (range p).filter (fun a => q' ≤ a ∧ r' ≤ a ∧ a < q' + r')
def dtS4a (p q' r' γ : ℕ) : Finset ℕ :=
  (range p).filter (fun a => r' ≤ a ∧ a < q' ∧ a < γ + r' ∧ γ + q' ≤ a + p)
def dtS4b (p q' r' γ : ℕ) : Finset ℕ :=
  (range p).filter (fun a => q' ≤ a ∧ a < r' ∧ a < γ + q' ∧ γ + r' ≤ a + p)

lemma dt_mem_S_neg {p q r : ℕ} (h : DtTriple p q r) {n : ℕ} (hn : n < p * q * r) {j : ℕ}
    (hj : j < p) (hD : dtD p q r ((n : ℤ) - j) = -1) :
    dtA p q r ((n : ℤ) - j) ∈ dtS2 p (dtA p q r r) (dtA p q r q)
      ∪ dtS4a p (dtA p q r r) (dtA p q r q) (n / (q * r) + 1)
      ∪ dtS4b p (dtA p q r r) (dtA p q r q) (n / (q * r) + 1) := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have hp2 := h.hp; have hq2 := h.hq; have hr2 := h.hr
  have hqr : 0 < q * r := by positivity
  set k : ℤ := (n : ℤ) - j with hk
  have hrange : -((q * r + r * p + p * q : ℕ) : ℤ) < k - q - r := by
    push_cast
    have : (0:ℤ) ≤ n := by positivity
    have : (j : ℤ) < p := by exact_mod_cast hj
    nlinarith
  have hk2 : k < (p * q * r : ℕ) := by
    have : (n : ℤ) < (p * q * r : ℕ) := by exact_mod_cast hn
    have : (0:ℤ) ≤ j := by positivity
    omega
  obtain ⟨_, hcase⟩ := dt_case_k_neg h hrange hk2
  set a := dtA p q r k
  set q' := dtA p q r r
  set r' := dtA p q r q
  have ha : a < p := dtA_lt _ _ _
  have hknn : k ≤ n := by have : (0:ℤ) ≤ j := by positivity
                          omega
  have hkn : (n : ℤ) < k + p := by have : (j : ℤ) < p := by exact_mod_cast hj
                                   omega
  have sq := dtA_sub_int p q r k q
  have sr := dtA_sub_int p q r k r
  have bigq : (p : ℤ) + q ≤ (r * p : ℕ) + (p * q : ℕ) := by push_cast; nlinarith
  have bigr : (p : ℤ) + r ≤ (r * p : ℕ) + (p * q : ℕ) := by push_cast; nlinarith
  rcases hcase hD with c | ⟨e0, e2, c1, c2, c3⟩ | ⟨e2, e0, c1, c2, c3⟩
  · simp only [dtS2, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    left; left; exact ⟨ha, c⟩
  · -- case 4a: E(k−q) = 0, E(k−r) = 2P, r' ≤ a < q'
    have l0 := dt_lemma1_zero e0
    have l2 := dt_lemma1_two h e2
    rw [if_neg (by omega)] at sq
    rw [if_pos c2] at sr
    have g1 : dtA p q r (k - q) < n / (q * r) + 1 :=
      dt_gamma_lt hqr (k := k - q) (by have : (0:ℤ) ≤ q := by positivity
                                       omega) l0
    have g2 : n / (q * r) + 1 ≤ dtA p q r (k - r) :=
      dt_gamma_ge hqr (k := k - r + (r * p : ℕ) + (p * q : ℕ)) (by omega) l2
    simp only [dtS4a, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    left; right
    refine ⟨ha, c1, c2, ?_, ?_⟩
    · have : (dtA p q r (k - q) : ℤ) = a - r' := by rw [sq]; ring
      omega
    · have : (dtA p q r (k - r) : ℤ) = a - q' + p := sr
      omega
  · -- case 4b: E(k−q) = 2P, E(k−r) = 0, q' ≤ a < r'
    have l0 := dt_lemma1_zero e0
    have l2 := dt_lemma1_two h e2
    rw [if_neg (by omega)] at sr
    rw [if_pos c2] at sq
    have g1 : dtA p q r (k - r) < n / (q * r) + 1 :=
      dt_gamma_lt hqr (k := k - r) (by have : (0:ℤ) ≤ r := by positivity
                                       omega) l0
    have g2 : n / (q * r) + 1 ≤ dtA p q r (k - q) :=
      dt_gamma_ge hqr (k := k - q + (r * p : ℕ) + (p * q : ℕ)) (by omega) l2
    simp only [dtS4b, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    right
    refine ⟨ha, c1, c2, ?_, ?_⟩
    · have : (dtA p q r (k - r) : ℤ) = a - q' := by rw [sr]; ring
      omega
    · have : (dtA p q r (k - q) : ℤ) = a - r' + p := sq
      omega

lemma dt_card_S2 (p q' r' : ℕ) :
    (dtS2 p q' r').card ≤ min (min q' r') (min (p - q') (p - r')) := by
  have : dtS2 p q' r' ⊆ Ico (max q' r') (min p (q' + r')) := by
    intro a ha; simp only [dtS2, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha ⊢
    omega
  have := Finset.card_le_card this
  rw [Nat.card_Ico] at this
  omega

lemma dt_card_S4a (p q' r' γ : ℕ) :
    (dtS4a p q' r' γ).card ≤ if r' ≤ q' then min (q' - r') (p + r' - q') else 0 := by
  split_ifs with hc
  · have : dtS4a p q' r' γ ⊆ Ico (max r' (γ + q' - p)) (min q' (γ + r')) := by
      intro a ha; simp only [dtS4a, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha ⊢
      omega
    have := Finset.card_le_card this
    rw [Nat.card_Ico] at this
    omega
  · have : dtS4a p q' r' γ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha; simp only [dtS4a, Finset.mem_filter, Finset.mem_range] at ha
      omega
    rw [this]; simp

lemma dt_card_S4b (p q' r' γ : ℕ) :
    (dtS4b p q' r' γ).card ≤ if r' ≤ q' then 0 else min (r' - q') (p + q' - r') := by
  split_ifs with hc
  · have : dtS4b p q' r' γ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha; simp only [dtS4b, Finset.mem_filter, Finset.mem_range] at ha
      omega
    rw [this]; simp
  · have : dtS4b p q' r' γ ⊆ Ico (max q' (γ + r' - p)) (min r' (γ + q')) := by
      intro a ha; simp only [dtS4b, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha ⊢
      omega
    have := Finset.card_le_card this
    rw [Nat.card_Ico] at this
    omega

/-- **Bzdęga's Theorem 1, lower half.** With q', r', α as in `dt_bzdega_upper`:
−a_pqr(n) ≤ α + min(|q'−r'|, p−|q'−r'|). -/
theorem dt_bzdega_lower {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (n : ℕ) :
    -(cyclotomic (p * q * r) ℤ).coeff n
      ≤ ((min (min (dtA p q r r) (dtA p q r q)) (min (p - dtA p q r r) (p - dtA p q r q))
          + (if dtA p q r q ≤ dtA p q r r
              then min (dtA p q r r - dtA p q r q) (p + dtA p q r q - dtA p q r r)
              else min (dtA p q r q - dtA p q r r) (p + dtA p q r r - dtA p q r q)) : ℕ) : ℤ) := by
  have h : DtTriple p q r :=
    ⟨hp.two_le, hq.two_le, hr.two_le, (Nat.coprime_primes hp hq).2 hpq,
      (Nat.coprime_primes hq hr).2 (Ne.symm hrq), (Nat.coprime_primes hr hp).2 hrp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hn : n < p * q * r
  swap
  · rw [coeff_eq_zero_of_natDegree_lt]
    · simp only [neg_zero]; positivity
    · rw [natDegree_cyclotomic]
      have h8 := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
      have : (p * q * r).totient < p * q * r := Nat.totient_lt _ (by omega)
      omega
  rw [dt_coeff_eq_sum_D hp hq hr hpq hrp hrq h hn, ← Finset.sum_neg_distrib]
  set q' := dtA p q r r
  set r' := dtA p q r q
  set γ := n / (q * r) + 1
  have step1 : ∑ j ∈ range p, -dtD p q r ((n : ℤ) - j)
      ≤ ∑ j ∈ range p, (if dtD p q r ((n : ℤ) - j) = -1 then (1 : ℤ) else 0) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j < p := Finset.mem_range.1 hj
    have hrange : -((q * r + r * p + p * q : ℕ) : ℤ) < (n : ℤ) - j - q - r := by
      push_cast
      have : (0:ℤ) ≤ n := by positivity
      have : (j : ℤ) < p := by exact_mod_cast hj'
      have := hp.two_le; have := hq.two_le; have := hr.two_le
      nlinarith
    have hk2 : (n : ℤ) - j < (p * q * r : ℕ) := by
      have : (n : ℤ) < (p * q * r : ℕ) := by exact_mod_cast hn
      have : (0:ℤ) ≤ j := by positivity
      omega
    have := (dt_case_k_neg h hrange hk2).1
    split_ifs with hc <;> omega
  rw [Finset.sum_boole] at step1
  have step2 : ((range p).filter (fun j : ℕ => dtD p q r ((n : ℤ) - j) = -1)).card
      ≤ (dtS2 p q' r' ∪ dtS4a p q' r' γ ∪ dtS4b p q' r' γ).card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => dtA p q r ((n : ℤ) - j))
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
      exact dt_mem_S_neg h hn hj.1 hj.2
    · intro i hi j hj e
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
      exact dtA_inj_window h n hi.1 hj.1 e
  have step3 : (dtS2 p q' r' ∪ dtS4a p q' r' γ ∪ dtS4b p q' r' γ).card
      ≤ (dtS2 p q' r').card + (dtS4a p q' r' γ).card + (dtS4b p q' r' γ).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have c1 := dt_card_S2 p q' r'
  have c2 := dt_card_S4a p q' r' γ
  have c3 := dt_card_S4b p q' r' γ
  have total : ((range p).filter (fun j : ℕ => dtD p q r ((n : ℤ) - j) = -1)).card
      ≤ min (min q' r') (min (p - q') (p - r'))
        + (if r' ≤ q' then min (q' - r') (p + r' - q')
           else min (r' - q') (p + q' - r')) := by
    split_ifs at c2 c3 ⊢ <;> omega
  calc ∑ j ∈ range p, -dtD p q r ((n : ℤ) - j)
      ≤ (((range p).filter (fun j : ℕ => dtD p q r ((n : ℤ) - j) = -1)).card : ℤ) := by
        simpa using step1
    _ ≤ _ := by exact_mod_cast total

/-! ## Brick 5: the Zhao–Zhang form of the ternary coefficients -/

/-- χ_k(m) in Zhao–Zhang's notation, with t = k − m r:
+1 if (t − q) mod pq < p, −1 if t mod pq < p, else 0. -/
def dtχ (p q r : ℕ) (k m : ℤ) : ℤ :=
  (if (k - m * r - q) % ((p * q : ℕ) : ℤ) < p then 1 else 0)
    - (if (k - m * r) % ((p * q : ℕ) : ℤ) < p then 1 else 0)

lemma dt_N_diff {n p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ n) {u : ℤ} (hu : (p : ℤ) - n ≤ u) :
    dtN n u - dtN n (u - p) = if u % (n : ℤ) < p then 1 else 0 := by
  have hn : (0 : ℤ) < n := by omega
  have hmod := Int.emod_add_mul_ediv u n
  have h0 := Int.emod_nonneg u hn.ne'
  have h1 := Int.emod_lt_of_pos u hn
  set c := u % (n : ℤ)
  set a := u / (n : ℤ)
  unfold dtN
  by_cases hc : c < p
  · rw [if_pos hc]
    have e : (u - p) / n = a - 1 := by
      have : u - p = (c - p + n) + n * (a - 1) := by linarith
      rw [this, Int.add_mul_ediv_left _ _ hn.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      ring
    rw [e]
    by_cases hu0 : u < 0
    · exfalso
      have : c = u + n := by
        rw [show c = u % n from rfl, ← Int.add_emod_right u n]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · rw [if_neg hu0]
      by_cases hup : u - p < 0
      · rw [if_pos hup]
        have : u / (n : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
        rw [this]; ring
      · rw [if_neg hup]; ring
  · rw [if_neg hc]
    have e : (u - p) / n = a := by
      have : u - p = (c - p) + n * a := by linarith
      rw [this, Int.add_mul_ediv_left _ _ hn.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      ring
    rw [e]
    by_cases hu0 : u < 0
    · have hup : u - p < 0 := by omega
      rw [if_pos hu0, if_pos hup]; ring
    · have hup : ¬ u - p < 0 := by
        intro h
        -- 0 ≤ u < p ≤ n ⇒ c = u < p
        have : c = u := Int.emod_eq_of_lt (by omega) (by omega)
        omega
      rw [if_neg hu0, if_neg hup]; ring

lemma dtw_chi {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {t : ℤ} (ht : 0 ≤ t) :
    dtw p q t = (if t % ((p * q : ℕ) : ℤ) < p then 1 else 0)
      - (if (t - q) % ((p * q : ℕ) : ℤ) < p then 1 else 0) := by
  have hpq : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
  have hpq2 : p + q ≤ p * q := by nlinarith
  have e1 := dt_N_diff (n := p * q) (p := p) (by omega) hpq (u := t) (by push_cast at *; omega)
  have e2 := dt_N_diff (n := p * q) (p := p) (by omega) hpq (u := t - q)
    (by have : ((p + q : ℕ) : ℤ) ≤ ((p * q : ℕ) : ℤ) := by exact_mod_cast hpq2
        push_cast at *; omega)
  unfold dtw
  rw [show t - p - q = t - q - p by ring]
  linear_combination e1 - e2

/-- Zhao–Zhang form: a_pqr(k) = −Σ_{m r ≤ k} a_pq(m) χ_k(m). -/
theorem dt_zz {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (k : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff k
      = -∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
          (cyclotomic (p * q) ℤ).coeff m * (if m * r ≤ k then dtχ p q r k m else 0) := by
  rw [dt_ternary_coeff hp hq hr hpq hrp hrq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  split_ifs with h
  · rw [dtw_chi hp.two_le hq.two_le (by push_cast; omega)]
    unfold dtχ
    push_cast
    rw [show (k : ℤ) - m * r - q = k - m * r - q from rfl]
    ring
  · rw [dtw_neg p q (by push_cast; omega)]; ring

lemma dtχ_periodic (p q r : ℕ) (k m : ℤ) (T : ℤ) :
    dtχ p q r (k + T * ((p * q : ℕ) : ℤ)) m = dtχ p q r k m := by
  unfold dtχ
  rw [show k + T * ((p * q : ℕ) : ℤ) - m * r - q = (k - m * r - q) + T * ((p * q : ℕ) : ℤ) by ring,
    show k + T * ((p * q : ℕ) : ℤ) - m * r = (k - m * r) + T * ((p * q : ℕ) : ℤ) by ring,
    Int.add_mul_emod_self_right, Int.add_mul_emod_self_right]

lemma dt_natDegree_lt {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (cyclotomic (p * q * r) ℤ).natDegree < p * q * r := by
  rw [natDegree_cyclotomic]
  have h8 := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  exact Nat.totient_lt _ (by omega)

/-- Zhao–Zhang's Theorem 2.17: Σ_m a_pq(m) χ_k(m) = 0 for every k. -/
theorem dt_zz0 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (k : ℤ) :
    ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
      (cyclotomic (p * q) ℤ).coeff m * dtχ p q r k m = 0 := by
  set M := (cyclotomic (p * q) ℤ).natDegree + 1
  set T : ℕ := k.natAbs + M * r + p * q * r
  have hpq1 : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
  have hK : 0 ≤ k + (T : ℤ) * ((p * q : ℕ) : ℤ) := by
    have : (T : ℤ) ≤ (T : ℤ) * ((p * q : ℕ) : ℤ) := by
      have : (1 : ℤ) ≤ ((p * q : ℕ) : ℤ) := by exact_mod_cast hpq1
      nlinarith
    have h1 : k.natAbs ≤ T := by simp only [T]; omega
    have h2 : (k.natAbs : ℤ) ≤ T := by exact_mod_cast h1
    have h3 : -k ≤ (k.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs k
    omega
  set K : ℕ := (k + (T : ℤ) * ((p * q : ℕ) : ℤ)).toNat
  have hKe : (K : ℤ) = k + (T : ℤ) * ((p * q : ℕ) : ℤ) := Int.toNat_of_nonneg hK
  have hTK : (T : ℤ) - k.natAbs ≤ K := by
    rw [hKe]
    have : (T : ℤ) ≤ (T : ℤ) * ((p * q : ℕ) : ℤ) := by
      have : (1 : ℤ) ≤ ((p * q : ℕ) : ℤ) := by exact_mod_cast hpq1
      nlinarith
    have : -(k.natAbs : ℤ) ≤ k := by rw [Int.natCast_natAbs]; exact neg_abs_le k
    omega
  have hTK' : M * r + p * q * r ≤ K := by
    have e : (T : ℤ) - k.natAbs = ((M * r + p * q * r : ℕ) : ℤ) := by
      simp only [T]; push_cast; ring
    have : ((M * r + p * q * r : ℕ) : ℤ) ≤ K := by rw [← e]; exact hTK
    exact_mod_cast this
  have h0 : (cyclotomic (p * q * r) ℤ).coeff K = 0 :=
    coeff_eq_zero_of_natDegree_lt (by have := dt_natDegree_lt hp hq hr; omega)
  rw [dt_zz hp hq hr hpq hrp hrq K, neg_eq_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm' : m < M := Finset.mem_range.1 hm
  have : m * r ≤ K := by
    have : m * r ≤ M * r := Nat.mul_le_mul_right r hm'.le
    omega
  rw [if_pos this, hKe, dtχ_periodic]

/-- Zhao–Zhang form, upper version: a_pqr(k) = Σ_{m r > k} a_pq(m) χ_k(m). -/
theorem dt_zz_upper {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (k : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff k
      = ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
          (cyclotomic (p * q) ℤ).coeff m * (if k < m * r then dtχ p q r k m else 0) := by
  have h0 := dt_zz0 hp hq hr hpq hrp hrq k
  have split : ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
      (cyclotomic (p * q) ℤ).coeff m * dtχ p q r k m
      = ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
          (cyclotomic (p * q) ℤ).coeff m * (if m * r ≤ k then dtχ p q r k m else 0)
        + ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
          (cyclotomic (p * q) ℤ).coeff m * (if k < m * r then dtχ p q r k m else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases h1 : m * r ≤ k
    · rw [if_pos h1, if_neg (by omega)]; ring
    · rw [if_neg h1, if_pos (by omega)]; ring
  rw [dt_zz hp hq hr hpq hrp hrq k]
  linarith

lemma dtχ_congr (p q r : ℕ) {k k' : ℤ} (h : k ≡ k' [ZMOD ((p * q : ℕ) : ℤ)]) (m : ℤ) :
    dtχ p q r k m = dtχ p q r k' m := by
  obtain ⟨t, ht⟩ := (Int.ModEq.dvd h)
  rw [show k' = k + t * ((p * q : ℕ) : ℤ) by linarith, dtχ_periodic]

lemma dtχ_r_congr (p q : ℕ) {r r' : ℕ} (h : r ≡ r' [MOD p * q]) (k m : ℤ) :
    dtχ p q r k m = dtχ p q r' k m := by
  have h' : (r : ℤ) ≡ r' [ZMOD ((p * q : ℕ) : ℤ)] := by exact_mod_cast (Int.natCast_modEq_iff.2 h)
  obtain ⟨t, ht⟩ := (Int.ModEq.dvd h')
  have e : k - m * r' = (k - m * r) + (-(m * t)) * ((p * q : ℕ) : ℤ) := by
    rw [show (r' : ℤ) = r + ((p * q : ℕ) : ℤ) * t by linarith]; ring
  unfold dtχ
  rw [e, show (k - m * r) + -(m * t) * ((p * q : ℕ) : ℤ) - q
      = (k - m * r - q) + -(m * t) * ((p * q : ℕ) : ℤ) by ring,
    Int.add_mul_emod_self_right, Int.add_mul_emod_self_right]

/-- The Zhao–Zhang partial sums PS(i, j) = Σ_{m ≥ j} a_pq(m) χ_i(m). -/
noncomputable def dtPS (p q r : ℕ) (i : ℤ) (j : ℕ) : ℤ :=
  ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
    (cyclotomic (p * q) ℤ).coeff m * (if j ≤ m then dtχ p q r i m else 0)

/-- Every coefficient is a partial sum (Corollary 2.16). -/
theorem dt_coeff_eq_PS {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (k : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff k = dtPS p q r k (k / r + 1) := by
  rw [dt_zz_upper hp hq hr hpq hrp hrq k]
  unfold dtPS
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hr0 := hr.pos
  have : k < m * r ↔ k / r + 1 ≤ m := by
    rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hr0]
  by_cases h : k < m * r
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]

/-- Every partial sum is a coefficient of Φ_{pqr'} for a prime r' ≡ r (mod pq) with r' ≥ pq. -/
theorem dt_PS_realize {p q r r' : ℕ} (hp : p.Prime) (hq : q.Prime) (hr' : r'.Prime)
    (hpq : p ≠ q) (hcong : r ≡ r' [MOD p * q]) (hbig : p * q ≤ r') (i : ℤ) (j : ℕ) :
    ∃ K : ℕ, (cyclotomic (p * q * r') ℤ).coeff K = dtPS p q r i j := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hpq2 : p + q ≤ p * q := by nlinarith
  have hrp : r' ≠ p := by
    intro h; rw [h] at hbig; have : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2; omega
  have hrq : r' ≠ q := by
    intro h; rw [h] at hbig; have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2; omega
  have hPS : dtPS p q r i j = dtPS p q r' i j := by
    unfold dtPS; refine Finset.sum_congr rfl (fun m _ => ?_); rw [dtχ_r_congr p q hcong]
  rw [hPS]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · -- j = 0: the full sum vanishes; take K beyond the degree
    refine ⟨p * q * r', ?_⟩
    rw [coeff_eq_zero_of_natDegree_lt (dt_natDegree_lt hp hq hr')]
    unfold dtPS; subst hj
    simp only [Nat.zero_le, if_true]
    exact (dt_zz0 hp hq hr' hpq hrp hrq i).symm
  · have hn : (0 : ℤ) < ((p * q : ℕ) : ℤ) := by positivity
    set c : ℤ := (i - ((j - 1) * r' : ℕ)) % ((p * q : ℕ) : ℤ)
    have c0 : 0 ≤ c := Int.emod_nonneg _ hn.ne'
    have c1 : c < ((p * q : ℕ) : ℤ) := Int.emod_lt_of_pos _ hn
    set K : ℕ := (j - 1) * r' + c.toNat
    have hKc : (K : ℤ) = ((j - 1) * r' : ℕ) + c := by
      simp only [K]; push_cast; rw [Int.toNat_of_nonneg c0]
    have hKmod : (K : ℤ) ≡ i [ZMOD ((p * q : ℕ) : ℤ)] := by
      rw [hKc]
      have := Int.emod_emod_of_dvd (i - ((j - 1) * r' : ℕ)) (dvd_refl ((p * q : ℕ) : ℤ))
      show (((j - 1) * r' : ℕ) + c) % _ = i % _
      rw [Int.add_emod, show c % ((p * q : ℕ) : ℤ) = c from Int.emod_eq_of_lt c0 c1]
      simp only [c]
      rw [← Int.add_emod, show (((j - 1) * r' : ℕ) : ℤ) + (i - ((j - 1) * r' : ℕ)) = i by ring]
    have hKlo : (j - 1) * r' ≤ K := Nat.le_add_right _ _
    have hKhi : K < j * r' := by
      have : c.toNat < p * q := by omega
      have : j * r' = (j - 1) * r' + r' := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        ring
      omega
    refine ⟨K, ?_⟩
    rw [dt_zz_upper hp hq hr' hpq hrp hrq K]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [dtχ_congr p q r' hKmod]
    by_cases hm : j ≤ m
    · have : K < m * r' := lt_of_lt_of_le hKhi (Nat.mul_le_mul_right r' hm)
      rw [if_pos this, if_pos hm]
    · have : m * r' ≤ (j - 1) * r' := Nat.mul_le_mul_right r' (by omega)
      rw [if_neg (by omega), if_neg hm]

lemma dt_reverse_X_pow_sub_one (n : ℕ) (hn : 1 ≤ n) :
    reverse ((X : ℤ[X]) ^ n - 1) = -((X : ℤ[X]) ^ n - 1) := by
  rw [sub_eq_add_neg, ← C_1, ← C_neg, reverse_add_C, natDegree_X_pow]
  have : reverse ((X : ℤ[X]) ^ n) = 1 := by
    rw [show (X : ℤ[X]) ^ n = 1 * X ^ n by ring, reverse_mul_X_pow]
    simpa using reverse_C (1 : ℤ)
  rw [this]; simp only [C_neg, C_1]; ring

/-- Φ_pq is palindromic. -/
theorem dt_cyclotomic_pq_reverse {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    reverse (cyclotomic (p * q) ℤ) = cyclotomic (p * q) ℤ := by
  have h := dt_cyclotomic_pq_mul hp hq hpq ℤ
  have h2 := congrArg reverse h
  rw [reverse_mul_of_domain, reverse_mul_of_domain, reverse_mul_of_domain,
    dt_reverse_X_pow_sub_one _ hp.one_lt.le, dt_reverse_X_pow_sub_one _ hq.one_lt.le,
    dt_reverse_X_pow_sub_one _ (Nat.mul_pos hp.pos hq.pos),
    show (X : ℤ[X]) - 1 = X ^ 1 - 1 by ring, dt_reverse_X_pow_sub_one _ le_rfl, ← pow_one X] at h2
  rw [pow_one] at h2
  have hV : ((X : ℤ[X]) ^ p - 1) * (X ^ q - 1) ≠ 0 := by
    apply mul_ne_zero <;> exact X_pow_sub_C_ne_zero (by first | exact hp.pos | exact hq.pos) 1
  apply mul_right_cancel₀ hV
  rw [h]
  linear_combination h2

lemma dt_cyclotomic_pq_symm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {m : ℕ}
    (hm : m ≤ (cyclotomic (p * q) ℤ).natDegree) :
    (cyclotomic (p * q) ℤ).coeff m
      = (cyclotomic (p * q) ℤ).coeff ((cyclotomic (p * q) ℤ).natDegree - m) := by
  conv_lhs => rw [← dt_cyclotomic_pq_reverse hp hq hpq]
  rw [coeff_reverse, revAt_le hm]

lemma dtχ_reflect (p q : ℕ) {r r2 : ℕ} (h : p * q ∣ r + r2) (i : ℤ) (N m : ℕ) (hm : m ≤ N) :
    dtχ p q r2 i m = dtχ p q r (i + (N : ℤ) * r) ((N - m : ℕ) : ℤ) := by
  obtain ⟨c, hc⟩ := h
  have hc' : (r2 : ℤ) = -r + ((p * q : ℕ) : ℤ) * c := by
    have : ((r + r2 : ℕ) : ℤ) = ((p * q * c : ℕ) : ℤ) := by rw [hc]
    push_cast at this ⊢; linarith
  have e1 : i - (m : ℤ) * r2 = (i + N * r - ((N - m : ℕ) : ℤ) * r) + (-(m * c : ℤ)) * ((p * q : ℕ) : ℤ) := by
    rw [hc']; push_cast [hm]; ring
  unfold dtχ
  rw [e1, show (i + N * r - ((N - m : ℕ) : ℤ) * r) + (-(m * c : ℤ)) * ((p * q : ℕ) : ℤ) - q
      = (i + N * r - ((N - m : ℕ) : ℤ) * r - q) + (-(m * c : ℤ)) * ((p * q : ℕ) : ℤ) by ring,
    Int.add_mul_emod_self_right, Int.add_mul_emod_self_right]

/-- r ↦ −r (mod pq) symmetry of the partial sums. -/
theorem dt_PS_reflect {p q r r2 : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (h : p * q ∣ r + r2) (i : ℤ) {j : ℕ}
    (hj : j ≤ (cyclotomic (p * q) ℤ).natDegree + 1) :
    dtPS p q r2 i j
      = -dtPS p q r (i + ((cyclotomic (p * q) ℤ).natDegree : ℤ) * r)
          ((cyclotomic (p * q) ℤ).natDegree + 1 - j) := by
  set N := (cyclotomic (p * q) ℤ).natDegree
  set a := fun m => (cyclotomic (p * q) ℤ).coeff m
  set i' := i + (N : ℤ) * r
  have h0 := dt_zz0 hp hq hr hpq hrp hrq i'
  unfold dtPS
  rw [← Finset.sum_range_reflect]
  have step : ∀ m ∈ range (N + 1),
      (cyclotomic (p * q) ℤ).coeff (N + 1 - 1 - m)
        * (if j ≤ N + 1 - 1 - m then dtχ p q r2 i ((N + 1 - 1 - m : ℕ) : ℤ) else 0)
      = (cyclotomic (p * q) ℤ).coeff m * dtχ p q r i' m
        - (cyclotomic (p * q) ℤ).coeff m * (if N + 1 - j ≤ m then dtχ p q r i' m else 0) := by
    intro m hm
    have hm' : m ≤ N := by have := Finset.mem_range.1 hm; omega
    have e1 : N + 1 - 1 - m = N - m := by omega
    rw [e1, ← dt_cyclotomic_pq_symm hp hq hpq hm', dtχ_reflect p q h i N (N - m) (by omega),
      show N - (N - m) = m by omega]
    by_cases hc : j ≤ N - m
    · rw [if_pos hc, if_neg (by omega)]; ring
    · rw [if_neg hc, if_pos (by omega)]; ring
  rw [Finset.sum_congr rfl step, Finset.sum_sub_distrib, h0]
  ring

/-- c occurs as a coefficient of Φ_pqr. -/
def dtCV (p q r : ℕ) (c : ℤ) : Prop := ∃ n, (cyclotomic (p * q * r) ℤ).coeff n = c

lemma dtCV_swap {p q r : ℕ} {c : ℤ} (h : dtCV p q r c) : dtCV p r q c := by
  obtain ⟨n, hn⟩ := h; exact ⟨n, by rw [mul_right_comm]; exact hn⟩

lemma dtCV_zero {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) : dtCV p q r 0 :=
  ⟨p * q * r, coeff_eq_zero_of_natDegree_lt (dt_natDegree_lt hp hq hr)⟩

lemma dt_PS_big {p q r : ℕ} (i : ℤ) {j : ℕ} (hj : (cyclotomic (p * q) ℤ).natDegree + 1 < j) :
    dtPS p q r i j = 0 := by
  unfold dtPS
  refine Finset.sum_eq_zero (fun m hm => ?_)
  have := Finset.mem_range.1 hm
  rw [if_neg (by omega), mul_zero]

/-- Kaplan-type transfer: r ↦ r' ≡ r (mod pq). -/
theorem dtCV_congr {p q r r' : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr' : r'.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (hcong : r ≡ r' [MOD p * q]) (hbig : p * q ≤ r')
    {c : ℤ} (h : dtCV p q r c) : dtCV p q r' c := by
  obtain ⟨n, hn⟩ := h
  rw [dt_coeff_eq_PS hp hq hr hpq hrp hrq] at hn
  obtain ⟨K, hK⟩ := dt_PS_realize hp hq hr' hpq hcong hbig n (n / r + 1)
  exact ⟨K, hK.trans hn⟩

/-- Kaplan-type transfer: r ↦ r2 ≡ −r (mod pq) flips the sign. -/
theorem dtCV_neg {p q r r2 : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr2 : r2.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (hdiv : p * q ∣ r + r2) (hbig : p * q ≤ r2)
    {c : ℤ} (h : dtCV p q r c) : dtCV p q r2 (-c) := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hpq2 : p + q ≤ p * q := by nlinarith
  have hrp2 : r2 ≠ p := by
    intro h; rw [h] at hbig; have : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2; omega
  have hrq2 : r2 ≠ q := by
    intro h; rw [h] at hbig; have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2; omega
  obtain ⟨n, hn⟩ := h
  rw [dt_coeff_eq_PS hp hq hr hpq hrp hrq] at hn
  set N := (cyclotomic (p * q) ℤ).natDegree
  by_cases hj : n / r + 1 ≤ N + 1
  · rw [dt_PS_reflect hp hq hr2 hpq hrp2 hrq2 (by rw [add_comm]; exact hdiv) n hj] at hn
    obtain ⟨K, hK⟩ := dt_PS_realize hp hq hr2 hpq (Nat.ModEq.refl r2) hbig
      ((n : ℤ) + (N : ℤ) * r2) (N + 1 - (n / r + 1))
    exact ⟨K, by rw [hK, ← hn, neg_neg]⟩
  · rw [dt_PS_big _ (by omega)] at hn
    rw [← hn, neg_zero]; exact dtCV_zero hp hq hr2

/-- Dirichlet: a large prime ≡ r (mod pq). -/
lemma dt_dirichlet_pos {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hrp : r ≠ p) (hrq : r ≠ q) (B : ℕ) :
    ∃ r', B < r' ∧ r'.Prime ∧ r ≡ r' [MOD p * q] := by
  have hcop : r.Coprime (p * q) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes hr hp).2 hrp) ((Nat.coprime_primes hr hq).2 hrq)
  obtain ⟨r', h1, h2, h3⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hcop
  exact ⟨r', h1, h2, h3.symm⟩

/-- Dirichlet: a large prime ≡ −r (mod pq). -/
lemma dt_dirichlet_neg {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hrp : r ≠ p) (hrq : r ≠ q) (B : ℕ) :
    ∃ r2, B < r2 ∧ r2.Prime ∧ p * q ∣ r + r2 := by
  have hcop : r.Coprime (p * q) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes hr hp).2 hrp) ((Nat.coprime_primes hr hq).2 hrq)
  have hc : IsCoprime (-(r : ℤ)) ((p * q : ℕ) : ℤ) := by
    rw [IsCoprime.neg_left_iff]; exact Nat.isCoprime_iff_coprime.2 hcop
  obtain ⟨r2, h1, h2, h3⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq B (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hc
  refine ⟨r2, h1, h2, ?_⟩
  have := (Int.ModEq.dvd h3.symm)
  rw [sub_neg_eq_add] at this
  exact_mod_cast (show ((p * q : ℕ) : ℤ) ∣ ((r + r2 : ℕ) : ℤ) by push_cast; rwa [add_comm])

/-! ## Brick 6: reduction to the chain (7) -/

/-- x⁻¹ mod p, as a natural number in [0, p). -/
def dtinv (p x : ℕ) : ℕ := ((x : ZMod p)⁻¹).val

lemma dt_not_dvd {p x : ℕ} (hp : p.Prime) (hx : x.Prime) (hne : x ≠ p) : ¬ p ∣ x := by
  intro h
  rcases (Nat.prime_dvd_prime_iff_eq hp hx).1 h with e
  exact hne e.symm

lemma dtinv_range {p x : ℕ} (hp : p.Prime) (hx : ¬ p ∣ x) : 1 ≤ dtinv p x ∧ dtinv p x ≤ p - 1 := by
  haveI := Fact.mk hp
  have h0 : (x : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h1 : ((x : ZMod p)⁻¹) ≠ 0 := inv_ne_zero h0
  have := ZMod.val_lt ((x : ZMod p)⁻¹)
  have := (ZMod.val_pos (n := p)).2 h1
  unfold dtinv; omega

lemma dtinv_neg {p x y : ℕ} (hp : p.Prime) (hx : ¬ p ∣ x) (h : p ∣ x + y) :
    dtinv p y = p - dtinv p x := by
  haveI := Fact.mk hp
  have h0 : (x : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hy : (y : ZMod p) = -(x : ZMod p) := by
    have : ((x + y : ℕ) : ZMod p) = 0 := by rwa [ZMod.natCast_eq_zero_iff]
    push_cast at this; linear_combination this
  haveI : NeZero ((x : ZMod p)⁻¹) := ⟨inv_ne_zero h0⟩
  unfold dtinv; rw [hy, inv_neg, ZMod.val_neg_of_ne_zero]

lemma dtinv_congr {p x y : ℕ} (h : x ≡ y [MOD p]) : dtinv p x = dtinv p y := by
  unfold dtinv; rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 h]

/-- The working state: q, r primes above p, distinct, and c a coefficient of Φ_pqr. -/
def dtGood (p q r : ℕ) (c : ℤ) : Prop :=
  q.Prime ∧ r.Prime ∧ p < q ∧ p < r ∧ q ≠ r ∧ dtCV p q r c

lemma dtGood_swap {p q r : ℕ} {c : ℤ} (h : dtGood p q r c) : dtGood p r q c :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.1.symm, dtCV_swap h.2.2.2.2.2⟩

lemma dtGood_posR {p q r : ℕ} (hp : p.Prime) {c : ℤ} (h : dtGood p q r c) (B : ℕ) :
    ∃ r2, dtGood p q r2 c ∧ dtinv p r2 = dtinv p r ∧ B < r2 := by
  obtain ⟨hq, hr, hpq, hpr, hqr, hc⟩ := h
  obtain ⟨r2, h1, h2, h3⟩ := dt_dirichlet_pos hp hq hr (by omega) hqr.symm (B + q + p * q)
  have hc2 := dtCV_congr hp hq hr h2 (by omega) (by omega) hqr.symm h3 (by omega) hc
  refine ⟨r2, ⟨hq, h2, hpq, by omega, by omega, hc2⟩, ?_, by omega⟩
  exact (dtinv_congr (Nat.ModEq.of_mul_right q h3)).symm

lemma dtGood_negR {p q r : ℕ} (hp : p.Prime) {c : ℤ} (h : dtGood p q r c) (B : ℕ) :
    ∃ r2, dtGood p q r2 (-c) ∧ dtinv p r2 = p - dtinv p r ∧ B < r2 := by
  obtain ⟨hq, hr, hpq, hpr, hqr, hc⟩ := h
  obtain ⟨r2, h1, h2, h3⟩ := dt_dirichlet_neg hp hq hr (by omega) hqr.symm (B + q + p * q)
  have hc2 := dtCV_neg hp hq hr h2 (by omega) (by omega) hqr.symm h3 (by omega) hc
  refine ⟨r2, ⟨hq, h2, hpq, by omega, by omega, hc2⟩, ?_, by omega⟩
  exact dtinv_neg hp (dt_not_dvd hp hr (by omega)) (dvd_trans (dvd_mul_right p q) h3)

lemma dtGood_negQ {p q r : ℕ} (hp : p.Prime) {c : ℤ} (h : dtGood p q r c) :
    ∃ q2, dtGood p q2 r (-c) ∧ dtinv p q2 = p - dtinv p q := by
  obtain ⟨q2, h1, h2, _⟩ := dtGood_negR hp (dtGood_swap h) 0
  exact ⟨q2, dtGood_swap h1, h2⟩

/-- the chain (7): 1 ≤ p − q* ≤ r* < p − r* ≤ q* ≤ p − 1. -/
def dtChain (p a b : ℕ) : Prop := 1 ≤ p - a ∧ p - a ≤ b ∧ b < p - b ∧ p - b ≤ a ∧ a ≤ p - 1

lemma dt_odd_ne {p a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : 2 * a ≠ p := by
  intro h
  have : 2 ∣ p := ⟨a, h.symm⟩
  rcases (Nat.dvd_prime hp).1 this with h2 | h2 <;> omega

/-- **Lemma 2.12** (without Bachman–Moree): any coefficient value of a ternary Φ_pqr
reappears, up to sign, for a triple p < q2 < r2 satisfying the chain (7). -/
theorem dt_reduction {p q r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {c : ℤ} (h : dtGood p q r c) :
    ∃ q2 r2 c2, dtGood p q2 r2 c2 ∧ q2 < r2 ∧ |c2| = |c| ∧ dtChain p (dtinv p q2) (dtinv p r2) := by
  -- step 1: make min(q*, p−q*) ≤ min(r*, p−r*)
  have step1 : ∃ q1 r1, dtGood p q1 r1 c ∧
      min (dtinv p q1) (p - dtinv p q1) ≤ min (dtinv p r1) (p - dtinv p r1) := by
    by_cases hc : min (dtinv p q) (p - dtinv p q) ≤ min (dtinv p r) (p - dtinv p r)
    · exact ⟨q, r, h, hc⟩
    · exact ⟨r, q, dtGood_swap h, by omega⟩
  obtain ⟨q1, r1, h1, hm1⟩ := step1
  -- step 2: make q* > p/2
  have step2 : ∃ q2 c2, dtGood p q2 r1 c2 ∧ |c2| = |c| ∧ p < 2 * dtinv p q2 ∧
      min (dtinv p q2) (p - dtinv p q2) ≤ min (dtinv p r1) (p - dtinv p r1) := by
    have hq1 := dtinv_range hp (dt_not_dvd hp h1.1 (by have := h1.2.2.1; omega))
    have hne := dt_odd_ne (a := dtinv p q1) hp hp3
    by_cases hc : p < 2 * dtinv p q1
    · exact ⟨q1, c, h1, rfl, hc, hm1⟩
    · obtain ⟨q2, h2, e2⟩ := dtGood_negQ hp h1
      refine ⟨q2, -c, h2, abs_neg c, by omega, ?_⟩
      rw [e2]; omega
  obtain ⟨q2, c2, h2, habs2, hq2big, hm2⟩ := step2
  -- step 3: make r* < p/2
  have step3 : ∃ r3 c3, dtGood p q2 r3 c3 ∧ |c3| = |c| ∧ 2 * dtinv p r3 < p ∧
      min (dtinv p q2) (p - dtinv p q2) ≤ min (dtinv p r3) (p - dtinv p r3) := by
    have hr1 := dtinv_range hp (dt_not_dvd hp h2.2.1 (by have := h2.2.2.2.1; omega))
    have hne := dt_odd_ne (a := dtinv p r1) hp hp3
    by_cases hc : 2 * dtinv p r1 < p
    · exact ⟨r1, c2, h2, habs2, hc, hm2⟩
    · obtain ⟨r3, h3, e3, _⟩ := dtGood_negR hp h2 0
      refine ⟨r3, -c2, h3, by rw [abs_neg, habs2], by omega, ?_⟩
      rw [e3]; omega
  obtain ⟨r3, c3, h3, habs3, hr3small, hm3⟩ := step3
  -- step 4: make r larger than q
  obtain ⟨r4, h4, e4, hbig⟩ := dtGood_posR hp h3 q2
  refine ⟨q2, r4, c3, h4, hbig, habs3, ?_⟩
  rw [e4]
  have hq2 := dtinv_range hp (dt_not_dvd hp h3.1 (by have := h3.2.2.1; omega))
  have hr3 := dtinv_range hp (dt_not_dvd hp h3.2.1 (by have := h3.2.2.2.1; omega))
  unfold dtChain; omega

/-! ## Brick 7a: the integers [v] of Definition 3.1 -/

/-- the unique u ∈ [0, q) with (x − u p r) mod pq < p. -/
def dtU (p q r : ℕ) (x : ℤ) : ℕ :=
  ((((x - x % (p : ℤ)) : ℤ) : ZMod q) * ((p * r : ℕ) : ZMod q)⁻¹).val

lemma dtU_lt {p q : ℕ} [NeZero q] (r : ℕ) (x : ℤ) : dtU p q r x < q := ZMod.val_lt _

lemma dt_dvd_sub_emod (x n : ℤ) : n ∣ x - x % n :=
  ⟨x / n, by have := Int.emod_add_mul_ediv x n; linarith⟩

lemma dtU_char {p q r : ℕ} (hq : q.Prime) (hpr : ((p * r : ℕ) : ZMod q) ≠ 0) (x : ℤ) {u : ℕ}
    (hu' : u < q) :
    u = dtU p q r x ↔ (q : ℤ) ∣ x - (u * p * r : ℕ) - x % p := by
  haveI := Fact.mk hq
  rw [show x - (u * p * r : ℕ) - x % p = (x - x % p) - ((u * p * r : ℕ) : ℤ) by ring,
    ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hval : ((u : ZMod q)).val = u := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu']
  constructor
  · intro h
    have : (u : ZMod q) = (((x - x % (p : ℤ)) : ℤ) : ZMod q) * ((p * r : ℕ) : ZMod q)⁻¹ := by
      rw [h]; unfold dtU; rw [ZMod.natCast_zmod_val]
    push_cast at this hpr ⊢
    rw [this, mul_assoc _ (p : ZMod q) (r : ZMod q), inv_mul_cancel_right₀ hpr]
  · intro h
    have : (u : ZMod q) = (((x - x % (p : ℤ)) : ℤ) : ZMod q) * ((p * r : ℕ) : ZMod q)⁻¹ := by
      push_cast at h hpr ⊢
      rw [← h, mul_assoc, mul_assoc, ← mul_assoc (p : ZMod q), mul_inv_cancel₀ hpr, mul_one]
    unfold dtU; rw [← this, hval]

lemma dtU_spec {p q r : ℕ} (hp : 1 ≤ p) (hq : q.Prime) (hcop : Nat.Coprime p q)
    (hpr : ((p * r : ℕ) : ZMod q) ≠ 0) (x : ℤ) {u : ℕ} (hu' : u < q) :
    (x - (u * p * r : ℕ)) % ((p * q : ℕ) : ℤ) < p ↔ u = dtU p q r x := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hpq0 : (0 : ℤ) < ((p * q : ℕ) : ℤ) := by push_cast; positivity
  have hIC : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  have hxp0 := Int.emod_nonneg x hp0.ne'
  have hxp1 := Int.emod_lt_of_pos x hp0
  have hpdvd : (p : ℤ) ∣ x - (u * p * r : ℕ) - x % p := by
    have h1 : (p : ℤ) ∣ x - x % p := dt_dvd_sub_emod _ _
    have h2 : (p : ℤ) ∣ ((u * p * r : ℕ) : ℤ) := ⟨u * r, by push_cast; ring⟩
    rw [show x - (u * p * r : ℕ) - x % p = (x - x % p) - ((u * p * r : ℕ) : ℤ) by ring]
    exact dvd_sub h1 h2
  rw [dtU_char hq hpr x hu']
  set y := x - ((u * p * r : ℕ) : ℤ)
  set k := y % ((p * q : ℕ) : ℤ)
  have hk0 : 0 ≤ k := Int.emod_nonneg _ hpq0.ne'
  have hpq_le : (p : ℤ) ≤ ((p * q : ℕ) : ℤ) := by
    push_cast; nlinarith
  constructor
  · intro hk
    -- k ≡ y (mod pq), so k ≡ x (mod p), so k = x % p
    have hdk : ((p * q : ℕ) : ℤ) ∣ y - k := dt_dvd_sub_emod _ _
    have hdp : (p : ℤ) ∣ y - k := dvd_trans ⟨q, by push_cast; ring⟩ hdk
    have hdq : (q : ℤ) ∣ y - k := dvd_trans ⟨p, by push_cast; ring⟩ hdk
    have hkx : k = x % p := by
      have h3 : (p : ℤ) ∣ k - x % p := by
        have := dvd_sub hpdvd hdp
        rw [show y - x % p - (y - k) = k - x % p by ring] at this; exact this
      obtain ⟨t, ht⟩ := h3
      have : t = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : p * t ≤ -(p : ℤ) := by nlinarith
          omega
        · have : (p : ℤ) ≤ p * t := by nlinarith
          omega
      rw [this, mul_zero] at ht; omega
    rw [hkx] at hdq; exact hdq
  · intro hdq
    have hdpq : ((p * q : ℕ) : ℤ) ∣ y - x % p := by
      push_cast; exact hIC.mul_dvd hpdvd hdq
    have : k = x % p := by
      have h1 := (Int.modEq_iff_dvd.2 hdpq)
      unfold Int.ModEq at h1
      rw [show k = y % ((p * q : ℕ) : ℤ) from rfl, ← h1]
      exact Int.emod_eq_of_lt hxp0 (by omega)
    omega

lemma dtU_congr {p q r : ℕ} {x y : ℤ} (h : ((p * q : ℕ) : ℤ) ∣ x - y) : dtU p q r x = dtU p q r y := by
  have hp : (p : ℤ) ∣ x - y := dvd_trans ⟨q, by push_cast; ring⟩ h
  have hq : (q : ℤ) ∣ x - y := dvd_trans ⟨p, by push_cast; ring⟩ h
  have e1 : x % (p : ℤ) = y % p :=
    Int.modEq_iff_dvd.2 (by rw [← neg_sub]; exact (dvd_neg).2 hp)
  unfold dtU
  congr 2
  rw [e1, ZMod.intCast_eq_intCast_iff_dvd_sub]
  rw [show y - y % ↑p - (x - y % ↑p) = -(x - y) by ring]; exact (dvd_neg).2 hq

/-- [v] of Definition 3.1 (v ∈ ℤ). -/
def dtbr (p q r : ℕ) (i v : ℤ) : ℕ := dtU p q r (i - v * q * r - q)

/-- Lemma 3.2: χ(up + vq) = [u = [v]] − [u = [v − r*]] for 0 ≤ u < q. -/
lemma dtχ_at {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hrq : r ≠ q)
    (hrp : r ≠ p) (i v : ℤ) {u : ℕ} (hu : u < q) :
    dtχ p q r i ((u * p : ℕ) + v * q)
      = (if u = dtbr p q r i v then 1 else 0)
        - (if u = dtbr p q r i (v - dtinv p r) then 1 else 0) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hpr : ((p * r : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm
    · exact hrq ((Nat.prime_dvd_prime_iff_eq hq hr).1 h).symm
  have s1 := dtU_spec hp.one_lt.le hq hcop hpr (i - v * q * r - q) hu
  have s2 := dtU_spec hp.one_lt.le hq hcop hpr (i - v * q * r) hu
  -- [v − r*] equals dtU (i − v q r)
  have hR : dtbr p q r i (v - dtinv p r) = dtU p q r (i - v * q * r) := by
    unfold dtbr
    apply dtU_congr
    -- (i − (v − R) q r − q) − (i − v q r) = q (R r − 1)
    haveI := Fact.mk hp
    have hRr : (p : ℤ) ∣ (dtinv p r : ℤ) * r - 1 := by
      have h0 : (r : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact dt_not_dvd hp hr hrp
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      unfold dtinv
      rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ h0, sub_self]
    obtain ⟨t, ht⟩ := hRr
    refine ⟨t, ?_⟩
    push_cast
    linear_combination (q : ℤ) * ht
  unfold dtχ
  rw [hR]
  have e1 : i - (((u * p : ℕ) : ℤ) + v * q) * r - q = (i - v * q * r - q) - ((u * p * r : ℕ) : ℤ) := by
    push_cast; ring
  have e2 : i - (((u * p : ℕ) : ℤ) + v * q) * r = (i - v * q * r) - ((u * p * r : ℕ) : ℤ) := by
    push_cast; ring
  rw [e1, e2]
  unfold dtbr
  by_cases c1 : u = dtU p q r (i - v * q * r - q)
  · rw [if_pos (s1.2 c1), if_pos c1]
    by_cases c2 : u = dtU p q r (i - v * q * r)
    · rw [if_pos (s2.2 c2), if_pos c2]
    · rw [if_neg (fun h => c2 (s2.1 h)), if_neg c2]
  · rw [if_neg (fun h => c1 (s1.1 h)), if_neg c1]
    by_cases c2 : u = dtU p q r (i - v * q * r)
    · rw [if_pos (s2.2 c2), if_pos c2]
    · rw [if_neg (fun h => c2 (s2.1 h)), if_neg c2]
/-- Lam–Leung, polynomial form. If r*p + s*q = p*q + 1 with r ≤ q, s ≤ p, then
 (A·X^{pq} − B)·(X^p − 1)(X^q − 1) = X^{pq}·(X^{pq} − 1)(X − 1), where
 A = (Σ_{i<r} X^{ip})(Σ_{j<s} X^{jq}) and B = (Σ_{r≤i<q} X^{ip})(Σ_{s≤j<p} X^{jq}). -/
lemma dt_lamleung_identity {R : Type*} [CommRing R] {p q r s : ℕ} (hrq : r ≤ q) (hsp : s ≤ p)
    (h : r * p + s * q = p * q + 1) :
    ((∑ i ∈ range r, (X : R[X]) ^ (i * p)) * (∑ j ∈ range s, (X : R[X]) ^ (j * q)) * X ^ (p * q)
      - (∑ i ∈ Ico r q, (X : R[X]) ^ (i * p)) * (∑ j ∈ Ico s p, (X : R[X]) ^ (j * q)))
      * ((X ^ p - 1) * (X ^ q - 1))
      = X ^ (p * q) * ((X ^ (p * q) - 1) * (X - 1)) := by
  have gA : (∑ i ∈ range r, (X : R[X]) ^ (i * p)) * (X ^ p - 1) = X ^ (r * p) - 1 := by
    have := geom_sum_mul ((X : R[X]) ^ p) r
    simpa [← pow_mul, mul_comm] using this
  have gB : (∑ j ∈ range s, (X : R[X]) ^ (j * q)) * (X ^ q - 1) = X ^ (s * q) - 1 := by
    have := geom_sum_mul ((X : R[X]) ^ q) s
    simpa [← pow_mul, mul_comm] using this
  have gC : (∑ i ∈ Ico r q, (X : R[X]) ^ (i * p)) * (X ^ p - 1) = X ^ (q * p) - X ^ (r * p) := by
    have := geom_sum_Ico_mul ((X : R[X]) ^ p) hrq
    simpa [← pow_mul, mul_comm] using this
  have gD : (∑ j ∈ Ico s p, (X : R[X]) ^ (j * q)) * (X ^ q - 1) = X ^ (p * q) - X ^ (s * q) := by
    have := geom_sum_Ico_mul ((X : R[X]) ^ q) hsp
    simpa [← pow_mul, mul_comm] using this
  have hx : (X : R[X]) ^ (r * p) * X ^ (s * q) = X ^ (p * q) * X := by
    rw [← pow_add, h, pow_succ]
  have e : ((∑ i ∈ range r, (X : R[X]) ^ (i * p)) * (∑ j ∈ range s, (X : R[X]) ^ (j * q)) * X ^ (p * q)
      - (∑ i ∈ Ico r q, (X : R[X]) ^ (i * p)) * (∑ j ∈ Ico s p, (X : R[X]) ^ (j * q)))
      * ((X ^ p - 1) * (X ^ q - 1))
      = ((∑ i ∈ range r, (X : R[X]) ^ (i * p)) * (X ^ p - 1)) *
          ((∑ j ∈ range s, (X : R[X]) ^ (j * q)) * (X ^ q - 1)) * X ^ (p * q)
        - ((∑ i ∈ Ico r q, (X : R[X]) ^ (i * p)) * (X ^ p - 1)) *
          ((∑ j ∈ Ico s p, (X : R[X]) ^ (j * q)) * (X ^ q - 1)) := by ring
  rw [e, gA, gB, gC, gD, mul_comm q p]
  linear_combination (X ^ (p * q) - 1 : R[X]) * hx

/-- coefficient of a product of two geometric-type sums. -/
lemma dt_coeff_double_sum (I J : Finset ℕ) (p q k : ℕ) :
    ((∑ i ∈ I, (X : ℤ[X]) ^ (i * p)) * (∑ j ∈ J, (X : ℤ[X]) ^ (j * q))).coeff k
      = ((I ×ˢ J).filter (fun ij => ij.1 * p + ij.2 * q = k)).card := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', finsetSum_coeff]
  simp_rw [← pow_add, coeff_X_pow]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun ij _ => ?_)
  split_ifs <;> simp_all [eq_comm]

/-- uniqueness: two representations i p + j q with i, i' < q coincide (p, q coprime). -/
lemma dt_rep_unique {p q i j i' j' : ℕ} (hcop : Nat.Coprime p q) (hi : i < q) (hi' : i' < q)
    (h : i * p + j * q = i' * p + j' * q) : i = i' ∧ j = j' := by
  have hq : 0 < q := by omega
  have hmod : i * p % q = i' * p % q := by
    have := congrArg (· % q) h; simpa [Nat.add_mul_mod_self_right] using this
  have hii : i % q = i' % q := by
    have h1 : (i : ZMod q) * p = (i' : ZMod q) * p := by
      have := (ZMod.natCast_eq_natCast_iff' (i * p) (i' * p) q).2 hmod
      push_cast at this; exact this
    have hu : IsUnit ((p : ZMod q)) := (ZMod.isUnit_iff_coprime p q).2 hcop
    have := hu.mul_left_inj.1 h1
    exact (ZMod.natCast_eq_natCast_iff' i i' q).1 this
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at hii
  subst hii
  refine ⟨rfl, ?_⟩
  have : j * q = j' * q := by omega
  exact Nat.eq_of_mul_eq_mul_right hq this

lemma dt_card_filter_le_one {p q k : ℕ} (hcop : Nat.Coprime p q) (I J : Finset ℕ)
    (hI : ∀ i ∈ I, i < q) :
    ((I ×ˢ J).filter (fun ij => ij.1 * p + ij.2 * q = k)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_product] at ha hb
  obtain ⟨h1, h2⟩ := dt_rep_unique hcop (hI _ ha.1.1) (hI _ hb.1.1) (ha.2.trans hb.2.symm)
  exact Prod.ext h1 h2

/-- Brick 2 (Lam–Leung). With r p + s q = p q + 1, r ≤ q, s ≤ p, the k-th coefficient of Φ_pq is
#{i<r, j<s : ip + jq = k} − #{r≤i<q, s≤j<p : ip + jq = k + pq}; each count is 0 or 1. -/
theorem dt_lamleung_coeff {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hrq : r ≤ q) (hsp : s ≤ p) (h : r * p + s * q = p * q + 1) (k : ℕ) :
    (cyclotomic (p * q) ℤ).coeff k
      = (((range r ×ˢ range s).filter (fun ij => ij.1 * p + ij.2 * q = k)).card : ℤ)
        - (((Ico r q ×ˢ Ico s p).filter (fun ij => ij.1 * p + ij.2 * q = k + p * q)).card : ℤ) := by
  set A := (∑ i ∈ range r, (X : ℤ[X]) ^ (i * p)) * (∑ j ∈ range s, (X : ℤ[X]) ^ (j * q))
  set B := (∑ i ∈ Ico r q, (X : ℤ[X]) ^ (i * p)) * (∑ j ∈ Ico s p, (X : ℤ[X]) ^ (j * q))
  have hne : ((X : ℤ[X]) ^ p - 1) * (X ^ q - 1) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact X_pow_sub_C_ne_zero hp.pos 1
    · exact X_pow_sub_C_ne_zero hq.pos 1
  have key : cyclotomic (p * q) ℤ * X ^ (p * q) = A * X ^ (p * q) - B := by
    apply mul_right_cancel₀ hne
    rw [dt_lamleung_identity hrq hsp h, mul_comm (cyclotomic (p * q) ℤ), mul_assoc,
      dt_cyclotomic_pq_mul hp hq hpq ℤ]
  have := congrArg (fun f => f.coeff (k + p * q)) key
  simp only [coeff_sub, coeff_mul_X_pow] at this
  rw [this, dt_coeff_double_sum, dt_coeff_double_sum]
/-- Paper Lemma 2.4: inverses r = p⁻¹ mod q, s = q⁻¹ mod p satisfy r p + s q = p q + 1. -/
lemma dt_bezout_pq {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ r s, 1 ≤ r ∧ r < q ∧ 1 ≤ s ∧ s < p ∧ r * p + s * q = p * q + 1 := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero p := ⟨by omega⟩
  have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).2 hcop
  have hv : IsUnit (q : ZMod p) := (ZMod.isUnit_iff_coprime q p).2 hcop.symm
  set r := ((p : ZMod q)⁻¹).val with hr
  set s := ((q : ZMod p)⁻¹).val with hs
  have hrq : r < q := ZMod.val_lt _
  have hsp : s < p := ZMod.val_lt _
  have h1 : ((r * p + s * q : ℕ) : ZMod q) = 1 := by
    push_cast; rw [hr, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero,
      ZMod.inv_mul_of_unit _ hu]
  have h2 : ((r * p + s * q : ℕ) : ZMod p) = 1 := by
    push_cast; rw [hs, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.inv_mul_of_unit _ hv]
  have m1 : r * p + s * q ≡ 1 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simpa using h1
  have m2 : r * p + s * q ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simpa using h2
  have m : r * p + s * q ≡ 1 [MOD p * q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨m2, m1⟩
  have r1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso
      have : s * q ≡ 1 [MOD q] := by simpa [h0] using m1
      have := this.symm.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_left q s))
      have := Nat.ModEq.dvd this.symm
      simp at this
      have : (q : ℤ) ∣ 1 := by simpa using this
      have := Int.eq_one_of_dvd_one (by omega) this; omega
    · exact h0
  have s1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · exfalso
      have : r * p ≡ 1 [MOD p] := by simpa [h0] using m2
      have := this.symm.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_left p r))
      have := Nat.ModEq.dvd this.symm
      have : (p : ℤ) ∣ 1 := by simpa using this
      have := Int.eq_one_of_dvd_one (by omega) this; omega
    · exact h0
  refine ⟨r, s, r1, hrq, s1, hsp, ?_⟩
  have hlt : r * p + s * q < 2 * (p * q) := by nlinarith
  have hgt : 1 < r * p + s * q := by nlinarith
  have hmod := m
  unfold Nat.ModEq at hmod
  have hpq1 : 1 < p * q := by nlinarith
  rw [Nat.mod_eq_of_lt hpq1] at hmod
  have := Nat.div_add_mod (r * p + s * q) (p * q)
  rw [hmod] at this
  have hd : (r * p + s * q) / (p * q) = 1 := by
    have h3 : (r * p + s * q) / (p * q) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
    have h4 : 0 < (r * p + s * q) / (p * q) := by
      rcases Nat.eq_zero_or_pos ((r * p + s * q) / (p * q)) with h | h
      · rw [h] at this; omega
      · exact h
    omega
  rw [hd] at this; linarith

/-- p*_q = p⁻¹ mod q. -/
def dtPP (p q : ℕ) : ℕ := ((p : ZMod q)⁻¹).val

lemma dt_bezout_PQ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    dtPP p q * p + dtinv p q * q = p * q + 1 ∧ dtPP p q ≤ q ∧ dtinv p q ≤ p := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  obtain ⟨r0, s0, h1, h2, h3, h4, h5⟩ := dt_bezout_pq hcop hp.two_le hq.two_le
  haveI := Fact.mk hp; haveI := Fact.mk hq
  have hr0 : r0 = dtPP p q := by
    have hp0 : (p : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact dt_not_dvd hq hp hpq
    have : (r0 : ZMod q) * p = 1 := by
      have := congrArg (fun n : ℕ => (n : ZMod q)) h5
      push_cast at this; simpa [ZMod.natCast_self] using this
    unfold dtPP
    rw [show ((p : ZMod q)⁻¹) = (r0 : ZMod q) from (eq_inv_of_mul_eq_one_left this).symm,
      ZMod.val_natCast, Nat.mod_eq_of_lt h2]
  have hs0 : s0 = dtinv p q := by
    have hq0 : (q : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact dt_not_dvd hp hq (Ne.symm hpq)
    have : (s0 : ZMod p) * q = 1 := by
      have := congrArg (fun n : ℕ => (n : ZMod p)) h5
      push_cast at this; simpa [ZMod.natCast_self] using this
    unfold dtinv
    rw [show ((q : ZMod p)⁻¹) = (s0 : ZMod p) from (eq_inv_of_mul_eq_one_left this).symm,
      ZMod.val_natCast, Nat.mod_eq_of_lt h4]
  subst hr0; subst hs0
  exact ⟨h5, h2.le, h4.le⟩

lemma dtχ_m_periodic (p q r : ℕ) (i m t : ℤ) :
    dtχ p q r i (m + t * ((p * q : ℕ) : ℤ)) = dtχ p q r i m := by
  unfold dtχ
  rw [show i - (m + t * ((p * q : ℕ) : ℤ)) * r - q = (i - m * r - q) + (-(t * r)) * ((p * q : ℕ) : ℤ) by ring,
    show i - (m + t * ((p * q : ℕ) : ℤ)) * r = (i - m * r) + (-(t * r)) * ((p * q : ℕ) : ℤ) by ring,
    Int.add_mul_emod_self_right, Int.add_mul_emod_self_right]

lemma dt_fiber_sum {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℕ) (L : ℕ)
    (hf : ∀ x ∈ A, f x < L) (G : ℕ → ℤ) :
    ∑ m ∈ range L, ((A.filter (fun x => f x = m)).card : ℤ) * G m = ∑ x ∈ A, G (f x) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := range L)
    (fun x hx => Finset.mem_range.2 (hf x hx))]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
    nsmul_eq_mul]

lemma dt_sum_ind (s : Finset ℕ) (b : ℕ) (H : ℕ → ℤ) :
    ∑ u ∈ s, (if u = b then H u else 0) = if b ∈ s then H b else 0 := by
  rw [Finset.sum_ite_eq']

/-- Decomposition of Σ_m a_pq(m) F(m) χ_i(m) into the contributions of v ∈ [0, p)
(Lemma 3.3 in sum form). -/
theorem dt_decomp {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hrq : r ≠ q) (hrp : r ≠ p) (i : ℤ) (F : ℤ → ℤ) :
    ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m * (F m * dtχ p q r i m)
      = ∑ v ∈ range (dtinv p q),
          ((if dtbr p q r i v < dtPP p q then F ((dtbr p q r i v * p : ℕ) + (v : ℤ) * q) else 0)
            - (if dtbr p q r i (v - dtinv p r) < dtPP p q
                then F ((dtbr p q r i (v - dtinv p r) * p : ℕ) + (v : ℤ) * q) else 0))
        - ∑ v ∈ Ico (dtinv p q) p,
          ((if dtPP p q ≤ dtbr p q r i v
              then F ((dtbr p q r i v * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ)) else 0)
            - (if dtPP p q ≤ dtbr p q r i (v - dtinv p r)
                then F ((dtbr p q r i (v - dtinv p r) * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ))
                else 0)) := by
  obtain ⟨hB, hPq, hQp⟩ := dt_bezout_PQ hp hq hpq
  set P := dtPP p q
  set Q := dtinv p q
  set G : ℕ → ℤ := fun m => F m * dtχ p q r i m
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hlam := dt_lamleung_coeff hp hq hpq hPq hQp hB
  simp_rw [hlam, sub_mul]
  rw [Finset.sum_sub_distrib]
  -- part A
  have hA : ∑ m ∈ range (p * q),
      (((range P ×ˢ range Q).filter (fun ij => ij.1 * p + ij.2 * q = m)).card : ℤ) * G m
      = ∑ x ∈ range P ×ˢ range Q, G (x.1 * p + x.2 * q) := by
    apply dt_fiber_sum
    intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have h1 : x.1 * p ≤ (P - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : x.2 * q ≤ (Q - 1) * q := Nat.mul_le_mul_right q (by omega)
    have h3 : (P - 1) * p + (Q - 1) * q + p + q = P * p + Q * q := by
      have : P = (P - 1) + 1 := by omega
      have : Q = (Q - 1) + 1 := by omega
      nlinarith
    omega
  -- part B
  have hB' : ∀ m, ((Ico P q ×ˢ Ico Q p).filter (fun ij => ij.1 * p + ij.2 * q = m + p * q))
      = (Ico P q ×ˢ Ico Q p).filter (fun ij => ij.1 * p + ij.2 * q - p * q = m) := by
    intro m
    apply Finset.filter_congr
    intro x hx
    simp only [Finset.mem_product, Finset.mem_Ico] at hx
    have h1 : P * p ≤ x.1 * p := Nat.mul_le_mul_right p hx.1.1
    have h2 : Q * q ≤ x.2 * q := Nat.mul_le_mul_right q hx.2.1
    omega
  have hBs : ∑ m ∈ range (p * q),
      (((Ico P q ×ˢ Ico Q p).filter (fun ij => ij.1 * p + ij.2 * q = m + p * q)).card : ℤ) * G m
      = ∑ x ∈ Ico P q ×ˢ Ico Q p, G (x.1 * p + x.2 * q - p * q) := by
    simp_rw [hB']
    apply dt_fiber_sum
    intro x hx
    simp only [Finset.mem_product, Finset.mem_Ico] at hx
    have h1 : x.1 * p ≤ (q - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : x.2 * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
    have h3 : (q - 1) * p + p = q * p := by
      have : q = (q - 1) + 1 := by omega
      nlinarith
    have h4 : (p - 1) * q + q = p * q := by
      have : p = (p - 1) + 1 := by omega
      nlinarith
    have : q * p = p * q := mul_comm q p
    omega
  rw [hA, hBs, Finset.sum_product, Finset.sum_product, Finset.sum_comm,
    Finset.sum_comm (s := Ico P q)]
  congr 1
  · refine Finset.sum_congr rfl (fun v hv => ?_)
    have hu : ∀ u ∈ range P, G (u * p + v * q)
        = (if u = dtbr p q r i v then F ((dtbr p q r i v * p : ℕ) + (v : ℤ) * q) else 0)
          - (if u = dtbr p q r i (v - dtinv p r)
              then F ((dtbr p q r i (v - dtinv p r) * p : ℕ) + (v : ℤ) * q) else 0) := by
      intro u hu
      have hu' : u < q := by have := Finset.mem_range.1 hu; omega
      simp only [G]
      have e : (((u * p + v * q : ℕ)) : ℤ) = ((u * p : ℕ) : ℤ) + (v : ℤ) * q := by push_cast; ring
      rw [e, dtχ_at hp hq hr hpq hrq hrp i v hu']
      split_ifs with h1 h2 h2
      · rw [← h1, ← h2]; ring
      all_goals (subst_vars; ring)
    rw [Finset.sum_congr rfl hu, Finset.sum_sub_distrib, dt_sum_ind, dt_sum_ind]
    simp only [Finset.mem_range]
  · refine Finset.sum_congr rfl (fun v hv => ?_)
    have hv' := Finset.mem_Ico.1 hv
    haveI : NeZero q := ⟨hq.ne_zero⟩
    have hu : ∀ u ∈ Ico P q, G (u * p + v * q - p * q)
        = (if u = dtbr p q r i v
            then F ((dtbr p q r i v * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ)) else 0)
          - (if u = dtbr p q r i (v - dtinv p r)
              then F ((dtbr p q r i (v - dtinv p r) * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ))
              else 0) := by
      intro u hu
      have hu2 := Finset.mem_Ico.1 hu
      simp only [G]
      have h1 : P * p ≤ u * p := Nat.mul_le_mul_right p hu2.1
      have h2 : Q * q ≤ v * q := Nat.mul_le_mul_right q hv'.1
      have e : (((u * p + v * q - p * q : ℕ)) : ℤ)
          = (((u * p : ℕ) : ℤ) + (v : ℤ) * q) + (-1) * ((p * q : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e, dtχ_m_periodic, dtχ_at hp hq hr hpq hrq hrp i v hu2.2]
      split_ifs with h1 h2 h2
      · rw [← h1, ← h2]; push_cast; ring
      all_goals (subst_vars; push_cast; ring)
    rw [Finset.sum_congr rfl hu, Finset.sum_sub_distrib, dt_sum_ind, dt_sum_ind]
    simp only [Finset.mem_Ico, dtU_lt, dtbr, and_true]
    rfl

/-! ## Brick 7c: the sets S, P±, N and Lemma 3.8 -/

section Sets
variable (p q r : ℕ) (i : ℤ) (j : ℕ)

/-- [v] and [v − r*]. -/
def dtb0 (v : ℕ) : ℕ := dtbr p q r i v
def dtb1 (v : ℕ) : ℕ := dtbr p q r i ((v : ℤ) - dtinv p r)

/-- U_v = −1: v contributes an uncancelled −1 to Σ_{m ≥ j}. -/
def dtUm (v : ℕ) : Prop :=
  (v < dtinv p q ∧ dtb1 p q r i v < dtPP p q ∧ (j : ℤ) ≤ (dtb1 p q r i v * p : ℕ) + (v : ℤ) * q ∧
      ¬ (dtb0 p q r i v < dtPP p q ∧ (j : ℤ) ≤ (dtb0 p q r i v * p : ℕ) + (v : ℤ) * q))
  ∨ (dtinv p q ≤ v ∧ dtPP p q ≤ dtb0 p q r i v ∧
      (j : ℤ) ≤ (dtb0 p q r i v * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ) ∧
      ¬ (dtPP p q ≤ dtb1 p q r i v ∧
        (j : ℤ) ≤ (dtb1 p q r i v * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ)))

/-- L_v = +1: v contributes an uncancelled +1 to Σ_{m < j}. -/
def dtLp (v : ℕ) : Prop :=
  (v < dtinv p q ∧ dtb0 p q r i v < dtPP p q ∧ (dtb0 p q r i v * p : ℕ) + (v : ℤ) * q < j ∧
      ¬ (dtb1 p q r i v < dtPP p q ∧ (dtb1 p q r i v * p : ℕ) + (v : ℤ) * q < j))
  ∨ (dtinv p q ≤ v ∧ dtPP p q ≤ dtb1 p q r i v ∧
      (dtb1 p q r i v * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ) < j ∧
      ¬ (dtPP p q ≤ dtb0 p q r i v ∧
        (dtb0 p q r i v * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ) < j))

end Sets

open Classical in
theorem dt_upper_sum_ge {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hrq : r ≠ q) (hrp : r ≠ p) (i : ℤ) (j : ℕ) :
    -(((range p).filter (dtUm p q r i j)).card : ℤ)
      ≤ ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
          * ((if (j : ℤ) ≤ (m : ℤ) then 1 else 0) * dtχ p q r i m) := by
  rw [dt_decomp hp hq hr hpq hrq hrp i (fun x => if (j : ℤ) ≤ x then 1 else 0)]
  obtain ⟨_, _, hQp⟩ := dt_bezout_PQ hp hq hpq
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_range_add_sum_Ico _ hQp, neg_add,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro v hv
    have hv' := Finset.mem_range.1 hv
    unfold dtUm dtb0 dtb1
    split_ifs <;> push_cast <;> omega
  · apply Finset.sum_le_sum
    intro v hv
    have hv' := Finset.mem_Ico.1 hv
    unfold dtUm dtb0 dtb1
    split_ifs <;> push_cast <;> omega

open Classical in
theorem dt_lower_sum_le {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hrq : r ≠ q) (hrp : r ≠ p) (i : ℤ) (j : ℕ) :
    ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
          * ((if (m : ℤ) < (j : ℤ) then 1 else 0) * dtχ p q r i m)
      ≤ (((range p).filter (dtLp p q r i j)).card : ℤ) := by
  rw [dt_decomp hp hq hr hpq hrq hrp i (fun x => if x < (j : ℤ) then 1 else 0)]
  obtain ⟨_, _, hQp⟩ := dt_bezout_PQ hp hq hpq
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_range_add_sum_Ico _ hQp,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro v hv
    have hv' := Finset.mem_range.1 hv
    unfold dtLp dtb0 dtb1
    split_ifs <;> push_cast <;> omega
  · apply Finset.sum_le_sum
    intro v hv
    have hv' := Finset.mem_Ico.1 hv
    unfold dtLp dtb0 dtb1
    split_ifs <;> push_cast <;> omega

lemma dt_sum_extend {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (g : ℕ → ℤ) :
    ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1), (cyclotomic (p * q) ℤ).coeff m * g m
      = ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m * g m := by
  have hlt : (cyclotomic (p * q) ℤ).natDegree < p * q := by
    rw [natDegree_cyclotomic]
    exact Nat.totient_lt _ (by have := Nat.mul_le_mul hp.two_le hq.two_le; omega)
  apply Finset.sum_subset
  · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
  · intro m _ hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

open Classical in
/-- **Lemma 3.8.** If a coefficient a_pqr(k) < −2p/3, then |S| − |N| > p/3. -/
theorem dt_lemma38 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hrq : r ≠ q) (hrp : r ≠ p) (k : ℕ)
    (hk : 3 * (cyclotomic (p * q * r) ℤ).coeff k + 2 * p < 0) :
    (p : ℤ) < 3 * ((((range p).filter (fun v => dtUm p q r k (k / r + 1) v ∧ dtLp p q r k (k / r + 1) v)).card : ℤ)
      - (((range p).filter (fun v => ¬ dtUm p q r k (k / r + 1) v ∧ ¬ dtLp p q r k (k / r + 1) v)).card : ℤ)) := by
  set j := k / r + 1
  set U := (range p).filter (dtUm p q r k j)
  set L := (range p).filter (dtLp p q r k j)
  have hc := dt_coeff_eq_PS hp hq hr hpq hrp hrq k
  rw [hc] at hk
  unfold dtPS at hk
  rw [dt_sum_extend hp hq] at hk
  have hup := dt_upper_sum_ge hp hq hr hpq hrq hrp k j
  have hlo := dt_lower_sum_le hp hq hr hpq hrq hrp k j
  have h0 := dt_zz0 hp hq hr hpq hrp hrq k
  rw [dt_sum_extend hp hq (fun m => dtχ p q r k m)] at h0
  have e1 : ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * ((if (j : ℤ) ≤ (m : ℤ) then 1 else 0) * dtχ p q r k m)
      = ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * (if j ≤ m then dtχ p q r k m else 0) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases h : j ≤ m
    · rw [if_pos (by exact_mod_cast h), if_pos h]; ring
    · rw [if_neg (by exact_mod_cast h), if_neg h]; ring
  have e2 : ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * ((if (m : ℤ) < (j : ℤ) then 1 else 0) * dtχ p q r k m)
      + ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * (if j ≤ m then dtχ p q r k m else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) h0
    by_cases h : j ≤ m
    · rw [if_neg (by push_cast; omega), if_pos h]; ring
    · rw [if_pos (by push_cast; omega), if_neg h]; ring
  rw [e1] at hup
  have hU : 2 * (p : ℤ) < 3 * U.card := by linarith
  have hL : 2 * (p : ℤ) < 3 * L.card := by linarith
  -- inclusion–exclusion
  have hS : (range p).filter (fun v => dtUm p q r k j v ∧ dtLp p q r k j v) = U ∩ L := by
    rw [Finset.filter_and]
  have hO : (range p).filter (fun v => ¬ dtUm p q r k j v ∧ ¬ dtLp p q r k j v)
      = (range p).filter (fun v => ¬ (dtUm p q r k j v ∨ dtLp p q r k j v)) := by
    apply Finset.filter_congr; intro v _; tauto
  have hUL : U ∪ L = (range p).filter (fun v => dtUm p q r k j v ∨ dtLp p q r k j v) := by
    rw [Finset.filter_or]
  have i1 := Finset.card_union_add_card_inter U L
  have i2 := Finset.card_filter_add_card_filter_not
    (s := range p) (fun v => dtUm p q r k j v ∨ dtLp p q r k j v)
  rw [hS, hO]
  rw [← hUL] at i2
  rw [Finset.card_range] at i2
  have : ((U ∩ L).card : ℤ) + (U ∪ L).card = U.card + L.card := by exact_mod_cast (by omega : (U ∩ L).card + (U ∪ L).card = U.card + L.card)
  have : ((U ∪ L).card : ℤ) + ((range p).filter (fun v => ¬ (dtUm p q r k j v ∨ dtLp p q r k j v))).card = p := by
    exact_mod_cast i2
  linarith


/-! # Section 3 of Juran–Moree–Riekert–Schmitz–Völlmecke, abstract form.
b x = [x] ∈ [0, q); e x ∈ [0, p) with ρ·b x ≡ K − e x (mod q) and e affine mod p. -/

structure DtS3 where
  p : ℕ
  q : ℕ
  P : ℕ
  Q : ℕ
  R : ℕ
  j : ℤ
  b : ℤ → ℕ
  e : ℤ → ℕ
  ρ : ℤ
  K : ℤ
  c : ℤ
  t : ℤ
  hp2 : 2 ≤ p
  hpq : p < q
  hb : ∀ x, b x < q
  he : ∀ x, e x < p
  hbez : P * p + Q * q = p * q + 1
  hc1 : 1 ≤ p - Q
  hc2 : p - Q ≤ R
  hc3 : 2 * R < p
  hc4 : Q ≤ p - 1
  h9 : 3 * R < p
  hρ : IsCoprime ρ (q : ℤ)
  hbe : ∀ x, (q : ℤ) ∣ ρ * b x - (K - e x)
  hea : ∀ x, (p : ℤ) ∣ e x - (c - x * t)
  hRt : (p : ℤ) ∣ R * t - q
  ht : IsCoprime t (p : ℤ)
  hp7 : 7 ≤ p
  hpodd : p % 2 = 1

namespace DtS3
variable (C : DtS3)

def C11 (v : ℤ) : Prop := 0 ≤ v ∧ v < C.Q ∧ C.b (v - C.R) < C.P ∧ C.j ≤ C.b (v - C.R) * C.p + v * C.q
def C21 (v : ℤ) : Prop := 0 ≤ v ∧ v < C.Q ∧ C.b v < C.P ∧ C.b v * C.p + v * C.q < C.j
def C12 (v : ℤ) : Prop := C.Q ≤ v ∧ v < C.p ∧ C.P ≤ C.b v ∧ C.j ≤ C.b v * C.p + v * C.q - C.p * C.q
def C22 (v : ℤ) : Prop :=
  C.Q ≤ v ∧ v < C.p ∧ C.P ≤ C.b (v - C.R) ∧ C.b (v - C.R) * C.p + v * C.q - C.p * C.q < C.j

def S (v : ℤ) : Prop := (C.C11 v ∧ C.C21 v) ∨ (C.C12 v ∧ C.C22 v)
def Pp (v : ℤ) : Prop := (C.C11 v ∧ C.P ≤ C.b v) ∨ (C.C12 v ∧ C.b (v - C.R) < C.P)
def Pm (v : ℤ) : Prop := (C.C21 v ∧ C.P ≤ C.b (v - C.R)) ∨ (C.C22 v ∧ C.b v < C.P)
def Pl (v : ℤ) : Prop := C.Pp v ∨ C.Pm v
def Nn (v : ℤ) : Prop := 0 ≤ v ∧ v < C.p ∧ ¬ C.S v ∧ ¬ C.Pl v

/-- h(v) = [v] − [v − r*] and d(v) = e(v − r*) − e(v). -/
def h (v : ℤ) : ℤ := (C.b v : ℤ) - C.b (v - C.R)
def d (v : ℤ) : ℤ := (C.e (v - C.R) : ℤ) - C.e v

lemma hQ : C.Q < C.p := by have := C.hc1; have := C.hp2; omega

lemma d_cases (v : ℤ) : C.d v = (C.q % C.p : ℤ) ∨ C.d v = (C.q % C.p : ℤ) - C.p := by
  have h1 := C.hea v
  have h2 := C.hea (v - C.R)
  have h3 := C.hRt
  have hdiv : (C.p : ℤ) ∣ C.d v - C.q := by
    have := dvd_add (dvd_sub h2 h1) h3
    unfold d
    rw [show (C.e (v - C.R) : ℤ) - C.e v - C.q
      = ((C.e (v - C.R) : ℤ) - (C.c - (v - C.R) * C.t)) - ((C.e v : ℤ) - (C.c - v * C.t))
        + (C.R * C.t - C.q) by ring]
    exact this
  have hp0 : (0 : ℤ) < C.p := by have := C.hp2; omega
  have hm : (C.q : ℤ) % C.p = C.q - C.p * (C.q / C.p) := by
    have := Int.emod_add_mul_ediv (C.q : ℤ) C.p; linarith
  have hm0 := Int.emod_nonneg (C.q : ℤ) hp0.ne'
  have hm1 := Int.emod_lt_of_pos (C.q : ℤ) hp0
  obtain ⟨s, hs⟩ := hdiv
  have he1 := C.he v; have he2 := C.he (v - C.R)
  have hdb : -(C.p : ℤ) < C.d v ∧ C.d v < C.p := by unfold d; constructor <;> omega
  -- d = q + p s = q%p + p (q/p + s)
  set u := C.q / (C.p : ℤ) + s
  have hdu : C.d v = (C.q : ℤ) % C.p + C.p * u := by simp only [u]; rw [hm]; linarith
  have : u = 0 ∨ u = -1 := by
    rcases le_or_gt u (-2) with h | h
    · have : (C.p : ℤ) * u ≤ -2 * C.p := by nlinarith
      omega
    rcases le_or_gt 1 u with h' | h'
    · have : (C.p : ℤ) ≤ C.p * u := by nlinarith
      omega
    omega
  rcases this with h | h
  · left; rw [hdu, h]; ring
  · right; rw [hdu, h]; ring

/-- ρ h(v) ≡ d(v) (mod q). -/
lemma h_cong (v : ℤ) : (C.q : ℤ) ∣ C.ρ * C.h v - C.d v := by
  have := dvd_sub (C.hbe v) (C.hbe (v - C.R))
  unfold h d
  rw [show C.ρ * ((C.b v : ℤ) - C.b (v - C.R)) - ((C.e (v - C.R) : ℤ) - C.e v)
    = (C.ρ * C.b v - (C.K - C.e v)) - (C.ρ * C.b (v - C.R) - (C.K - C.e (v - C.R))) by ring]
  exact this

/-- Corollary 3.17 / the key equivalence: h(v1) ≡ h(v2) (mod q) iff d(v1) = d(v2). -/
lemma h_cong_iff (v1 v2 : ℤ) : (C.q : ℤ) ∣ C.h v1 - C.h v2 ↔ C.d v1 = C.d v2 := by
  have c1 := C.h_cong v1
  have c2 := C.h_cong v2
  have hq0 : (0 : ℤ) < C.q := by have := C.hpq; have := C.hp2; omega
  constructor
  · intro hdiv
    have h3 : (C.q : ℤ) ∣ C.d v1 - C.d v2 := by
      have := dvd_sub (dvd_sub (dvd_mul_of_dvd_right hdiv C.ρ) c1) (dvd_neg.2 c2)
      rw [show C.ρ * (C.h v1 - C.h v2) - (C.ρ * C.h v1 - C.d v1) - -(C.ρ * C.h v2 - C.d v2)
        = C.d v1 - C.d v2 by ring] at this
      exact this
    rcases C.d_cases v1 with a | a <;> rcases C.d_cases v2 with b | b
    · rw [a, b]
    · exfalso; rw [a, b] at h3
      have : (C.q : ℤ) ∣ C.p := by rw [show (C.q % C.p : ℤ) - (C.q % C.p - C.p) = C.p by ring] at h3; exact h3
      have := Int.le_of_dvd (by have := C.hp2; omega) this
      have := C.hpq; omega
    · exfalso; rw [a, b] at h3
      have : (C.q : ℤ) ∣ C.p := by
        rw [show (C.q % C.p : ℤ) - C.p - (C.q % C.p) = -C.p by ring] at h3; exact dvd_neg.1 h3
      have := Int.le_of_dvd (by have := C.hp2; omega) this
      have := C.hpq; omega
    · rw [a, b]
  · intro hd
    have : (C.q : ℤ) ∣ C.ρ * (C.h v1 - C.h v2) := by
      have := dvd_sub c1 c2
      rw [show C.ρ * C.h v1 - C.d v1 - (C.ρ * C.h v2 - C.d v2) = C.ρ * (C.h v1 - C.h v2) + (C.d v2 - C.d v1)
        by ring, hd, sub_self, add_zero] at this
      exact this
    exact C.hρ.symm.dvd_of_dvd_mul_left this

lemma bez : (C.P : ℤ) * C.p + C.Q * C.q = C.p * C.q + 1 := by exact_mod_cast C.hbez

lemma P_pos : 1 ≤ C.P := by
  by_contra h; push_neg at h
  have : C.P = 0 := by omega
  have h1 := C.hbez; rw [this, zero_mul, zero_add] at h1
  have := C.hQ
  have : C.Q * C.q < C.p * C.q := Nat.mul_lt_mul_of_pos_right C.hQ (by have := C.hpq; omega)
  omega

/-- Lemma 3.12, core: C21(v) and C11(v1) force v < v1 + (p − Q). -/
lemma l312 {v v1 : ℤ} (h1 : C.C21 v) (h2 : C.C11 v1) : v < v1 + (C.p - C.Q) := by
  obtain ⟨_, _, a1, a2⟩ := h1
  obtain ⟨_, _, b1, b2⟩ := h2
  have hb := C.bez
  have hQ := C.hQ
  by_contra hc; push_neg at hc
  have hq0 : (0 : ℤ) ≤ C.q := by positivity
  have hp0 : (0 : ℤ) ≤ C.p := by positivity
  have k1 : ((C.p : ℤ) - C.Q) * C.q ≤ (v - v1) * C.q :=
    mul_le_mul_of_nonneg_right (by push_cast at hc ⊢; omega) hq0
  have k2 : (C.b (v1 - C.R) : ℤ) * C.p ≤ ((C.P : ℤ) - 1) * C.p :=
    mul_le_mul_of_nonneg_right (by push_cast at b1 ⊢; omega) hp0
  have k3 : (0 : ℤ) ≤ (C.b v : ℤ) * C.p := by positivity
  have := C.hp2
  push_cast at *
  nlinarith

/-- Lemma 3.14, core: C11(v) and C21(v1) force v1 < v + R. -/
lemma l314 {v v1 : ℤ} (h1 : C.C11 v) (h2 : C.C21 v1) : v1 < v + C.R := by
  obtain ⟨_, _, a1, a2⟩ := h1
  obtain ⟨_, _, b1, b2⟩ := h2
  have hb := C.bez
  have hQ := C.hQ
  have hc2 := C.hc2
  by_contra hc; push_neg at hc
  have hq0 : (0 : ℤ) ≤ C.q := by positivity
  have hp0 : (0 : ℤ) ≤ C.p := by positivity
  have k1 : ((C.p : ℤ) - C.Q) * C.q ≤ (v1 - v) * C.q :=
    mul_le_mul_of_nonneg_right (by push_cast at hc ⊢; omega) hq0
  have k2 : (C.b (v - C.R) : ℤ) * C.p ≤ ((C.P : ℤ) - 1) * C.p :=
    mul_le_mul_of_nonneg_right (by push_cast at a1 ⊢; omega) hp0
  have k3 : (0 : ℤ) ≤ (C.b v1 : ℤ) * C.p := by positivity
  have := C.hp2
  push_cast at *
  nlinarith

/-- Lemma 3.9. -/
lemma l39 {v : ℤ} (h : C.S v) (hv : v < C.Q) : C.b v < C.b (v - C.R) ∧ C.b (v - C.R) < C.P := by
  rcases h with ⟨⟨_, _, a1, a2⟩, ⟨_, _, b1, b2⟩⟩ | ⟨⟨h1, _⟩, _⟩
  · refine ⟨?_, a1⟩
    have : (C.b v : ℤ) * C.p < C.b (v - C.R) * C.p := by linarith
    have := lt_of_mul_lt_mul_right this (by positivity)
    exact_mod_cast this
  · omega

/-- Lemma 3.10. -/
lemma l310 {v : ℤ} (h : C.S v) (hv : C.Q ≤ v) : C.P ≤ C.b (v - C.R) ∧ C.b (v - C.R) < C.b v := by
  rcases h with ⟨⟨_, h1, _⟩, _⟩ | ⟨⟨_, _, a1, a2⟩, ⟨_, _, b1, b2⟩⟩
  · omega
  · refine ⟨b1, ?_⟩
    have : (C.b (v - C.R) : ℤ) * C.p < C.b v * C.p := by linarith
    have := lt_of_mul_lt_mul_right this (by positivity)
    exact_mod_cast this

lemma S_range {v : ℤ} (h : C.S v) : 0 ≤ v ∧ v < C.p := by
  have := C.hQ
  rcases h with ⟨⟨a, b, _⟩, _⟩ | ⟨⟨a, b, _⟩, _⟩ <;> constructor <;> omega

/-- Lemma 3.18: a low and a high special integer have different d. -/
lemma l318 {v w : ℤ} (hv : C.S v) (hvl : v < C.Q) (hw : C.S w) (hwh : C.Q ≤ w) : C.d v ≠ C.d w := by
  intro hd
  have h1 := C.l39 hv hvl
  have h2 := C.l310 hw hwh
  have hdiv := (C.h_cong_iff w v).2 hd.symm
  have hbw := C.hb w
  unfold h at hdiv
  let gap318 : ℤ := (C.b w : ℤ) - C.b (w - C.R) - ((C.b v : ℤ) - C.b (v - C.R))
  have hX0 : 0 < gap318 := by unfold gap318; omega
  have hX1 : gap318 < C.q := by unfold gap318; omega
  have := Int.le_of_dvd hX0 hdiv
  omega

lemma e_periodic (x : ℤ) : C.e (x + C.p) = C.e x := by
  have h1 := C.hea x
  have h2 := C.hea (x + C.p)
  have h3 : (C.p : ℤ) ∣ (C.e (x + C.p) : ℤ) - C.e x := by
    have := dvd_sub h2 h1
    rw [show (C.e (x + C.p) : ℤ) - (C.c - (x + C.p) * C.t) - ((C.e x : ℤ) - (C.c - x * C.t))
      = ((C.e (x + C.p) : ℤ) - C.e x) + C.p * C.t by ring] at this
    exact (dvd_add_left (dvd_mul_right _ _)).1 this
  have a1 := C.he x; have a2 := C.he (x + C.p)
  obtain ⟨k, hk⟩ := h3
  have hp0 : (0 : ℤ) < C.p := by have := C.hp2; omega
  have : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (C.p : ℤ) * k ≤ -C.p := by nlinarith
      omega
    · exact h
    · have : (C.p : ℤ) ≤ C.p * k := by nlinarith
      omega
  rw [this, mul_zero] at hk; omega

lemma b_eq_of_e_eq {x y : ℤ} (h : C.e x = C.e y) : C.b x = C.b y := by
  have h1 := dvd_sub (C.hbe x) (C.hbe y)
  rw [show C.ρ * C.b x - (C.K - C.e x) - (C.ρ * C.b y - (C.K - C.e y))
    = C.ρ * ((C.b x : ℤ) - C.b y) + ((C.e x : ℤ) - C.e y) by ring, h, sub_self, add_zero] at h1
  have h2 := C.hρ.symm.dvd_of_dvd_mul_left h1
  have a1 := C.hb x; have a2 := C.hb y
  obtain ⟨k, hk⟩ := h2
  have hq0 : (0 : ℤ) < C.q := by have := C.hpq; have := C.hp2; omega
  have : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (C.q : ℤ) * k ≤ -C.q := by nlinarith
      omega
    · exact h
    · have : (C.q : ℤ) ≤ C.q * k := by nlinarith
      omega
  rw [this, mul_zero] at hk; omega

lemma b_periodic (x : ℤ) : C.b (x + C.p) = C.b x := C.b_eq_of_e_eq (C.e_periodic x)

lemma b_sub_p (x : ℤ) : C.b (x - C.p) = C.b x := by
  have := C.b_periodic (x - C.p); rw [sub_add_cancel] at this; exact this.symm

lemma e_shift (x : ℤ) : (C.e (x - C.R) : ℤ) = C.e x + C.d x := by unfold d; ring

lemma d_char (x : ℤ) : C.d x = (C.q % C.p : ℤ) ↔ (C.e x : ℤ) + C.q % C.p < C.p := by
  have a1 := C.he (x - C.R)
  have hp0 : (0 : ℤ) < C.p := by have := C.hp2; omega
  have := C.e_shift x
  rcases C.d_cases x with h | h
  · rw [h]; simp only [true_iff]; push_cast at a1; omega
  · rw [h]; constructor
    · intro h'; omega
    · intro h'; push_cast at a1; omega

/-- affine relation: e(x1) + e(x2) ≡ e(x3) + e(x4) (mod p) when x1 + x2 = x3 + x4. -/
lemma e_affine {x1 x2 x3 x4 : ℤ} (hx : x1 + x2 = x3 + x4) :
    (C.p : ℤ) ∣ ((C.e x1 : ℤ) + C.e x2) - (C.e x3 + C.e x4) := by
  have := dvd_sub (dvd_add (C.hea x1) (C.hea x2)) (dvd_add (C.hea x3) (C.hea x4))
  rw [show (C.e x1 : ℤ) - (C.c - x1 * C.t) + ((C.e x2 : ℤ) - (C.c - x2 * C.t))
      - ((C.e x3 : ℤ) - (C.c - x3 * C.t) + ((C.e x4 : ℤ) - (C.c - x4 * C.t)))
      = ((C.e x1 : ℤ) + C.e x2) - (C.e x3 + C.e x4) + (x1 + x2 - (x3 + x4)) * C.t by ring,
    hx, sub_self, zero_mul, add_zero] at this
  exact this

/-- ρ·(b x1 + b x2 − b x3 − b x4) ≡ e x3 + e x4 − e x1 − e x2 (mod q). -/
lemma b4_cong (x1 x2 x3 x4 : ℤ) :
    (C.q : ℤ) ∣ C.ρ * ((C.b x1 : ℤ) + C.b x2 - C.b x3 - C.b x4)
      - (((C.e x3 : ℤ) + C.e x4) - (C.e x1 + C.e x2)) := by
  have := dvd_sub (dvd_add (C.hbe x1) (C.hbe x2)) (dvd_add (C.hbe x3) (C.hbe x4))
  rw [show C.ρ * C.b x1 - (C.K - C.e x1) + (C.ρ * C.b x2 - (C.K - C.e x2))
      - (C.ρ * C.b x3 - (C.K - C.e x3) + (C.ρ * C.b x4 - (C.K - C.e x4)))
      = C.ρ * ((C.b x1 : ℤ) + C.b x2 - C.b x3 - C.b x4)
        - (((C.e x3 : ℤ) + C.e x4) - (C.e x1 + C.e x2)) by ring] at this
  exact this

lemma d_two {x y z : ℤ} (h1 : C.d x ≠ C.d y) (h2 : C.d y ≠ C.d z) : C.d x = C.d z := by
  have hp0 : (0 : ℤ) < C.p := by have := C.hp2; omega
  rcases C.d_cases x with a | a <;> rcases C.d_cases y with b | b <;> rcases C.d_cases z with c | c <;>
    simp_all <;> omega

lemma low_of_sub {v : ℤ} (hv : C.Q ≤ v) (hv' : v < C.p) : 0 ≤ v - C.R ∧ v - C.R < C.Q := by
  have := C.hc1; have := C.hc2; have := C.hc3; have := C.hc4; constructor <;> omega

lemma not_dvd_of_pos_lt {X : ℤ} (h0 : 0 < X) (h1 : X < C.q) : ¬ (C.q : ℤ) ∣ X := by
  intro h; have := Int.le_of_dvd h0 h; omega

set_option maxHeartbeats 1000000 in
/-- Lemma 3.20. -/
lemma l320 {v' v1 : ℤ} (hv' : C.S v' ∨ C.Pm v') (hh : C.Q ≤ v') (hw : C.Pl (v' - C.R))
    (hv1 : C.S v1) (hv1l : v1 < C.Q) :
    C.Pp (v' - C.R) ∧ C.d (v' - C.R) ≠ C.d v1 := by
  have hQ := C.hQ
  -- C22(v')
  have c22 : C.C22 v' := by
    rcases hv' with (⟨⟨_, h, _⟩, _⟩ | ⟨_, h⟩) | (⟨⟨_, h, _⟩, _⟩ | ⟨h, _⟩)
    · omega
    · exact h
    · omega
    · exact h
  obtain ⟨_, hvp, a1, a2⟩ := c22
  have hwl := C.low_of_sub hh hvp
  have hPp : C.Pp (v' - C.R) := by
    rcases hw with h | h
    · exact h
    · exfalso
      rcases h with ⟨⟨_, _, h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩
      · omega
      · omega
  refine ⟨hPp, ?_⟩
  rcases hPp with ⟨⟨_, _, b1, b2⟩, _⟩ | ⟨⟨h, _⟩, _⟩
  swap; · omega
  intro hd
  have hdiv := (C.h_cong_iff (v' - C.R) v1).2 hd
  have l39 := C.l39 hv1 hv1l
  unfold h at hdiv
  let gap320 : ℤ := (C.b (v' - C.R) : ℤ) - C.b (v' - C.R - C.R) - ((C.b v1 : ℤ) - C.b (v1 - C.R))
  have hX0 : 0 < gap320 := by unfold gap320; push_cast; omega
  have hb := C.bez
  have hc2 := C.hc2
  have key : (C.p : ℤ) * ((C.b (v' - C.R) : ℤ) - C.b (v' - C.R - C.R)) < (C.p - C.R) * C.q := by
    push_cast at *; nlinarith
  have hp0 : (0 : ℤ) ≤ C.p := by positivity
  have k2 : (C.p : ℤ) * ((C.b (v1 - C.R) : ℤ) - C.b v1) ≤ C.p * ((C.P : ℤ) - 1) :=
    mul_le_mul_of_nonneg_left (by push_cast; omega) hp0
  have k3 : ((C.p : ℤ) - C.R) * C.q ≤ (C.Q : ℤ) * C.q :=
    mul_le_mul_of_nonneg_right (by push_cast; omega) (by positivity)
  have hX1 : (C.p : ℤ) * gap320 < C.p * C.q := by
    unfold gap320; have := C.hp2; push_cast at *; nlinarith
  have hX2 : gap320 < C.q := lt_of_mul_lt_mul_left hX1 hp0
  exact C.not_dvd_of_pos_lt hX0 hX2 hdiv

/-- Lemma 3.21. -/
lemma l321 {v' v1 : ℤ} (hv' : C.S v') (hh : C.Q ≤ v') (hw : C.S (v' - C.R) ∨ C.Pl (v' - C.R))
    (hv1 : C.S v1) (hv1l : v1 < C.Q) :
    C.Pp (v' - C.R) ∧ C.h v' = C.h (v' - C.R) := by
  have hQ := C.hQ
  have hvp := (C.S_range hv').2
  have hwl := C.low_of_sub hh hvp
  have l310 := C.l310 hv' hh
  have hPl : C.Pl (v' - C.R) := by
    rcases hw with h | h
    · exfalso
      rcases h with ⟨_, ⟨_, _, h, _⟩⟩ | ⟨⟨h, _⟩, _⟩
      · omega
      · omega
    · exact h
  obtain ⟨hPp, hd⟩ := C.l320 (Or.inl hv') hh hPl hv1 hv1l
  refine ⟨hPp, ?_⟩
  have hd2 : C.d v' ≠ C.d v1 := fun e => C.l318 hv1 hv1l hv' hh e.symm
  have hdd : C.d v' = C.d (v' - C.R) := C.d_two hd2 (Ne.symm hd)
  have hdiv := (C.h_cong_iff v' (v' - C.R)).2 hdd
  rcases hPp with ⟨⟨_, _, b1, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩
  swap; · omega
  have hb1 := C.hb v'
  have hb2 := C.hb (v' - C.R)
  unfold h at hdiv ⊢
  obtain ⟨k, hk⟩ := hdiv
  have hq0 : (0 : ℤ) < C.q := by have := C.hpq; have := C.hp2; omega
  have : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (C.q : ℤ) * k ≤ -C.q := by nlinarith
      push_cast at *; omega
    · exact h
    · have : (C.q : ℤ) ≤ C.q * k := by nlinarith
      push_cast at *; omega
  rw [this, mul_zero] at hk; linarith

/-- Lemma 3.22. -/
lemma l322 {v' v1 : ℤ} (hv' : C.S v' ∨ C.Pp v') (hh : C.Q ≤ v') (hw : C.Pl (v' + C.R - C.p))
    (hv1 : C.S v1) (hv1l : v1 < C.Q) :
    C.Pm (v' + C.R - C.p) ∧ C.d (v' + C.R - C.p) ≠ C.d v1 := by
  have hQ := C.hQ
  have c12 : C.C12 v' := by
    rcases hv' with (⟨⟨_, h, _⟩, _⟩ | ⟨h, _⟩) | (⟨⟨_, h, _⟩, _⟩ | ⟨h, _⟩)
    · omega
    · exact h
    · omega
    · exact h
  obtain ⟨_, hvp, a1, a2⟩ := c12
  have hwR : v' + C.R - C.p - C.R = v' - C.p := by ring
  have hbw : C.b (v' + C.R - C.p - C.R) = C.b v' := by rw [hwR, C.b_sub_p]
  have hPm : C.Pm (v' + C.R - C.p) := by
    rcases hw with h | h
    · exfalso
      rcases h with ⟨⟨_, _, h, _⟩, _⟩ | ⟨⟨_, h, _⟩, _⟩
      · rw [hbw] at h; omega
      · have := C.hc2; have := C.hc3; omega
    · exact h
  refine ⟨hPm, ?_⟩
  rcases hPm with ⟨⟨_, _, b1, b2⟩, _⟩ | ⟨⟨_, h, _⟩, _⟩
  swap; · have := C.hc2; have := C.hc3; omega
  intro hd
  have hdiv := (C.h_cong_iff (v' + C.R - C.p) v1).2 hd
  have l39 := C.l39 hv1 hv1l
  unfold h at hdiv
  rw [hbw] at hdiv
  -- both h-values lie in [−q+1, −1], so they are equal
  have hb1 := C.hb v'
  have hb2 := C.hb (v' + C.R - C.p)
  have hb3 := C.hb (v1 - C.R)
  obtain ⟨k, hk⟩ := hdiv
  have hq0 : (0 : ℤ) < C.q := by have := C.hpq; have := C.hp2; omega
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (C.q : ℤ) * k ≤ -C.q := by nlinarith
      push_cast at *; omega
    · exact h
    · have : (C.q : ℤ) ≤ C.q * k := by nlinarith
      push_cast at *; omega
  rw [hk0, mul_zero] at hk
  -- p(b v' − b w) > R q but p(b(v1−R) − b v1) ≤ p(P−1) < R q
  have hb := C.bez
  have hc2 := C.hc2
  have key : (C.R : ℤ) * C.q < C.p * ((C.b v' : ℤ) - C.b (v' + C.R - C.p)) := by
    push_cast at *; nlinarith
  have hp0 : (0 : ℤ) ≤ C.p := by positivity
  have k2 : (C.p : ℤ) * ((C.b (v1 - C.R) : ℤ) - C.b v1) ≤ C.p * ((C.P : ℤ) - 1) :=
    mul_le_mul_of_nonneg_left (by push_cast; omega) hp0
  have k3 : ((C.p : ℤ) - C.Q) * C.q ≤ (C.R : ℤ) * C.q :=
    mul_le_mul_of_nonneg_right (by push_cast; omega) (by positivity)
  have e : (C.b v' : ℤ) - C.b (v' + C.R - C.p) = C.b (v1 - C.R) - C.b v1 := by linarith
  rw [e] at key
  push_cast at *; nlinarith

set_option maxHeartbeats 1000000 in
/-- Lemma 3.23 (needs a high special v). -/
lemma l323 (hRQ : C.R + C.Q = C.p) {v' u v : ℤ} (hh : C.Q ≤ v') (hvp : v' < C.p) (hPl : C.Pl v')
    (hw : C.S (v' + C.R - C.p)) (hu : C.S u) (hul : u < C.Q) (hv : C.S v) (hvh : C.Q ≤ v) :
    C.d u = C.d v' := by
  have hQ := C.hQ
  have hwR : v' + C.R - C.p - C.R = v' - C.p := by ring
  have hbw : C.b (v' + C.R - C.p - C.R) = C.b v' := by rw [hwR, C.b_sub_p]
  -- w is low and special, so C11(w)
  have c11 : C.C11 (v' + C.R - C.p) := by
    have := C.hc2; have := C.hc3
    rcases hw with ⟨h, _⟩ | ⟨⟨h, _⟩, _⟩
    · exact h
    · omega
  obtain ⟨_, _, a1, a2⟩ := c11
  rw [hbw] at a1 a2
  -- v' ∈ P⁻ with C22
  have c22 : C.C22 v' ∧ C.b v' < C.P := by
    rcases hPl with (⟨⟨_, h, _⟩, _⟩ | ⟨⟨_, _, h, _⟩, _⟩) | (⟨⟨_, h, _⟩, _⟩ | ⟨h1, h2⟩)
    · omega
    · omega
    · omega
    · exact ⟨h1, h2⟩
  obtain ⟨⟨_, _, b1, b2⟩, b3⟩ := c22
  by_contra hne
  have hd1 : C.d v ≠ C.d u := fun e => C.l318 hu hul hv hvh e.symm
  have hdv : C.d v = C.d v' := C.d_two hd1 hne
  have hdiv := (C.h_cong_iff v v').2 hdv
  have l310 := C.l310 hv hvh
  have hbv := C.hb v
  unfold h at hdiv
  obtain ⟨k, hk⟩ := hdiv
  have hq0 : (0 : ℤ) < C.q := by have := C.hpq; have := C.hp2; omega
  have hX0 : 0 < ((C.b v : ℤ) - C.b (v - C.R)) - ((C.b v' : ℤ) - C.b (v' - C.R)) := by
    have := l310.2; omega
  have hX1 : ((C.b v : ℤ) - C.b (v - C.R)) - ((C.b v' : ℤ) - C.b (v' - C.R)) < 2 * C.q := by
    have := C.hb (v' - C.R); omega
  have hk1 : k = 1 := by
    rcases lt_trichotomy k 1 with h | h | h
    · have : k ≤ 0 := by omega
      have : (C.q : ℤ) * k ≤ 0 := by nlinarith
      linarith
    · exact h
    · have : (C.q : ℤ) * 2 ≤ C.q * k := by nlinarith
      linarith
  rw [hk1, mul_one] at hk
  -- p h(v') > −R q, and h(v') = h(v) − q ≤ −1 − P
  have hb := C.bez
  have key : -((C.R : ℤ) * C.q) < C.p * ((C.b v' : ℤ) - C.b (v' - C.R)) := by
    push_cast at *; nlinarith
  have e : (C.b v' : ℤ) - C.b (v' - C.R) = (C.b v : ℤ) - C.b (v - C.R) - C.q := by linarith
  rw [e] at key
  have hp0 : (0 : ℤ) ≤ C.p := by positivity
  have k2 : (C.p : ℤ) * ((C.b v : ℤ) - C.b (v - C.R) - C.q) ≤ C.p * (-1 - (C.P : ℤ)) :=
    mul_le_mul_of_nonneg_left (by push_cast at *; omega) hp0
  have hR : (C.R : ℤ) = C.p - C.Q := by omega
  rw [hR] at key
  push_cast at *; nlinarith

/-- f(v) = v − r* mod p. -/
def f (v : ℤ) : ℤ := if C.R ≤ v then v - C.R else v - C.R + C.p

lemma f_range {v : ℤ} (h0 : 0 ≤ v) (h1 : v < C.p) : 0 ≤ C.f v ∧ C.f v < C.p := by
  unfold f; have := C.hc3; split_ifs <;> constructor <;> omega

/-- two low special integers are closer than p − Q. -/
lemma low_close {v w : ℤ} (hv : C.S v) (hvl : v < C.Q) (hw : C.S w) (hwl : w < C.Q) :
    v < w + (C.p - C.Q) ∧ w < v + (C.p - C.Q) := by
  have c1 : C.C11 v ∧ C.C21 v := by
    rcases hv with h | ⟨⟨h, _⟩, _⟩
    · exact h
    · omega
  have c2 : C.C11 w ∧ C.C21 w := by
    rcases hw with h | ⟨⟨h, _⟩, _⟩
    · exact h
    · omega
  exact ⟨C.l312 c1.2 c2.1, C.l312 c2.2 c1.1⟩

/-- Lemma 3.25. -/
lemma l325 {v : ℤ} (hv : C.S v) : ¬ C.S (C.f v) := by
  intro hf
  have hQ := C.hQ; have := C.hc1; have := C.hc2; have := C.hc3; have := C.hc4
  obtain ⟨hv0, hv1⟩ := C.S_range hv
  unfold f at hf
  by_cases hR : C.R ≤ v
  · rw [if_pos hR] at hf
    by_cases hl : v < C.Q
    · -- both low
      have := C.low_close hv hl hf (by omega)
      omega
    · push_neg at hl
      -- v high, v − R low: C22(v) says b(v−R) ≥ P, C21(v−R) says b(v−R) < P
      have h1 := (C.l310 hv hl).1
      rcases hf with ⟨_, ⟨_, _, h2, _⟩⟩ | ⟨⟨h, _⟩, _⟩
      · omega
      · omega
  · push_neg at hR
    rw [if_neg (by omega)] at hf
    have hl : v < C.Q := by omega
    by_cases hl2 : v - C.R + C.p < C.Q
    · have := C.low_close hv hl hf hl2
      omega
    · push_neg at hl2
      -- v low special: C11(v) gives b(v−R) < P; f v high special: C12 gives b(v−R+p) ≥ P
      have h1 := (C.l39 hv hl).2
      have h2 : C.P ≤ C.b (v - C.R + C.p) := by
        rcases hf with ⟨⟨_, h, _⟩, _⟩ | ⟨⟨_, _, h, _⟩, _⟩
        · omega
        · exact h
      rw [C.b_periodic] at h2
      omega

lemma C11_of_low {x : ℤ} (hx : x < C.Q) (h : C.S x ∨ C.Pp x) : C.C11 x := by
  rcases h with (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩) | (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩)
  · exact h
  · omega
  · exact h
  · omega

set_option maxHeartbeats 1200000 in
private lemma shift_balance {v v0 : ℤ} (hdw : C.d (v - C.R) ≠ C.d v0)
    (hdv : C.d v = C.d (v - C.R)) :
    ((C.e v0 : ℤ) + C.e (v0 - C.R)) - (C.e (v - C.R) + C.e (2 * v0 - v)) = 0 := by
    have haff := C.e_affine (x1 := v - C.R) (x2 := 2 * v0 - v) (x3 := v0) (x4 := v0 - C.R) (by ring)
    have s0 := C.e_shift v0
    have s1 := C.e_shift v
    have s2 := C.e_shift (v - C.R)
    have c0 := C.d_char v0
    have c1 := C.d_char v
    have c2 := C.d_char (v - C.R)
    have k0 := C.d_cases v0
    have k1 := C.d_cases v
    have k2 := C.d_cases (v - C.R)
    have e1 := C.he v0; have e2 := C.he (v - C.R); have e3 := C.he (2 * v0 - v); have e4 := C.he v
    have e5 := C.he (v0 - C.R); have e6 := C.he (v - C.R - C.R)
    have hp0 : (0 : ℤ) < C.p := by have := C.hp2; omega
    have hm0 := Int.emod_nonneg (C.q : ℤ) hp0.ne'
    have hm1 := Int.emod_lt_of_pos (C.q : ℤ) hp0
    set qp := (C.q : ℤ) % C.p
    -- the target value lies in [0, p)
    have hrange : 0 ≤ (C.e v0 : ℤ) + C.e (v0 - C.R) - C.e (v - C.R) ∧
        (C.e v0 : ℤ) + C.e (v0 - C.R) - C.e (v - C.R) < C.p := by
      rcases k0 with k0 | k0
      · have hw' : C.d (v - C.R) = qp - C.p := by
          rcases k2 with k2 | k2
          · exact absurd (k2.trans k0.symm) hdw
          · exact k2
        rw [hw'] at hdv
        constructor <;> push_cast at * <;> omega
      · have hw' : C.d (v - C.R) = qp := by
          rcases k2 with k2 | k2
          · exact k2
          · exact absurd (k2.trans k0.symm) hdw
        rw [hw'] at hdv
        constructor <;> push_cast at * <;> omega
    have hmod : (C.e (2 * v0 - v) : ℤ) ≡
        (C.e v0 : ℤ) + C.e (v0 - C.R) - C.e (v - C.R) [ZMOD (C.p : ℤ)] := by
      apply Int.ModEq.symm
      apply Int.modEq_iff_dvd.mpr
      convert haff using 1
      ring
    have e := hmod.eq
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast C.he (2*v0-v)),
      Int.emod_eq_of_lt hrange.1 hrange.2] at e
    omega

set_option maxHeartbeats 1600000 in
/-- Lemma 3.28 (v0 any low special integer with g ≤ v0). -/
lemma l328 {v v0 : ℤ} (hv0 : C.S v0) (hv0l : v0 < C.Q) (hv : C.S v) (hvh : C.Q ≤ v)
    (hS0 : C.Pl (v - C.R)) (hg0 : 0 ≤ 2 * v0 + C.R - v) (hg1 : 2 * v0 + C.R - v ≤ v0) :
    ¬ (C.S (2 * v0 + C.R - v) ∨ C.Pp (2 * v0 + C.R - v)) := by
  intro hg
  have hQ := C.hQ
  have hvp := (C.S_range hv).2
  obtain ⟨hPw, hhw⟩ := C.l321 hv hvh (Or.inr hS0) hv0 hv0l
  have hdw := (C.l320 (Or.inl hv) hvh hS0 hv0 hv0l).2
  have hdv : C.d v = C.d (v - C.R) := (C.h_cong_iff v (v - C.R)).1 (by rw [hhw, sub_self]; exact dvd_zero _)
  -- C11(g) and C21(v0)
  obtain ⟨_, _, g1, g2⟩ := C.C11_of_low (by omega) hg
  have hgR : 2 * v0 + C.R - v - C.R = 2 * v0 - v := by ring
  rw [hgR] at g1 g2
  have c21 : C.C21 v0 := by
    rcases hv0 with ⟨_, h⟩ | ⟨⟨h, _⟩, _⟩
    · exact h
    · omega
  obtain ⟨_, _, a1, a2⟩ := c21
  have hb0 : C.b v0 < C.b (2 * v0 - v) := by
    have hq0 : (0 : ℤ) ≤ C.q := by positivity
    have : (2 * v0 + C.R - v) * (C.q : ℤ) ≤ v0 * C.q := mul_le_mul_of_nonneg_right hg1 hq0
    have : (C.b v0 : ℤ) * C.p < C.b (2 * v0 - v) * C.p := by linarith
    have := lt_of_mul_lt_mul_right this (by positivity)
    exact_mod_cast this
  have hE := C.shift_balance hdw hdv
  have hX := C.b4_cong (v - C.R) (2 * v0 - v) v0 (v0 - C.R)
  rw [hE, sub_zero] at hX
  have hX2 := C.hρ.symm.dvd_of_dvd_mul_left hX
  have l39 := C.l39 hv0 hv0l
  have l310 := C.l310 hv hvh
  have hX0 : 0 < (C.b (v - C.R) : ℤ) + C.b (2 * v0 - v) - C.b v0 - C.b (v0 - C.R) := by omega
  have hXq := Int.le_of_dvd hX0 hX2
  -- 2 b(v−R) = b v + b(v − 2R) ≤ q − 1 + P − 1
  have hw11 := C.C11_of_low (C.low_of_sub hvh hvp).2 (Or.inr hPw)
  obtain ⟨_, _, w1, _⟩ := hw11
  unfold h at hhw
  have hbv := C.hb v
  have hb := C.bez
  have hP3 : (C.q : ℤ) + 4 ≤ 3 * C.P := by push_cast at *; omega
  have hQ3 : 2 * (C.p : ℤ) + 1 ≤ 3 * C.Q := by
    have := C.h9; have := C.hc2; have := C.hc1; omega
  have hp0 : (0 : ℤ) ≤ C.p := by positivity
  have hq0 : (0 : ℤ) ≤ C.q := by positivity
  have m1 := mul_le_mul_of_nonneg_left hP3 hp0
  have m2 := mul_le_mul_of_nonneg_right hQ3 hq0
  have := C.hp2
  push_cast at *
  nlinarith

lemma S_not_Pp {v : ℤ} (h : C.S v) : ¬ C.Pp v := by
  rintro (⟨⟨_, h1, _⟩, h2⟩ | ⟨⟨h1, _⟩, h2⟩) <;>
  rcases h with ⟨⟨_, a1, _⟩, ⟨_, _, a2, _⟩⟩ | ⟨⟨a1, _⟩, ⟨_, _, a2, _⟩⟩ <;> omega

lemma S_not_Pm {v : ℤ} (h : C.S v) : ¬ C.Pm v := by
  rintro (⟨⟨_, h1, _⟩, h2⟩ | ⟨⟨h1, _⟩, h2⟩) <;>
  rcases h with ⟨⟨_, a1, a3, _⟩, _⟩ | ⟨⟨a1, _, a3, _⟩, _⟩ <;> omega

lemma Pp_not_Pm {v : ℤ} (h : C.Pp v) : ¬ C.Pm v := by
  rintro (⟨⟨_, h1, h3, _⟩, h2⟩ | ⟨⟨h1, _⟩, h2⟩) <;>
  rcases h with ⟨⟨_, a1, _⟩, a2⟩ | ⟨⟨a1, _, a3, _⟩, _⟩ <;> omega

open Classical

/-- the index set [0, p). -/
noncomputable def I : Finset ℤ := Finset.Ico 0 C.p
noncomputable def SS : Finset ℤ := C.I.filter C.S
noncomputable def NN : Finset ℤ := C.I.filter (fun v => ¬ C.S v ∧ ¬ C.Pl v)
noncomputable def UU : Finset ℤ := C.I.filter (fun v => C.S v ∨ C.Pp v)
noncomputable def LL : Finset ℤ := C.I.filter (fun v => C.S v ∨ C.Pm v)

lemma card_I : (C.I.card : ℤ) = C.p := by
  unfold I; rw [Int.card_Ico]; simp

/-- |S| − |N| = |S ∪ P⁺| + |S ∪ P⁻| − p. -/
lemma SN_eq : (C.SS.card : ℤ) - C.NN.card = C.UU.card + C.LL.card - C.p := by
  have h1 : C.UU ∩ C.LL = C.SS := by
    unfold UU LL SS; rw [← Finset.filter_and]
    apply Finset.filter_congr
    intro v _
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · exact h
      · exact h
      · exact h'
      · exact absurd h' (C.Pp_not_Pm h)
    · intro h; exact ⟨Or.inl h, Or.inl h⟩
  have h2 : C.UU ∪ C.LL = C.I.filter (fun v => ¬ (¬ C.S v ∧ ¬ C.Pl v)) := by
    unfold UU LL; rw [← Finset.filter_or]
    apply Finset.filter_congr
    intro v _; unfold Pl; tauto
  have i1 := Finset.card_union_add_card_inter C.UU C.LL
  have i2 := Finset.card_filter_add_card_filter_not (s := C.I) (fun v => ¬ C.S v ∧ ¬ C.Pl v)
  rw [h1] at i1
  rw [h2] at i1
  have hI := C.card_I
  unfold NN
  push_cast at *
  omega

noncomputable def lowS : Finset ℤ := C.SS.filter (· < C.Q)
noncomputable def highS : Finset ℤ := C.SS.filter (fun v => ¬ v < C.Q)

lemma card_SS_split : C.SS.card = C.lowS.card + C.highS.card :=
  (Finset.card_filter_add_card_filter_not (s := C.SS) (· < C.Q)).symm

lemma mem_lowS {v : ℤ} : v ∈ C.lowS ↔ C.S v ∧ v < C.Q := by
  unfold lowS SS I; simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨C.S_range h, h⟩, h'⟩

lemma mem_highS {v : ℤ} : v ∈ C.highS ↔ C.S v ∧ C.Q ≤ v := by
  unfold highS SS I; simp only [Finset.mem_filter, Finset.mem_Ico, not_lt]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨C.S_range h, h⟩, h'⟩

lemma card_highS : C.highS.card ≤ C.p - C.Q := by
  have : C.highS ⊆ Finset.Ico (C.Q : ℤ) C.p := by
    intro v hv; rw [C.mem_highS] at hv; rw [Finset.mem_Ico]; exact ⟨hv.2, (C.S_range hv.1).2⟩
  have := Finset.card_le_card this
  rw [Int.card_Ico] at this
  have := C.hQ
  omega

lemma card_lowS : C.lowS.card ≤ C.p - C.Q := by
  rcases C.lowS.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · set m := C.lowS.min' h
    have hm := C.lowS.min'_mem h
    rw [C.mem_lowS] at hm
    have : C.lowS ⊆ Finset.Ico m (m + (C.p - C.Q)) := by
      intro v hv
      have hle := C.lowS.min'_le v hv
      rw [C.mem_lowS] at hv
      rw [Finset.mem_Ico]
      exact ⟨hle, (C.low_close hv.1 hv.2 hm.1 hm.2).1⟩
    have := Finset.card_le_card this
    rw [Int.card_Ico] at this
    have := C.hQ
    omega

/-- the standing hypothesis of the proof: |S ∪ P±| > 2p/3. -/
structure Big : Prop where
  hU : 2 * (C.p : ℤ) < 3 * C.UU.card
  hL : 2 * (C.p : ℤ) < 3 * C.LL.card

lemma SN_big (hB : C.Big) : (C.p : ℤ) < 3 * ((C.SS.card : ℤ) - C.NN.card) := by
  have := C.SN_eq; have := hB.hU; have := hB.hL; linarith

lemma SS_big (hB : C.Big) : (C.p : ℤ) < 3 * C.SS.card := by
  have := C.SN_big hB; have : (0 : ℤ) ≤ C.NN.card := by positivity
  linarith

lemma lowS_nonempty (hB : C.Big) : C.lowS.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro h
  have h1 := C.card_SS_split; rw [h, Finset.card_empty, zero_add] at h1
  have := C.card_highS; have := C.SS_big hB; have := C.hc2; have := C.h9; have := C.hQ
  push_cast at *; omega

lemma highS_nonempty (hB : C.Big) : C.highS.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro h
  have h1 := C.card_SS_split; rw [h, Finset.card_empty, add_zero] at h1
  have := C.card_lowS; have := C.SS_big hB; have := C.hc2; have := C.h9; have := C.hQ
  push_cast at *; omega

/-- f is injective on [0, p). -/
lemma f_inj {v w : ℤ} (hv : 0 ≤ v ∧ v < C.p) (hw : 0 ≤ w ∧ w < C.p) (e : C.f v = C.f w) : v = w := by
  unfold f at e; split_ifs at e <;> omega

/-- |S| − |N| ≤ |S0|, where S0 = {v ∈ S : f v ∈ P}. -/
lemma SN_le_S0 : (C.SS.card : ℤ) - C.NN.card ≤ (C.SS.filter (fun v => C.Pl (C.f v))).card := by
  have hmap : Set.MapsTo C.f (C.SS.filter (fun v => ¬ C.Pl (C.f v)) : Set ℤ) (C.NN : Set ℤ) := by
    intro v hv
    simp only [SS, I, Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hv
    simp only [NN, I, Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
    exact ⟨C.f_range hv.1.1.1 hv.1.1.2, C.l325 hv.1.2, hv.2⟩
  have hinj : Set.InjOn C.f (C.SS.filter (fun v => ¬ C.Pl (C.f v)) : Set ℤ) := by
    intro v hv w hw e
    simp only [SS, I, Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hv hw
    exact C.f_inj hv.1.1 hw.1.1 e
  have h1 := Finset.card_le_card_of_injOn _ hmap hinj
  have h2 := Finset.card_filter_add_card_filter_not (s := C.SS) (fun v => C.Pl (C.f v))
  push_cast at *
  omega

lemma chainZ : (C.R : ℤ) < C.Q ∧ (C.p : ℤ) ≤ C.Q + C.R ∧ 2 * (C.R : ℤ) < C.p ∧ (C.Q : ℤ) < C.p ∧
    3 * (C.R : ℤ) < C.p ∧ 1 ≤ (C.R : ℤ) := by
  have := C.hc1; have := C.hc2; have := C.hc3; have := C.hc4; have := C.h9; have := C.hQ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

section V0
variable (hB : C.Big)

/-- v0: the largest low special integer. -/
noncomputable def v0 : ℤ := C.lowS.max' (C.lowS_nonempty hB)

lemma v0_spec : C.S (C.v0 hB) ∧ C.v0 hB < C.Q := C.mem_lowS.1 (C.lowS.max'_mem _)

lemma v0_max {v : ℤ} (hv : C.S v) (hl : v < C.Q) : v ≤ C.v0 hB :=
  C.lowS.le_max' v (C.mem_lowS.2 ⟨hv, hl⟩)

lemma v0_close {v : ℤ} (hv : C.S v) (hl : v < C.Q) : C.v0 hB - (C.p - C.Q) < v := by
  have := (C.low_close (C.v0_spec hB).1 (C.v0_spec hB).2 hv hl).1; push_cast at this; omega

/-- Case 1: v0 < r*. -/
lemma case1 (h1 : C.v0 hB < C.R) : False := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := C.chainZ
  have hmap : Set.MapsTo (fun v : ℤ => if v < C.Q then v else v - C.p + C.R) (C.SS : Set ℤ)
      (Finset.Ico (0 : ℤ) C.R : Set ℤ) := by
    intro v hv
    simp only [SS, I, Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hv
    simp only [Finset.coe_Ico, Set.mem_Ico]
    split_ifs with h
    · have := C.v0_max hB hv.2 h; omega
    · omega
  have hinj : Set.InjOn (fun v : ℤ => if v < C.Q then v else v - C.p + C.R) (C.SS : Set ℤ) := by
    intro v hv w hw e
    simp only [SS, I, Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hv hw
    simp only at e
    split_ifs at e with h h' h'
    · exact e
    · exfalso
      -- v low, w high, w = v − R + p = f v
      have hf : C.f v = w := by
        unfold f; rw [if_neg (by have := C.v0_max hB hv.2 h; omega)]; omega
      exact C.l325 hv.2 (hf ▸ hw.2)
    · exfalso
      have hf : C.f w = v := by
        unfold f; rw [if_neg (by have := C.v0_max hB hw.2 h'; omega)]; omega
      exact C.l325 hw.2 (hf ▸ hv.2)
    · omega
  have hc := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Int.card_Ico] at hc
  have := C.SS_big hB; have := C.h9
  have : (C.SS.card : ℤ) ≤ C.R := by
    have : ((C.R : ℤ) - 0).toNat = C.R := by simp
    rw [this] at hc; exact_mod_cast hc
  omega

/-- Case 3: Q − R ≤ v0. -/
lemma case3 (h3 : (C.Q : ℤ) - C.R ≤ C.v0 hB) : False := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := C.chainZ
  obtain ⟨hv0S, hv0l⟩ := C.v0_spec hB
  set v0 := C.v0 hB
  set H : ℤ → ℤ := fun v => if v < C.Q then v else if v ≤ v0 + C.R then v - C.R else 2 * v0 + C.R - v
  set S0 := C.SS.filter (fun v => C.Pl (C.f v))
  have hcat : ∀ v ∈ S0, (v < C.Q → C.S (H v)) ∧ (C.Q ≤ v → v ≤ v0 + C.R → C.Pp (H v)) ∧
      (C.Q ≤ v → v0 + C.R < v → ¬ (C.S (H v) ∨ C.Pp (H v))) ∧ v0 - C.R < H v ∧ H v ≤ v0 := by
    intro v hv
    simp only [S0, SS, I, Finset.mem_filter, Finset.mem_Ico] at hv
    obtain ⟨⟨⟨hv0', hvp⟩, hvS⟩, hPl⟩ := hv
    have hfv : ∀ h : C.Q ≤ v, C.f v = v - C.R := fun h => by unfold f; rw [if_pos (by omega)]
    refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_, ?_, ?_⟩
    · simp only [H, if_pos h]; exact hvS
    · simp only [H, if_neg (show ¬ v < C.Q by omega), if_pos h']
      rw [hfv h] at hPl
      exact (C.l320 (Or.inl hvS) h hPl hv0S hv0l).1
    · simp only [H, if_neg (show ¬ v < C.Q by omega), if_neg (show ¬ v ≤ v0 + C.R by omega)]
      rw [hfv h] at hPl
      exact C.l328 hv0S hv0l hvS h hPl (by omega) (by omega)
    · simp only [H]; split_ifs with a b
      · have := C.v0_close hB hvS a; omega
      · omega
      · omega
    · simp only [H]; split_ifs with a b
      · exact C.v0_max hB hvS a
      · omega
      · omega
  have hmap : Set.MapsTo H (S0 : Set ℤ) (Finset.Ico (v0 - C.R + 1) (v0 + 1) : Set ℤ) := by
    intro v hv
    have := hcat v hv
    simp only [Finset.coe_Ico, Set.mem_Ico]; omega
  have hinj : Set.InjOn H (S0 : Set ℤ) := by
    intro v hv w hw e
    have cv := hcat v hv; have cw := hcat w hw
    have hv' := hv; have hw' := hw
    simp only [S0, SS, I, Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hv' hw'
    by_cases a : v < C.Q <;> by_cases b : w < C.Q
    · simp only [H, if_pos a, if_pos b] at e; exact e
    · exfalso
      have hSv := cv.1 a
      by_cases b' : w ≤ v0 + C.R
      · exact C.S_not_Pp hSv (e ▸ cw.2.1 (by omega) b')
      · exact cw.2.2.1 (by omega) (by omega) (Or.inl (e ▸ hSv))
    · exfalso
      have hSw := cw.1 b
      by_cases a' : v ≤ v0 + C.R
      · exact C.S_not_Pp hSw (e ▸ cv.2.1 (by omega) a')
      · exact cv.2.2.1 (by omega) (by omega) (Or.inl (e.symm ▸ hSw))
    · by_cases a' : v ≤ v0 + C.R <;> by_cases b' : w ≤ v0 + C.R
      · simp only [H, if_neg a, if_neg b, if_pos a', if_pos b'] at e; omega
      · exfalso; exact cw.2.2.1 (by omega) (by omega) (Or.inr (e ▸ cv.2.1 (by omega) a'))
      · exfalso; exact cv.2.2.1 (by omega) (by omega) (Or.inr (e.symm ▸ cw.2.1 (by omega) b'))
      · simp only [H, if_neg a, if_neg b, if_neg a', if_neg b'] at e; omega
  have hc := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Int.card_Ico] at hc
  have h0 : (C.SS.card : ℤ) - C.NN.card ≤ (S0.card : ℤ) := C.SN_le_S0
  have := C.SN_big hB
  rw [show v0 + 1 - (v0 - C.R + 1) = (C.R : ℤ) by ring, Int.toNat_natCast] at hc
  have : (S0.card : ℤ) ≤ C.R := by exact_mod_cast hc
  omega

end V0

lemma Nn_of {x : ℤ} (h0 : 0 ≤ x) (h1 : x < C.p) (hS : ¬ C.S x) (hP : ¬ C.Pp x) (hM : ¬ C.Pm x) :
    C.Nn x := ⟨h0, h1, hS, fun h => h.elim hP hM⟩

lemma C21_of_low {x : ℤ} (hx : x < C.Q) (h : C.S x ∨ C.Pm x) : C.C21 x := by
  rcases h with (⟨_, h⟩ | ⟨⟨h, _⟩, _⟩) | (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩)
  · exact h
  · omega
  · exact h
  · omega

lemma e_inj {x y : ℤ} (hx : 0 ≤ x ∧ x < C.p) (hy : 0 ≤ y ∧ y < C.p) (h : C.e x = C.e y) : x = y := by
  have h1 := dvd_sub (C.hea x) (C.hea y)
  rw [show (C.e x : ℤ) - (C.c - x * C.t) - ((C.e y : ℤ) - (C.c - y * C.t)) = (x - y) * C.t by
    rw [h]; ring] at h1
  have h2 := C.ht.symm.dvd_of_dvd_mul_right h1
  obtain ⟨k, hk⟩ := h2
  have hp0 : (0 : ℤ) < C.p := by have := C.hp2; omega
  have : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (C.p : ℤ) * k ≤ -C.p := by nlinarith
      omega
    · exact h
    · have : (C.p : ℤ) ≤ C.p * k := by nlinarith
      omega
  rw [this, mul_zero] at hk; omega

/-- at most three v ∈ [0, p) have e(v) ≥ p − 3. -/
lemma card_top3 : ((Finset.Ico (0 : ℤ) C.p).filter (fun x => C.p ≤ C.e x + 3)).card ≤ 3 := by
  have hmap : Set.MapsTo (fun x => (C.e x : ℤ)) ((Finset.Ico (0 : ℤ) C.p).filter (fun x => C.p ≤ C.e x + 3) : Set ℤ)
      (Finset.Ico ((C.p : ℤ) - 3) C.p : Set ℤ) := by
    intro x hx
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hx
    simp only [Finset.coe_Ico, Set.mem_Ico]
    have := C.he x; omega
  have hinj : Set.InjOn (fun x => (C.e x : ℤ)) ((Finset.Ico (0 : ℤ) C.p).filter (fun x => C.p ≤ C.e x + 3) : Set ℤ) := by
    intro x hx y hy e
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hx hy
    exact C.e_inj hx.1 hy.1 (by simp only at e; exact_mod_cast e)
  have := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Int.card_Ico] at this
  have h3 : ((C.p : ℤ) - (C.p - 3)).toNat = 3 := by omega
  rw [h3] at this; exact this

/-- every value in [0, p) is attained by e on [0, p). -/
lemma e_surj {y : ℤ} (hy : 0 ≤ y ∧ y < C.p) : ∃ x : ℤ, (0 ≤ x ∧ x < C.p) ∧ (C.e x : ℤ) = y := by
  have hmap : Set.MapsTo (fun x => (C.e x : ℤ)) (Finset.Ico (0 : ℤ) C.p : Set ℤ) (Finset.Ico (0 : ℤ) C.p : Set ℤ) := by
    intro x _; simp only [Finset.coe_Ico, Set.mem_Ico]; have := C.he x; omega
  have hinj : Set.InjOn (fun x => (C.e x : ℤ)) (Finset.Ico (0 : ℤ) C.p : Set ℤ) := by
    intro x hx z hz e
    simp only [Finset.coe_Ico, Set.mem_Ico] at hx hz
    exact C.e_inj hx hz (by simp only at e; exact_mod_cast e)
  have himg : (Finset.Ico (0 : ℤ) C.p).image (fun x => (C.e x : ℤ)) = Finset.Ico (0 : ℤ) C.p := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact hmap (Finset.mem_coe.2 hx)
    · rw [Finset.card_image_of_injOn hinj]
  have : y ∈ (Finset.Ico (0 : ℤ) C.p).image (fun x => (C.e x : ℤ)) := by
    rw [himg, Finset.mem_Ico]; exact hy
  obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 this
  exact ⟨x, Finset.mem_Ico.1 hx, by simpa using hxy⟩

lemma surj_of_card {s : Finset ℤ} {φ : ℤ → ℤ} {n : ℤ} (hmap : Set.MapsTo φ (s : Set ℤ) (Finset.Ico 0 n : Set ℤ))
    (hinj : Set.InjOn φ (s : Set ℤ)) (hn : 0 ≤ n) (hcard : n ≤ s.card) :
    ∀ x, 0 ≤ x → x < n → ∃ v ∈ s, φ v = x := by
  have himg : s.image φ = Finset.Ico 0 n := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact hmap (Finset.mem_coe.2 hx)
    · rw [Finset.card_image_of_injOn hinj, Int.card_Ico]; omega
  intro x h0 h1
  have : x ∈ s.image φ := by rw [himg, Finset.mem_Ico]; exact ⟨h0, h1⟩
  obtain ⟨v, hv, hvx⟩ := Finset.mem_image.1 this
  exact ⟨v, hv, hvx⟩

lemma mem_SS {v : ℤ} : v ∈ C.SS ↔ C.S v := by
  unfold SS I; rw [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun h => h.2, fun h => ⟨C.S_range h, h⟩⟩

section Case2
variable (hB : C.Big)

/-- Claim 3.29. -/
lemma claim329 (h2a : (C.R : ℤ) ≤ C.v0 hB) (h2b : C.v0 hB ≤ (C.Q : ℤ) - C.R - 1)
    {v : ℤ} (hv : C.S v) (hvl : v < C.v0 hB) :
    (C.Q ≤ 2 * C.v0 hB - v + C.R ∧ 2 * C.v0 hB - v + C.R < C.p ∧ ¬ C.S (2 * C.v0 hB - v + C.R))
      ∨ C.Nn (2 * C.v0 hB - v - C.R) ∨ C.Nn (2 * C.v0 hB - v) ∨ C.Nn (2 * C.v0 hB - v + C.R) := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := C.chainZ
  obtain ⟨hv0S, hv0l⟩ := C.v0_spec hB
  set v0 := C.v0 hB
  have hvl' : v < C.Q := by omega
  have hclose := C.v0_close hB hv hvl'
  have hv0' := (C.S_range hv).1
  by_cases hi : v ≤ 2 * v0 + C.R - C.Q
  · set w := 2 * v0 - v + C.R
    have hw1 : (C.Q : ℤ) ≤ w := by omega
    have hw2 : w < C.p := by omega
    by_cases hSw : C.S w
    · right; right; left
      have hfw : C.f w = 2 * v0 - v := by unfold f; rw [if_pos (by omega)]; ring
      have hPl : ¬ C.Pl (w - C.R) := by
        intro hPl
        have := C.l328 hv0S hv0l hSw hw1 hPl (by omega) (by omega)
        apply this; left
        rw [show 2 * v0 + C.R - w = v by ring]; exact hv
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [← hfw]; exact C.l325 hSw
      · rw [show 2 * v0 - v = w - C.R by ring]; exact hPl
    · left; exact ⟨hw1, hw2, hSw⟩
  · push Not at hi
    set u := 2 * v0 - v
    have hu1 : v0 < u := by omega
    have hu2 : u ≤ (C.Q : ℤ) - C.R - 1 := by omega
    have hSu : ¬ C.S u := fun h => by have := C.v0_max hB h (by omega); omega
    by_cases hPl : C.Pl u
    · rcases hPl with hPp | hPm
      · -- u ∈ P⁺: u + R ∈ N
        right; right; right
        have hc11 : C.C11 u ∧ C.P ≤ C.b u := by
          rcases hPp with h | ⟨⟨h, _⟩, _⟩
          · exact h
          · omega
        refine C.Nn_of (by omega) (by omega) ?_ ?_ ?_
        · intro h
          have := C.l314 hc11.1 (C.C21_of_low (by omega) (Or.inl h)); omega
        · intro h
          obtain ⟨_, _, h1, _⟩ := C.C11_of_low (by omega) (Or.inr h)
          rw [show u + C.R - C.R = u by ring] at h1; omega
        · intro h
          have := C.l314 hc11.1 (C.C21_of_low (by omega) (Or.inr h)); omega
      · -- u ∈ P⁻: u − R ∈ N
        right; left
        have hc21 : C.C21 u ∧ C.P ≤ C.b (u - C.R) := by
          rcases hPm with h | ⟨⟨h, _⟩, _⟩
          · exact h
          · omega
        refine C.Nn_of (by omega) (by omega) ?_ ?_ ?_
        · intro h
          have := C.l312 hc21.1 (C.C11_of_low (by omega) (Or.inl h)); omega
        · intro h
          have := C.l312 hc21.1 (C.C11_of_low (by omega) (Or.inr h)); omega
        · intro h
          obtain ⟨_, _, h1, _⟩ := C.C21_of_low (by omega) (Or.inr h)
          omega
    · right; right; left
      exact C.Nn_of (by omega) (by omega) hSu (fun h => hPl (Or.inl h)) (fun h => hPl (Or.inr h))


lemma highS_eq : (Finset.Ico (C.Q : ℤ) C.p).filter C.S = C.highS := by
  ext v; rw [C.mem_highS, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2, (C.S_range h1).2⟩, h1⟩

/-- Case 2 counting: |S| ≤ 1 + |N| + (p − Q). -/
lemma case2_count (h2a : (C.R : ℤ) ≤ C.v0 hB) (h2b : C.v0 hB ≤ (C.Q : ℤ) - C.R - 1) :
    (C.SS.card : ℤ) ≤ 1 + C.NN.card + (C.p - C.Q) := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := C.chainZ
  obtain ⟨hv0S, hv0l⟩ := C.v0_spec hB
  set v0 := C.v0 hB
  set L := C.lowS.erase v0
  set T := C.NN ∪ (Finset.Ico (C.Q : ℤ) C.p).filter (fun v => ¬ C.S v)
  set ψ : ℤ → ℤ := fun v =>
    if (C.Q : ℤ) ≤ 2 * v0 - v + C.R ∧ 2 * v0 - v + C.R < C.p ∧ ¬ C.S (2 * v0 - v + C.R)
      then 2 * v0 - v + C.R
    else if C.Nn (2 * v0 - v) then 2 * v0 - v
    else if C.Nn (2 * v0 - v - C.R) then 2 * v0 - v - C.R
    else 2 * v0 - v + C.R
  have hmemL : ∀ v ∈ L, C.S v ∧ v < v0 := by
    intro v hv
    rw [Finset.mem_erase, C.mem_lowS] at hv
    exact ⟨hv.2.1, lt_of_le_of_ne (C.v0_max hB hv.2.1 hv.2.2) hv.1⟩
  have hNN : ∀ x, C.Nn x → x ∈ C.NN := by
    intro x ⟨h0, h1, h2, h3⟩
    simp only [NN, I, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h0, h1⟩, h2, h3⟩
  have hmap : Set.MapsTo ψ (L : Set ℤ) (T : Set ℤ) := by
    intro v hv
    obtain ⟨hvS, hvl⟩ := hmemL v hv
    have cl := C.claim329 hB h2a h2b hvS hvl
    show ψ v ∈ (T : Set ℤ)
    rw [Finset.mem_coe]
    simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    simp only [ψ]
    split_ifs with c1 c2 c3
    · right; exact ⟨⟨c1.1, c1.2.1⟩, c1.2.2⟩
    · left; exact hNN _ c2
    · left; exact hNN _ c3
    · left
      rcases cl with h | h | h | h
      · exact absurd h c1
      · exact absurd h c3
      · exact absurd h c2
      · exact hNN _ h
  have hform : ∀ v, ψ v = 2 * v0 - v + C.R ∨ ψ v = 2 * v0 - v ∨ ψ v = 2 * v0 - v - C.R := by
    intro v; simp only [ψ]; split_ifs <;> simp
  have hinj : Set.InjOn ψ (L : Set ℤ) := by
    intro v hv w hw e
    obtain ⟨hvS, hvl⟩ := hmemL v hv
    obtain ⟨hwS, hwl⟩ := hmemL w hw
    have := C.low_close hvS (by omega) hwS (by omega)
    rcases hform v with a | a | a <;> rcases hform w with b | b | b <;> rw [a, b] at e <;> omega
  have h1 : L.card ≤ T.card := Finset.card_le_card_of_injOn ψ hmap hinj
  have h2 : T.card ≤ C.NN.card + ((Finset.Ico (C.Q : ℤ) C.p).filter (fun v => ¬ C.S v)).card :=
    Finset.card_union_le _ _
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.Ico (C.Q : ℤ) C.p) C.S
  rw [C.highS_eq, Int.card_Ico] at h3
  have e3 : ((C.highS.card + ((Finset.Ico (C.Q : ℤ) C.p).filter (fun v => ¬ C.S v)).card : ℕ) : ℤ)
      = (C.p : ℤ) - C.Q := by rw [h3]; exact Int.toNat_of_nonneg (by omega)
  have h4 : L.card + 1 = C.lowS.card := Finset.card_erase_add_one (C.mem_lowS.2 ⟨hv0S, hv0l⟩)
  have h5 := C.card_SS_split
  have h1' : (L.card : ℤ) ≤ T.card := by exact_mod_cast h1
  have h2' : (T.card : ℤ) ≤ C.NN.card + ((Finset.Ico (C.Q : ℤ) C.p).filter (fun v => ¬ C.S v)).card := by
    exact_mod_cast h2
  have h4' : (L.card : ℤ) + 1 = C.lowS.card := by exact_mod_cast h4
  have h5' : (C.SS.card : ℤ) = C.lowS.card + C.highS.card := by exact_mod_cast h5
  push_cast at e3
  omega

/-- Case 2 forces p = 3R + 1, Q = 2R + 1, v0 = R and |S| = R + 1 + |N|. -/
lemma case2_tight (h2a : (C.R : ℤ) ≤ C.v0 hB) (h2b : C.v0 hB ≤ (C.Q : ℤ) - C.R - 1) :
    (C.p : ℤ) = 3 * C.R + 1 ∧ (C.Q : ℤ) = 2 * C.R + 1 ∧ C.v0 hB = C.R ∧
      (C.SS.card : ℤ) = C.R + 1 + C.NN.card := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := C.chainZ
  have h1 := C.case2_count hB h2a h2b
  have h2 := C.SN_eq
  have h3 := hB.hU
  have h4 := hB.hL
  have h5 := C.SN_big hB
  have hpR : (C.p : ℤ) = 3 * C.R + 1 := by omega
  refine ⟨hpR, by omega, by omega, by omega⟩


/-- **Case 2** leads to a contradiction (needs p ≥ 11). -/
lemma case2 (h2a : (C.R : ℤ) ≤ C.v0 hB) (h2b : C.v0 hB ≤ (C.Q : ℤ) - C.R - 1) : False := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := C.chainZ
  obtain ⟨hp3, hQ3, hv0R, hcard⟩ := C.case2_tight hB h2a h2b
  obtain ⟨hv0S, hv0l⟩ := C.v0_spec hB
  have hp7 := C.hp7
  have hpodd := C.hpodd
  set v0 := C.v0 hB
  have hpo : (C.p : ℤ) % 2 = 1 := by exact_mod_cast hpodd
  have hR2 : (2 : ℤ) ≤ C.R := by omega
  have hlow : ∀ v, C.S v → v < C.Q → 1 ≤ v ∧ v ≤ C.R := by
    intro v hv hl
    have := C.v0_close hB hv hl; have := C.v0_max hB hv hl; omega
  set φ : ℤ → ℤ := fun v => if v < C.Q then v else v - 2 * C.R - 1
  have hmap : Set.MapsTo φ (C.SS : Set ℤ) (Finset.Ico 0 ((C.R : ℤ) + 1) : Set ℤ) := by
    intro v hv
    rw [Finset.mem_coe, C.mem_SS] at hv
    have := C.S_range hv
    show φ v ∈ (Finset.Ico 0 ((C.R : ℤ) + 1) : Set ℤ)
    rw [Finset.mem_coe, Finset.mem_Ico]
    simp only [φ]
    split_ifs with h
    · have := hlow v hv h; omega
    · omega
  have hinj : Set.InjOn φ (C.SS : Set ℤ) := by
    intro v hv w hw e
    rw [Finset.mem_coe, C.mem_SS] at hv hw
    have := C.S_range hv; have := C.S_range hw
    simp only [φ] at e
    split_ifs at e with a b b
    · exact e
    · exfalso
      have hf : C.f v = w := by
        have := hlow v hv a
        unfold f; rw [if_neg (by omega)]; omega
      exact C.l325 hv (hf ▸ hw)
    · exfalso
      have hf : C.f w = v := by
        have := hlow w hw b
        unfold f; rw [if_neg (by omega)]; omega
      exact C.l325 hw (hf ▸ hv)
    · omega
  have hle := Finset.card_le_card_of_injOn φ hmap hinj
  rw [Int.card_Ico] at hle
  have hle' : (C.SS.card : ℤ) ≤ C.R + 1 := by
    have : ((C.R : ℤ) + 1 - 0).toNat = C.R + 1 := by omega
    rw [this] at hle; exact_mod_cast hle
  have hN0 : (C.NN.card : ℤ) = 0 := by
    have : (0 : ℤ) ≤ C.NN.card := by positivity
    omega
  have hNn : ∀ x, ¬ C.Nn x := by
    intro x hx
    have : x ∈ C.NN := by
      obtain ⟨h0, h1, h2, h3⟩ := hx
      simp only [NN, I, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h0, h1⟩, h2, h3⟩
    have := Finset.card_pos.2 ⟨x, this⟩
    omega
  have hPl_of : ∀ x : ℤ, 0 ≤ x → x < C.p → ¬ C.S x → C.Pl x := by
    intro x h0 h1 h2; by_contra h3; exact hNn x ⟨h0, h1, h2, h3⟩
  have hsurj := surj_of_card hmap hinj (by omega) (by omega)
  have c330f : ∀ x : ℤ, 0 ≤ x → x < C.R → C.S x ∨ C.S (x + 2 * C.R + 1) := by
    intro x h0 h1
    obtain ⟨v, hv, hvx⟩ := hsurj x h0 (by omega)
    rw [C.mem_SS] at hv
    simp only [φ] at hvx
    split_ifs at hvx with a
    · left; rw [← hvx]; exact hv
    · right; rw [show x + 2 * C.R + 1 = v by omega]; exact hv
  set φ' : ℤ → ℤ := fun v => if v < C.Q then v else 3 * C.R - v
  have hmap' : Set.MapsTo φ' (C.SS : Set ℤ) (Finset.Ico 0 ((C.R : ℤ) + 1) : Set ℤ) := by
    intro v hv
    rw [Finset.mem_coe, C.mem_SS] at hv
    have := C.S_range hv
    show φ' v ∈ (Finset.Ico 0 ((C.R : ℤ) + 1) : Set ℤ)
    rw [Finset.mem_coe, Finset.mem_Ico]
    simp only [φ']
    split_ifs with h
    · have := hlow v hv h; omega
    · omega
  have hg_aux : ∀ w, C.S w → C.Q ≤ w → ¬ C.S (3 * C.R - w) := by
    intro w hw hwh hS
    have hwp := (C.S_range hw).2
    have hfw : C.f w = w - C.R := by unfold f; rw [if_pos (by omega)]
    have hPl : C.Pl (w - C.R) := hPl_of _ (by omega) (by omega) (hfw ▸ C.l325 hw)
    have := C.l328 hv0S hv0l hw hwh hPl (by omega) (by omega)
    apply this; left
    rw [show 2 * v0 + C.R - w = 3 * C.R - w by rw [hv0R]; ring]; exact hS
  have hinj' : Set.InjOn φ' (C.SS : Set ℤ) := by
    intro v hv w hw e
    rw [Finset.mem_coe, C.mem_SS] at hv hw
    simp only [φ'] at e
    split_ifs at e with a b b
    · exact e
    · exfalso; exact hg_aux w hw (by omega) (e ▸ hv)
    · exfalso; exact hg_aux v hv (by omega) (e.symm ▸ hw)
    · omega
  have hsurj' := surj_of_card hmap' hinj' (by omega) (by omega)
  have c330g : ∀ x : ℤ, 0 ≤ x → x < C.R → C.S x ∨ C.S (3 * C.R - x) := by
    intro x h0 h1
    obtain ⟨v, hv, hvx⟩ := hsurj' x h0 (by omega)
    rw [C.mem_SS] at hv
    simp only [φ'] at hvx
    split_ifs at hvx with a
    · left; rw [← hvx]; exact hv
    · right; rw [show 3 * C.R - x = v by omega]; exact hv
  have hqp : (C.q : ℤ) % C.p = 3 := by
    have hb := C.bez
    have : (C.q : ℤ) = 3 + C.p * (C.q - 3 * C.P) := by
      rw [hQ3] at hb; rw [hp3] at hb ⊢; nlinarith
    rw [this, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hdclass : ∀ x, C.d x = 3 - C.p ↔ C.p ≤ (C.e x : ℤ) + 3 := by
    intro x
    have h1 := C.d_char x
    rw [hqp] at h1
    rcases C.d_cases x with h | h <;> rw [hqp] at h <;> constructor <;> intro h' <;> omega
  have c331 : ∀ v' : ℤ, C.Q ≤ v' → v' < C.p → C.S v' ∨ C.Pm v' := by
    intro v' h1 h2
    by_cases hS : C.S v'
    · exact Or.inl hS
    rcases hPl_of v' (by omega) h2 hS with hPp | hPm
    · exfalso
      have hc12 : C.P ≤ C.b v' := by
        rcases hPp with ⟨⟨_, h, _⟩, _⟩ | ⟨⟨_, _, h, _⟩, _⟩
        · omega
        · exact h
      rcases c330f (v' - 2 * C.R - 1) (by omega) (by omega) with hw | hw
      · obtain ⟨_, _, a1, _⟩ := C.C11_of_low (by omega) (Or.inl hw)
        rw [show v' - 2 * C.R - 1 - C.R = v' - C.p by omega, C.b_sub_p] at a1
        omega
      · rw [show v' - 2 * C.R - 1 + 2 * C.R + 1 = v' by ring] at hw; exact hS hw
    · exact Or.inr hPm
  have hmid : ∀ x : ℤ, C.R < x → x ≤ 2 * C.R → C.d x ≠ C.d v0 := by
    intro x h1 h2
    have hxS : ¬ C.S x := fun h => by have := C.v0_max hB h (by omega); omega
    have := C.l320 (c331 (x + C.R) (by omega) (by omega)) (by omega)
      (by rw [show x + C.R - C.R = x by ring]; exact hPl_of x (by omega) (by omega) hxS) hv0S hv0l
    rw [show x + C.R - C.R = x by ring] at this; exact this.2
  have hcount := C.card_top3
  have hdv0 : (4 : ℤ) ≤ C.R → C.d v0 = 3 - C.p := by
    intro hR4
    by_contra hne
    have hsub : Finset.Ico ((C.R : ℤ) + 1) (2 * C.R + 1)
        ⊆ (Finset.Ico (0 : ℤ) C.p).filter (fun x => C.p ≤ C.e x + 3) := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hm := hmid x (by omega) (by omega)
      have hd : C.d x = 3 - C.p := by
        have k1 := C.d_cases x
        have k2 := C.d_cases v0
        rw [hqp] at k1 k2
        rcases k1 with h | h
        · rcases k2 with h' | h'
          · exact absurd (h.trans h'.symm) hm
          · exact absurd h' hne
        · exact h
      exact_mod_cast (hdclass x).1 hd
    have := Finset.card_le_card hsub
    rw [Int.card_Ico] at this
    omega
  obtain ⟨vh, hvh⟩ := C.highS_nonempty hB
  rw [C.mem_highS] at hvh
  have c332 : ∃ v1, C.S v1 ∧ v1 < C.R := by
    by_contra hno
    push Not at hno
    have hall : ∀ x : ℤ, 0 ≤ x → x < C.p → x ≠ v0 → C.d x ≠ C.d v0 := by
      intro x h0 h1 hx
      by_cases a : x < C.R
      · have hxS : ¬ C.S x := fun h => absurd a (not_lt.2 (hno x h))
        have hS' : C.S (x + 2 * C.R + 1) := by
          rcases c330f x h0 a with h | h
          · exact absurd h hxS
          · exact h
        have hPlx : C.Pl (x + 2 * C.R + 1 + C.R - C.p) := by
          rw [show x + 2 * C.R + 1 + C.R - C.p = x by omega]
          exact hPl_of x h0 (by omega) hxS
        have := C.l322 (Or.inl hS') (by omega) hPlx hv0S hv0l
        rw [show x + 2 * C.R + 1 + C.R - C.p = x by omega] at this; exact this.2
      · by_cases b : x ≤ 2 * C.R
        · exact hmid x (by omega) b
        · have hS' : C.S x := by
            rcases c330f (x - 2 * C.R - 1) (by omega) (by omega) with h | h
            · exact absurd (show x - 2 * C.R - 1 < C.R by omega) (not_lt.2 (hno _ h))
            · rw [show x - 2 * C.R - 1 + 2 * C.R + 1 = x by ring] at h; exact h
          exact fun e => C.l318 hv0S hv0l hS' (by omega) e.symm
    have two : ∃ x1 x2 : ℤ, (0 ≤ x1 ∧ x1 < C.p) ∧ (0 ≤ x2 ∧ x2 < C.p) ∧ C.e x1 ≠ C.e x2 ∧
        C.d x1 = C.d v0 ∧ C.d x2 = C.d v0 := by
      have k2 := C.d_cases v0
      rw [hqp] at k2
      have hc3 := C.d_char
      rcases k2 with hd | hd
      · obtain ⟨x1, hx1, e1⟩ := C.e_surj (y := 0) (by omega)
        obtain ⟨x2, hx2, e2⟩ := C.e_surj (y := 1) (by omega)
        refine ⟨x1, x2, hx1, hx2, by omega, ?_, ?_⟩
        · rw [hd, ← hqp]; exact (C.d_char x1).2 (by rw [hqp]; omega)
        · rw [hd, ← hqp]; exact (C.d_char x2).2 (by rw [hqp]; omega)
      · obtain ⟨x1, hx1, e1⟩ := C.e_surj (y := (C.p : ℤ) - 1) (by omega)
        obtain ⟨x2, hx2, e2⟩ := C.e_surj (y := (C.p : ℤ) - 2) (by omega)
        refine ⟨x1, x2, hx1, hx2, by omega, ?_, ?_⟩
        · rw [hd]; exact (hdclass x1).2 (by omega)
        · rw [hd]; exact (hdclass x2).2 (by omega)
    obtain ⟨x1, x2, hx1, hx2, hne, d1, d2⟩ := two
    have a1 : x1 = v0 := by by_contra h; exact hall x1 hx1.1 hx1.2 h d1
    have a2 : x2 = v0 := by by_contra h; exact hall x2 hx2.1 hx2.2 h d2
    rw [a1, a2] at hne; exact hne rfl
  obtain ⟨v1, hv1S, hv1R⟩ := c332
  have hv1r := C.S_range hv1S
  set w := v1 + 2 * C.R + 1
  have hfv1 : C.f v1 = w := by unfold f; rw [if_neg (by omega)]; omega
  have hwS : ¬ C.S w := hfv1 ▸ C.l325 hv1S
  have hS2 : C.S (C.R - 1 - v1) := by
    rcases c330g (C.R - 1 - v1) (by omega) (by omega) with h | h
    · exact h
    · rw [show 3 * C.R - (C.R - 1 - v1) = w by ring] at h; exact absurd h hwS
  have hR4 : (4 : ℤ) ≤ C.R := by
    have := hlow _ hS2 (by omega); have := hlow _ hv1S (by omega); omega
  have hdv0 := hdv0 hR4
  have hsame : ∀ u, C.S u → u < C.Q → C.d u = C.d v0 := by
    intro u hu hul
    have a := C.l318 hu hul hvh.1 hvh.2
    have b := C.l318 hv0S hv0l hvh.1 hvh.2
    exact C.d_two a (Ne.symm b)
  have hdw : C.d v0 = C.d w :=
    C.l323 (by omega) (by omega) (by omega) (hPl_of w (by omega) (by omega) hwS)
      (by rw [show w + C.R - C.p = v1 by omega]; exact hv1S) hv0S hv0l hvh.1 hvh.2
  have hd1 := hsame v1 hv1S (by omega)
  have hd2 := hsame (C.R - 1 - v1) hS2 (by omega)
  have hmem : ∀ x : ℤ, 0 ≤ x → x < C.p → C.d x = C.d v0 →
      x ∈ (Finset.Ico (0 : ℤ) C.p).filter (fun x => C.p ≤ C.e x + 3) := by
    intro x h0 h1 hx
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨h0, h1⟩, ?_⟩
    rw [hdv0] at hx
    exact_mod_cast (hdclass x).1 hx
  have hsub : ({v1, C.R - 1 - v1, v0, w} : Finset ℤ)
      ⊆ (Finset.Ico (0 : ℤ) C.p).filter (fun x => C.p ≤ C.e x + 3) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hmem _ (by omega) (by omega) hd1
    · exact hmem _ (by omega) (by omega) hd2
    · exact hmem _ (by omega) (by omega) rfl
    · exact hmem _ (by omega) (by omega) hdw.symm
  have h4 : ({v1, C.R - 1 - v1, v0, w} : Finset ℤ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have := Finset.card_le_card hsub
  omega

end Case2

/-- **The main combinatorial theorem of Section 3**: the standing hypothesis is impossible. -/
theorem not_big : ¬ C.Big := by
  intro hB
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := C.chainZ
  by_cases h1 : C.v0 hB < C.R
  · exact C.case1 hB h1
  by_cases h3 : (C.Q : ℤ) - C.R ≤ C.v0 hB
  · exact C.case3 hB h3
  exact C.case2 hB (by omega) (by omega)

end DtS3


/-!
# The Gallot–Moree bound for ternary cyclotomic polynomials

Main result: `dt_two_thirds`. For primes p < q < r, every coefficient a of Φ_pqr
satisfies 3·|a| ≤ 2p (the corrected Sister Beiter conjecture).

This file links the concrete coefficients (`Coefficients.lean`) to the abstract counting
argument of Section 3 of Juran–Moree–Riekert–Schmitz–Völlmecke (`Section3.lean`), and treats
p ≤ 5 with Bzdęga's bound.
-/

open Polynomial Finset

/-! ## Brick 8: linking Section 3 to the concrete coefficients -/

lemma dtA_r {p q r : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r) : dtA p q r r = dtinv p q := by
  have := Fact.mk hp
  have h0 : (r : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  unfold dtA dtinv; congr 1; push_cast
  rw [mul_inv, mul_comm ((q : ZMod p)⁻¹), ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

lemma dtA_q {p q r : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q) : dtA p q r q = dtinv p r := by
  have := Fact.mk hp
  have h0 : (q : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  unfold dtA dtinv; congr 1; push_cast
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

lemma dt_chain_bounds {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hrp : r ≠ p) (hrq : r ≠ q) (hch : dtChain p (dtinv p q) (dtinv p r)) (n : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff n ≤ dtinv p r ∧
    -(cyclotomic (p * q * r) ℤ).coeff n ≤ (p : ℤ) - dtinv p r ∧
    -(cyclotomic (p * q * r) ℤ).coeff n ≤ 2 * (p : ℤ) - 2 * dtinv p q + dtinv p r := by
  have hu := dt_bzdega_upper hp hq hr hpq hrp hrq n
  have hl := dt_bzdega_lower hp hq hr hpq hrp hrq n
  rw [dtA_r hp (dt_not_dvd hp hr hrp), dtA_q hp (dt_not_dvd hp hq (Ne.symm hpq))] at hu hl
  obtain ⟨h1, h2, h3, h4, h5⟩ := hch
  split_ifs at hu hl <;> refine ⟨by omega, by omega, by omega⟩

open Classical in
theorem dt_lemma38_big {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hrq : r ≠ q) (hrp : r ≠ p) (k : ℕ)
    (hk : 3 * (cyclotomic (p * q * r) ℤ).coeff k + 2 * p < 0) :
    2 * (p : ℤ) < 3 * (((range p).filter (dtUm p q r k (k / r + 1))).card : ℤ) ∧
    2 * (p : ℤ) < 3 * (((range p).filter (dtLp p q r k (k / r + 1))).card : ℤ) := by
  set j := k / r + 1
  have hc := dt_coeff_eq_PS hp hq hr hpq hrp hrq k
  rw [hc] at hk
  unfold dtPS at hk
  rw [dt_sum_extend hp hq] at hk
  have hup := dt_upper_sum_ge hp hq hr hpq hrq hrp k j
  have hlo := dt_lower_sum_le hp hq hr hpq hrq hrp k j
  have h0 := dt_zz0 hp hq hr hpq hrp hrq k
  rw [dt_sum_extend hp hq (fun m => dtχ p q r k m)] at h0
  have e1 : ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * ((if (j : ℤ) ≤ (m : ℤ) then 1 else 0) * dtχ p q r k m)
      = ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * (if j ≤ m then dtχ p q r k m else 0) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases h : j ≤ m
    · rw [if_pos (by exact_mod_cast h), if_pos h]; ring
    · rw [if_neg (by exact_mod_cast h), if_neg h]; ring
  have e2 : ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * ((if (m : ℤ) < (j : ℤ) then 1 else 0) * dtχ p q r k m)
      + ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * (if j ≤ m then dtχ p q r k m else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) h0
    by_cases h : j ≤ m
    · rw [if_neg (by push_cast; omega), if_pos h]; ring
    · rw [if_pos (by push_cast; omega), if_neg h]; ring
  rw [e1] at hup
  exact ⟨by linarith, by linarith⟩

/-- The Section 3 model attached to a chain triple and an index k. -/
noncomputable def dtMk (p q r k : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hpr : p < r) (hqr : q ≠ r) (hch : dtChain p (dtinv p q) (dtinv p r))
    (h9 : 3 * dtinv p r < p) (hp7 : 7 ≤ p) (hpodd : p % 2 = 1) : DtS3 where
  p := p
  q := q
  P := dtPP p q
  Q := dtinv p q
  R := dtinv p r
  j := ((k / r + 1 : ℕ) : ℤ)
  b := dtbr p q r k
  e := fun x => (((k : ℤ) - x * q * r - q) % p).toNat
  ρ := (p : ℤ) * r
  K := (k : ℤ) - q
  c := (k : ℤ) - q
  t := (q : ℤ) * r
  hp2 := hp.two_le
  hpq := hpq
  hb := fun x => by have : NeZero q := ⟨hq.ne_zero⟩; exact dtU_lt r _
  he := fun x => by
    have h0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have := Int.emod_lt_of_pos ((k : ℤ) - x * q * r - q) h0
    have := Int.emod_nonneg ((k : ℤ) - x * q * r - q) h0.ne'
    omega
  hbez := (dt_bezout_PQ hp hq (by omega)).1
  hc1 := hch.1
  hc2 := hch.2.1
  hc3 := by have := hch.2.2.1; omega
  hc4 := hch.2.2.2.2
  h9 := h9
  hρ := by
    have h1 : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (by omega)
    have h2 : Nat.Coprime r q := (Nat.coprime_primes hr hq).2 (Ne.symm hqr)
    exact (Nat.isCoprime_iff_coprime.2 h1).mul_left (Nat.isCoprime_iff_coprime.2 h2)
  hbe := fun x => by
    set y : ℤ := (k : ℤ) - x * q * r - q
    have h0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hpr' : ((p * r : ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact dt_not_dvd hq hp (by omega) h
      · exact dt_not_dvd hq hr hqr.symm h
    have : NeZero q := ⟨hq.ne_zero⟩
    have hu := (dtU_char hq hpr' y (dtU_lt r y)).1 rfl
    have he' : (((y % p).toNat : ℕ) : ℤ) = y % p :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')
    show (q : ℤ) ∣ (p : ℤ) * r * (dtU p q r y : ℕ) - ((k : ℤ) - q - (((y % p).toNat : ℕ) : ℤ))
    rw [he']
    have h2 : (q : ℤ) ∣ (q : ℤ) * (-(x * r)) := dvd_mul_right _ _
    have := dvd_sub h2 hu
    rw [show (q : ℤ) * (-(x * r)) - (y - ((dtU p q r y * p * r : ℕ) : ℤ) - y % p)
      = (p : ℤ) * r * (dtU p q r y : ℕ) - ((k : ℤ) - q - y % p) by simp only [y]; push_cast; ring]
      at this
    exact this
  hea := fun x => by
    have h0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have he' : (((((k : ℤ) - x * q * r - q) % p).toNat : ℕ) : ℤ) = ((k : ℤ) - x * q * r - q) % p :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')
    show (p : ℤ) ∣ ((((((k : ℤ) - x * q * r - q) % p).toNat : ℕ) : ℤ)) - ((k : ℤ) - q - x * (q * r))
    rw [he']
    have := dvd_neg.2 (dt_dvd_sub_emod ((k : ℤ) - x * q * r - q) p)
    rw [show -((k : ℤ) - x * q * r - q - ((k : ℤ) - x * q * r - q) % p)
      = ((k : ℤ) - x * q * r - q) % p - ((k : ℤ) - q - x * (q * r)) by ring] at this
    exact this
  hRt := by
    have := Fact.mk hp
    have h0 : (r : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact dt_not_dvd hp hr (by omega)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    unfold dtinv
    rw [ZMod.natCast_zmod_val, mul_comm (q : ZMod p), ← mul_assoc, inv_mul_cancel₀ h0, one_mul,
      sub_self]
  ht := by
    have h1 : Nat.Coprime q p := (Nat.coprime_primes hq hp).2 (by omega)
    have h2 : Nat.Coprime r p := (Nat.coprime_primes hr hp).2 (by omega)
    exact (Nat.isCoprime_iff_coprime.2 h1).mul_left (Nat.isCoprime_iff_coprime.2 h2)
  hp7 := hp7
  hpodd := hpodd

section Link
variable {p q r k : ℕ} {hp : p.Prime} {hq : q.Prime} {hr : r.Prime} {hpq : p < q}
    {hpr : p < r} {hqr : q ≠ r} {hch : dtChain p (dtinv p q) (dtinv p r)}
    {h9 : 3 * dtinv p r < p} {hp7 : 7 ≤ p} {hpodd : p % 2 = 1}

lemma dtMk_U (v : ℕ) (hv : v < p) :
    dtUm p q r k (k / r + 1) v ↔
      (dtMk p q r k hp hq hr hpq hpr hqr hch h9 hp7 hpodd).S v ∨
      (dtMk p q r k hp hq hr hpq hpr hqr hch h9 hp7 hpodd).Pp v := by
  simp only [dtUm, dtb0, dtb1, DtS3.S, DtS3.Pp, DtS3.C11, DtS3.C21, DtS3.C12, DtS3.C22, dtMk]
  push_cast
  constructor
  · rintro (⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩)
    · by_cases hb : dtbr p q r k v < dtPP p q
      · left; left
        refine ⟨⟨by omega, by exact_mod_cast a1, a2, a3⟩, by omega, by exact_mod_cast a1, hb, ?_⟩
        by_contra hc; exact a4 ⟨hb, by linarith⟩
      · right; left
        exact ⟨⟨by omega, by exact_mod_cast a1, a2, a3⟩, by omega⟩
    · by_cases hb : dtPP p q ≤ dtbr p q r k (v - dtinv p r)
      · left; right
        refine ⟨⟨by exact_mod_cast a1, by exact_mod_cast hv, a2, a3⟩, by exact_mod_cast a1,
          by exact_mod_cast hv, hb, ?_⟩
        by_contra hc; exact a4 ⟨hb, by linarith⟩
      · right; right
        exact ⟨⟨by exact_mod_cast a1, by exact_mod_cast hv, a2, a3⟩, by omega⟩
  · rintro ((⟨⟨b1, b2, b3, b4⟩, b5⟩ | ⟨⟨b1, b2, b3, b4⟩, b5⟩) | (⟨⟨b1, b2, b3, b4⟩, b5⟩ | ⟨⟨b1, b2, b3, b4⟩, b5⟩))
    · left; refine ⟨by exact_mod_cast b2, b3, b4, ?_⟩
      rintro ⟨-, h⟩; linarith [b5.2.2.2]
    · right; refine ⟨by exact_mod_cast b1, b3, b4, ?_⟩
      rintro ⟨-, h⟩; linarith [b5.2.2.2]
    · left; refine ⟨by exact_mod_cast b2, b3, b4, ?_⟩
      rintro ⟨h, -⟩; omega
    · right; refine ⟨by exact_mod_cast b1, b3, b4, ?_⟩
      rintro ⟨h, -⟩; omega

lemma dtMk_L (v : ℕ) (hv : v < p) :
    dtLp p q r k (k / r + 1) v ↔
      (dtMk p q r k hp hq hr hpq hpr hqr hch h9 hp7 hpodd).S v ∨
      (dtMk p q r k hp hq hr hpq hpr hqr hch h9 hp7 hpodd).Pm v := by
  simp only [dtLp, dtb0, dtb1, DtS3.S, DtS3.Pm, DtS3.C11, DtS3.C21, DtS3.C12, DtS3.C22, dtMk]
  push_cast
  constructor
  · rintro (⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩)
    · by_cases hb : dtbr p q r k (v - dtinv p r) < dtPP p q
      · left; left
        refine ⟨⟨by omega, by exact_mod_cast a1, hb, ?_⟩, by omega, by exact_mod_cast a1, a2, a3⟩
        by_contra hc; exact a4 ⟨hb, by linarith⟩
      · right; left
        exact ⟨⟨by omega, by exact_mod_cast a1, a2, a3⟩, by omega⟩
    · by_cases hb : dtPP p q ≤ dtbr p q r k v
      · left; right
        refine ⟨⟨by exact_mod_cast a1, by exact_mod_cast hv, hb, ?_⟩, by exact_mod_cast a1,
          by exact_mod_cast hv, a2, a3⟩
        by_contra hc; exact a4 ⟨hb, by linarith⟩
      · right; right
        exact ⟨⟨by exact_mod_cast a1, by exact_mod_cast hv, a2, a3⟩, by omega⟩
  · rintro ((⟨b5, ⟨b1, b2, b3, b4⟩⟩ | ⟨b5, ⟨b1, b2, b3, b4⟩⟩) | (⟨⟨b1, b2, b3, b4⟩, b5⟩ | ⟨⟨b1, b2, b3, b4⟩, b5⟩))
    · left; refine ⟨by exact_mod_cast b2, b3, b4, ?_⟩
      rintro ⟨-, h⟩; linarith [b5.2.2.2]
    · right; refine ⟨by exact_mod_cast b1, b3, b4, ?_⟩
      rintro ⟨-, h⟩; linarith [b5.2.2.2]
    · left; refine ⟨by exact_mod_cast b2, b3, b4, ?_⟩
      rintro ⟨h, -⟩; omega
    · right; refine ⟨by exact_mod_cast b1, b3, b4, ?_⟩
      rintro ⟨h, -⟩; omega

end Link

lemma dt_card_transfer (p : ℕ) (A : ℕ → Prop) (B : ℤ → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ v : ℕ, v < p → (A v ↔ B v)) :
    ((range p).filter A).card = ((Finset.Ico (0 : ℤ) p).filter B).card := by
  apply Finset.card_bij (fun (v : ℕ) _ => (v : ℤ))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hv ⊢
    exact ⟨⟨by omega, by exact_mod_cast hv.1⟩, (h v hv.1).1 hv.2⟩
  · intro a _ b _ e; exact_mod_cast e
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Ico] at hb
    refine ⟨b.toNat, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    have e : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.1.1
    refine ⟨by omega, (h _ (by omega)).2 (by rw [e]; exact hb.2)⟩

open Classical in
/-- **The Gallot–Moree bound** (corrected Sister Beiter conjecture, proved on paper by
Juran–Moree–Riekert–Schmitz–Völlmecke): every coefficient of Φ_pqr has absolute value
at most 2p/3. -/
theorem dt_two_thirds {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (n : ℕ) :
    3 * |(cyclotomic (p * q * r) ℤ).coeff n| ≤ 2 * p := by
  have hpq' : p ≠ q := by omega
  have hrp : r ≠ p := by omega
  have hrq : r ≠ q := by omega
  by_cases h2 : p = 2
  · subst h2
    have hu := dt_bzdega_upper hp hq hr hpq' hrp hrq n
    have hl := dt_bzdega_lower hp hq hr hpq' hrp hrq n
    rw [dtA_r hp (dt_not_dvd hp hr hrp), dtA_q hp (dt_not_dvd hp hq (Ne.symm hpq'))] at hu hl
    have a := dtinv_range hp (dt_not_dvd hp hq (Ne.symm hpq'))
    have b := dtinv_range hp (dt_not_dvd hp hr hrp)
    have ea : dtinv 2 q = 1 := by omega
    have eb : dtinv 2 r = 1 := by omega
    rw [ea, eb] at hu hl
    norm_num at hu hl
    rcases abs_cases ((cyclotomic (2 * q * r) ℤ).coeff n) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_contra hbig
  push Not at hbig
  have hg : dtGood p q r ((cyclotomic (p * q * r) ℤ).coeff n) :=
    ⟨hq, hr, hpq, by omega, by omega, ⟨n, rfl⟩⟩
  obtain ⟨q2, r2, c2, ⟨hq2, hr2, hpq2, hpr2, hqr2, n2, hn2⟩, -, habs, hch⟩ := dt_reduction hp hp3 hg
  have hb := dt_chain_bounds hp hq2 hr2 (by omega) (by omega) (by omega) hch n2
  rw [hn2] at hb
  rw [← habs] at hbig
  have hR1 := dtinv_range hp (dt_not_dvd hp hr2 (by omega))
  have hQ1 := dtinv_range hp (dt_not_dvd hp hq2 (by omega))
  obtain ⟨x1, x2, x3, x4, x5⟩ := hch
  have hneg : c2 < 0 := by
    rcases abs_cases c2 with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h] at hbig; omega
    · omega
  rw [abs_of_neg hneg] at hbig
  have h9 : 3 * dtinv p r2 < p := by omega
  have hp7 : 7 ≤ p := by
    by_contra hlt7
    have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    have hp6 : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp
    omega
  have hpodd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
    · exact h
  have hk : 3 * (cyclotomic (p * q2 * r2) ℤ).coeff n2 + 2 * p < 0 := by rw [hn2]; omega
  obtain ⟨hU, hL⟩ := dt_lemma38_big hp hq2 hr2 (by omega) (by omega) (by omega) n2 hk
  have hch : dtChain p (dtinv p q2) (dtinv p r2) := ⟨x1, x2, x3, x4, x5⟩
  set C := dtMk p q2 r2 n2 hp hq2 hr2 hpq2 hpr2 hqr2 hch h9 hp7 hpodd with hC
  have eU := dt_card_transfer p (dtUm p q2 r2 n2 (n2 / r2 + 1)) (fun v => C.S v ∨ C.Pp v)
    (fun v hv => dtMk_U v hv)
  have eL := dt_card_transfer p (dtLp p q2 r2 n2 (n2 / r2 + 1)) (fun v => C.S v ∨ C.Pm v)
    (fun v hv => dtMk_L v hv)
  have hCp : C.p = p := rfl
  have bU : 2 * (C.p : ℤ) < 3 * C.UU.card := by
    unfold DtS3.UU DtS3.I
    rw [hCp]
    convert hU using 3
    rw [eU]
  have bL : 2 * (C.p : ℤ) < 3 * C.LL.card := by
    unfold DtS3.LL DtS3.I
    rw [hCp]
    convert hL using 3
    rw [eL]
  exact C.not_big ⟨bU, bL⟩


private lemma binary_coeff_abs_le_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (k : ℕ) : |(cyclotomic (p * q) ℤ).coeff k| ≤ 1 := by
  obtain ⟨hB, hPq, hQp⟩ := dt_bezout_PQ hp hq hpq
  have hc := (Nat.coprime_primes hp hq).2 hpq
  rw [dt_lamleung_coeff hp hq hpq hPq hQp hB k]
  have hi := dt_card_filter_le_one (k := k) hc (range (dtPP p q)) (range (dtinv p q))
    (fun i h => lt_of_lt_of_le (mem_range.mp h) hPq)
  have hj := dt_card_filter_le_one (k := k + p*q) hc (Ico (dtPP p q) q) (Ico (dtinv p q) p)
    (fun i h => (mem_Ico.mp h).2)
  rw [abs_le]
  omega

section EqualPrimes

private lemma cyclotomic_prime_pow_coeff_abs_le_one {p k : ℕ} (hp : p.Prime) (i : ℕ) :
    |(cyclotomic (p ^ (k + 1)) ℤ).coeff i| ≤ 1 := by
  rw [cyclotomic_prime_pow_eq_geom_sum hp, finsetSum_coeff]
  have hrew : ∑ x ∈ range p, (((X : ℤ[X]) ^ p ^ k) ^ x).coeff i =
      ∑ x ∈ range p, ((X : ℤ[X]) ^ (x * p ^ k)).coeff i := by
    refine sum_congr rfl fun x _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hrew]
  simp_rw [coeff_X_pow]
  by_cases h : ∃ x ∈ range p, x * p ^ k = i
  · obtain ⟨x₀, hx₀, rfl⟩ := h
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro x _ hne
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro heq
      exact hne (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) heq.symm)
    · intro h0; exact (h0 hx₀).elim
  · rw [Finset.sum_eq_zero]
    · norm_num
    · intro x hx
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro heq
      exact h ⟨x, hx, heq.symm⟩

private lemma equal_primes_bound {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (heq : p = q ∨ q = r) (i : ℕ) :
    3 * |(cyclotomic (p * q * r) ℤ).coeff i| ≤ 2 * (p : ℤ) := by
  suffices h1 : |(cyclotomic (p * q * r) ℤ).coeff i| ≤ 1 by omega
  rcases heq with rfl | rfl
  · by_cases hpr : p = r
    · subst hpr
      have hpow : p * p * p = p ^ (2 + 1) := by ring
      rw [hpow]
      exact cyclotomic_prime_pow_coeff_abs_le_one hp i
    · have hdvd : p ∣ p * r := dvd_mul_right p r
      have hmul : p * p * r = (p * r) * p := by ring
      rw [hmul, ← cyclotomic_expand_eq_cyclotomic hp hdvd ℤ, coeff_expand hp.pos]
      split_ifs
      · exact binary_coeff_abs_le_one hp hr hpr _
      · norm_num
  · by_cases hpq : p = q
    · subst hpq
      have hpow : p * p * p = p ^ (2 + 1) := by ring
      rw [hpow]
      exact cyclotomic_prime_pow_coeff_abs_le_one hp i
    · have hdvd : q ∣ p * q := dvd_mul_left q p
      rw [← cyclotomic_expand_eq_cyclotomic hq hdvd ℤ, coeff_expand hq.pos]
      split_ifs
      · exact binary_coeff_abs_le_one hp hq hpq _
      · norm_num

end EqualPrimes

end OMA.S_wp_sister_beiter_conjecture_Proof

theorem OMA.solution : type_of% @OMA.S_wp_sister_beiter_conjecture.main := by
  intro p q r hp hq hr hp3 hpq_le hqr_le i
  open OMA.S_wp_sister_beiter_conjecture_Proof in
  by_cases heq : p = q ∨ q = r
  · exact equal_primes_bound hp hq hr hp3 heq i
  · push Not at heq
    obtain ⟨hpq_ne, hqr_ne⟩ := heq
    have hpq_lt : p < q := lt_of_le_of_ne hpq_le hpq_ne
    have hqr_lt : q < r := lt_of_le_of_ne hqr_le hqr_ne
    exact dt_two_thirds hp hq hr hpq_lt hqr_lt i
