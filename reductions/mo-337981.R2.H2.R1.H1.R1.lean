import OMAReductions.R_mo_337981_R2_H2_R1

/-
For a common factor a, the normalized divisor variance of a coprime
product is a linear combination of two moments of the other factor.
The normalized second moments of the two prime powers differ, since
equality would force the larger exponent power to divide the smaller
divisor count. A collision therefore determines the rational ratio R of
the squared mean to the second moment of the divisors of a.

Pairing each divisor with its complement converts this ratio into an
identity on reciprocal moments. Two estimates bound both the number
of divisors and their size. The remaining arithmetic test is finite for
each pair of prime powers and only needs oppositely ordered parameters.
-/

namespace OMA.R_mo_337981_R2_H2_R1_H1_R1

open ArithmeticFunction OMA.S_mo_337981 OMA.R_mo_337981_R2 Finset

private theorem prime_count {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 0 (p ^ e) = e + 1 := by
  rw [sigma_apply_prime_pow hp]
  simp

private theorem square_sum_coprime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Nat.Coprime (p ^ e) (sigma 2 (p ^ e)) := by
  apply Nat.Coprime.pow_left
  rw [hp.coprime_iff_not_dvd, sigma_apply_prime_pow hp, sum_range_succ']
  have h : p ∣ ∑ j ∈ range e, p ^ ((j + 1) * 2) :=
    Finset.dvd_sum (fun i _ => dvd_pow_self _ (by omega))
  simp [Nat.dvd_add_right h, hp.ne_one]

private theorem second_moments_distinct {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hef : e < f) :
    (sigma 2 (p ^ e) : ℚ) / sigma 0 (p ^ e) / (p ^ e : ℕ) ≠
    (sigma 2 (q ^ f) : ℚ) / sigma 0 (q ^ f) / (q ^ f : ℕ) := by
  rw [prime_count hp, prime_count hq, div_div, div_div]
  have hp0 := hp.pos
  have hq0 := hq.pos
  intro heq
  have hc : sigma 2 (p ^ e) * ((f + 1) * q ^ f) =
      sigma 2 (q ^ f) * ((e + 1) * p ^ e) := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp heq
  have hdiv : q ^ f ∣ sigma 2 (q ^ f) * ((e + 1) * p ^ e) := by
    rw [← hc]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have ht := (square_sum_coprime hq f).dvd_of_dvd_mul_left hdiv
  have hcop := (((Nat.coprime_primes hq hp).mpr hpq.symm).pow_left f).pow_right e
  have hle := Nat.le_of_dvd (Nat.succ_pos e) (hcop.dvd_of_dvd_mul_right ht)
  have hbig : f < q ^ f := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hq.two_le f)
  omega

private theorem reciprocal_moment {a : ℕ} (j : ℕ) :
    (sigma j a : ℚ) = (a : ℚ)^j * ∑ d ∈ a.divisors, ((d : ℚ)⁻¹)^j := by
  rw [sigma_apply, ← Nat.sum_div_divisors a (fun x => x ^ j), Nat.cast_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro d hd
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_pow, Nat.cast_div (Nat.mem_divisors.mp hd).1 hd0, div_eq_mul_inv, mul_pow]

private theorem normalized_product {a x : ℕ} (ha : 0 < a) (hx : 0 < x)
    (hc : a.Coprime x) :
    divisorVariance (a*x) / (a*x : ℕ) =
      (((sigma 2 a : ℚ) / sigma 0 a) * ((sigma 2 x : ℚ) / sigma 0 x / x) -
      ((sigma 1 a : ℚ) / sigma 0 a)^2 * (((sigma 1 x : ℚ) / sigma 0 x)^2 / x)) / a := by
  rw [variance_formula _ (Nat.mul_pos ha hx), moment_mul 2 hc, moment_mul 1 hc, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem collision_parameter {a x y : ℕ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (hc : a.Coprime x) (hd : a.Coprime y)
    (hne : (sigma 2 x : ℚ) / sigma 0 x / x ≠ (sigma 2 y : ℚ) / sigma 0 y / y)
    (heq : ((a*x : ℕ) : ℚ) / divisorVariance (a*x) =
      ((a*y : ℕ) : ℚ) / divisorVariance (a*y)) :
    ((sigma 2 x : ℚ) / sigma 0 x / x - (sigma 2 y : ℚ) / sigma 0 y / y) /
      (((sigma 1 x : ℚ) / sigma 0 x)^2 / x - ((sigma 1 y : ℚ) / sigma 0 y)^2 / y) =
      ((sigma 1 a : ℚ) / sigma 0 a)^2 / ((sigma 2 a : ℚ) / sigma 0 a) := by
  have eq := congrArg (fun r : ℚ => r⁻¹) heq
  simp only [inv_div, normalized_product ha hx hc, normalized_product ha hy hd] at eq
  have hlinear := (div_left_inj' (by exact_mod_cast ha.ne' : (a : ℚ) ≠ 0)).mp eq
  have hs := moment_pos 2 a ha
  have hcross :
      ((sigma 2 x : ℚ) / sigma 0 x / x - (sigma 2 y : ℚ) / sigma 0 y / y) *
        ((sigma 2 a : ℚ) / sigma 0 a) =
      ((sigma 1 a : ℚ) / sigma 0 a)^2 *
        (((sigma 1 x : ℚ) / sigma 0 x)^2 / x - ((sigma 1 y : ℚ) / sigma 0 y)^2 / y) := by
    linarith only [hlinear]
  refine (div_eq_div_iff ?_ hs.ne').mpr hcross
  intro hzero
  rw [hzero, mul_zero] at hcross
  exact mul_ne_zero (sub_ne_zero.mpr hne) hs.ne' hcross

private theorem parameter_data {a : ℕ} (ha : 1 < a) {R : ℚ}
    (he : R = ((sigma 1 a : ℚ) / sigma 0 a)^2 / ((sigma 2 a : ℚ) / sigma 0 a)) :
    0 < R ∧ R < 1 ∧
    (R * a.divisors.card) * sigma 2 a = (sigma 1 a : ℚ)^2 ∧
    (R * a.divisors.card) * (∑ d ∈ a.divisors, ((d : ℚ)⁻¹)^2) =
      (∑ d ∈ a.divisors, (d : ℚ)⁻¹)^2 := by
  have ha0 : 0 < a := by omega
  have hs := moment_pos 2 a ha0
  have hr : 0 < R := he.symm ▸ div_pos (sq_pos_of_pos (moment_pos 1 a ha0)) hs
  have hlt : R < 1 := by
    rw [he,div_lt_one hs]
    exact sub_pos.mp ((variance_formula a ha0) ▸ variance_pos ha)
  have hcross : (R * a.divisors.card) * sigma 2 a = (sigma 1 a : ℚ)^2 := by
    have h0 : 0 < (sigma 0 a : ℚ) := by exact_mod_cast sigma_pos 0 a ha0.ne'
    have h2 : 0 < (sigma 2 a : ℚ) := by exact_mod_cast sigma_pos 2 a ha0.ne'
    rw [he, ← sigma_zero_apply]
    field_simp
  refine ⟨hr,hlt,hcross,?_⟩
  rw [reciprocal_moment 2,reciprocal_moment 1] at hcross
  simp only [pow_one] at hcross
  apply mul_left_cancel₀ (show (a : ℚ)^2 ≠ 0 by positivity)
  rw [mul_left_comm,← mul_pow]
  exact hcross

private theorem divisor_data {a : ℕ} (ha : 1 < a) {R : ℚ} (hr : 0 < R)
    (hrec : (R * a.divisors.card) * (∑ d ∈ a.divisors, ((d : ℚ)⁻¹)^2) =
      (∑ d ∈ a.divisors, (d : ℚ)⁻¹)^2) :
    2 ≤ a.divisors.card ∧
    4 * (a.divisors.card : ℚ) ≤ (⌈4 / R⌉₊ : ℚ) * (∑ d ∈ a.divisors, (d : ℚ)⁻¹)^2 := by
  have h1 := Nat.one_mem_divisors.mpr (show a ≠ 0 by omega)
  have h2 := Nat.mem_divisors_self a (by omega)
  have hv : (1 : ℚ) ≤ ∑ d ∈ a.divisors, ((d : ℚ)⁻¹)^2 := by
    simpa only [Nat.cast_one, inv_one, one_pow] using
      Finset.single_le_sum (f := fun d : ℕ => ((d : ℚ)⁻¹)^2) (fun _ _ => sq_nonneg _) h1
  have hK : (4 : ℚ) ≤ (⌈4 / R⌉₊ : ℚ) * R := (div_le_iff₀ hr).mp (Nat.le_ceil (4 / R))
  refine ⟨Finset.one_lt_card.mpr ⟨1,h1,a,h2,ha.ne⟩,?_⟩
  rw [← hrec,← mul_assoc,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)).trans
    (le_mul_of_one_le_right (by positivity) hv)

private theorem separated_products {a x y : ℕ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (hc : a.Coprime x) (hd : a.Coprime y)
    (hlt : (sigma 2 x : ℚ) / sigma 0 x / x < divisorVariance y / y) :
    ((a*x : ℕ) : ℚ) / divisorVariance (a*x) ≠
      ((a*y : ℕ) : ℚ) / divisorVariance (a*y) := by
  intro heq
  have eq := congrArg (fun r : ℚ => r⁻¹) heq
  simp only [inv_div, normalized_product ha hx hc, normalized_product ha hy hd] at eq
  have hlinear := (div_left_inj' (by exact_mod_cast ha.ne' : (a : ℚ) ≠ 0)).mp eq
  have hV := variance_nonneg a
  rw [variance_formula a ha] at hV
  rw [variance_formula y hy,sub_div] at hlt
  have h1 := mul_lt_mul_of_pos_left hlt (moment_pos 2 a ha)
  have h2 := mul_nonneg hV (show 0 ≤ ((sigma 1 y : ℚ) / sigma 0 y)^2 / y by positivity)
  have h3 : 0 ≤ ((sigma 1 a : ℚ) / sigma 0 a)^2 * (((sigma 1 x : ℚ) / sigma 0 x)^2 / x) := by
    positivity
  linarith only [hlinear,h1,h2,h3]

/- The first estimate uses a cutoff in the reciprocal sum. -/
def H1 : Prop := ∀ (D : Finset ℕ) (K : ℕ), (∀ d ∈ D, 0 < d) → 0 < K →
    4 * (D.card : ℚ) ≤ K * (∑ d ∈ D, (d : ℚ)⁻¹)^2 → D.card ≤ K^3

/- For a fixed ratio of reciprocal moments, each next denominator is
bounded in terms of the preceding ones. -/
def H2 : Prop := ∀ (D : Finset ℕ) (Q : ℚ), (∀ d ∈ D, 0 < d) → 1 ∈ D →
    Q * (∑ d ∈ D, ((d : ℚ)⁻¹)^2) = (∑ d ∈ D, (d : ℚ)⁻¹)^2 →
    ∀ a ∈ D, a ≤ (2 * Q.den * D.card^2)^(3^D.card)

/- With bases and exponents in the same order, even the smaller second
moment falls below the larger variance after normalization. -/
def H3 : Prop := ∀ p q e f : ℕ, p.Prime → q.Prime → p < q → 0 < e → e < f →
    (sigma 2 (p^e) : ℚ) / sigma 0 (p^e) / (p^e : ℕ) <
      divisorVariance (q^f) / (q^f : ℕ)

/- The search over the shared factor is now finite for each choice of the
two prime powers. The tests involve only moments of the individual factors. -/
def H4 : Prop :=
    let M (x : ℕ) := (sigma 2 x : ℚ) / sigma 0 x / x
    let B (x : ℕ) := ((sigma 1 x : ℚ) / sigma 0 x)^2 / x
    ∀ p q e f : ℕ, p.Prime → q.Prime → q < p → 0 < e → e < f →
      let R := (M (p^e) - M (q^f)) / (B (p^e) - B (q^f))
      0 < R → R < 1 →
      ∀ t : ℕ, 2 ≤ t → t ≤ ⌈4 / R⌉₊ ^ 3 →
      ∀ a : ℕ, 1 < a → a ≤ (2 * (R * t).den * t^2)^(3^t) →
        a.Coprime p → a.Coprime q → a.divisors.card = t →
        (R * t) * sigma 2 a ≠ (sigma 1 a : ℚ)^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_337981_R2_H2_R1.H1 := by
  intro count height aligned exclude
  have ordered (a p q e f : ℕ) (ha : 1 < a) (he : 0 < e) (hef : e < f)
      (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hc : a.Coprime p) (hd : a.Coprime q) :
      ((a*p^e : ℕ) : ℚ)/divisorVariance (a*p^e) ≠
        ((a*q^f : ℕ) : ℚ)/divisorVariance (a*q^f) := by
    intro heq
    have ha0 : 0 < a := by omega
    have hqp : q < p := by
      rcases lt_or_gt_of_ne hpq with h | h
      · exact False.elim (separated_products ha0 (pow_pos hp.pos e) (pow_pos hq.pos f)
          (hc.pow_right e) (hd.pow_right f) (aligned p q e f hp hq h he hef) heq)
      · exact h
    have hpar := collision_parameter ha0 (pow_pos hp.pos e) (pow_pos hq.pos f)
      (hc.pow_right e) (hd.pow_right f) (second_moments_distinct hp hq hpq hef) heq
    obtain ⟨hr,hlt,hcross,hrec⟩ := parameter_data ha hpar
    obtain ⟨ht,hcut⟩ := divisor_data ha hr hrec
    have hD : ∀ d ∈ a.divisors, 0 < d := fun _ h => Nat.pos_of_mem_divisors h
    have ht' := count a.divisors _ hD (Nat.ceil_pos.mpr (div_pos (by norm_num) hr)) hcut
    have ha' := height a.divisors _ hD (Nat.one_mem_divisors.mpr ha0.ne') hrec a
      (Nat.mem_divisors_self a ha0.ne')
    exact exclude p q e f hp hq hqp he hef hr hlt _ ht ht' a ha ha' hc hd rfl hcross
  intro a p q e f ha he hf hef hp hq hpq hc hd
  rcases lt_or_gt_of_ne hef with h | h
  · exact ordered a p q e f ha he h hp hq hpq hc hd
  · exact (ordered a q p f e ha hf h hq hp hpq.symm hd hc).symm

end OMA.R_mo_337981_R2_H2_R1_H1_R1
