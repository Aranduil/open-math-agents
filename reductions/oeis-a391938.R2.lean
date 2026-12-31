import OMAStatements.S_oeis_a391938

/-!
# Odd and even fixed-point cases of A391938

The arithmetic derivative forces every odd fixed point to have an odd number
of prime factors, counted with multiplicity. Prime inputs other than 5,
semiprimes and nontrivial perfect powers allowed by `NoPP`, and even inputs
with three prime factors counted with multiplicity are excluded. The hypotheses address the remaining odd and even cases.
Credit: @sunidhiashtekar. The prime case was also investigated separately by
@Interne52105110 in PR #215839. An Astra review provided the cutoff for the
even three-factor case.
-/

namespace OMA.R_oeis_a391938_R2


open OMA.S_oeis_a391938

private theorem derivative_sum_on_union (a b : ℕ) :
    (∑ p ∈ a.primeFactors ∪ b.primeFactors, a.factorization p * (a / p)) = arithDeriv a := by
  symm
  unfold arithDeriv
  refine Finset.sum_subset Finset.subset_union_left ?_
  intro p _ hp
  have hz : a.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
  rw [hz, zero_mul]

private theorem arithDeriv_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    arithDeriv (a * b) = b * arithDeriv a + a * arithDeriv b := by
  classical
  calc
    arithDeriv (a * b) =
        ∑ p ∈ a.primeFactors ∪ b.primeFactors,
          (b * (a.factorization p * (a / p)) + a * (b.factorization p * (b / p))) := by
      unfold arithDeriv
      rw [Nat.primeFactors_mul ha hb]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.factorization_mul ha hb, Finsupp.add_apply, add_mul]
      congr 1
      · by_cases hp : p ∣ a
        · rw [mul_comm a b, Nat.mul_div_assoc b hp]
          ac_rfl
        · simp [Nat.factorization_eq_zero_of_not_dvd hp]
      · by_cases hp : p ∣ b
        · rw [Nat.mul_div_assoc a hp]
          ac_rfl
        · simp [Nat.factorization_eq_zero_of_not_dvd hp]
    _ = b * arithDeriv a + a * arithDeriv b := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        derivative_sum_on_union, Finset.union_comm, derivative_sum_on_union]

private theorem div_le_arithDeriv {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) :
    n / p ≤ arithDeriv n := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  unfold arithDeriv
  exact (Nat.le_mul_of_pos_left _ (hp.factorization_pos_of_dvd hn hd)).trans
    (Finset.single_le_sum (f := fun q => n.factorization q * (n / q))
      (fun _ _ => Nat.zero_le _) hmem)

private theorem arithDeriv_pos {n : ℕ} (hn : 1 < n) : 0 < arithDeriv n := by
  refine lt_of_lt_of_le (Nat.div_pos ?_ (Nat.minFac_prime (by omega)).pos)
    (div_le_arithDeriv (by omega) (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n))
  exact Nat.minFac_le (by omega)

private theorem arithDeriv_prime {p : ℕ} (hp : p.Prime) : arithDeriv p = 1 := by
  simp [arithDeriv, hp.primeFactors, hp.factorization, Nat.div_self hp.pos]

private theorem dvd_arithDeriv_of_square_dvd {r n : ℕ} (hr : r ≠ 0) (h : r ^ 2 ∣ n) :
    r ∣ arithDeriv n := by
  obtain ⟨m, rfl⟩ := h
  by_cases hm : m = 0
  · simp [hm, arithDeriv]
  refine ⟨m * (arithDeriv r + arithDeriv r) + r * arithDeriv m, ?_⟩
  rw [arithDeriv_mul (pow_ne_zero _ hr) hm, pow_two, arithDeriv_mul hr hr]
  ring

private theorem four_mul_le_arithDeriv_sq {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) :
    4 * n ≤ arithDeriv n ^ 2 := by
  let a := n.minFac
  let b := n / a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hab : a * b = n := by simpa [a, b, mul_comm] using Nat.div_mul_cancel (Nat.minFac_dvd n)
  have hb : 1 < b := by
    apply lt_of_not_ge
    intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · rw [h0, mul_zero] at hab
      omega
    · rw [h1, mul_one] at hab
      exact hnp (hab ▸ ha)
  have hder : a + b ≤ arithDeriv n := by
    rw [← hab, arithDeriv_mul ha.ne_zero (by omega), arithDeriv_prime ha]
    have hmul := Nat.le_mul_of_pos_right a (arithDeriv_pos hb)
    omega
  have hamb : 4 * (a * b) ≤ (a + b) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  rw [hab] at hamb
  exact hamb.trans (Nat.pow_le_pow_left hder _)

private theorem primorial_mul_prime_le {m n p : ℕ}
    (hmp : m < p) (hpn : p ≤ n) (hp : p.Prime) :
    p * primorial m ≤ primorial n := by
  have hm : m ≤ n := hmp.le.trans hpn
  have hmem : p ∈ (Finset.Ico (m+1) (n+1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), hp⟩
  have h := Finset.single_le_prod' (f := id)
    (fun q hq => (Finset.mem_filter.mp hq).2.pos) hmem
  rw [← Nat.add_sub_of_le hm, primorial_add, Nat.add_sub_of_le hm]
  simpa [mul_comm] using Nat.mul_le_mul_left (primorial m) h

private theorem primorial_square_bound {n : ℕ} (hn : 11 ≤ n) :
    2 * (n + 1) ^ 2 < primorial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 22
    · interval_cases n <;> decide
    · let m := n / 2
      have hm : 11 ≤ m := by omega
      obtain ⟨p, hp, hmp, hpm⟩ := Nat.bertrand m (by omega)
      have hpn : p ≤ n := by omega
      have hproduct := primorial_mul_prime_le hmp hpn hp
      have hprev := ih m (by omega) hm
      have hsmallSq : (n + 1) ^ 2 ≤ (2 * (m + 1)) ^ 2 := by
        exact Nat.pow_le_pow_left (by omega) _
      have hscaled : 2 * (2 * (m + 1)) ^ 2 ≤ p * (2 * (m + 1) ^ 2) := by
        rw [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide]
        calc
          2 * (4 * (m + 1) ^ 2) = 4 * (2 * (m + 1) ^ 2) := by ac_rfl
          _ ≤ p * (2 * (m + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
      exact ((Nat.mul_le_mul_left _ hsmallSq).trans hscaled).trans_lt
        ((Nat.mul_lt_mul_of_pos_left hprev hp.pos).trans_le hproduct)

private theorem primorial_fourth_bound {n : ℕ} (hn : 18 ≤ n) :
    (n + 1) ^ 4 < primorial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 36
    · interval_cases n <;> decide +kernel
    · let m := n / 2
      have hm : 18 ≤ m := by omega
      obtain ⟨p, hp, hmp, hpm⟩ := Nat.bertrand m (by omega)
      have hproduct := primorial_mul_prime_le (n := n) hmp (by omega) hp
      have hprev := ih m (by omega) hm
      have hsmallPow : (n + 1) ^ 4 ≤ (2 * (m + 1)) ^ 4 :=
        Nat.pow_le_pow_left (by omega) _
      rw [mul_pow, show (2 : ℕ)^4 = 16 by decide] at hsmallPow
      exact (hsmallPow.trans (Nat.mul_le_mul_right _ (by omega))).trans_lt
        ((Nat.mul_lt_mul_of_pos_left hprev hp.pos).trans_le hproduct)

private theorem primorial_mod_four {n : ℕ} (hn : 2 ≤ n) : primorial n ≡ 2 [MOD 4] := by
  let s := (Finset.Ico 3 (n+1)).filter Nat.Prime
  have hprod : primorial n = 2 * ∏ p ∈ s, p := by
    simpa [s, show 2 + (n-2) = n by omega] using primorial_add 2 (n-2)
  have hodd : (∏ p ∈ s, p) ≡ 1 [MOD 2] := by
    apply Nat.ModEq.prod_one
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hp3 := (Finset.mem_Ico.mp hmem.1).1
    exact Nat.odd_iff.mp (hmem.2.odd_of_ne_two (by omega))
  rw [hprod]
  change (2 * _) % 4 = 2
  change (_ % 2) = 1 at hodd
  omega

private theorem odd_factor_count_of_odd_fixed {k : ℕ} (hk : Odd k) (h : A373842 k = k) :
    Odd (∑ p ∈ k.primeFactors, k.factorization p) := by
  have hcongr : primorialLog k ≡ 2 * (∑ p ∈ k.primeFactors, k.factorization p) [MOD 4] := by
    unfold primorialLog
    rw [Finset.mul_sum]
    refine Nat.ModEq.sum fun p hp => ?_
    have ⟨hpPrime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have hnot : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr hpd)
    have hprime := hpPrime.two_le
    simpa [mul_comm] using
      (Nat.ModEq.refl (k.factorization p)).mul (primorial_mod_four (n := p - 1) (by omega))
  by_contra hbad
  have hmod := Nat.not_odd_iff.mp hbad
  change (primorialLog k) % 4 = _ at hcongr
  have h4 : 4 ∣ primorialLog k := Nat.dvd_of_mod_eq_zero (by omega)
  have h2 := dvd_arithDeriv_of_square_dvd (r := 2) (by decide) h4
  change 2 ∣ A373842 k at h2
  rw [h] at h2
  exact (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr h2)

private theorem prime_not_fixed_except_five {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) :
    A373842 p ≠ p := by
  by_cases hsmall : p < 13
  · have h : ∀ q : Fin 13, (q : ℕ).Prime → (q : ℕ) ≠ 5 → A373842 q ≠ q := by decide +kernel
    exact h ⟨p, hsmall⟩ hp h5
  have hlarge := primorial_square_bound (n := p - 1) (by omega)
  have hpeq : p - 1 + 1 = p := by have := hp.pos; omega
  rw [hpeq] at hlarge
  have hdiv : 2 ∣ primorial (p - 1) := Nat.prime_two.dvd_primorial_iff.mpr (by omega)
  have h := div_le_arithDeriv (primorial_ne_zero _) Nat.prime_two hdiv
  intro heq
  unfold A373842 primorialLog at heq
  rw [hp.primeFactors, Finset.sum_singleton, hp.factorization, Finsupp.single_eq_same, one_mul] at heq
  rw [heq] at h
  have hsq : p ≤ p ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right p hp.pos
  omega

private theorem primorialLog_sum_on_union (a b : ℕ) :
    (∑ p ∈ a.primeFactors ∪ b.primeFactors, a.factorization p * primorial (p - 1)) =
      primorialLog a := by
  symm
  unfold primorialLog
  refine Finset.sum_subset Finset.subset_union_left ?_
  intro p _ hp
  have hz : a.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
  rw [hz, zero_mul]

private theorem primorialLog_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primorialLog (a * b) = primorialLog a + primorialLog b := by
  calc
    primorialLog (a * b) =
        ∑ p ∈ a.primeFactors ∪ b.primeFactors,
          (a.factorization p * primorial (p - 1) + b.factorization p * primorial (p - 1)) := by
      unfold primorialLog
      simp only [Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb, Finsupp.add_apply, add_mul]
    _ = primorialLog a + primorialLog b := by
      rw [Finset.sum_add_distrib, primorialLog_sum_on_union, Finset.union_comm,
        primorialLog_sum_on_union]

private theorem primorialLog_prime {p : ℕ} (hp : p.Prime) : primorialLog p = primorial (p - 1) := by
  simp [primorialLog, hp.primeFactors, hp.factorization]

private theorem primorialLog_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    primorialLog (p * q) = primorial (p - 1) + primorial (q - 1) := by
  rw [primorialLog_mul hp.ne_zero hq.ne_zero, primorialLog_prime hp, primorialLog_prime hq]

private theorem perfect_power_not_fixed {b e : ℕ} (hb : 1 < b) (he : 1 < e)
    (hn : NoPP (b ^ e)) : A373842 (b ^ e) ≠ b ^ e := by
  let r := e.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hre : r ∣ e := Nat.minFac_dvd e
  have hrle : r ≤ e := Nat.le_of_dvd (by omega) hre
  have hb0 : b ≠ 0 := by omega
  have hbe0 : b ^ e ≠ 0 := pow_ne_zero _ hb0
  have hfac (p : ℕ) : (b ^ e).factorization p = e * b.factorization p := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hep {p : ℕ} (hp : p.Prime) (hd : p ∣ b) : e < p := by
    have hsmall : (b ^ e).factorization p < p := lt_of_not_ge fun hge =>
      hn p hp ((hp.pow_dvd_iff_le_factorization hbe0).mpr hge)
    rw [hfac p] at hsmall
    exact (Nat.le_mul_of_pos_right e (hp.factorization_pos_of_dvd hb0 hd)).trans_lt hsmall
  have hsquare : r ^ 2 ∣ primorialLog (b ^ e) := by
    unfold primorialLog
    apply Finset.dvd_sum
    intro p hp
    have ⟨hpPrime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpr := hrle.trans_lt (hep hpPrime (hpPrime.dvd_of_dvd_pow hpd))
    rw [pow_two, hfac p]
    exact mul_dvd_mul (dvd_mul_of_dvd_left hre _) (hr.dvd_primorial_iff.mpr (by omega))
  intro heq
  have hd := dvd_arithDeriv_of_square_dvd hr.ne_zero hsquare
  change r ∣ A373842 (b ^ e) at hd
  rw [heq] at hd
  exact (hep hr (hr.dvd_of_dvd_pow hd)).not_ge hrle

private theorem small_semiprimes : ∀ p q : Fin 13,
    (p : ℕ).Prime → (q : ℕ).Prime → (p : ℕ) * q ≠ 4 →
    A373842 ((p : ℕ) * q) ≠ (p : ℕ) * q := by decide +kernel

private theorem semiprime_ordered {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (h4 : p * q ≠ 4) : A373842 (p * q) ≠ p * q := by
  by_cases hqSmall : q < 13
  · exact small_semiprimes ⟨p, hpq.trans_lt hqSmall⟩ ⟨q, hqSmall⟩ hp hq h4
  let m := primorial (p - 1) + primorial (q - 1)
  have hlarge := primorial_square_bound (n := q - 1) (by omega)
  rw [show q - 1 + 1 = q from by have := hq.pos; omega] at hlarge
  have hm : 2 * q ^ 2 < m := hlarge.trans_le (by dsimp [m]; omega)
  unfold A373842
  rw [primorialLog_prime_mul hp hq]
  change arithDeriv m ≠ p * q
  intro heq
  by_cases hp2 : p = 2
  · have hmgt : 1 < m := by nlinarith [hq.two_le]
    have hmp : ¬m.Prime := by
      intro hmp
      rw [arithDeriv_prime hmp, hp2] at heq
      omega
    have hd := four_mul_le_arithDeriv_sq hmgt hmp
    rw [heq, hp2, mul_pow, show (2 : ℕ)^2 = 4 by decide] at hd
    omega
  · have hmEven : 2 ∣ m := Nat.dvd_add
      (Nat.prime_two.dvd_primorial_iff.mpr (by have := hp.two_le; omega))
      (Nat.prime_two.dvd_primorial_iff.mpr (by omega))
    have hd := div_le_arithDeriv (n := m) (by omega) Nat.prime_two hmEven
    have hmd := Nat.div_mul_cancel hmEven
    have hpqSq : p * q ≤ q ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right q hpq
    omega

/-- A positive input with two prime factors, counted with multiplicity, cannot be a fixed
point of the derivative of the primorial logarithm under the original `NoPP` condition. -/
private theorem semiprime_not_fixed {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : NoPP (p * q)) : A373842 (p * q) ≠ p * q := by
  have h4 : p * q ≠ 4 := by
    intro h
    exact hn 2 Nat.prime_two (h ▸ (dvd_rfl : 2^2 ∣ 4))
  rcases le_total p q with hpq | hqp
  · exact semiprime_ordered hp hq hpq h4
  · simpa [mul_comm q p] using semiprime_ordered hq hp hqp (by simpa [mul_comm q p])

private theorem log_even_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    primorialLog (2 * (p * q)) = 1 + (primorial (p-1) + primorial (q-1)) := by
  rw [primorialLog_mul (by decide : (2 : ℕ) ≠ 0) (Nat.mul_ne_zero hp.ne_zero hq.ne_zero),
    primorialLog_prime_mul hp hq, primorialLog_prime Nat.prime_two, show primorial (2-1) = 1 by decide]

private theorem small_even_three_factors : ∀ p q : Fin 19,
    (p : ℕ).Prime → (q : ℕ).Prime → 2 < (p : ℕ) → 2 < (q : ℕ) →
    A373842 (2 * ((p : ℕ) * q)) ≠ 2 * ((p : ℕ) * q) := by
  have cases : ∀ p : Fin 19, (p : ℕ).Prime → 2 < (p : ℕ) →
      (p : ℕ) = 3 ∨ (p : ℕ) = 5 ∨ (p : ℕ) = 7 ∨ (p : ℕ) = 11 ∨ (p : ℕ) = 13 ∨ (p : ℕ) = 17 :=
    by decide
  intro p q hp hq hp2 hq2
  unfold A373842
  rw [log_even_prime_mul hp hq]
  have h1117 : arithDeriv (1 + (primorial (11-1) + primorial (17-1))) ≠ 2 * (11*17) := by
    change arithDeriv 30241 ≠ 374
    rw [arithDeriv_prime (by norm_num : Nat.Prime 30241)]
    decide
  have h1313 : arithDeriv (1 + (primorial (13-1) + primorial (13-1))) ≠ 2 * (13*13) := by
    change arithDeriv 4621 ≠ 338
    rw [arithDeriv_prime (by norm_num : Nat.Prime 4621)]
    decide
  have h1317 : arithDeriv (1 + (primorial (13-1) + primorial (17-1))) ≠ 2 * (13*17) := by
    change arithDeriv 32341 ≠ 442
    rw [arithDeriv_prime (by norm_num : Nat.Prime 32341)]
    decide
  have h1717 : arithDeriv (1 + (primorial (17-1) + primorial (17-1))) ≠ 2 * (17*17) := by
    change arithDeriv (17 * 3533) ≠ 578
    rw [arithDeriv_mul (by decide) (by decide), arithDeriv_prime (by norm_num : Nat.Prime 17),
      arithDeriv_prime (by norm_num : Nat.Prime 3533)]
    decide
  rcases cases p hp hp2 with hp' | hp' | hp' | hp' | hp' | hp' <;>
    rcases cases q hq hq2 with hq' | hq' | hq' | hq' | hq' | hq' <;>
    simp only [hp', hq'] <;>
    first | exact h1117 | exact h1313 | exact h1317 | exact h1717 | decide +kernel

private theorem even_three_factors_ordered {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p ≤ q) : A373842 (2 * (p * q)) ≠ 2 * (p * q) := by
  by_cases hSmall : q < 19
  · exact small_even_three_factors ⟨p, hpq.trans_lt hSmall⟩ ⟨q, hSmall⟩ hp hq hp2
      (hp2.trans_le hpq)
  let m := 1 + (primorial (p - 1) + primorial (q - 1))
  have hlarge := primorial_fourth_bound (n := q - 1) (by omega)
  rw [show q - 1 + 1 = q by omega] at hlarge
  have hm : q ^ 4 < m := hlarge.trans_le (by dsimp [m]; omega)
  unfold A373842
  rw [log_even_prime_mul hp hq]
  change arithDeriv m ≠ 2 * (p * q)
  intro heq
  have hmgt : 1 < m := by have hpos : 0 < q^4 := pow_pos hq.pos _; omega
  have hmp : ¬m.Prime := by
    intro hmp
    rw [arithDeriv_prime hmp] at heq
    omega
  have hd := four_mul_le_arithDeriv_sq hmgt hmp
  rw [heq, mul_pow, show (2 : ℕ)^2 = 4 by decide] at hd
  have hpqSq : (p * q) ^ 2 ≤ q ^ 4 := by
    rw [show q ^ 4 = (q * q) ^ 2 by ring]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right q hpq) _
  omega

/-- The even `NoPP` case with exactly three prime factors is impossible. -/
private theorem even_three_factors_not_fixed {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) : A373842 (2 * (p * q)) ≠ 2 * (p * q) := by
  rcases le_total p q with hpq | hqp
  · exact even_three_factors_ordered hp hq hp2 hpq
  · simpa [mul_comm q p] using even_three_factors_ordered hq hp hq2 hqp


/-- The remaining odd case has odd prime-factor multiplicity and excludes prime
inputs and perfect powers. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 < k → k ≠ 5 → NoPP k → Odd k →
    Odd (∑ p ∈ k.primeFactors, k.factorization p) → ¬ k.Prime →
    (¬ ∃ b e : ℕ, 1 < b ∧ 1 < e ∧ b ^ e = k) → A373842 k ≠ k

/-- The remaining even case excludes inputs with fewer than four prime factors,
counted with multiplicity. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 < k → NoPP k → Even k → ¬ k.Prime →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q = k) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ 2 * (p * q) = k) →
    A373842 k ≠ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391938.main := by
  intro hOdd hEven k hk h5
  constructor
  · rintro ⟨hn, hle⟩
    refine ⟨hn, lt_of_le_of_ne hle ?_⟩
    intro hEq
    have h := hEq.symm
    have hgt : 1 < k := by
      by_contra! hleOne
      have h1 : k = 1 := by omega
      have hnot : A373842 1 ≠ 1 := by decide +kernel
      exact hnot (h1 ▸ h)
    have hnp : ¬ k.Prime := fun hp => prime_not_fixed_except_five hp h5 h
    by_cases ho : Odd k
    · have hpow : ¬ ∃ b e : ℕ, 1 < b ∧ 1 < e ∧ b ^ e = k := by
        rintro ⟨b, e, hb, he, rfl⟩
        exact perfect_power_not_fixed hb he hn h
      exact hOdd k hgt h5 hn ho (odd_factor_count_of_odd_fixed ho h) hnp hpow h
    · have hsemi : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q = k := by
        rintro ⟨p, q, hp, hq, rfl⟩
        exact semiprime_not_fixed hp hq hn h
      have hthree : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ 2 * (p * q) = k := by
        rintro ⟨p, q, hp, hq, hp2, hq2, rfl⟩
        exact even_three_factors_not_fixed hp hq hp2 hq2 h
      exact hEven k hgt hn (Nat.not_odd_iff_even.mp ho) hnp hsemi hthree h
  · rintro ⟨hn, hlt⟩
    exact ⟨hn, hlt.le⟩

end OMA.R_oeis_a391938_R2
