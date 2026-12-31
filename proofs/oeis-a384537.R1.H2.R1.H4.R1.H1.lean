import OMAReductions.R_oeis_a384537_R1_H2_R1_H4_R1

open OMA.S_oeis_a384537

private lemma pf_three {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (p ^ a * q ^ b * r ^ c).primeFactors = {p, q, r} := by
  have hp0 : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hq0 : q ^ b ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hr0 : r ^ c ≠ 0 := pow_ne_zero _ hr.ne_zero
  rw [Nat.primeFactors_mul (mul_ne_zero hp0 hq0) hr0,
    Nat.primeFactors_mul hp0 hq0,
    Nat.primeFactors_pow p ha.ne', Nat.primeFactors_pow q hb.ne', Nat.primeFactors_pow r hc.ne',
    hp.primeFactors, hq.primeFactors, hr.primeFactors]
  ext x
  simp [or_assoc]

private lemma fac_three_p {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) :
    (p ^ a * q ^ b * r ^ c).factorization p = a := by
  have hp0 : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hq0 : q ^ b ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hr0 : r ^ c ≠ 0 := pow_ne_zero _ hr.ne_zero
  rw [Nat.factorization_mul (mul_ne_zero hp0 hq0) hr0,
    Nat.factorization_mul hp0 hq0]
  simp [hp.factorization_pow, hq.factorization_pow, hr.factorization_pow, hpq, hpr]

private lemma fac_three_q {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hqp : q ≠ p) (hqr : q ≠ r) :
    (p ^ a * q ^ b * r ^ c).factorization q = b := by
  have hp0 : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hq0 : q ^ b ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hr0 : r ^ c ≠ 0 := pow_ne_zero _ hr.ne_zero
  rw [Nat.factorization_mul (mul_ne_zero hp0 hq0) hr0,
    Nat.factorization_mul hp0 hq0]
  simp [hp.factorization_pow, hq.factorization_pow, hr.factorization_pow, hqp, hqr]

private lemma fac_three_r {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hrp : r ≠ p) (hrq : r ≠ q) :
    (p ^ a * q ^ b * r ^ c).factorization r = c := by
  have hp0 : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hq0 : q ^ b ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hr0 : r ^ c ≠ 0 := pow_ne_zero _ hr.ne_zero
  rw [Nat.factorization_mul (mul_ne_zero hp0 hq0) hr0,
    Nat.factorization_mul hp0 hq0]
  simp [hp.factorization_pow, hq.factorization_pow, hr.factorization_pow, hrp, hrq]

private lemma sort_triple {p q r : ℕ} (hpq : p < q) (hqr : q < r) :
    ({p, q, r} : Finset ℕ).sort (· ≤ ·) = [p, q, r] := by
  have h1 : ∀ b ∈ ({q, r} : Finset ℕ), p ≤ b := by
    intro b hb; simp at hb; omega
  have h2 : p ∉ ({q, r} : Finset ℕ) := by simp; omega
  have h3 : ∀ b ∈ ({r} : Finset ℕ), q ≤ b := by
    intro b hb; simp at hb; omega
  have h4 : q ∉ ({r} : Finset ℕ) := by simp; omega
  rw [Finset.sort_insert (· ≤ ·) h1 h2, Finset.sort_insert (· ≤ ·) h3 h4, Finset.sort_singleton]

private lemma factorTokens_150 : factorTokens 150 = [2, 3, 5, 2] := by
  have h150 : (150 : ℕ) = 2 ^ 1 * 3 ^ 1 * 5 ^ 2 := by norm_num
  have hpf : (150 : ℕ).primeFactors = {2, 3, 5} := by
    rw [h150]
    exact pf_three Nat.prime_two Nat.prime_three Nat.prime_five (by omega) (by omega) (by omega)
  have hsort : (150 : ℕ).primeFactors.sort (· ≤ ·) = [2, 3, 5] := by
    rw [hpf]; exact sort_triple (by omega) (by omega)
  have hf2 : (150 : ℕ).factorization 2 = 1 := by
    rw [h150]; exact fac_three_p Nat.prime_two Nat.prime_three Nat.prime_five (by omega) (by omega)
  have hf3 : (150 : ℕ).factorization 3 = 1 := by
    rw [h150]; exact fac_three_q Nat.prime_two Nat.prime_three Nat.prime_five (by omega) (by omega)
  have hf5 : (150 : ℕ).factorization 5 = 2 := by
    rw [h150]; exact fac_three_r Nat.prime_two Nat.prime_three Nat.prime_five (by omega) (by omega)
  simp [factorTokens, hsort, hf2, hf3, hf5]

private lemma factorTokens_294 : factorTokens 294 = [2, 3, 7, 2] := by
  have h294 : (294 : ℕ) = 2 ^ 1 * 3 ^ 1 * 7 ^ 2 := by norm_num
  have h7 : Nat.Prime 7 := by decide
  have hpf : (294 : ℕ).primeFactors = {2, 3, 7} := by
    rw [h294]
    exact pf_three Nat.prime_two Nat.prime_three h7 (by omega) (by omega) (by omega)
  have hsort : (294 : ℕ).primeFactors.sort (· ≤ ·) = [2, 3, 7] := by
    rw [hpf]; exact sort_triple (by omega) (by omega)
  have hf2 : (294 : ℕ).factorization 2 = 1 := by
    rw [h294]; exact fac_three_p Nat.prime_two Nat.prime_three h7 (by omega) (by omega)
  have hf3 : (294 : ℕ).factorization 3 = 1 := by
    rw [h294]; exact fac_three_q Nat.prime_two Nat.prime_three h7 (by omega) (by omega)
  have hf7 : (294 : ℕ).factorization 7 = 2 := by
    rw [h294]; exact fac_three_r Nat.prime_two Nat.prime_three h7 (by omega) (by omega)
  simp [factorTokens, hsort, hf2, hf3, hf7]

private lemma factorTokens_300 : factorTokens 300 = [2, 2, 3, 5, 2] := by
  have h300 : (300 : ℕ) = 2 ^ 2 * 3 ^ 1 * 5 ^ 2 := by norm_num
  have hpf : (300 : ℕ).primeFactors = {2, 3, 5} := by
    rw [h300]
    exact pf_three Nat.prime_two Nat.prime_three Nat.prime_five (by omega) (by omega) (by omega)
  have hsort : (300 : ℕ).primeFactors.sort (· ≤ ·) = [2, 3, 5] := by
    rw [hpf]; exact sort_triple (by omega) (by omega)
  have hf2 : (300 : ℕ).factorization 2 = 2 := by
    rw [h300]; exact fac_three_p Nat.prime_two Nat.prime_three Nat.prime_five (by omega) (by omega)
  have hf3 : (300 : ℕ).factorization 3 = 1 := by
    rw [h300]; exact fac_three_q Nat.prime_two Nat.prime_three Nat.prime_five (by omega) (by omega)
  have hf5 : (300 : ℕ).factorization 5 = 2 := by
    rw [h300]; exact fac_three_r Nat.prime_two Nat.prime_three Nat.prime_five (by omega) (by omega)
  simp [factorTokens, hsort, hf2, hf3, hf5]

private lemma foldl_ge_mul_pow {b : ℕ} (hb : 1 < b) (acc : ℕ) (ts : List ℕ)
    (hts : ∀ t ∈ ts, 0 < t) :
    acc * b ^ ts.length ≤
      ts.foldl (fun a t => a * b ^ (Nat.digits b t).length + t) acc := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
    have ht : 0 < t := hts t (by simp)
    have hlen : 1 ≤ (Nat.digits b t).length := by
      have hne : Nat.digits b t ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr ht.ne'
      exact List.length_pos_iff.mpr hne
    have hbp : b ≤ b ^ (Nat.digits b t).length := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < b) hlen
    have h1 : acc * b ≤ acc * b ^ (Nat.digits b t).length + t := by
      calc
        acc * b ≤ acc * b ^ (Nat.digits b t).length := Nat.mul_le_mul_left acc hbp
        _ ≤ _ := Nat.le_add_right _ _
    have hih := ih (acc * b ^ (Nat.digits b t).length + t) (fun x hx => hts x (by simp [hx]))
    calc
      acc * b ^ (t :: ts).length
          = (acc * b) * b ^ ts.length := by simp [pow_succ, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ (acc * b ^ (Nat.digits b t).length + t) * b ^ ts.length := Nat.mul_le_mul_right _ h1
      _ ≤ _ := hih

private lemma concat_ge_head_mul_pow {b head : ℕ} {ts : List ℕ}
    (hb : 1 < b) (hts : ∀ t ∈ ts, 0 < t) :
    head * b ^ ts.length ≤ concatenate b (head :: ts) := by
  simpa [concatenate, List.foldl_cons] using foldl_ge_mul_pow hb head ts hts

private theorem no_davis_150 :
    ∀ b : Fin 6, 2 ≤ b.val → concatenate b.val [2, 3, 5, 2] ≠ 150 := by decide

private theorem no_davis_294 :
    ∀ b : Fin 6, 2 ≤ b.val → concatenate b.val [2, 3, 7, 2] ≠ 294 := by decide

private theorem no_davis_300 :
    ∀ b : Fin 6, 2 ≤ b.val → concatenate b.val [2, 2, 3, 5, 2] ≠ 300 := by decide

theorem OMA.solution : OMA.R_oeis_a384537_R1_H2_R1_H4_R1.H1 := by
  intro n b c hn300 hcard hbc hfac hnotSq hDb hDc hWidth
  have hn0 : n ≠ 0 := by have := hDb.2.1; omega
  have hS_ne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_sup n.primeFactors hS_ne id
  have hr_sup : n.primeFactors.sup id = r := hr_eq
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvd : r ∣ n := Nat.dvd_of_mem_primeFactors hr_mem
  have hr_fac_pos : 0 < n.factorization r := hr_prime.factorization_pos_of_dvd hn0 hr_dvd
  have hr_fac_ne1 : n.factorization r ≠ 1 := by rwa [hr_sup] at hfac
  have hr_fac2 : 2 ≤ n.factorization r := by omega
  have hr2_dvd : r ^ 2 ∣ n := (hr_prime.pow_dvd_iff_le_factorization hn0).mpr hr_fac2
  have herase_card : 1 < (n.primeFactors.erase r).card := by
    rw [Finset.card_erase_of_mem hr_mem]
    omega
  obtain ⟨p, hp_er, q, hq_er, hpq_ne⟩ := Finset.one_lt_card.mp herase_card
  have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp_er
  have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq_er
  have hp_ne_r : p ≠ r := Finset.ne_of_mem_erase hp_er
  have hq_ne_r : q ≠ r := Finset.ne_of_mem_erase hq_er
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_le_r : p ≤ r := hr_sup ▸ Finset.le_sup (f := id) hp_mem
  have hq_le_r : q ≤ r := hr_sup ▸ Finset.le_sup (f := id) hq_mem
  have hp_lt_r : p < r := lt_of_le_of_ne hp_le_r hp_ne_r
  have hq_lt_r : q < r := lt_of_le_of_ne hq_le_r hq_ne_r
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hpq6 : 6 ≤ p * q := by
    rcases lt_or_gt_of_ne hpq_ne with h | h <;> nlinarith
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq_ne
  have hcop_pr : Nat.Coprime p (r ^ 2) :=
    ((Nat.coprime_primes hp_prime hr_prime).mpr hp_ne_r).pow_right 2
  have hcop_qr : Nat.Coprime q (r ^ 2) :=
    ((Nat.coprime_primes hq_prime hr_prime).mpr hq_ne_r).pow_right 2
  have hcop_pqr : Nat.Coprime (p * q) (r ^ 2) := hcop_pr.mul_left hcop_qr
  have hpq_dvd : p * q ∣ n := hcop_pq.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have hprod_dvd : p * q * r ^ 2 ∣ n := hcop_pqr.mul_dvd_of_dvd_of_dvd hpq_dvd hr2_dvd
  have hprod_le : p * q * r ^ 2 ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
  have hr_cases : r = 5 ∨ r = 7 := by
    have h4 : ¬ Nat.Prime 4 := by decide
    have hr4 : r ≠ 4 := fun h => h4 (h ▸ hr_prime)
    have hr_ge5 : 5 ≤ r := by omega
    have hr_le7 : r ≤ 7 := by nlinarith
    have h6 : ¬ Nat.Prime 6 := by decide
    have hr6 : r ≠ 6 := fun h => h6 (h ▸ hr_prime)
    omega
  have hn_cases : n = 150 ∨ n = 294 ∨ n = 300 := by
    rcases hr_cases with rfl | rfl
    · have hpq_eq6 : p * q = 6 := by
        have h4 : ¬ Nat.Prime 4 := by decide
        have hp4 : p ≠ 4 := fun h => h4 (h ▸ hp_prime)
        have hq4 : q ≠ 4 := fun h => h4 (h ▸ hq_prime)
        have hp_c : p = 2 ∨ p = 3 := by omega
        have hq_c : q = 2 ∨ q = 3 := by omega
        rcases hp_c with rfl | rfl <;> rcases hq_c with rfl | rfl <;> omega
      rw [hpq_eq6] at hprod_dvd
      obtain ⟨k, hk⟩ := hprod_dvd
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl <;> omega
    · have hpq_eq6 : p * q = 6 := by nlinarith
      rw [hpq_eq6] at hprod_dvd
      obtain ⟨k, hk⟩ := hprod_dvd
      have hk1 : k = 1 := by omega
      omega
  have hb2 : 2 ≤ b := hDb.1
  have hval := hDb.2.2.2
  rcases hn_cases with rfl | rfl | rfl
  · rw [factorTokens_150] at hval
    have hlow : 2 * b ^ 3 ≤ 150 := by
      have h := concat_ge_head_mul_pow (b := b) (head := 2) (ts := [3, 5, 2]) (by omega) (by simp)
      rw [hval] at h
      exact h
    have hb6 : b < 6 := by
      by_contra h
      have hp : 6 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    exact no_davis_150 ⟨b, hb6⟩ hb2 hval
  · rw [factorTokens_294] at hval
    have hlow : 2 * b ^ 3 ≤ 294 := by
      have h := concat_ge_head_mul_pow (b := b) (head := 2) (ts := [3, 7, 2]) (by omega) (by simp)
      rw [hval] at h
      exact h
    have hb6 : b < 6 := by
      by_contra h
      have hp : 6 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    exact no_davis_294 ⟨b, hb6⟩ hb2 hval
  · rw [factorTokens_300] at hval
    have hlow : 2 * b ^ 4 ≤ 300 := by
      have h := concat_ge_head_mul_pow (b := b) (head := 2) (ts := [2, 3, 5, 2]) (by omega) (by simp)
      rw [hval] at h
      exact h
    have hb6 : b < 6 := by
      by_contra h
      have hp : 6 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
    exact no_davis_300 ⟨b, hb6⟩ hb2 hval
