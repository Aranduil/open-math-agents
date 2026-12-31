import OMAReductions.R_oeis_a339907_R1_H1_R1

-- Step oeis-a339907.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a339907.R1.H1.R1
-- Credit: @leonardofz
-- H1 := ∀ n k : ℕ, n ≤ 300 → Odd n → Squarefree n → 3 ≤ n.primeFactors.card → n.primeFactors.card ≤ 14 →     2 ≤ k → (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) → k * Nat.totient n ≠ n - 1

private lemma no_carmichael_le_300 {n : ℕ} (hn : n ≤ 300) (hodd : Odd n)
    (hcard : 3 ≤ n.primeFactors.card)
    (hdiv : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) : False := by
  have hpos : 0 < n := by
    rcases hodd with ⟨m, rfl⟩
    omega
  have hodd_mem : ∀ x ∈ n.primeFactors, Odd x ∧ x.Prime := by
    intro x hx
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
    have hxdvd : x ∣ n := Nat.dvd_of_mem_primeFactors hx
    refine ⟨?_, hxp⟩
    rcases hxdvd with ⟨c, rfl⟩
    exact (Nat.odd_mul.mp hodd).1
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < n.primeFactors.card)
  -- Sort {a, b, c} into p < q < r
  have hsorted : ∃ p q r : ℕ, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ r ∈ n.primeFactors ∧ p < q ∧ q < r := by
    by_cases h1 : a < b
    · by_cases h2 : b < c
      · exact ⟨a, b, c, ha, hb, hc, h1, h2⟩
      · by_cases h3 : a < c
        · exact ⟨a, c, b, ha, hc, hb, h3, by omega⟩
        · exact ⟨c, a, b, hc, ha, hb, by omega, h1⟩
    · by_cases h2 : a < c
      · exact ⟨b, a, c, hb, ha, hc, by omega, h2⟩
      · by_cases h3 : b < c
        · exact ⟨b, c, a, hb, hc, ha, h3, by omega⟩
        · exact ⟨c, b, a, hc, hb, ha, by omega, by omega⟩
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr⟩ := hsorted
  have ⟨hp_odd, hp_pr⟩ := hodd_mem p hp
  have ⟨hq_odd, hq_pr⟩ := hodd_mem q hq
  have ⟨hr_odd, hr_pr⟩ := hodd_mem r hr
  have hp3 : 3 ≤ p := by
    have := hp_pr.two_le
    rcases hp_odd with ⟨m, rfl⟩
    omega
  have hq5 : 5 ≤ q := by
    rcases hq_odd with ⟨m, rfl⟩
    omega
  have hr7 : 7 ≤ r := by
    rcases hr_odd with ⟨m, rfl⟩
    omega
  have hsub : ({p, q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hprod_dvd : p * q * r ∣ n := by
    have h1 : ∏ x ∈ ({p, q, r} : Finset ℕ), x ∣ ∏ x ∈ n.primeFactors, x :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have h2 : ∏ x ∈ ({p, q, r} : Finset ℕ), x = p * q * r := by
      rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_singleton]
      ring
    rw [h2] at h1
    exact dvd_trans h1 (Nat.prod_primeFactors_dvd n)
  have hprod_le : p * q * r ≤ 300 := le_trans (Nat.le_of_dvd hpos hprod_dvd) hn
  have hp_eq : p = 3 := by
    by_contra hpne
    have hp5 : 5 ≤ p := by
      rcases hp_odd with ⟨m, rfl⟩
      omega
    have hq7 : 7 ≤ q := by
      rcases hq_odd with ⟨m, rfl⟩
      omega
    have hr9 : 9 ≤ r := by
      rcases hr_odd with ⟨m, rfl⟩
      omega
    have h1 : 5 * 7 ≤ p * q := Nat.mul_le_mul hp5 hq7
    have : 5 * 7 * 9 ≤ p * q * r := Nat.mul_le_mul h1 hr9
    omega
  subst hp_eq
  have hqr_le : q * r ≤ 100 := by nlinarith
  have hq_lt : q ≤ 9 := by
    by_contra hq10
    have : 10 * 11 ≤ q * r := by nlinarith
    omega
  have hq_cases : q = 5 ∨ q = 7 := by
    interval_cases q
    · left; rfl
    · exfalso; exact absurd hq_pr (by decide)
    · right; rfl
    · exfalso; exact absurd hq_pr (by decide)
    · exfalso; exact absurd hq_pr (by decide)
  rcases hq_cases with rfl | rfl
  · have hr_le : r ≤ 20 := by nlinarith
    have h15r_dvd : 15 * r ∣ n := by simpa [mul_assoc] using hprod_dvd
    have hn_eq : n = 15 * r := by
      rcases h15r_dvd with ⟨t, ht⟩
      have ht_odd : Odd t := (Nat.odd_mul.mp (ht ▸ hodd)).2
      have ht1 : t = 1 := by
        rcases ht_odd with ⟨u, rfl⟩
        by_contra hne
        have h1 : 15 * 7 ≤ 15 * r := by omega
        have : 15 * 7 * 3 ≤ 15 * r * (2 * u + 1) := Nat.mul_le_mul h1 (by omega)
        omega
      rw [ht, ht1, mul_one]
    have hdq := hdiv 5 hq
    have hdr := hdiv r hr
    interval_cases r
    · rw [hn_eq] at hdr; omega
    · exact absurd hr_pr (by decide)
    · exact absurd hr_pr (by decide)
    · exact absurd hr_pr (by decide)
    · rw [hn_eq] at hdr; omega
    · exact absurd hr_pr (by decide)
    · rw [hn_eq] at hdq; omega
    · exact absurd hr_pr (by decide)
    · exact absurd hr_pr (by decide)
    · exact absurd hr_pr (by decide)
    · rw [hn_eq] at hdq; omega
    · exact absurd hr_pr (by decide)
    · rw [hn_eq] at hdr; omega
    · exact absurd hr_pr (by decide)
  · have hr_le : r ≤ 14 := by nlinarith
    have h21r_dvd : 21 * r ∣ n := by simpa [mul_assoc] using hprod_dvd
    have hn_eq : n = 21 * r := by
      rcases h21r_dvd with ⟨t, ht⟩
      have ht_odd : Odd t := (Nat.odd_mul.mp (ht ▸ hodd)).2
      have ht1 : t = 1 := by
        rcases ht_odd with ⟨u, rfl⟩
        by_contra hne
        have h1 : 21 * 8 ≤ 21 * r := by omega
        have : 21 * 8 * 3 ≤ 21 * r * (2 * u + 1) := Nat.mul_le_mul h1 (by omega)
        omega
      rw [ht, ht1, mul_one]
    have hdq := hdiv 7 hq
    interval_cases r
    · exact absurd hr_pr (by decide)
    · exact absurd hr_pr (by decide)
    · exact absurd hr_pr (by decide)
    · rw [hn_eq] at hdq; omega
    · exact absurd hr_pr (by decide)
    · rw [hn_eq] at hdq; omega
    · exact absurd hr_pr (by decide)

theorem OMA.solution : OMA.R_oeis_a339907_R1_H1_R1.H1 := by
  intro n k hn hodd _ hcard _ _ hdiv
  exact (no_carmichael_le_300 hn hodd hcard hdiv).elim
