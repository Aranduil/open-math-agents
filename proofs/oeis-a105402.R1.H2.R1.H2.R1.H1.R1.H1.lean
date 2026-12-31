import OMAReductions.R_oeis_a105402_R1_H2_R1_H2_R1_H1_R1

-- Proof oeis-a105402.R1.H2.R1.H2.R1.H1.R1.H1:
-- Vacuous: any odd k with at least 5 distinct prime factors has a product of
-- 5 distinct odd primes, which is ≥ 3 * 5 * 5 * 5 * 5 = 1875 > 300 (in fact ≥ 3 * 3^4? No,
-- remove 3 to leave ≥ 4 primes ≥ 5, giving ≥ 5^4 = 625 > 300!).
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a105402_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro k hk _ hodd _ _ hcard
  have hne : k ≠ 0 := by rintro rfl; simp at hodd
  let t := k.primeFactors.erase 3
  have ht_card : 4 ≤ t.card := by
    have h1 : k.primeFactors.card - 1 ≤ t.card := Finset.pred_card_le_card_erase
    omega
  have ht_ge5 : ∀ p ∈ t, 5 ≤ p := by
    intro p hp
    have hne3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
    have hpm : p ∈ k.primeFactors := (Finset.mem_erase.mp hp).2
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpo := hpp.odd_of_ne_two fun h2 => by
      subst h2
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hpm))
    have := Nat.odd_iff.mp hpo
    have := hpp.two_le
    omega
  have hge : 625 ≤ ∏ p ∈ k.primeFactors, p := by
    calc 625 = 5 ^ 4 := by norm_num
      _ ≤ 5 ^ t.card := Nat.pow_le_pow_right (by norm_num) ht_card
      _ = ∏ _p ∈ t, 5 := by simp
      _ ≤ ∏ p ∈ t, p := Finset.prod_le_prod' ht_ge5
      _ ≤ ∏ p ∈ k.primeFactors, p :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.erase_subset 3 _) fun p hp _ =>
            (Nat.prime_of_mem_primeFactors hp).one_le
  have hle : (∏ p ∈ k.primeFactors, p) ≤ k :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.prod_primeFactors_dvd k)
  omega
