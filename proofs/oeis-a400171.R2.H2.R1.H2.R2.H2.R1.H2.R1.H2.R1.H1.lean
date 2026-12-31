import OMAReductions.R_oeis_a400171_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Proof oeis-a400171.R2.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1:
-- Vacuous: k has at least 9 distinct prime factors, so at most one is 2 and
-- the remaining ≥ 8 are ≥ 3, giving k ≥ 2 * 3^8 = 13122 > 602 ≥ k.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution :
    OMA.R_oeis_a400171_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi _ _ hcard _
  have hprod_le : ∏ p ∈ k.primeFactors, p ≤ k :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd k)
  have hge3 : ∀ p ∈ k.primeFactors.erase 2, 3 ≤ p := by
    intro p hp
    have ⟨hne2, hmem⟩ := Finset.mem_erase.mp hp
    have h2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hmem).two_le
    omega
  have hcard_er : 8 ≤ (k.primeFactors.erase 2).card := by
    by_cases h2 : 2 ∈ k.primeFactors
    · rw [Finset.card_erase_of_mem h2]; omega
    · rw [Finset.erase_eq_of_notMem h2]; omega
  have hpow_le : 3 ^ (k.primeFactors.erase 2).card ≤ ∏ p ∈ k.primeFactors.erase 2, p := by
    calc 3 ^ (k.primeFactors.erase 2).card
        = ∏ _p ∈ k.primeFactors.erase 2, 3 := by simp
      _ ≤ ∏ p ∈ k.primeFactors.erase 2, p := Finset.prod_le_prod' hge3
  have hsub_le : ∏ p ∈ k.primeFactors.erase 2, p ≤ ∏ p ∈ k.primeFactors, p :=
    Nat.le_of_dvd (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _))
  have h38 : 3 ^ 8 ≤ 3 ^ (k.primeFactors.erase 2).card := Nat.pow_le_pow_right (by norm_num) hcard_er
  norm_num at h38
  omega
