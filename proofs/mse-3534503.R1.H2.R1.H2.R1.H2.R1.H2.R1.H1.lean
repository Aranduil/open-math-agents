import OMAReductions.R_mse_3534503_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma prod_ge_of_mem {N q : ℕ} (hN0 : N ≠ 0) (h3 : 3 ∈ N.primeFactors)
    (hq : q ∈ N.primeFactors) (hq3 : q ≠ 3)
    (h5 : ∀ p ∈ N.primeFactors, p ≠ 3 → 5 ≤ p) :
    3 ^ N.factorization 3 * q * 5 ^ (N.primeFactors.sum N.factorization - N.factorization 3 - 1) ≤ N := by
  have hprod : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
    rw [← Nat.support_factorization N]
    exact Nat.factorization_prod_pow_eq_self hN0
  have hq_mem : q ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨hq3, hq⟩
  have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq).1
  have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
  have hvq : 1 ≤ N.factorization q := Nat.Prime.factorization_pos_of_dvd hq_prime hN0 hq_dvd
  have hsplit1 : ∏ p ∈ N.primeFactors, p ^ N.factorization p =
      3 ^ N.factorization 3 * ∏ p ∈ N.primeFactors.erase 3, p ^ N.factorization p :=
    (Finset.mul_prod_erase N.primeFactors (fun p => p ^ N.factorization p) h3).symm
  have hsplit2 : ∏ p ∈ N.primeFactors.erase 3, p ^ N.factorization p =
      q ^ N.factorization q * ∏ p ∈ (N.primeFactors.erase 3).erase q, p ^ N.factorization p :=
    (Finset.mul_prod_erase (N.primeFactors.erase 3) (fun p => p ^ N.factorization p) hq_mem).symm
  have hsum1 : N.primeFactors.sum N.factorization =
      N.factorization 3 + (N.primeFactors.erase 3).sum N.factorization :=
    (Finset.add_sum_erase N.primeFactors N.factorization h3).symm
  have hsum2 : (N.primeFactors.erase 3).sum N.factorization =
      N.factorization q + ((N.primeFactors.erase 3).erase q).sum N.factorization :=
    (Finset.add_sum_erase (N.primeFactors.erase 3) N.factorization hq_mem).symm
  have hq_pow : q * 5 ^ (N.factorization q - 1) ≤ q ^ N.factorization q := by
    have hq5 : 5 ≤ q := h5 q hq hq3
    calc
      q * 5 ^ (N.factorization q - 1) ≤ q * q ^ (N.factorization q - 1) :=
          Nat.mul_le_mul_left q (Nat.pow_le_pow_left hq5 _)
      _ = q ^ (N.factorization q - 1 + 1) := by rw [pow_succ, mul_comm]
      _ = q ^ N.factorization q := by rw [Nat.sub_add_cancel hvq]
  have hrest : 5 ^ ((N.primeFactors.erase 3).erase q).sum N.factorization ≤
      ∏ p ∈ (N.primeFactors.erase 3).erase q, p ^ N.factorization p := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun p hp => ?_
    have hp1 : p ∈ N.primeFactors.erase 3 := Finset.mem_of_mem_erase hp
    exact Nat.pow_le_pow_left (h5 p (Finset.mem_of_mem_erase hp1) (Finset.ne_of_mem_erase hp1)) _
  have hexp : N.factorization q - 1 + ((N.primeFactors.erase 3).erase q).sum N.factorization =
      N.primeFactors.sum N.factorization - N.factorization 3 - 1 := by omega
  calc
    3 ^ N.factorization 3 * q * 5 ^ (N.primeFactors.sum N.factorization - N.factorization 3 - 1)
        = 3 ^ N.factorization 3 * (q * 5 ^ (N.factorization q - 1) *
            5 ^ ((N.primeFactors.erase 3).erase q).sum N.factorization) := by
            rw [← hexp, pow_add]; ring
    _ ≤ 3 ^ N.factorization 3 * (q ^ N.factorization q *
            ∏ p ∈ (N.primeFactors.erase 3).erase q, p ^ N.factorization p) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow hrest)
    _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by rw [hsplit1, hsplit2]
    _ = N := hprod

theorem OMA.solution : OMA.R_mse_3534503_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k m _ hk_le _ _ h_omega h_Omega _ h_div _ _ _ _
  exfalso
  set N := 2 * k + 1
  have hN0 : N ≠ 0 := by omega
  have hN_le : N ≤ 2401 := by omega
  have hN_odd : ¬ 2 ∣ N := by omega
  have h5 : ∀ p ∈ N.primeFactors, p ≠ 3 → 5 ≤ p := by
    intro p hp hp3
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hpd : p ∣ N := (Nat.mem_primeFactors.mp hp).2.1
    have hp2 : p ≠ 2 := fun h => hN_odd (h ▸ hpd)
    have hnp4 : ¬ Nat.Prime 4 := by decide
    have hp4 : p ≠ 4 := fun h => hnp4 (h ▸ hpp)
    have := hpp.two_le
    omega
  by_cases h3 : 3 ∈ N.primeFactors
  · have herase_card : 2 ≤ (N.primeFactors.erase 3).card := by
      have := Finset.card_erase_of_mem h3
      omega
    have hex7 : ∃ q ∈ N.primeFactors.erase 3, 7 ≤ q := by
      by_contra h
      push_neg at h
      have hsub : N.primeFactors.erase 3 ⊆ {5} := by
        intro p hp
        have hpp : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)).1
        have hp5 : 5 ≤ p := h5 p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
        have hplt : p < 7 := h p hp
        have hnp6 : ¬ Nat.Prime 6 := by decide
        have hp6 : p ≠ 6 := fun heq => hnp6 (heq ▸ hpp)
        have : p = 5 := by omega
        simp [this]
      have := Finset.card_le_card hsub
      simp at this
      omega
    have hv3_pos : 1 ≤ N.factorization 3 :=
      Nat.Prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp h3).1 hN0 (Nat.mem_primeFactors.mp h3).2.1
    by_cases hv1 : N.factorization 3 = 1
    · rcases hex7 with ⟨q, hq_er, hq7⟩
      have hbd := prod_ge_of_mem hN0 h3 (Finset.mem_of_mem_erase hq_er) (Finset.ne_of_mem_erase hq_er) h5
      rw [hv1] at hbd
      have hpow : 5 ^ 3 ≤ 5 ^ (N.primeFactors.sum N.factorization - 1 - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : 3 ^ 1 * 7 * 5 ^ 3 ≤ N :=
        le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq7) hpow) hbd
      omega
    · by_cases hv2 : N.factorization 3 = 2
      · rcases h_div 3 h3 5 1 (by decide) (le_refl 1) (by rw [hv2]; decide) with
          ⟨q, hq, hq3, _, _, h10, _⟩
        have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
        have hq1_pos : 0 < q - 1 := by have := hqp.two_le; omega
        have hq11 : 11 ≤ q := by
          have := Nat.le_of_dvd hq1_pos h10
          omega
        have hbd := prod_ge_of_mem hN0 h3 hq hq3 h5
        rw [hv2] at hbd
        have hpow : 5 ^ 2 ≤ 5 ^ (N.primeFactors.sum N.factorization - 2 - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : 3 ^ 2 * 11 * 5 ^ 2 ≤ N :=
          le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq11) hpow) hbd
        omega
      · by_cases hv3 : N.factorization 3 = 3
        · rcases h_div 3 h3 7 1 (by decide) (le_refl 1) (by rw [hv3]; decide) with
            ⟨q, hq, hq3, _, _, h14, _⟩
          have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
          have hq29 : 29 ≤ q := by
            rcases h14 with ⟨t, ht⟩
            have hnp15 : ¬ Nat.Prime 15 := by decide
            have hq2 : 2 ≤ q := hqp.two_le
            have ht0 : t ≠ 0 := by omega
            have ht1 : t ≠ 1 := fun h => hnp15 (by
              have hq15 : q = 15 := by omega
              rw [← hq15]
              exact hqp)
            omega
          have hbd := prod_ge_of_mem hN0 h3 hq hq3 h5
          rw [hv3] at hbd
          have hpow : 5 ^ 1 ≤ 5 ^ (N.primeFactors.sum N.factorization - 3 - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : 3 ^ 3 * 29 * 5 ^ 1 ≤ N :=
            le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq29) hpow) hbd
          omega
        · have hv4 : 4 ≤ N.factorization 3 := by omega
          rcases hex7 with ⟨q, hq_er, hq7⟩
          have hsum_er : 2 ≤ (N.primeFactors.erase 3).sum N.factorization := by
            have hle1 : ∀ p ∈ N.primeFactors.erase 3, 1 ≤ N.factorization p := fun p hp =>
              Nat.Prime.factorization_pos_of_dvd
                (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)).1 hN0
                (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)).2.1
            calc
              2 ≤ (N.primeFactors.erase 3).card := herase_card
              _ = ∑ _p ∈ N.primeFactors.erase 3, 1 := by simp
              _ ≤ (N.primeFactors.erase 3).sum N.factorization := Finset.sum_le_sum hle1
          have hsum1 : N.primeFactors.sum N.factorization =
              N.factorization 3 + (N.primeFactors.erase 3).sum N.factorization :=
            (Finset.add_sum_erase N.primeFactors N.factorization h3).symm
          have hbd := prod_ge_of_mem hN0 h3 (Finset.mem_of_mem_erase hq_er) (Finset.ne_of_mem_erase hq_er) h5
          have h3pow : 3 ^ 4 ≤ 3 ^ N.factorization 3 := Nat.pow_le_pow_right (by omega) hv4
          have h5pow : 5 ^ 1 ≤ 5 ^ (N.primeFactors.sum N.factorization - N.factorization 3 - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : 3 ^ 4 * 7 * 5 ^ 1 ≤ N :=
            le_trans (Nat.mul_le_mul (Nat.mul_le_mul h3pow hq7) h5pow) hbd
          omega
  · have hprod : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
      rw [← Nat.support_factorization N]
      exact Nat.factorization_prod_pow_eq_self hN0
    have hge : 5 ^ 5 ≤ N := by
      calc
        5 ^ 5 ≤ 5 ^ (N.primeFactors.sum N.factorization) := Nat.pow_le_pow_right (by omega) h_Omega
        _ = ∏ p ∈ N.primeFactors, 5 ^ N.factorization p :=
            (Finset.prod_pow_eq_pow_sum N.primeFactors N.factorization 5).symm
        _ ≤ ∏ p ∈ N.primeFactors, p ^ N.factorization p := Finset.prod_le_prod' fun p hp =>
            Nat.pow_le_pow_left (h5 p hp (fun heq => h3 (heq ▸ hp))) _
        _ = N := hprod
    omega
