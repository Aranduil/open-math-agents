import OMAReductions.R_oeis_a246914_R1_H2_R1_H1_R2_H1_R1_H2_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro p k _ hu _ _ _ hd hc
  let n := 2 * p + 1
  have ht : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hd, by unfold n; omega⟩
  have hcard : 4 ≤ (n.primeFactors.erase 3).card := by
    rw [Finset.card_erase_of_mem ht]
    change 5 ≤ n.primeFactors.card at hc
    omega
  have h : 1875 ≤ n := calc
    1875 = 3 * (5 : ℕ)^4 := by decide
    _ ≤ 3 * 5 ^ (n.primeFactors.erase 3).card :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hcard)
    _ = 3 * ∏ _q ∈ n.primeFactors.erase 3, (5 : ℕ) := by rw [Finset.prod_const]
    _ ≤ 3 * ∏ q ∈ n.primeFactors.erase 3, q := by
      apply Nat.mul_le_mul_left
      apply Finset.prod_le_prod'
      intro q hq
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hq
      obtain ⟨hp, hdq, _⟩ := Nat.mem_primeFactors.mp hm
      have h2 : q ≠ 2 := by
        rintro rfl
        unfold n at hdq
        omega
      by_contra! hlt
      have := hp.two_le
      have he : q = 4 := by omega
      subst q
      exact (by decide : ¬ Nat.Prime 4) hp
    _ = ∏ q ∈ n.primeFactors, q := Finset.mul_prod_erase _ (fun q => q) ht
    _ ≤ n := Nat.le_of_dvd (by unfold n; omega) (Nat.prod_primeFactors_dvd n)
  unfold n at h
  omega
