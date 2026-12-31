import OMAReductions.R_oeis_a400171_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a400171.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a400171.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ k : ℕ, 602 < k → k ≤ 1204 → (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →     primorialLog k ∣ arithmeticDerivative k →     Squarefree k → 6 ≤ k.primeFactors.card → Even k.primeFactors.card →     ¬ 2 ∣ k → arithmeticDerivative k / primorialLog k = 1

theorem OMA.solution : OMA.R_oeis_a400171_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi _ _ _ hcard _ hodd
  exfalso
  let s := k.primeFactors.erase 3
  have hs : 5 ≤ s.card := by
    have herase : k.primeFactors.card - 1 ≤ s.card := Finset.pred_card_le_card_erase
    omega
  have hmin (p : ℕ) (hp : p ∈ s) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have htwo : p ≠ 2 := by
      rintro rfl
      exact hodd (Nat.dvd_of_mem_primeFactors hmem)
    have := hprime.two_le
    have hmod := hprime.eq_two_or_odd.resolve_left htwo
    omega
  have hdvd : (∏ p ∈ s, p) ∣ k :=
    dvd_trans (Finset.prod_dvd_prod_of_subset s k.primeFactors (fun p => p)
      (Finset.erase_subset 3 k.primeFactors)) (Nat.prod_primeFactors_dvd k)
  have hbound : (5 : ℕ) ^ 5 ≤ k := calc
    (5 : ℕ) ^ 5 ≤ 5 ^ s.card := Nat.pow_le_pow_right (by decide) hs
    _ = ∏ _p ∈ s, (5 : ℕ) := by simp
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hmin
    _ ≤ k := Nat.le_of_dvd (by omega) hdvd
  exact (show ¬ (5 : ℕ) ^ 5 ≤ 1204 by decide) (hbound.trans hhi)
