import OMAReductions.R_oeis_a400171_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a400171.R2.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a400171.R2.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ k : ℕ, 602 < k → k ≤ 1204 → (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →     Squarefree k → 9 ≤ k.primeFactors.card →     primorialLog k ∣ arithmeticDerivative k →     arithmeticDerivative k / primorialLog k = 1

theorem OMA.solution : OMA.R_oeis_a400171_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi _ _ hcard _
  -- 2を除いても8種類以上の素因数が残り、その積はkを割り切る。
  let s := k.primeFactors.erase 2
  have hs : 8 ≤ s.card :=
    le_trans (show 8 ≤ k.primeFactors.card - 1 by omega)
      Finset.pred_card_le_card_erase
  have hd : (∏ p ∈ s, p) ∣ k :=
    (Finset.prod_dvd_prod_of_subset s k.primeFactors (fun p => p)
      (Finset.erase_subset 2 _)).trans (Nat.prod_primeFactors_dvd k)
  have hlarge : 3 ^ 8 ≤ k := by
    calc
      3 ^ 8 ≤ 3 ^ s.card := Nat.pow_le_pow_right (by decide) hs
      _ = ∏ _p ∈ s, (3 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ s, p := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
        have hp2 := (Nat.prime_of_mem_primeFactors hmem).two_le
        omega
      _ ≤ k := Nat.le_of_dvd (by omega) hd
  exact False.elim ((by decide : ¬ (3 : ℕ) ^ 8 ≤ 1204) (hlarge.trans hhi))
