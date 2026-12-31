import OMAReductions.R_oeis_a007850_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a007850.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a007850.R1.H3.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 600 → IsGiuga n → Odd n → Even n.primeFactors.card →     30678 ≤ n.primeFactors.card → n.primeFactors.card % 4 = 2 →       (∑ p ∈ n.primeFactors, (1 / (p : ℚ))) < 3

theorem OMA.solution : OMA.R_oeis_a007850_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n _ hmax _ _ _ hcard
  have hsub : n.primeFactors ⊆ Finset.range 601 := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hmax))
  have h := hcard.trans (Finset.card_le_card hsub)
  rw [Finset.card_range] at h
  exact False.elim ((by decide : ¬ (30678 ≤ (601 : ℕ))) h)

