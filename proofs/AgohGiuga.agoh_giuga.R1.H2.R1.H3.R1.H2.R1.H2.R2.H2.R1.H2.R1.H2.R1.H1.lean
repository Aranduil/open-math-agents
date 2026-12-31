import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @s618392
-- Same argument as the merged proof of the sibling band AgohGiuga.agoh_giuga.R1.H2.R1.H3.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1
-- (original Credit: @cubeysoft).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/AgohGiuga.agoh_giuga.R1.H2.R1.H3.R1.H2.R1.H2.R2.H2.R1.H1.lean
-- Source: https://en.wikipedia.org/wiki/Agoh-Giuga_conjecture
-- At least four distinct prime factors remain after removing 3. Each is at least 7.
theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k hlo hle _ _ hc _ _ hpmod hr _ _ _ _ _
  have hfour : 4 ≤ (n.primeFactors.erase 3).card :=
    (show 4 ≤ n.primeFactors.card - 1 by omega).trans Finset.pred_card_le_card_erase
  have hseven : ∀ p ∈ n.primeFactors.erase 3, 7 ≤ p := by
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have hmod := hpmod p hmem
    omega
  have hdvd : (∏ p ∈ n.primeFactors.erase 3, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (Finset.erase_subset 3 n.primeFactors)).trans
      (Nat.prod_primeFactors_dvd n)
  have hbound : 7 ^ 4 ≤ n := calc
    7 ^ 4 ≤ 7 ^ (n.primeFactors.erase 3).card := Nat.pow_le_pow_right (by decide) hfour
    _ ≤ ∏ p ∈ n.primeFactors.erase 3, p := Finset.pow_card_le_prod _ (fun p => p) 7 hseven
    _ ≤ n := Nat.le_of_dvd (by omega) hdvd
  omega
