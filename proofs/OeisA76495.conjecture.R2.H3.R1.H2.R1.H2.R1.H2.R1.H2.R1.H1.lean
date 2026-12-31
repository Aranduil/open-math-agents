import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA76495.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA76495.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ m k : ℕ, 300 < m → m ≤ 600 → Odd m → IsSquare m → 5 ≤ m.minFac → 8 ≤ k → k%3 = 2 →     994 ≤ m.primeFactors.card →     7877*k^3 < 512*(7877+3*(m.primeFactors.card-993)) →     (7 ≤ m.minFac → 7877*(5*k)^3 < 512*4^3*(7877+3*(m.primeFactors.card+1-993))) →     (11 ≤ m.minFac → 7877*(35*k)^3 < 512*24^3*(7877+3*(m.primeFactors.card+2-993))) →     (5 ∣ k → ∃ p ∈ m.primeFactors, p%5 = 1 ∧ m.factorization p%5 = 4) →     3*sigma 1 m ≠ 2*k*m+5

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m k hm_lo hm_hi _ _ _ _ _ hcard _ _ _ _
  have hsub : m.primeFactors ⊆ Finset.range (m + 1) := by
    intro p hp
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1))
  have hle : m.primeFactors.card ≤ (Finset.range (m + 1)).card := Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  exfalso
  omega

