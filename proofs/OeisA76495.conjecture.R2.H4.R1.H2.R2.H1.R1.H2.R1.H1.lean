import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R2_H1_R1_H2_R1

-- Step OeisA76495.conjecture.R2.H4.R1.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA76495.conjecture.R2.H4.R1.H2.R2.H1.R1.H2.R1
-- Credit: @huurou
-- Source: proofs/OeisA76495.conjecture.R2.H4.R1.H2.R3.H1.R1.H2.R1.H1.lean
-- Credit: @Guria (finite verification for the identical H1 in the R3 split)
-- OEIS A076495 records computational bounds by Alekseyev, Sullivan and Sponaugle.
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 600 → Even n → 3 ≤ n.primeFactors.card → Odd (sigma 1 n) → 4 ∣ n →     (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣       sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1)) →     Odd (n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card → Even (n.factorization 2) → sigma 1 n % n ≠ 5

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n lo hi _ _ _ dvd _ _ _
  obtain ⟨k, rfl⟩ := dvd
  have hk : 76 ≤ k := by omega
  have hk' : k ≤ 150 := by omega
  interval_cases k <;> decide +kernel
