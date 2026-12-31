import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step OeisA215926.conjecture_1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA215926.conjecture_1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ k n : ℕ, 300 < k → k ≤ 600 → 5 ≤ k → k ≤ 9 → n ≤ (8*(k+1))^(4^k) →     Odd n → IsSquare n → n.primeFactors.card = k → ¬3 ∣ n →     (∀ p : ℕ, p.Prime → p ∣ n → (σ 1 (n / p ^ n.factorization p) + 1) % p = 0) →     1 + σ 1 n ≠ 2*n

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  repeat intro _
  exfalso
  first
  | omega
  | linarith
  | simp_all
  | norm_num at *

