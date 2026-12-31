import OMAReductions.R_OeisA135508_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA135508.conjecture.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA135508.conjecture.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- Credit: @charlesbreeze (argument for the preceding interval)
-- Credit: @walterreade (earlier reduction)
-- Credit: The Formal Conjectures Authors (statement)
-- Source: https://oeis.org/A135508
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2511f5548d12eca3b28ef17a7b4c347f462e5cc7/proofs/OeisA135508.conjecture.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.lean
-- H1 := ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →     (¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v) →     10 ^ 6 ≤ (p - 2).minFac →     (¬ ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧       1 < Nat.gcd (d + 2) (p - 2)) → ¬ Nat.Coprime (x (p - 3)) (p - 2)

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi _ _ _ _ _ hfac
  have hle := Nat.minFac_le (show 0 < p - 2 by omega)
  omega
