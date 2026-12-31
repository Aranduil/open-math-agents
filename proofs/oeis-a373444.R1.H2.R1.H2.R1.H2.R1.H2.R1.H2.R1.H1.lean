import OMAReductions.R_oeis_a373444_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a373444.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a373444.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 600 < n → n ≤ 1200 → 10^8 ≤ n → ¬9 ∣ n → n%49 ≠ 1 → n%3 ≠ 1 →     (∀ d : ℕ, 7 ≤ d → 10*d^4 ≤ n → ¬ d^2 ∣ 40*n+9) →     (∀ a b k : ℕ, 2 ≤ a → polygonal k < n →       (2^a*5^b) ∣ n - polygonal k →       (2^a*5^b)*((∑ d ∈ (2^a*5^b).divisors, d)+1) < n - polygonal k) → IsRepresentable n

theorem OMA.solution : OMA.R_oeis_a373444_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hmax hmin
  exact False.elim ((by decide : ¬ (10 ^ 8 : ℕ) ≤ 1200) (hmin.trans hmax))
