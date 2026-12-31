import OMAReductions.R_oeis_a007366_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a007366.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a007366.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 600 → n.Coprime 30 → Squarefree n → 10 ^ 10807 < n → ¬ ∀ p : ℕ, p.Prime → (p ∣ n ↔ 5 < p ∧ p - 1 ∣ 200 * n)

theorem OMA.solution : OMA.R_oeis_a007366_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn_le _ _ hn_gt _
  have h1 : (600 : ℕ) < 10 ^ 3 := by decide
  have h2 : (10 : ℕ) ^ 3 ≤ 10 ^ 10807 := Nat.pow_le_pow_right (by decide) (by decide)
  exact Nat.lt_irrefl n (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hn_le h1) h2) hn_gt)
