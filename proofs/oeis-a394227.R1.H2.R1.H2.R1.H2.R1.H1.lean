import OMAReductions.R_oeis_a394227_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a394227.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a394227.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ m : ℕ, 300 < m → m ≤ 600 → 10 ^ 65 < m →     ∃ stem cap : List ℕ,       stem ++ cap ≠ [] ∧       m < Nat.ofDigits 10 (stem ++ cap) ∧       (∀ d ∈ stem, d = 2 ∨ d = 3 ∨ d = 6) ∧       (∀ d ∈ cap, d = 2 ∨ d = 3 ∨ d = 6) ∧       cap.count 2 + cap.count 6 = stem.count 3 ∧       2 ^ stem.length ∣ Nat.ofDigits 10 stem ∧       3 ^ (cap.length + stem.count 6 + cap.count 6) ∣         (Nat.ofDigits 10 stem + 10 ^ stem.length * Nat.ofDigits 10 cap)

theorem OMA.solution : OMA.R_oeis_a394227_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m _ hmax hmin
  have h : (10 : ℕ) ^ 65 < 600 := lt_of_lt_of_le hmin hmax
  exact False.elim ((by decide : ¬ (10 : ℕ) ^ 65 < 600) h)
