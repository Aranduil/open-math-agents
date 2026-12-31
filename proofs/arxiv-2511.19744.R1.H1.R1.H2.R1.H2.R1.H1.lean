import OMAReductions.R_arxiv_2511_19744_R1_H1_R1_H2_R1_H2_R1

-- Step arxiv-2511.19744.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2511.19744.R1.H1.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, n ≤ 300 → 10^60 < n → 55 ∣ n →     ((¬ 3 ∣ n ∧ 23 ∣ n ∧ ∀ p ∈ ({47, 461, 1013, 2531} : Finset ℕ), p ∣ n) ∨       (3 ∣ n ∧ (({7, 13, 23, 31, 61, 67, 331, 661} : Finset ℕ).filter         (fun p => ¬ p ∣ n)).card ≤ 1)) →     ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro x
  repeat' (first | (exfalso; omega) | (exfalso; linarith) | intro _)
