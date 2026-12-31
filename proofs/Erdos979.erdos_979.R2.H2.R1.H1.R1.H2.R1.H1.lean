import OMAReductions.R_Erdos979_erdos_979_R2_H2_R1_H1_R1_H2_R1

-- Step Erdos979.erdos_979.R2.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos979.erdos_979.R2.H2.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → k ≥ 2 → k ≤ 302 → ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ S : Finset (Multiset ℕ), S.card = M ∧       ∀ P ∈ S, P ∈ Erdos979.solutionSet n k

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro k h0 h1
  exact absurd h0 h1
