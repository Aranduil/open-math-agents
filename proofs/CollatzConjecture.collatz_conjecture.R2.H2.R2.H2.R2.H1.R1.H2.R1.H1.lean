import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R2.H1.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ n : ℕ, 2000 < n → n ≤ 4000 → n % 256 = 27 → n % 3 ≠ 2 →     ∃ k : ℕ, 0 < k ∧       ((Finset.range (1955 * k)).filter (fun i => collatzStep^[i] n % 2 = 1)).card ≤ 755 * k

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1.H1 := by
  intro n h1 h2 h3 h4
  refine ⟨1, Nat.one_pos, ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = 256 * q + 27 := ⟨n / 256, by omega⟩
  have hq1 : 8 ≤ q := by omega
  have hq2 : q ≤ 15 := by omega
  interval_cases q
  · exact absurd rfl h4
  · decide +kernel
  · decide +kernel
  · exact absurd rfl h4
  · decide +kernel
  · decide +kernel
  · exact absurd rfl h4
  · decide +kernel
