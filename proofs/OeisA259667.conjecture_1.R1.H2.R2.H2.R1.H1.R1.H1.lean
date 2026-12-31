import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1_H1_R1

-- Step OeisA259667.conjecture_1.R1.H2.R2.H2.R1.H1.R1.H1
-- Finite split by @walterreade. At j = 72 the first matching position is 17.
set_option maxRecDepth 4096 in
private lemma lowWitness :
    ∀ j ∈ List.range 151, j ≠ 0 → j ≠ 2 → ∃ n ∈ List.range 18,
      j / 3^n % 3 = ((2*4^(j % 3^n)-1) / 3^(n+1) + 1) % 3 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro j hj h0 h2
  obtain ⟨n, _, hn⟩ := lowWitness j (List.mem_range.mpr (by omega)) h0 h2
  exact ⟨n, hn⟩
