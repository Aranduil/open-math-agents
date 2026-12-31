import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R3_H1_R2

-- Credit: @charlesbreeze
-- Credit: @Gonhog-Creator (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fee94d7f01c570194f9528c87d446523f1e145d9/reductions/Erdos647.erdos_647.variants.infinite.R3.H1.R2.lean

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R3_H1_R2.H1 := by
  intro k hk
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes a
  refine ⟨p + 1, ?_, by omega⟩
  intro j hj hjk
  have hj1 : j = 1 := by omega
  subst j
  exact ⟨p, hprime, by simp⟩
