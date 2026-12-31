import OMAReductions.R_Erdos238_erdos_238_R2_H2_R1_H2_R2

-- Credit: @sashaMSU
-- The zero-based enumeration starts at 2, so the first gap is already positive.
private theorem zero_threshold (L M : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range M,
      x ^ ((Finset.range L).filter (fun i => primeGap (j+i) ≤ 0)).card) = (M : ℝ) := by
  have pos (k : ℕ) : 0 < primeGap k :=
    Nat.sub_pos_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k))
  simp [fun k => not_le.mpr (pos k)]

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R2_H2_R1_H2_R2.H2 := by
  intro A _
  refine ⟨1, fun t _ => ⟨0, fun n _ => ?_⟩⟩
  rw [zero_threshold]
  simp
