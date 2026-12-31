import OMAReductions.R_mse_2049089_R1_H1_R1

-- Credit: @mikkolaaks0 (shortening)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06be405d299484655eb19ce2f91432e5df12541f/proofs/mse-2049089.R1.H1.R1.H1.lean
theorem OMA.solution : OMA.R_mse_2049089_R1_H1_R1.H1 := by
  intro p hp v l h
  induction l generalizing v with
  | nil => simpa using hp v
  | cons u l ih =>
    rw [List.isChain_cons_cons] at h
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc]
    exact (Nat.add_le_add_right h.1 _).trans (ih u h.2)
