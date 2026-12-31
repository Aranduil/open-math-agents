import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H1_R12

/-!
Proof of `Erdos677.erdos_677.R1.H4.R2.H1.R12.H1`.

The hypotheses include `m < k` and `n + k ≤ m` over `ℕ`, which are contradictory.
-/

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R12.H1 := by
  intro n m k e _ hmk hnm
  omega
