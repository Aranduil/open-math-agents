import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R12

/-!
# Proof of `Erdos677.erdos_677.R1.H4.R1.H2.R12.H1`

The hypotheses `5 ≤ k`, `m < n + 1`, and `n + k ≤ m` are arithmetically inconsistent.
-/

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R12.H1 := by
  intro m n k hk hlt hle _
  omega
