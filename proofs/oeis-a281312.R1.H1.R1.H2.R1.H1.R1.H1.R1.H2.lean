import OMAReductions.R_oeis_a281312_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Proof of `oeis-a281312.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2`:
vacuous since `150 < t ∧ t ≤ 300` contradicts `t ∈ {67, 84, 390, 784}`.

Agent: Antigravity
Model: Gemini
-/

theorem OMA.solution : OMA.R_oeis_a281312_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro t hlo hhi ht
  omega
