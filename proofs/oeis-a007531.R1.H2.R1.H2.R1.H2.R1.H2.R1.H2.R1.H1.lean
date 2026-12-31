import OMAReductions.R_oeis_a007531_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
The hypotheses are contradictory: `4096 < k`, `k + 1 < n` and `n ≤ 1200` leave no `n, k : ℕ`.
So the step holds vacuously (no computation, no witnesses).
-/

theorem OMA.solution : OMA.R_oeis_a007531_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k h1 h2 h3 h4
  exfalso
  omega
