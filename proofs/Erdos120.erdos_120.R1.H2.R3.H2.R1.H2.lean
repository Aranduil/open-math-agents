import OMAReductions.R_Erdos120_erdos_120_R1_H2_R3_H2_R1

/-!
# Injectivity of Rapidly Decreasing Positive Sequences

Any positive sequence `u : ℕ → ℝ` satisfying `(n + 2) * u (n + 1) < u n`
for all `n` is strictly decreasing (`StrictAnti u`) and hence injective,
discharging the non-injective branch vacuously.
-/

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R1_H2_R3_H2_R1.H2 := by
  intro u hninj hpos hdec
  exfalso
  apply hninj
  have hanti : StrictAnti u := strictAnti_nat_of_succ_lt fun n => by
    have h1 := hdec n
    have h2 := hpos (n + 1)
    have h3 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact hanti.injective
