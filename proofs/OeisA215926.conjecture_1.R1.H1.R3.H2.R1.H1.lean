import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R3_H2_R1
import Mathlib
-- Step OeisA215926.conjecture_1.R1.H1.R3.H2.R1.H1: hypothesis H1 of reduction OeisA215926.conjecture_1.R1.H1.R3.H2.R1
-- Credit: @yidakra
-- No n below 301 has five distinct prime factors (kernel computation), so 7 ≤ n.primeFactors.card is impossible.
lemma OMA.key : ∀ n : ℕ, n < 301 → n.primeFactors.card < 5 := by decide +kernel
theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R3_H2_R1.H1 := by
  intro n h1 _ _ _ h2
  have h3 := OMA.key n (by omega)
  exact absurd h2 (by omega)
