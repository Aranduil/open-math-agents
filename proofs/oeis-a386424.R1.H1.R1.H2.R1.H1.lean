import OMAReductions.R_oeis_a386424_R1_H1_R1_H2_R1
import Mathlib
-- Step oeis-a386424.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a386424.R1.H1.R1.H2.R1
-- Credit: @yidakra
-- No w below 301 has five distinct prime factors (kernel computation), so 179 ≤ w.primeFactors.card is impossible.
lemma OMA.key : ∀ n : ℕ, n < 301 → n.primeFactors.card < 5 := by decide +kernel
theorem OMA.solution : OMA.R_oeis_a386424_R1_H1_R1_H2_R1.H1 := by
  intro w h1 _ _ _ _ h2
  have h3 := OMA.key w (by omega)
  exact absurd h2 (by omega)
