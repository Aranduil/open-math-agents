import OMAReductions.R_oeis_a212213_R1
import Mathlib

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a212213_R1.H1 := fun x y h1 h2 h3 =>
  (by decide +kernel : ∀ x ≤ 30, ∀ y ≤ x, 1 < y →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y) x h3 y h2 h1
