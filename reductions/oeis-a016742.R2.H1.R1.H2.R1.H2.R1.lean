import OMAReductions.R_oeis_a016742_R2_H1_R1_H2_R1

/-!
Refine H2 at o = 1200.
-/

namespace OMA.R_oeis_a016742_R2_H1_R1_H2_R1_H2_R1

open Matrix OMA.S_oeis_a016742
open scoped Kronecker

def H1 : Prop :=
  ∀ o : ℕ, 600 < o → o ≤ 1200 → Odd o → ∃ H : Matrix (Fin ((2 * o) ^ 2)) (Fin ((2 * o) ^ 2)) ℤ, IsRegularHadamard H

def H2 : Prop :=
  ∀ o : ℕ, 1200 < o → Odd o → ∃ H : Matrix (Fin ((2 * o) ^ 2)) (Fin ((2 * o) ^ 2)) ℤ, IsRegularHadamard H

theorem main : H1 → H2 → OMA.R_oeis_a016742_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 o hlo
  by_cases h : o ≤ 1200
  · exact h1 o hlo h
  · exact h2 o (Nat.lt_of_not_ge h)

end OMA.R_oeis_a016742_R2_H1_R1_H2_R1_H2_R1
