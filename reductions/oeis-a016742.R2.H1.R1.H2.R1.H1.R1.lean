import OMAReductions.R_oeis_a016742_R2_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at o = 450.
-/

namespace OMA.R_oeis_a016742_R2_H1_R1_H2_R1_H1_R1

open Matrix OMA.S_oeis_a016742
open scoped Kronecker

def H1 : Prop :=
  ∀ o : ℕ, 300 < o → o ≤ 450 → Odd o → ∃ H : Matrix (Fin ((2 * o) ^ 2)) (Fin ((2 * o) ^ 2)) ℤ, IsRegularHadamard H

def H2 : Prop :=
  ∀ o : ℕ, 450 < o → o ≤ 600 → Odd o → ∃ H : Matrix (Fin ((2 * o) ^ 2)) (Fin ((2 * o) ^ 2)) ℤ, IsRegularHadamard H

theorem main : H1 → H2 → OMA.R_oeis_a016742_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 o hlo hhi
  by_cases h : o ≤ 450
  · exact h1 o hlo h
  · exact h2 o (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a016742_R2_H1_R1_H2_R1_H1_R1
