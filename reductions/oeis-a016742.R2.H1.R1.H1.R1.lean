import OMAReductions.R_oeis_a016742_R2_H1_R1

/-!
Bisect H1 at o = 150.
-/

namespace OMA.R_oeis_a016742_R2_H1_R1_H1_R1

open Matrix OMA.S_oeis_a016742
open scoped Kronecker

def H1 : Prop :=
  ∀ o : ℕ, o ≤ 150 → Odd o → ∃ H : Matrix (Fin ((2 * o) ^ 2)) (Fin ((2 * o) ^ 2)) ℤ, IsRegularHadamard H

def H2 : Prop :=
  ∀ o : ℕ, 150 < o → o ≤ 300 → Odd o → ∃ H : Matrix (Fin ((2 * o) ^ 2)) (Fin ((2 * o) ^ 2)) ℤ, IsRegularHadamard H

theorem main : H1 → H2 → OMA.R_oeis_a016742_R2_H1_R1.H1 := by
  intro h1 h2 o hhi
  by_cases h : o ≤ 150
  · exact h1 o h
  · exact h2 o (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a016742_R2_H1_R1_H1_R1
