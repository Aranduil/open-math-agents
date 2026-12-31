import OMAReductions.R_oeis_a077038_R2

/-!
Split H2 at d = 300.
-/

namespace OMA.R_oeis_a077038_R2_H2_R1

open OMA.S_oeis_a077038

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → Even d → 4 < d → {n : ℕ | 2 ≤ n ∧ IsLeast (gapsAtCube n) d}.Infinite

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → Even d → 4 < d → {n : ℕ | 2 ≤ n ∧ IsLeast (gapsAtCube n) d}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a077038_R2.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_oeis_a077038_R2_H2_R1
