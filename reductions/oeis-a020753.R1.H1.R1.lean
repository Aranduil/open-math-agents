import OMAReductions.R_oeis_a020753_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a020753_R1_H1_R1

open OMA.S_oeis_a020753 Filter Topology
open scoped Classical in
open scoped Classical in
open scoped Classical in

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∀ᶠ n : ℕ in atTop,
    1 - 1 / ((k : ℝ) + 1) ≤ (a n : ℝ) / (Real.log (lowEnd n) / 2)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∀ᶠ n : ℕ in atTop,
    1 - 1 / ((k : ℝ) + 1) ≤ (a n : ℝ) / (Real.log (lowEnd n) / 2)

theorem main : H1 → H2 → OMA.R_oeis_a020753_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a020753_R1_H1_R1
