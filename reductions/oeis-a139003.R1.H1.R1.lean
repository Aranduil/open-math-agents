import OMAReductions.R_oeis_a139003_R1

namespace OMA.R_oeis_a139003_R1_H1_R1

open OMA.S_oeis_a139003 (Step)

def H1 : Prop :=
  ∀ threshold : ℕ, threshold ≤ 1 → ∃ start : ℕ, threshold ≤ start ∧
    ∀ m : ℕ, start ≤ m → m ≤ 2 * start → Relation.ReflTransGen Step 3 m

def H2 : Prop :=
  ∀ threshold : ℕ, 2 ≤ threshold → ∃ start : ℕ, threshold ≤ start ∧
    ∀ m : ℕ, start ≤ m → m ≤ 2 * start → Relation.ReflTransGen Step 3 m

theorem main : H1 → H2 → OMA.R_oeis_a139003_R1.H1 := by
  intro h1 h2 threshold
  by_cases hle : threshold ≤ 1
  · exact h1 threshold hle
  · exact h2 threshold (by omega)

end OMA.R_oeis_a139003_R1_H1_R1
