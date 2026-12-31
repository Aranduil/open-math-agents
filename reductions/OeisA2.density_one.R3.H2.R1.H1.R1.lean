import OMAReductions.R_OeisA2_density_one_R3_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_OeisA2_density_one_R3_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∃ C : ℕ, ∀ m : ℕ,
    ((k : ℤ) + 1) * |∑ j ∈ Finset.range m, (-1 : ℤ) ^
      ((Finset.range j).filter (fun i => OeisA2.a (i + 1) = 2)).card| ≤ (m : ℤ) + C

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ C : ℕ, ∀ m : ℕ,
    ((k : ℤ) + 1) * |∑ j ∈ Finset.range m, (-1 : ℤ) ^
      ((Finset.range j).filter (fun i => OeisA2.a (i + 1) = 2)).card| ≤ (m : ℤ) + C

theorem main : H1 → H2 → OMA.R_OeisA2_density_one_R3_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA2_density_one_R3_H2_R1_H1_R1
