import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → k % 7 ≤ 3 → ∃ C : ℝ, ∀ A : Finset ℕ,
    (A : Set ℕ).IsAPOfLengthFree k → ∑ n ∈ A, log (n : ℝ) ^ 3 / n ≤ C

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → k % 7 ≤ 3 → ∃ C : ℝ, ∀ A : Finset ℕ,
    (A : Set ℕ).IsAPOfLengthFree k → ∑ n ∈ A, log (n : ℝ) ^ 3 / n ≤ C

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
