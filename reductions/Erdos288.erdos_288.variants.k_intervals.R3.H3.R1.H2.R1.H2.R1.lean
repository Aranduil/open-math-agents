import OMAReductions.R_Erdos288_erdos_288_variants_k_intervals_R3_H3_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_Erdos288_erdos_288_variants_k_intervals_R3_H3_R1_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 600 < k → k ≤ 1200 → Set.Finite { I : Fin k → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2) ∧ (∃ j, (I j).1 < (I j).2) ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ m ∈ Set.Icc (I j).1 (I j).2, (m⁻¹ : ℚ)) = n }

def H2 : Prop :=
  ∀ k : ℕ, 1200 < k → Set.Finite { I : Fin k → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2) ∧ (∃ j, (I j).1 < (I j).2) ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ m ∈ Set.Icc (I j).1 (I j).2, (m⁻¹ : ℚ)) = n }

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_variants_k_intervals_R3_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1200
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos288_erdos_288_variants_k_intervals_R3_H3_R1_H2_R1_H2_R1
