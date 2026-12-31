import OMAReductions.R_Erdos288_erdos_288_variants_k_intervals_R3_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_Erdos288_erdos_288_variants_k_intervals_R3_H3_R1_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 450 → Set.Finite { I : Fin k → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2) ∧ (∃ j, (I j).1 < (I j).2) ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ m ∈ Set.Icc (I j).1 (I j).2, (m⁻¹ : ℚ)) = n }

def H2 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 600 → Set.Finite { I : Fin k → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2) ∧ (∃ j, (I j).1 < (I j).2) ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ m ∈ Set.Icc (I j).1 (I j).2, (m⁻¹ : ℚ)) = n }

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_variants_k_intervals_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos288_erdos_288_variants_k_intervals_R3_H3_R1_H2_R1_H1_R1
