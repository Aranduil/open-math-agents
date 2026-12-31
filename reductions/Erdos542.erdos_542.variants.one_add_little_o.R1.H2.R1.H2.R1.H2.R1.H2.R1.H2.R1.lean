import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at s = 1236.
-/

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ s : ℕ, 618 < s → s ≤ 1236 → ¬ s.Prime → ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → s ∈ A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

def H2 : Prop :=
  ∀ s : ℕ, 1236 < s → ¬ s.Prime → ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → s ∈ A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 s hlo
  by_cases h : s ≤ 1236
  · exact h1 s hlo h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
