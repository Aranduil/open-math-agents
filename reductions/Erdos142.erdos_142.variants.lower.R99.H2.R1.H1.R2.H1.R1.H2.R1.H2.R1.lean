import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2_H1_R1_H2_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → 4 ≤ k % 7 → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (j r : ℕ) (f : ℕ → Fin r),
      (∀ i, {n : ℕ | n < 2 ^ j ∧ f n = i}.IsAPOfLengthFree k) →
      ((j : ℝ) + 1) ^ 4 ≤ B * r

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → 4 ≤ k % 7 → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (j r : ℕ) (f : ℕ → Fin r),
      (∀ i, {n : ℕ | n < 2 ^ j ∧ f n = i}.IsAPOfLengthFree k) →
      ((j : ℝ) + 1) ^ 4 ≤ B * r

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2_H1_R1_H2_R1_H2_R1
