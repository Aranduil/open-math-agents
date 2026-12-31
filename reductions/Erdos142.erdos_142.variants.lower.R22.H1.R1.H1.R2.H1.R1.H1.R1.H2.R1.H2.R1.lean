import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ m N : ℕ, 1 ≤ m → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      N * exp (-(m : ℝ)) ≤ S.card →
        (N : ℝ) ^ 2 * exp (-(C * (m : ℝ) ^ D)) ≤
          (((S ×ˢ Finset.range (N + 1)).filter
            (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ S)).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ m N : ℕ, 1 ≤ m → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      N * exp (-(m : ℝ)) ≤ S.card →
        (N : ℝ) ^ 2 * exp (-(C * (m : ℝ) ^ D)) ≤
          (((S ×ˢ Finset.range (N + 1)).filter
            (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1
