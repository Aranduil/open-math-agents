import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ m N : ℕ, 1 ≤ m → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      N * exp (-(m : ℝ)) ≤ S.card →
        (N : ℝ) ^ 2 * exp (-(C * (m : ℝ) ^ D)) ≤
          (((S ×ˢ Finset.range (N + 1)).filter
            (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ S)).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ m N : ℕ, 1 ≤ m → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      N * exp (-(m : ℝ)) ≤ S.card →
        (N : ℝ) ^ 2 * exp (-(C * (m : ℝ) ^ D)) ≤
          (((S ×ˢ Finset.range (N + 1)).filter
            (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1
