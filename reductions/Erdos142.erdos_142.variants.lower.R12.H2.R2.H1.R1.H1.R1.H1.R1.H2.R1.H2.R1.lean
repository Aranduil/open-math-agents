import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1216.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 608 < k → k ≤ 1216 → ∃ B : ℕ, ∀ N r : ℕ, 0 < N → 0 < r →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → N ≤ r * S.card →
      ∃ P : Finset (ℕ × ℕ),
        (N : ℝ)^2 ≤ exp (B * (1 + log (r : ℝ))^B) * P.card ∧
        ∀ p ∈ P, p.1 ∈ S ∧ ∀ i < k, p.1 + i * p.2 ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 1216 < k → ∃ B : ℕ, ∀ N r : ℕ, 0 < N → 0 < r →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → N ≤ r * S.card →
      ∃ P : Finset (ℕ × ℕ),
        (N : ℝ)^2 ≤ exp (B * (1 + log (r : ℝ))^B) * P.card ∧
        ∀ p ∈ P, p.1 ∈ S ∧ ∀ i < k, p.1 + i * p.2 ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1216
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
