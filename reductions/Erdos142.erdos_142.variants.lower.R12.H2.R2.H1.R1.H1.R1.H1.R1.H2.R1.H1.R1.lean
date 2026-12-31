import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → ∃ B : ℕ, ∀ N r : ℕ, 0 < N → 0 < r →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → N ≤ r * S.card →
      ∃ P : Finset (ℕ × ℕ),
        (N : ℝ)^2 ≤ exp (B * (1 + log (r : ℝ))^B) * P.card ∧
        ∀ p ∈ P, p.1 ∈ S ∧ ∀ i < k, p.1 + i * p.2 ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → ∃ B : ℕ, ∀ N r : ℕ, 0 < N → 0 < r →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → N ≤ r * S.card →
      ∃ P : Finset (ℕ × ℕ),
        (N : ℝ)^2 ≤ exp (B * (1 + log (r : ℝ))^B) * P.card ∧
        ∀ p ∈ P, p.1 ∈ S ∧ ∀ i < k, p.1 + i * p.2 ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
