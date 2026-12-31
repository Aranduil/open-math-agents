import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R2_H1_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → (k % 7 = 5 ∨ k % 7 = 6) →
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ N : ℕ, ∀ A : Finset ℕ,
      A ⊆ Finset.range N →
      D * (N + 1 : ℝ) < A.card * log ((N : ℝ) + 2) ^ (1 + δ) →
      (N + 1) * (Nat.sqrt N + 1) ≤
        (((Finset.range N).product (Finset.range N)).filter
          (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → (k % 7 = 5 ∨ k % 7 = 6) →
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ N : ℕ, ∀ A : Finset ℕ,
      A ⊆ Finset.range N →
      D * (N + 1 : ℝ) < A.card * log ((N : ℝ) + 2) ^ (1 + δ) →
      (N + 1) * (Nat.sqrt N + 1) ≤
        (((Finset.range N).product (Finset.range N)).filter
          (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1
