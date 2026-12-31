import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → k % 2 = 0 → ∃ B : ℝ, ∀ (j : ℕ) (S : Finset ℕ),
    S ⊆ Finset.range (2 ^ (j + 2)) →
    B * (2 : ℝ) ^ j < (S.card : ℝ) * ((j : ℝ) + 1) ^ 2 →
    2 * S.card ≤ ((S ×ˢ Finset.range (2 ^ (j + 2))).filter
      (fun p => ∀ i ∈ Finset.range k, (p.1 + i * p.2) % (2 ^ (j + 2)) ∈ S)).card

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → k % 2 = 0 → ∃ B : ℝ, ∀ (j : ℕ) (S : Finset ℕ),
    S ⊆ Finset.range (2 ^ (j + 2)) →
    B * (2 : ℝ) ^ j < (S.card : ℝ) * ((j : ℝ) + 1) ^ 2 →
    2 * S.card ≤ ((S ×ˢ Finset.range (2 ^ (j + 2))).filter
      (fun p => ∀ i ∈ Finset.range k, (p.1 + i * p.2) % (2 ^ (j + 2)) ∈ S)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
