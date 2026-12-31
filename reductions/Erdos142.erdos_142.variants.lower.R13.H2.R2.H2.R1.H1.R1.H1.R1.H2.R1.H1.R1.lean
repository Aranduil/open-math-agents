import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → k % 5 ≤ 1 → ∀ᶠ j : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.range (4 * 4 ^ j) → 4 ^ j ≤ j ^ 3 * A.card →
      A.card < ((A ×ˢ Finset.range (4 * 4 ^ j)).filter (fun p =>
        ∀ i < k, (p.1 + i * p.2) % (4 * 4 ^ j) ∈ A)).card

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → k % 5 ≤ 1 → ∀ᶠ j : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.range (4 * 4 ^ j) → 4 ^ j ≤ j ^ 3 * A.card →
      A.card < ((A ×ˢ Finset.range (4 * 4 ^ j)).filter (fun p =>
        ∀ i < k, (p.1 + i * p.2) % (4 * 4 ^ j) ∈ A)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
