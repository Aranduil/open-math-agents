import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2_H2_R1_H2_R1

/-!
Bisect H1 band [4, 304] at k = 154.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2_H2_R1_H2_R1_H1_R1

open Erdos142 Filter

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 154 → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ)

def H2 : Prop :=
  ∀ k : ℕ, 154 < k → k ≤ 304 → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 154
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2_H2_R1_H2_R1_H1_R1
