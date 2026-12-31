import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at K = 450.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ K : ℕ, 300 < K → K ≤ 450 → ∃ k : ℕ, K ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p), (0 : ZMod p) ∈ E → (1 : ZMod p) ∈ E →
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + 3 * ε)

def H2 : Prop :=
  ∀ K : ℕ, 450 < K → K ≤ 600 → ∃ k : ℕ, K ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p), (0 : ZMod p) ∈ E → (1 : ZMod p) ∈ E →
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + 3 * ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 K hlo hhi
  by_cases h : K ≤ 450
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1
