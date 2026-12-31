import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R3_H3_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R3_H3_R1_H2_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 1 < A ∧
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) / (p : ℝ) ≤ C * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 1 < A ∧
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) / (p : ℝ) ≤ C * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R3_H3_R1_H2_R1_H1_R1
