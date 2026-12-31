import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (305, 610] at k = 457.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 457 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5

def H2 : Prop :=
  ∀ k : ℕ, 457 < k → k ≤ 610 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 457
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
