import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R3_H3_R1_H2_R1

/-!
Bisect H1 band [7, 307] at k = 157.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R3_H3_R1_H2_R1_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → k ≤ 157 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, q.Prime →
    ∀ E : Finset (ZMod q),
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E) →
      (E.card : ℝ) ≤ C * (q : ℝ) / Real.log (q : ℝ) ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 157 < k → k ≤ 307 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, q.Prime →
    ∀ E : Finset (ZMod q),
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E) →
      (E.card : ℝ) ≤ C * (q : ℝ) / Real.log (q : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 157
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R3_H3_R1_H2_R1_H1_R1
