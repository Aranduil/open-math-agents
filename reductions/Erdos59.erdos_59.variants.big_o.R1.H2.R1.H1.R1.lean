import OMAReductions.R_Erdos59_erdos_59_variants_big_o_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_Erdos59_erdos_59_variants_big_o_R1_H2_R1_H1_R1

open Filter SimpleGraph

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∀ (H : SimpleGraph (Fin k)), H.IsBipartite → ¬ H.IsAcyclic →
    (¬ ∃ α a A : ℝ, 0 < α ∧ 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ) ^ α ≤ (extremalNumber n H : ℝ) ∧ (extremalNumber n H : ℝ) ≤ A * (n : ℝ) ^ α) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (Erdos59.numFree H n : ℝ) ≤ (2 : ℝ) ^ (C * (extremalNumber n H : ℝ))

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∀ (H : SimpleGraph (Fin k)), H.IsBipartite → ¬ H.IsAcyclic →
    (¬ ∃ α a A : ℝ, 0 < α ∧ 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ) ^ α ≤ (extremalNumber n H : ℝ) ∧ (extremalNumber n H : ℝ) ≤ A * (n : ℝ) ^ α) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (Erdos59.numFree H n : ℝ) ≤ (2 : ℝ) ^ (C * (extremalNumber n H : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos59_erdos_59_variants_big_o_R1_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos59_erdos_59_variants_big_o_R1_H2_R1_H1_R1
