import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → k % 3 = 0 → ∀ᶠ N : ℕ in atTop,
    ∀ (U : Finset ℕ) (g : ℕ → ℕ), (U.card : ℝ) ≤ 8 * (log N) ^ 3 →
      (∀ x < 2 * N, g x ∈ U) →
      ∃ b s : ℕ, 0 < s ∧ s < 2 * N ∧
        ∀ j < k, g ((b + j * s) % (2 * N)) = g (b % (2 * N))

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → k % 3 = 0 → ∀ᶠ N : ℕ in atTop,
    ∀ (U : Finset ℕ) (g : ℕ → ℕ), (U.card : ℝ) ≤ 8 * (log N) ^ 3 →
      (∀ x < 2 * N, g x ∈ U) →
      ∃ b s : ℕ, 0 < s ∧ s < 2 * N ∧
        ∀ j < k, g ((b + j * s) % (2 * N)) = g (b % (2 * N))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
