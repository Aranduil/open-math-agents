import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1220.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1

open Finset BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 610 < k → k ≤ 1220 → ∀ (P : ℕ) [Fact P.Prime], k ≤ P →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 → ∀ f : ZMod P → ℝ, (∀ x, |f x| ≤ 1) →
      (P : ℝ) ^ k * δ ^ (2 ^ (k - 1)) ≤
        ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
          ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j) →
      (∃ a : ZMod P, δ ^ (2 ^ (k - 1)) ≤ |f a|) ∧
      (∃ T : Finset (ZMod P), (P : ℝ) * δ ^ (2 ^ (k - 1)) / 2 ≤ (T.card : ℝ) ∧
        ∀ t ∈ T, (P : ℝ) ^ (k - 1) * δ ^ (2 ^ (k - 1)) / 2 ≤
          ∑ x : ZMod P, ∑ h : Fin (k - 2) → ZMod P,
            ∏ ω : Finset (Fin (k - 2)), (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + t)))

def H2 : Prop :=
  ∀ k : ℕ, 1220 < k → ∀ (P : ℕ) [Fact P.Prime], k ≤ P →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 → ∀ f : ZMod P → ℝ, (∀ x, |f x| ≤ 1) →
      (P : ℝ) ^ k * δ ^ (2 ^ (k - 1)) ≤
        ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
          ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j) →
      (∃ a : ZMod P, δ ^ (2 ^ (k - 1)) ≤ |f a|) ∧
      (∃ T : Finset (ZMod P), (P : ℝ) * δ ^ (2 ^ (k - 1)) / 2 ≤ (T.card : ℝ) ∧
        ∀ t ∈ T, (P : ℝ) ^ (k - 1) * δ ^ (2 ^ (k - 1)) / 2 ≤
          ∑ x : ZMod P, ∑ h : Fin (k - 2) → ZMod P,
            ∏ ω : Finset (Fin (k - 2)), (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + t)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1220
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1
