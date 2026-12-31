import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1220.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Filter Real
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ k : ℕ, 610 < k → k ≤ 1220 → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (p : ℕ) [Fact p.Prime], k ≤ p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x| ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        δ ^ 2 ^ (k - 1) ≤
          𝔼 x : ZMod p, 𝔼 h : Fin (k - 1) → ZMod p,
            ∏ w : Fin (k - 1) → Bool,
              f (x + ∑ j : Fin (k - 1), if w j then h j else 0) →
        ∃ a d : ZMod p, d ≠ 0 ∧ ∃ M : ℕ, 1 ≤ M ∧ M ≤ p ∧
          ⌈(p : ℝ) ^ (δ ^ C₁) / 2⌉₊ ≤ M ∧
          ∃ φ : Polynomial ℝ, φ.natDegree ≤ k - 2 ∧
            δ ^ C₂ * (M : ℝ) ≤
              ‖∑ j ∈ Finset.range M,
                (Complex.ofReal (f (a + (j : ZMod p) * d)) *
                  Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (φ.eval (j : ℝ))))‖

def H2 : Prop :=
  ∀ k : ℕ, 1220 < k → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (p : ℕ) [Fact p.Prime], k ≤ p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x| ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        δ ^ 2 ^ (k - 1) ≤
          𝔼 x : ZMod p, 𝔼 h : Fin (k - 1) → ZMod p,
            ∏ w : Fin (k - 1) → Bool,
              f (x + ∑ j : Fin (k - 1), if w j then h j else 0) →
        ∃ a d : ZMod p, d ≠ 0 ∧ ∃ M : ℕ, 1 ≤ M ∧ M ≤ p ∧
          ⌈(p : ℝ) ^ (δ ^ C₁) / 2⌉₊ ≤ M ∧
          ∃ φ : Polynomial ℝ, φ.natDegree ≤ k - 2 ∧
            δ ^ C₂ * (M : ℝ) ≤
              ‖∑ j ∈ Finset.range M,
                (Complex.ofReal (f (a + (j : ZMod p) * d)) *
                  Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (φ.eval (j : ℝ))))‖

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1220
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1
