import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 at L = 150.
-/

namespace OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 150 → ∀ [NeZero L], L % 2 = 0 →
    ∀ (χ : AddChar (ZMod L) ℂ), (∀ z : ℤ, χ (z : ZMod L) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (L : ℂ))) →
    ∀ (A B : Finset (ZMod L)), 3 ≤ A.card → 4 ≤ B.card →
      (∀ z : ZMod L, ∃! p : A × B, p.1.1 + p.2.1 = z) →
      ∀ T : Finset ℕ, 2 ≤ T.card →
        (∀ s ∈ T, IsPrimePow s ∧ s ∣ L) → Set.InjOn Nat.minFac T →
        (∀ k : ZMod L, addOrderOf k ∈ T → ∑ b ∈ B, χ (k * b) = 0) →
        ∀ k : ZMod L, addOrderOf k = (∏ s ∈ T, s) → ∑ b ∈ B, χ (k * b) = 0

def H2 : Prop :=
  ∀ L : ℕ, 150 < L → L ≤ 300 → ∀ [NeZero L], L % 2 = 0 →
    ∀ (χ : AddChar (ZMod L) ℂ), (∀ z : ℤ, χ (z : ZMod L) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (L : ℂ))) →
    ∀ (A B : Finset (ZMod L)), 3 ≤ A.card → 4 ≤ B.card →
      (∀ z : ZMod L, ∃! p : A × B, p.1.1 + p.2.1 = z) →
      ∀ T : Finset ℕ, 2 ≤ T.card →
        (∀ s ∈ T, IsPrimePow s ∧ s ∣ L) → Set.InjOn Nat.minFac T →
        (∀ k : ZMod L, addOrderOf k ∈ T → ∑ b ∈ B, χ (k * b) = 0) →
        ∀ k : ZMod L, addOrderOf k = (∏ s ∈ T, s) → ∑ b ∈ B, χ (k * b) = 0

theorem main : H1 → H2 → OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 L hhi
  by_cases h : L ≤ 150
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h) hhi

end OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H2_R1_H2_R1_H1_R1
