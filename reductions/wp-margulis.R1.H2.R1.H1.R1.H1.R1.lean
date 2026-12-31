import OMAReductions.R_wp_margulis_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_wp_margulis_R1_H2_R1_H1_R1_H1_R1

open MeasureTheory TopologicalSpace OMA.S_wp_margulis
open scoped ENNReal

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → 4 ≤ k →
    ∀ μ : @Measure (LatticeSpace k) (borel (LatticeSpace k)),
    @IsProbabilityMeasure (LatticeSpace k) (borel _) μ →
    (∀ a : SL k, IsPositiveDiagonal a → LeftInvariant μ a) →
    CartanErgodic μ →
    (∀ S : Set (LatticeSpace k), S.Countable → μ S = 0) →
    ∃ (L : Subgroup (SL k)) (x : LatticeSpace k),
      IsClosed (L : Set (SL k)) ∧ IsConnected (L : Set (SL k)) ∧
      (∀ a : SL k, IsPositiveDiagonal a → a ∈ L) ∧
      {y : LatticeSpace k | ∃ g ∈ L, g • x = y} = @Measure.support _ _ (borel (LatticeSpace k)) μ ∧
      L.toSubmonoid ≤ Submonoid.closure {u : SL k | IsPositiveDiagonal u ∨
        ∃ f : ℝ → SL k, (∀ t, f t ∈ L) ∧
          ∀ s t : ℝ, s < t → ∃ a b : SL k,
            IsPositiveDiagonal a ∧ IsPositiveDiagonal b ∧ f t = f s * a * u * b}

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → 4 ≤ k →
    ∀ μ : @Measure (LatticeSpace k) (borel (LatticeSpace k)),
    @IsProbabilityMeasure (LatticeSpace k) (borel _) μ →
    (∀ a : SL k, IsPositiveDiagonal a → LeftInvariant μ a) →
    CartanErgodic μ →
    (∀ S : Set (LatticeSpace k), S.Countable → μ S = 0) →
    ∃ (L : Subgroup (SL k)) (x : LatticeSpace k),
      IsClosed (L : Set (SL k)) ∧ IsConnected (L : Set (SL k)) ∧
      (∀ a : SL k, IsPositiveDiagonal a → a ∈ L) ∧
      {y : LatticeSpace k | ∃ g ∈ L, g • x = y} = @Measure.support _ _ (borel (LatticeSpace k)) μ ∧
      L.toSubmonoid ≤ Submonoid.closure {u : SL k | IsPositiveDiagonal u ∨
        ∃ f : ℝ → SL k, (∀ t, f t ∈ L) ∧
          ∀ s t : ℝ, s < t → ∃ a b : SL k,
            IsPositiveDiagonal a ∧ IsPositiveDiagonal b ∧ f t = f s * a * u * b}

theorem main : H1 → H2 → OMA.R_wp_margulis_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_margulis_R1_H2_R1_H1_R1_H1_R1
