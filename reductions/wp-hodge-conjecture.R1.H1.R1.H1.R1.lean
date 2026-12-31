import OMAReductions.R_wp_hodge_conjecture_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_wp_hodge_conjecture_R1_H1_R1_H1_R1

open OMA.S_wp_hodge_conjecture
open MeasureTheory
open scoped BigOperators

def H1 : Prop :=
  ∀ n d : ℕ, n ≤ 150 → ∀ (X : Set (HSpace n)), SmoothProj n d X → 2 ≤ d →
  ∀ c : Chain (2 * (d - 1)) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * (d - 1)), OffDiagonalTest X d (d - 1) ω → period ω c = 0) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (d - 1) Y ∧
    ∃ a : Chain (2 * (d - 1)) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * (d - 1) + 1) (HSpace n), ChainIn X b ∧ boundary (2 * (d - 1)) b = c - a

def H2 : Prop :=
  ∀ n d : ℕ, 150 < n → n ≤ 300 → ∀ (X : Set (HSpace n)), SmoothProj n d X → 2 ≤ d →
  ∀ c : Chain (2 * (d - 1)) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * (d - 1)), OffDiagonalTest X d (d - 1) ω → period ω c = 0) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (d - 1) Y ∧
    ∃ a : Chain (2 * (d - 1)) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * (d - 1) + 1) (HSpace n), ChainIn X b ∧ boundary (2 * (d - 1)) b = c - a

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H1_R1.H1 := by
  intro h1 h2 n d hhi
  by_cases h : n ≤ 150
  · exact h1 n d h
  · exact h2 n d (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_hodge_conjecture_R1_H1_R1_H1_R1
