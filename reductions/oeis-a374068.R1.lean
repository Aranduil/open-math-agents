import OMAStatements.S_oeis_a374068
import Mathlib

/-!
A single integer product rules out competitors even when their permanent has
not been evaluated. Every off-diagonal position occurs equally often in the
derangement expansion, so arithmetic-geometric mean gives H1. H2 retains
only assignments whose off-diagonal product falls below that certificate.
-/
namespace OMA.R_oeis_a374068_R1
open Finset OMA.S_oeis_a374068

def H1 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), 0 < n →
    Nat.card (derangements (Fin (n+1))) ^ n *
      (∏ i, ∏ j ∈ univ.erase i, toeplitz n σ j i) ≤ (toeplitz n σ).permanent ^ n

def H2 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), 0 < n →
    Nat.card (derangements (Fin (n+1))) ^ n *
      (∏ i, ∏ j ∈ univ.erase i, toeplitz n σ j i) < (toeplitz n (Equiv.refl _)).permanent ^ n →
    (toeplitz n (Equiv.refl _)).permanent ≤ (toeplitz n σ).permanent

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374068.main := by
  intro h₁ h₂ n σ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim σ (Equiv.refl _)]
  · by_cases h : Nat.card (derangements (Fin (n+1))) ^ n *
          (∏ i, ∏ j ∈ univ.erase i, toeplitz n σ j i) <
          (toeplitz n (Equiv.refl _)).permanent ^ n
    · exact h₂ n σ hn h
    · exact (Nat.pow_le_pow_iff_left (by omega : n ≠ 0)).mp
        ((le_of_not_gt h).trans (h₁ n σ hn))
end OMA.R_oeis_a374068_R1
