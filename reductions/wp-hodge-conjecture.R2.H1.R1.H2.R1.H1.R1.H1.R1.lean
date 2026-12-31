import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1_H1_R1_H1_R1

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open Set
open scoped ENNReal BigOperators
open MvPolynomial Cardinal
open Topology Filter
open MvPolynomial

def H1 : Prop :=
  ∀ n d : ℕ, n ≤ 150 → ∀ (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k + 2 ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ¬ (∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  ¬ (∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c) →
  ¬ (∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
      (u₀ : HChartSpace d),
      HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ChainIn (X ∩ V) c) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ F : Subfield ℂ, Countable F ∧
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) → L c ≠ 0 →
      ∃ a : Chain (2*k) (HSpace n), ChainIn X a ∧ IsCycle a ∧ L a ≠ 0 ∧
        ∀ s, a s ≠ 0 → ∀ x, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = s x ∧
          ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
            ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)

def H2 : Prop :=
  ∀ n d : ℕ, 150 < n → n ≤ 300 → ∀ (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k + 2 ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ¬ (∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  ¬ (∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c) →
  ¬ (∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
      (u₀ : HChartSpace d),
      HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ChainIn (X ∩ V) c) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ F : Subfield ℂ, Countable F ∧
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) → L c ≠ 0 →
      ∃ a : Chain (2*k) (HSpace n), ChainIn X a ∧ IsCycle a ∧ L a ≠ 0 ∧
        ∀ s, a s ≠ 0 → ∀ x, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = s x ∧
          ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
            ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n d hhi
  by_cases h : n ≤ 150
  · exact h1 n d h
  · exact h2 n d (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1_H1_R1_H1_R1
