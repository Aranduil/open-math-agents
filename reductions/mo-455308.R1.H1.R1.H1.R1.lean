import OMAReductions.R_mo_455308_R1_H1_R1

/-!
Bisect H1 band (0, 300] at n = 150.
-/

namespace OMA.R_mo_455308_R1_H1_R1_H1_R1

open OMA.S_mo_455308 Set
open scoped ContDiff
open Set Filter
open scoped ContDiff Topology Matrix Pointwise
open OMA.S_mo_455308
open Function
open scoped NNReal
open Function ContinuousLinearMap
open ContinuousLinearMap
open ContinuousLinearMap InnerProductSpace Filter
open scoped InnerProductSpace ContDiff Topology
open MeasureTheory ContinuousLinearMap Set TopologicalSpace
open scoped Topology InnerProductSpace ContDiff ENNReal
open MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace ContDiff
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap Set TopologicalSpace
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace
open scoped Topology InnerProductSpace ContDiff ENNReal
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology ContDiff ENNReal
open Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace
open OMA.S_mo_455308 Set
open scoped ContDiff

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 150 → ∀ H : ∀ {E : Type} [PseudoMetricSpace E], Set (Point n × ℝ) → (Point n × ℝ → E) → Prop,
  (∀ (E : Type) [PseudoMetricSpace E] (Q : Set (Point n × ℝ)) (f : Point n × ℝ → E),
    H Q f ↔ ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Q, ∀ w ∈ Q,
      dist (f z) (f w) ≤ K * (dist z.1 w.1 ^ (1 / 2 : ℝ) + dist z.2 w.2 ^ (1 / 4 : ℝ))) →
  ∀ (U : Set (Point n)) (a b : ℝ), IsOpen U → Bornology.IsBounded U → SmoothBoundary U → a < b →
  ∀ (A : Coefficients n) (F : ScalarField n) (Q : Set (Point n × ℝ)), Q = closure U ×ˢ Icc a b →
  UniformlyParabolic A Q → (∀ i j, A.a i j = A.a j i) →
  (∀ i j, H Q (A.a i j)) → (∀ i, H Q (A.b i)) → H Q A.c → H Q F →
  (∀ x ∈ frontier U, F (x, a) = 0) →
  ∃ (v τ : ScalarField n) (g : Point n × ℝ → Point n →L[ℝ] ℝ)
    (h : Point n × ℝ → Point n →L[ℝ] Point n →L[ℝ] ℝ),
    H Q v ∧ H Q g ∧ H Q h ∧ H Q τ ∧
    (∀ z ∈ Q, HasFDerivWithinAt (fun x => v (x, z.2)) (g z) (closure U) z.1 ∧
      HasFDerivWithinAt (fun x => g (x, z.2)) (h z) (closure U) z.1 ∧
      HasDerivWithinAt (fun t => v (z.1, t)) (τ z) (Icc a b) z.2 ∧
      τ z + (-(∑ i, ∑ j, A.a i j z * h z (Pi.single j 1) (Pi.single i 1)) +
        (∑ i, A.b i z * g z (Pi.single i 1)) + A.c z * v z) = F z) ∧
    (∀ x ∈ frontier U, ∀ t ∈ Icc a b, v (x, t) = 0) ∧ ∀ x ∈ closure U, v (x, a) = 0

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ H : ∀ {E : Type} [PseudoMetricSpace E], Set (Point n × ℝ) → (Point n × ℝ → E) → Prop,
  (∀ (E : Type) [PseudoMetricSpace E] (Q : Set (Point n × ℝ)) (f : Point n × ℝ → E),
    H Q f ↔ ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Q, ∀ w ∈ Q,
      dist (f z) (f w) ≤ K * (dist z.1 w.1 ^ (1 / 2 : ℝ) + dist z.2 w.2 ^ (1 / 4 : ℝ))) →
  ∀ (U : Set (Point n)) (a b : ℝ), IsOpen U → Bornology.IsBounded U → SmoothBoundary U → a < b →
  ∀ (A : Coefficients n) (F : ScalarField n) (Q : Set (Point n × ℝ)), Q = closure U ×ˢ Icc a b →
  UniformlyParabolic A Q → (∀ i j, A.a i j = A.a j i) →
  (∀ i j, H Q (A.a i j)) → (∀ i, H Q (A.b i)) → H Q A.c → H Q F →
  (∀ x ∈ frontier U, F (x, a) = 0) →
  ∃ (v τ : ScalarField n) (g : Point n × ℝ → Point n →L[ℝ] ℝ)
    (h : Point n × ℝ → Point n →L[ℝ] Point n →L[ℝ] ℝ),
    H Q v ∧ H Q g ∧ H Q h ∧ H Q τ ∧
    (∀ z ∈ Q, HasFDerivWithinAt (fun x => v (x, z.2)) (g z) (closure U) z.1 ∧
      HasFDerivWithinAt (fun x => g (x, z.2)) (h z) (closure U) z.1 ∧
      HasDerivWithinAt (fun t => v (z.1, t)) (τ z) (Icc a b) z.2 ∧
      τ z + (-(∑ i, ∑ j, A.a i j z * h z (Pi.single j 1) (Pi.single i 1)) +
        (∑ i, A.b i z * g z (Pi.single i 1)) + A.c z * v z) = F z) ∧
    (∀ x ∈ frontier U, ∀ t ∈ Icc a b, v (x, t) = 0) ∧ ∀ x ∈ closure U, v (x, a) = 0

theorem main : H1 → H2 → OMA.R_mo_455308_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 150
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_455308_R1_H1_R1_H1_R1
