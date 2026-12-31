import OMAReductions.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/MeasureTheory/Falconer (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 proof block B02 H1: F03)
-/
section
open scoped Classical BigOperators
variable [_c0 : FalcCut0] [_c1 : FalcCut1]
section
open MeasureTheory Set Filter Real
open OAI.Falconer OAI.PlanarFalconer OAI.Falconer.Regularization
namespace OAI.Falconer
@[simp] theorem rowPoint_zero (y x : ℝ) : rowPoint y x 0 = y := rfl
@[simp] theorem rowPoint_one (y x : ℝ) : rowPoint y x 1 = x := rfl
@[simp] theorem slopePoint_zero (m : ℝ) : slopePoint m 0 = m := rfl
@[simp] theorem slopePoint_one (m : ℝ) : slopePoint m 1 = 0 := rfl
@[simp] theorem verticalQuarter_zero (p : Space 2) : verticalQuarter p 0 = p 0 := rfl
@[simp] theorem verticalQuarter_one (p : Space 2) : verticalQuarter p 1 = p 1/4 := rfl
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem exists_equal_size_tube_pencils : ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → ∀ {M : ℕ}, (∀ x ∈ P, (T x).Nonempty) → (∀ x ∈ P, (T x).card ≤ M) → ∃ (k : ℕ) (Q : Finset (OAI.Falconer.Space (2 : ℕ))) (U : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), Q.Nonempty ∧ Q ⊆ P ∧ (↑P.card : ℝ) ≤ (↑(Nat.log (2 : ℕ) M + (1 : ℕ)) : ℝ) * (↑Q.card : ℝ) ∧ ∀ x ∈ Q, U x ⊆ T x ∧ (U x).card = (2 : ℕ) ^ k ∧ (T x).card ≤ (2 : ℕ) * (U x).card := _c0.t76
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem finiteSeparatedAt_subset : ∀ {δ : ℝ} {P S : Finset (OAI.Falconer.Space (2 : ℕ))}, S ⊆ P → OAI.Falconer.FiniteSeparatedAt δ P → OAI.Falconer.FiniteSeparatedAt δ S := _c0.t79
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem finite_ball_bound_card_lower : ∀ {δ s K : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))}, (0 : ℝ) < δ → δ ≤ (1 : ℝ) → P.Nonempty → OAI.Falconer.NormalizedFiniteBallBound δ s K P → (1 : ℝ) ≤ K * δ ^ s * (↑P.card : ℝ) := _c0.t80
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalized_finite_ball_bound_subset : ∀ {δ s K C : ℝ} {P S : Finset (OAI.Falconer.Space (2 : ℕ))}, (0 : ℝ) ≤ δ → (0 : ℝ) ≤ K → S ⊆ P → (↑P.card : ℝ) ≤ C * (↑S.card : ℝ) → OAI.Falconer.NormalizedFiniteBallBound δ s K P → OAI.Falconer.NormalizedFiniteBallBound δ s (K * C) S := _c0.t100
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem planar_dist_le_coordinate_sum : ∀ (x y : OAI.Falconer.Space (2 : ℕ)), Dist.dist x y ≤ |x.ofLp (0 : Fin (2 : ℕ)) - y.ofLp (0 : Fin (2 : ℕ))| + |x.ofLp (1 : Fin (2 : ℕ)) - y.ofLp (1 : Fin (2 : ℕ))| := _c0.t113
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem regularized_potential_frostman : ∀ {X : Type 0} [inst : PseudoMetricSpace X] [inst_1 : MeasurableSpace X] [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X) (x : X) {K s q : ℝ}, (0 : ℝ) ≤ K → (0 : ℝ) ≤ s → s < q → ∀ (g k : ℕ), (∀ n ≤ g + k, (μ : Set X → ENNReal) (Metric.ball x ((1 : ℝ) / (2 : ℝ) ^ n)) ≤ ENNReal.ofReal (K * ((1 : ℝ) / (2 : ℝ) ^ n) ^ q)) → ∫⁻ (y : X) in Metric.ball x ((1 : ℝ) / (2 : ℝ) ^ g), ENNReal.ofReal (((1 : ℝ) / (Dist.dist x y + (1 : ℝ) / (2 : ℝ) ^ (g + k))) ^ s) ∂μ ≤ ENNReal.ofReal (K * ((2 : ℝ) ^ g) ^ (s - q) * ((1 : ℝ) + (2 : ℝ) ^ s / ((1 : ℝ) - (2 : ℝ) ^ (s - q)))) := _c0.t129
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem regularized_potential_global : ∀ {X : Type 0} [inst : PseudoMetricSpace X] [inst_1 : MeasurableSpace X] [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X) (x : X) {K s q : ℝ}, (0 : ℝ) ≤ K → (0 : ℝ) ≤ s → s < q → ∀ (k : ℕ), (μ : Set X → ENNReal) Set.univ ≤ (1 : ENNReal) → (∀ n ≤ k, (μ : Set X → ENNReal) (Metric.ball x ((1 : ℝ) / (2 : ℝ) ^ n)) ≤ ENNReal.ofReal (K * ((1 : ℝ) / (2 : ℝ) ^ n) ^ q)) → ∫⁻ (y : X), ENNReal.ofReal (((1 : ℝ) / (Dist.dist x y + (1 : ℝ) / (2 : ℝ) ^ k)) ^ s) ∂μ ≤ ENNReal.ofReal (K * ((1 : ℝ) + (2 : ℝ) ^ s / ((1 : ℝ) - (2 : ℝ) ^ (s - q)))) + (1 : ENNReal) := _c0.t130
end OAI.Falconer
namespace OAI.PlanarFalconer.DyadicSquare
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descendant_side : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (p : List (Bool × Bool)), (Q.descendant p).side = Q.side / (2 : ℝ) ^ p.length := _c0.t151
end OAI.PlanarFalconer.DyadicSquare
namespace OAI.PlanarFalconer.DyadicSquare
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descendant_side_pos : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (p : List (Bool × Bool)), (0 : ℝ) < (Q.descendant p).side := _c0.t152
end OAI.PlanarFalconer.DyadicSquare
namespace OAI.PlanarFalconer.DyadicSquare
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descendant_subset : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (p : List (Bool × Bool)), (Q.descendant p).carrier ⊆ Q.carrier := _c0.t153
end OAI.PlanarFalconer.DyadicSquare
namespace OAI.PlanarFalconer.DyadicSquare
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descendants_disjoint : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ {p q : List (Bool × Bool)}, p.length = q.length → p ≠ q → Disjoint (Q.descendant p).carrier (Q.descendant q).carrier := _c0.t154
end OAI.PlanarFalconer.DyadicSquare
namespace OAI.PlanarFalconer.DyadicSquare
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem dist_le : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) ≤ Q.side → ∀ {z w : OAI.PlanarFalconer.Plane}, z ∈ Q.carrier → w ∈ Q.carrier → Dist.dist z w ≤ (2 : ℝ) * Q.side := _c0.t155
end OAI.PlanarFalconer.DyadicSquare
namespace OAI.PlanarFalconer.DyadicSquare
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem measurable : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), MeasurableSet Q.carrier := _c0.t156
end OAI.PlanarFalconer.DyadicSquare
namespace OAI.PlanarFalconer.DyadicSquare
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem mem_descendant_at_depth : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (n : ℕ) {z : OAI.PlanarFalconer.Plane}, z ∈ Q.carrier → ∃ p ∈ OAI.PlanarFalconer.dyadicPaths n, z ∈ (Q.descendant p).carrier := _c0.t157
end OAI.PlanarFalconer.DyadicSquare
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem classLeaves_disjoint : ∀ (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ) {T U : List ℕ}, T ≠ U → Disjoint (OAI.PlanarFalconer.classLeaves L f T) (OAI.PlanarFalconer.classLeaves L f U) := _c0.t163
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem distanceSet_measurable : ∀ {E : Set OAI.PlanarFalconer.Plane}, IsCompact E → MeasurableSet (OAI.PlanarFalconer.distanceSet E) := _c0.t171
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem distanceSet_positive_of_measure : ∀ (E : Set OAI.PlanarFalconer.Plane) (τ : MeasureTheory.Measure ℝ), (0 : ENNReal) < (τ : Set ℝ → ENNReal) Set.univ → (τ : Set ℝ → ENNReal) (OAI.PlanarFalconer.distanceSet E)ᶜ = (0 : ENNReal) → τ.AbsolutelyContinuous MeasureTheory.MeasureSpace.volume → (0 : ENNReal) < (MeasureTheory.MeasureSpace.volume : Set ℝ → ENNReal) (OAI.PlanarFalconer.distanceSet E) := _c0.t172
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem leafUnion_disjoint : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ {N : ℕ} {L T : Finset (List (Bool × Bool))}, L ⊆ OAI.PlanarFalconer.dyadicPaths N → T ⊆ OAI.PlanarFalconer.dyadicPaths N → Disjoint L T → Disjoint (OAI.PlanarFalconer.leafUnion Q L) (OAI.PlanarFalconer.leafUnion Q T) := _c0.t181
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem leafUnion_measurable : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (L : Finset (List (Bool × Bool))), MeasurableSet (OAI.PlanarFalconer.leafUnion Q L) := _c0.t182
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem leafUnion_subset : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (L : Finset (List (Bool × Bool))), OAI.PlanarFalconer.leafUnion Q L ⊆ Q.carrier := _c0.t183
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem mem_dyadicPaths : ∀ (n : ℕ) (p : List (Bool × Bool)), p ∈ OAI.PlanarFalconer.dyadicPaths n ↔ p.length = n := _c0.t185
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalizedClass_apply : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ) (T : List ℕ) (S : Set OAI.PlanarFalconer.Plane), (OAI.PlanarFalconer.normalizedClass Q μ L f T : Set OAI.PlanarFalconer.Plane → ENNReal) S = ((μ : Set OAI.PlanarFalconer.Plane → ENNReal) (OAI.PlanarFalconer.leafUnion Q (OAI.PlanarFalconer.classLeaves L f T)))⁻¹ * (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (S ∩ OAI.PlanarFalconer.leafUnion Q (OAI.PlanarFalconer.classLeaves L f T)) := _c0.t187
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceAngularShellMeasure_finite : ∀ (v : ℝ) (Ψ : ℝ → ℝ) {B : ℝ}, (0 : ℝ) ≤ B → (∀ (t : ℝ), Ψ t ≤ B) → (∀ (t : ℝ), (4 : ℝ) < t → Ψ t = (0 : ℝ)) → MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ) := _c0.t193
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceAngularShellMeasure_real_mass_le : ∀ (v : ℝ) (Ψ : ℝ → ℝ) {B : ℝ}, (0 : ℝ) ≤ B → (∀ (t : ℝ), Ψ t ≤ B) → (∀ (t : ℝ), (4 : ℝ) < t → Ψ t = (0 : ℝ)) → (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ).real Set.univ ≤ (4 : ℝ) * B := _c0.t194
end OAI.PlanarFalconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem coordinateBox_volume : ∀ {j : ℕ} {r : ℝ}, (0 : ℝ) ≤ r → (MeasureTheory.MeasureSpace.volume : Set (OAI.Falconer.Space j) → ENNReal) (OAI.Falconer.coordinateBox j r) = ENNReal.ofReal (((2 : ℝ) * r) ^ j) := _c1.t9
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem dyadic_polynomial_loss : ∀ {η C : ℝ}, (0 : ℝ) < η → (0 : ℝ) ≤ C → ∀ (p : ℕ), ∃ (N0 : ℕ), (0 : ℕ) < N0 ∧ ∀ (N : ℕ), N0 ≤ N → C * ((↑N : ℝ) + (1 : ℝ)) ^ p ≤ Real.exp (η * (↑N : ℝ) * Real.log (2 : ℝ)) := _c1.t12
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gaussianBandConstant_pos : (0 : ℝ) < OAI.Falconer.gaussianBandConstant := _c1.t16
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gaussianPairBandConstant_pos : (0 : ℝ) < OAI.Falconer.gaussianPairBandConstant := _c1.t17
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gaussian_two_band_projective_chart : ∀ {d : ℕ} {u v : OAI.Falconer.Space d}, ‖u‖ = (1 : ℝ) → ‖v‖ = (1 : ℝ) → (0 : ℝ) ≤ Inner.inner ℝ u v → ∀ {r : ℝ}, (0 : ℝ) < r → (ProbabilityTheory.stdGaussian (OAI.Falconer.Space d) : Set (OAI.Falconer.Space d) → ENNReal) {x : OAI.Falconer.Space d | |Inner.inner ℝ u x| ≤ r ∧ |Inner.inner ℝ v x| ≤ r} ≤ ENNReal.ofReal ((2 : ℝ) * OAI.Falconer.gaussianPairBandConstant * r ^ (2 : ℕ) / (Dist.dist u v + r)) := _c1.t25
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gaussian_unit_inner_band : ∀ {d : ℕ} {w : OAI.Falconer.Space d}, ‖w‖ = (1 : ℝ) → ∀ {r : ℝ}, (0 : ℝ) ≤ r → (ProbabilityTheory.stdGaussian (OAI.Falconer.Space d) : Set (OAI.Falconer.Space d) → ENNReal) {x : OAI.Falconer.Space d | |Inner.inner ℝ w x| ≤ r} ≤ ENNReal.ofReal (OAI.Falconer.gaussianBandConstant * r) := _c1.t26
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalizeToSphere_measurable : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)), Measurable (OAI.Falconer.normalizeToSphere w₀) := _c1.t39
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalize_map_radial : ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] (P : E →L[ℝ] F) {x y : E}, y ≠ x → NormedSpace.normalize ((P : E → F) (NormedSpace.normalize (y - x))) = NormedSpace.normalize ((P : E → F) y - (P : E → F) x) := _c1.t40
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalized_projection_dist_le : ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] (P : E →L[ℝ] F) {c : ℝ}, (0 : ℝ) < c → ‖P‖ ≤ (1 : ℝ) → ∀ {v w : E}, c ≤ ‖(P : E → F) v‖ → c ≤ ‖(P : E → F) w‖ → Dist.dist (NormedSpace.normalize ((P : E → F) v)) (NormedSpace.normalize ((P : E → F) w)) ≤ (2 : ℝ) / c * Dist.dist v w := _c1.t42
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem planar_separated_subset_at : ∀ {δ ρ : ℝ}, (0 : ℝ) < δ → (0 : ℝ) ≤ ρ → ∀ (S : Finset (OAI.Falconer.Space (2 : ℕ))), S.Nonempty → OAI.Falconer.FiniteSeparatedAt δ S → ∃ P ⊆ S, P.Nonempty ∧ OAI.Falconer.FiniteSeparatedAt ρ P ∧ (↑S.card : ℝ) ≤ ((2 : ℝ) * ρ / δ + (1 : ℝ)) ^ (2 : ℕ) * (↑P.card : ℝ) := _c1.t50
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem squashed_pencil_configuration :     ∀ {δ s t K m M : ℝ},
      (0 : ℝ) < δ →
        (0 : ℝ) ≤ s →
          s ≤ (2 : ℝ) →
            (0 : ℝ) ≤ t →
              t ≤ (2 : ℝ) →
                (1 : ℝ) ≤ K →
                  (0 : ℝ) < m →
                    ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))),
                      P.Nonempty →
                        OAI.Falconer.InBoundedLineChart P →
                          OAI.Falconer.FiniteSeparatedAt δ P →
                            OAI.Falconer.NormalizedFiniteBallBound δ t K P →
                              (∀ p ∈ P, m ≤ (↑(V p).card : ℝ) ∧ (↑(V p).card : ℝ) ≤ M ∧ OAI.Falconer.InBoundedLineChart (V p) ∧ OAI.Falconer.FiniteSeparatedAt δ (V p) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s K (V p) ∧ ∀ l ∈ V p, OAI.Falconer.TubeIncident δ p l) →
                                ∃ R ⊆ P,
                                  R.Nonempty ∧
                                    (↑P.card : ℝ) ≤ (81 : ℝ) * (↑R.card : ℝ) ∧
                                      have Q := Finset.image OAI.Falconer.planarSquash R;
                                      OAI.Falconer.InBoundedLineChart Q ∧ OAI.Falconer.FiniteSeparatedAt (δ / (4 : ℝ)) Q ∧ OAI.Falconer.NormalizedFiniteBallBound (δ / (4 : ℝ)) t ((20736 : ℝ) * K) Q ∧ ∃ (W : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), (∀ p ∈ R, W p ⊆ V p) ∧ (∀ q ∈ Q, m / (81 : ℝ) ≤ (↑(OAI.Falconer.squashedPencils W q).card : ℝ) ∧ (↑(OAI.Falconer.squashedPencils W q).card : ℝ) ≤ M ∧ OAI.Falconer.InBoundedLineChart (OAI.Falconer.squashedPencils W q) ∧ OAI.Falconer.FiniteSeparatedAt (δ / (4 : ℝ)) (OAI.Falconer.squashedPencils W q) ∧ OAI.Falconer.NormalizedFiniteBallBound (δ / (4 : ℝ)) s ((20736 : ℝ) * K) (OAI.Falconer.squashedPencils W q) ∧ ∀ l ∈ OAI.Falconer.squashedPencils W q, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ OAI.Falconer.TubeIncident (δ / (4 : ℝ)) q l) ∧ (↑(Q.biUnion (OAI.Falconer.squashedPencils W)).card : ℝ) ≤ (↑(P.biUnion V).card : ℝ) := _c1.t54
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem thin_pencils_to_scale : ∀ {δ ρ s K a b : ℝ}, (0 : ℝ) < δ → (0 : ℝ) ≤ ρ → (1 : ℝ) ≤ K → (0 : ℝ) < a → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), (∀ x ∈ P, a ≤ (↑(V x).card : ℝ) ∧ (↑(V x).card : ℝ) ≤ b ∧ OAI.Falconer.FiniteSeparatedAt δ (V x) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s K (V x)) → ∃ (U : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), ∀ x ∈ P, U x ⊆ V x ∧ a / ((2 : ℝ) * ρ / δ + (1 : ℝ)) ^ (2 : ℕ) ≤ (↑(U x).card : ℝ) ∧ (↑(U x).card : ℝ) ≤ b ∧ OAI.Falconer.FiniteSeparatedAt ρ (U x) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s (K * ((2 : ℝ) * ρ / δ + (1 : ℝ)) ^ (2 : ℕ)) (U x) := _c1.t59
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_centered_planar_incidence : ∀ {κ s t : ℝ}, (0 : ℝ) < κ → κ ≤ (1 / 100 : ℝ) → κ ≤ s → s ≤ (1 : ℝ) - (8 : ℝ) * κ → s + (8 : ℝ) * κ ≤ t → ∃ (B : ℕ), (0 : ℕ) < B ∧ Even B ∧ ∃ (lam : ℝ) (ζ : ℝ), (0 : ℝ) < lam ∧ (0 : ℝ) < ζ ∧ ∃ (M : ℕ), (0 : ℕ) < M ∧ ∀ (m : ℕ), M ≤ m → ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)), Q.side = (1 : ℝ) → Q.center = (0 : OAI.Falconer.Space (2 : ℕ)) → ∀ (δ K a b : ℝ), (0 : ℝ) < δ → (1 : ℝ) ≤ K → (0 : ℝ) < a → (16 : ℝ) * δ ≤ (1 : ℝ) / (2 : ℝ) ^ (m * B) → K * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (lam / (4 : ℝ) * (↑(m * B) : ℝ)) → K * (4 : ℝ) ^ s ≤ (2 : ℝ) ^ (lam * (↑(m * B) : ℝ)) → b ≤ (2 : ℝ) ^ (lam * (↑(m * B) : ℝ)) * a → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → (∀ x ∈ P, x ∈ Q.carrier) → OAI.Falconer.FiniteSeparatedAt ((2 : ℝ) / (2 : ℝ) ^ (m * B)) P → OAI.Falconer.NormalizedFiniteBallBound δ t K P → ∀ (V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), (∀ x ∈ P, a ≤ (↑(V x).card : ℝ) ∧ (↑(V x).card : ℝ) ≤ b ∧ OAI.Falconer.InBoundedLineChart (V x) ∧ OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ (m * B)) (V x) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s K (V x) ∧ ∀ u ∈ V x, |u.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ OAI.Falconer.TubeIncident δ x u) → (2 : ℝ) ^ ((s + ζ) * (↑(m * B) : ℝ)) ≤ (↑(P.biUnion V).card : ℝ) / a := _c1.t61
end OAI.Falconer
namespace OAI.PlanarFalconer.DyadicSquare
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem center_mem : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → Q.center ∈ Q.carrier := _c1.t64
end OAI.PlanarFalconer.DyadicSquare
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem actual_angular_regularization :     ∀ (Q : OAI.PlanarFalconer.DyadicSquare),
      Q.side = (1 : ℝ) →
        ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsProbabilityMeasure μ],
          (μ : Set OAI.PlanarFalconer.Plane → ENNReal) Q.carrierᶜ = (0 : ENNReal) →
            ∀ {δ C lam sig : ℝ},
              (0 : ℝ) ≤ C →
                (0 : ℝ) < lam →
                  (0 : ℝ) < sig →
                    (∀ (x : OAI.PlanarFalconer.Plane), ∀ r > (0 : ℝ), (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ ((1 : ℝ) + δ))) →
                      ∃ (H : ℕ) (N₀ : ℕ),
                        (0 : ℕ) < H ∧
                          (↑H : ℝ) ≤ (1 : ℝ) / lam + (2 : ℝ) ∧
                            ∀ N ≥ N₀,
                              have B := N / H;
                              have t := ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-lam));
                              have L := OAI.PlanarFalconer.regularizationLeaves Q μ N;
                              have F := OAI.PlanarFalconer.regularizationLabel Q μ N B;
                              (OAI.PlanarFalconer.retainedClassLabels Q μ N B t).card ≤ ((4 : ℕ) * N + (1 : ℕ)) ^ ((2 : ℕ) * H + (1 : ℕ)) ∧ (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (OAI.PlanarFalconer.retainedClassUnion Q μ N B t)ᶜ ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-2 : ℝ)) + (↑(((4 : ℕ) * N + (1 : ℕ)) ^ ((2 : ℕ) * H + (1 : ℕ))) : ENNReal) * t ∧ ∀ T ∈ OAI.PlanarFalconer.retainedClassLabels Q μ N B t, t ≤ (OAI.PlanarFalconer.classMeasure Q μ L F T : Set OAI.PlanarFalconer.Plane → ENNReal) Set.univ ∧ ∃ (m : ℝ → ℝ), OAI.PlanarFalconer.RegularizedProfileData Q (OAI.PlanarFalconer.normalizedClass Q μ L F T) N B δ lam m ∧ OAI.PlanarFalconer.SourceAngularBounds Q (OAI.PlanarFalconer.normalizedClass Q μ L F T) m N lam sig := _c1.t77
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem ae_occupied_anchor : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane), (ρ : Set OAI.PlanarFalconer.Plane → ENNReal) Q.carrierᶜ = (0 : ENNReal) → ∀ (n : ℕ), ∀ᵐ (x : OAI.PlanarFalconer.Plane) ∂ρ, ∃ P ∈ OAI.PlanarFalconer.occupiedAnchorPaths Q ρ n, x ∈ (Q.descendant P).carrier := _c1.t78
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem circleTestMask_comp : ∀ (G : Set OAI.PlanarFalconer.UnitCircle) (d : ℝ) (hd : (0 : ℝ) < d) (θ : ℝ), OAI.PlanarFalconer.circleTestMask G d hd (OAI.PlanarFalconer.sourceUnitDirection θ) = OAI.PlanarFalconer.sourceTestMask G d hd θ := _c1.t81
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem circleTestMask_eq_one : ∀ (G : Set OAI.PlanarFalconer.UnitCircle) (d : ℝ) (hd : (0 : ℝ) < d) {dir : OAI.PlanarFalconer.UnitCircle}, dir ∈ G → OAI.PlanarFalconer.circleTestMask G d hd dir = (1 : ℝ) := _c1.t82
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem circleTestMask_failure_le : ∀ (G : Set OAI.PlanarFalconer.UnitCircle), MeasurableSet G → ∀ (d : ℝ) (hd : (0 : ℝ) < d), (OAI.PlanarFalconer.sourceArcLength : Set OAI.PlanarFalconer.UnitCircle → ENNReal) {dir : OAI.PlanarFalconer.UnitCircle | OAI.PlanarFalconer.circleTestMask G d hd dir ≠ (1 : ℝ)} ≤ (OAI.PlanarFalconer.sourceArcLength : Set OAI.PlanarFalconer.UnitCircle → ENNReal) Gᶜ := _c1.t83
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem compact_derivative_integral_bound : ∀ (φ : SchwartzMap ℝ ℂ) {a b C : ℝ}, a ≤ b → tsupport (⇑φ : ℝ → ℂ) ⊆ Set.Icc a b → ∀ (n : ℕ), (∀ (x : ℝ), ‖iteratedDeriv n (⇑φ : ℝ → ℂ) x‖ ≤ C) → ∫ (x : ℝ), ‖iteratedDeriv n (⇑φ : ℝ → ℂ) x‖ ≤ C * (b - a) := _c1.t84
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem compact_fourierDerivativeL1_bound : ∀ (φ : SchwartzMap ℝ ℂ) {a b C D : ℝ}, a ≤ b → tsupport (⇑φ : ℝ → ℂ) ⊆ Set.Icc a b → ∀ (n : ℕ), (∀ (x : ℝ), ‖iteratedDeriv n (⇑φ : ℝ → ℂ) x‖ ≤ C * D ^ n) → OAI.PlanarFalconer.fourierDerivativeL1 φ n ≤ C * (b - a) * D ^ n / ((2 : ℝ) * Real.pi) ^ n := _c1.t85
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem compact_smooth_to_schwartz : ∀ {f : ℝ → ℂ} {a b : ℝ}, tsupport f ⊆ Set.Icc a b → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∃ (φ : SchwartzMap ℝ ℂ), (⇑φ : ℝ → ℂ) = f := _c1.t87
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem complex_iteratedDeriv_tsupport : ∀ (f : ℝ → ℂ) (n : ℕ), tsupport (iteratedDeriv n f) ⊆ tsupport f := _c1.t88
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem continuous_sourceUnitDirection : Continuous OAI.PlanarFalconer.sourceUnitDirection := _c1.t91
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorAngleMask_contDiff : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : OAI.PlanarFalconer.PolicyDescriptor) (x : OAI.PlanarFalconer.Plane), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.PlanarFalconer.descriptorAngleMask Q ρ m N lam sig J i b x) := _c1.t93
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorGoodSet_exceptional : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J : ℕ), OAI.PlanarFalconer.SourceAngularBounds Q ρ m N lam sig → ∀ {b : OAI.PlanarFalconer.PolicyDescriptor}, OAI.PlanarFalconer.ValidDescriptor N b → ∀ {P : OAI.PlanarFalconer.CellPath}, List.length P = OAI.PlanarFalconer.descriptorAnchor b → (OAI.PlanarFalconer.sourceArcLength : Set OAI.PlanarFalconer.UnitCircle → ENNReal) (OAI.PlanarFalconer.descriptorGoodSet Q ρ m N lam sig J (0 : ℕ) P b)ᶜ ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-(lam + sig))) := _c1.t95
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorListMask_antipodal : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset OAI.PlanarFalconer.PolicyDescriptor) (x : OAI.PlanarFalconer.Plane) (dir : OAI.PlanarFalconer.UnitCircle), OAI.PlanarFalconer.descriptorListMask Q ρ m N lam sig J i S x (OAI.PlanarFalconer.circleAntipode dir) = OAI.PlanarFalconer.descriptorListMask Q ρ m N lam sig J i S x dir := _c1.t96
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorListMask_bounds : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset OAI.PlanarFalconer.PolicyDescriptor) (x : OAI.PlanarFalconer.Plane) (dir : OAI.PlanarFalconer.UnitCircle), (0 : ℝ) ≤ OAI.PlanarFalconer.descriptorListMask Q ρ m N lam sig J i S x dir ∧ OAI.PlanarFalconer.descriptorListMask Q ρ m N lam sig J i S x dir ≤ (1 : ℝ) := _c1.t97
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem energyScale_pos : ∀ (n : ℕ), (0 : ℝ) < OAI.PlanarFalconer.energyScale n := _c1.t100
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem energy_scale_identity : ∀ (n : ℕ) (u s C : ℝ), (OAI.PlanarFalconer.energyScale n / (2 : ℝ)) ^ (-u) * (C * ((2 : ℝ) * OAI.PlanarFalconer.energyScale n) ^ s) = (1 / 2 : ℝ) ^ (-u) * C * (2 : ℝ) ^ s * ((1 / 2 : ℝ) ^ (s - u)) ^ n := _c1.t101
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem fixed_constant_absorbed : ∀ {lam : ℝ}, (0 : ℝ) < lam → ∀ (C : ℝ), ∃ (N₀ : ℕ), ∀ N ≥ N₀, C ≤ ((2 : ℝ) ^ N) ^ lam := _c1.t109
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem inheritedCircleSymbol_comp : ∀ {ι : Type 0} (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : OAI.PlanarFalconer.Plane → ℂ) (x : OAI.PlanarFalconer.Plane) (θ : ℝ), OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (OAI.PlanarFalconer.sourceUnitDirection θ) = h x * (↑(OAI.PlanarFalconer.inheritedMaskProduct S b k Q ρ m N lam sig J i (fun (x_1 : ι) => x) θ) : ℂ) := _c1.t118
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem inheritedCircleSymbol_contDiff : ∀ {ι : Type 0} (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : OAI.PlanarFalconer.Plane → ℂ) (x : OAI.PlanarFalconer.Plane), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun (θ : ℝ) => OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (OAI.PlanarFalconer.sourceUnitDirection θ) := _c1.t119
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem inheritedCircleSymbol_derivative_norm : ∀ {ι : Type 0} (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : OAI.PlanarFalconer.Plane → ℂ) (x : OAI.PlanarFalconer.Plane) (j : ℕ) (θ : ℝ), ‖iteratedDeriv j (fun (φ : ℝ) => OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (OAI.PlanarFalconer.sourceUnitDirection φ)) θ‖ = ‖h x‖ * ‖iteratedDeriv j (OAI.PlanarFalconer.inheritedMaskProduct S b k Q ρ m N lam sig J i fun (x_1 : ι) => x) θ‖ := _c1.t120
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem inheritedMaskProduct_periodic : ∀ {ι : Type 0} (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → OAI.PlanarFalconer.Plane), Function.Periodic (OAI.PlanarFalconer.inheritedMaskProduct S b k Q ρ m N lam sig J i x) Real.pi := _c1.t121
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem inheritedMaskProduct_support : ∀ {ι : Type 0} [DecidableEq ι] (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → OAI.PlanarFalconer.Plane) {a : ι}, a ∈ S → ∀ (j : ℕ), tsupport (iteratedDeriv j (OAI.PlanarFalconer.inheritedMaskProduct S b k Q ρ m N lam sig J i x)) ⊆ tsupport (OAI.PlanarFalconer.descriptorAngleMask Q ρ m N lam sig J i (b a) (x a)) := _c1.t122
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem inheritedMaskProduct_zero_bound : ∀ {ι : Type 0} [DecidableEq ι] (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → OAI.PlanarFalconer.Plane) (K : ℕ), ∑ a ∈ S, k a ≤ K → ∀ (θ : ℝ), ‖OAI.PlanarFalconer.inheritedMaskProduct S b k Q ρ m N lam sig J i x θ‖ ≤ OAI.PlanarFalconer.symbolDerivativeConstant K ^ K := _c1.t123
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem iteratedDeriv_ofReal : ∀ {f : ℝ → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ (j : ℕ), (iteratedDeriv j fun (θ : ℝ) => (↑(f θ) : ℂ)) = fun (θ : ℝ) => (↑(iteratedDeriv j f θ) : ℂ) := _c1.t127
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem iteratedDeriv_tsupport : ∀ {f : ℝ → ℝ} (j : ℕ), tsupport (iteratedDeriv j f) ⊆ tsupport f := _c1.t128
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem measurable_descriptorGoodSet : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : OAI.PlanarFalconer.CellPath) (b : OAI.PlanarFalconer.PolicyDescriptor), MeasurableSet (OAI.PlanarFalconer.descriptorGoodSet Q ρ m N lam sig J i P b) := _c1.t130
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem measurable_descriptorListMask : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset OAI.PlanarFalconer.PolicyDescriptor), Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => OAI.PlanarFalconer.descriptorListMask Q ρ m N lam sig J i S z.1 z.2 := _c1.t131
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem measurable_sourceAngle : Measurable OAI.PlanarFalconer.sourceAngle := _c1.t133
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem measurable_sourceAngularTransform : ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure ρ] (X : Set OAI.PlanarFalconer.Plane) (M : ℝ) (b : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ), (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b z.1 z.2) → Measurable fun (z : ℝ × OAI.PlanarFalconer.UnitCircle) => OAI.PlanarFalconer.sourceAngularTransform ρ X M b z.1 z.2 := _c1.t134
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem measurable_sourceRadialUnit : ∀ (x : OAI.PlanarFalconer.Plane), Measurable (OAI.PlanarFalconer.sourceRadialUnit x) := _c1.t136
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem norm_integral_coeff_square : ∀ {α : Type 0} [inst : MeasurableSpace α] (μ : MeasureTheory.Measure α) (c F : α → ℂ), MeasureTheory.Integrable c μ → MeasureTheory.Integrable (fun (x : α) => ‖c x‖ * ‖F x‖) μ → MeasureTheory.Integrable (fun (x : α) => ‖c x‖ * ‖F x‖ ^ (2 : ℕ)) μ → ‖∫ (x : α), c x * F x ∂μ‖ ^ (2 : ℕ) ≤ (∫ (x : α), ‖c x‖ ∂μ) * ∫ (x : α), ‖c x‖ * ‖F x‖ ^ (2 : ℕ) ∂μ := _c1.t140
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem periodic_sourceAngle : ∀ {f : ℝ → ℝ}, Function.Periodic f ((2 : ℝ) * Real.pi) → ∀ (θ : ℝ), f (OAI.PlanarFalconer.sourceAngle (OAI.PlanarFalconer.sourceUnitDirection θ)) = f θ := _c1.t145
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem policyDescriptor_valid : ∀ (A : ℕ → ℝ) {N q a t : ℕ}, (0 : ℕ) < q → t ≤ N → ∀ {b : OAI.PlanarFalconer.PolicyDescriptor}, b ∈ OAI.PlanarFalconer.policyDescriptorList A N q a t → OAI.PlanarFalconer.ValidDescriptor N b := _c1.t151
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem quadratic_stationary_expansion_L1 : ∀ {b : ℝ}, (0 : ℝ) < b → ∀ (φ : SchwartzMap ℝ ℂ) (n : ℕ), ‖(∫ (x : ℝ), Complex.exp (-((↑b : ℂ) * Complex.I) * (↑x : ℂ) ^ (2 : ℕ)) * (φ : ℝ → ℂ) x) - OAI.PlanarFalconer.fresnelCoefficient b * OAI.PlanarFalconer.quadraticExpansion φ n b‖ ≤ (Real.pi / b) ^ (1 / 2 : ℝ) * ((Real.pi ^ (2 : ℕ) / b) ^ (n + (1 : ℕ)) / (↑n.factorial : ℝ)) * ((OAI.PlanarFalconer.fourierDerivativeL1 φ ((2 : ℕ) * (n + (1 : ℕ))) + OAI.PlanarFalconer.fourierDerivativeL1 φ ((2 : ℕ) * (n + (1 : ℕ)) + (2 : ℕ))) * ∫ (ξ : ℝ), ((1 : ℝ) + ξ ^ (2 : ℕ))⁻¹) := _c1.t165
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem retainedClass_mass_sum_le_one : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsProbabilityMeasure μ] (N B : ℕ) (t : ENNReal), ∑ T ∈ OAI.PlanarFalconer.retainedClassLabels Q μ N B t, (OAI.PlanarFalconer.classMeasure Q μ (OAI.PlanarFalconer.regularizationLeaves Q μ N) (OAI.PlanarFalconer.regularizationLabel Q μ N B) T : Set OAI.PlanarFalconer.Plane → ENNReal) Set.univ ≤ (1 : ENNReal) := _c1.t167
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem smooth_iteratedDeriv : ∀ {f : ℝ → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ (k : ℕ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedDeriv k f) := _c1.t172
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceAngularRadius_inv : ∀ (N : ℕ) (sig : ℝ) (l : ℕ), (OAI.PlanarFalconer.sourceAngularRadius N sig l)⁻¹ = Max.max (1 : ℝ) ((2 : ℝ) ^ l * ((2 : ℝ) ^ N) ^ ((-50 : ℝ) * sig)) := _c1.t175
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceSymbolScale_pos : ∀ (N : ℕ) (sig : ℝ) (L : ℕ), (0 : ℝ) < OAI.PlanarFalconer.sourceSymbolScale N sig L := _c1.t192
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceTestMask_contDiff : ∀ (G : Set OAI.PlanarFalconer.UnitCircle) (d : ℝ) (hd : (0 : ℝ) < d), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.PlanarFalconer.sourceTestMask G d hd) := _c1.t193
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceTestNorm_eq_densityNorm : ∀ (γ : MeasureTheory.Measure OAI.PlanarFalconer.UnitCircle) [MeasureTheory.IsFiniteMeasure γ] {p q : ℝ}, p.HolderConjugate q → OAI.PlanarFalconer.sourceTestNorm q γ = OAI.PlanarFalconer.sourceDensityNorm p γ := _c1.t194
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceTestNorm_measurable_test_bound : ∀ (γ : MeasureTheory.Measure OAI.PlanarFalconer.UnitCircle) [MeasureTheory.IsFiniteMeasure γ] {q : ℝ}, (1 : ℝ) ≤ q → OAI.PlanarFalconer.sourceTestNorm q γ ≠ ⊤ → ∀ (f : OAI.PlanarFalconer.UnitCircle → ℝ), MeasureTheory.MemLp f (ENNReal.ofReal q) (γ + OAI.PlanarFalconer.sourceArcLength) → ‖∫ (ω_ : OAI.PlanarFalconer.UnitCircle), f ω_ ∂γ‖ ≤ (OAI.PlanarFalconer.sourceTestNorm q γ).toReal * (MeasureTheory.eLpNorm f (ENNReal.ofReal q) OAI.PlanarFalconer.sourceArcLength).toReal := _c1.t196
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem spatialAnchorMask_eq : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (n : ℕ) (G : OAI.PlanarFalconer.CellPath → Set OAI.PlanarFalconer.UnitCircle) (d : ℝ) (hd : (0 : ℝ) < d) {P : OAI.PlanarFalconer.CellPath}, P ∈ OAI.PlanarFalconer.occupiedAnchorPaths Q ρ n → ∀ {x : OAI.PlanarFalconer.Plane}, x ∈ (Q.descendant P).carrier → ∀ (dir : OAI.PlanarFalconer.UnitCircle), OAI.PlanarFalconer.spatialAnchorMask Q ρ n G d hd x dir = OAI.PlanarFalconer.circleTestMask (G P) d hd dir := _c1.t202
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem spatialFourierCoeff_integrable : ∀ (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ), MeasureTheory.Integrable (⇑(OAI.PlanarFalconer.spatialFourierCoeff δ L hδ hL j) : OAI.PlanarFalconer.Plane → ℂ) MeasureTheory.MeasureSpace.volume := _c1.t203
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem spatialFourierCost_nonneg : ∀ (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ), (0 : ℝ) ≤ OAI.PlanarFalconer.spatialFourierCost δ L hδ hL j := _c1.t204
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem spatialFourierPhase_norm : ∀ (s : ℝ) (ξ x : OAI.PlanarFalconer.Plane), ‖OAI.PlanarFalconer.spatialFourierPhase s ξ x‖ = (1 : ℝ) := _c1.t206
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem spatialFourierSeparation : ∀ (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ) (s : ℝ) (x y : OAI.PlanarFalconer.Plane), ∫ (ξ : OAI.PlanarFalconer.Plane), (OAI.PlanarFalconer.spatialFourierCoeff δ L hδ hL j : OAI.PlanarFalconer.Plane → ℂ) ξ * (OAI.PlanarFalconer.spatialFourierPhase s ξ x * (starRingEnd ℂ : ℂ → ℂ) (OAI.PlanarFalconer.spatialFourierPhase s ξ y)) = OAI.PlanarFalconer.spatialAnnulusKernel δ L hδ hL j (s⁻¹ • (x - y)) := _c1.t207
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem spatialInverseDistance_separation : ∀ (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ) {s : ℝ}, (0 : ℝ) < s → ∀ {x y : OAI.PlanarFalconer.Plane}, δ ≤ Dist.dist x y / s → Dist.dist x y / s ≤ L → (↑((Dist.dist x y / s) ^ j)⁻¹ : ℂ) = ∫ (ξ : OAI.PlanarFalconer.Plane), (OAI.PlanarFalconer.spatialFourierCoeff δ L hδ hL j : OAI.PlanarFalconer.Plane → ℂ) ξ * (OAI.PlanarFalconer.spatialFourierPhase s ξ x * (starRingEnd ℂ : ℂ → ℂ) (OAI.PlanarFalconer.spatialFourierPhase s ξ y)) := _c1.t208
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem symbolDerivativeConstant_one_le : ∀ (B : ℕ), (1 : ℝ) ≤ OAI.PlanarFalconer.symbolDerivativeConstant B := _c1.t210
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_inheritedMaskProduct_bound : ∀ {sig : ℝ}, (0 : ℝ) < sig → ∀ (K j : ℕ), ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ), S.card ≤ (N + (1 : ℕ)) ^ (3 : ℕ) + (1 : ℕ) → ∑ a ∈ S, k a ≤ K → ∀ (L : ℕ), (∀ a ∈ S, OAI.PlanarFalconer.descriptorLength (b a) ≤ L) → ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (lam : ℝ) (J i : ℕ) (x : ι → OAI.PlanarFalconer.Plane) (θ : ℝ), ‖iteratedDeriv j (OAI.PlanarFalconer.inheritedMaskProduct S b k Q ρ m N lam sig J i x) θ‖ ≤ OAI.PlanarFalconer.symbolDerivativeConstant (K + j) ^ (K + j) * OAI.PlanarFalconer.sourceSymbolScale N sig L ^ j := _c1.t211
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_parallel_mask_support : ∀ {sig : ℝ}, (0 : ℝ) < sig → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (g p : ℕ), g ≤ p → ∀ (P : OAI.PlanarFalconer.CellPath) (i : ℕ) (T : ℝ), tsupport (OAI.PlanarFalconer.sourceParallelMask N sig J i Q ρ g p P T) ⊆ OAI.PlanarFalconer.sourceUnitDirection ⁻¹' OAI.PlanarFalconer.parallelGoodSet Q ρ g p P (OAI.PlanarFalconer.sourceAngularWidth N sig J (i + (1 : ℕ)) p) T := _c1.t212
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_projection_mask_support : ∀ {sig : ℝ}, (0 : ℝ) < sig → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.PlanarFalconer.DyadicSquare), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (p u : ℕ), p ≤ u → ∀ (P : OAI.PlanarFalconer.CellPath), List.length P = p → ∀ (i : ℕ) (T : ℝ), tsupport (OAI.PlanarFalconer.sourceProjectionMask N sig J i Q ρ p u P T) ⊆ OAI.PlanarFalconer.sourceUnitDirection ⁻¹' OAI.PlanarFalconer.projectionGoodSet Q ρ p u P (OAI.PlanarFalconer.sourceAngularWidth N sig J (i + (1 : ℕ)) u) T := _c1.t214
end OAI.PlanarFalconer
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussianRows_one_band {w : Space d} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    gaussianRows d h {A | ∀ i, |inner ℝ w (A i)| ≤ r} ≤
      ENNReal.ofReal ((gaussianBandConstant*r)^h) := by
  have he : {A : Fin h → Space d | ∀ i, |inner ℝ w (A i)| ≤ r} =
      Set.pi univ (fun _ => {x : Space d | |inner ℝ w x| ≤ r}) := by ext A; simp
  rw [gaussianRows,he,Measure.pi_pi]
  calc
    _ ≤ ∏ _ : Fin h, ENNReal.ofReal (gaussianBandConstant*r) :=
      Finset.prod_le_prod' (fun _ _ => gaussian_unit_inner_band hw hr)
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        ← ENNReal.ofReal_pow (mul_nonneg gaussianBandConstant_pos.le hr)]
theorem gaussianRows_pair_band_chart {u v : Space d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : 0 ≤ inner ℝ u v)
    {r : ℝ} (hr : 0 < r) :
    gaussianRows d h {A | ∀ i, |inner ℝ u (A i)| ≤ r ∧ |inner ℝ v (A i)| ≤ r} ≤
      ENNReal.ofReal ((2*gaussianPairBandConstant*r^2/(dist u v+r))^h) := by
  have he : {A : Fin h → Space d | ∀ i, |inner ℝ u (A i)| ≤ r ∧ |inner ℝ v (A i)| ≤ r} =
      Set.pi univ (fun _ => {x : Space d | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ r}) := by
    ext A
    simp
  rw [gaussianRows,he,Measure.pi_pi]
  calc
    _ ≤ ∏ _ : Fin h, ENNReal.ofReal (2*gaussianPairBandConstant*r^2/(dist u v+r)) :=
      Finset.prod_le_prod' (fun _ _ => gaussian_two_band_projective_chart hu hv huv hr)
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← ENNReal.ofReal_pow]
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) gaussianPairBandConstant_pos.le)
        (sq_nonneg _)) (by positivity)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussianVectorBandConstant_pos : 0 < gaussianVectorBandConstant := by
  unfold gaussianVectorBandConstant
  linarith [gaussianBandConstant_pos]
theorem gaussian_vector_band (z : Space d) {r : ℝ} (hr : 0 < r) :
    stdGaussian (Space d) {x | |inner ℝ z x| ≤ r} ≤
      ENNReal.ofReal (gaussianVectorBandConstant*r/(‖z‖+r)) := by
  have hc := gaussianBandConstant_pos
  have hd : 0 < ‖z‖+r := add_pos_of_nonneg_of_pos (norm_nonneg _) hr
  by_cases hz : ‖z‖ ≤ r
  · apply (prob_le_one : stdGaussian (Space d) {x | |inner ℝ z x| ≤ r} ≤ 1).trans
    apply ENNReal.one_le_ofReal.mpr
    apply (le_div_iff₀ hd).mpr
    unfold gaussianVectorBandConstant
    nlinarith
  · have hn : 0 < ‖z‖ := lt_trans hr (lt_of_not_ge hz)
    let u : Space d := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by simp [u,norm_smul,hn.ne']
    have he : {x : Space d | |inner ℝ z x| ≤ r} =
        {x : Space d | |inner ℝ u x| ≤ r/‖z‖} := by
      ext x
      simp only [mem_ofPred_eq,u,inner_smul_left,conj_trivial,abs_mul,abs_inv,abs_norm]
      rw [inv_mul_eq_div,div_le_div_iff_of_pos_right hn]
    rw [he]
    apply (gaussian_unit_inner_band hu (div_nonneg hr.le hn.le)).trans
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hn hd).mpr
    unfold gaussianVectorBandConstant
    have hh := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hz))
      (mul_nonneg hc.le hr.le)
    nlinarith [mul_pos hc (mul_pos hr hn)]
theorem gaussianRows_vector_band (z : Space d) {r : ℝ} (hr : 0 < r) :
    gaussianRows d h {A | ∀ i, |inner ℝ z (A i)| ≤ r} ≤
      ENNReal.ofReal ((gaussianVectorBandConstant*r/(‖z‖+r))^h) := by
  have he : {A : Fin h → Space d | ∀ i, |inner ℝ z (A i)| ≤ r} =
      Set.pi univ (fun _ => {x : Space d | |inner ℝ z x| ≤ r}) := by ext A; simp
  rw [gaussianRows,he,Measure.pi_pi]
  calc
    _ ≤ ∏ _ : Fin h, ENNReal.ofReal (gaussianVectorBandConstant*r/(‖z‖+r)) :=
      Finset.prod_le_prod' (fun _ _ => gaussian_vector_band z hr)
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        ← ENNReal.ofReal_pow (div_nonneg
          (mul_nonneg gaussianVectorBandConstant_pos.le hr.le) (by positivity))]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussianDirectionBand_measurable (A : Fin h → Space d) (r : ℝ) :
    MeasurableSet (gaussianDirectionBand A r) := by
  simp only [gaussianDirectionBand,ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le (by fun_prop) measurable_const
theorem gaussian_direction_band_second_moment (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (r : ℝ) :
    (∫⁻ A : Fin h → Space d, (ν (gaussianDirectionBand A r))^2 ∂gaussianRows d h) =
      ∫⁻ z : Sphere d × Sphere d,
        gaussianRows d h {A | ∀ i,
          |inner ℝ (z.1:Space d) (A i)| ≤ r ∧ |inner ℝ (z.2:Space d) (A i)| ≤ r} ∂ν.prod ν := by
  let S : Set ((Fin h → Space d) × (Sphere d × Sphere d)) := {p | ∀ i,
    |inner ℝ (p.2.1:Space d) (p.1 i)| ≤ r ∧ |inner ℝ (p.2.2:Space d) (p.1 i)| ≤ r}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall,ofPred_and]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hsection (A : Fin h → Space d) : Prod.mk A ⁻¹' S =
      (gaussianDirectionBand A r) ×ˢ (gaussianDirectionBand A r) := by
    ext z
    simp only [S,gaussianDirectionBand,mem_preimage,mem_ofPred_eq,mem_prod]
    exact forall_and
  calc
    _ = ∫⁻ A : Fin h → Space d, (ν.prod ν) (Prod.mk A ⁻¹' S) ∂gaussianRows d h := by
      apply lintegral_congr
      intro A
      rw [hsection,Measure.prod_prod,pow_two]
    _ = ((gaussianRows d h).prod (ν.prod ν)) S := (Measure.prod_apply hS).symm
    _ = _ := Measure.prod_apply_symm hS
theorem gaussian_direction_band_second_moment_bound (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r)
    (hchart : ∀ᵐ z : Sphere d × Sphere d ∂ν.prod ν, 0 ≤ inner ℝ (z.1:Space d) (z.2:Space d)) :
    (∫⁻ A : Fin h → Space d, (ν (gaussianDirectionBand A r))^2 ∂gaussianRows d h) ≤
      ∫⁻ z : Sphere d × Sphere d,
        ENNReal.ofReal ((2*gaussianPairBandConstant*r^2/(dist z.1 z.2+r))^h) ∂ν.prod ν := by
  rw [gaussian_direction_band_second_moment]
  apply lintegral_mono_ae
  filter_upwards [hchart] with z hz
  simpa only [Subtype.dist_eq] using gaussianRows_pair_band_chart (h := h)
    (sphere_norm z.1) (sphere_norm z.2) hz hr
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_band_normalization {r C : ℝ} (hr : 0 < r) (_hC : 0 ≤ C) :
    ENNReal.ofReal (r^(-(h:ℝ)))*ENNReal.ofReal ((C*r)^h) = ENNReal.ofReal (C^h) := by
  rw [← ENNReal.ofReal_mul (by positivity),Real.rpow_neg hr.le,Real.rpow_natCast,mul_pow]
  congr 1
  field_simp
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussianPointBand_measurable (A : Fin h → Space d) (z : Space h) (r : ℝ) :
    MeasurableSet (gaussianPointBand A z r) := by
  simp only [gaussianPointBand,ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le (by fun_prop) measurable_const
theorem gaussianPointBand_parameter_measure (A : Fin h → Space d) (x : Space d)
    {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Space h)) {z | x ∈ gaussianPointBand A z r} = ENNReal.ofReal ((2*r)^h) := by
  have he : {z : Space h | x ∈ gaussianPointBand A z r} =
      (fun z => z-gaussianRowCoordinates A x) ⁻¹' coordinateBox h r := by
    ext z
    simp only [gaussianPointBand,coordinateBox,gaussianRowCoordinates,mem_ofPred_eq,
      mem_preimage,PiLp.sub_apply,abs_sub_comm]
  rw [he]
  simpa only [sub_eq_add_neg] using
    (measure_preimage_add_right (volume : Measure (Space h)) (-gaussianRowCoordinates A x)
      (coordinateBox h r)).trans (coordinateBox_volume hr)
theorem gaussianPointBand_integrated_mass (μ : Measure (Space d)) [SFinite μ]
    (A : Fin h → Space d) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ z : Space h, μ (gaussianPointBand A z r)) = ENNReal.ofReal ((2*r)^h)*μ univ := by
  let S : Set (Space h × Space d) := {p | p.2 ∈ gaussianPointBand A p.1 r}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : Space h × Space d | ∀ i, |inner ℝ p.2 (A i)-p.1 i| ≤ r}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  calc
    _ = ((volume : Measure (Space h)).prod μ) S := (Measure.prod_apply hS).symm
    _ = ∫⁻ x, (volume : Measure (Space h)) {z | x ∈ gaussianPointBand A z r} ∂μ :=
      Measure.prod_apply_symm hS
    _ = ∫⁻ _ : Space d, ENNReal.ofReal ((2*r)^h) ∂μ := by
      apply lintegral_congr
      intro x
      exact gaussianPointBand_parameter_measure A x hr
    _ = _ := lintegral_const _
theorem gaussianPointBand_pair_difference (A : Fin h → Space d) (z : Space h) {r : ℝ}
    {x y : Space d} (hx : x ∈ gaussianPointBand A z r) (hy : y ∈ gaussianPointBand A z r) :
    ∀ i, |inner ℝ (x-y) (A i)| ≤ 2*r := by
  intro i
  calc
    _ = |(inner ℝ x (A i)-z i)-(inner ℝ y (A i)-z i)| := by rw [inner_sub_left]; congr 1; ring
    _ ≤ |inner ℝ x (A i)-z i|+|inner ℝ y (A i)-z i| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (inner ℝ x (A i)-z i) (inner ℝ y (A i)-z i)
    _ ≤ 2*r := by linarith [hx i,hy i]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_pair_kernel_factor (h : ℕ) (r a : ℝ) :
    (2*gaussianPairBandConstant*r^2/(a+r))^h =
      (2*gaussianPairBandConstant*r^2)^h*(1/(a+r))^(h:ℝ) := by
  rw [Real.rpow_natCast,div_pow,one_div,inv_pow,div_eq_mul_inv]
theorem gaussian_direction_second_moment_frostman
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {K q : ℝ} (hK : 0 ≤ K) (hq : (h:ℝ) < q) (k : ℕ)
    (hmass : ν univ ≤ 1)
    (hball : ∀ w : Sphere d, ∀ n : ℕ, n ≤ k →
      ν (ball w (1/(2:ℝ)^n)) ≤ ENNReal.ofReal (K*(1/(2:ℝ)^n)^q))
    (hchart : ∀ᵐ z : Sphere d × Sphere d ∂ν.prod ν,
      0 ≤ inner ℝ (z.1:Space d) (z.2:Space d)) :
    (∫⁻ A : Fin h → Space d,
      (ν (gaussianDirectionBand A (1/(2:ℝ)^k)))^2 ∂gaussianRows d h) ≤
      ENNReal.ofReal ((2*gaussianPairBandConstant*(1/(2:ℝ)^k)^2)^h)*
        (ENNReal.ofReal (K*(1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q))))+1) := by
  let r : ℝ := 1/(2:ℝ)^k
  let C : ℝ≥0∞ := ENNReal.ofReal ((2*gaussianPairBandConstant*r^2)^h)
  let B : ℝ≥0∞ := ENNReal.ofReal (K*(1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q))))+1
  have hp (w : Sphere d) :
      (∫⁻ v, ENNReal.ofReal ((1/(dist w v+r))^(h:ℝ)) ∂ν) ≤ B :=
    regularized_potential_global ν w hK (Nat.cast_nonneg _) hq k hmass (hball w)
  apply (gaussian_direction_band_second_moment_bound ν (by positivity) hchart).trans
  calc
    _ = C * ∫⁻ z : Sphere d × Sphere d,
        ENNReal.ofReal ((1/(dist z.1 z.2+r))^(h:ℝ)) ∂ν.prod ν := by
      change (∫⁻ z : Sphere d × Sphere d,
        ENNReal.ofReal ((2*gaussianPairBandConstant*r^2/(dist z.1 z.2+r))^h) ∂ν.prod ν) = _
      rw [← lintegral_const_mul' C _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro z
      rw [gaussian_pair_kernel_factor,ENNReal.ofReal_mul
        (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          gaussianPairBandConstant_pos.le) (sq_nonneg r)) h)]
    _ = C * ∫⁻ w, ∫⁻ v, ENNReal.ofReal ((1/(dist w v+r))^(h:ℝ)) ∂ν ∂ν := by
      rw [lintegral_prod _ (by fun_prop)]
    _ ≤ C * ∫⁻ _ : Sphere d, B ∂ν := mul_le_mul_right (lintegral_mono hp) C
    _ = C*(B*ν univ) := by rw [lintegral_const]
    _ ≤ C*(B*1) := by gcongr
    _ = _ := by simp [C,B,r]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussianDirectionMass_measurable (ν : Measure (Sphere d)) [SFinite ν] (r : ℝ) :
    Measurable (gaussianDirectionMass (h := h) ν r) := by
  apply Measurable.const_mul
  let S : Set ((Fin h → Space d) × Sphere d) :=
    {p | ∀ i, |inner ℝ (p.2:Space d) (p.1 i)| ≤ r}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  exact measurable_measure_prodMk_left hS
theorem gaussian_squared_band_normalization {r C : ℝ} (hr : 0 < r) (_hC : 0 ≤ C) :
    (ENNReal.ofReal (r^(-(h:ℝ))))^2*ENNReal.ofReal ((C*r^2)^h) =
      ENNReal.ofReal (C^h) := by
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    Real.rpow_neg hr.le,Real.rpow_natCast,mul_pow]
  congr 1
  have he : (r^2)^h = (r^h)^2 := by
    simp only [← pow_mul]
    congr 1
    omega
  rw [he]
  field_simp
theorem gaussian_direction_mass_second_moment
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {K q : ℝ} (hK : 0 ≤ K) (hq : (h:ℝ) < q) (k : ℕ)
    (hmass : ν univ ≤ 1)
    (hball : ∀ w : Sphere d, ∀ n : ℕ, n ≤ k →
      ν (ball w (1/(2:ℝ)^n)) ≤ ENNReal.ofReal (K*(1/(2:ℝ)^n)^q))
    (hchart : ∀ᵐ z : Sphere d × Sphere d ∂ν.prod ν,
      0 ≤ inner ℝ (z.1:Space d) (z.2:Space d)) :
    (∫⁻ A : Fin h → Space d,
      (gaussianDirectionMass ν (1/(2:ℝ)^k) A)^2 ∂gaussianRows d h) ≤
      ENNReal.ofReal ((2*gaussianPairBandConstant)^h)*
        (ENNReal.ofReal (K*(1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q))))+1) := by
  simp only [gaussianDirectionMass,mul_pow]
  rw [lintegral_const_mul' _ _ (by
    rw [pow_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  calc
    _ ≤ (ENNReal.ofReal ((1/(2:ℝ)^k)^(-(h:ℝ))))^2*
        (ENNReal.ofReal ((2*gaussianPairBandConstant*(1/(2:ℝ)^k)^2)^h)*
          (ENNReal.ofReal (K*(1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q))))+1)) := by
      exact mul_le_mul_right
        (gaussian_direction_second_moment_frostman ν hK hq k hmass hball hchart) _
    _ = _ := by
      rw [← mul_assoc,gaussian_squared_band_normalization (by positivity)
        (mul_nonneg (by norm_num) gaussianPairBandConstant_pos.le)]
      rw [mul_pow]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {X : Type} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
theorem regularized_pair_potential (μ : Measure X) [SFinite μ]
    {K s q : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hsq : s < q) (g N : ℕ) (hg : g ≤ N)
    (hmass : μ univ ≤ 1)
    (hball : ∀ x : X, ∀ n : ℕ, n ≤ N →
      μ (ball x (1/(2:ℝ)^n)) ≤ ENNReal.ofReal (K*(1/(2:ℝ)^n)^q)) :
    (∫⁻ z in {z : X × X | dist z.1 z.2 < 1/(2:ℝ)^g},
      ENNReal.ofReal ((1/(dist z.1 z.2+1/(2:ℝ)^N))^s) ∂μ.prod μ) ≤
      ENNReal.ofReal (K*(((2:ℝ)^g)^(s-q))*(1+(2:ℝ)^s/(1-(2:ℝ)^(s-q)))) := by
  let D : Set (X × X) := {z | dist z.1 z.2 < 1/(2:ℝ)^g}
  let f : X × X → ℝ≥0∞ := fun z => ENNReal.ofReal ((1/(dist z.1 z.2+1/(2:ℝ)^N))^s)
  let B := ENNReal.ofReal (K*(((2:ℝ)^g)^(s-q))*(1+(2:ℝ)^s/(1-(2:ℝ)^(s-q))))
  have hD : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have hp (x : X) : (∫⁻ y in ball x (1/(2:ℝ)^g), f (x,y) ∂μ) ≤ B := by
    have hh := regularized_potential_frostman μ x hK hs hsq g (N-g) (by
      intro n hn
      exact hball x n (by omega))
    simpa only [Nat.add_sub_of_le hg,f,B] using hh
  rw [← lintegral_indicator hD,
    lintegral_prod _ (((by fun_prop : Measurable f).indicator hD).aemeasurable)]
  calc
    _ = ∫⁻ x, ∫⁻ y in ball x (1/(2:ℝ)^g), f (x,y) ∂μ ∂μ := by
      apply lintegral_congr
      intro x
      rw [← lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro y
      by_cases hy : dist x y < 1/(2:ℝ)^g
      · have hb : y ∈ ball x (1/(2:ℝ)^g) := by simpa only [mem_ball,dist_comm] using hy
        rw [indicator_of_mem (show (x,y) ∈ D from hy),indicator_of_mem hb]
      · have hb : y ∉ ball x (1/(2:ℝ)^g) := by simpa only [mem_ball,dist_comm] using hy
        rw [indicator_of_notMem (show (x,y) ∉ D from hy),indicator_of_notMem hb]
    _ ≤ ∫⁻ _ : X, B ∂μ := lintegral_mono hp
    _ = B*μ univ := lintegral_const _
    _ ≤ B*1 := mul_le_mul_right hmass B
    _ = _ := mul_one _
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussianDirectionSlice_close_identity (ν : Measure (Sphere d)) [SFinite ν]
    (A : Fin h → Space d) (r ρ : ℝ) :
    ((gaussianDirectionSliceMeasure ν A r).prod (gaussianDirectionSliceMeasure ν A r))
        {z | dist z.1 z.2 < ρ} =
      (ENNReal.ofReal (r^(-(h:ℝ))))^2*gaussianDirectionCloseMass ν A r ρ := by
  have hD : MeasurableSet {z : Sphere d × Sphere d | dist z.1 z.2 < ρ} :=
    measurableSet_lt (by fun_prop) measurable_const
  simp only [gaussianDirectionSliceMeasure,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.smul_apply,smul_eq_mul,Measure.prod_restrict,Measure.restrict_apply hD,
    gaussianDirectionCloseMass,pow_two,mul_assoc]
theorem gaussian_direction_close_average (ν : Measure (Sphere d)) [SFinite ν] (r ρ : ℝ) :
    (∫⁻ A : Fin h → Space d, gaussianDirectionCloseMass ν A r ρ ∂gaussianRows d h) =
      ∫⁻ z in {z : Sphere d × Sphere d | dist z.1 z.2 < ρ},
        gaussianRows d h {A | ∀ i,
          |inner ℝ (z.1:Space d) (A i)| ≤ r ∧ |inner ℝ (z.2:Space d) (A i)| ≤ r} ∂ν.prod ν := by
  let D : Set (Sphere d × Sphere d) := {z | dist z.1 z.2 < ρ}
  let S : Set ((Fin h → Space d) × (Sphere d × Sphere d)) := {p | ∀ i,
    |inner ℝ (p.2.1:Space d) (p.1 i)| ≤ r ∧ |inner ℝ (p.2.2:Space d) (p.1 i)| ≤ r}
  have hD : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall,ofPred_and]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hsection (A : Fin h → Space d) : Prod.mk A ⁻¹' S =
      (gaussianDirectionBand A r) ×ˢ (gaussianDirectionBand A r) := by
    ext z
    simp only [S,gaussianDirectionBand,mem_preimage,mem_ofPred_eq,mem_prod]
    exact forall_and
  calc
    _ = ∫⁻ A : Fin h → Space d, ((ν.prod ν).restrict D) (Prod.mk A ⁻¹' S) ∂gaussianRows d h := by
      apply lintegral_congr
      intro A
      rw [hsection,Measure.restrict_apply
        ((gaussianDirectionBand_measurable A r).prod (gaussianDirectionBand_measurable A r))]
      simp only [gaussianDirectionCloseMass,D,inter_comm]
    _ = ((gaussianRows d h).prod ((ν.prod ν).restrict D)) S := (Measure.prod_apply hS).symm
    _ = _ := Measure.prod_apply_symm hS
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussianRowMap_adjoint_basis (A : Fin h → Space d) (i : Fin h) :
    (gaussianRowMap A).adjoint (EuclideanSpace.basisFun (Fin h) ℝ i) = A i := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left,EuclideanSpace.basisFun_inner,gaussianRowMap_apply]
  exact real_inner_comm _ _
theorem coordinate_norm_le_card_mul (x : Space h) {r : ℝ}
    (hx : ∀ i, |x i| ≤ r) : ‖x‖ ≤ (h:ℝ)*r := by
  calc
    _ = ‖∑ i : Fin h, x i • EuclideanSpace.basisFun (Fin h) ℝ i‖ := by
      exact congrArg norm ((EuclideanSpace.basisFun (Fin h) ℝ).sum_repr x).symm
    _ ≤ ∑ i : Fin h, ‖x i • EuclideanSpace.basisFun (Fin h) ℝ i‖ := norm_sum_le _ _
    _ = ∑ i : Fin h, |x i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul,Real.norm_eq_abs,(EuclideanSpace.basisFun (Fin h) ℝ).norm_eq_one,mul_one]
    _ ≤ ∑ _ : Fin h, r := Finset.sum_le_sum (fun i _ => hx i)
    _ = _ := by simp
theorem gaussianRowMap_norm_le_of_bands (A : Fin h → Space d) (x : Space d) {r : ℝ}
    (hx : ∀ i, |inner ℝ x (A i)| ≤ r) : ‖gaussianRowMap A x‖ ≤ (h:ℝ)*r :=
  coordinate_norm_le_card_mul _ (by simpa only [gaussianRowMap_apply] using hx)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators Matrix
variable {d : ℕ}
theorem euclideanColumnEquiv_symm_apply (v : Fin d → Space d)
    (hv : (euclideanColumnMatrix v).det ≠ 0) (x : Space d) :
    (euclideanColumnEquiv v hv).symm x = euclideanDualCoordinates v x := by
  have hh := euclideanDualCoordinates_column v hv ((euclideanColumnEquiv v hv).symm x)
  rw [← euclideanColumnEquiv_apply v hv,ContinuousLinearEquiv.apply_symm_apply] at hh
  exact hh.symm
theorem euclideanColumnMatrix_gram (v : Fin d → Space d) :
    Matrix.gram ℝ v = (euclideanColumnMatrix v)ᵀ * euclideanColumnMatrix v := by
  ext i j
  simp only [Matrix.gram_apply,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,
    Matrix.mul_apply,Matrix.transpose_apply,euclideanColumnMatrix,Matrix.of_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
theorem euclideanColumnMatrix_gram_sqrt (v : Fin d → Space d) :
    Real.sqrt (Matrix.gram ℝ v).det = |(euclideanColumnMatrix v).det| := by
  rw [euclideanColumnMatrix_gram,Matrix.det_mul,Matrix.det_transpose,← pow_two,Real.sqrt_sq_eq_abs]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Submodule InnerProductSpace
variable {d : ℕ}
theorem gramSchmidt_measurable (i : Fin d) :
    Measurable (fun v : Fin d → Space d => gramSchmidt ℝ v i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he : (fun v : Fin d → Space d => gramSchmidt ℝ v i) =
        fun v => v i - ∑ j ∈ Finset.Iio i, (ℝ ∙ gramSchmidt ℝ v j).starProjection (v i) :=
      funext (fun v => gramSchmidt_def ℝ v i)
    rw [he]
    simp_rw [starProjection_singleton]
    apply (measurable_pi_apply i).sub
    apply Finset.measurable_sum
    intro j hj
    have hg := ih j (Finset.mem_Iio.mp hj)
    change Measurable (fun v : Fin d → Space d =>
      (inner ℝ (gramSchmidt ℝ v j) (v i) / ‖gramSchmidt ℝ v j‖^2) • gramSchmidt ℝ v j)
    exact ((hg.inner (measurable_pi_apply i)).div (hg.norm.pow_const 2)).smul hg
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Submodule InnerProductSpace NormedSpace
open scoped BigOperators
variable {d : ℕ}
theorem inner_gramSchmidt_of_prefix_orthogonal (u : Space d) (v : Fin d → Space d)
    (i : Fin d) (h : ∀ j < i, inner ℝ u (v j) = 0) :
    inner ℝ u (gramSchmidt ℝ v i) = inner ℝ u (v i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [gramSchmidt_def]
    simp only [inner_sub_right, inner_sum, starProjection_singleton, inner_smul_right,
      RCLike.ofReal_real_eq_id, id_eq]
    have hz : (∑ j ∈ Finset.Iio i,
        (inner ℝ (gramSchmidt ℝ v j) (v i) / ‖gramSchmidt ℝ v j‖ ^ 2) *
          inner ℝ u (gramSchmidt ℝ v j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [ih j (Finset.mem_Iio.mp hj) (fun k hk => h k (hk.trans (Finset.mem_Iio.mp hj))),
        h j (Finset.mem_Iio.mp hj), mul_zero]
    rw [hz, sub_zero]
theorem exists_unit_prefix_normal (v : Fin d → Space d) (i : Fin d) :
    ∃ u : Space d, ‖u‖ = 1 ∧ ∀ j < i, inner ℝ u (v j) = 0 := by
  let b := gramSchmidtOrthonormalBasis (𝕜 := ℝ) (E := Space d)
    (show Module.finrank ℝ (Space d) = Fintype.card (Fin d) by simp) v
  exact ⟨b i, b.orthonormal.1 i, fun j hj =>
    gramSchmidtOrthonormalBasis_inv_triangular _ v hj⟩
theorem small_residual_fixed_slab (v : Fin d → Space d) (i : Fin d) :
    ∃ u : Space d, ‖u‖ = 1 ∧ ∀ w : Fin d → Space d,
      (∀ j < i, w j = v j) → |inner ℝ u (w i)| ≤ ‖gramSchmidt ℝ w i‖ := by
  obtain ⟨u,hu,horth⟩ := exists_unit_prefix_normal v i
  refine ⟨u,hu,fun w hw => ?_⟩
  have he := inner_gramSchmidt_of_prefix_orthogonal u w i (fun j hj => by rw [hw j hj]; exact horth j hj)
  rw [← he]
  simpa only [hu,one_mul] using abs_real_inner_le_norm u (gramSchmidt ℝ w i)
theorem normalized_direction_slab (u c x : Space d) {R r : ℝ}
    (hx : ‖c-x‖ ≤ R) (hr : 0 ≤ r)
    (h : |inner ℝ u (normalize (c-x))| ≤ r) :
    |inner ℝ u x-inner ℝ u c| ≤ R*r := by
  have he : inner ℝ u (c-x) = ‖c-x‖*inner ℝ u (normalize (c-x)) := by
    nth_rw 1 [← norm_smul_normalize (c-x)]
    rw [inner_smul_right]
  calc
    _ = |inner ℝ u (c-x)| := by rw [inner_sub_right,abs_sub_comm]
    _ = ‖c-x‖*|inner ℝ u (normalize (c-x))| := by rw [he,abs_mul,abs_of_nonneg (norm_nonneg _)]
    _ ≤ ‖c-x‖*r := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ ≤ R*r := mul_le_mul_of_nonneg_right hx hr
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open InnerProductSpace
open scoped BigOperators Matrix
variable {d : ℕ}
theorem gram_volume_eq_abs_basis_det (b : OrthonormalBasis (Fin d) ℝ (Space d))
    (v : Fin d → Space d) :
    Real.sqrt (Matrix.gram ℝ v).det = |b.toBasis.det v| := by
  rw [Matrix.gram_eq_conjTranspose_mul b v, Matrix.det_mul, Matrix.det_conjTranspose]
  change Real.sqrt ((b.toBasis.det v)*(b.toBasis.det v)) = _
  rw [← pow_two, Real.sqrt_sq_eq_abs]
theorem gramSchmidt_basis_diagonal_abs (v : Fin d → Space d) (i : Fin d) :
    |inner ℝ (gramSchmidtOrthonormalBasis
      (show Module.finrank ℝ (Space d) = Fintype.card (Fin d) by simp) v i) (v i)| =
      ‖gramSchmidt ℝ v i‖ := by
  let w := gramSchmidt ℝ v i
  have he : inner ℝ w (v i) = ‖w‖^2 := by
    have hh := inner_gramSchmidt_of_prefix_orthogonal w v i
      (fun j hj => gramSchmidt_inv_triangular ℝ v hj)
    rw [← hh,real_inner_self_eq_norm_sq]
  by_cases hw : w = 0
  · have hz : gramSchmidtNormed ℝ v i = 0 := by
      simp [gramSchmidtNormed, show gramSchmidt ℝ v i = 0 from hw]
    rw [inner_gramSchmidtOrthonormalBasis_eq_zero _ hz]
    change |(0:ℝ)| = ‖w‖
    simp only [hw,abs_zero,norm_zero]
  · have hz : gramSchmidtNormed ℝ v i ≠ 0 := by
      simp only [gramSchmidtNormed]
      exact smul_ne_zero (inv_ne_zero (by exact_mod_cast (norm_ne_zero_iff.mpr hw))) hw
    rw [gramSchmidtOrthonormalBasis_apply _ hz]
    change |inner ℝ (‖w‖⁻¹ • w) (v i)| = ‖w‖
    rw [real_inner_smul_left,he,pow_two,← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw),one_mul,abs_of_nonneg (norm_nonneg w)]
theorem gram_volume_eq_residual_product (v : Fin d → Space d) :
    Real.sqrt (Matrix.gram ℝ v).det = ∏ i, ‖gramSchmidt ℝ v i‖ := by
  let b := gramSchmidtOrthonormalBasis
    (show Module.finrank ℝ (Space d) = Fintype.card (Fin d) by simp) v
  rw [gram_volume_eq_abs_basis_det b v]
  change |(gramSchmidtOrthonormalBasis _ v).toBasis.det v| = _
  rw [gramSchmidtOrthonormalBasis_det,Finset.abs_prod]
  exact Finset.prod_congr rfl (fun i _ => gramSchmidt_basis_diagonal_abs v i)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X : Type} [MeasurableSpace X] {n : ℕ}
theorem pi_measure_le_of_coordinate_sections (μ : Measure X) [IsFiniteMeasure μ]
    (i : Fin (n+1)) (E : Set (Fin (n+1) → X)) (hE : MeasurableSet E) (C : ℝ≥0∞)
    (hsec : ∀ y : Fin n → X, μ {x | i.insertNth x y ∈ E} ≤ C) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) E ≤ C*(μ univ)^n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).symm
  have he : (Measure.pi (fun _ : Fin (n+1) => μ)) E =
      (μ.prod (Measure.pi (fun _ : Fin n => μ))) (e.symm ⁻¹' E) := by
    rw [← hm.map_eq,Measure.map_apply hm.measurable hE]
  rw [he,Measure.prod_apply_symm (hE.preimage e.symm.measurable)]
  calc
    _ ≤ ∫⁻ _y : Fin n → X, C ∂Measure.pi (fun _ => μ) := by
      apply lintegral_mono
      intro y
      exact hsec y
    _ = _ := by simp only [lintegral_const,Measure.pi_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory InnerProductSpace NormedSpace
open scoped ENNReal BigOperators
variable {n : ℕ}
theorem radialPinTuple_measurable (c : Space (n+1)) : Measurable (radialPinTuple c) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold radialPinTuple NormedSpace.normalize
  fun_prop
theorem radialResidualBad_measurable (c : Space (n+1)) (r : ℝ) (i : Fin (n+1)) :
    MeasurableSet (radialResidualBad c r i) :=
  measurableSet_lt ((gramSchmidt_measurable i).comp (radialPinTuple_measurable c)).norm
    measurable_const
theorem radial_residual_bad_mass (μ : Measure (Space (n+1))) [IsFiniteMeasure μ]
    (c : Space (n+1)) {r R : ℝ} (hr : 0 ≤ r)
    (hR : ∀ᵐ x ∂μ, ‖c-x‖ ≤ R) (K : ℝ≥0∞)
    (hslab : ∀ u : Space (n+1), ‖u‖ = 1 →
      μ {x | |inner ℝ u x-inner ℝ u c| ≤ R*r} ≤ K) (i : Fin (n+1)) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) (radialResidualBad c r i) ≤ K*(μ univ)^n := by
  apply pi_measure_le_of_coordinate_sections μ i _ (radialResidualBad_measurable c r i) K
  intro y
  let v := radialPinTuple c (i.insertNth 0 y)
  obtain ⟨u,hu,hinner⟩ := small_residual_fixed_slab v i
  apply (measure_mono_ae (t := {x | |inner ℝ u x-inner ℝ u c| ≤ R*r}) ?_).trans (hslab u hu)
  filter_upwards [hR] with x hx
  intro hb
  have hprefix : ∀ j < i, radialPinTuple c (i.insertNth x y) j = v j := by
    intro j hj
    dsimp [radialPinTuple,v]
    rw [Fin.insertNth_apply_below hj,Fin.insertNth_apply_below hj]
  have hi := hinner (radialPinTuple c (i.insertNth x y)) hprefix
  have hb' : ‖gramSchmidt ℝ (radialPinTuple c (i.insertNth x y)) i‖ < r := hb
  have hsmall := hi.trans hb'.le
  simp only [radialPinTuple,Fin.insertNth_apply_same] at hsmall
  exact normalized_direction_slab u c x hx hr hsmall
theorem radialTupleBad_measurable (c : Space (n+1)) (r : ℝ) :
    MeasurableSet (radialTupleBad c r) :=
  MeasurableSet.iUnion (radialResidualBad_measurable c r)
theorem radial_bad_tuple_mass (μ : Measure (Space (n+1))) [IsFiniteMeasure μ]
    (c : Space (n+1)) {r R : ℝ} (hr : 0 ≤ r)
    (hR : ∀ᵐ x ∂μ, ‖c-x‖ ≤ R) (K : ℝ≥0∞)
    (hslab : ∀ u : Space (n+1), ‖u‖ = 1 →
      μ {x | |inner ℝ u x-inner ℝ u c| ≤ R*r} ≤ K) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) (radialTupleBad c r) ≤
      (n+1:ℝ≥0∞)*K*(μ univ)^n := by
  calc
    _ ≤ ∑ i : Fin (n+1),
        (Measure.pi (fun _ : Fin (n+1) => μ)) (radialResidualBad c r i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin (n+1), K*(μ univ)^n := Finset.sum_le_sum
      (fun i _ => radial_residual_bad_mass μ c hr hR K hslab i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one,mul_assoc]
theorem radial_good_tuple_gram (c : Space (n+1)) {r : ℝ} (hr : 0 < r)
    (w : Fin (n+1) → Space (n+1)) (hw : w ∉ radialTupleBad c r) :
    (∀ i, ‖radialPinTuple c w i‖ = 1) ∧
      r^(n+1) ≤ Real.sqrt (Matrix.gram ℝ (radialPinTuple c w)).det := by
  have hn (i : Fin (n+1)) : r ≤ ‖gramSchmidt ℝ (radialPinTuple c w) i‖ := by
    by_contra! hi
    exact hw (mem_iUnion.mpr ⟨i,hi⟩)
  constructor
  · intro i
    have hne : c-w i ≠ 0 := by
      intro hz
      have hv : radialPinTuple c w i = 0 := by simp [radialPinTuple,hz]
      have hg : gramSchmidt ℝ (radialPinTuple c w) i = 0 := by
        rw [gramSchmidt_def,hv]
        simp
      have hi := hn i
      rw [hg,norm_zero] at hi
      exact (not_le_of_gt hr) hi
    exact norm_normalize hne
  · rw [gram_volume_eq_residual_product]
    calc
      r^(n+1) = ∏ _i : Fin (n+1), r := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hr.le) (fun i _ => hn i)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem measurable_normalized_vector {X : Type} [MeasurableSpace X]
    {f : X → Space d} (hf : Measurable f) :
    Measurable (fun x => NormedSpace.normalize (f x)) :=
  hf.norm.inv.smul hf
theorem measurable_perpendicular_vectors {X : Type} [MeasurableSpace X]
    {v z : X → Space d} (hv : Measurable v) (hz : Measurable z) :
    Measurable (fun x => perpendicularPart (v x) (z x)) := by
  have hi : Measurable (fun x => inner ℝ (v x) (z x)) := hv.inner hz
  exact hz.sub (hi.smul hv)
theorem radialTubeMass_measurable (μ : Measure (Space d)) [SFinite μ] (W : ℝ) :
    Measurable (radialTubeMass μ W) := by
  let A : Set ((Space d × Space d) × Space d) :=
    {q | ‖perpendicularPart (normalize (q.1.1-q.1.2)) (q.2-q.1.2)‖ ≤ W}
  have hA : MeasurableSet A := by
    have hv : Measurable (fun q : (Space d × Space d) × Space d =>
        NormedSpace.normalize (q.1.1-q.1.2)) :=
      measurable_normalized_vector (measurable_fst.fst.sub measurable_fst.snd)
    have hy : Measurable (fun q : (Space d × Space d) × Space d => q.2-q.1.2) :=
      measurable_snd.sub measurable_fst.snd
    exact measurableSet_le (measurable_perpendicular_vectors hv hy).norm measurable_const
  exact measurable_measure_prodMk_left hA
theorem troublesomePair_measurable (μ : Measure (Space d)) [SFinite μ]
    (c : Space d) (r D B W : ℝ) (F : ℝ≥0∞) :
    MeasurableSet (troublesomePair μ c r D B W F) := by
  have h₁ : MeasurableSet {p : Space d × Space d | r ≤ ‖c-p.2‖} :=
    measurableSet_le measurable_const (by fun_prop)
  have h₂ : MeasurableSet {p : Space d × Space d | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have h₃ : MeasurableSet {p : Space d × Space d | ‖p.1-c‖ ≤ D} :=
    measurableSet_le (by fun_prop) measurable_const
  have h₄ : MeasurableSet {p : Space d × Space d | ‖p.1‖ ≤ B} :=
    measurableSet_le (by fun_prop) measurable_const
  exact h₁.inter (h₂.inter (h₃.inter (h₄.inter
    (measurableSet_lt measurable_const (radialTubeMass_measurable μ W)))))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem originalRadialSphereLaw_apply (w₀ : Sphere d) (ν : Measure (Space d))
    (G : Set (Space d × Space d)) (z : Space d) (B : Set (Sphere d)) (hB : MeasurableSet B) :
    originalRadialSphereLaw w₀ ν G z B =
      ν {x | (z,x) ∈ G ∧ normalizeToSphere w₀ (x-z) ∈ B} := by
  have hm : Measurable (fun x : Space d => normalizeToSphere w₀ (x-z)) :=
    (normalizeToSphere_measurable w₀).comp (measurable_id.sub measurable_const)
  rw [originalRadialSphereLaw,Measure.map_apply hm hB,Measure.restrict_apply (hB.preimage hm)]
  congr 1
  ext x
  exact and_comm
theorem originalRadialSphereLaw_mass_le (w₀ : Sphere d) (ν : Measure (Space d))
    (G : Set (Space d × Space d)) (z : Space d) :
    originalRadialSphereLaw w₀ ν G z Set.univ ≤ ν Set.univ := by
  rw [originalRadialSphereLaw_apply w₀ ν G z Set.univ MeasurableSet.univ]
  exact measure_mono (subset_univ _)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem radialCollisionRelation_measurable (δ : ℝ) :
    MeasurableSet {p : (Space d × Space d) × Space d |
      dist (normalize (p.2-p.1.2)) (normalize (p.1.1-p.1.2)) ≤ δ} := by
  exact measurableSet_le
    ((measurable_normalized_vector (measurable_snd.sub measurable_fst.snd)).dist
      (measurable_normalized_vector (measurable_fst.fst.sub measurable_fst.snd)))
    measurable_const
theorem radialCollisionMass_measurable (μ : Measure (Space d)) [SFinite μ] (δ : ℝ) :
    Measurable (radialCollisionMass μ δ) :=
  measurable_measure_prodMk_left (radialCollisionRelation_measurable δ)
theorem radial_collision_original_pin_fubini (μ ν : Measure (Space d))
    [SFinite μ] [SFinite ν] (G : Set (Space d × Space d)) (_hG : MeasurableSet G)
    (z : Space d) (δ : ℝ) :
    (∫⁻ x in {x | (z,x) ∈ G}, radialCollisionMass μ δ (z,x) ∂ν) =
      ∫⁻ y, ν {x | (z,x) ∈ G ∧
        dist (normalize (y-x)) (normalize (z-x)) ≤ δ} ∂μ := by
  let A : Set (Space d × Space d) :=
    {p | dist (normalize (p.2-p.1)) (normalize (z-p.1)) ≤ δ}
  have hA : MeasurableSet A := by
    exact measurableSet_le
      ((measurable_normalized_vector (measurable_snd.sub measurable_fst)).dist
        (measurable_normalized_vector (measurable_const.sub measurable_fst)))
      measurable_const
  calc
    _ = ((ν.restrict {x | (z,x) ∈ G}).prod μ) A := (Measure.prod_apply hA).symm
    _ = ∫⁻ y, (ν.restrict {x | (z,x) ∈ G}) {x | (x,y) ∈ A} ∂μ :=
      Measure.prod_apply_symm hA
    _ = _ := by
      apply lintegral_congr
      intro y
      have hAy : MeasurableSet {x : Space d | (x,y) ∈ A} :=
        hA.preimage (measurable_id.prodMk measurable_const)
      rw [Measure.restrict_apply hAy]
      congr 1
      ext x
      simp only [A,mem_inter_iff,mem_ofPred_eq]
      exact and_comm
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem zoomPairSet_measurable (e : Space d ≃ₜ Space d)
    {G : Set (Space d × Space d)} (hG : MeasurableSet G) : MeasurableSet (zoomPairSet e G) :=
  hG.preimage (e.symm.measurable.prodMap e.symm.measurable)
theorem radial_collision_zoom (μ : Measure (Space d)) {a : ℝ} (ha : 0 < a)
    (c z x : Space d) (θ : ℝ) :
    radialCollisionMass (Measure.map (radialZoom a ha.ne' c) μ) θ
      (radialZoom a ha.ne' c z,radialZoom a ha.ne' c x) = radialCollisionMass μ θ (z,x) := by
  let e := radialZoom a ha.ne' c
  unfold radialCollisionMass
  rw [Measure.map_apply e.measurable (by
    apply measurableSet_le _ measurable_const
    exact (measurable_normalized_vector (measurable_id.sub measurable_const)).dist measurable_const)]
  congr 1
  ext y
  dsimp only [e]
  simp only [mem_preimage,mem_ofPred_eq,radialZoom_sub,normalize_smul_of_pos ha]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem radialZoom_preimage_ball {a : ℝ} (ha : 0 < a) (c x : Space d) (r : ℝ) :
    radialZoom a ha.ne' c ⁻¹' Metric.ball x r = Metric.ball (c+a⁻¹ • x) (r/a) := by
  ext z
  have he : a • (z-c)-x = a • (z-(c+a⁻¹ • x)) := by
    simp only [smul_sub,smul_add,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    abel
  simp only [mem_preimage,Metric.mem_ball,dist_eq_norm,radialZoom_apply]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos ha,lt_div_iff₀ ha]
  rw [mul_comm a]
theorem radialZoom_ball_apply (μ : Measure (Space d)) {a : ℝ} (ha : 0 < a)
    (c x : Space d) (r : ℝ) :
    Measure.map (radialZoom a ha.ne' c) μ (Metric.ball x r) =
      μ (Metric.ball (c+a⁻¹ • x) (r/a)) := by
  rw [Measure.map_apply (radialZoom a ha.ne' c).measurable Metric.isOpen_ball.measurableSet,
    radialZoom_preimage_ball ha]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem radialZoom_norm {a : ℝ} (ha : 0 < a) (c x : Space d) :
    ‖radialZoom a ha.ne' c x‖ = a*‖x-c‖ := by
  rw [radialZoom_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
theorem radialZoom_frostman_bound (μ : Measure (Space d))
    {a δ K s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K) (hs : 0 ≤ s)
    (hmass : μ univ ≤ 1) (c : Space d)
    (hball : ∀ x : Space d, ∀ r : ℝ, δ ≤ r → r ≤ 1 →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (K*r^s)) :
    ∀ x : Space d, ∀ r : ℝ, 0 < r → δ ≤ r →
      Measure.map (radialZoom a ha.ne' c) μ (Metric.ball x r) ≤
        ENNReal.ofReal (K*a^(-s)*r^s) := by
  intro x r hr hδ
  rw [radialZoom_ball_apply μ ha]
  have hratio : 0 < r/a := div_pos hr ha
  have hrra : r ≤ r/a := (le_div_iff₀ ha).mpr (mul_le_of_le_one_right hr.le ha1)
  have he : K*(r/a)^s = K*a^(-s)*r^s := by
    rw [Real.div_rpow hr.le ha.le,div_eq_mul_inv,← Real.rpow_neg ha.le]
    ring
  rw [← he]
  by_cases hr1 : r/a ≤ 1
  · exact hball _ _ (hδ.trans hrra) hr1
  · have hp : 1 ≤ (r/a)^s := Real.one_le_rpow (le_of_not_ge hr1) hs
    have hcoeff : 1 ≤ K*(r/a)^s := by nlinarith
    exact ((measure_mono (subset_univ _)).trans hmass).trans
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hcoeff)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem thin_tube_bootstrap_endpoint (k : ℕ) (A : Set ℝ)
    (hclosed : IsClosed A) (hstart : (k : ℝ) - 1 ∈ A)
    (hupper : ∀ q ∈ A, q ≤ (k : ℝ) - 1 / 2)
    (himprove : ∀ q ∈ A, q < (k : ℝ) - 1 / 2 → ∃ q' ∈ A, q < q') :
    (k : ℝ) - 1 / 2 ∈ A := by
  have hnonempty : A.Nonempty := ⟨_, hstart⟩
  have hbounded : BddAbove A := ⟨(k : ℝ) - 1 / 2, hupper⟩
  have hsup : sSup A ∈ A := hclosed.csSup_mem hnonempty hbounded
  have hsup_upper : sSup A ≤ (k : ℝ) - 1 / 2 := hupper _ hsup
  by_cases heq : sSup A = (k : ℝ) - 1 / 2
  · exact heq ▸ hsup
  · obtain ⟨q, hq, hlt⟩ := himprove _ hsup (lt_of_le_of_ne hsup_upper heq)
    exact False.elim ((not_lt_of_ge (le_csSup hbounded hq)) hlt)
theorem cap_exponent_loss_transfer {R u q q' e : ℝ}
    (hR : 1 ≤ R) (hu : R⁻¹ ≤ u) (hqq : q ≤ q') (hgap : q' - q ≤ e) :
    u ^ q ≤ R ^ e * u ^ q' := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hupos : 0 < u := (inv_pos.mpr hRpos).trans_le hu
  have hcompare : u ^ (q - q') ≤ R ^ e := by
    calc
      u ^ (q - q') ≤ (R⁻¹) ^ (q - q') :=
        Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hRpos) hu (sub_nonpos.mpr hqq)
      _ = R ^ (q' - q) := by
        rw [← Real.rpow_neg_eq_inv_rpow]
        congr 1
        ring
      _ ≤ R ^ e := Real.rpow_le_rpow_of_exponent_le hR hgap
  calc
    u ^ q = u ^ (q - q') * u ^ q' := by
      rw [← Real.rpow_add hupos]
      congr 1
      ring
    _ ≤ R ^ e * u ^ q' := mul_le_mul_of_nonneg_right hcompare (Real.rpow_nonneg hupos.le _)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter
open scoped ENNReal Topology
private theorem cap_power_change {R u q q' a : ℝ}
    (hR : 1 ≤ R) (hu : R⁻¹ ≤ u) (hu1 : u ≤ 1)
    (ha : 0 ≤ a) (hgap : q' - q ≤ a) : u ^ q ≤ R ^ a * u ^ q' := by
  by_cases hqq : q ≤ q'
  · exact cap_exponent_loss_transfer hR hu hqq hgap
  · have hupos : 0 < u := (inv_pos.mpr (zero_lt_one.trans_le hR)).trans_le hu
    have hp := Real.rpow_le_rpow_of_exponent_ge hupos hu1 (not_le.mp hqq).le
    exact hp.trans (le_mul_of_one_le_left (Real.rpow_nonneg hupos.le _) (Real.one_le_rpow hR ha))
private theorem cap_bound_change {R u q q' e a : ℝ}
    (hR : 1 ≤ R) (hu : R⁻¹ ≤ u) (hu1 : u ≤ 1)
    (ha : 0 ≤ a) (hgap : q' - q ≤ a) :
    R ^ e * u ^ q ≤ R ^ (e + a) * u ^ q' := by
  calc
    R ^ e * u ^ q ≤ R ^ e * (R ^ a * u ^ q') :=
      mul_le_mul_of_nonneg_left (cap_power_change hR hu hu1 ha hgap) (Real.rpow_nonneg (by linarith) _)
    _ = R ^ (e + a) * u ^ q' := by
      rw [Real.rpow_add (zero_lt_one.trans_le hR)]
      ring
theorem RadialCapBound.change_exponent {d N : ℕ} {μ ν : ProbabilityMeasure (Space d)}
    {G : Set (Space d × Space d)} {e q q' a : ℝ}
    (h : RadialCapBound μ ν G N e q) (ha : 0 ≤ a) (hgap : q' - q ≤ a) :
    RadialCapBound μ ν G N (e + a) q' := by
  have hR : 1 ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  constructor
  · intro x hx w hw u hu hu1
    exact (h.1 x hx w hw u hu hu1).trans
      (ENNReal.ofReal_le_ofReal (cap_bound_change hR hu hu1 ha hgap))
  · intro y hy w hw u hu hu1
    exact (h.2 y hy w hw u hu hu1).trans
      (ENNReal.ofReal_le_ofReal (cap_bound_change hR hu hu1 ha hgap))
theorem RadialCapBound.mono {d N : ℕ} {μ ν : ProbabilityMeasure (Space d)}
    {G H : Set (Space d × Space d)} {e q : ℝ}
    (h : RadialCapBound μ ν G N e q) (hHG : H ⊆ G) :
    RadialCapBound μ ν H N e q := by
  constructor
  · intro x hx w hw u hu hu1
    have hsets : {y | (x, y) ∈ H ∧ dist (radialDirection x y) w < u} ⊆
        {y | (x, y) ∈ G ∧ dist (radialDirection x y) w < u} := by
      rintro y ⟨hy, hd⟩
      exact ⟨hHG hy, hd⟩
    exact (measure_mono hsets).trans (h.1 x hx w hw u hu hu1)
  · intro y hy w hw u hu hu1
    have hsets : {x | (x, y) ∈ H ∧ dist (radialDirection y x) w < u} ⊆
        {x | (x, y) ∈ G ∧ dist (radialDirection y x) w < u} := by
      rintro x ⟨hx, hd⟩
      exact ⟨hHG hx, hd⟩
    exact (measure_mono hsets).trans (h.2 y hy w hw u hu hu1)
theorem CapAvailable.restrict {d : ℕ} {μ ν : ProbabilityMeasure (Space d)}
    {Γ Γ' : ℕ → Set (Space d × Space d)} {q : ℝ}
    (hq : CapAvailable μ ν Γ q) (hΓ' : ∀ N, MeasurableSet (Γ' N))
    (hsub : ∀ N, Γ' N ⊆ Γ N) : CapAvailable μ ν Γ' q := by
  intro e he
  obtain ⟨c, C, hc, hC, K, hK⟩ := hq e he
  refine ⟨c, C, hc, hC, K, ?_⟩
  intro N hN
  obtain ⟨B, hB, _, hmass, hcap⟩ := hK N hN
  refine ⟨B ∩ Γ' N, hB.inter (hΓ' N), inter_subset_right,
    (measure_mono inter_subset_left).trans hmass, hcap.mono ?_⟩
  intro z hz
  exact ⟨hsub N hz.1, fun hb => hz.2 ⟨hb, hz.1⟩⟩
theorem CapAvailable.mono {d : ℕ} {μ ν : ProbabilityMeasure (Space d)}
    {Γ : ℕ → Set (Space d × Space d)} {q q' : ℝ}
    (hq : CapAvailable μ ν Γ q) (hqq : q' ≤ q) : CapAvailable μ ν Γ q' := by
  intro e he
  obtain ⟨c, C, hc, hC, K, hK⟩ := hq e he
  refine ⟨c, C, hc, hC, K, ?_⟩
  intro N hN
  obtain ⟨B, hB, hsub, hmass, hcap⟩ := hK N hN
  refine ⟨B, hB, hsub, hmass, ?_⟩
  simpa using hcap.change_exponent (le_refl (0 : ℝ)) (sub_nonpos.mpr hqq)
theorem isClosed_capAvailable {d : ℕ} (μ ν : ProbabilityMeasure (Space d))
    (Γ : ℕ → Set (Space d × Space d)) :
    IsClosed {q : ℝ | CapAvailable μ ν Γ q} := by
  apply isClosed_of_closure_subset
  intro q hq e he
  obtain ⟨q₀, hq₀, hdist⟩ := Metric.mem_closure_iff.1 hq (e / 2) (by linarith)
  obtain ⟨c, C, hc, hC, K, hK⟩ := hq₀ (e / 2) (by linarith)
  refine ⟨c, C, hc, hC, K, ?_⟩
  intro N hN
  obtain ⟨B, hB, hsub, hmass, hcap⟩ := hK N hN
  refine ⟨B, hB, hsub, hmass, ?_⟩
  have hgap : q - q₀ ≤ e / 2 := by
    rw [Real.dist_eq] at hdist
    exact le_of_lt ((le_abs_self _).trans_lt hdist)
  convert hcap.change_exponent (by linarith : (0 : ℝ) ≤ e / 2) hgap using 1 <;> (first | rfl | ring)
theorem capAvailable_half_integer {d : ℕ} (k : ℕ)
    (μ ν : ProbabilityMeasure (Space d)) (Γ : ℕ → Set (Space d × Space d))
    (hstart : CapAvailable μ ν Γ ((k : ℝ) - 1))
    (himprove : ∀ q : ℝ, (k : ℝ) - 1 ≤ q → q < (k : ℝ) - 1 / 2 →
      CapAvailable μ ν Γ q →
      ∃ q' : ℝ, q < q' ∧ q' ≤ (k : ℝ) - 1 / 2 ∧ CapAvailable μ ν Γ q') :
    CapAvailable μ ν Γ ((k : ℝ) - 1 / 2) := by
  let A := Set.Icc ((k : ℝ) - 1) ((k : ℝ) - 1 / 2) ∩
    {q : ℝ | CapAvailable μ ν Γ q}
  have hclosed : IsClosed A := isClosed_Icc.inter (isClosed_capAvailable μ ν Γ)
  have hfirst : (k : ℝ) - 1 ∈ A := ⟨⟨le_rfl, by linarith⟩, hstart⟩
  have hstep : ∀ q ∈ A, q < (k : ℝ) - 1 / 2 → ∃ q' ∈ A, q < q' := by
    intro q hq hqlt
    obtain ⟨q', hqq', hq'upper, hq'available⟩ := himprove q hq.1.1 hqlt hq.2
    exact ⟨q', ⟨⟨hq.1.1.trans hqq'.le, hq'upper⟩, hq'available⟩, hqq'⟩
  exact (thin_tube_bootstrap_endpoint k A hclosed hfirst (fun q hq => hq.1.2) hstep).2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
theorem noAtoms_of_frostman {d : ℕ} (μ : Measure (Space d)) {s C : ℝ}
    (hs : 0 < s) (hb : FrostmanBallBound (μ : Measure (Space d)) s C) : NullSingletonClass μ := by
  constructor
  intro x
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (C * r^s)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => ENNReal.ofReal (C * r^s)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hs.le))
    simpa only [Real.zero_rpow hs.ne', mul_zero, ENNReal.ofReal_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.mpr (mem_ball_self hr))).trans (hb x r hr)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem radialZoom_full_frostman (μ : Measure (Space d))
    {a s C : ℝ} (ha : 0 < a) (c : Space d) (hfrost : FrostmanBallBound μ s C) :
    FrostmanBallBound (Measure.map (radialZoom a ha.ne' c) μ) s (C*a^(-s)) := by
  intro x r hr
  rw [radialZoom_ball_apply μ ha]
  have he : C*(r/a)^s = (C*a^(-s))*r^s := by
    rw [Real.div_rpow hr.le ha.le,Real.rpow_neg ha.le]
    ring
  rw [← he]
  exact hfrost _ _ (div_pos hr ha)
theorem radialZoom_zero_slab (μ : Measure (Space d))
    {a : ℝ} (ha : 0 < a) (w : Space d) (t r : ℝ) :
    Measure.map (radialZoom a ha.ne' (0:Space d)) μ
      {y | |inner ℝ w y-a*t| ≤ a*r} = μ {x | |inner ℝ w x-t| ≤ r} := by
  rw [Measure.map_apply (radialZoom a ha.ne' (0:Space d)).measurable
    (measurableSet_le (by fun_prop) measurable_const)]
  congr 1
  ext x
  simp only [mem_preimage,mem_ofPred_eq,radialZoom_apply,sub_zero,inner_smul_right]
  rw [show a*inner ℝ w x-a*t = a*(inner ℝ w x-t) by ring,abs_mul,abs_of_pos ha]
  exact mul_le_mul_iff_right₀ ha
theorem pullback_affine_slab {a R t : ℝ} (ha : 0 < a) (w x : Space d)
    (h : |inner ℝ w (a • x)-t| ≤ R) : |inner ℝ w x-t/a| ≤ R/a := by
  have he : inner ℝ w x-t/a = (inner ℝ w (a • x)-t)/a := by
    rw [inner_smul_right]
    field_simp
  rw [he,abs_div,abs_of_pos ha]
  exact div_le_div_of_nonneg_right h ha.le
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Filter PlanarFalconer
open scoped ENNReal Topology
variable {d : ℕ}
theorem euclidean_riesz_kernel_majorant (x y : Space d) {u : ℝ} (hu : 0 < u) (hxy : x ≠ y) :
    (edist x y)^(-u) ≤ 1 + ∑' n : ℕ, euclideanEnergyMajorant x u n y := by
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have heq : (edist x y)^(-u) = ENNReal.ofReal ((dist x y)^(-u)) := by
    rw [edist_dist, ENNReal.ofReal_rpow_of_pos hd]
  rw [heq]
  by_cases hlarge : 1 ≤ dist x y
  · have hle : (dist x y)^(-u) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
        hlarge (neg_nonpos.mpr hu.le)
    exact (show ENNReal.ofReal ((dist x y)^(-u)) ≤ 1 by
      simpa using ENNReal.ofReal_le_ofReal hle).trans (le_add_right le_rfl)
  · obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one hd (le_of_not_ge hlarge)
      (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
    have hlo' : energyScale n/2 < dist x y := by
      simpa [energyScale,pow_succ,div_eq_mul_inv] using hlo
    have hball : y ∈ ball x (2*energyScale n) := by
      rw [mem_ball, dist_comm]
      have hpos := energyScale_pos n
      change dist x y ≤ energyScale n at hhi
      linarith
    have hpoint : (edist x y)^(-u) ≤ euclideanEnergyMajorant x u n y := by
      rw [heq, euclideanEnergyMajorant, indicator_of_mem hball]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
        (div_pos (energyScale_pos n) (by norm_num)) hlo'.le (by linarith))
    rw [heq] at hpoint
    exact hpoint.trans ((ENNReal.le_tsum (f := fun index : ℕ =>
      euclideanEnergyMajorant x u index y) n).trans (le_add_left le_rfl))
theorem euclidean_energy_term_integral_le (μ : Measure (Space d)) {s C : ℝ}
    (hb : FrostmanBallBound μ s C) (x : Space d) (u : ℝ) (n : ℕ) :
    (∫⁻ y, euclideanEnergyMajorant x u n y ∂μ) ≤
      ENNReal.ofReal ((1/2 : ℝ)^(-u)*C*2^s) *
        (ENNReal.ofReal ((1/2 : ℝ)^(s-u)))^n := by
  rw [euclideanEnergyMajorant, lintegral_indicator_const measurableSet_ball]
  calc
    _ ≤ ENNReal.ofReal ((energyScale n/2)^(-u)) *
        ENNReal.ofReal (C*(2*energyScale n)^s) :=
      mul_le_mul_right (hb x _ (mul_pos (by norm_num) (energyScale_pos n))) _
    _ = ENNReal.ofReal (((1/2 : ℝ)^(-u)*C*2^s) * ((1/2 : ℝ)^(s-u))^n) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg
        (div_nonneg (energyScale_pos n).le (by norm_num)) _), energy_scale_identity]
    _ = _ := by
      rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (by positivity)]
theorem euclidean_riesz_potential_uniform_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {s C u : ℝ} (hu : 0 < u) (hus : u < s) (hb : FrostmanBallBound μ s C) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ x, euclideanRieszPotential μ u x ≤ B := by
  let := noAtoms_of_frostman μ (hu.trans hus) hb
  let a : ℝ≥0∞ := ENNReal.ofReal ((1/2 : ℝ)^(s-u))
  let D : ℝ≥0∞ := ENNReal.ofReal ((1/2 : ℝ)^(-u)*C*2^s)
  have ha : a < 1 := by
    exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hus))
  have hsum : (∑' n : ℕ, a^n) < ∞ := tsum_geometric_lt_top.mpr ha
  refine ⟨μ univ + D * ∑' n : ℕ, a^n,
    ENNReal.add_lt_top.mpr ⟨measure_lt_top μ univ,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum⟩,?_⟩
  intro x
  have hm (n : ℕ) : Measurable (euclideanEnergyMajorant x u n) :=
    measurable_const.indicator measurableSet_ball
  have hxy : ∀ᵐ y ∂μ, x ≠ y := by
    rw [ae_iff]
    simp
  calc
    euclideanRieszPotential μ u x ≤ ∫⁻ y, 1 + ∑' n : ℕ, euclideanEnergyMajorant x u n y ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hxy] with y hy
      exact euclidean_riesz_kernel_majorant x y hu hy
    _ = μ univ + ∑' n : ℕ, ∫⁻ y, euclideanEnergyMajorant x u n y ∂μ := by
      rw [lintegral_add_left measurable_const, lintegral_tsum (fun n => (hm n).aemeasurable)]
      simp
    _ ≤ μ univ + ∑' n : ℕ, D*a^n :=
      add_le_add_right (ENNReal.tsum_le_tsum (fun n => euclidean_energy_term_integral_le μ hb x u n)) _
    _ = _ := by rw [ENNReal.tsum_mul_left]
theorem rieszEnergyOn_lt_top_of_frostman (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {s C u : ℝ} (hu : 0 < u) (hus : u < s) (hb : FrostmanBallBound μ s C) :
    PlanarFalconer.rieszEnergyOn μ u < ∞ := by
  obtain ⟨B,hB,hpot⟩ := euclidean_riesz_potential_uniform_bound μ hu hus hb
  rw [PlanarFalconer.rieszEnergyOn,lintegral_prod _ (by fun_prop)]
  calc
    _ ≤ ∫⁻ _ : Space d, B ∂μ := lintegral_mono hpot
    _ = B*μ univ := lintegral_const B
    _ < ∞ := ENNReal.mul_lt_top hB (measure_lt_top μ univ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Filter PlanarFalconer
open scoped ENNReal Topology
variable {d : ℕ}
theorem rieszSmallBallBound_lt_top {s C u : ℝ} (hus : u < s) :
    rieszSmallBallBound s C u < ∞ := by
  have ha : ENNReal.ofReal ((1/2:ℝ)^(s-u)) < 1 :=
    ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hus))
  exact ENNReal.add_lt_top.mpr ⟨by simp,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_geometric_lt_top.mpr ha)⟩
theorem singleton_eq_zero_of_point_frostman (μ : Measure (Space d)) (x : Space d)
    {s C : ℝ} (hs : 0 < s)
    (hb : ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^s)) : μ {x} = 0 := by
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (C * r^s)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => ENNReal.ofReal (C * r^s)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hs.le))
    simpa only [Real.zero_rpow hs.ne', mul_zero, ENNReal.ofReal_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.mpr (mem_ball_self hr))).trans (hb r hr)
theorem point_energy_term_integral_le (μ : Measure (Space d)) {s C : ℝ}
    (x : Space d) (hb : ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^s)) (u : ℝ) (n : ℕ) :
    (∫⁻ y, euclideanEnergyMajorant x u n y ∂μ) ≤
      ENNReal.ofReal ((1/2 : ℝ)^(-u)*C*2^s) *
        (ENNReal.ofReal ((1/2 : ℝ)^(s-u)))^n := by
  rw [euclideanEnergyMajorant, lintegral_indicator_const measurableSet_ball]
  calc
    _ ≤ ENNReal.ofReal ((energyScale n/2)^(-u)) *
        ENNReal.ofReal (C*(2*energyScale n)^s) :=
      mul_le_mul_right (hb _ (mul_pos (by norm_num) (energyScale_pos n))) _
    _ = ENNReal.ofReal (((1/2 : ℝ)^(-u)*C*2^s) * ((1/2 : ℝ)^(s-u))^n) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg
        (div_nonneg (energyScale_pos n).le (by norm_num)) _), energy_scale_identity]
    _ = _ := by
      rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (by positivity)]
theorem point_riesz_potential_bound (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (x : Space d) {s C u : ℝ} (hu : 0 < u) (hus : u < s)
    (hb : ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^s)) :
    euclideanRieszPotential μ u x ≤ rieszSmallBallBound s C u := by
  let a : ℝ≥0∞ := ENNReal.ofReal ((1/2 : ℝ)^(s-u))
  let D : ℝ≥0∞ := ENNReal.ofReal ((1/2 : ℝ)^(-u)*C*2^s)
  have hm (n : ℕ) : Measurable (euclideanEnergyMajorant x u n) :=
    measurable_const.indicator measurableSet_ball
  have hxy : ∀ᵐ y ∂μ, x ≠ y := by
    rw [ae_iff]
    simpa using singleton_eq_zero_of_point_frostman μ x (hu.trans hus) hb
  calc
    euclideanRieszPotential μ u x ≤ ∫⁻ y, 1 + ∑' n : ℕ, euclideanEnergyMajorant x u n y ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hxy] with y hy
      exact euclidean_riesz_kernel_majorant x y hu hy
    _ = μ univ + ∑' n : ℕ, ∫⁻ y, euclideanEnergyMajorant x u n y ∂μ := by
      rw [lintegral_add_left measurable_const, lintegral_tsum (fun n => (hm n).aemeasurable)]
      simp
    _ ≤ μ univ + ∑' n : ℕ, D*a^n :=
      add_le_add_right (ENNReal.tsum_le_tsum (fun n => point_energy_term_integral_le μ x hb u n)) _
    _ = _ := by rw [ENNReal.tsum_mul_left, measure_univ]; rfl
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d m : ℕ}
theorem gaussianRowMap_joint_continuous :
    Continuous (fun p : (Fin m → Space d) × Space d => gaussianRowMap p.1 p.2) := by
  change Continuous (fun p : (Fin m → Space d) × Space d =>
    WithLp.toLp 2 (fun i => inner ℝ (p.1 i) p.2))
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi (fun i => ((continuous_apply i).comp continuous_fst).inner continuous_snd)
theorem gaussianRowMap_parameter_measurable (z : Space d) :
    Measurable (fun A : Fin m → Space d => gaussianRowMap A z) :=
  (gaussianRowMap_joint_continuous.comp (continuous_id.prodMk continuous_const)).measurable
theorem gaussianRows_image_small_ball {w : Space d} (hw : ‖w‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    gaussianRows d m {A | gaussianRowMap A w ∈ ball 0 r} ≤
      ENNReal.ofReal ((gaussianBandConstant^m)*r^(m:ℝ)) := by
  calc
    _ ≤ gaussianRows d m {A | ∀ i, |inner ℝ w (A i)| ≤ r} := by
      apply measure_mono
      intro A hA i
      have hb : ‖gaussianRowMap A w‖ < r := by simpa using hA
      have hi := PiLp.norm_apply_le (gaussianRowMap A w) i
      simpa only [gaussianRowMap_apply,Real.norm_eq_abs] using hi.trans hb.le
    _ ≤ ENNReal.ofReal ((gaussianBandConstant*r)^m) := gaussianRows_one_band hw hr.le
    _ = _ := by rw [mul_pow,Real.rpow_natCast]
theorem gaussianRows_unit_inverse_moment {w : Space d} (hw : ‖w‖ = 1)
    {u : ℝ} (hu : 0 < u) (hum : u < (m:ℝ)) :
    (∫⁻ A, (edist (0:Space m) (gaussianRowMap A w))^(-u) ∂gaussianRows d m) ≤
      rieszSmallBallBound m (gaussianBandConstant^m) u := by
  let η := (gaussianRows d m).map (fun A => gaussianRowMap A w)
  have hm := gaussianRowMap_parameter_measurable (m := m) w
  have hball : ∀ r > 0, η (ball 0 r) ≤
      ENNReal.ofReal ((gaussianBandConstant^m)*r^(m:ℝ)) := by
    intro r hr
    rw [show η = _ from rfl,Measure.map_apply hm measurableSet_ball]
    exact gaussianRows_image_small_ball hw hr
  have : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hh := point_riesz_potential_bound η 0 hu hum hball
  unfold euclideanRieszPotential at hh
  rw [show η = _ from rfl,lintegral_map (by fun_prop) hm] at hh
  exact hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m : ℕ}
theorem gaussianRows_inverse_moment {u : ℝ} (hu : 0 < u) (hum : u < (m:ℝ))
    (z : Space d) :
    (∫⁻ A, (edist (0:Space m) (gaussianRowMap A z))^(-u) ∂gaussianRows d m) ≤
      rieszSmallBallBound m (gaussianBandConstant^m) u * (edist (0:Space d) z)^(-u) := by
  let B := rieszSmallBallBound m (gaussianBandConstant^m) u
  by_cases hz : z = 0
  · subst z
    have hB : B ≠ 0 := by
      have : 1 ≤ B := le_add_right le_rfl
      exact ne_of_gt (zero_lt_one.trans_le this)
    simp only [edist_self,ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hu)]
    rw [ENNReal.mul_top hB]
    exact le_top
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let w : Space d := ‖z‖⁻¹ • z
    have hw : ‖w‖ = 1 := by simp [w,norm_smul,hn.ne']
    have hzw : z = ‖z‖ • w := by simp [w,smul_smul,hn.ne']
    have hfactor (A : Fin m → Space d) :
        (edist (0:Space m) (gaussianRowMap A z))^(-u) =
        (edist (0:Space d) z)^(-u) * (edist (0:Space m) (gaussianRowMap A w))^(-u) := by
      have he : edist (0:Space m) (gaussianRowMap A z) =
          edist (0:Space d) z * edist (0:Space m) (gaussianRowMap A w) := by
        rw [hzw,ContinuousLinearMap.map_smul]
        simp only [edist_dist,dist_zero_left,norm_smul,Real.norm_eq_abs,abs_norm,hw,mul_one]
        rw [ENNReal.ofReal_mul (norm_nonneg _)]
      rw [he,ENNReal.mul_rpow_of_ne_top (edist_ne_top _ _) (edist_ne_top _ _)]
    calc
      _ = (edist (0:Space d) z)^(-u) *
          ∫⁻ A, (edist (0:Space m) (gaussianRowMap A w))^(-u) ∂gaussianRows d m := by
        simp_rw [hfactor]
        apply lintegral_const_mul' _ _
        exact ENNReal.rpow_ne_top_of_ne_zero (by simpa [edist_eq_zero] using hz) (edist_ne_top _ _)
      _ ≤ (edist (0:Space d) z)^(-u) * B :=
        mul_le_mul_right (gaussianRows_unit_inverse_moment hw hu hum) _
      _ = _ := mul_comm _ _
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m : ℕ}
theorem gaussianRowMap_difference_continuous :
    Continuous (fun p : (Fin m → Space d) × (Space d × Space d) =>
      gaussianRowMap p.1 (p.2.1-p.2.2)) := by
  change Continuous (fun p : (Fin m → Space d) × (Space d × Space d) =>
    WithLp.toLp 2 (fun i => inner ℝ (p.1 i) (p.2.1-p.2.2)))
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi (fun i => ((continuous_apply i).comp continuous_fst).inner
    ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))
theorem gaussian_projected_energy_formula (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (A : Fin m → Space d) (u : ℝ) :
    PlanarFalconer.rieszEnergyOn (μ.map (gaussianRowMap A)) u =
      ∫⁻ z : Space d × Space d,
        (edist (0:Space m) (gaussianRowMap A (z.1-z.2)))^(-u) ∂μ.prod μ := by
  have hm := (gaussianRowMap A).continuous.measurable
  rw [PlanarFalconer.rieszEnergyOn,Measure.map_prod_map μ μ hm hm,
    lintegral_map (by fun_prop) (hm.prodMap hm)]
  apply lintegral_congr
  intro z
  simp only [Prod.map,edist_dist,dist_eq_norm,map_sub,zero_sub,norm_neg]
theorem gaussian_projected_energy_measurable (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (u : ℝ) :
    Measurable (fun A : Fin m → Space d =>
      PlanarFalconer.rieszEnergyOn (μ.map (gaussianRowMap A)) u) := by
  simp_rw [gaussian_projected_energy_formula]
  apply Measurable.lintegral_prod_right
  exact (measurable_const.edist
    (gaussianRowMap_difference_continuous (d := d) (m := m)).measurable).pow_const _
theorem gaussian_projected_energy_average (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 < u) (hum : u < (m:ℝ)) :
    (∫⁻ A : Fin m → Space d,
      PlanarFalconer.rieszEnergyOn (μ.map (gaussianRowMap A)) u ∂gaussianRows d m) ≤
      rieszSmallBallBound m (gaussianBandConstant^m) u * PlanarFalconer.rieszEnergyOn μ u := by
  let F : (Fin m → Space d) → (Space d × Space d) → ℝ≥0∞ :=
    fun A z => (edist (0:Space m) (gaussianRowMap A (z.1-z.2)))^(-u)
  have hF : Measurable (Function.uncurry F) := by
    exact (measurable_const.edist
      (gaussianRowMap_difference_continuous (d := d) (m := m)).measurable).pow_const _
  simp_rw [gaussian_projected_energy_formula]
  change (∫⁻ A, ∫⁻ z, F A z ∂μ.prod μ ∂gaussianRows d m) ≤ _
  rw [lintegral_lintegral_swap hF.aemeasurable]
  calc
    _ ≤ ∫⁻ z : Space d × Space d,
        rieszSmallBallBound m (gaussianBandConstant^m) u * (edist z.1 z.2)^(-u) ∂μ.prod μ := by
      apply lintegral_mono
      intro z
      simpa only [F,edist_dist,dist_eq_norm,zero_sub,norm_neg] using
        gaussianRows_inverse_moment hu hum (z.1-z.2)
    _ = _ := lintegral_const_mul' _ _ (rieszSmallBallBound_lt_top hum).ne
theorem gaussian_projected_energy_finite_ae (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 < u) (hum : u < (m:ℝ))
    (henergy : PlanarFalconer.rieszEnergyOn μ u < ∞) :
    ∀ᵐ A : Fin m → Space d ∂gaussianRows d m,
      PlanarFalconer.rieszEnergyOn (μ.map (gaussianRowMap A)) u < ∞ := by
  apply ae_lt_top (gaussian_projected_energy_measurable μ u)
  exact ((gaussian_projected_energy_average μ hu hum).trans_lt
    (ENNReal.mul_lt_top (rieszSmallBallBound_lt_top hum) henergy)).ne
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem positive_compact_bounded_function (μ : ProbabilityMeasure (Space d))
    (F : Space d → ℝ≥0∞) (hF : Measurable F) (hfinite : ∀ᵐ x ∂(μ : Measure (Space d)), F x < ∞) :
    ∃ K : Set (Space d), IsCompact K ∧ 0 < (μ : Measure (Space d)) K ∧
      ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K, F x ≤ ENNReal.ofReal B := by
  let S (n : ℕ) : Set (Space d) := {x | F x ≤ ENNReal.ofReal (n+1 : ℝ)}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le hF measurable_const
  have hfull : (⋃ n, S n) =ᵐ[(μ : Measure (Space d))] univ := by
    filter_upwards [hfinite] with x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (F x).toReal
    exact propext ⟨fun _ => trivial, fun _ => mem_iUnion.mpr ⟨n, by
      change F x ≤ ENNReal.ofReal (n+1 : ℝ)
      rw [← ENNReal.ofReal_toReal hx.ne]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hn])⟩⟩
  have hmass : (μ : Measure (Space d)) (⋃ n, S n) ≠ 0 := by
    rw [measure_congr hfull,measure_univ]
    exact one_ne_zero
  obtain ⟨n,hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hmass
  obtain ⟨K,hKS,hK,hKm⟩ := (hS n).exists_lt_isCompact hn
  refine ⟨K,hK,hKm,(n:ℝ)+1,by positivity,?_⟩
  intro x hx
  exact hKS hx
theorem euclideanRieszPotential_measurable (μ : Measure (Space d)) [SFinite μ]
    (u : ℝ) : Measurable (euclideanRieszPotential μ u) := by
  apply Measurable.lintegral_prod_right
  exact (by fun_prop : Measurable (fun p : Space d × Space d => (edist p.1 p.2)^(-u)))
theorem integrated_pulled_potential (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {m : ℕ} (P : Space d →L[ℝ] Space m) (u : ℝ) :
    (∫⁻ x, euclideanRieszPotential (μ.map P) u (P x) ∂μ) =
      PlanarFalconer.rieszEnergyOn (μ.map P) u := by
  rw [← lintegral_map (euclideanRieszPotential_measurable (μ.map P) u) P.measurable,
    PlanarFalconer.rieszEnergyOn,lintegral_prod _ (by fun_prop)]
  rfl
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem ball_mass_le_potential (μ : Measure (Space d)) (x : Space d)
    {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    μ (ball x r) ≤ ENNReal.ofReal (r^u) * euclideanRieszPotential μ u x := by
  have hcancel : ENNReal.ofReal (r^u) * (ENNReal.ofReal r)^(-u) = 1 := by
    rw [← ENNReal.ofReal_rpow_of_pos hr,
      ← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top]
    simp
  have hpoint (y : Space d) (hy : y ∈ ball x r) :
      1 ≤ ENNReal.ofReal (r^u) * (edist x y)^(-u) := by
    have hd : edist x y ≤ ENNReal.ofReal r := by
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      exact (by simpa [mem_ball,dist_comm] using hy : dist x y < r).le
    have hp : (ENNReal.ofReal r)^(-u) ≤ (edist x y)^(-u) := by
      rw [ENNReal.rpow_neg,ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hd hu.le)
    rw [← hcancel]
    exact mul_le_mul_right hp _
  calc
    _ = ∫⁻ _ in ball x r, (1:ℝ≥0∞) ∂μ := by simp
    _ ≤ ∫⁻ y in ball x r, ENNReal.ofReal (r^u) * (edist x y)^(-u) ∂μ :=
      setLIntegral_mono' measurableSet_ball hpoint
    _ ≤ ∫⁻ y, ENNReal.ofReal (r^u) * (edist x y)^(-u) ∂μ :=
      setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
theorem frostman_of_ae_bounded_potential (η μ : Measure (Space d))
    (hdom : η ≤ μ) {u B : ℝ} (hu : 0 < u)
    (hpotential : ∀ᵐ x ∂η, euclideanRieszPotential μ u x ≤ ENNReal.ofReal B) :
    FrostmanBallBound η u (2^u*B) := by
  intro x r hr
  by_cases hzero : η (ball x r) = 0
  · rw [hzero]
    exact bot_le
  · obtain ⟨y,hy,hpot⟩ := (Measure.exists_mem_of_measure_ne_zero_of_ae hzero (ae_restrict_of_ae hpotential))
    have hsub : ball x r ⊆ ball y (2*r) := by
      intro z hz
      apply mem_ball.mpr
      have hd := dist_triangle z x y
      have hz' := mem_ball.mp hz
      have hy' := mem_ball.mp hy
      rw [dist_comm x y] at hd
      linarith
    calc
      η (ball x r) ≤ η (ball y (2*r)) := measure_mono hsub
      _ ≤ μ (ball y (2*r)) := hdom _
      _ ≤ ENNReal.ofReal ((2*r)^u) * euclideanRieszPotential μ u y :=
        ball_mass_le_potential μ y hu (by positivity)
      _ ≤ ENNReal.ofReal ((2*r)^u) * ENNReal.ofReal B := mul_le_mul_right hpot _
      _ = ENNReal.ofReal ((2^u*B)*r^u) := by
        rw [← ENNReal.ofReal_mul (by positivity),Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
        congr 1
        ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ} {ι : Type} [Fintype ι]
theorem simultaneous_projected_frostman (μ : ProbabilityMeasure (Space d))
    (n : ι → ℕ) (P : ∀ i, Space d →L[ℝ] Space (n i))
    {u : ℝ} (hu : 0 < u)
    (henergy : ∀ i, PlanarFalconer.rieszEnergyOn ((μ : Measure (Space d)).map (P i)) u < ∞) :
    ∃ K : Set (Space d), IsCompact K ∧ 0 < (μ : Measure (Space d)) K ∧
      ∃ C : ℝ, 0 < C ∧ ∀ i,
        FrostmanBallBound (((μ : Measure (Space d)).restrict K).map (P i)) u C := by
  classical
  let f (i : ι) (x : Space d) :=
    euclideanRieszPotential ((μ : Measure (Space d)).map (P i)) u (P i x)
  let F (x : Space d) := ∑ i : ι, f i x
  have hf (i : ι) : Measurable (f i) :=
    (euclideanRieszPotential_measurable _ u).comp (P i).continuous.measurable
  have hF : Measurable F := Finset.measurable_sum _ (fun i _ => hf i)
  have hfinite : (∫⁻ x, F x ∂(μ : Measure (Space d))) < ∞ := by
    rw [show F = (fun x => ∑ i : ι, f i x) from rfl,
      lintegral_finsetSum _ (fun i _ => hf i)]
    apply ENNReal.sum_lt_top.mpr
    intro i _
    exact (integrated_pulled_potential (μ : Measure (Space d)) (P i) u).trans_lt (henergy i)
  obtain ⟨K,hK,hKm,B,hB,hbound⟩ := positive_compact_bounded_function μ F hF
    (ae_lt_top hF hfinite.ne)
  refine ⟨K,hK,hKm,2^u*B,mul_pos (by positivity) hB,?_⟩
  intro i
  apply frostman_of_ae_bounded_potential _ ((μ : Measure (Space d)).map (P i))
    (Measure.map_mono Measure.restrict_le_self (P i).continuous.measurable) hu
  apply (ae_map_iff (P i).continuous.measurable.aemeasurable
    (measurableSet_le (euclideanRieszPotential_measurable _ u) measurable_const)).mpr
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact (Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i)).trans (hbound x hx)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
theorem normalizedSliceLaw_apply (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ univ ≠ 0) (S : Set X) :
    (normalizedSliceLaw μ hμ : Measure X) S = (μ univ)⁻¹*μ S := rfl
theorem normalizedSliceLaw_bound (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ univ ≠ 0) (S : Set X) {L B : ℝ≥0∞}
    (hL : L ≤ μ univ) (hS : μ S ≤ B) :
    (normalizedSliceLaw μ hμ : Measure X) S ≤ L⁻¹*B := by
  rw [normalizedSliceLaw_apply]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr hL) hS
theorem normalizedSliceLaw_ae (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ univ ≠ 0) {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂(normalizedSliceLaw μ hμ : Measure X), P x :=
  Measure.ae_smul_measure hP _
theorem positive_incidence_marginals (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν] (E : Set (X × Y)) (hE : 0 < (μ.prod ν) E) :
    μ univ ≠ 0 ∧ ν univ ≠ 0 := by
  have hu : 0 < μ univ*ν univ := hE.trans_le (by
    calc
      _ ≤ (μ.prod ν) univ := measure_mono (subset_univ _)
      _ = _ := by rw [← univ_prod_univ,Measure.prod_prod])
  exact ⟨fun h => by simp only [h,zero_mul,lt_self_iff_false] at hu,
    fun h => by simp only [h,mul_zero,lt_self_iff_false] at hu⟩
theorem incidence_marginal_lower_bounds (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν] (E : Set (X × Y))
    {P M I : ℝ≥0∞} (hP : μ univ ≤ P) (hM : ν univ ≤ M)
    (hP0 : P ≠ 0) (hPtop : P ≠ ∞) (hM0 : M ≠ 0) (hMtop : M ≠ ∞)
    (hI : I ≤ (μ.prod ν) E) : I/M ≤ μ univ ∧ I/P ≤ ν univ := by
  have hi : I ≤ μ univ*ν univ := hI.trans (by
    calc
      _ ≤ (μ.prod ν) univ := measure_mono (subset_univ _)
      _ = _ := by rw [← univ_prod_univ,Measure.prod_prod])
  constructor
  · calc
      I/M ≤ (μ univ*M)*M⁻¹ := mul_le_mul_left (hi.trans (mul_le_mul_right hM _)) _
      _ = μ univ := by rw [mul_assoc,ENNReal.mul_inv_cancel hM0 hMtop,mul_one]
  · calc
      I/P ≤ (ν univ*P)*P⁻¹ := mul_le_mul_left
        (hi.trans ((mul_le_mul_left hP _).trans_eq (mul_comm _ _))) _
      _ = ν univ := by rw [mul_assoc,ENNReal.mul_inv_cancel hP0 hPtop,mul_one]
theorem normalizedSliceLaw_incidence (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ univ ≠ 0) (hν : ν univ ≠ 0) (E : Set (X × Y)) :
    ((normalizedSliceLaw μ hμ : Measure X).prod (normalizedSliceLaw ν hν : Measure Y)) E =
      (μ univ*ν univ)⁻¹*(μ.prod ν) E := by
  change (((μ univ)⁻¹ • μ).prod ((ν univ)⁻¹ • ν)) E = _
  rw [Measure.prod_smul_left,Measure.prod_smul_right,Measure.smul_apply,Measure.smul_apply,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← ENNReal.mul_inv (Or.inl hμ) (Or.inr hν)]
theorem normalizedSliceLaw_incidence_lower (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ univ ≠ 0) (hν : ν univ ≠ 0) (E : Set (X × Y))
    {P M I : ℝ≥0∞} (hP : μ univ ≤ P) (hM : ν univ ≤ M) (hI : I ≤ (μ.prod ν) E) :
    (P*M)⁻¹*I ≤
      ((normalizedSliceLaw μ hμ : Measure X).prod (normalizedSliceLaw ν hν : Measure Y)) E := by
  rw [normalizedSliceLaw_incidence]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr (mul_le_mul' hP hM)) hI
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ} {ι : Type} [Fintype ι]
theorem normalized_projected_frostman (μ : ProbabilityMeasure (Space d))
    (n : ι → ℕ) (P : ∀ i, Space d →L[ℝ] Space (n i))
    {u : ℝ} (hu : 0 < u)
    (henergy : ∀ i, PlanarFalconer.rieszEnergyOn ((μ : Measure (Space d)).map (P i)) u < ∞) :
    ∃ ν : ProbabilityMeasure (Space d),
      IsCompact (ν : Measure (Space d)).support ∧
      (ν : Measure (Space d)) ≪ (μ : Measure (Space d)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ i,
        FrostmanBallBound ((ν : Measure (Space d)).map (P i)) u C := by
  obtain ⟨K,hK,hKm,C,hC,hfrost⟩ := simultaneous_projected_frostman μ n P hu henergy
  let ρ := (μ : Measure (Space d)).restrict K
  have hρ : ρ univ ≠ 0 := by simpa [ρ] using hKm.ne'
  let ν := normalizedSliceLaw ρ hρ
  have hmass : 0 < (ρ univ).toReal := ENNReal.toReal_pos hρ (measure_ne_top ρ univ)
  have heq : (ν : Measure (Space d)) = ENNReal.ofReal (((ρ univ).toReal)⁻¹) • ρ := by
    rw [ENNReal.ofReal_inv_of_pos hmass,ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
    rfl
  refine ⟨ν,?_,?_,((ρ univ).toReal)⁻¹*C,mul_pos (inv_pos.mpr hmass) hC,?_⟩
  · apply hK.of_isClosed_subset Measure.isClosed_support
    apply (ν : Measure (Space d)).support_subset_of_isClosed hK.isClosed
    change (ν : Measure (Space d)) Kᶜ = 0
    simp only [heq,Measure.smul_apply,ρ,Measure.restrict_apply hK.measurableSet.compl,
      compl_inter_self,measure_empty,smul_zero]
  · rw [heq]
    exact Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  · intro i x r hr
    rw [heq,Measure.map_smul,
      Measure.smul_apply,smul_eq_mul]
    calc
      _ ≤ ENNReal.ofReal (((ρ univ).toReal)⁻¹) * ENNReal.ofReal (C*r^u) :=
        mul_le_mul_right (hfrost i x r hr) _
      _ = ENNReal.ofReal ((((ρ univ).toReal)⁻¹*C)*r^u) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m : ℕ}
theorem choose_projected_frostman (μ : ProbabilityMeasure (Space d))
    {s C u : ℝ} (hu : 0 < u) (hus : u < s) (hum : u < (m:ℝ))
    (hfrost : FrostmanBallBound (μ : Measure (Space d)) s C) :
    ∃ P : Space d →L[ℝ] Space m, ∃ ν : ProbabilityMeasure (Space d),
      IsCompact (ν : Measure (Space d)).support ∧
      (ν : Measure (Space d)) ≪ (μ : Measure (Space d)) ∧
      ∃ D : ℝ, 0 < D ∧ FrostmanBallBound (ν : Measure (Space d)) u D ∧
        FrostmanBallBound ((ν : Measure (Space d)).map P) u D := by
  have hsource := rieszEnergyOn_lt_top_of_frostman (μ : Measure (Space d)) hu hus hfrost
  obtain ⟨A,hA⟩ := (gaussian_projected_energy_finite_ae (m := m)
    (μ : Measure (Space d)) hu hum hsource).exists
  let P := gaussianRowMap A
  let dims : Bool → ℕ | false => d | true => m
  let maps : ∀ b, Space d →L[ℝ] Space (dims b)
    | false => ContinuousLinearMap.id ℝ (Space d)
    | true => P
  have henergy : ∀ b, PlanarFalconer.rieszEnergyOn
      ((μ : Measure (Space d)).map (maps b)) u < ∞ := by
    intro b
    cases b with
    | false => simpa [maps,dims] using hsource
    | true => exact hA
  obtain ⟨ν,hK,hdom,D,hD,hbounds⟩ := normalized_projected_frostman μ dims maps hu henergy
  refine ⟨P,ν,hK,hdom,D,hD,?_,hbounds true⟩
  simpa [maps,dims] using hbounds false
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d m : ℕ}
theorem distinct_projected_support_points (μ : ProbabilityMeasure (Space d))
    (P : Space d →L[ℝ] Space m)
    [NullSingletonClass ((μ : Measure (Space d)).map P)] :
    ∃ x ∈ (μ : Measure (Space d)).support,
      ∃ y ∈ (μ : Measure (Space d)).support, P x ≠ P y := by
  obtain ⟨x,hx⟩ := (μ : Measure (Space d)).nonempty_support (by
    intro h
    have hh := congrArg (fun η : Measure (Space d) => η univ) h
    simp at hh)
  let F : Set (Space d) := P ⁻¹' {P x}
  have hFm : MeasurableSet F := (measurableSet_singleton _).preimage P.continuous.measurable
  have hF : (μ : Measure (Space d)) F = 0 := by
    rw [show F = P ⁻¹' {P x} from rfl,
      ← Measure.map_apply P.continuous.measurable (measurableSet_singleton _)]
    exact measure_singleton _
  have hFc : (μ : Measure (Space d)) Fᶜ = 1 := by
    rw [measure_compl hFm (measure_ne_top _ _),hF,measure_univ,tsub_zero]
  obtain ⟨y,hy,hyS⟩ := (μ : Measure (Space d)).nonempty_inter_support_of_pos
    (s := Fᶜ) (by rw [hFc]; exact zero_lt_one)
  refine ⟨x,hx,y,hyS,?_⟩
  intro he
  exact hy (by simpa only [F,mem_preimage,mem_singleton_iff] using he.symm)
theorem positive_compact_support_ball (μ : ProbabilityMeasure (Space d))
    (hK : IsCompact (μ : Measure (Space d)).support)
    {x : Space d} (hx : x ∈ (μ : Measure (Space d)).support) {r : ℝ} (hr : 0 < r) :
    IsCompact ((μ : Measure (Space d)).support ∩ closedBall x r) ∧
      0 < (μ : Measure (Space d)) ((μ : Measure (Space d)).support ∩ closedBall x r) := by
  refine ⟨hK.inter_right isClosed_closedBall,?_⟩
  have hp := ((μ : Measure (Space d)).mem_support_iff_forall x).mp hx
    (ball x r) (ball_mem_nhds x hr)
  have hsub : ball x r ⊆ ((μ : Measure (Space d)).support ∩ closedBall x r) ∪
      (μ : Measure (Space d)).supportᶜ := by
    intro y hy
    by_cases hs : y ∈ (μ : Measure (Space d)).support
    · exact Or.inl ⟨hs,ball_subset_closedBall hy⟩
    · exact Or.inr hs
  have hh := (measure_mono (μ := (μ : Measure (Space d))) hsub).trans
    (measure_union_le _ _)
  rw [Measure.measure_compl_support,add_zero] at hh
  exact hp.trans_le hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter NormedSpace
open scoped ENNReal Topology
private theorem radial_ne_diagonal {d k : ℕ} (P : Space d →L[ℝ] Space k)
    {x y : Space d} {c : ℝ} (hc : 0 < c) (h : c ≤ ‖P (radialDirection x y)‖) :
    y ≠ x := by
  intro heq
  subst y
  simp [radialDirection] at h
  linarith
private theorem projected_radial_identity {d k : ℕ} (P : Space d →L[ℝ] Space k)
    {x y : Space d} {c : ℝ} (hc : 0 < c) (h : c ≤ ‖P (radialDirection x y)‖) :
    NormedSpace.normalize (P (radialDirection x y)) = radialDirection (P x) (P y) := by
  simpa only [radialDirection, NormedSpace.normalize] using
    normalize_map_radial P (radial_ne_diagonal P hc h)
private theorem projected_radial_norm {d k : ℕ} (P : Space d →L[ℝ] Space k)
    {x y : Space d} {c : ℝ} (hc : 0 < c) (h : c ≤ ‖P (radialDirection x y)‖) :
    ‖radialDirection (P x) (P y)‖ = 1 := by
  rw [← projected_radial_identity P hc h]
  exact norm_normalize (norm_pos_iff.mp (hc.trans_le h))
theorem projected_radial_cap {d k : ℕ} (P : Space d →L[ℝ] Space k)
    {x y y₀ w : Space d} {c u : ℝ} (hc : 0 < c) (hP : ‖P‖ ≤ 1)
    (hy : c ≤ ‖P (radialDirection x y)‖)
    (hy₀ : c ≤ ‖P (radialDirection x y₀)‖)
    (hcap : dist (radialDirection x y) w < u)
    (hcap₀ : dist (radialDirection x y₀) w < u) :
    dist (radialDirection (P x) (P y)) (radialDirection (P x) (P y₀)) <
      max 1 (4 / c) * u := by
  have hu : 0 < u := dist_nonneg.trans_lt hcap
  have hL : 0 < 2 / c := div_pos (by norm_num) hc
  have hdist : dist (radialDirection x y) (radialDirection x y₀) < 2 * u := by
    have ht := dist_triangle (radialDirection x y) w (radialDirection x y₀)
    rw [dist_comm w (radialDirection x y₀)] at ht
    linarith
  calc
    dist (radialDirection (P x) (P y)) (radialDirection (P x) (P y₀)) =
        dist (NormedSpace.normalize (P (radialDirection x y))) (NormedSpace.normalize (P (radialDirection x y₀))) := by
      rw [projected_radial_identity P hc hy, projected_radial_identity P hc hy₀]
    _ ≤ (2 / c) * dist (radialDirection x y) (radialDirection x y₀) :=
      normalized_projection_dist_le P hc hP hy hy₀
    _ < (2 / c) * (2 * u) := mul_lt_mul_of_pos_left hdist hL
    _ = (4 / c) * u := by ring
    _ ≤ max 1 (4 / c) * u := mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le
theorem eventually_radius_factor_absorbed {K q a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, K ^ q ≤ ((2 : ℝ) ^ N) ^ a := by
  have ht : Tendsto (fun N : ℕ => ((2 : ℝ) ^ N) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact ht.eventually (eventually_ge_atTop (K ^ q))
private theorem enlarged_cap_scalar {R K u e a q : ℝ}
    (hR : 1 ≤ R) (hK : 0 ≤ K) (hu : 0 ≤ u) (hconstant : K ^ q ≤ R ^ a) :
    R ^ e * (K * u) ^ q ≤ R ^ (e + a) * u ^ q := by
  rw [Real.mul_rpow hK hu, Real.rpow_add (zero_lt_one.trans_le hR)]
  calc
    R ^ e * (K ^ q * u ^ q) = (R ^ e * u ^ q) * K ^ q := by ring
    _ ≤ (R ^ e * u ^ q) * R ^ a := mul_le_mul_of_nonneg_left hconstant
      (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hR).le e) (Real.rpow_nonneg hu q))
    _ = R ^ e * R ^ a * u ^ q := by ring
theorem projected_fiber_cap_bound {d k : ℕ} (P : Space d →L[ℝ] Space k)
    (ν : ProbabilityMeasure (Space d)) (H : Set (Space d)) (J : Set (Space k))
    (x : Space d) {R c e a q : ℝ}
    (hR : 1 ≤ R) (hc : 0 < c) (hP : ‖P‖ ≤ 1) (he : 0 ≤ e) (hq : 0 ≤ q)
    (hconstant : (max 1 (4 / c)) ^ q ≤ R ^ a)
    (himage : ∀ y ∈ H, P y ∈ J)
    (hlower : ∀ y ∈ H, c ≤ ‖P (radialDirection x y)‖)
    (hcap : ∀ w : Space k, ‖w‖ = 1 → ∀ u : ℝ, R⁻¹ ≤ u → u ≤ 1 →
      ((ν.map P.continuous.measurable.aemeasurable : ProbabilityMeasure (Space k)) : Measure (Space k))
        {y | y ∈ J ∧ dist (radialDirection (P x) y) w < u} ≤
          ENNReal.ofReal (R ^ e * u ^ q)) :
    ∀ w : Space d, ‖w‖ = 1 → ∀ u : ℝ, R⁻¹ ≤ u → u ≤ 1 →
      (ν : Measure (Space d)) {y | y ∈ H ∧ dist (radialDirection x y) w < u} ≤
        ENNReal.ofReal (R ^ (e + a) * u ^ q) := by
  intro w _ u hu _
  have hupos : 0 < u := (inv_pos.mpr (zero_lt_one.trans_le hR)).trans_le hu
  let K : ℝ := max 1 (4 / c)
  have hK : 1 ≤ K := le_max_left _ _
  have hscalar := enlarged_cap_scalar (e := e) hR (zero_le_one.trans hK) hupos.le hconstant
  by_cases hsmall : K * u ≤ 1
  · by_cases hex : Set.Nonempty {y | y ∈ H ∧ dist (radialDirection x y) w < u}
    · obtain ⟨y₀, hy₀, hcap₀⟩ := hex
      have hset : {y | y ∈ H ∧ dist (radialDirection x y) w < u} ⊆
          P ⁻¹' {y | y ∈ J ∧ dist (radialDirection (P x) y)
            (radialDirection (P x) (P y₀)) < K * u} := by
        rintro y ⟨hy, hycap⟩
        exact ⟨himage y hy, projected_radial_cap P hc hP (hlower y hy)
          (hlower y₀ hy₀) hycap hcap₀⟩
      have hpre := (measure_mono (μ := (ν : Measure (Space d))) hset).trans
        (Measure.le_map_apply P.continuous.measurable.aemeasurable _)
      have hrad : R⁻¹ ≤ K * u := hu.trans (le_mul_of_one_le_left hupos.le hK)
      exact hpre.trans ((hcap _ (projected_radial_norm P hc (hlower y₀ hy₀))
        _ hrad hsmall).trans (ENNReal.ofReal_le_ofReal hscalar))
    · simp only [Set.not_nonempty_iff_eq_empty.mp hex, measure_empty]
      exact bot_le
  · have hmass : (ν : Measure (Space d)) {y | y ∈ H ∧ dist (radialDirection x y) w < u} ≤ 1 := by
      exact (measure_mono (subset_univ _)).trans_eq (measure_univ : (ν : Measure (Space d)) univ = 1)
    have hpow : 1 ≤ (K * u) ^ q := Real.one_le_rpow (le_of_not_ge hsmall) hq
    have hepow : 1 ≤ R ^ e := Real.one_le_rpow hR he
    have hone : 1 ≤ R ^ (e + a) * u ^ q := by
      have : 1 ≤ R ^ e * (K * u) ^ q := by nlinarith
      exact this.trans hscalar
    exact hmass.trans (by simpa using (ENNReal.ofReal_le_ofReal hone))
private theorem map_mem_support {d k : ℕ} (P : Space d →L[ℝ] Space k)
    (μ : ProbabilityMeasure (Space d)) {x : Space d}
    (hx : x ∈ (μ : Measure (Space d)).support) :
    P x ∈ ((μ.map P.continuous.measurable.aemeasurable : ProbabilityMeasure (Space k)) : Measure (Space k)).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  have hpre : P ⁻¹' U ∈ 𝓝 x := P.continuous.continuousAt.preimage_mem_nhds hU
  exact ((Measure.mem_support_iff_forall _).mp hx _ hpre).trans_le
    (Measure.le_map_apply P.continuous.measurable.aemeasurable U)
theorem RadialCapBound.pullback {d k N : ℕ} (P : Space d →L[ℝ] Space k)
    (μ ν : ProbabilityMeasure (Space d))
    {G : Set (Space d × Space d)} {G' : Set (Space k × Space k)} {c e a q : ℝ}
    (hc : 0 < c) (hP : ‖P‖ ≤ 1) (he : 0 ≤ e) (hq : 0 ≤ q)
    (hconstant : (max 1 (4 / c)) ^ q ≤ ((2 : ℝ) ^ N) ^ a)
    (hG : G ⊆ Prod.map P P ⁻¹' G')
    (hlower : ∀ z ∈ G, c ≤ ‖P (radialDirection z.1 z.2)‖ ∧
      c ≤ ‖P (radialDirection z.2 z.1)‖)
    (hcap : RadialCapBound (μ.map P.continuous.measurable.aemeasurable) (ν.map P.continuous.measurable.aemeasurable) G' N e q) :
    RadialCapBound μ ν G N (e + a) q := by
  have hR : 1 ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  constructor
  · intro x hx
    exact projected_fiber_cap_bound P ν {y | (x, y) ∈ G} {y | (P x, y) ∈ G'} x
      hR hc hP he hq hconstant
      (fun y hy => hG hy) (fun y hy => (hlower (x, y) hy).1)
      (hcap.1 (P x) (map_mem_support P μ hx))
  · intro y hy
    exact projected_fiber_cap_bound P μ {x | (x, y) ∈ G} {x | (x, P y) ∈ G'} y
      hR hc hP he hq hconstant
      (fun x hx => hG hx) (fun x hx => (hlower (x, y) hx).2)
      (hcap.2 (P y) (map_mem_support P ν hy))
theorem CapAvailable.pullback {d k : ℕ} (P : Space d →L[ℝ] Space k)
    (μ ν : ProbabilityMeasure (Space d))
    {Γ : ℕ → Set (Space d × Space d)} {Γ' : ℕ → Set (Space k × Space k)} {c q : ℝ}
    (hc : 0 < c) (hP : ‖P‖ ≤ 1) (hq : 0 ≤ q)
    (hΓ : ∀ N, MeasurableSet (Γ N))
    (hΓsub : ∀ N, Γ N ⊆ Prod.map P P ⁻¹' Γ' N)
    (hlower : ∀ N, ∀ z ∈ Γ N, c ≤ ‖P (radialDirection z.1 z.2)‖ ∧
      c ≤ ‖P (radialDirection z.2 z.1)‖)
    (hcap : CapAvailable (μ.map P.continuous.measurable.aemeasurable) (ν.map P.continuous.measurable.aemeasurable) Γ' q) :
    CapAvailable μ ν Γ q := by
  intro e he
  obtain ⟨c₀, C, hc₀, hC, N₀, hN₀⟩ := hcap (e / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (eventually_radius_factor_absorbed (K := max 1 (4 / c)) (q := q)
      (by linarith : (0 : ℝ) < e / 2))
  refine ⟨c₀, C, hc₀, hC, max N₀ N₁, ?_⟩
  intro N hN
  obtain ⟨B', hB', hB'sub, hmass, hgood⟩ := hN₀ N ((le_max_left _ _).trans hN)
  let B := Γ N ∩ Prod.map P P ⁻¹' B'
  have hPmeas : Measurable (P : Space d → Space k) := P.continuous.measurable
  have hB : MeasurableSet B := (hΓ N).inter (hB'.preimage (hPmeas.prodMap hPmeas))
  have hpre := Measure.le_map_apply
    (μ := (μ : Measure (Space d)).prod (ν : Measure (Space d)))
    (hPmeas.prodMap hPmeas).aemeasurable B'
  rw [← Measure.map_prod_map _ _ hPmeas hPmeas] at hpre
  have hmassB : ((μ : Measure (Space d)).prod (ν : Measure (Space d))) B ≤
      ENNReal.ofReal (C * ((2 : ℝ) ^ N) ^ (-c₀)) :=
    (measure_mono inter_subset_right).trans (hpre.trans hmass)
  refine ⟨B, hB, inter_subset_left, hmassB, ?_⟩
  have hgoodsub : Γ N \ B ⊆ Prod.map P P ⁻¹' (Γ' N \ B') := by
    intro z hz
    exact ⟨hΓsub N hz.1, fun hb => hz.2 ⟨hz.1, hb⟩⟩
  have hbound := hgood.pullback P μ ν hc hP (by linarith) hq
    (hN₁ N ((le_max_right _ _).trans hN)) hgoodsub
    (fun z hz => hlower N z hz.1)
  convert hbound using 1 <;> (first | rfl | ring)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open NormedSpace
variable {d m : ℕ}
theorem projected_direction_lower_of_dist (P : Space d →L[ℝ] Space m)
    (x y : Space d) {a b : ℝ} (ha : 0 < a)
    (hprojected : a ≤ dist (P x) (P y)) (hsource : dist x y ≤ b) :
    a/b ≤ ‖P (radialDirection x y)‖ := by
  have hne : x ≠ y := by
    intro h
    rw [h,dist_self] at hprojected
    exact (not_le_of_gt ha) hprojected
  have hd : 0 < dist x y := dist_pos.mpr hne
  have hid : ‖P (radialDirection x y)‖ = dist (P x) (P y) / dist x y := by
    rw [radialDirection,map_smul,norm_smul,
      Real.norm_eq_abs,abs_inv,abs_norm]
    rw [map_sub,← dist_eq_norm,← dist_eq_norm,dist_comm y x,dist_comm (P y) (P x)]
    rw [div_eq_mul_inv,mul_comm]
  rw [hid]
  calc
    a/b ≤ a/dist x y := div_le_div_of_nonneg_left ha.le hd hsource
    _ ≤ dist (P x) (P y) / dist x y := (div_le_div_iff_of_pos_right hd).mpr hprojected
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Filter NormedSpace
open scoped ENNReal Topology
variable {d m : ℕ}
theorem continuousAt_radialDirection_pair {x y : Space d} (hne : y ≠ x) :
    ContinuousAt (fun z : Space d × Space d => radialDirection z.1 z.2) (x,y) := by
  have hd : ContinuousAt (fun z : Space d × Space d => z.2-z.1) (x,y) :=
    (continuous_snd.sub continuous_fst).continuousAt
  exact (hd.norm.inv₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))).smul hd
theorem projected_compact_pieces (μ : ProbabilityMeasure (Space d))
    (hK : IsCompact (μ : Measure (Space d)).support)
    (P : Space d →L[ℝ] Space m)
    [NullSingletonClass ((μ : Measure (Space d)).map P)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : Set (Space d), IsCompact A ∧ IsCompact B ∧
      A ⊆ (μ : Measure (Space d)).support ∧ B ⊆ (μ : Measure (Space d)).support ∧
      0 < (μ : Measure (Space d)) A ∧ 0 < (μ : Measure (Space d)) B ∧
      ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∃ w : Space d, ‖w‖ = 1 ∧
        ∀ a ∈ A, ∀ b ∈ B, r/2 ≤ dist a b ∧ dist a b ≤ 2*r ∧
          c ≤ ‖P (radialDirection a b)‖ ∧ c ≤ ‖P (radialDirection b a)‖ ∧
          dist (radialDirection a b) w < ε := by
  obtain ⟨x,hx,y,hy,hxyP⟩ := distinct_projected_support_points μ P
  have hxy : x ≠ y := fun h => hxyP (congrArg P h)
  let r := dist x y
  let a := dist (P x) (P y)
  have hr : 0 < r := dist_pos.mpr hxy
  have ha : 0 < a := dist_pos.mpr hxyP
  have hlo : ∀ᶠ z : Space d × Space d in 𝓝 (x,y), r/2 < dist z.1 z.2 :=
    (isOpen_lt continuous_const (continuous_fst.dist continuous_snd)).mem_nhds (by
      change r/2 < r
      linarith)
  have hup : ∀ᶠ z : Space d × Space d in 𝓝 (x,y), dist z.1 z.2 < 2*r :=
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).mem_nhds (by
      change r < 2*r
      linarith)
  have hp : ∀ᶠ z : Space d × Space d in 𝓝 (x,y), a/2 < dist (P z.1) (P z.2) :=
    (isOpen_lt continuous_const
      ((P.continuous.comp continuous_fst).dist (P.continuous.comp continuous_snd))).mem_nhds (by
        change a/2 < a
        linarith)
  have hw : ∀ᶠ z : Space d × Space d in 𝓝 (x,y),
      dist (radialDirection z.1 z.2) (radialDirection x y) < ε :=
    (continuousAt_radialDirection_pair (Ne.symm hxy)).tendsto (ball_mem_nhds _ hε)
  have hall : ∀ᶠ z : Space d × Space d in 𝓝 (x,y),
      r/2 < dist z.1 z.2 ∧ dist z.1 z.2 < 2*r ∧
        a/2 < dist (P z.1) (P z.2) ∧
          dist (radialDirection z.1 z.2) (radialDirection x y) < ε := by
    filter_upwards [hlo,hup,hp,hw] with z hz1 hz2 hz3 hz4
    exact ⟨hz1,hz2,hz3,hz4⟩
  obtain ⟨δ,hδ,hδgood⟩ := Metric.eventually_nhds_iff_ball.mp hall
  let A := (μ : Measure (Space d)).support ∩ closedBall x (δ/2)
  let B := (μ : Measure (Space d)).support ∩ closedBall y (δ/2)
  obtain ⟨hAc,hAm⟩ := positive_compact_support_ball μ hK hx (by positivity : 0 < δ/2)
  obtain ⟨hBc,hBm⟩ := positive_compact_support_ball μ hK hy (by positivity : 0 < δ/2)
  refine ⟨A,B,hAc,hBc,inter_subset_left,inter_subset_left,hAm,hBm,
    r,(a/2)/(2*r),hr,by positivity,radialDirection x y,?_,?_⟩
  · exact norm_normalize (sub_ne_zero.mpr (Ne.symm hxy))
  · intro x' hx' y' hy'
    have hd : dist (x',y') (x,y) < δ := by
      rw [Prod.dist_eq]
      exact max_lt (lt_of_le_of_lt hx'.2 (by linarith)) (lt_of_le_of_lt hy'.2 (by linarith))
    obtain ⟨h1,h2,h3,h4⟩ := hδgood _ (mem_ball.mpr hd)
    refine ⟨h1.le,h2.le,projected_direction_lower_of_dist P x' y' (by positivity) h3.le h2.le,?_,h4⟩
    apply projected_direction_lower_of_dist P y' x' (by positivity)
    · simpa only [dist_comm] using h3.le
    · simpa only [dist_comm] using h2.le
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m : ℕ}
theorem map_smul_linear (μ : Measure (Space d)) (P : Space d →L[ℝ] Space m)
    {a : ℝ} (ha : 0 < a) :
    μ.map (a • P) = (μ.map P).map (radialZoom a ha.ne' (0 : Space m)) := by
  rw [Measure.map_map (radialZoom a ha.ne' (0 : Space m)).measurable P.continuous.measurable]
  congr 1
  funext x
  simp only [Function.comp_apply,radialZoom_apply,sub_zero,smul_apply]
theorem dilated_projected_frostman (μ : Measure (Space d))
    (P : Space d →L[ℝ] Space m) {a s C : ℝ} (ha : 0 < a)
    (hfrost : FrostmanBallBound (μ.map P) s C) :
    FrostmanBallBound (μ.map (a • P)) s (C*a^(-s)) := by
  rw [map_smul_linear μ P ha]
  exact radialZoom_full_frostman (μ.map P) ha 0 hfrost
theorem exists_contractive_dilation (P : Space d →L[ℝ] Space m) :
    ∃ a : ℝ, 0 < a ∧ ‖a • P‖ ≤ 1 := by
  refine ⟨(‖P‖+1)⁻¹,by positivity,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (‖P‖+1)⁻¹)]
  rw [inv_mul_le_iff₀ (by positivity : 0 < ‖P‖+1)]
  linarith only [norm_nonneg P]
theorem compact_projected_support (μ : Measure (Space d))
    (hK : IsCompact μ.support) (P : Space d →L[ℝ] Space m) :
    (μ.map P).support ⊆ P '' μ.support ∧ IsCompact (μ.map P).support := by
  have himage := hK.image P.continuous
  have hsub : (μ.map P).support ⊆ P '' μ.support := by
    apply Measure.support_subset_of_isClosed himage.isClosed
    change μ.map P (P '' μ.support)ᶜ = 0
    rw [Measure.map_apply P.continuous.measurable himage.isClosed.measurableSet.compl]
    apply measure_mono_null _ μ.measure_compl_support
    intro x hx hxS
    exact hx ⟨x,hxS,rfl⟩
  exact ⟨hsub,himage.of_isClosed_subset Measure.isClosed_support hsub⟩
theorem projected_supports_disjoint (μ ν : Measure (Space d))
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (P : Space d →L[ℝ] Space m)
    (hneq : ∀ x ∈ μ.support, ∀ y ∈ ν.support, P x ≠ P y) :
    Disjoint (μ.map P).support (ν.map P).support := by
  apply Set.disjoint_left.mpr
  intro z hzμ hzν
  obtain ⟨x,hx,rfl⟩ := (compact_projected_support μ hμ P).1 hzμ
  obtain ⟨y,hy,hxy⟩ := (compact_projected_support ν hν P).1 hzν
  exact hneq x hx y hy hxy.symm
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m : ℕ}
theorem mem_centeredUnitCube_of_norm {x : Space d} (hx : ‖x‖ ≤ 1/4) :
    x ∈ (centeredUnitCube d).carrier := by
  intro i
  have hi : |x i| ≤ 1/4 := (PiLp.norm_apply_le x i).trans hx
  change -(1/2:ℝ) ≤ x i ∧ x i < -(1/2:ℝ)+1
  constructor <;> linarith [abs_le.mp hi]
theorem centeredUnitCube_norm_bound {x : Space d}
    (hx : x ∈ (centeredUnitCube d).carrier) : ‖x‖ ≤ Real.sqrt d := by
  have hzero : (0 : Space d) ∈ (centeredUnitCube d).carrier :=
    mem_centeredUnitCube_of_norm (by simp)
  have hd := (centeredUnitCube d).dist_le (by norm_num [centeredUnitCube]) hx hzero
  simpa [centeredUnitCube] using hd
theorem compact_projection_into_unitCube (E : Set (Space d)) (hE : IsCompact E)
    (P : Space d →L[ℝ] Space m) :
    ∃ a : ℝ, 0 < a ∧ ‖a • P‖ ≤ 1 ∧
      ∀ x ∈ E, (a • P) x ∈ (centeredUnitCube m).carrier := by
  obtain ⟨M,hM,hbound⟩ := (hE.image P.continuous).isBounded.exists_pos_norm_le
  let a := (4*(M+‖P‖+1))⁻¹
  have hden : 0 < 4*(M+‖P‖+1) := by positivity
  have ha : 0 < a := inv_pos.mpr hden
  refine ⟨a,ha,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    change (4*(M+‖P‖+1))⁻¹*‖P‖ ≤ 1
    rw [inv_mul_le_iff₀ hden]
    nlinarith only [hM,norm_nonneg P]
  · intro x hx
    apply mem_centeredUnitCube_of_norm
    rw [smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    calc
      a * ‖P x‖ ≤ a*M := mul_le_mul_of_nonneg_left (hbound _ ⟨x,hx,rfl⟩) ha.le
      _ ≤ 1/4 := by
        change (4*(M+‖P‖+1))⁻¹*M ≤ 1/4
        rw [inv_mul_le_iff₀ hden]
        nlinarith only [norm_nonneg P]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem planarSquash_in_centeredUnitCube {p : Space 2} (hp : |p 0| ≤ 1 ∧ |p 1| ≤ 1) :
    planarSquash p ∈ (centeredUnitCube 2).carrier := by
  intro i
  change -(1/2:ℝ) ≤ planarSquash p i ∧ planarSquash p i < -(1/2:ℝ)+1
  fin_cases i
  · change -(1/2:ℝ) ≤ p 0/4 ∧ p 0/4 < -(1/2:ℝ)+1
    rcases abs_le.mp hp.1 with ⟨hl,hu⟩
    constructor <;> linarith
  · change -(1/2:ℝ) ≤ p 1/16 ∧ p 1/16 < -(1/2:ℝ)+1
    rcases abs_le.mp hp.2 with ⟨hl,hu⟩
    constructor <;> linarith
theorem coarse_squashed_pencil_configuration {δ ρ s t K a b : ℝ}
    (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hs2 : s ≤ 2) (ht : 0 ≤ t) (ht2 : t ≤ 2)
    (hK : 1 ≤ K) (ha : 0 < a)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2))
    (hP : P.Nonempty) (hPchart : InBoundedLineChart P) (hPsep : FiniteSeparatedAt δ P)
    (hPball : NormalizedFiniteBallBound δ t K P)
    (hV : ∀ x ∈ P, a ≤ ((V x).card:ℝ) ∧ ((V x).card:ℝ) ≤ b ∧
      InBoundedLineChart (V x) ∧ FiniteSeparatedAt δ (V x) ∧
      NormalizedFiniteBallBound δ s K (V x) ∧ ∀ l ∈ V x, TubeIncident δ x l) :
    let F := (16*ρ/δ+1)^2;
    ∃ R : Finset (Space 2), R.Nonempty ∧ (∀ x ∈ R, x ∈ (centeredUnitCube 2).carrier) ∧
      FiniteSeparatedAt (2*ρ) R ∧ NormalizedFiniteBallBound (δ/4) t (20736*K*F) R ∧
    ∃ U : Space 2 → Finset (Space 2),
      (∀ x ∈ R, a/(81*F) ≤ ((U x).card:ℝ) ∧ ((U x).card:ℝ) ≤ b ∧
        InBoundedLineChart (U x) ∧ FiniteSeparatedAt ρ (U x) ∧
        NormalizedFiniteBallBound (δ/4) s (20736*K*F) (U x) ∧
        ∀ l ∈ U x, |l 0| ≤ 1/2 ∧ TubeIncident (δ/4) x l) ∧
      ((R.biUnion U).card:ℝ) ≤ ((P.biUnion V).card:ℝ) := by
  obtain ⟨P0,hP0P,hP0,_,hchart,hsep,hball,V0,_,hV0,hunion⟩ :=
    squashed_pencil_configuration hδ hs hs2 ht ht2 hK ha P V hP hPchart hPsep hPball hV
  let Q := P0.image planarSquash
  let T := squashedPencils V0
  let F := (16*ρ/δ+1)^2
  let E := (2*ρ/(δ/4)+1)^2
  have hδ4 : 0 < δ/4 := by positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hK0 : 1 ≤ 20736*K := by linarith
  obtain ⟨R,hRQ,hR,hRsep,hRcard⟩ := planar_separated_subset_at hδ4
    (show 0 ≤ 2*ρ by positivity) Q (hP0.image planarSquash) hsep
  have hFformula : (2*(2*ρ)/(δ/4)+1)^2 = F := by dsimp [F]; field_simp; ring
  rw [hFformula] at hRcard
  have hEF : E ≤ F := by
    change (2*ρ/(δ/4)+1)^2 ≤ (16*ρ/δ+1)^2
    apply pow_le_pow_left₀ (by positivity)
    have he : 2*ρ/(δ/4) = 8*ρ/δ := by field_simp; ring
    rw [he]
    have hh : 8*ρ/δ ≤ 16*ρ/δ := div_le_div_of_nonneg_right (by linarith) hδ.le
    linarith
  have hdata : ∀ x ∈ R, a/81 ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ b ∧
      FiniteSeparatedAt (δ/4) (T x) ∧ NormalizedFiniteBallBound (δ/4) s (20736*K) (T x) := by
    intro x hx
    have hh := hV0 x (hRQ hx)
    exact ⟨hh.1,hh.2.1,hh.2.2.2.1,hh.2.2.2.2.1⟩
  obtain ⟨U,hU⟩ := thin_pencils_to_scale hδ4 hρ hK0 (show 0 < a/81 by positivity) R T hdata
  refine ⟨R,hR,?_,hRsep,?_,U,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (hRQ hx)
    exact planarSquash_in_centeredUnitCube (hPchart p (hP0P hp))
  · exact normalized_finite_ball_bound_subset hδ4.le (by linarith) hRQ hRcard hball
  · intro x hx
    obtain ⟨hUT,hlo,hhi,hsep',hball'⟩ := hU x hx
    have hh := hV0 x (hRQ hx)
    refine ⟨?_,hhi,(fun l hl => hh.2.2.1 l (hUT hl)),hsep',?_,
      (fun l hl => hh.2.2.2.2.2 l (hUT hl))⟩
    · calc
        a/(81*F) ≤ a/(81*E) := div_le_div_of_nonneg_left ha.le (by positivity) (by gcongr)
        _ = (a/81)/E := by rw [div_mul_eq_div_div]
        _ ≤ ((U x).card:ℝ) := hlo
    · intro z r hr hr1
      have hb := hball' z r hr hr1
      exact hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEF (by linarith))
          (Real.rpow_nonneg (hδ4.le.trans hr) _)) (Nat.cast_nonneg _))
  · apply le_trans _ hunion
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro l hl
    obtain ⟨x,hx,hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x,hRQ hx,(hU x hx).1 hl⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem original_pencil_equalization {δ s t K : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 1 ≤ K) (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2))
    (hP : P.Nonempty) (hPchart : InBoundedLineChart P) (hPsep : FiniteSeparatedAt δ P)
    (hPball : NormalizedFiniteBallBound δ t K P)
    (hV : ∀ x ∈ P, (V x).Nonempty ∧ InBoundedLineChart (V x) ∧
      FiniteSeparatedAt δ (V x) ∧ NormalizedFiniteBallBound δ s K (V x) ∧
      ∀ l ∈ V x, TubeIncident δ x l) :
    let M := Nat.ceil ((4/δ+1)^2)
    let J : ℝ := (Nat.log 2 M+1:ℕ)
    ∃ k : ℕ, ∃ R : Finset (Space 2), ∃ U : Space 2 → Finset (Space 2),
      R.Nonempty ∧ R ⊆ P ∧ InBoundedLineChart R ∧ FiniteSeparatedAt δ R ∧
      NormalizedFiniteBallBound δ t (K*J) R ∧
      1 ≤ 2*K*δ^s*(2:ℝ)^k ∧
      (∀ x ∈ R, (U x).card = 2^k ∧ InBoundedLineChart (U x) ∧
        FiniteSeparatedAt δ (U x) ∧ NormalizedFiniteBallBound δ s (2*K) (U x) ∧
        ∀ l ∈ U x, TubeIncident δ x l) ∧
      ((R.biUnion U).card:ℝ) ≤ ((P.biUnion V).card:ℝ) := by
  dsimp only
  let M := Nat.ceil ((4/δ+1)^2)
  let J : ℝ := (Nat.log 2 M+1:ℕ)
  have hmax (x : Space 2) (hx : x ∈ P) : (V x).card ≤ M := by
    have hbound : ∀ l ∈ V x, dist l 0 ≤ 2 := by
      intro l hl
      have hb := (hV x hx).2.1 l hl
      have hd := planar_dist_le_coordinate_sum l 0
      simp only [PiLp.zero_apply,sub_zero] at hd
      linarith only [hd,hb.1,hb.2]
    have hh := separated_ball_card (V x) 0 hδ (by norm_num : (0:ℝ) ≤ 2)
      ((hV x hx).2.2.1) hbound
    norm_num only [show (2:ℝ)*2 = 4 by norm_num] at hh
    exact Nat.cast_le.mp (hh.trans (Nat.le_ceil _))
  obtain ⟨k,R,U,hR,hRP,hsize,hU⟩ := exists_equal_size_tube_pencils P V hP
    (fun x hx => (hV x hx).1) hmax
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hUsize (x : Space 2) (hx : x ∈ R) : ((V x).card:ℝ) ≤ 2*((U x).card:ℝ) := by
    exact_mod_cast (hU x hx).2.2
  have hnumber : 1 ≤ 2*K*δ^s*(2:ℝ)^k := by
    obtain ⟨x,hx⟩ := hR
    have hh := finite_ball_bound_card_lower hδ hδ1 (hV x (hRP hx)).1
      (hV x (hRP hx)).2.2.2.1
    have hcard : ((U x).card:ℝ) = (2:ℝ)^k := by exact_mod_cast (hU x hx).2.1
    have hc := mul_le_mul_of_nonneg_left (hUsize x hx) (mul_nonneg hK0 (Real.rpow_nonneg hδ.le s))
    rw [hcard] at hc
    nlinarith only [hh,hc]
  refine ⟨k,R,U,hR,hRP,(fun x hx => hPchart x (hRP hx)),finiteSeparatedAt_subset hRP hPsep,
    normalized_finite_ball_bound_subset hδ.le hK0 hRP hsize hPball,hnumber,?_,?_⟩
  · intro x hx
    have hu := hU x hx
    have hv := hV x (hRP hx)
    refine ⟨hu.2.1,(fun l hl => hv.2.1 l (hu.1 hl)),finiteSeparatedAt_subset hu.1 hv.2.2.1,?_,
      (fun l hl => hv.2.2.2.2 l (hu.1 hl))⟩
    have hb := normalized_finite_ball_bound_subset hδ.le hK0 hu.1 (hUsize x hx) hv.2.2.2.1
    simpa only [mul_comm K 2] using hb
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro l hl
    obtain ⟨x,hx,hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x,hRP hx,(hU x hx).1 hl⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem original_block_incidence {κ s t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100)
    (hs : κ ≤ s) (hs1 : s ≤ 1-8*κ) (ht : s+8*κ ≤ t) (ht2 : t ≤ 2) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ ∃ lam ζ : ℝ, 0 < lam ∧ 0 < ζ ∧
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M ≤ m →
    ∀ δ K : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ K → 4*δ ≤ 1/(2:ℝ)^(m*B) →
      (let J : ℝ := (Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1:ℕ);
       let F := (16*(1/(2:ℝ)^(m*B))/δ+1)^2;
       41472*K*J*F*2^t ≤ (2:ℝ)^((lam/4)*(m*B:ℕ)) ∧
       41472*K*J*F*4^s ≤ (2:ℝ)^(lam*(m*B:ℕ)) ∧
       81*F ≤ (2:ℝ)^(lam*(m*B:ℕ))) →
    ∀ P : Finset (Space 2), P.Nonempty → InBoundedLineChart P → FiniteSeparatedAt δ P →
      NormalizedFiniteBallBound δ t K P →
    ∀ V : Space 2 → Finset (Space 2),
      (∀ x ∈ P, (V x).Nonempty ∧ InBoundedLineChart (V x) ∧ FiniteSeparatedAt δ (V x) ∧
        NormalizedFiniteBallBound δ s K (V x) ∧ ∀ l ∈ V x, TubeIncident δ x l) →
      (2:ℝ)^((s+ζ)*(m*B:ℕ)) ≤
        (162*K*δ^s*(16*(1/(2:ℝ)^(m*B))/δ+1)^2)*((P.biUnion V).card:ℝ) := by
  obtain ⟨B,hB,hBeven,lam,ζ,hlam,hζ,M,hM,hcentered⟩ := uniform_centered_planar_incidence hκ hκ1 hs hs1 ht
  refine ⟨B,hB,hBeven,lam,ζ,hlam,hζ,M,hM,?_⟩
  intro m hm δ K hδ hδ1 hK hscale hcost P hP hPchart hPsep hPball V hV
  let N := m*B
  let J : ℝ := (Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1:ℕ)
  let F := (16*(1/(2:ℝ)^N)/δ+1)^2
  have hJ : 1 ≤ J := by dsimp [J]; exact_mod_cast (show 1 ≤ Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1 by omega)
  have hF : 0 < F := by dsimp [F]; positivity
  obtain ⟨hcost1,hcost2,hcost3⟩ := hcost
  obtain ⟨k,P0,V0,hP0,_hP0P,hchart0,hsep0,hball0,hnumber,hV0,hunion0⟩ :=
    original_pencil_equalization hδ hδ1 hK P V hP hPchart hPsep hPball hV
  let K0 := 2*K*J
  have hK0 : 1 ≤ K0 := by
    have hh := one_le_mul_of_one_le_of_one_le hK hJ
    dsimp [K0]
    nlinarith only [hh]
  have hKJ : K*J ≤ K0 := by dsimp [K0]; nlinarith only [mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hJ)]
  have h2K : 2*K ≤ K0 := by
    dsimp [K0]
    exact le_mul_of_one_le_right (by linarith) hJ
  have mono {a b u : ℝ} {S : Finset (Space 2)} (hab : a ≤ b)
      (hb : NormalizedFiniteBallBound δ u a S) : NormalizedFiniteBallBound δ u b S := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg (hδ.le.trans hr) _)) (Nat.cast_nonneg _))
  have hv0 : ∀ x ∈ P0, (2:ℝ)^k ≤ ((V0 x).card:ℝ) ∧ ((V0 x).card:ℝ) ≤ (2:ℝ)^k ∧
      InBoundedLineChart (V0 x) ∧ FiniteSeparatedAt δ (V0 x) ∧
      NormalizedFiniteBallBound δ s K0 (V0 x) ∧ ∀ l ∈ V0 x, TubeIncident δ x l := by
    intro x hx
    have hh := hV0 x hx
    have hc : ((V0 x).card:ℝ) = (2:ℝ)^k := by exact_mod_cast hh.1
    exact ⟨hc.ge,hc.le,hh.2.1,hh.2.2.1,mono h2K hh.2.2.2.1,hh.2.2.2.2⟩
  obtain ⟨R,hR,hcarry,hRsep,hRball,U,hU,hunion⟩ := coarse_squashed_pencil_configuration hδ
    (by positivity : (0:ℝ) ≤ 1/(2:ℝ)^N) (hκ.le.trans hs) (by linarith) (by linarith) ht2
    hK0 (by positivity : (0:ℝ) < (2:ℝ)^k) P0 V0 hP0 hchart0 hsep0 (mono hKJ hball0) hv0
  have hKfinal : 1 ≤ 20736*K0*F := by
    have hF1 : 1 ≤ F := by
      dsimp [F]
      have hh : 0 ≤ 16*(1/(2:ℝ)^N)/δ := by positivity
      nlinarith only [hh]
    have hh := one_le_mul_of_one_le_of_one_le hK0 hF1
    nlinarith only [hh]
  have hQside : (centeredUnitCube 2).side = 1 := rfl
  have hQcenter : (centeredUnitCube 2).center = 0 := by
    ext i
    change -(1/2:ℝ)+1/2 = 0
    ring
  have hsize : (2:ℝ)^k ≤ (2:ℝ)^(lam*(N:ℝ))*((2:ℝ)^k/(81*F)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 81*F)).2
    have hh := mul_le_mul_of_nonneg_left hcost3 (show 0 ≤ (2:ℝ)^k by positivity)
    nlinarith only [hh]
  have hgain := hcentered m hm (centeredUnitCube 2) hQside hQcenter (δ/4) (20736*K0*F)
    ((2:ℝ)^k/(81*F)) ((2:ℝ)^k) (by positivity) hKfinal (by positivity)
    (by nlinarith only [hscale])
    (by dsimp [K0]; convert hcost1 using 1 <;> (first | rfl | ring))
    (by dsimp [K0]; convert hcost2 using 1 <;> (first | rfl | ring)) hsize R hR hcarry (by simpa only [mul_one_div,N] using hRsep) hRball U hU
  have hUorig : ((R.biUnion U).card:ℝ) ≤ ((P.biUnion V).card:ℝ) := hunion.trans hunion0
  have hga := (le_div_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^k/(81*F))).mp hgain
  have hmul := mul_le_mul_of_nonneg_right (hga.trans hUorig) (show 0 ≤ 81*F by positivity)
  have hcancel : (2:ℝ)^((s+ζ)*(N:ℝ))*((2:ℝ)^k/(81*F))*(81*F) =
      (2:ℝ)^((s+ζ)*(N:ℝ))*(2:ℝ)^k := by field_simp
  rw [hcancel] at hmul
  calc
    _ ≤ (2:ℝ)^((s+ζ)*(N:ℝ))*(2*K*δ^s*(2:ℝ)^k) :=
      le_mul_of_one_le_right (by positivity) hnumber
    _ = (2*K*δ^s)*((2:ℝ)^((s+ζ)*(N:ℝ))*(2:ℝ)^k) := by ring
    _ ≤ (2*K*δ^s)*(((P.biUnion V).card:ℝ)*(81*F)) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = _ := by dsimp [F]; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem incidence_block_scale_choice {B M : ℕ} (hB : 0 < B) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : δ ≤ 1/(4*(2:ℝ)^(B*M))) :
    ∃ m : ℕ, M ≤ m ∧ 4*δ ≤ 1/(2:ℝ)^(m*B) ∧
      1/(2:ℝ)^(m*B) ≤ 4*(2:ℝ)^B*δ := by
  have hp : 1 < (2:ℝ)^B := one_lt_pow₀ (by norm_num) hB.ne'
  have hxM : ((2:ℝ)^B)^M ≤ 1/(4*δ) := by
    rw [← pow_mul]
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 4*δ)).2
    have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 4*(2:ℝ)^(B*M))).mp hsmall
    nlinarith only [hh]
  have hx1 : 1 ≤ 1/(4*δ) := (one_le_pow₀ hp.le).trans hxM
  obtain ⟨m,hmlo,hmhi⟩ := exists_nat_pow_near hx1 hp
  have hMm : M ≤ m := by
    by_contra h
    have hle : m+1 ≤ M := by omega
    have hh := pow_le_pow_right₀ hp.le hle
    exact (not_lt_of_ge (hh.trans hxM)) hmhi
  refine ⟨m,hMm,?_,?_⟩
  · rw [← pow_mul] at hmlo
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^(m*B))).2
    have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 4*δ)).mp hmlo
    simpa only [mul_comm,Nat.mul_comm] using hh
  · rw [pow_succ,← pow_mul] at hmhi
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^(m*B))).2
    have hh := (div_lt_iff₀ (by positivity : (0:ℝ) < 4*δ)).mp hmhi
    convert hh.le using 1
    simp only [Nat.mul_comm]
    ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem incidence_bucket_count_bound {δ : ℝ} (hδ : 0 < δ) (N B : ℕ)
    (hscale : 1 ≤ 4*(2:ℝ)^(N+B)*δ) :
    Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1 ≤ 2*N+2*B+11 := by
  have hpow : 1 ≤ (2:ℝ)^(N+B) := one_le_pow₀ (by norm_num)
  have hdiv : 4/δ ≤ 16*(2:ℝ)^(N+B) := by
    apply (div_le_iff₀ hδ).2
    nlinarith only [hscale]
  have hbase : 4/δ+1 ≤ 32*(2:ℝ)^(N+B) := by linarith only [hdiv,hpow]
  have hsq : (4/δ+1)^2 ≤ (2:ℝ)^(2*N+2*B+10) := by
    calc
      _ ≤ (32*(2:ℝ)^(N+B))^2 := pow_le_pow_left₀ (by positivity) hbase 2
      _ = _ := by
        rw [mul_pow,← pow_mul]
        rw [show 2*N+2*B+10 = (N+B)*2+10 by omega,pow_add]
        norm_num
        ring
  have hceil : Nat.ceil ((4/δ+1)^2) ≤ 2^(2*N+2*B+10) := by
    apply Nat.ceil_le.mpr
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hsq
  have hh := Nat.log_mono_right (b := 2) hceil
  rw [Nat.log_pow (by norm_num)] at hh
  omega
theorem incidence_packing_factor_bound {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (B : ℕ) (hscale : ρ ≤ 4*(2:ℝ)^B*δ) :
    (16*ρ/δ+1)^2 ≤ (64*(2:ℝ)^B+1)^2 := by
  apply pow_le_pow_left₀ (by positivity)
  have hh := mul_le_mul_of_nonneg_left hscale (by norm_num : (0:ℝ) ≤ 16)
  have hh' := div_le_div_of_nonneg_right hh hδ.le
  have he : 16*(4*(2:ℝ)^B*δ)/δ = 64*(2:ℝ)^B := by field_simp; ring
  rw [he] at hh'
  linarith only [hh']
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem incidence_inverse_scale_power {δ C a : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (N : ℕ) (hscale : 1/(2:ℝ)^N ≤ C*δ) :
    δ^(-a) ≤ C^a*(2:ℝ)^(a*(N:ℝ)) := by
  have hi : δ⁻¹ ≤ C*(2:ℝ)^N := by
    rw [← one_div]
    apply (div_le_iff₀ hδ).2
    have hh := (div_le_iff₀ (show (0:ℝ) < (2:ℝ)^N by positivity)).mp hscale
    nlinarith only [hh]
  rw [Real.rpow_neg_eq_inv_rpow]
  calc
    _ ≤ (C*(2:ℝ)^N)^a := Real.rpow_le_rpow (by positivity) hi ha
    _ = _ := by
      rw [Real.mul_rpow hC (by positivity),← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 2
      ring
theorem incidence_bucket_linear_bound {δ : ℝ} (hδ : 0 < δ) (N B : ℕ)
    (hscale : 1/(2:ℝ)^N ≤ (4*(2:ℝ)^B)*δ) :
    ((Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1:ℕ):ℝ) ≤ (2*(B:ℝ)+13)*((N:ℝ)+1) := by
  have hh : 1 ≤ 4*(2:ℝ)^(N+B)*δ := by
    have ht := (div_le_iff₀ (show (0:ℝ) < (2:ℝ)^N by positivity)).mp hscale
    rw [pow_add]
    nlinarith only [ht]
  have hc : ((Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1:ℕ):ℝ) ≤ (2*N+2*B+11:ℕ) :=
    Nat.cast_le.mpr (incidence_bucket_count_bound hδ N B hh)
  push_cast at hc
  have hBN : 0 ≤ (B:ℝ)*(N:ℝ) := mul_nonneg (Nat.cast_nonneg B) (Nat.cast_nonneg N)
  push_cast
  nlinarith only [hc,hBN,Nat.cast_nonneg (α := ℝ) N]
theorem exists_incidence_absorption_parameters {lam ζ : ℝ}
    (hlam : 0 < lam) (hζ : 0 < ζ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧ ε ≤ lam/16 ∧ ε ≤ ζ/8 ∧
      ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
        C*((N:ℝ)+1)*(2:ℝ)^(ε*(N:ℝ)) ≤ (2:ℝ)^((lam/4)*(N:ℝ)) ∧
        C*(2:ℝ)^((2*ε)*(N:ℝ)) ≤ (2:ℝ)^(ζ*(N:ℝ)) := by
  let ε := min (1/8:ℝ) (min (lam/16) (ζ/8))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1/8 := min_le_left _ _
  have he_lam : ε ≤ lam/16 := (min_le_right _ _).trans (min_le_left _ _)
  have hεζ : ε ≤ ζ/8 := (min_le_right _ _).trans (min_le_right _ _)
  let σ := min (lam/8) (ζ/2)
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  obtain ⟨N0,hN0,hpoly⟩ := dyadic_polynomial_loss hσ hC 1
  refine ⟨ε,hε,hε1,he_lam,hεζ,N0,hN0,?_⟩
  intro N hN
  have hc : C*((N:ℝ)+1) ≤ (2:ℝ)^(σ*(N:ℝ)) := by
    have hh := hpoly N hN
    rw [pow_one] at hh
    simpa only [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_comm (Real.log 2)] using hh
  have hsigma_lam : σ ≤ lam/8 := min_le_left _ _
  have hσζ : σ ≤ ζ/2 := min_le_right _ _
  constructor
  · calc
      _ ≤ (2:ℝ)^(σ*(N:ℝ))*(2:ℝ)^(ε*(N:ℝ)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (2:ℝ)^((σ+ε)*(N:ℝ)) := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by linarith only [hsigma_lam,he_lam,hlam]) (Nat.cast_nonneg N))
  · have hCsmall : C ≤ (2:ℝ)^(σ*(N:ℝ)) :=
      (le_mul_of_one_le_right hC (by linarith only [Nat.cast_nonneg (α := ℝ) N])).trans hc
    calc
      _ ≤ (2:ℝ)^(σ*(N:ℝ))*(2:ℝ)^((2*ε)*(N:ℝ)) := mul_le_mul_of_nonneg_right hCsmall (by positivity)
      _ = (2:ℝ)^((σ+2*ε)*(N:ℝ)) := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by linarith only [hσζ,hεζ,hζ]) (Nat.cast_nonneg N))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem original_weak_costs {N B : ℕ} {δ ε lam ζ s t : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1/8)
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) (hs1 : s ≤ 1) (_ht : 0 ≤ t) (ht2 : t ≤ 2)
    (hscale : 1/(2:ℝ)^N ≤ (4*(2:ℝ)^B)*δ)
    (hpoly : originalIncidenceCost B*((N:ℝ)+1)*(2:ℝ)^(ε*(N:ℝ)) ≤ (2:ℝ)^((lam/4)*(N:ℝ)))
    (hfinal : originalIncidenceCost B*(2:ℝ)^((2*ε)*(N:ℝ)) ≤ (2:ℝ)^(ζ*(N:ℝ))) :
    let K := δ^(-ε);
    let J : ℝ := (Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1:ℕ);
    let F := (16*(1/(2:ℝ)^N)/δ+1)^2;
    (41472*K*J*F*2^t ≤ (2:ℝ)^((lam/4)*(N:ℝ)) ∧
      41472*K*J*F*4^s ≤ (2:ℝ)^(lam*(N:ℝ)) ∧
      81*F ≤ (2:ℝ)^(lam*(N:ℝ))) ∧
    (162*K*δ^s*F)*δ^(-2*s-ε) ≤ (2:ℝ)^((s+ζ)*(N:ℝ)) := by
  dsimp only
  let K := δ^(-ε)
  let J : ℝ := (Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1:ℕ)
  let F := (16*(1/(2:ℝ)^N)/δ+1)^2
  let C := 4*(2:ℝ)^B
  let D := 2*(B:ℝ)+13
  let F0 := (64*(2:ℝ)^B+1)^2
  have hC1 : 1 ≤ C := by
    have hh : (1:ℝ) ≤ 2^B := one_le_pow₀ (by norm_num)
    dsimp [C]
    linarith
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hF0 : 0 ≤ F0 := sq_nonneg _
  have hK1 : 1 ≤ K := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hJ1 : 1 ≤ J := by dsimp [J]; exact_mod_cast (show 1 ≤ Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1 by omega)
  have hF : 0 ≤ F := sq_nonneg _
  have hCb : C^ε ≤ C := by
    calc
      _ ≤ C^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hC1 (by linarith)
      _ = _ := Real.rpow_one _
  have hKb : K ≤ C*(2:ℝ)^(ε*(N:ℝ)) :=
    (incidence_inverse_scale_power hδ (zero_le_one.trans hC1) hε N hscale).trans
      (mul_le_mul_of_nonneg_right hCb (by positivity))
  have hJb : J ≤ D*((N:ℝ)+1) := incidence_bucket_linear_bound hδ N B hscale
  have hFb : F ≤ F0 := incidence_packing_factor_bound hδ (by positivity) B hscale
  have hweak : 41472*K*J*F*4 ≤ (2:ℝ)^((lam/4)*(N:ℝ)) := by
    calc
      _ ≤ 41472*(C*(2:ℝ)^(ε*(N:ℝ)))*(D*((N:ℝ)+1))*F0*4 := by gcongr
      _ = (165888*C*D*F0)*((N:ℝ)+1)*(2:ℝ)^(ε*(N:ℝ)) := by ring
      _ ≤ originalIncidenceCost B*((N:ℝ)+1)*(2:ℝ)^(ε*(N:ℝ)) := by
        gcongr
        exact le_max_left _ _
      _ ≤ _ := hpoly
  have hweakbig : (2:ℝ)^((lam/4)*(N:ℝ)) ≤ (2:ℝ)^(lam*(N:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith : lam/4 ≤ lam) (Nat.cast_nonneg N))
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · apply le_trans _ hweak
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
      _ = 4 := by norm_num
  · apply le_trans _ (hweak.trans hweakbig)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (4:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
      _ = 4 := by norm_num
  · apply le_trans _ (hweak.trans hweakbig)
    have hKJ := one_le_mul_of_one_le_of_one_le hK1 hJ1
    have hh := mul_le_mul_of_nonneg_right hKJ (show 0 ≤ 165888*F by positivity)
    nlinarith only [hh,hF]
  · have ha : 0 ≤ s+2*ε := by positivity
    have ha2 : s+2*ε ≤ 2 := by linarith
    have hCa : C^(s+2*ε) ≤ C^2 := by
      calc
        _ ≤ C^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hC1 ha2
        _ = C^2 := by norm_num
    have he : K*δ^s*δ^(-2*s-ε) = δ^(-(s+2*ε)) := by
      dsimp [K]
      rw [← Real.rpow_add hδ,← Real.rpow_add hδ]
      congr 1
      ring
    calc
      _ = 162*F*(K*δ^s*δ^(-2*s-ε)) := by ring
      _ = 162*F*δ^(-(s+2*ε)) := by rw [he]
      _ ≤ 162*F0*(C^(s+2*ε)*(2:ℝ)^((s+2*ε)*(N:ℝ))) := by
        gcongr
        exact incidence_inverse_scale_power hδ (zero_le_one.trans hC1) ha N hscale
      _ ≤ 162*F0*(C^2*(2:ℝ)^((s+2*ε)*(N:ℝ))) := by gcongr
      _ ≤ originalIncidenceCost B*(2:ℝ)^((s+2*ε)*(N:ℝ)) := by
        have hh : 162*F0*C^2 ≤ originalIncidenceCost B := le_max_right _ _
        nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (2:ℝ)^((s+2*ε)*(N:ℝ)) by positivity)]
      _ = (2:ℝ)^(s*(N:ℝ))*(originalIncidenceCost B*(2:ℝ)^((2*ε)*(N:ℝ))) := by
        rw [show (s+2*ε)*(N:ℝ) = s*(N:ℝ)+(2*ε)*(N:ℝ) by ring,
          Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        ring
      _ ≤ (2:ℝ)^(s*(N:ℝ))*(2:ℝ)^(ζ*(N:ℝ)) := mul_le_mul_of_nonneg_left hfinal (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring
end Falconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem descriptor_mask_failure_bound (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J : ℕ) (ha : SourceAngularBounds Q ρ m N lam sig)
    {b : PolicyDescriptor} (hb : ValidDescriptor N b) {x : Plane}
    (hx : ∃ P ∈ occupiedAnchorPaths Q ρ (descriptorAnchor b), x ∈ (Q.descendant P).carrier) :
    sourceArcLength {dir | descriptorSpatialMask Q ρ m N lam sig J 0 b x dir ≠ 1} ≤
      ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
  obtain ⟨P,hP,hx⟩ := hx
  simp only [descriptorSpatialMask,spatialAnchorMask_eq Q hQ ρ _ _ _ _ hP hx]
  apply (circleTestMask_failure_le _ (measurable_descriptorGoodSet _ _ _ _ _ _ _ _ _ _) _ _).trans
  exact descriptorGoodSet_exceptional Q ρ m N lam sig J ha hb
    ((mem_dyadicPaths _ P).mp (Finset.mem_filter.mp hP).1)
theorem listMask_failure_subset (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset PolicyDescriptor) (x : Plane) :
    {dir | descriptorListMask Q ρ m N lam sig J i S x dir ≠ 1} ⊆
      ⋃ b ∈ S, {dir | descriptorSpatialMask Q ρ m N lam sig J i b x dir ≠ 1} := by
  intro dir hdir
  by_contra hn
  have hh : ∀ b ∈ S, descriptorSpatialMask Q ρ m N lam sig J i b x dir = 1 := by
    intro b hb
    by_contra h
    exact hn (mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,h⟩⟩)
  exact hdir (by simp only [descriptorListMask,Finset.prod_eq_one hh])
theorem ae_listMask_failure_bound (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (hcarry : ρ Q.carrierᶜ = 0) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J : ℕ)
    (ha : SourceAngularBounds Q ρ m N lam sig) (S : Finset PolicyDescriptor)
    (hS : ∀ b ∈ S, ValidDescriptor N b) :
    ∀ᵐ x ∂ρ, sourceArcLength {dir | descriptorListMask Q ρ m N lam sig J 0 S x dir ≠ 1} ≤
      (S.card:ENNReal)*ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
  have hx : ∀ᵐ x ∂ρ, ∀ n : ℕ, ∃ P ∈ occupiedAnchorPaths Q ρ n, x ∈ (Q.descendant P).carrier :=
    ae_all_iff.mpr (fun n => ae_occupied_anchor Q ρ hcarry n)
  filter_upwards [hx] with x hx
  apply (measure_mono (listMask_failure_subset Q ρ m N lam sig J 0 S x)).trans
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _b ∈ S, ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
      apply Finset.sum_le_sum
      intro b hb
      exact descriptor_mask_failure_bound Q hQ ρ m N lam sig J ha (hS b hb) (hx _)
    _ = _ := by simp
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
theorem sourceSmoothingLevels_pos {sig kap : ℝ} (hsig : 0 < sig) (hkap : 0 < kap) :
    0 < sourceSmoothingLevels sig kap := by
  unfold sourceSmoothingLevels
  exact Nat.ceil_pos.mpr (by positivity)
theorem outerEntry_spec (m₁ m₂ : ℝ → ℝ) (N : ℕ) {β : ℝ}
    (h₁ : m₁ 0 = 0) (h₂ : m₂ 0 = 0) (hβ : 0 ≤ β) :
    outerEntry m₁ m₂ N β ≤ N ∧
      min (m₁ (outerEntry m₁ m₂ N β)-(outerEntry m₁ m₂ N β:ℝ)/(N:ℝ))
        (m₂ (outerEntry m₁ m₂ N β)-(outerEntry m₁ m₂ N β:ℝ)/(N:ℝ)) ≤ β ∧
      ∀ n : ℕ, outerEntry m₁ m₂ N β < n → n ≤ N →
        β < min (m₁ n-(n:ℝ)/(N:ℝ)) (m₂ n-(n:ℝ)/(N:ℝ)) := by
  classical
  let S := (Finset.range (N+1)).filter fun (n : ℕ) => min (m₁ n-(n:ℝ)/(N:ℝ)) (m₂ n-(n:ℝ)/(N:ℝ)) ≤ β
  have h0 : 0 ∈ S := by simp [S,h₁,h₂,hβ]
  have he : outerEntry m₁ m₂ N β = S.max' ⟨0,h0⟩ := by
    change S.sup id = S.max' ⟨0,h0⟩
    apply le_antisymm
    · exact Finset.sup_le (fun n hn => S.le_max' n hn)
    · exact Finset.le_sup (f := id) (S.max'_mem ⟨0,h0⟩)
  have hm := Finset.mem_filter.mp (S.max'_mem ⟨0,h0⟩)
  rw [he]
  refine ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hm.1),hm.2,?_⟩
  intro n hn hnN
  by_contra hh
  have hnS : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),not_lt.mp hh⟩
  exact (not_le_of_gt hn) (S.le_max' n hnS)
theorem outerDescriptorList_valid (m : ℝ → ℝ) {N q c : ℕ} (hq : 0 < q) (hc : c ≤ N) :
    ∀ b ∈ outerDescriptorList m N q c, ValidDescriptor N b := by
  intro b hb
  obtain rfl | hb := Finset.mem_insert.mp hb
  · exact ⟨Nat.zero_le c,hc⟩
  · exact policyDescriptor_valid _ hq le_rfl hb
theorem outerDescriptorList_card (m : ℝ → ℝ) {N q c : ℕ} (hq : 0 < q) :
    (outerDescriptorList m N q c).card ≤ (N+1)^3+1 := by
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (policyDescriptorList_card _ hq) 1)
theorem outerEndpointMask_bounds (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig kap : ℝ) (c : ℕ) (x : Plane) (dir : UnitCircle) :
    0 ≤ outerEndpointMask Q ρ m N lam sig kap c x dir ∧
      outerEndpointMask Q ρ m N lam sig kap c x dir ≤ 1 := descriptorListMask_bounds Q hQ _ _ _ _ _ _ _ _ _ _
theorem measurable_outerEndpointMask (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig kap : ℝ) (c : ℕ) :
    Measurable (fun z : Plane × UnitCircle => outerEndpointMask Q ρ m N lam sig kap c z.1 z.2) :=
  measurable_descriptorListMask _ _ _ _ _ _ _ _ _
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal
theorem source_measure_set_le_densityNorm (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {p q : ℝ} (hpq : p.HolderConjugate q) (hN : sourceDensityNorm p γ ≠ ∞)
    (S : Set UnitCircle) (hS : MeasurableSet S) :
    γ S ≤ sourceDensityNorm p γ * (sourceArcLength S)^(1-1/p) := by
  have hT : sourceTestNorm q γ ≠ ∞ := by rwa [sourceTestNorm_eq_densityNorm γ hpq]
  let f : UnitCircle → ℝ := S.indicator (fun _ => 1)
  have hf : MemLp f (ENNReal.ofReal q) (γ + sourceArcLength) :=
    memLp_indicator_const _ hS _ (Or.inr (measure_ne_top _ _))
  have hb := sourceTestNorm_measurable_test_bound γ
    (Real.holderConjugate_iff.mp hpq.symm).1.le hT f hf
  have hi : ‖∫ x, f x ∂γ‖ = (γ S).toReal := by
    simp [f, integral_indicator hS, measureReal_def, Real.norm_eq_abs]
  have hn : eLpNorm f (ENNReal.ofReal q) sourceArcLength = (sourceArcLength S)^(1/q) := by
    rw [show f = S.indicator (fun _ => (1 : ℝ)) from rfl,
      eLpNorm_indicator_const hS (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne' ENNReal.ofReal_ne_top]
    simp [ENNReal.toReal_ofReal hpq.symm.nonneg, one_div]
  rw [hi, hn] at hb
  have he : (1:ℝ)/q = 1-1/p := by linarith [hpq.one_div_add_one_div]
  have ht : (sourceArcLength S)^(1/q) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpq.symm.nonneg) (measure_ne_top _ _)
  have hb' := ENNReal.ofReal_le_ofReal hb
  rwa [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hT, ENNReal.ofReal_toReal ht, he, sourceTestNorm_eq_densityNorm γ hpq] at hb'
theorem radial_cap_mass_bound (ν : Measure Plane) [IsFiniteMeasure ν] (x : Plane)
    {p q : ℝ} (hpq : p.HolderConjugate q) {K w : ℝ≥0∞} (hK : K ≠ ∞)
    (hN : sourceDensityNorm p (ν.map (sourceRadialUnit x)) ≤ K)
    (S : Set UnitCircle) (hS : MeasurableSet S) (hSw : sourceArcLength S ≤ w) :
    ν (sourceRadialUnit x ⁻¹' S) ≤ K * w^(1-1/p) := by
  have hexp : 0 ≤ 1-1/p := by
    have he := hpq.one_div_add_one_div
    have hq := one_div_nonneg.mpr hpq.symm.nonneg
    linarith
  rw [← Measure.map_apply (measurable_sourceRadialUnit x) hS]
  exact (source_measure_set_le_densityNorm _ hpq (hN.trans_lt hK.lt_top).ne S hS).trans
    (mul_le_mul' hN (ENNReal.rpow_le_rpow hSw hexp))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
theorem masked_pushforward_decomposition {α β : Type}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (f : α → β) (hf : Measurable f) (w m : α → ℝ≥0∞)
    (hw : Measurable w) (hm : Measurable m) (hm1 : ∀ x, m x ≤ 1) :
    (μ.withDensity w).map f =
      (μ.withDensity (fun x => w x*m x)).map f +
      (μ.withDensity (fun x => w x*(1-m x))).map f := by
  have hd : μ.withDensity w =
      μ.withDensity (fun x => w x*m x) + μ.withDensity (fun x => w x*(1-m x)) := by
    rw [← withDensity_add_left (μ := μ)
      (show Measurable (fun x => w x*m x) from hw.mul hm)
      (fun x => w x*(1-m x))]
    congr 1
    funext x
    dsimp
    rw [← mul_add, add_tsub_cancel_of_le (hm1 x), mul_one]
  rw [hd, Measure.map_add _ _ hf]
theorem removed_pushforward_mass_le {α β : Type}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (f : α → β) (hf : Measurable f) (w m : α → ℝ≥0∞)
    (bad : Set α) (C : ℝ≥0∞)
    (hbound : ∀ᵐ x ∂μ, w x ≤ C)
    (hout : ∀ᵐ x ∂μ, x ∉ bad → m x = 1) :
    (μ.withDensity (fun x => w x*(1-m x))).map f univ ≤ C*μ bad := by
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    (∫⁻ x, w x*(1-m x) ∂μ) ≤ ∫⁻ x, bad.indicator (fun _ => C) x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hbound,hout] with x hx houtx
      by_cases hxb : x ∈ bad
      · rw [Set.indicator_of_mem hxb]
        calc
          w x*(1-m x) ≤ w x*1 := mul_le_mul_right tsub_le_self _
          _ ≤ C := by simpa only [mul_one] using hx
      · rw [Set.indicator_of_notMem hxb, houtx hxb, tsub_self, mul_zero]
    _ ≤ C*μ bad := lintegral_indicator_const_le bad C
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
theorem totalVariation_sub_of_add {α : Type} [MeasurableSpace α]
    (τ σ ρ : Measure α) [IsFiniteMeasure τ] [IsFiniteMeasure σ] [IsFiniteMeasure ρ]
    (h : τ = σ+ρ) : (τ.toSignedMeasure-σ.toSignedMeasure).totalVariation = ρ := by
  have heq : τ.toSignedMeasure = σ.toSignedMeasure+ρ.toSignedMeasure := by
    calc
      τ.toSignedMeasure = (σ+ρ).toSignedMeasure := Measure.toSignedMeasure_congr h
      _ = σ.toSignedMeasure+ρ.toSignedMeasure := Measure.toSignedMeasure_add σ ρ
  rw [heq, add_sub_cancel_left, SignedMeasure.totalVariation_eq_variation,
    Measure.variation_toSignedMeasure]
theorem finite_summands {α : Type} [MeasurableSpace α]
    (τ σ ρ : Measure α) [IsFiniteMeasure τ] (h : τ = σ+ρ) :
    IsFiniteMeasure σ ∧ IsFiniteMeasure ρ := by
  have hσ : σ ≤ τ := by
    rw [h]
    apply Measure.le_iff.mpr
    intro s _
    simp only [Measure.add_apply]
    exact le_add_right le_rfl
  have hρ : ρ ≤ τ := by
    rw [h]
    apply Measure.le_iff.mpr
    intro s _
    simp only [Measure.add_apply]
    exact le_add_left le_rfl
  exact ⟨isFiniteMeasure_of_le τ hσ,isFiniteMeasure_of_le τ hρ⟩
theorem masked_totalVariation_bound {α β : Type}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (f : α → β) (hf : Measurable f) (w m : α → ℝ≥0∞)
    (hw : Measurable w) (hm : Measurable m) (hm1 : ∀ x, m x ≤ 1)
    [IsFiniteMeasure (μ.withDensity w)] (bad : Set α) (C : ℝ≥0∞)
    (hbound : ∀ᵐ x ∂μ, w x ≤ C)
    (hout : ∀ᵐ x ∂μ, x ∉ bad → m x = 1) :
    ∃ (σ ρ : Measure β) (_hσ : IsFiniteMeasure σ) (_hρ : IsFiniteMeasure ρ),
      σ = (μ.withDensity (fun x => w x*m x)).map f ∧
      ρ = (μ.withDensity (fun x => w x*(1-m x))).map f ∧
      (((μ.withDensity w).map f).toSignedMeasure-σ.toSignedMeasure).totalVariation univ
        ≤ C*μ bad := by
  let τ := (μ.withDensity w).map f
  let σ := (μ.withDensity (fun x => w x*m x)).map f
  let ρ := (μ.withDensity (fun x => w x*(1-m x))).map f
  have hdec : τ = σ+ρ := masked_pushforward_decomposition μ f hf w m hw hm hm1
  obtain ⟨hσ,hρ⟩ := finite_summands τ σ ρ hdec
  let := hσ
  let := hρ
  refine ⟨σ,ρ,hσ,hρ,rfl,rfl,?_⟩
  rw [totalVariation_sub_of_add τ σ ρ hdec]
  exact removed_pushforward_mass_le μ f hf w m bad C hbound hout
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
theorem weightedDistance_mass (π : Measure (Plane × Plane)) :
    weightedDistance π univ = ∫⁻ z, distanceWeight z ∂π := by
  rw [weightedDistance, Measure.map_apply (continuous_fst.dist continuous_snd).measurable
    MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
theorem weightedDistance_mass_bounds (π : Measure (Plane × Plane)) [IsProbabilityMeasure π]
    {dmin dmax : ℝ} (hmin : 0 < dmin)
    (hsep : ∀ᵐ z ∂π, dmin ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ dmax) :
    ENNReal.ofReal (dmax ^ (-1/2 : ℝ)) ≤ weightedDistance π univ ∧
      weightedDistance π univ ≤ ENNReal.ofReal (dmin ^ (-1/2 : ℝ)) := by
  rw [weightedDistance_mass]
  constructor
  · calc
      ENNReal.ofReal (dmax ^ (-1/2 : ℝ)) = ∫⁻ _ : Plane × Plane,
        ENNReal.ofReal (dmax ^ (-1/2 : ℝ)) ∂π := by simp
      _ ≤ ∫⁻ z, distanceWeight z ∂π := by
        apply lintegral_mono_ae
        filter_upwards [hsep] with z hz
        apply ENNReal.ofReal_le_ofReal
        exact Real.rpow_le_rpow_of_nonpos (hmin.trans_le hz.1) hz.2 (by norm_num)
  · calc
      (∫⁻ z, distanceWeight z ∂π) ≤ ∫⁻ _ : Plane × Plane,
          ENNReal.ofReal (dmin ^ (-1/2 : ℝ)) ∂π := by
        apply lintegral_mono_ae
        filter_upwards [hsep] with z hz
        apply ENNReal.ofReal_le_ofReal
        exact Real.rpow_le_rpow_of_nonpos hmin hz.1 (by norm_num)
      _ = ENNReal.ofReal (dmin ^ (-1/2 : ℝ)) := by simp
theorem weightedDistance_positive_finite (π : Measure (Plane × Plane)) [IsProbabilityMeasure π]
    {dmin dmax : ℝ} (hmin : 0 < dmin) (hmax : 0 < dmax)
    (hsep : ∀ᵐ z ∂π, dmin ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ dmax) :
    0 < weightedDistance π univ ∧ weightedDistance π univ < ∞ := by
  obtain ⟨hl,hu⟩ := weightedDistance_mass_bounds π hmin hsep
  exact ⟨(ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hmax _)).trans_le hl,
    hu.trans_lt ENNReal.ofReal_lt_top⟩
theorem weightedDistance_carried (π : Measure (Plane × Plane))
    {E : Set Plane} (hE : IsCompact E) (hcarrier : π (E ×ˢ E)ᶜ = 0) :
    weightedDistance π (distanceSet E)ᶜ = 0 := by
  rw [weightedDistance, Measure.map_apply (continuous_fst.dist continuous_snd).measurable
    (distanceSet_measurable hE).compl]
  apply withDensity_absolutelyContinuous π distanceWeight
  apply measure_mono_null _ hcarrier
  intro z hz hzin
  exact hz ⟨z.1,hzin.1,z.2,hzin.2,rfl⟩
theorem product_carried (μ ν : Measure Plane) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set Plane) (hμ : μ Eᶜ = 0) (hν : ν Eᶜ = 0) :
    (μ.prod ν) (E ×ˢ E)ᶜ = 0 := by
  have hleft : (μ.prod ν) (Eᶜ ×ˢ (univ : Set Plane)) = 0 := by simp [Measure.prod_prod,hμ]
  have hright : (μ.prod ν) ((univ : Set Plane) ×ˢ Eᶜ) = 0 := by simp [Measure.prod_prod,hν]
  apply measure_mono_null _ (measure_union_null hleft hright)
  intro z hz
  by_cases hx : z.1 ∈ E
  · right
    refine ⟨Set.mem_univ _, ?_⟩
    intro hy
    exact hz ⟨hx,hy⟩
  · left
    exact ⟨hx,Set.mem_univ _⟩
theorem positive_distance_volume_of_weighted_ac (μ ν : Measure Plane)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set Plane} (hE : IsCompact E) (hμ : μ Eᶜ = 0) (hν : ν Eᶜ = 0)
    {dmin dmax : ℝ} (hmin : 0 < dmin) (hmax : 0 < dmax)
    (hsep : ∀ᵐ z ∂(μ.prod ν), dmin ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ dmax)
    (hac : weightedDistance (μ.prod ν) ≪ volume) : 0 < volume (distanceSet E) := by
  exact distanceSet_positive_of_measure E (weightedDistance (μ.prod ν))
    (weightedDistance_positive_finite (μ.prod ν) hmin hmax hsep).1
    (weightedDistance_carried (μ.prod ν) hE (product_carried μ ν E hμ hν)) hac
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal
theorem measurable_sourceRadialUnit_joint :
    Measurable (fun z : Plane × Plane => sourceRadialUnit z.1 z.2) := by
  apply Measurable.subtype_mk
  change Measurable (fun z : Plane × Plane => sourceRadialVector z.1 z.2)
  unfold sourceRadialVector
  apply Measurable.ite (isClosed_eq continuous_snd continuous_fst).measurableSet measurable_const
  fun_prop
theorem measurableSet_radialFailure (S : Plane → Set UnitCircle)
    (hS : MeasurableSet {z : Plane × UnitCircle | z.2 ∈ S z.1}) :
    MeasurableSet (radialFailure S) :=
  hS.preimage (measurable_fst.prodMk measurable_sourceRadialUnit_joint)
theorem radial_failure_mass_le (μ ν : ProbabilityMeasure Plane)
    {p q : ℝ} (hpq : p.HolderConjugate q) {K w : ℝ≥0∞} (hK : K ≠ ∞)
    (hN : ∀ᵐ x ∂(μ : Measure Plane), sourceDensityNorm p ((ν : Measure Plane).map (sourceRadialUnit x)) ≤ K)
    (S : Plane → Set UnitCircle)
    (hS : MeasurableSet {z : Plane × UnitCircle | z.2 ∈ S z.1})
    (hSw : ∀ᵐ x ∂(μ : Measure Plane), sourceArcLength (S x) ≤ w) :
    ((μ : Measure Plane).prod ν) (radialFailure S) ≤ K*w^(1-1/p) := by
  rw [Measure.prod_apply (measurableSet_radialFailure S hS)]
  calc
    (∫⁻ x, (ν : Measure Plane) (Prod.mk x ⁻¹' radialFailure S) ∂(μ : Measure Plane)) ≤
        ∫⁻ _, K*w^(1-1/p) ∂(μ : Measure Plane) := by
      apply lintegral_mono_ae
      filter_upwards [hN, hSw] with x hx hw
      have hSx : MeasurableSet (S x) := hS.preimage (measurable_const.prodMk measurable_id)
      exact radial_cap_mass_bound ν x hpq hK hx (S x) hSx hw
    _ = _ := by simp
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem actualClassDomain_disjoint (Q : DyadicSquare) (hQ : 0 < Q.side) (μ : Measure Plane)
    (N B : ℕ) {T U : List ℕ} (hTU : T ≠ U) :
    Disjoint (actualClassDomain Q μ N B T) (actualClassDomain Q μ N B U) := by
  apply leafUnion_disjoint Q hQ (N := N)
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  · exact classLeaves_disjoint _ _ hTU
theorem measurableSet_actualClassDomain (Q : DyadicSquare) (μ : Measure Plane) (N B : ℕ) (T : List ℕ) :
    MeasurableSet (actualClassDomain Q μ N B T) := leafUnion_measurable _ _
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem outerEntry_le (m₁ m₂ : ℝ → ℝ) (N : ℕ) (β : ℝ) : outerEntry m₁ m₂ N β ≤ N := by
  apply Finset.sup_le
  intro n hn
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
theorem actualClassMeasure_carry (Q : DyadicSquare) (hQ : 0 < Q.side) (μ : Measure Plane) (N B : ℕ) (T : List ℕ) :
    actualClassMeasure Q μ N B T Q.carrierᶜ = 0 := by
  rw [actualClassMeasure,normalizedClass_apply]
  have he : Q.carrierᶜ ∩ leafUnion Q (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1 (leafUnion_subset Q hQ _ hx.2)
  rw [he,measure_empty,mul_zero]
theorem measurableSet_outerAllEntryFailure (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig kap : ℝ) :
    MeasurableSet {z : Plane × UnitCircle | z.2 ∈ outerAllEntryFailure Q ρ m N lam sig kap z.1} := by
  have he : {z : Plane × UnitCircle | z.2 ∈ outerAllEntryFailure Q ρ m N lam sig kap z.1} =
      ⋃ c ∈ Finset.range (N+1), {z : Plane × UnitCircle | outerEndpointMask Q ρ m N lam sig kap c z.1 z.2 ≠ 1} := by
    ext z
    simp only [outerAllEntryFailure,mem_ofPred_eq,mem_iUnion]
  rw [he]
  exact Finset.measurableSet_biUnion _ (fun entry _ =>
    (measurableSet_eq_fun (measurable_outerEndpointMask Q ρ m N lam sig kap entry)
      measurable_const).compl)
theorem ae_outerAllEntryFailure_bound (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (hcarry : ρ Q.carrierᶜ = 0) (m : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (lam sig : ℝ) {kap : ℝ} (hkap : 0 < kap) (ha : SourceAngularBounds Q ρ m N lam sig) :
    ∀ᵐ x ∂ρ, sourceArcLength (outerAllEntryFailure Q ρ m N lam sig kap x) ≤
      ((N+1:ℕ):ENNReal)*(((N+1)^3+1:ℕ):ENNReal)*ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
  have hq := sourcePolicyBlock_pos hN hkap
  have hcard (entry : ℕ) :
      ((outerDescriptorList m N (sourcePolicyBlock N kap) entry).card : ENNReal) ≤
        (((N+1)^3+1 : ℕ) : ENNReal) := by
    exact_mod_cast outerDescriptorList_card m hq (c := entry)
  have hx : ∀ᵐ x ∂ρ, ∀ c : ℕ, c ≤ N → sourceArcLength
      {dir | outerEndpointMask Q ρ m N lam sig kap c x dir ≠ 1} ≤
        (((N+1)^3+1:ℕ):ENNReal)*ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
    apply ae_all_iff.mpr
    intro c
    by_cases hc : c ≤ N
    · filter_upwards [ae_listMask_failure_bound Q hQ ρ hcarry m N lam sig (sourceSmoothingLevels sig kap) ha
        (outerDescriptorList m N (sourcePolicyBlock N kap) c) (outerDescriptorList_valid m hq hc)] with x hx
      intro _
      exact hx.trans (mul_le_mul_left (hcard c) _)
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hc h))
  filter_upwards [hx] with x hx
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _c ∈ Finset.range (N+1), (((N+1)^3+1:ℕ):ENNReal)*ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
      apply Finset.sum_le_sum
      intro c hc
      exact hx c (Nat.le_of_lt_succ (Finset.mem_range.mp hc))
    _ = _ := by simp [mul_assoc]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem actual_class_family (Q : DyadicSquare) (hQ : Q.side = 1)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (hcarry : μ Q.carrierᶜ = 0)
    {δ C lam sig : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam) (hsig : 0 < sig)
    (hball : ∀ x : Plane, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^(1+δ))) :
    ∃ H N₀ : ℕ, 0 < H ∧ (H:ℝ) ≤ 1/lam+2 ∧ ∀ N ≥ N₀,
      ∃ m : List ℕ → ℝ → ℝ, ActualClassFamily Q μ N H δ lam sig m := by
  classical
  obtain ⟨H,N₀,hH,hHbound,hr⟩ := actual_angular_regularization Q hQ μ hcarry hC hlam hsig hball
  refine ⟨H,N₀,hH,hHbound,?_⟩
  intro N hN
  obtain ⟨hc,hd,hp⟩ := hr N hN
  let S := retainedClassLabels Q μ N (N/H) (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
  let m : List ℕ → ℝ → ℝ := fun T => if hT : T ∈ S then Classical.choose (hp T hT).2 else fun _ => 0
  refine ⟨m,⟨hc,hd,fun T hT => (hp T hT).1,?_⟩⟩
  intro T hT
  change T ∈ S at hT
  simpa only [m, dif_pos hT] using Classical.choose_spec (hp T hT).2
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem ae_actualClassMeasure_imp (Q : DyadicSquare) (μ : Measure Plane) [IsFiniteMeasure μ]
    (N B : ℕ) (T : List ℕ) (P : Plane → Prop)
    (hP : ∀ᵐ x ∂actualClassMeasure Q μ N B T, P x) :
    ∀ᵐ x ∂μ, x ∈ actualClassDomain Q μ N B T → P x := by
  apply (ae_restrict_iff' (measurableSet_actualClassDomain Q μ N B T)).mp
  simp only [actualClassMeasure,normalizedClass,classMeasure,Measure.restrict_apply_univ] at hP
  change ∀ᵐ x ∂(μ (actualClassDomain Q μ N B T))⁻¹ • μ.restrict (actualClassDomain Q μ N B T), P x at hP
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _))).mp hP
theorem measurableSet_retainedAngularFailure (Q : DyadicSquare) (μ : Measure Plane)
    (m : List ℕ → ℝ → ℝ) (N B : ℕ) (lam sig kap : ℝ) :
    MeasurableSet {z : Plane × UnitCircle | z.2 ∈ retainedAngularFailure Q μ m N B lam sig kap z.1} := by
  have he : {z : Plane × UnitCircle | z.2 ∈ retainedAngularFailure Q μ m N B lam sig kap z.1} =
      ⋃ T ∈ retainedClassLabels Q μ N B (ENNReal.ofReal (((2:ℝ)^N)^(-lam))),
        {z : Plane × UnitCircle | z.1 ∈ actualClassDomain Q μ N B T ∧
          z.2 ∈ outerAllEntryFailure Q (actualClassMeasure Q μ N B T) (m T) N lam sig kap z.1} := by
    ext z
    simp only [retainedAngularFailure,mem_ofPred_eq,mem_iUnion]
  rw [he]
  apply Finset.measurableSet_biUnion
  intro T _
  exact ((measurableSet_actualClassDomain Q μ N B T).preimage measurable_fst).inter
    (measurableSet_outerAllEntryFailure _ _ _ _ _ _ _)
theorem ae_retainedAngularFailure_bound (Q : DyadicSquare) (hQ : 0 < Q.side) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (m : List ℕ → ℝ → ℝ) {N H : ℕ} (hN : 0 < N)
    (δ lam sig : ℝ) {kap : ℝ} (hkap : 0 < kap) (hf : ActualClassFamily Q μ N H δ lam sig m) :
    ∀ᵐ x ∂μ, sourceArcLength (retainedAngularFailure Q μ m N (N/H) lam sig kap x) ≤
      (((4*N+1)^(2*H+1):ℕ):ENNReal)*((N+1:ℕ):ENNReal)*(((N+1)^3+1:ℕ):ENNReal)*
        ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
  classical
  let S := retainedClassLabels Q μ N (N/H) (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
  let w := ((N+1:ℕ):ENNReal)*(((N+1)^3+1:ℕ):ENNReal)*ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig)))
  have hx : ∀ᵐ x ∂μ, ∀ T : List ℕ, T ∈ S → x ∈ actualClassDomain Q μ N (N/H) T →
      sourceArcLength (outerAllEntryFailure Q (actualClassMeasure Q μ N (N/H) T) (m T) N lam sig kap x) ≤ w := by
    apply ae_all_iff.mpr
    intro T
    by_cases hT : T ∈ S
    · filter_upwards [ae_actualClassMeasure_imp Q μ N (N/H) T _
        (ae_outerAllEntryFailure_bound Q hQ _ (actualClassMeasure_carry Q hQ μ N (N/H) T) (m T)
          hN lam sig hkap (hf.profiles T hT).2)] with x hx
      exact fun _ => hx
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hT h))
  filter_upwards [hx] with x hx
  have hb : sourceArcLength (retainedAngularFailure Q μ m N (N/H) lam sig kap x) ≤ (S.card:ENNReal)*w := by
    apply (measure_biUnion_finset_le _ _).trans
    calc
      _ ≤ ∑ _T ∈ S, w := by
        apply Finset.sum_le_sum
        intro T hT
        by_cases hdom : x ∈ actualClassDomain Q μ N (N/H) T
        · apply (measure_mono (fun _ h => h.2)).trans
          exact hx T hT hdom
        · have he : {dir | x ∈ actualClassDomain Q μ N (N/H) T ∧
              dir ∈ outerAllEntryFailure Q (actualClassMeasure Q μ N (N/H) T) (m T) N lam sig kap x} = ∅ := by
            ext dir; simp [hdom]
          rw [he,measure_empty]
          exact zero_le
      _ = _ := by simp
  apply hb.trans
  simpa only [w,mul_assoc] using
    mul_le_mul_left (show (S.card:ENNReal) ≤ (((4*N+1)^(2*H+1):ℕ):ENNReal) from by dsimp only [S]; exact_mod_cast hf.count) w
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem sourceRadialUnit_swap {x y : Plane} (hxy : x ≠ y) :
    sourceRadialUnit y x = circleAntipode (sourceRadialUnit x y) := by
  apply Subtype.ext
  change sourceRadialVector y x = -sourceRadialVector x y
  simp only [sourceRadialVector,if_neg hxy,if_neg hxy.symm]
  rw [← neg_sub y x,norm_neg,smul_neg]
theorem outerEndpointMask_radial_swap (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig kap : ℝ) (c : ℕ) (z x y : Plane) :
    outerEndpointMask Q ρ m N lam sig kap c z (sourceRadialUnit y x) =
      outerEndpointMask Q ρ m N lam sig kap c z (sourceRadialUnit x y) := by
  by_cases hxy : x = y
  · subst y; rfl
  · rw [sourceRadialUnit_swap hxy]
    exact descriptorListMask_antipodal _ _ _ _ _ _ _ _ _ _ _
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem measurable_twoRootPairMask (Q₀ Q₁ : DyadicSquare) (ρ ν : Measure Plane)
    (m₀ m₁ : ℝ → ℝ) (N : ℕ) (lam sig kap β : ℝ) :
    Measurable (twoRootPairMask Q₀ Q₁ ρ ν m₀ m₁ N lam sig kap β) := by
  let entry := outerEntry m₀ m₁ N β
  let leftMask : Plane × UnitCircle → ℝ := fun endpoint =>
    outerEndpointMask Q₀ ρ m₀ N lam sig kap entry endpoint.1 endpoint.2
  let rightMask : Plane × UnitCircle → ℝ := fun endpoint =>
    outerEndpointMask Q₁ ν m₁ N lam sig kap entry endpoint.1 endpoint.2
  have hleft : Measurable leftMask :=
    measurable_outerEndpointMask Q₀ ρ m₀ N lam sig kap entry
  have hright : Measurable rightMask :=
    measurable_outerEndpointMask Q₁ ν m₁ N lam sig kap entry
  change Measurable (fun point : Plane × Plane => ENNReal.ofReal
    (leftMask (point.1, sourceRadialUnit point.1 point.2) *
      rightMask (point.2, sourceRadialUnit point.1 point.2)))
  exact ((hleft.comp (measurable_fst.prodMk measurable_sourceRadialUnit_joint)).mul
    (hright.comp (measurable_snd.prodMk measurable_sourceRadialUnit_joint))).ennreal_ofReal
theorem twoRootPairMask_le_one (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side)
    (ρ ν : Measure Plane) (m₀ m₁ : ℝ → ℝ) (N : ℕ) (lam sig kap β : ℝ) (z : Plane × Plane) :
    twoRootPairMask Q₀ Q₁ ρ ν m₀ m₁ N lam sig kap β z ≤ 1 := by
  apply ENNReal.ofReal_le_one.mpr
  have h₀ := outerEndpointMask_bounds Q₀ hQ₀ ρ m₀ N lam sig kap (outerEntry m₀ m₁ N β) z.1 (sourceRadialUnit z.1 z.2)
  have h₁ := outerEndpointMask_bounds Q₁ hQ₁ ν m₁ N lam sig kap (outerEntry m₀ m₁ N β) z.2 (sourceRadialUnit z.1 z.2)
  nlinarith
theorem measurable_twoRootRetainedMask (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) (a : List ℕ × List ℕ) :
    Measurable (twoRootRetainedMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a) :=
  (measurable_twoRootPairMask ..).indicator
    ((measurableSet_actualClassDomain ..).prod (measurableSet_actualClassDomain ..))
theorem measurable_restoredTwoRootMask (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) :
    Measurable (restoredTwoRootMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β) :=
  Finset.measurable_sum _ (fun _ _ => measurable_twoRootRetainedMask ..)
theorem twoRoot_domain_unique (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side)
    (μ ν : Measure Plane) (N B₀ B₁ : ℕ) {a b : List ℕ × List ℕ} {z : Plane × Plane}
    (ha : z ∈ actualClassDomain Q₀ μ N B₀ a.1 ×ˢ actualClassDomain Q₁ ν N B₁ a.2)
    (hb : z ∈ actualClassDomain Q₀ μ N B₀ b.1 ×ˢ actualClassDomain Q₁ ν N B₁ b.2) : a = b := by
  apply Prod.ext
  · by_contra hn
    exact Set.disjoint_left.mp (actualClassDomain_disjoint Q₀ hQ₀ μ N B₀ hn) ha.1 hb.1
  · by_contra hn
    exact Set.disjoint_left.mp (actualClassDomain_disjoint Q₁ hQ₁ ν N B₁ hn) ha.2 hb.2
theorem restoredTwoRootMask_on_pair (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side)
    (μ ν : Measure Plane) (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ)
    {a : List ℕ × List ℕ} (ha : a ∈ retainedRootPairs Q₀ Q₁ μ ν N B₀ B₁ lam) {z : Plane × Plane}
    (hz : z ∈ actualClassDomain Q₀ μ N B₀ a.1 ×ˢ actualClassDomain Q₁ ν N B₁ a.2) :
    restoredTwoRootMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β z =
      twoRootPairMask Q₀ Q₁ (actualClassMeasure Q₀ μ N B₀ a.1)
        (actualClassMeasure Q₁ ν N B₁ a.2) (m₀ a.1) (m₁ a.2) N lam sig kap β z := by
  classical
  rw [restoredTwoRootMask, Finset.sum_eq_single a]
  · exact Set.indicator_of_mem hz _
  · intro b _ hba
    apply Set.indicator_of_notMem
    exact fun hb => hba (twoRoot_domain_unique Q₀ Q₁ hQ₀ hQ₁ μ ν N B₀ B₁ hb hz)
  · exact fun hn => (hn ha).elim
theorem restoredTwoRootMask_discarded (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) {z : Plane × Plane}
    (hz : z.1 ∉ retainedClassUnion Q₀ μ N B₀ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) ∨
      z.2 ∉ retainedClassUnion Q₁ ν N B₁ (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))) :
    restoredTwoRootMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β z = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  have ha := Finset.mem_product.mp ha
  apply Set.indicator_of_notMem
  intro h
  rcases hz with hz | hz
  · exact hz (mem_iUnion₂.mpr ⟨a.1,ha.1,h.1⟩)
  · exact hz (mem_iUnion₂.mpr ⟨a.2,ha.2,h.2⟩)
theorem restoredTwoRootMask_le_one (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side)
    (μ ν : Measure Plane) (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) (z : Plane × Plane) :
    restoredTwoRootMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β z ≤ 1 := by
  classical
  by_cases hx : z.1 ∈ retainedClassUnion Q₀ μ N B₀ (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
  · by_cases hy : z.2 ∈ retainedClassUnion Q₁ ν N B₁ (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
    · obtain ⟨T,hT,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨U,hU,hy⟩ := mem_iUnion₂.mp hy
      rw [restoredTwoRootMask_on_pair Q₀ Q₁ hQ₀ hQ₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β
        (a := (T,U)) (Finset.mem_product.mpr ⟨hT,hU⟩) ⟨hx,hy⟩]
      exact twoRootPairMask_le_one Q₀ Q₁ hQ₀ hQ₁ ..
    · rw [restoredTwoRootMask_discarded Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β (Or.inr hy)]
      exact zero_le_one
  · rw [restoredTwoRootMask_discarded Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β (Or.inl hx)]
    exact zero_le_one
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem weightedProductInput_finite (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) (hsep : ∀ᵐ z ∂μ.prod ν, r ≤ dist z.1 z.2) :
    IsFiniteMeasure ((μ.prod ν).withDensity distanceWeight) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply lt_of_le_of_lt (b := ENNReal.ofReal (r^(-1/2:ℝ))) _ ENNReal.ofReal_lt_top
  calc
    _ ≤ ∫⁻ _ : Plane × Plane, ENNReal.ofReal (r^(-1/2:ℝ)) ∂μ.prod ν := by
      apply lintegral_mono_ae
      filter_upwards [hsep] with z hz
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr hz (by norm_num))
    _ = _ := by simp
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem restoredTwoRootCandidate_decomposition (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side) (μ ν : Measure Plane)
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) :
    weightedDistance (μ.prod ν) = restoredTwoRootCandidate Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β+
      restoredTwoRootRemoved Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β := by
  exact masked_pushforward_decomposition (μ.prod ν) (fun z => dist z.1 z.2) (by fun_prop)
    distanceWeight (restoredTwoRootMask Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β) (by unfold distanceWeight; fun_prop)
    (measurable_restoredTwoRootMask ..)
    (fun z => restoredTwoRootMask_le_one Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β z)
theorem restoredTwoRootCandidate_finite (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side) (μ ν : Measure Plane)
    [IsFiniteMeasure ((μ.prod ν).withDensity distanceWeight)]
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) :
    IsFiniteMeasure (restoredTwoRootCandidate Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β) ∧
      IsFiniteMeasure (restoredTwoRootRemoved Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β) :=
  finite_summands _ _ _ (restoredTwoRootCandidate_decomposition Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β)
theorem restoredTwoRootCandidate_totalVariation (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side) (μ ν : Measure Plane)
    [IsFiniteMeasure ((μ.prod ν).withDensity distanceWeight)]
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) :
    let h := restoredTwoRootCandidate_finite Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β
    letI := h.1
    letI := h.2
    ((weightedDistance (μ.prod ν)).toSignedMeasure-
      (restoredTwoRootCandidate Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β).toSignedMeasure).totalVariation =
      restoredTwoRootRemoved Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β := by
  let := (restoredTwoRootCandidate_finite Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β).1
  let := (restoredTwoRootCandidate_finite Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β).2
  exact totalVariation_sub_of_add _ _ _ (restoredTwoRootCandidate_decomposition Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem coe_actualClassMass (Q : DyadicSquare) (μ : Measure Plane) [IsFiniteMeasure μ]
    (N B : ℕ) (T : List ℕ) :
    (actualClassMass Q μ N B T : ENNReal) = μ (actualClassDomain Q μ N B T) :=
  ENNReal.coe_toNNReal (measure_ne_top μ _)
theorem actualClassMass_smul_measure (Q : DyadicSquare) (μ : Measure Plane) [IsFiniteMeasure μ]
    (N B : ℕ) (T : List ℕ) :
    actualClassMass Q μ N B T • actualClassMeasure Q μ N B T =
      μ.restrict (actualClassDomain Q μ N B T) := by
  rw [ENNReal.smul_def,coe_actualClassMass]
  simp only [actualClassMeasure,normalizedClass,classMeasure,Measure.restrict_apply_univ]
  change μ (actualClassDomain Q μ N B T) •
    ((μ (actualClassDomain Q μ N B T))⁻¹ • μ.restrict (actualClassDomain Q μ N B T)) = _
  by_cases h : μ (actualClassDomain Q μ N B T) = 0
  · rw [h,zero_smul,Measure.restrict_eq_zero.mpr h]
  · rw [smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top μ _),one_smul]
theorem actualClassMass_sum_le_one (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (N B : ℕ) (t : ENNReal) :
    (∑ T ∈ retainedClassLabels Q μ N B t, (actualClassMass Q μ N B T : ℝ)) ≤ 1 := by
  have h := retainedClass_mass_sum_le_one Q hQ μ N B t
  simp only [classMeasure,Measure.restrict_apply_univ] at h
  change (∑ T ∈ retainedClassLabels Q μ N B t, μ (actualClassDomain Q μ N B T)) ≤ 1 at h
  simp_rw [← coe_actualClassMass Q μ N B] at h
  exact_mod_cast h
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem measurable_pairRadialUnit :
    Measurable (fun z : Plane × Plane => sourceRadialUnit z.2 z.1) := by
  apply Measurable.subtype_mk
  change Measurable (fun z : Plane × Plane => sourceRadialVector z.2 z.1)
  unfold sourceRadialVector
  exact Measurable.ite (isClosed_eq continuous_fst continuous_snd).measurableSet
    measurable_const (by fun_prop)
theorem measurable_endpointDescriptorGood (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (d : PolicyDescriptor) :
    MeasurableSet (endpointDescriptorGood Q ρ m N lam sig J i d) := by
  simp only [endpointDescriptorGood, ofPred_forall]
  apply MeasurableSet.iInter
  intro P
  apply MeasurableSet.iInter
  intro _
  exact ((Q.descendant P).measurable.preimage measurable_fst).himp
    ((measurable_descriptorGoodSet Q ρ m N lam sig J i P d).preimage measurable_snd)
theorem measurable_positiveDistanceGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N q a t : ℕ) (lam sig : ℝ) (J i : ℕ) :
    MeasurableSet (positiveDistanceGoodSet Q ρ m N q a t lam sig J i) := by
  simp only [positiveDistanceGoodSet, ofPred_forall]
  apply Finset.measurableSet_biInter
  intro d _
  exact ((measurable_endpointDescriptorGood Q ρ m N lam sig J i d).preimage
    (measurable_fst.prodMk measurable_pairRadialUnit)).inter
    ((measurable_endpointDescriptorGood Q ρ m N lam sig J i d).preimage
    (measurable_snd.prodMk measurable_pairRadialUnit))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
theorem measurable_good (d : PositiveDistanceData) : MeasurableSet d.good :=
  measurable_positiveDistanceGoodSet _ _ _ _ _ _ _ _ _ _ _
theorem distance_apply (d : PositiveDistanceData) {s : Set ℝ} (hs : MeasurableSet s) :
    d.distance s = d.cellPair {z | dist z.1 z.2 ∈ s ∧ z ∈ d.good} := by
  rw [distance,Measure.map_apply (continuous_fst.dist continuous_snd).measurable hs,
    pair,Measure.restrict_apply ((continuous_fst.dist continuous_snd).measurable hs)]
  rfl
theorem distance_prod (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ] :
    d.distance.prod e.distance = Measure.map
      (fun z : (Plane × Plane) × (Plane × Plane) =>
        (dist z.1.1 z.1.2, dist z.2.1 z.2.2)) (d.pair.prod e.pair) :=
  Measure.map_prod_map _ _ (continuous_fst.dist continuous_snd).measurable
    (continuous_fst.dist continuous_snd).measurable
theorem distance_collision (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] (w : ℝ) :
    (d.distance.prod d.distance) {z : ℝ × ℝ | |z.1-z.2| ≤ w} =
      (d.pair.prod d.pair) {z | |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ w} := by
  rw [distance_prod,Measure.map_apply (by fun_prop) (by measurability)]
  rfl
theorem coincidence_four_point (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] :
    d.coincidence = d.normalization * (d.cellPair.prod d.cellPair)
      {z | |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ 100*d.width ∧
        z.1 ∈ d.good ∧ z.2 ∈ d.good} := by
  rw [coincidence,pair,Measure.prod_restrict,Measure.restrict_apply (by measurability)]
  rfl
theorem lintegral_distance_prod (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂d.distance.prod e.distance) =
      ∫⁻ z, F (dist z.1.1 z.1.2,dist z.2.1 z.2.2) ∂d.pair.prod e.pair := by
  rw [distance_prod,lintegral_map hF (by fun_prop)]
theorem lintegral_drop_extra_restriction (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F)
    (S : Set ((Plane × Plane) × (Plane × Plane))) :
    (∫⁻ z in S, F (dist z.1.1 z.1.2,dist z.2.1 z.2.2) ∂d.pair.prod e.pair) ≤
      ∫⁻ z, F z ∂d.distance.prod e.distance := by
  rw [lintegral_distance_prod d e F hF]
  exact lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem descriptorSpatialMask_eq_one_of_good (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) {x : Plane} {dir : UnitCircle}
    (hx : ∃ P ∈ occupiedAnchorPaths Q ρ (descriptorAnchor b), x ∈ (Q.descendant P).carrier)
    (hg : (x,dir) ∈ endpointDescriptorGood Q ρ m N lam sig J i b) :
    descriptorSpatialMask Q ρ m N lam sig J i b x dir = 1 := by
  obtain ⟨P,hP,hx⟩ := hx
  unfold descriptorSpatialMask
  rw [spatialAnchorMask_eq Q hQ ρ _ _ _ _ hP hx]
  exact circleTestMask_eq_one _ _ _ (hg P (Finset.mem_filter.mp hP).1 hx)
namespace PositiveDistanceData
theorem measurable_minimalMask (d : PositiveDistanceData) :
    Measurable d.minimalMask := by
  let descriptors := policyDescriptorList
    (fun level => d.mass level-(level:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
  let mask : Plane × UnitCircle → ℝ := fun point =>
    descriptorListMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i descriptors
      point.1 point.2
  have hmask : Measurable mask :=
    measurable_descriptorListMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i descriptors
  change Measurable (fun point : Plane × Plane =>
    mask (point.1, sourceRadialUnit point.2 point.1) *
      mask (point.2, sourceRadialUnit point.2 point.1))
  exact (hmask.comp (measurable_fst.prodMk measurable_pairRadialUnit)).mul
    (hmask.comp (measurable_snd.prodMk measurable_pairRadialUnit))
theorem minimalMask_bounds (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (z : Plane × Plane) : 0 ≤ d.minimalMask z ∧ d.minimalMask z ≤ 1 := by
  have h₁ := descriptorListMask_bounds d.Q hQ d.ρ d.mass d.N d.lam d.sig d.J d.i
    (policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t)
    z.1 (sourceRadialUnit z.2 z.1)
  have h₂ := descriptorListMask_bounds d.Q hQ d.ρ d.mass d.N d.lam d.sig d.J d.i
    (policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t)
    z.2 (sourceRadialUnit z.2 z.1)
  exact ⟨mul_nonneg h₁.1 h₂.1,
    (mul_le_mul_of_nonneg_right h₁.2 h₂.1).trans (by simpa only [one_mul] using h₂.2)⟩
theorem ae_minimalMask_eq_one_on_good (d : PositiveDistanceData) [SFinite d.ρ]
    (hQ : 0 < d.Q.side) (hcarry : d.ρ d.Q.carrierᶜ = 0) :
    ∀ᵐ z ∂d.cellPair, z ∈ d.good → d.minimalMask z = 1 := by
  have ha : ∀ᵐ x ∂d.ρ, ∀ n : ℕ, ∃ P ∈ occupiedAnchorPaths d.Q d.ρ n,
      x ∈ (d.Q.descendant P).carrier :=
    ae_all_iff.mpr (fun n => ae_occupied_anchor d.Q d.ρ hcarry n)
  change ∀ᵐ z ∂(d.ρ.restrict (d.Q.descendant d.X).carrier).prod
    (d.ρ.restrict (d.Q.descendant d.Y).carrier), _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae ha),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae ha)] with z hz₁ hz₂ hg
  have hprod : ∀ x : Plane,
      (∀ n : ℕ, ∃ P ∈ occupiedAnchorPaths d.Q d.ρ n, x ∈ (d.Q.descendant P).carrier) →
      (∀ b ∈ policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t,
        (x,sourceRadialUnit z.2 z.1) ∈ endpointDescriptorGood d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i b) →
      descriptorListMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i
        (policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t)
        x (sourceRadialUnit z.2 z.1) = 1 := by
    intro x hx hgood
    exact Finset.prod_eq_one (fun b hb => descriptorSpatialMask_eq_one_of_good
      d.Q hQ d.ρ d.mass d.N d.lam d.sig d.J d.i b (hx _) (hgood b hb))
  rw [minimalMask,hprod z.1 hz₁ (fun b hb => (hg b hb).1),
    hprod z.2 hz₂ (fun b hb => (hg b hb).2),one_mul]
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
 theorem endpoint_direction_dist_le {x y c d : Plane} (hxy : y ≠ x) (hcd : d ≠ c) :
    dist (sourceRadialUnit x y) (sourceRadialUnit c d) ≤
      2*(dist x c + dist y d)/dist x y := by
  change dist (sourceRadialVector x y) (sourceRadialVector c d) ≤ _
  simp only [sourceRadialVector, if_neg hxy, if_neg hcd]
  have hn := normalized_vector_dist_le (y-x) (d-c) (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hcd)
  have hd : dist (y-x) (d-c) ≤ dist x c + dist y d := by
    rw [dist_eq_norm, show (y-x)-(d-c) = (y-d)-(x-c) by abel]
    exact (norm_sub_le _ _).trans_eq (by rw [dist_eq_norm,dist_eq_norm]; ring)
  have he : ‖y-x‖ = dist x y := by rw [dist_eq_norm, norm_sub_rev]
  rw [he] at hn ⊢
  exact hn.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num))
    (dist_nonneg))
 theorem dyadic_endpoint_direction_dist_le (P Q : DyadicSquare)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {x y : Plane}
    (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) (hxy : y ≠ x)
    (hc : Q.center ≠ P.center) :
    dist (sourceRadialUnit x y) (sourceRadialUnit P.center Q.center) ≤
      4*(P.side+Q.side)/dist x y := by
  apply (endpoint_direction_dist_le hxy hc).trans
  have h1 := P.dist_le hP.le hx (P.center_mem hP)
  have h2 := Q.dist_le hQ.le hy (Q.center_mem hQ)
  apply div_le_div_of_nonneg_right _ dist_nonneg
  linarith
 theorem excluded_direction_separation {actual center dir : UnitCircle} {δ ε K : ℝ}
    (hmove : dist actual center ≤ ε) (hexcluded : K*δ ≤ dist center dir) :
    K*δ-ε ≤ dist actual dir := by
  have htri := dist_triangle center actual dir
  rw [dist_comm center actual] at htri
  linarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem dyadic_power_real (N : ℕ) (s : ℝ) :
    ((2 : ℝ)^N)^s = (2 : ℝ)^((N : ℝ)*s) := by
  rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
theorem graphUncappedAngularScale_pos (N : ℕ) (sig t : ℝ) :
    0 < graphUncappedAngularScale N sig t := by
  unfold graphUncappedAngularScale
  positivity
theorem graphAngularScale_pos (N : ℕ) (sig t : ℝ) {c₀ : ℝ} (hc : 0 < c₀) :
    0 < graphAngularScale N sig t c₀ := lt_min hc (graphUncappedAngularScale_pos N sig t)
theorem graphAngularScale_cap_inactive {sig κ c₀ : ℝ}
    (hgap : 10*sig < κ) (hc : 0 < c₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t : ℝ, κ*(N : ℝ) ≤ t →
      graphAngularScale N sig t c₀ = graphUncappedAngularScale N sig t := by
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed (sub_pos.mpr hgap) c₀⁻¹
  refine ⟨N₀,?_⟩
  intro N hN t ht
  apply min_eq_right
  have hb : graphUncappedAngularScale N sig t ≤ ((2 : ℝ)^N)^(sig*10-κ) := by
    simp only [graphUncappedAngularScale, dyadic_power_real, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  have hp : 0 < ((2 : ℝ)^N)^(κ-10*sig) := by positivity
  have hi := inv_anti₀ (inv_pos.mpr hc) (hN₀ N hN)
  simp only [inv_inv] at hi
  apply hb.trans
  convert hi using 1
  rw [show sig*10-κ = -(κ-10*sig) by ring, Real.rpow_neg (by positivity)]
theorem inactive_bin_scale_slack (N L : ℕ) {sig t u c Λ : ℝ}
    (hsig : 0 ≤ sig) (hc : 0 < c)
    (ht : t ≤ u+2*sig*(N : ℝ)) (hu : 10*sig*(N : ℝ) ≤ u)
    (hL : (L : ℝ) ≤ u+2*sig*(N : ℝ))
    (hΛ : c*(2 : ℝ)^(t+u) ≤ Λ) :
    c*((2 : ℝ)^N)^(18*sig) ≤ Λ*(graphUncappedAngularScale N sig t)^2 ∧
    sourceSymbolScale N sig L / (Λ*graphUncappedAngularScale N sig t) ≤
      c⁻¹*((2 : ℝ)^N)^(-19*sig) := by
  have hδ := graphUncappedAngularScale_pos N sig t
  have hΛp : 0 < Λ := (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)).trans_le hΛ
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hδeq : (2 : ℝ)^(t+u)*graphUncappedAngularScale N sig t =
      (2 : ℝ)^u * ((2 : ℝ)^N)^(10*sig) := by
    unfold graphUncappedAngularScale
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    ring
  constructor
  · have hb : ((2 : ℝ)^N)^(18*sig) ≤
        (2 : ℝ)^(t+u)*(graphUncappedAngularScale N sig t)^2 := by
      simp only [graphUncappedAngularScale, dyadic_power_real,
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      norm_num at *
      nlinarith
    exact (mul_le_mul_of_nonneg_left hb hc.le).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hΛ (sq_nonneg (graphUncappedAngularScale N sig t)))
  · have hD : sourceSymbolScale N sig L ≤ (2 : ℝ)^u * ((2 : ℝ)^N)^(-9*sig) := by
      unfold sourceSymbolScale
      rw [mul_max_of_nonneg _ _ (by positivity)]
      apply max_le
      · simp only [mul_one, dyadic_power_real, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith
      · rw [← Real.rpow_natCast (2 : ℝ) L]
        simp only [dyadic_power_real, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith [mul_nonneg hsig hN]
    apply (div_le_iff₀ (mul_pos hΛp hδ)).mpr
    have he : (2 : ℝ)^u * ((2 : ℝ)^N)^(-9*sig) =
        (c⁻¹*((2 : ℝ)^N)^(-19*sig)) * (c*(2 : ℝ)^(t+u)*graphUncappedAngularScale N sig t) := by
      rw [mul_assoc c, hδeq]
      calc
        _ = (2 : ℝ)^u * (((2 : ℝ)^N)^(-19*sig) * ((2 : ℝ)^N)^(10*sig)) := by
          rw [← Real.rpow_add (by positivity)]
          congr 2
          ring
        _ = _ := by field_simp
    exact (hD.trans_eq he).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hΛ hδ.le) (by positivity))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
theorem dyadic_direction_within_graph_scale {sig c s : ℝ}
    (hsig : 0 < sig) (hc : 0 < c) (hs : 0 ≤ s) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a p : ℝ, ∀ P Q : DyadicSquare,
    0 < P.side → 0 < Q.side → P.side ≤ s*(2 : ℝ)^(-p) → Q.side ≤ s*(2 : ℝ)^(-p) →
    ∀ x ∈ P.carrier, ∀ y ∈ Q.carrier, c*(2 : ℝ)^(-a) ≤ dist x y →
    Q.center ≠ P.center →
    dist (sourceRadialUnit x y) (sourceRadialUnit P.center Q.center) ≤
      graphUncappedAngularScale N sig (p-a) := by
  obtain ⟨N₀,h₀⟩ := fixed_constant_absorbed (by positivity : 0 < 10*sig) (8*s/c)
  refine ⟨N₀,?_⟩
  intro N hN a p P Q hP hQ hp hq x hx y hy hsep hcenter
  have hdist : 0 < dist x y := (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)).trans_le hsep
  have hxy : y ≠ x := by intro he; simp [he] at hdist
  have h := dyadic_endpoint_direction_dist_le P Q hP hQ hx hy hxy hcenter
  have hnum : 4*(P.side+Q.side) ≤ 8*s*(2 : ℝ)^(-p) := by linarith
  have hb : 4*(P.side+Q.side)/dist x y ≤
      (8*s/c)*(2 : ℝ)^(-(p-a)) := by
    calc
      _ ≤ (8*s*(2 : ℝ)^(-p))/(c*(2 : ℝ)^(-a)) :=
        div_le_div₀ (by positivity) hnum (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)) hsep
      _ = _ := by
        rw [show -(p-a) = -p-(-a) by ring, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        ring
  exact (h.trans hb).trans (by
    unfold graphUncappedAngularScale
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right (h₀ N hN)
      (Real.rpow_nonneg (by norm_num) (-(p-a))))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
theorem dyadic_strong_separation_endpoints (P Q : DyadicSquare)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {s : ℝ}
    (hp : P.side ≤ s) (hq : Q.side ≤ s)
    (hl : 100*s ≤ dist P.center Q.center) (hu : dist P.center Q.center ≤ 2000*s)
    {x y : Plane} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    96*s ≤ dist x y ∧ dist x y ≤ 2004*s := by
  have hx' := P.dist_le hP.le hx (P.center_mem hP)
  have hy' := Q.dist_le hQ.le hy (Q.center_mem hQ)
  have ht₁ := dist_triangle P.center x Q.center
  have ht₂ := dist_triangle x y Q.center
  have ht₃ := dist_triangle x P.center y
  have ht₄ := dist_triangle P.center Q.center y
  rw [dist_comm P.center x] at ht₁
  rw [dist_comm Q.center y] at ht₄
  constructor <;> linarith
theorem source_strong_separation_frequency (P Q : DyadicSquare)
    (hP : 0 < P.side) (hQ : 0 < Q.side) (a v : ℝ)
    (hp : P.side ≤ (2:ℝ)^(-a)) (hq : Q.side ≤ (2:ℝ)^(-a))
    (hl : 100*(2:ℝ)^(-a) ≤ dist P.center Q.center)
    (hu : dist P.center Q.center ≤ 2000*(2:ℝ)^(-a))
    (Ψ : ℝ → ℝ) (hΨ : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {x y : Plane} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier)
    {r : ℝ} (hr : Ψ (r/(2:ℝ)^v) ≠ 0) :
    x ≠ y ∧ 0 < r ∧ 24*(2:ℝ)^(v-a) ≤ r*‖x-y‖ ∧
      r*‖x-y‖ ≤ 8016*(2:ℝ)^(v-a) := by
  have hA : 0 < (2:ℝ)^v := Real.rpow_pos_of_pos (by norm_num) _
  have hS : 0 < (2:ℝ)^(-a) := Real.rpow_pos_of_pos (by norm_num) _
  have hd := dyadic_strong_separation_endpoints P Q hP hQ hp hq hl hu hx hy
  have hdpos : 0 < dist x y := (by positivity : 0 < 96*(2:ℝ)^(-a)).trans_le hd.1
  have hrad := hΨ _ hr
  have hrlo : (2:ℝ)^v/4 < r := by
    have hh := (lt_div_iff₀ hA).mp hrad.1
    linarith
  have hrhi : r < 4*(2:ℝ)^v := (div_lt_iff₀ hA).mp hrad.2
  have hrpos : 0 < r := (by positivity : 0 < (2:ℝ)^v/4).trans hrlo
  have he : (2:ℝ)^(v-a) = (2:ℝ)^v*(2:ℝ)^(-a) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  refine ⟨dist_pos.mp hdpos, hrpos, ?_, ?_⟩
  · rw [← dist_eq_norm, he]
    have hh := mul_le_mul hrlo.le hd.1 (by positivity : 0 ≤ 96*(2:ℝ)^(-a)) hrpos.le
    nlinarith
  · rw [← dist_eq_norm, he]
    have hh := mul_le_mul hrhi.le hd.2 dist_nonneg (by positivity : 0 ≤ 4*(2:ℝ)^v)
    nlinarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
theorem measurable_spatialWeight (d : PositiveDistanceData) :
    Measurable d.spatialWeight := by
  unfold spatialWeight
  exact ((continuous_fst.dist continuous_snd).measurable.div_const _).pow_const _ |>.mul
    d.measurable_minimalMask
theorem spatialWeight_nonneg (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (z : Plane × Plane) : 0 ≤ d.spatialWeight z :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg dist_nonneg (by positivity)) _)
    (d.minimalMask_bounds hQ z).1
theorem stronglySeparated_of_unit (d : PositiveDistanceData) (hQ : d.Q.side = 1)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    (hl : 100*(2:ℝ)^(-(d.a:ℝ)) ≤ dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center)
    (hu : dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ≤ 2000*(2:ℝ)^(-(d.a:ℝ))) :
    d.StronglySeparated := by
  refine ⟨?_,?_,hl,hu⟩
  · simp only [DyadicSquare.descendant_side,hQ,hX,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast,one_div,le_refl]
  · simp only [DyadicSquare.descendant_side,hQ,hY,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast,one_div,le_refl]
theorem separated_distance_ratio (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) {z : Plane × Plane}
    (hx : z.1 ∈ (d.Q.descendant d.X).carrier)
    (hy : z.2 ∈ (d.Q.descendant d.Y).carrier) :
    96 ≤ dist z.1 z.2 / (2:ℝ)^(-(d.a:ℝ)) ∧
    dist z.1 z.2 / (2:ℝ)^(-(d.a:ℝ)) ≤ 2004 := by
  have h := dyadic_strong_separation_endpoints _ _
    (d.Q.descendant_side_pos hQ d.X) (d.Q.descendant_side_pos hQ d.Y)
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hx hy
  exact ⟨(le_div_iff₀ (by positivity)).mpr h.1,
    (div_le_iff₀ (by positivity)).mpr h.2⟩
theorem spatialWeight_le_one (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) {z : Plane × Plane}
    (hx : z.1 ∈ (d.Q.descendant d.X).carrier)
    (hy : z.2 ∈ (d.Q.descendant d.Y).carrier) : d.spatialWeight z ≤ 1 := by
  have hr := d.separated_distance_ratio hQ hs hx hy
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos (by linarith :
    1 ≤ dist z.1 z.2 / (2:ℝ)^(-(d.a:ℝ))) (by norm_num : -(1/2:ℝ) ≤ 0)
  exact (mul_le_of_le_one_left (d.minimalMask_bounds hQ z).1 hpow).trans
    (d.minimalMask_bounds hQ z).2
theorem spatialWeight_lower (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) {z : Plane × Plane}
    (hx : z.1 ∈ (d.Q.descendant d.X).carrier)
    (hy : z.2 ∈ (d.Q.descendant d.Y).carrier) (hm : d.minimalMask z = 1) :
    (2004:ℝ)^(-(1/2:ℝ)) ≤ d.spatialWeight z := by
  rw [spatialWeight,hm,mul_one]
  have hr := d.separated_distance_ratio hQ hs hx hy
  exact Real.rpow_le_rpow_of_nonpos (by linarith) hr.2 (by norm_num)
theorem ae_cellPair_mem (d : PositiveDistanceData) [SFinite d.ρ] :
    ∀ᵐ z ∂d.cellPair, z.1 ∈ (d.Q.descendant d.X).carrier ∧
      z.2 ∈ (d.Q.descendant d.Y).carrier := by
  exact (Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (d.Q.descendant d.X).measurable)).and
    (Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (d.Q.descendant d.Y).measurable))
theorem ae_spatialWeight_bounds (d : PositiveDistanceData) [SFinite d.ρ] (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) (hcarry : d.ρ d.Q.carrierᶜ = 0) :
    ∀ᵐ z ∂d.cellPair, (0 ≤ d.spatialWeight z ∧ d.spatialWeight z ≤ 1) ∧
      (z ∈ d.good → (2004:ℝ)^(-(1/2:ℝ)) ≤ d.spatialWeight z) := by
  filter_upwards [d.ae_cellPair_mem,d.ae_minimalMask_eq_one_on_good hQ hcarry] with z hz hm
  exact ⟨⟨d.spatialWeight_nonneg hQ z,d.spatialWeight_le_one hQ hs hz.1 hz.2⟩,
    fun hg => d.spatialWeight_lower hQ hs hz.1 hz.2 (hm hg)⟩
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
theorem weightedPair_le (d : PositiveDistanceData) [SFinite d.ρ] (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) :
    d.weightedPair ≤ ENNReal.ofReal (d.levelMass^(-2:ℤ)) • d.cellPair := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [d.ae_cellPair_mem] with z hz
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_of_le_one_right (by positivity) (d.spatialWeight_le_one hQ hs hz.1 hz.2)
theorem weightedPair_isFinite (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) : IsFiniteMeasure d.weightedPair := by
  constructor
  apply (Measure.le_iff.mp (d.weightedPair_le hQ hs) univ MeasurableSet.univ).trans_lt
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
theorem weightedDistance_isFinite (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) : IsFiniteMeasure d.weightedDistance := by
  let := d.weightedPair_isFinite hQ hs
  unfold weightedDistance
  infer_instance
theorem weightedPair_lower (d : PositiveDistanceData) [SFinite d.ρ] (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) (hcarry : d.ρ d.Q.carrierᶜ = 0) :
    ENNReal.ofReal (d.levelMass^(-2:ℤ) * (2004:ℝ)^(-(1/2:ℝ))) • d.pair ≤
      d.weightedPair := by
  rw [pair,← withDensity_const,← withDensity_indicator d.measurable_good]
  apply withDensity_mono
  filter_upwards [d.ae_spatialWeight_bounds hQ hs hcarry] with z hz
  by_cases hg : z ∈ d.good
  · rw [Set.indicator_of_mem hg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hz.2 hg) (by positivity))
  · rw [Set.indicator_of_notMem hg]
    exact zero_le
theorem weightedDistance_lower (d : PositiveDistanceData) [SFinite d.ρ] (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) (hcarry : d.ρ d.Q.carrierᶜ = 0) :
    ENNReal.ofReal (d.levelMass^(-2:ℤ) * (2004:ℝ)^(-(1/2:ℝ))) • d.distance ≤
      d.weightedDistance := by
  have h := Measure.map_mono (d.weightedPair_lower hQ hs hcarry)
    (continuous_fst.dist continuous_snd).measurable
  rw [Measure.map_smul] at h
  exact h
theorem integral_weightedDistance (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (F : ℝ → ℂ) (hF : AEStronglyMeasurable F d.weightedDistance) :
    (∫ s, F s ∂d.weightedDistance) =
      ∫ z, (d.levelMass^(-2:ℤ) * d.spatialWeight z) • F (dist z.1 z.2) ∂d.cellPair := by
  rw [weightedDistance,integral_map (by fun_prop) hF,weightedPair]
  have hw : Measurable (fun z : Plane × Plane =>
      ENNReal.ofReal (d.levelMass^(-2:ℤ) * d.spatialWeight z)) :=
    ((measurable_const : Measurable (fun _ : Plane × Plane => d.levelMass^(-2:ℤ))).mul
      d.measurable_spatialWeight).ennreal_ofReal
  calc
    _ = ∫ z, (ENNReal.ofReal (d.levelMass^(-2:ℤ) * d.spatialWeight z)).toReal •
        F (dist z.1 z.2) ∂d.cellPair :=
      integral_withDensity_eq_integral_toReal_smul hw
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (d.spatialWeight_nonneg hQ z))]
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
theorem weightedDistance_fourier (d : PositiveDistanceData) (hQ : 0 < d.Q.side) (r : ℝ) :
    charFun d.weightedDistance r =
      (d.levelMass^(-2:ℤ):ℝ) • ∫ z, (d.spatialWeight z : ℂ) *
        Complex.exp ((r*dist z.1 z.2:ℝ)*Complex.I) ∂d.cellPair := by
  rw [charFun_apply_real,d.integral_weightedDistance hQ _ (by fun_prop)]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem stationarySineChart_inverse {u : ℝ} (hu : u ∈ Icc (-2:ℝ) 2) :
    stationarySineChart (stationarySineInverse u) = u := by
  unfold stationarySineChart stationarySineInverse
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.sin_arcsin (by linarith [hu.1]) (by linarith [hu.2])]
  ring
 theorem stationarySineInverse_chart {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    stationarySineInverse (stationarySineChart θ) = θ := by
  unfold stationarySineChart stationarySineInverse
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.arcsin_sin (by linarith [hθ.1]) (by linarith [hθ.2])]
  ring
 theorem stationarySineChart_cos (θ : ℝ) :
    Real.cos θ = 1 - (stationarySineChart θ)^2/2 := by
  have h := Real.cos_two_mul (θ/2)
  have hs := Real.sin_sq_add_cos_sq (θ/2)
  have he : 2*(θ/2) = θ := by ring
  rw [he] at h
  unfold stationarySineChart
  nlinarith
 theorem stationarySineInverse_cos {u : ℝ} (hu : u ∈ Icc (-2:ℝ) 2) :
    Real.cos (stationarySineInverse u) = 1 - u^2/2 := by
  rw [stationarySineChart_cos,stationarySineChart_inverse hu]
 theorem stationarySineInverse_hasDerivAt {u : ℝ} (hu : u ∈ Ioo (-2:ℝ) 2) :
    HasDerivAt stationarySineInverse (stationarySineJacobian u) u := by
  have h := ((Real.hasDerivAt_arcsin (by linarith [hu.1] : u/2 ≠ -1)
    (by linarith [hu.2] : u/2 ≠ 1)).comp u ((hasDerivAt_id u).div_const 2)).const_mul 2
  have he : 1 - (u/2)^2 = 1 - u^2/4 := by ring
  have hc : 2 * (1 / Real.sqrt (1-(u/2)^2) * (1/2)) = stationarySineJacobian u := by
    rw [he]
    unfold stationarySineJacobian
    ring
  rw [hc] at h
  exact h
 theorem stationarySineInverse_contDiffAt {u : ℝ} (hu : u ∈ Ioo (-2:ℝ) 2) :
    ContDiffAt ℝ ∞ stationarySineInverse u := by
  have hi : ContDiffAt ℝ ∞ (fun x : ℝ => x/2) u := contDiffAt_id.div_const 2
  have hh : ContDiffAt ℝ ∞ Real.arcsin (u/2) :=
    Real.contDiffAt_arcsin (by linarith [hu.1]) (by linarith [hu.2])
  have ht : ContDiffAt ℝ ∞ (fun x : ℝ => Real.arcsin (x/2)) u :=
    ContDiffAt.comp (f := fun x : ℝ => x/2) (g := Real.arcsin) u hh hi
  exact contDiffAt_const.mul ht
 theorem stationarySineJacobian_continuousOn :
    ContinuousOn stationarySineJacobian (Ioo (-2:ℝ) 2) := by
  apply ContinuousOn.inv₀
  · exact (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_id.pow 2).div_const 4))).continuousOn
  · intro u hu
    apply ne_of_gt
    apply Real.sqrt_pos.2
    nlinarith [hu.1,hu.2,sq_nonneg (u-2),sq_nonneg (u+2)]
 theorem stationarySine_substitution {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ u in a..b, (stationarySineJacobian u : ℂ) * f (stationarySineInverse u)) =
      ∫ θ in stationarySineInverse a..stationarySineInverse b, f θ := by
  have hs : uIcc a b ⊆ Ioo (-2:ℝ) 2 := by
    rw [uIcc_of_le hab]
    intro u hu
    exact ⟨ha.trans_le hu.1,hu.2.trans_lt hb⟩
  simpa only [Complex.real_smul,Function.comp_apply] using
    intervalIntegral.integral_deriv_smul_comp
      (fun u hu => stationarySineInverse_hasDerivAt (hs hu))
      (stationarySineJacobian_continuousOn.mono hs) hf
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff Topology
 theorem stationaryCutoff_tsupport : tsupport (stationaryCutoff : ℝ → ℝ) = Icc (-1:ℝ) 1 := by
  rw [ContDiffBump.tsupport_eq,Real.closedBall_eq_Icc]
  norm_num [stationaryCutoff]
 theorem stationaryChartCutoff_tsupport :
    tsupport (stationaryChartCutoff : ℝ → ℝ) = Icc (-3/2:ℝ) (3/2) := by
  rw [ContDiffBump.tsupport_eq,Real.closedBall_eq_Icc]
  norm_num [stationaryChartCutoff]
 theorem stationaryChartCutoff_one {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    stationaryChartCutoff u = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  simpa [Real.closedBall_eq_Icc,stationaryChartCutoff] using hu
 theorem contDiff_localized_real {χ f : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hf : ∀ x ∈ tsupport χ, ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ (fun x => χ x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.mul (hf x hx)
  · have he : (fun y => χ y * f y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      simp only [image_eq_zero_of_notMem_tsupport hy,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he
 theorem stationarySineJacobian_contDiffAt {u : ℝ} (hu : u ∈ Ioo (-2:ℝ) 2) :
    ContDiffAt ℝ ∞ stationarySineJacobian u := by
  have hp : 0 < 1-u^2/4 := by nlinarith [hu.1,hu.2]
  have hf : ContDiffAt ℝ ∞ (fun u : ℝ => 1-u^2/4) u :=
    contDiffAt_const.sub ((contDiffAt_id.pow 2).div_const 4)
  exact (hf.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'
 theorem extendedStationaryInverse_contDiff : ContDiff ℝ ∞ extendedStationaryInverse := by
  apply contDiff_localized_real stationaryChartCutoff.contDiff
  intro u hu
  rw [stationaryChartCutoff_tsupport] at hu
  exact stationarySineInverse_contDiffAt ⟨by linarith [hu.1],by linarith [hu.2]⟩
 theorem stationaryWeight_contDiff : ContDiff ℝ ∞ stationaryWeight := by
  apply contDiff_localized_real stationaryCutoff.contDiff
  intro u hu
  rw [stationaryCutoff_tsupport] at hu
  exact stationarySineJacobian_contDiffAt ⟨by linarith [hu.1],by linarith [hu.2]⟩
 theorem extendedStationaryInverse_eq {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    extendedStationaryInverse u = stationarySineInverse u := by
  simp [extendedStationaryInverse,stationaryChartCutoff_one hu]
 theorem stationaryWeight_tsupport : tsupport stationaryWeight ⊆ Icc (-1:ℝ) 1 := by
  exact tsupport_mul_subset_left.trans stationaryCutoff_tsupport.subset
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff Topology
 theorem stationary_charts_sq (θ : ℝ) :
    stationarySineChart θ^2 + stationaryCosineChart θ^2 = 4 := by
  have h := Real.sin_sq_add_cos_sq (θ/2)
  unfold stationarySineChart stationaryCosineChart
  nlinarith
 theorem stationary_charts_product (θ : ℝ) :
    stationarySineChart θ * stationaryCosineChart θ = 2*Real.sin θ := by
  have h := Real.sin_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by ring] at h
  unfold stationarySineChart stationaryCosineChart
  nlinarith
 theorem stationaryCutoff_one_of_abs_le {u : ℝ} (hu : |u| ≤ 1/2) : stationaryCutoff u = 1 := by
  exact stationaryCutoff.one_of_mem_closedBall (by simpa [stationaryCutoff,Real.dist_eq] using hu)
 theorem stationaryCutoff_zero_of_abs_le {u : ℝ} (hu : 1 ≤ |u|) : stationaryCutoff u = 0 := by
  exact stationaryCutoff.zero_of_le_dist (by simpa [stationaryCutoff,Real.dist_eq] using hu)
 theorem circleStationaryResidual_zero_sine {θ : ℝ} (hθ : |stationarySineChart θ| ≤ 1/2) :
    circleStationaryResidual θ = 0 := by
  have h := stationary_charts_sq θ
  have hv : 1 ≤ |stationaryCosineChart θ| := by
    nlinarith [sq_abs (stationarySineChart θ),sq_abs (stationaryCosineChart θ),
      abs_nonneg (stationarySineChart θ),abs_nonneg (stationaryCosineChart θ)]
  simp [circleStationaryResidual,stationaryCutoff_one_of_abs_le hθ,stationaryCutoff_zero_of_abs_le hv]
 theorem circleStationaryResidual_zero_cosine {θ : ℝ} (hθ : |stationaryCosineChart θ| ≤ 1/2) :
    circleStationaryResidual θ = 0 := by
  have h := stationary_charts_sq θ
  have hv : 1 ≤ |stationarySineChart θ| := by
    nlinarith [sq_abs (stationarySineChart θ),sq_abs (stationaryCosineChart θ),
      abs_nonneg (stationarySineChart θ),abs_nonneg (stationaryCosineChart θ)]
  simp [circleStationaryResidual,stationaryCutoff_one_of_abs_le hθ,stationaryCutoff_zero_of_abs_le hv]
 theorem circleStationaryResidual_support :
    tsupport circleStationaryResidual ⊆ {θ : ℝ | (1:ℝ)/8 ≤ |Real.sin θ|} := by
  apply closure_minimal
  · intro θ hθ
    have hu : 1/2 < |stationarySineChart θ| := lt_of_not_ge (fun hh => hθ (circleStationaryResidual_zero_sine hh))
    have hv : 1/2 < |stationaryCosineChart θ| := lt_of_not_ge (fun hh => hθ (circleStationaryResidual_zero_cosine hh))
    have he := congrArg abs (stationary_charts_product θ)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    dsimp
    nlinarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)]
  · exact isClosed_le continuous_const Real.continuous_sin.abs
 theorem circleStationaryResidual_contDiff : ContDiff ℝ ∞ circleStationaryResidual := by
  have hs : ContDiff ℝ ∞ stationarySineChart := by unfold stationarySineChart; fun_prop
  have hc : ContDiff ℝ ∞ stationaryCosineChart := by unfold stationaryCosineChart; fun_prop
  exact (contDiff_const.sub (stationaryCutoff.contDiff.comp hs)).sub (stationaryCutoff.contDiff.comp hc)
 theorem circleStationaryResidual_eventually_zero {θ : ℝ} (hθ : Real.cos (θ/2) = 0) :
    circleStationaryResidual =ᶠ[𝓝 θ] (fun _ => 0) := by
  have hc : Continuous stationaryCosineChart := by unfold stationaryCosineChart; fun_prop
  have he : stationaryCosineChart θ = 0 := by simp [stationaryCosineChart,hθ]
  have hn : ∀ᶠ x in 𝓝 θ, |stationaryCosineChart x| < 1/2 := by
    exact hc.abs.continuousAt.eventually (gt_mem_nhds (by simp [he]))
  filter_upwards [hn] with x hx
  exact circleStationaryResidual_zero_cosine hx.le
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
 theorem compositionDerivativeCost_nonneg (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ compositionDerivativeCost g n x := by
  unfold compositionDerivativeCost
  positivity
 theorem compositionDerivativeCost_continuous {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (n : ℕ) : Continuous (compositionDerivativeCost g n) := by
  apply continuous_finsetSum
  intro c _
  apply continuous_finsetProd
  intro j _
  exact (hg.continuous_iteratedDeriv _ (by exact_mod_cast (le_top : (c.partSize j:ℕ∞) ≤ ⊤))).norm
 theorem composition_derivative_scale {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (n : ℕ) (x : ℝ)
    (hb : ∀ k ≤ n, ‖iteratedDeriv k f (g x)‖ ≤ C*D^k) :
    ‖iteratedDeriv n (f ∘ g) x‖ ≤ compositionDerivativeCost g n x * (C*D^n) := by
  rw [iteratedDeriv_scomp_eq_sum_orderedFinpartition hf.contDiffAt hg.contDiffAt
    (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))]
  rw [compositionDerivativeCost,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  rw [norm_smul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  exact (hb c.length c.length_le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD c.length_le) hC)
 theorem weightedCompositionCost_continuous {w : ℝ → ℂ} {g : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    Continuous (weightedCompositionCost w g n) := by
  apply continuous_finsetSum
  intro k _
  exact (continuous_const.mul (hw.continuous_iteratedDeriv k
    (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤))).norm).mul
      (compositionDerivativeCost_continuous hg (n-k))
 theorem weighted_composition_derivative_scale {w f : ℝ → ℂ} {g : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (n : ℕ) (x : ℝ)
    (hb : ∀ k ≤ n, ‖iteratedDeriv k f (g x)‖ ≤ C*D^k) :
    ‖iteratedDeriv n (fun x => w x * f (g x)) x‖ ≤
      weightedCompositionCost w g n x * (C*D^n) := by
  have hwn : ContDiffAt ℝ n w x := (hw.of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).contDiffAt
  have hfn : ContDiffAt ℝ n (f ∘ g) x :=
    ((hf.comp hg).of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).contDiffAt
  change ‖iteratedDeriv n (fun y => w y * (f ∘ g) y) x‖ ≤ _
  rw [iteratedDeriv_fun_mul hwn hfn,weightedCompositionCost,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  simp only [norm_mul,Complex.norm_natCast]
  have hc := composition_derivative_scale hf hg hC hD (n-k) x
    (fun l hl => hb l (hl.trans (Nat.sub_le _ _)))
  have hp : C*D^(n-k) ≤ C*D^n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (Nat.sub_le _ _)) hC
  calc
    _ ≤ (n.choose k:ℝ) * ‖iteratedDeriv k w x‖ *
        (compositionDerivativeCost g (n-k) x * (C*D^n)) := by
      gcongr
      exact hc.trans (mul_le_mul_of_nonneg_left hp (compositionDerivativeCost_nonneg _ _ _))
    _ = _ := by ring
 theorem compact_weighted_composition_scale {w : ℝ → ℂ} {g : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hg : ContDiff ℝ ∞ g)
    {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f →
      ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ k ≤ n, ∀ y, ‖iteratedDeriv k f y‖ ≤ C*D^k) →
      ∀ x ∈ K, ‖iteratedDeriv n (fun y => w y * f (g y)) x‖ ≤ A*C*D^n := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (weightedCompositionCost_continuous hw hg n).continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro f hf C D hC hD hb x hx
  have hA : weightedCompositionCost w g n x ≤ max 0 B :=
    (le_abs_self _).trans ((hB x hx).trans (le_max_right _ _))
  calc
    _ ≤ weightedCompositionCost w g n x * (C*D^n) :=
      weighted_composition_derivative_scale hw hf hg hC hD n x (fun k hk => hb k hk _)
    _ ≤ max 0 B * (C*D^n) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff SchwartzMap
 theorem stationaryAmplitude_eq {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) (f : ℝ → ℂ) :
    stationaryAmplitude f u =
      (stationarySineJacobian u : ℂ) * (stationaryCutoff u : ℂ) * f (stationarySineInverse u) := by
  simp only [stationaryAmplitude,stationaryWeight,Complex.ofReal_mul,extendedStationaryInverse_eq hu]
  ring
 theorem stationaryAmplitude_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (stationaryAmplitude f) := by
  exact (Complex.ofRealCLM.contDiff.comp stationaryWeight_contDiff).mul
    (hf.comp extendedStationaryInverse_contDiff)
 theorem stationaryAmplitude_tsupport (f : ℝ → ℂ) :
    tsupport (stationaryAmplitude f) ⊆ Icc (-1:ℝ) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hn
  have hw : stationaryWeight x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hn (stationaryWeight_tsupport h))
  exact hx (by simp [stationaryAmplitude,hw])
 theorem stationaryAmplitude_uniform_derivatives (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
      ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ k ≤ n, ∀ y, ‖iteratedDeriv k f y‖ ≤ C*D^k) →
      ∀ x, ‖iteratedDeriv n (stationaryAmplitude f) x‖ ≤ A*C*D^n := by
  obtain ⟨A,hA,hbound⟩ := compact_weighted_composition_scale
    (Complex.ofRealCLM.contDiff.comp stationaryWeight_contDiff)
    extendedStationaryInverse_contDiff (K := Icc (-1:ℝ) 1) isCompact_Icc n
  refine ⟨A,hA,?_⟩
  intro f hf C D hC hD hb x
  by_cases hx : x ∈ Icc (-1:ℝ) 1
  · exact hbound f hf C D hC hD hb x hx
  · have he : iteratedDeriv n (stationaryAmplitude f) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hx
        (stationaryAmplitude_tsupport f (complex_iteratedDeriv_tsupport _ n hh)))
    rw [he,norm_zero]
    positivity
 theorem stationaryAmplitude_schwartz {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ∃ φ : 𝓢(ℝ,ℂ), (φ : ℝ → ℂ) = stationaryAmplitude f :=
  compact_smooth_to_schwartz (stationaryAmplitude_tsupport f) (stationaryAmplitude_contDiff hf)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem stationaryAmplitude_support (f : ℝ → ℂ) :
    Function.support (stationaryAmplitude f) ⊆ Ioo (-1:ℝ) 1 := by
  intro u hu
  have hw : stationaryCutoff u ≠ 0 := by
    intro h
    exact hu (by simp [stationaryAmplitude,stationaryWeight,h])
  have hh : u ∈ Metric.ball (0:ℝ) 1 := by
    change u ∈ Function.support (stationaryCutoff : ℝ → ℝ) at hw
    rw [ContDiffBump.support_eq] at hw
    exact hw
  simpa [Real.ball_eq_Ioo] using hh
 theorem localizedCircleIntegral_quadratic (Λ : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    localizedCircleIntegral Λ f = Complex.exp (Complex.I*(Λ:ℂ)) *
      ∫ u : ℝ, Complex.exp (-(((Λ/2:ℝ):ℂ)*Complex.I)*(u:ℂ)^2) * stationaryAmplitude f u := by
  let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I*(Λ:ℂ)*(Real.cos θ:ℂ)) *
    (stationaryCutoff (stationarySineChart θ) : ℂ) * f θ
  have hchart : Continuous stationarySineChart := by
    unfold stationarySineChart
    fun_prop
  have hF : Continuous F := by
    apply Continuous.mul _ hf
    apply Continuous.mul
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos))
    · exact Complex.continuous_ofReal.comp (stationaryCutoff.continuous.comp hchart)
  change (∫ θ in stationarySineInverse (-1)..stationarySineInverse 1, F θ) = _
  rw [← stationarySine_substitution (by norm_num : (-2:ℝ) < -1) (by norm_num) (by norm_num) F hF]
  have he : (∫ u in (-1:ℝ)..1, (stationarySineJacobian u : ℂ)*F (stationarySineInverse u)) =
      ∫ u in (-1:ℝ)..1, Complex.exp (Complex.I*(Λ:ℂ)) *
        (Complex.exp (-(((Λ/2:ℝ):ℂ)*Complex.I)*(u:ℂ)^2)*stationaryAmplitude f u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Icc (-1:ℝ) 1 := by simpa using hu
    have hu2 : u ∈ Icc (-2:ℝ) 2 := ⟨by linarith [hu'.1],by linarith [hu'.2]⟩
    dsimp [F]
    rw [stationarySineInverse_cos hu2,stationarySineChart_inverse hu2,
      stationaryAmplitude_eq hu']
    have hp : Complex.I*(Λ:ℂ)*((1-u^2/2:ℝ):ℂ) =
        Complex.I*(Λ:ℂ) + -(((Λ/2:ℝ):ℂ)*Complex.I)*(u:ℂ)^2 := by
      push_cast
      ring
    rw [hp,Complex.exp_add]
    ring
  rw [he,intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro u hu
  have hs : u ∈ Ioo (-1:ℝ) 1 := stationaryAmplitude_support f (by
    intro h
    exact hu (by simp [h]))
  exact ⟨hs.1,hs.2.le⟩
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped SchwartzMap ContDiff
 theorem compact_quadratic_stationary_expansion {b a z C D : ℝ} (hb : 0 < b)
    (haz : a ≤ z) (φ : 𝓢(ℝ,ℂ)) (hs : tsupport (φ : ℝ → ℂ) ⊆ Icc a z) (n : ℕ)
    (h₀ : ∀ x, ‖iteratedDeriv (2*(n+1)) (φ : ℝ → ℂ) x‖ ≤ C*D^(2*(n+1)))
    (h₂ : ∀ x, ‖iteratedDeriv (2*(n+1)+2) (φ : ℝ → ℂ) x‖ ≤ C*D^(2*(n+1)+2)) :
    ‖(∫ x : ℝ, Complex.exp (-((b:ℂ)*Complex.I)*(x:ℂ)^2)*φ x) -
      fresnelCoefficient b * quadraticExpansion φ n b‖ ≤
    ((Real.pi/b)^(1/2:ℝ) * ((Real.pi^2/b)^(n+1)/(n.factorial:ℝ))) *
      ((C*(z-a)*D^(2*(n+1))/(2*Real.pi)^(2*(n+1)) +
        C*(z-a)*D^(2*(n+1)+2)/(2*Real.pi)^(2*(n+1)+2)) *
        ∫ ξ : ℝ, (1+ξ^2)⁻¹) := by
  apply (quadratic_stationary_expansion_L1 hb φ n).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun _ => by positivity))
  exact add_le_add (compact_fourierDerivativeL1_bound φ haz hs _ h₀)
    (compact_fourierDerivativeL1_bound φ haz hs _ h₂)
 theorem compact_quadratic_derivative_scale {a z C D : ℝ} (haz : a ≤ z)
    (hC : 0 ≤ C) (hD : 1 ≤ D) (n : ℕ) :
    C*(z-a)*D^(2*(n+1))/(2*Real.pi)^(2*(n+1)) +
      C*(z-a)*D^(2*(n+1)+2)/(2*Real.pi)^(2*(n+1)+2) ≤
    (C*(z-a)*((2*Real.pi)^(2*(n+1)))⁻¹ +
      C*(z-a)*((2*Real.pi)^(2*(n+1)+2))⁻¹) * D^(2*(n+1)+2) := by
  have hp : D^(2*(n+1)) ≤ D^(2*(n+1)+2) := pow_le_pow_right₀ hD (by omega)
  calc
    _ ≤ C*(z-a)*D^(2*(n+1)+2)/(2*Real.pi)^(2*(n+1)) +
      C*(z-a)*D^(2*(n+1)+2)/(2*Real.pi)^(2*(n+1)+2) := by
      exact add_le_add
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (mul_nonneg hC (sub_nonneg.mpr haz)))
          (show 0 ≤ (2 * Real.pi) ^ (2 * (n + 1)) by positivity)) le_rfl
    _ = _ := by ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff SchwartzMap
 theorem localized_stationary_expansion {Λ C D : ℝ} (hΛ : 0 < Λ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (h₀ : ∀ x, ‖iteratedDeriv (2*(n+1)) (stationaryAmplitude f) x‖ ≤ C*D^(2*(n+1)))
    (h₂ : ∀ x, ‖iteratedDeriv (2*(n+1)+2) (stationaryAmplitude f) x‖ ≤ C*D^(2*(n+1)+2)) :
    ‖localizedCircleIntegral Λ f - Complex.exp (Complex.I*(Λ:ℂ)) *
      (fresnelCoefficient (Λ/2) * stationaryDerivativeExpansion f n Λ)‖ ≤
    ((Real.pi/(Λ/2))^(1/2:ℝ) * ((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ))) *
      ((C*2*D^(2*(n+1))/(2*Real.pi)^(2*(n+1)) +
        C*2*D^(2*(n+1)+2)/(2*Real.pi)^(2*(n+1)+2)) *
        ∫ ξ : ℝ, (1+ξ^2)⁻¹) := by
  obtain ⟨φ,hφ⟩ := stationaryAmplitude_schwartz hf
  have hs : tsupport (φ : ℝ → ℂ) ⊆ Icc (-1:ℝ) 1 := by
    rw [hφ]
    exact stationaryAmplitude_tsupport f
  have h₀' : ∀ x, ‖iteratedDeriv (2*(n+1)) (φ : ℝ → ℂ) x‖ ≤ C*D^(2*(n+1)) := by simpa [hφ] using h₀
  have h₂' : ∀ x, ‖iteratedDeriv (2*(n+1)+2) (φ : ℝ → ℂ) x‖ ≤ C*D^(2*(n+1)+2) := by simpa [hφ] using h₂
  have hh := compact_quadratic_stationary_expansion (half_pos hΛ) (by norm_num : (-1:ℝ) ≤ 1)
    φ hs n h₀' h₂'
  have he : quadraticExpansion φ n (Λ/2) = stationaryDerivativeExpansion f n Λ := by
    unfold quadraticExpansion stationaryDerivativeExpansion
    rw [hφ]
  have hn : ‖Complex.exp (Complex.I*(Λ:ℂ))‖ = 1 := by simp [Complex.norm_exp]
  rw [localizedCircleIntegral_quadratic Λ hf.continuous,← mul_sub,norm_mul,hn,one_mul]
  have hφ' : ∀ x, φ x = stationaryAmplitude f x := congrFun hφ
  simpa only [hφ',he,show (1:ℝ)- -1 = 2 by norm_num] using hh
 theorem localized_stationary_uniform_remainder (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    ∀ {Λ C D : ℝ}, 0 < Λ → 0 ≤ C → 1 ≤ D →
    (∀ k ≤ 2*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖localizedCircleIntegral Λ f - Complex.exp (Complex.I*(Λ:ℂ)) *
      (fresnelCoefficient (Λ/2) * stationaryDerivativeExpansion f n Λ)‖ ≤
    ((Real.pi/(Λ/2))^(1/2:ℝ) * ((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ))) *
      (A*C*D^(2*(n+1)+2)) := by
  obtain ⟨A₀,hA₀,h₀⟩ := stationaryAmplitude_uniform_derivatives (2*(n+1))
  obtain ⟨A₂,hA₂,h₂⟩ := stationaryAmplitude_uniform_derivatives (2*(n+1)+2)
  let B := max A₀ A₂
  let V : ℝ := ∫ ξ : ℝ, (1+ξ^2)⁻¹
  let A : ℝ := (B*2*((2*Real.pi)^(2*(n+1)))⁻¹ + B*2*((2*Real.pi)^(2*(n+1)+2))⁻¹)*V
  have hB : 0 ≤ B := hA₀.trans (le_max_left _ _)
  have hV : 0 ≤ V := integral_nonneg (fun _ => by positivity)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  intro f hf Λ C D hΛ hC hD hb
  have hD_nonneg : 0 ≤ D := zero_le_one.trans hD
  have hb₀ (x : ℝ) : ‖iteratedDeriv (2*(n+1)) (stationaryAmplitude f) x‖ ≤ (B*C)*D^(2*(n+1)) :=
    (h₀ f hf C D hC hD (fun k hk => hb k (by omega)) x).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left A₀ A₂) hC) (pow_nonneg hD_nonneg _))
  have hb₂ (x : ℝ) : ‖iteratedDeriv (2*(n+1)+2) (stationaryAmplitude f) x‖ ≤ (B*C)*D^(2*(n+1)+2) :=
    (h₂ f hf C D hC hD hb x).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right A₀ A₂) hC) (pow_nonneg hD_nonneg _))
  apply (localized_stationary_expansion hΛ hf n hb₀ hb₂).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := compact_quadratic_derivative_scale (by norm_num : (-1:ℝ) ≤ 1)
    (mul_nonneg hB hC) hD n
  have he : ((B*C)*2*D^(2*(n+1))/(2*Real.pi)^(2*(n+1)) +
      (B*C)*2*D^(2*(n+1)+2)/(2*Real.pi)^(2*(n+1)+2)) ≤
      ((B*C)*2*((2*Real.pi)^(2*(n+1)))⁻¹ +
      (B*C)*2*((2*Real.pi)^(2*(n+1)+2))⁻¹)*D^(2*(n+1)+2) := by
    simpa only [show (1:ℝ)- -1 = 2 by norm_num] using hh
  calc
    _ ≤ (((B*C)*2*((2*Real.pi)^(2*(n+1)))⁻¹ +
        (B*C)*2*((2*Real.pi)^(2*(n+1)+2))⁻¹)*D^(2*(n+1)+2))*V :=
      mul_le_mul_of_nonneg_right he hV
    _ = _ := by dsimp [A]; ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff ComplexConjugate
 theorem complex_iteratedDeriv_conj {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (fun x => conj (f x)) = fun x => conj (iteratedDeriv n f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    have hd := (hf.differentiable_iteratedDeriv n
      (by exact_mod_cast (ENat.natCast_lt_top n))).differentiableAt (x := x)
    have hh := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt
    change HasDerivAt (fun y => conj (iteratedDeriv n f y))
      (conj (deriv (iteratedDeriv n f) x)) x at hh
    simpa only [iteratedDeriv_succ] using hh.deriv
 theorem localizedCircleIntegral_neg (Λ : ℝ) (f : ℝ → ℂ) :
    localizedCircleIntegral (-Λ) f = conj (localizedCircleIntegral Λ (fun x => conj (f x))) := by
  unfold localizedCircleIntegral intervalIntegral
  rw [map_sub,← integral_conj,← integral_conj]
  congr 1 <;> apply integral_congr_ae <;> filter_upwards with θ
  all_goals
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj,← Complex.exp_conj,
      Complex.conj_I,Complex.ofReal_neg]
    congr 2
    ring_nf
 theorem localized_stationary_opposite_remainder (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    ∀ {Λ C D : ℝ}, 0 < Λ → 0 ≤ C → 1 ≤ D →
    (∀ k ≤ 2*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖localizedCircleIntegral (-Λ) f -
      conj (Complex.exp (Complex.I*(Λ:ℂ)) * (fresnelCoefficient (Λ/2) *
        stationaryDerivativeExpansion (fun x => conj (f x)) n Λ))‖ ≤
    ((Real.pi/(Λ/2))^(1/2:ℝ) * ((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ))) *
      (A*C*D^(2*(n+1)+2)) := by
  obtain ⟨A,hA,hh⟩ := localized_stationary_uniform_remainder n
  refine ⟨A,hA,?_⟩
  intro f hf Λ C D hΛ hC hD hb
  have hf' : ContDiff ℝ ∞ (fun x => conj (f x)) := Complex.conjCLE.contDiff.comp hf
  have hb' : ∀ k ≤ 2*(n+1)+2, ∀ x,
      ‖iteratedDeriv k (fun x => conj (f x)) x‖ ≤ C*D^k := by
    intro k hk x
    rw [complex_iteratedDeriv_conj hf]
    simpa only [Complex.norm_conj] using hb k hk x
  rw [localizedCircleIntegral_neg,← map_sub,Complex.norm_conj]
  exact hh hf' hΛ hC hD hb'
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem cosineOscillator_hasDerivAt (Λ x : ℝ) :
    HasDerivAt (cosineOscillator Λ)
      (-Complex.I*(Λ:ℂ)*(Real.sin x:ℂ)*cosineOscillator Λ x) x := by
  have h := (((Real.hasDerivAt_cos x).ofReal_comp).const_mul (Complex.I*(Λ:ℂ))).cexp
  have he : Complex.exp (Complex.I*(Λ:ℂ)*(Real.cos x:ℂ)) *
      (Complex.I*(Λ:ℂ)*(-Real.sin x:ℝ)) =
        -Complex.I*(Λ:ℂ)*(Real.sin x:ℂ)*cosineOscillator Λ x := by
    simp only [cosineOscillator,Complex.ofReal_neg]
    ring
  rw [he] at h
  exact h
 theorem cosineOscillator_continuous (Λ : ℝ) : Continuous (cosineOscillator Λ) :=
  continuous_iff_continuousAt.mpr (fun x => (cosineOscillator_hasDerivAt Λ x).continuousAt)
 theorem cosineOscillator_norm (Λ x : ℝ) : ‖cosineOscillator Λ x‖ = 1 := by
  simp [cosineOscillator,Complex.norm_exp]
 theorem angular_integration_by_parts {q f : ℝ → ℂ}
    (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hqs : ∀ x ∈ tsupport f, (Real.sin x:ℂ)*q x = 1) (Λ : ℝ) :
    (∫ x : ℝ, cosineOscillator Λ x * angularTransport q f x) =
      (Complex.I*(Λ:ℂ)) * ∫ x : ℝ, cosineOscillator Λ x * f x := by
  let v : ℝ → ℂ := fun x => q x * f x
  have hv : ContDiff ℝ ∞ v := hq.mul hf
  have hvc : HasCompactSupport v := hc.mul_left
  have hE := cosineOscillator_continuous Λ
  have hv' : Continuous (angularTransport q f) := hv.continuous_deriv (by simp)
  have hi₁ : Integrable (fun x => cosineOscillator Λ x * angularTransport q f x) :=
    (hE.mul hv').integrable_of_hasCompactSupport hvc.deriv.mul_left
  have hE' : Continuous (fun x => -Complex.I*(Λ:ℂ)*(Real.sin x:ℂ)*cosineOscillator Λ x) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).mul hE
  have hi₂ : Integrable (fun x => (-Complex.I*(Λ:ℂ)*(Real.sin x:ℂ)*cosineOscillator Λ x)*v x) :=
    (hE'.mul hv.continuous).integrable_of_hasCompactSupport hvc.mul_left
  have hi₃ : Integrable (fun x => cosineOscillator Λ x * v x) :=
    (hE.mul hv.continuous).integrable_of_hasCompactSupport hvc.mul_left
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := cosineOscillator Λ) (v := v) (v' := angularTransport q f)
    (fun x _ => cosineOscillator_hasDerivAt Λ x)
    (fun x _ => (hv.differentiable (by simp)).differentiableAt.hasDerivAt) hi₁ hi₂ hi₃
  change (∫ x : ℝ, cosineOscillator Λ x * angularTransport q f x) = _ at hh
  rw [hh]
  have he : (fun x => (-Complex.I*(Λ:ℂ)*(Real.sin x:ℂ)*cosineOscillator Λ x)*v x) =
      fun x => -(Complex.I*(Λ:ℂ)) * (cosineOscillator Λ x * f x) := by
    funext x
    by_cases hx : x ∈ tsupport f
    · dsimp [v]
      calc
        _ = -(Complex.I*(Λ:ℂ)) * cosineOscillator Λ x * ((Real.sin x:ℂ)*q x) * f x := by ring
        _ = _ := by rw [hqs x hx]; ring
    · simp [v,image_eq_zero_of_notMem_tsupport hx]
  rw [he,integral_const_mul]
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem stationarySineInverse_mem (u : ℝ) :
    stationarySineInverse u ∈ Icc (-Real.pi) Real.pi := by
  unfold stationarySineInverse
  constructor
  · linarith [Real.neg_pi_div_two_le_arcsin (u/2)]
  · linarith [Real.arcsin_le_pi_div_two (u/2)]
 theorem stationarySineInverse_mono : Monotone stationarySineInverse := by
  intro a b hab
  unfold stationarySineInverse
  have h := Real.arcsin_le_arcsin (show a/2 ≤ b/2 by linarith)
  linarith
 theorem stationaryCutoff_angle_support {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi)
    (hc : stationaryCutoff (stationarySineChart θ) ≠ 0) :
    θ ∈ Ioo (stationarySineInverse (-1)) (stationarySineInverse 1) := by
  have hh : stationarySineChart θ ∈ Function.support (stationaryCutoff : ℝ → ℝ) := hc
  rw [ContDiffBump.support_eq] at hh
  have hu : |stationarySineChart θ| < 1 := by simpa [stationaryCutoff,Real.dist_eq] using hh
  have ha := Real.arcsin_lt_arcsin (by norm_num : (-1:ℝ) ≤ -1/2)
    (show (-1:ℝ)/2 < stationarySineChart θ/2 by linarith [(abs_lt.mp hu).1])
    (show stationarySineChart θ/2 ≤ 1 by linarith [(abs_lt.mp hu).2])
  have hb := Real.arcsin_lt_arcsin
    (show (-1:ℝ) ≤ stationarySineChart θ/2 by linarith [(abs_lt.mp hu).1])
    (show stationarySineChart θ/2 < (1:ℝ)/2 by linarith [(abs_lt.mp hu).2]) (by norm_num)
  have he := stationarySineInverse_chart hθ
  unfold stationarySineInverse at he ⊢
  constructor <;> linarith
 theorem circlePositivePiece_localized (Λ : ℝ) (f : ℝ → ℂ) :
    circlePositivePiece Λ f = localizedCircleIntegral Λ f := by
  let F : ℝ → ℂ := fun θ => cosineOscillator Λ θ *
    (stationaryCutoff (stationarySineChart θ):ℂ)*f θ
  let P : ℝ → ℂ := (Ioc (-Real.pi) Real.pi).indicator F
  have hP : Function.support P ⊆ Ioc (stationarySineInverse (-1)) (stationarySineInverse 1) := by
    intro θ hθ
    have ht : θ ∈ Ioc (-Real.pi) Real.pi := by
      by_contra hh
      exact hθ (indicator_of_notMem hh F)
    have hc : stationaryCutoff (stationarySineChart θ) ≠ 0 := by
      intro hh
      exact hθ (by simp [P,F,ht,hh])
    have h := stationaryCutoff_angle_support ⟨ht.1.le,ht.2⟩ hc
    exact ⟨h.1,h.2.le⟩
  have he : (∫ θ : ℝ, P θ) = circlePositivePiece Λ f := by
    rw [integral_indicator measurableSet_Ioc]
    exact (intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)).symm
  rw [← he,← intervalIntegral.integral_eq_integral_of_support_subset hP]
  change (∫ θ in stationarySineInverse (-1)..stationarySineInverse 1, P θ) =
    ∫ θ in stationarySineInverse (-1)..stationarySineInverse 1, F θ
  apply intervalIntegral.integral_congr_ae
  filter_upwards with θ hθ
  have hθ' : θ ∈ Ioc (stationarySineInverse (-1)) (stationarySineInverse 1) := by
    simpa only [uIoc_of_le (stationarySineInverse_mono (by norm_num : (-1:ℝ) ≤ 1))] using hθ
  have ht : θ ∈ Ioc (-Real.pi) Real.pi :=
    ⟨(stationarySineInverse_mem (-1)).1.trans_lt hθ'.1,hθ'.2.trans (stationarySineInverse_mem 1).2⟩
  exact indicator_of_mem ht F
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff Topology
 theorem contDiff_interval_zero_extension {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ ∞ f)
    (ha : f =ᶠ[𝓝 a] (fun _ => 0)) (hb : f =ᶠ[𝓝 b] (fun _ => 0)) :
    ContDiff ℝ ∞ ((Ioo a b).indicator f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ioo a b
  · apply hf.contDiffAt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact indicator_of_mem hy f
  · have he : (Ioo a b).indicator f =ᶠ[𝓝 x] (fun _ => 0) := by
      by_cases hc : x ∈ Icc a b
      · have hab : x = a ∨ x = b := by
          simp only [mem_Ioo,not_and_or,not_lt] at hx
          rcases hx with hx | hx
          · exact Or.inl (le_antisymm hx hc.1)
          · exact Or.inr (le_antisymm hc.2 hx)
        have hh : f =ᶠ[𝓝 x] (fun _ => 0) := by rcases hab with rfl | rfl; exact ha; exact hb
        filter_upwards [hh] with y hy
        by_cases hy' : y ∈ Ioo a b <;> simp [hy',hy]
      · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hc] with y hy
        have hy' : y ∉ Ioo a b := fun hh => hy (Ioo_subset_Icc_self hh)
        exact indicator_of_notMem hy' f
    exact contDiffAt_const.congr_of_eventuallyEq he
 theorem compactCircleResidual_contDiff : ContDiff ℝ ∞ compactCircleResidual := by
  apply contDiff_interval_zero_extension circleStationaryResidual_contDiff
  · apply circleStationaryResidual_eventually_zero
    rw [neg_div,Real.cos_neg,Real.cos_pi_div_two]
  · exact circleStationaryResidual_eventually_zero Real.cos_pi_div_two
 theorem compactCircleResidual_tsupport :
    tsupport compactCircleResidual ⊆ Icc (-Real.pi) Real.pi := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hn
  have hx' : x ∉ Ioo (-Real.pi) Real.pi := fun hh => hn (Ioo_subset_Icc_self hh)
  exact hx (indicator_of_notMem hx' _)
 theorem compactCircleResidual_sine_support :
    tsupport compactCircleResidual ⊆ {θ : ℝ | (1:ℝ)/8 ≤ |Real.sin θ|} := by
  apply Subset.trans _ circleStationaryResidual_support
  apply closure_mono
  intro x hx hh
  have he : compactCircleResidual x = 0 := by
    unfold compactCircleResidual
    by_cases hx' : x ∈ Ioo (-Real.pi) Real.pi <;> simp [hx',hh]
  exact hx he
 theorem circleResidualAmplitude_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (circleResidualAmplitude f) :=
  (Complex.ofRealCLM.contDiff.comp compactCircleResidual_contDiff).mul hf
 theorem circleResidualAmplitude_support (f : ℝ → ℂ) :
    tsupport (circleResidualAmplitude f) ⊆ tsupport compactCircleResidual := by
  apply closure_mono
  intro x hx hh
  exact hx (by simp [circleResidualAmplitude,hh])
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
 theorem compact_multiplier_uniform_derivatives {w : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ w) {K : Set ℝ} (hK : IsCompact K) (hs : tsupport w ⊆ K) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
      ∀ {C D : ℝ}, 0 ≤ C → 1 ≤ D →
      (∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
      ∀ k ≤ n, ∀ x, ‖iteratedDeriv k (fun y => w y*f y) x‖ ≤ (A*C)*D^k := by
  choose A hA hbound using fun k => compact_weighted_composition_scale hw
    (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)) hK k
  let B : ℝ := ∑ k ∈ Finset.range (n+1), A k
  refine ⟨B,Finset.sum_nonneg (fun k _ => hA k),?_⟩
  intro f hf C D hC hD hb k hk x
  have hkB : A k ≤ B := Finset.single_le_sum (fun l _ => hA l)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  by_cases hx : x ∈ K
  · have hh := hbound k f hf C D hC hD (fun l hl => hb l (hl.trans hk)) x hx
    change ‖iteratedDeriv k (fun y => w y*f y) x‖ ≤ A k*C*D^k at hh
    apply hh.trans
    gcongr
  · have he : iteratedDeriv k (fun y => w y*f y) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hx (hs (tsupport_mul_subset_left
        (complex_iteratedDeriv_tsupport _ k hh))))
    rw [he,norm_zero]
    have hB : 0 ≤ B := Finset.sum_nonneg (fun k _ => hA k)
    positivity
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
 theorem angularTransportIterate_contDiff {q f : ℝ → ℂ}
    (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (angularTransportIterate q n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact (contDiff_infty_iff_deriv.mp (hq.mul ih)).2
 theorem angularTransportIterate_support (q f : ℝ → ℂ) (n : ℕ) :
    tsupport (angularTransportIterate q n f) ⊆ tsupport f := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact tsupport_deriv_subset.trans (tsupport_mul_subset_right.trans ih)
 theorem angularTransportCost_nonneg (q : ℝ → ℂ) (n m : ℕ) (x : ℝ) :
    0 ≤ angularTransportCost q n m x := by
  induction n generalizing m with
  | zero => exact zero_le_one
  | succ n ih =>
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (ih _)
 theorem angularTransportCost_continuous {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (n m : ℕ) :
    Continuous (angularTransportCost q n m) := by
  induction n generalizing m with
  | zero => exact continuous_const
  | succ n ih =>
    apply continuous_finsetSum
    intro k _
    exact (continuous_const.mul (hq.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr (show (k:ℕ∞) ≤ ⊤ from le_top))).norm).mul (ih _)
 theorem angularTransportIterate_derivative_bound {q f : ℝ → ℂ}
    (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) {C D : ℝ}
    (hC : 0 ≤ C) (hD : 1 ≤ D) (n m : ℕ) (x : ℝ)
    (hb : ∀ k ≤ n+m, ‖iteratedDeriv k f x‖ ≤ C*D^k) :
    ‖iteratedDeriv m (angularTransportIterate q n f) x‖ ≤
      angularTransportCost q n m x * (C*D^(n+m)) := by
  induction n generalizing m with
  | zero => simpa [angularTransportIterate,angularTransportCost] using hb m (by omega)
  | succ n ih =>
    have hqn : ContDiffAt ℝ (m+1:ℕ) q x :=
      (hq.of_le (WithTop.coe_le_coe.mpr (show ((m+1:ℕ):ℕ∞) ≤ ⊤ from le_top))).contDiffAt
    have hin : ContDiffAt ℝ (m+1:ℕ) (angularTransportIterate q n f) x :=
      ((angularTransportIterate_contDiff hq hf n).of_le (WithTop.coe_le_coe.mpr (show ((m+1:ℕ):ℕ∞) ≤ ⊤ from le_top))).contDiffAt
    change ‖iteratedDeriv m (deriv (fun y => q y * angularTransportIterate q n f y)) x‖ ≤ _
    rw [← iteratedDeriv_succ',iteratedDeriv_fun_mul hqn hin]
    change ‖_‖ ≤ (∑ k ∈ Finset.range (m+2), _) * _
    rw [Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    simp only [norm_mul,Complex.norm_natCast]
    have hl : n+(m+1-k) ≤ n+1+m := by omega
    have hh := ih (m+1-k) (fun j hj => hb j (hj.trans hl))
    have hp : C*D^(n+(m+1-k)) ≤ C*D^(n+1+m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hl) hC
    calc
      _ ≤ ((m+1).choose k:ℝ) * ‖iteratedDeriv k q x‖ *
          (angularTransportCost q n (m+1-k) x * (C*D^(n+1+m))) := by
        gcongr
        exact hh.trans (mul_le_mul_of_nonneg_left hp (angularTransportCost_nonneg _ _ _ _))
      _ = _ := by ring
 theorem angularTransportIterate_uniform_bound {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q)
    {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
      ∀ {C D : ℝ}, 0 ≤ C → 1 ≤ D →
      (∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
      ∀ x ∈ K, ‖angularTransportIterate q n f x‖ ≤ A*C*D^n := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (angularTransportCost_continuous hq n 0).continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro f hf C D hC hD hb x hx
  have hh := angularTransportIterate_derivative_bound hq hf hC hD n 0 x (by simpa using fun k hk => hb k hk x)
  simp only [iteratedDeriv_zero,Nat.add_zero] at hh
  have hA : angularTransportCost q n 0 x ≤ max 0 B :=
    (le_abs_self _).trans ((hB x hx).trans (le_max_right _ _))
  apply hh.trans
  calc
    _ ≤ max 0 B * (C*D^n) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff Topology
 theorem smoothInverseSine_contDiff (η : ℝ) (hη : 0 < η) :
    ContDiff ℝ ∞ (smoothInverseSine η hη) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : Real.sin x = 0
  · have hb : (sineZeroCutoff η hη : ℝ → ℝ) =ᶠ[𝓝 (Real.sin x)] (fun _ => 1) := by
      rw [hx]
      exact (sineZeroCutoff η hη).eventuallyEq_one
    have he : smoothInverseSine η hη =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hb.comp_tendsto Real.continuous_sin.continuousAt] with y hy
      simp only [Function.comp_apply] at hy
      simp [smoothInverseSine,hy]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hb : ContDiffAt ℝ ∞ (fun y => sineZeroCutoff η hη (Real.sin y)) x :=
      (sineZeroCutoff η hη).contDiffAt.comp x Real.contDiff_sin.contDiffAt
    exact (contDiffAt_const.sub hb).mul (Real.contDiff_sin.contDiffAt.inv hx)
 theorem smoothInverseSine_eq {η : ℝ} (hη : 0 < η) {θ : ℝ}
    (hθ : η ≤ |Real.sin θ|) : (Real.sin θ)*smoothInverseSine η hη θ = 1 := by
  have hb : sineZeroCutoff η hη (Real.sin θ) = 0 :=
    (sineZeroCutoff η hη).zero_of_le_dist (by simpa [sineZeroCutoff,Real.dist_eq] using hθ)
  have hs : Real.sin θ ≠ 0 := by intro he; simp [he] at hθ; linarith
  simp [smoothInverseSine,hb,hs]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff SchwartzMap
 theorem angularTransportIterate_integral {q f : ℝ → ℂ}
    (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hqs : ∀ x ∈ tsupport f, (Real.sin x:ℂ)*q x = 1) (Λ : ℝ) (n : ℕ) :
    (∫ x : ℝ, cosineOscillator Λ x * angularTransportIterate q n f x) =
      (Complex.I*(Λ:ℂ))^n * ∫ x : ℝ, cosineOscillator Λ x * f x := by
  induction n with
  | zero => simp [angularTransportIterate]
  | succ n ih =>
    have hi := angularTransportIterate_contDiff hq hf n
    have hc' : HasCompactSupport (angularTransportIterate q n f) :=
      hc.mono' (fun x hx => angularTransportIterate_support q f n (subset_closure hx))
    have hh := angular_integration_by_parts hq hi hc'
      (fun x hx => hqs x (angularTransportIterate_support q f n hx)) Λ
    change (∫ x : ℝ, cosineOscillator Λ x * angularTransport q (angularTransportIterate q n f) x) = _
    rw [hh,ih,pow_succ]
    ring
 theorem angular_nonstationary_uniform {η a b : ℝ} (hη : 0 < η) (hab : a ≤ b) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    tsupport f ⊆ Icc a b → (∀ x ∈ tsupport f, η ≤ |Real.sin x|) →
    ∀ {C D Λ : ℝ}, 0 ≤ C → 1 ≤ D → 0 < Λ →
    (∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖∫ x : ℝ, cosineOscillator Λ x * f x‖ ≤ A*C*D^n/Λ^n := by
  let q : ℝ → ℂ := fun x => (smoothInverseSine η hη x : ℂ)
  have hq : ContDiff ℝ ∞ q := Complex.ofRealCLM.contDiff.comp (smoothInverseSine_contDiff η hη)
  obtain ⟨A,hA,hbound⟩ := angularTransportIterate_uniform_bound hq (K := Icc a b) isCompact_Icc n
  refine ⟨A*(b-a),mul_nonneg hA (sub_nonneg.mpr hab),?_⟩
  intro f hf hs haway C D Λ hC hD hΛ hb
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hqs : ∀ x ∈ tsupport f, (Real.sin x:ℂ)*q x = 1 := by
    intro x hx
    change (Real.sin x:ℂ)*(smoothInverseSine η hη x:ℂ) = 1
    exact_mod_cast smoothInverseSine_eq hη (haway x hx)
  have hit := angularTransportIterate_contDiff hq hf n
  have hist : tsupport (angularTransportIterate q n f) ⊆ Icc a b :=
    (angularTransportIterate_support q f n).trans hs
  have hib : ∀ x, ‖angularTransportIterate q n f x‖ ≤ A*C*D^n := by
    intro x
    by_cases hx : x ∈ Icc a b
    · exact hbound hf hC hD hb x hx
    · rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hist hh)),norm_zero]
      positivity
  obtain ⟨φ,hφ⟩ := compact_smooth_to_schwartz hist hit
  have hsφ : tsupport (φ : ℝ → ℂ) ⊆ Icc a b := by simpa [hφ] using hist
  have hbφ : ∀ x, ‖iteratedDeriv 0 (φ : ℝ → ℂ) x‖ ≤ A*C*D^n := by simpa [hφ] using hib
  have hL := compact_derivative_integral_bound φ hab hsφ 0 hbφ
  simp only [iteratedDeriv_zero] at hL
  have hφ' : ∀ x, φ x = angularTransportIterate q n f x := congrFun hφ
  simp only [hφ'] at hL
  have hi : ‖∫ x : ℝ, cosineOscillator Λ x * angularTransportIterate q n f x‖ ≤
      (A*C*D^n)*(b-a) := by
    apply (norm_integral_le_integral_norm _).trans
    simpa only [norm_mul,cosineOscillator_norm,one_mul] using hL
  rw [angularTransportIterate_integral hq hf hc hqs Λ n,norm_mul,norm_pow,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΛ] at hi
  apply (le_div_iff₀ (pow_pos hΛ n)).mpr
  calc
    _ = Λ^n * ‖∫ x : ℝ, cosineOscillator Λ x * f x‖ := by ring
    _ ≤ (A*C*D^n)*(b-a) := hi
    _ = _ := by ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem circle_residual_uniform_decay (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    ∀ {C D Λ : ℝ}, 0 ≤ C → 1 ≤ D → 0 < Λ →
    (∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖∫ x : ℝ, cosineOscillator Λ x * circleResidualAmplitude f x‖ ≤ A*C*D^n/Λ^n := by
  let w : ℝ → ℂ := fun x => (compactCircleResidual x : ℂ)
  have hw : ContDiff ℝ ∞ w := Complex.ofRealCLM.contDiff.comp compactCircleResidual_contDiff
  have hws : tsupport w ⊆ Icc (-Real.pi) Real.pi := by
    apply Subset.trans _ compactCircleResidual_tsupport
    apply closure_mono
    intro x hx hh
    exact hx (by simp [w,hh])
  obtain ⟨B,hB,hprod⟩ := compact_multiplier_uniform_derivatives hw isCompact_Icc hws n
  obtain ⟨A,hA,hbound⟩ := angular_nonstationary_uniform (by norm_num : (0:ℝ)<1/8)
    (neg_le_self Real.pi_pos.le) n
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro f hf C D Λ hC hD hΛ hb
  have hs : tsupport (circleResidualAmplitude f) ⊆ Icc (-Real.pi) Real.pi :=
    (circleResidualAmplitude_support f).trans compactCircleResidual_tsupport
  have haway : ∀ x ∈ tsupport (circleResidualAmplitude f), (1:ℝ)/8 ≤ |Real.sin x| :=
    fun x hx => compactCircleResidual_sine_support (circleResidualAmplitude_support f hx)
  have hder : ∀ k ≤ n, ∀ x, ‖iteratedDeriv k (circleResidualAmplitude f) x‖ ≤ (B*C)*D^k :=
    hprod hf hC hD hb
  have hh := hbound (circleResidualAmplitude_contDiff hf) hs haway (mul_nonneg hB hC) hD hΛ hder
  convert hh using 1 <;> (first | rfl | ring)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem stationaryCosineCutoff_periodic : Function.Periodic
    (fun θ => stationaryCutoff (stationaryCosineChart θ)) (2*Real.pi) := by
  intro θ
  have he : (θ+2*Real.pi)/2 = θ/2+Real.pi := by ring
  simp only [stationaryCosineChart,he,Real.cos_add_pi,mul_neg]
  exact stationaryCutoff.neg _
 theorem cosineOscillator_periodic (Λ : ℝ) : Function.Periodic (cosineOscillator Λ) (2*Real.pi) := by
  intro θ
  simp [cosineOscillator,Real.cos_add_two_pi]
 theorem stationaryCosineCutoff_add_pi (θ : ℝ) :
    stationaryCutoff (stationaryCosineChart (θ+Real.pi)) = stationaryCutoff (stationarySineChart θ) := by
  have he : (θ+Real.pi)/2 = θ/2+Real.pi/2 := by ring
  simp only [stationaryCosineChart,he,Real.cos_add,Real.cos_pi_div_two,Real.sin_pi_div_two,
    mul_zero,mul_one,zero_sub,mul_neg,stationarySineChart]
  exact stationaryCutoff.neg _
 theorem cosineOscillator_add_pi (Λ θ : ℝ) :
    cosineOscillator Λ (θ+Real.pi) = cosineOscillator (-Λ) θ := by
  simp only [cosineOscillator,Real.cos_add_pi,Complex.ofReal_neg]
  congr 1
  ring
 theorem circle_negative_piece (Λ : ℝ) {f : ℝ → ℂ}
    (hp : Function.Periodic f (2*Real.pi)) :
    (∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ θ *
      (stationaryCutoff (stationaryCosineChart θ):ℂ)*f θ) =
      localizedCircleIntegral (-Λ) (fun θ => f (θ+Real.pi)) := by
  let G : ℝ → ℂ := fun θ => cosineOscillator Λ θ *
    (stationaryCutoff (stationaryCosineChart θ):ℂ)*f θ
  have hG : Function.Periodic G (2*Real.pi) := by
    intro θ
    simp only [G,cosineOscillator_periodic Λ θ,stationaryCosineCutoff_periodic θ,hp θ]
  have hs := hG.intervalIntegral_add_eq (-Real.pi) 0
  have he₁ : -Real.pi+2*Real.pi = Real.pi := by ring
  simp only [he₁,zero_add] at hs
  change (∫ θ in (-Real.pi)..Real.pi, G θ) = _
  rw [hs]
  have he₂ : (∫ θ in (-Real.pi)..Real.pi, G (θ+Real.pi)) = ∫ θ in (0:ℝ)..2*Real.pi, G θ := by
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  rw [← he₂]
  have hGF : (fun θ => G (θ+Real.pi)) = fun θ => cosineOscillator (-Λ) θ *
      (stationaryCutoff (stationarySineChart θ):ℂ)*f (θ+Real.pi) := by
    funext θ
    simp only [G,cosineOscillator_add_pi,stationaryCosineCutoff_add_pi]
  rw [hGF]
  exact circlePositivePiece_localized (-Λ) _
 theorem circle_residual_integral (Λ : ℝ) (f : ℝ → ℂ) :
    (∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ θ *
      (circleStationaryResidual θ:ℂ)*f θ) =
    ∫ θ : ℝ, cosineOscillator Λ θ * circleResidualAmplitude f θ := by
  let F : ℝ → ℂ := fun θ => cosineOscillator Λ θ * (circleStationaryResidual θ:ℂ)*f θ
  have hπ : circleStationaryResidual Real.pi = 0 := by
    apply circleStationaryResidual_zero_cosine
    simp [stationaryCosineChart]
  have he : (fun θ => cosineOscillator Λ θ * circleResidualAmplitude f θ) =
      (Ioc (-Real.pi) Real.pi).indicator F := by
    funext θ
    by_cases ht : θ ∈ Ioo (-Real.pi) Real.pi
    · have ht' : θ ∈ Ioc (-Real.pi) Real.pi := ⟨ht.1,ht.2.le⟩
      simp only [circleResidualAmplitude,compactCircleResidual,indicator_of_mem ht,
        indicator_of_mem ht',F]
      ring
    · by_cases ht' : θ ∈ Ioc (-Real.pi) Real.pi
      · have he : θ = Real.pi := by
          simp only [mem_Ioo,not_and_or,not_lt] at ht
          rcases ht with ht | ht <;> linarith [ht'.1,ht'.2]
        subst θ
        simp [circleResidualAmplitude,compactCircleResidual,F,hπ,ht']
      · simp [circleResidualAmplitude,compactCircleResidual,ht,ht']
  rw [he,integral_indicator measurableSet_Ioc]
  exact intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)
 theorem full_circle_decomposition (Λ : ℝ) {f : ℝ → ℂ}
    (hf : Continuous f) (hp : Function.Periodic f (2*Real.pi)) :
    (∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ θ * f θ) =
      localizedCircleIntegral Λ f + localizedCircleIntegral (-Λ) (fun θ => f (θ+Real.pi)) +
        ∫ θ : ℝ, cosineOscillator Λ θ * circleResidualAmplitude f θ := by
  let F₀ : ℝ → ℂ := fun θ => cosineOscillator Λ θ *
    (stationaryCutoff (stationarySineChart θ):ℂ)*f θ
  let Fπ : ℝ → ℂ := fun θ => cosineOscillator Λ θ *
    (stationaryCutoff (stationaryCosineChart θ):ℂ)*f θ
  let Fr : ℝ → ℂ := fun θ => cosineOscillator Λ θ * (circleStationaryResidual θ:ℂ)*f θ
  have hE := cosineOscillator_continuous Λ
  have hcs : Continuous stationarySineChart := by unfold stationarySineChart; fun_prop
  have hcc : Continuous stationaryCosineChart := by unfold stationaryCosineChart; fun_prop
  have h₀ : Continuous F₀ := (hE.mul (Complex.continuous_ofReal.comp (stationaryCutoff.continuous.comp hcs))).mul hf
  have hπ : Continuous Fπ := (hE.mul (Complex.continuous_ofReal.comp (stationaryCutoff.continuous.comp hcc))).mul hf
  have hr : Continuous Fr := (hE.mul (Complex.continuous_ofReal.comp circleStationaryResidual_contDiff.continuous)).mul hf
  have he : (fun θ => cosineOscillator Λ θ*f θ) = fun θ => (F₀ θ+Fπ θ)+Fr θ := by
    funext θ
    dsimp [F₀,Fπ,Fr,circleStationaryResidual]
    push_cast
    ring
  have hi₁ := intervalIntegral.integral_add (μ := volume) ((h₀.add hπ).intervalIntegrable (-Real.pi) Real.pi)
    (hr.intervalIntegrable (-Real.pi) Real.pi)
  have hi₀ := intervalIntegral.integral_add (μ := volume) (h₀.intervalIntegrable (-Real.pi) Real.pi)
    (hπ.intervalIntegrable (-Real.pi) Real.pi)
  simp only [Pi.add_apply] at hi₁
  rw [he,hi₁,hi₀]
  rw [show (∫ θ in (-Real.pi)..Real.pi, F₀ θ) = localizedCircleIntegral Λ f from
    circlePositivePiece_localized Λ f,
    show (∫ θ in (-Real.pi)..Real.pi, Fπ θ) = localizedCircleIntegral (-Λ) (fun θ => f (θ+Real.pi)) from
    circle_negative_piece Λ hp,
    show (∫ θ in (-Real.pi)..Real.pi, Fr θ) = ∫ θ : ℝ, cosineOscillator Λ θ * circleResidualAmplitude f θ from
    circle_residual_integral Λ f]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
 theorem extendedStationaryInverse_zero : extendedStationaryInverse 0 = 0 := by
  rw [extendedStationaryInverse_eq (by norm_num)]
  simp [stationarySineInverse]
 theorem stationaryWeight_zero : stationaryWeight 0 = 1 := by
  have h : stationaryCutoff (0:ℝ) = 1 := stationaryCutoff.one_of_mem_closedBall
    (by simp [stationaryCutoff])
  simp [stationaryWeight,stationarySineJacobian,h]
 theorem stationaryAmplitude_zero (f : ℝ → ℂ) : stationaryAmplitude f 0 = f 0 := by
  simp [stationaryAmplitude,stationaryWeight_zero,extendedStationaryInverse_zero]
 theorem stationaryJet_order {n k : ℕ} (_hk : k ∈ Finset.range (n+1))
    (c : OrderedFinpartition (n-k)) : c.length ≤ n := by
  exact c.length_le.trans (Nat.sub_le _ _)
 theorem stationaryAmplitude_jet (n : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv n (stationaryAmplitude f) 0 = stationaryJet n f := by
  have hw : ContDiff ℝ ∞ (fun u => (stationaryWeight u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp stationaryWeight_contDiff
  have hfn : ContDiffAt ℝ n (f ∘ extendedStationaryInverse) 0 :=
    ((hf.comp extendedStationaryInverse_contDiff).of_le
      (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).contDiffAt
  have hwn : ContDiffAt ℝ n (fun u => (stationaryWeight u : ℂ)) 0 :=
    (hw.of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).contDiffAt
  change iteratedDeriv n (fun u => (stationaryWeight u : ℂ) *
    (f ∘ extendedStationaryInverse) u) 0 = _
  rw [iteratedDeriv_fun_mul hwn hfn]
  unfold stationaryJet
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedDeriv_scomp_eq_sum_orderedFinpartition hf.contDiffAt
    extendedStationaryInverse_contDiff.contDiffAt
      (WithTop.coe_le_coe.mpr (show ((n-k:ℕ):ℕ∞) ≤ ⊤ from le_top))]
  simp only [extendedStationaryInverse_zero,Complex.real_smul]
 theorem stationaryJet_zero {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    stationaryJet 0 f = f 0 := by
  rw [← stationaryAmplitude_jet 0 hf,iteratedDeriv_zero,stationaryAmplitude_zero]
 theorem directStationaryOperator_zero {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (θ : ℝ) :
    directStationaryOperator 0 f θ =
      ((Real.sqrt (2*Real.pi):ℂ) * Complex.exp (-(Real.pi:ℂ)/4*Complex.I)) * f θ := by
  unfold directStationaryOperator
  have ht : ContDiff ℝ ∞ (fun u => f (u+θ)) := hf.comp (contDiff_id.add contDiff_const)
  simp only [mul_zero]
  rw [stationaryJet_zero ht]
  simp
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
 theorem fresnelCoefficient_half {Λ : ℝ} (hΛ : 0 < Λ) :
    fresnelCoefficient (Λ/2) = ((Λ^(-1/2:ℝ):ℝ):ℂ) *
      ((Real.sqrt (2*Real.pi):ℂ)*Complex.exp (-(Real.pi:ℂ)/4*Complex.I)) := by
  have he : Real.pi/(Λ/2) = (2*Real.pi)/Λ := by ring
  have hp : (Real.pi/(Λ/2))^(1/2:ℝ) = Λ^(-1/2:ℝ)*Real.sqrt (2*Real.pi) := by
    rw [he,Real.div_rpow (by positivity) hΛ.le,Real.sqrt_eq_rpow]
    rw [show (-1/2:ℝ) = -(1/2:ℝ) by ring,Real.rpow_neg hΛ.le]
    ring
  simp only [fresnelCoefficient,hp,Complex.ofReal_mul]
  ring
 theorem quadratic_coefficient_normalization (k : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) (d : ℂ) :
    ((((k.factorial:ℝ)⁻¹*(Real.pi^2/(Λ/2))^k):ℝ):ℂ)*Complex.I^k *
      (((-2*(Real.pi:ℂ)*Complex.I)^(2*k))⁻¹*d) =
    ((Λ⁻¹:ℝ):ℂ)^k * (((k.factorial:ℝ)⁻¹:ℝ):ℂ) * (-Complex.I/2)^k*d := by
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hΛ' : (Λ:ℂ) ≠ 0 := by exact_mod_cast hΛ.ne'
  have he : (((Real.pi^2/(Λ/2):ℝ):ℂ)*Complex.I*((-2*(Real.pi:ℂ)*Complex.I)^2)⁻¹) =
      ((Λ⁻¹:ℝ):ℂ)*(-Complex.I/2) := by
    push_cast
    field_simp
    simp [Complex.I_sq]
  calc
    _ = (((k.factorial:ℝ)⁻¹:ℝ):ℂ) *
        ((((Real.pi^2/(Λ/2):ℝ):ℂ)*Complex.I*((-2*(Real.pi:ℂ)*Complex.I)^2)⁻¹)^k) * d := by
      simp only [Complex.ofReal_mul,Complex.ofReal_pow,mul_pow,inv_pow,pow_mul]
      ring
    _ = _ := by rw [he,mul_pow]; ring
 theorem stationary_expansion_direct_operators {Λ : ℝ} (hΛ : 0 < Λ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    fresnelCoefficient (Λ/2) * stationaryDerivativeExpansion f n Λ =
      ((Λ^(-1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1),
        ((Λ⁻¹:ℝ):ℂ)^j * directStationaryOperator j f 0 := by
  rw [fresnelCoefficient_half hΛ,stationaryDerivativeExpansion,mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [quadratic_coefficient_normalization j hΛ,stationaryAmplitude_jet (2*j) hf]
  simp only [directStationaryOperator,add_zero]
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff ComplexConjugate
 theorem full_circle_stationary_expansion (n M : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    Function.Periodic f (2*Real.pi) → ∀ {Λ C D : ℝ}, 0 < Λ → 0 ≤ C → 1 ≤ D →
    (∀ k ≤ max (2*(n+1)+2) M, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖(∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ θ*f θ) - fullCircleStationaryExpansion Λ f n‖ ≤
      ((Real.pi/(Λ/2))^(1/2:ℝ) * ((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ))) *
        (A*C*D^(2*(n+1)+2)) + B*C*D^M/Λ^M := by
  obtain ⟨A₀,hA₀,h₀⟩ := localized_stationary_uniform_remainder n
  obtain ⟨Aπ,hAπ,hπ⟩ := localized_stationary_opposite_remainder n
  obtain ⟨B,hB,hr⟩ := circle_residual_uniform_decay M
  refine ⟨A₀+Aπ,B,add_nonneg hA₀ hAπ,hB,?_⟩
  intro f hf hp Λ C D hΛ hC hD hb
  have hbf : ∀ k ≤ 2*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k :=
    fun k hk => hb k (hk.trans (le_max_left _ _))
  have hbs : ∀ k ≤ 2*(n+1)+2, ∀ x, ‖iteratedDeriv k (fun θ => f (θ+Real.pi)) x‖ ≤ C*D^k := by
    intro k hk x
    rw [iteratedDeriv_comp_add_const]
    exact hbf k hk _
  have hfs : ContDiff ℝ ∞ (fun θ => f (θ+Real.pi)) := hf.comp (contDiff_id.add contDiff_const)
  have hh₀ := h₀ hf hΛ hC hD hbf
  have hhπ := hπ hfs hΛ hC hD hbs
  have hhr := hr hf hC hD hΛ (fun k hk => hb k (hk.trans (le_max_right _ _)))
  rw [full_circle_decomposition Λ hf.continuous hp]
  unfold fullCircleStationaryExpansion
  have he (a b r x y : ℂ) : a+b+r-(x+y) = ((a-x)+(b-y))+r := by ring
  rw [he]
  have hn (a b r : ℂ) : ‖a+b+r‖ ≤ ‖a‖+‖b‖+‖r‖ :=
    (norm_add_le (a+b) r).trans (add_le_add (norm_add_le a b) (le_refl ‖r‖))
  apply (hn _ _ _).trans
  calc
    _ ≤ ((Real.pi/(Λ/2))^(1/2:ℝ) * ((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ))) *
        (A₀*C*D^(2*(n+1)+2)) +
        ((Real.pi/(Λ/2))^(1/2:ℝ) * ((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ))) *
        (Aπ*C*D^(2*(n+1)+2)) + B*C*D^M/Λ^M := add_le_add (add_le_add hh₀ hhπ) hhr
    _ = _ := by ring
 theorem fullCircleStationaryExpansion_operators {Λ : ℝ} (hΛ : 0 < Λ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    fullCircleStationaryExpansion Λ f n =
      Complex.exp (Complex.I*(Λ:ℂ))*((Λ^(-1/2:ℝ):ℝ):ℂ)*
        (∑ j ∈ Finset.range (n+1), ((Λ⁻¹:ℝ):ℂ)^j*directStationaryOperator j f 0) +
      conj (Complex.exp (Complex.I*(Λ:ℂ))*((Λ^(-1/2:ℝ):ℝ):ℂ)*
        (∑ j ∈ Finset.range (n+1), ((Λ⁻¹:ℝ):ℂ)^j*
          directStationaryOperator j (fun θ => conj (f (θ+Real.pi))) 0)) := by
  have hfs : ContDiff ℝ ∞ (fun θ => conj (f (θ+Real.pi))) :=
    Complex.conjCLE.contDiff.comp (hf.comp (contDiff_id.add contDiff_const))
  unfold fullCircleStationaryExpansion
  rw [stationary_expansion_direct_operators hΛ hf,stationary_expansion_direct_operators hΛ hfs]
  simp only [mul_assoc]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
 theorem stationary_remainder_factor (n : ℕ) (Λ A C D : ℝ) :
    ((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ))*(A*C*D^(2*(n+1)+2)) =
      (((2*Real.pi^2)^(n+1)/(n.factorial:ℝ))*A)*C*D^2*(D^2/Λ)^(n+1) := by
  have he : Real.pi^2/(Λ/2) = (2*Real.pi^2)/Λ := by ring
  rw [he,div_pow,div_pow,pow_add D (2*(n+1)) 2,pow_mul D 2 (n+1)]
  ring
 theorem stationary_slack_power {R D Λ c sig : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hΛ : 0 < Λ) (hupper : D ≤ R^(1+sig))
    (hratio : D^2/Λ ≤ R^(-c*sig)) (J : ℕ) :
    D^2*(D^2/Λ)^J ≤ R^(2+2*sig-c*sig*(J:ℝ)) := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  calc
    _ ≤ (R^(1+sig))^2*(R^(-c*sig))^J :=
      mul_le_mul (pow_le_pow_left₀ hD hupper 2)
        (pow_le_pow_left₀ (by positivity) hratio J) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hRp.le,← Real.rpow_mul_natCast hRp.le,← Real.rpow_add hRp]
      congr 1
      push_cast
      ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
 theorem spatialAnchorMask_derivative_formula (Q : DyadicSquare) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) (x : Plane) (j : ℕ) (θ : ℝ) :
    iteratedDeriv j (fun φ => spatialAnchorMask Q ρ n G d hd x (sourceUnitDirection φ)) θ =
      ∑ P ∈ occupiedAnchorPaths Q ρ n,
        if x ∈ (Q.descendant P).carrier then iteratedDeriv j (sourceTestMask (G P) d hd) θ else 0 := by
  classical
  unfold spatialAnchorMask
  simp only [circleTestMask_comp]
  rw [iteratedDeriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro P _
    by_cases hx : x ∈ (Q.descendant P).carrier <;> simp [hx]
  · intro P _
    by_cases hx : x ∈ (Q.descendant P).carrier
    · simp only [hx, ↓reduceIte]
      exact ((sourceTestMask_contDiff (G P) d hd).of_le
        (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).contDiffAt
    · simp only [hx, ↓reduceIte]
      exact contDiffAt_const
 theorem measurable_spatialAnchorMask_derivative (Q : DyadicSquare) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) (j : ℕ) :
    Measurable (fun z : Plane × UnitCircle =>
      iteratedDeriv j (fun φ => spatialAnchorMask Q ρ n G d hd z.1 (sourceUnitDirection φ)) (sourceAngle z.2)) := by
  simp only [spatialAnchorMask_derivative_formula]
  apply Finset.measurable_sum
  intro P _
  apply Measurable.ite ((Q.descendant P).measurable.preimage measurable_fst) _ measurable_const
  exact ((smooth_iteratedDeriv (sourceTestMask_contDiff (G P) d hd) j).continuous.measurable.comp
    measurable_sourceAngle).comp measurable_snd
 theorem measurable_inheritedCircleSymbol {ι : Type} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (hh : Measurable h) :
    Measurable (fun z : Plane × UnitCircle => inheritedCircleSymbol S b k Q ρ m N lam sig J i h z.1 z.2) := by
  unfold inheritedCircleSymbol
  apply (hh.comp measurable_fst).mul
  apply Complex.measurable_ofReal.comp
  apply Finset.measurable_prod
  intro a _
  apply measurable_const.mul
  exact measurable_spatialAnchorMask_derivative Q ρ _ _ _ _ (k a)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
 theorem uniform_descriptorAngleMask_support {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Q : DyadicSquare, Q.side = 1 →
    ∀ (ρ : Measure Plane) (m : ℝ → ℝ) (lam : ℝ) (i : ℕ) (b : PolicyDescriptor),
    ValidDescriptor N b → ∀ (P : CellPath), P ∈ occupiedAnchorPaths Q ρ (descriptorAnchor b) →
    ∀ x ∈ (Q.descendant P).carrier,
    tsupport (descriptorAngleMask Q ρ m N lam sig J i b x) ⊆
      sourceUnitDirection ⁻¹' descriptorGoodSet Q ρ m N lam sig J (i+1) P b := by
  obtain ⟨N₁,h₁⟩ := uniform_parallel_mask_support hsig hJ
  obtain ⟨N₂,h₂⟩ := uniform_projection_mask_support hsig hJ
  refine ⟨max N₁ N₂,?_⟩
  intro N hN Q hQ ρ m lam i b hb P hP x hx
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have he : descriptorAngleMask Q ρ m N lam sig J i b x =
      sourceTestMask (descriptorGoodSet Q ρ m N lam sig J i P b)
        (sourceAngularRadius N sig (descriptorLength b)) (sourceAngularRadius_pos _ _ _) := by
    funext θ
    exact (spatialAnchorMask_eq Q hQpos ρ _ _ _ _ hP hx _).trans (circleTestMask_comp _ _ _ _)
  rw [he]
  have hlen := (mem_dyadicPaths _ P).mp (Finset.mem_filter.mp hP).1
  cases b with
  | parallel g p => exact h₁ N ((le_max_left _ _).trans hN) Q ρ g p hb.1 P i _
  | projection p u => exact h₂ N ((le_max_right _ _).trans hN) Q hQ ρ p u hb.1 P hlen i _
 theorem uniform_inheritedMaskProduct_support {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    ∀ Q : DyadicSquare, Q.side = 1 → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (i : ℕ) (x : ι → Plane) (j : ℕ),
    ∀ a ∈ S, ValidDescriptor N (b a) → ∀ P ∈ occupiedAnchorPaths Q ρ (descriptorAnchor (b a)),
    x a ∈ (Q.descendant P).carrier →
    tsupport (iteratedDeriv j (inheritedMaskProduct S b k Q ρ m N lam sig J i x)) ⊆
      sourceUnitDirection ⁻¹' descriptorGoodSet Q ρ m N lam sig J (i+1) P (b a) := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptorAngleMask_support hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN ι inst S b k Q hQ ρ m lam i x j a ha hb P hP hx
  exact (inheritedMaskProduct_support S b k Q ρ m N lam sig J i x ha j).trans
    (h₀ N hN Q hQ ρ m lam i (b a) hb P hP (x a) hx)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
 theorem uniform_actual_symbol_derivatives {sig : ℝ} (hsig : 0 < sig) (K j : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L : ℕ, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane), ‖h x‖ ≤ 1 → ∀ θ : ℝ,
    ‖iteratedDeriv j (fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x
      (sourceUnitDirection φ)) θ‖ ≤
      symbolDerivativeConstant (K+j)^(K+j) * sourceSymbolScale N sig L^j := by
  obtain ⟨N₀,h₀⟩ := uniform_inheritedMaskProduct_bound hsig K j
  refine ⟨N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ m lam J i h x hx θ
  rw [inheritedCircleSymbol_derivative_norm S b k Q hQ]
  apply (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans
  rw [one_mul]
  exact h₀ N hN S b k hcard hK L hL Q hQ ρ m lam J i (fun _ => x) θ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem sourceSymbolScale_one_le (N : ℕ) {sig : ℝ} (hsig : 0 ≤ sig) (L : ℕ) :
    1 ≤ sourceSymbolScale N sig L := by
  apply one_le_mul_of_one_le_of_one_le
  · exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) hsig
  · exact le_max_left _ _
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
 theorem sourceSymbolScale_upper (N : ℕ) {sig : ℝ} (hsig : 0 ≤ sig) {L : ℕ} (hL : L ≤ N) :
    sourceSymbolScale N sig L ≤ ((2:ℝ)^N)^(1+sig) := by
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hRpos : 0 < (2:ℝ)^N := by positivity
  have hm : max 1 ((2:ℝ)^L*((2:ℝ)^N)^(-50*sig)) ≤ (2:ℝ)^N := by
    apply max_le hR
    calc
      _ ≤ (2:ℝ)^N * 1 :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hL)
          (Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)) (by positivity) (by positivity)
      _ = _ := mul_one _
  calc
    _ ≤ ((2:ℝ)^N)^sig * (2:ℝ)^N := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by
      conv_lhs => arg 2; rw [← Real.rpow_one ((2:ℝ)^N)]
      rw [← Real.rpow_add hRpos]
      congr 1
      ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem angular_even_decay_factor (D Λ : ℝ) (J : ℕ) :
    D^(2*J)/Λ^(2*J) = (D^2/Λ)^J * (Λ^J)⁻¹ := by
  have hΛ : Λ^(2*J) = (Λ^J)^2 := by rw [← pow_mul]; congr 1; omega
  rw [pow_mul D 2 J,hΛ,div_pow]
  ring
 theorem angular_even_decay_half {Λ : ℝ} (hΛ : 1 ≤ Λ) {J : ℕ} (hJ : 1 ≤ J) :
    (Λ^J)⁻¹ ≤ Λ^(-1/2:ℝ) := by
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  rw [← Real.rpow_natCast,← Real.rpow_neg hΛp.le]
  apply Real.rpow_le_rpow_of_exponent_le hΛ
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  linarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff
 theorem quadratic_scale_half {Λ : ℝ} (hΛ : 0 < Λ) :
    (Real.pi/(Λ/2))^(1/2:ℝ) = Λ^(-1/2:ℝ)*Real.sqrt (2*Real.pi) := by
  have he : Real.pi/(Λ/2) = (2*Real.pi)/Λ := by ring
  rw [he,Real.div_rpow (by positivity) hΛ.le,Real.sqrt_eq_rpow]
  rw [show (-1/2:ℝ) = -(1/2:ℝ) by ring,Real.rpow_neg hΛ.le]
  ring
 theorem full_circle_stationary_power {c sig T : ℝ} (hc : 0 < c) (hsig : 0 < sig) :
    ∃ n : ℕ, ∀ C : ℝ, 0 ≤ C → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → Function.Periodic f (2*Real.pi) →
    ∀ {D Λ : ℝ}, 1 ≤ D → ((2:ℝ)^N)^(c*sig) ≤ Λ →
    D ≤ ((2:ℝ)^N)^(1+sig) → D^2/Λ ≤ ((2:ℝ)^N)^(-c*sig) →
    (∀ k ≤ 2*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖(∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ θ*f θ) - fullCircleStationaryExpansion Λ f n‖ ≤
      Λ^(-1/2:ℝ)*((2:ℝ)^N)^(-T) := by
  have hcs : 0 < c*sig := mul_pos hc hsig
  obtain ⟨n,hn⟩ := exists_nat_gt ((T+3+2*sig)/(c*sig))
  have hn' : T+3+2*sig < (n:ℝ)*(c*sig) := (div_lt_iff₀ hcs).mp hn
  have hexp : 2+2*sig-c*sig*((n+1:ℕ):ℝ) ≤ -T-1 := by push_cast; nlinarith
  have hexp' : -c*sig*((n+1:ℕ):ℝ) ≤ -T-1 := by push_cast; nlinarith
  obtain ⟨A,B,hA,hB,hbound⟩ := full_circle_stationary_expansion n (2*(n+1))
  refine ⟨n,?_⟩
  intro C hC
  let K : ℝ := Real.sqrt (2*Real.pi)*(((2*Real.pi^2)^(n+1)/(n.factorial:ℝ))*A)*C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed (by norm_num : (0:ℝ)<1) (K+B*C)
  refine ⟨N₀,?_⟩
  intro N hN f hf hp D Λ hD hlower hupper hratio hb
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hRp : 0 < (2:ℝ)^N := by positivity
  have hΛ : 1 ≤ Λ := (Real.one_le_rpow hR hcs.le).trans hlower
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hp₀ : D^2*(D^2/Λ)^(n+1) ≤ ((2:ℝ)^N)^(-T-1) :=
    (stationary_slack_power hR (zero_le_one.trans hD) hΛp hupper hratio (n+1)).trans
      (Real.rpow_le_rpow_of_exponent_le hR hexp)
  have hp₁ : (D^2/Λ)^(n+1) ≤ ((2:ℝ)^N)^(-T-1) := by
    calc
      _ ≤ (((2:ℝ)^N)^(-c*sig))^(n+1) := pow_le_pow_left₀ (by positivity) hratio _
      _ = ((2:ℝ)^N)^(-c*sig*((n+1:ℕ):ℝ)) := (Real.rpow_mul_natCast hRp.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR hexp'
  have hconst : K+B*C ≤ (2:ℝ)^N := by simpa using hN₀ N hN
  have hh := hbound hf hp hΛp hC hD (by simpa [max_eq_left (by omega : 2*(n+1) ≤ 2*(n+1)+2)] using hb)
  apply hh.trans
  have hstat : ((Real.pi/(Λ/2))^(1/2:ℝ)*((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ)))*
      (A*C*D^(2*(n+1)+2)) ≤ Λ^(-1/2:ℝ)*K*((2:ℝ)^N)^(-T-1) := by
    rw [mul_assoc,stationary_remainder_factor,quadratic_scale_half hΛp]
    calc
      _ = (Λ^(-1/2:ℝ)*K)*(D^2*(D^2/Λ)^(n+1)) := by dsimp [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp₀ (by positivity)
  have hnon : B*C*D^(2*(n+1))/Λ^(2*(n+1)) ≤
      Λ^(-1/2:ℝ)*(B*C)*((2:ℝ)^N)^(-T-1) := by
    calc
      _ = (B*C)*((D^2/Λ)^(n+1)*(Λ^(n+1))⁻¹) := by rw [← angular_even_decay_factor]; ring
      _ ≤ (B*C)*(((2:ℝ)^N)^(-T-1)*Λ^(-1/2:ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hp₁ (angular_even_decay_half hΛ (by omega)) (by positivity) (by positivity))
          (mul_nonneg hB hC)
      _ = _ := by ring
  calc
    _ ≤ Λ^(-1/2:ℝ)*K*((2:ℝ)^N)^(-T-1) + Λ^(-1/2:ℝ)*(B*C)*((2:ℝ)^N)^(-T-1) :=
      add_le_add hstat hnon
    _ = Λ^(-1/2:ℝ)*((K+B*C)*((2:ℝ)^N)^(-T-1)) := by ring
    _ ≤ Λ^(-1/2:ℝ)*((2:ℝ)^N*((2:ℝ)^N)^(-T-1)) := by gcongr
    _ = _ := by
      congr 1
      conv_lhs => arg 1; rw [← Real.rpow_one ((2:ℝ)^N)]
      rw [← Real.rpow_add hRp]
      congr 1
      ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
 theorem rotated_circle_integral (Λ θ₀ : ℝ) {f : ℝ → ℂ}
    (hp : Function.Periodic f (2*Real.pi)) :
    (∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ (θ-θ₀)*f θ) =
      ∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ θ*f (θ+θ₀) := by
  let G : ℝ → ℂ := fun θ => cosineOscillator Λ θ*f (θ+θ₀)
  have hG : Function.Periodic G (2*Real.pi) := by
    intro θ
    have he : θ+2*Real.pi+θ₀ = (θ+θ₀)+2*Real.pi := by ring
    simp only [G,cosineOscillator_periodic Λ θ,he,hp (θ+θ₀)]
  have he : (fun θ => cosineOscillator Λ (θ-θ₀)*f θ) = fun θ => G (θ-θ₀) := by
    funext θ
    simp only [G, sub_add_cancel]
  rw [he,intervalIntegral.integral_comp_sub_right]
  have hh := hG.intervalIntegral_add_eq (-Real.pi-θ₀) (-Real.pi)
  have ha : -Real.pi-θ₀+2*Real.pi = Real.pi-θ₀ := by ring
  have hb : -Real.pi+2*Real.pi = Real.pi := by ring
  simpa only [ha,hb] using hh
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem uniform_actual_symbol_derivatives_upto {sig : ℝ} (hsig : 0 < sig) (K n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L : ℕ, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane), ‖h x‖ ≤ 1 →
    ∀ j ≤ n, ∀ θ : ℝ,
    ‖iteratedDeriv j (fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x
      (sourceUnitDirection φ)) θ‖ ≤ C * sourceSymbolScale N sig L^j := by
  choose N₀ h₀ using fun j => uniform_actual_symbol_derivatives hsig K j
  let C : ℝ := ∑ j ∈ Finset.range (n+1), symbolDerivativeConstant (K+j)^(K+j)
  have hCj (j : ℕ) : 0 ≤ symbolDerivativeConstant (K+j)^(K+j) :=
    pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  refine ⟨C,Finset.sum_nonneg (fun j _ => hCj j),(Finset.range (n+1)).sup N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ m lam J i h x hx j hj θ
  have hjmem : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hNj : N₀ j ≤ N := (Finset.le_sup hjmem).trans hN
  apply (h₀ j N hNj S b k hcard hK L hL Q hQ ρ m lam J i h x hx θ).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sourceSymbolScale_pos _ _ _).le _)
  exact Finset.single_le_sum (fun l _ => hCj l) hjmem
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem inheritedCircleSymbol_periodic {ι : Type} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane) :
    Function.Periodic (fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x
      (sourceUnitDirection φ)) (2*Real.pi) := by
  have hp := (inheritedMaskProduct_periodic S b k Q ρ m N lam sig J i (fun _ => x)).nat_mul 2
  intro θ
  simp only [inheritedCircleSymbol_comp]
  rw [show inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x) (θ+2*Real.pi) =
      inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x) θ from by simpa using hp θ]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff Topology
theorem angularBinKernel_contDiff : ContDiff ℝ ∞ angularBinKernel :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff
theorem angularBinKernel_nonneg (t : ℝ) : 0 ≤ angularBinKernel t :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))
theorem angularBinKernel_compact : HasCompactSupport angularBinKernel :=
  isCompact_Icc.of_isClosed_subset isClosed_closure angularBinKernel_tsupport
theorem angularBinKernel_two_terms {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    angularBinKernel t + angularBinKernel (t-1) = 1 := by
  unfold angularBinKernel
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ t+1 by linarith),
    Real.smoothTransition.zero_of_nonpos (show t-1 ≤ 0 by linarith),
    sub_add_cancel]
  ring
theorem angularBinKernel_translate_zero (t : ℝ) (k : ℤ)
    (hk : k ≠ ⌊t⌋ ∧ k ≠ ⌊t⌋+1) : angularBinKernel (t-k) = 0 := by
  have hlow := Int.floor_le t
  have hhigh := Int.lt_floor_add_one t
  by_cases h : k ≤ ⌊t⌋-1
  · apply angularBinKernel_zero_right
    have hh : (k : ℝ) ≤ (⌊t⌋ : ℝ)-1 := by exact_mod_cast h
    linarith
  · apply angularBinKernel_zero_left
    have hh : ⌊t⌋+2 ≤ k := by omega
    have hh : (⌊t⌋ : ℝ)+2 ≤ (k : ℝ) := by exact_mod_cast hh
    linarith
theorem angularBinKernel_floor_partition (t : ℝ) :
    angularBinKernel (t-(⌊t⌋ : ℤ)) + angularBinKernel (t-(⌊t⌋+1 : ℤ)) = 1 := by
  have h := angularBinKernel_two_terms (sub_nonneg.mpr (Int.floor_le t))
    (show t-(⌊t⌋ : ℤ) ≤ 1 by linarith [Int.lt_floor_add_one t])
  simpa only [Int.cast_add, Int.cast_one, sub_add_eq_sub_sub] using h
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Filter
open scoped ContDiff Topology
theorem angularBinSelection_two_terms (p : ℤ → Prop) (t : ℝ) :
    angularBinSelection p t =
      (if p ⌊t⌋ then angularBinKernel (t-(⌊t⌋ : ℤ)) else 0) +
      (if p (⌊t⌋+1) then angularBinKernel (t-(⌊t⌋+1 : ℤ)) else 0) := by
  classical
  unfold angularBinSelection
  rw [tsum_eq_sum (s := {⌊t⌋, ⌊t⌋+1})]
  · simp [show ⌊t⌋ ≠ ⌊t⌋+1 by omega]
  · intro k hk
    have hz := angularBinKernel_translate_zero t k (by simpa using hk)
    simp [hz]
theorem angularBinSelection_bounds (p : ℤ → Prop) (t : ℝ) :
    0 ≤ angularBinSelection p t ∧ angularBinSelection p t ≤ 1 := by
  classical
  rw [angularBinSelection_two_terms]
  have h0 := angularBinKernel_nonneg (t-(⌊t⌋ : ℤ))
  have h1 := angularBinKernel_nonneg (t-(⌊t⌋+1 : ℤ))
  have he := angularBinKernel_floor_partition t
  split_ifs <;> constructor <;> linarith
theorem angularBinSelection_local (p : ℤ → Prop) (t : ℝ) :
    angularBinSelection p =ᶠ[𝓝 t] (fun u =>
      ∑ k ∈ Finset.Icc (⌊t⌋-2) (⌊t⌋+3), if p k then angularBinKernel (u-k) else 0) := by
  classical
  filter_upwards [Ioo_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith)] with u hu
  unfold angularBinSelection
  apply tsum_eq_sum
  intro k hk
  have hz : angularBinKernel (u-k) = 0 := by
    have hk : k < ⌊t⌋-2 ∨ ⌊t⌋+3 < k := by simpa only [Finset.mem_Icc, not_and_or, not_le] using hk
    rcases hk with hk | hk
    · apply angularBinKernel_zero_right
      have hc : (k : ℝ) < (⌊t⌋ : ℝ)-2 := by exact_mod_cast hk
      linarith [Int.floor_le t, hu.1]
    · apply angularBinKernel_zero_left
      have hc : (⌊t⌋ : ℝ)+3 < (k : ℝ) := by exact_mod_cast hk
      linarith [Int.lt_floor_add_one t, hu.2]
  simp [hz]
theorem angularBinSelection_contDiff (p : ℤ → Prop) : ContDiff ℝ ∞ (angularBinSelection p) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro t
  apply ContDiffAt.congr_of_eventuallyEq _ (angularBinSelection_local p t)
  apply ContDiff.contDiffAt
  apply ContDiff.sum
  intro k _
  by_cases hk : p k
  · simp only [hk, ↓reduceIte]
    exact angularBinKernel_contDiff.comp (contDiff_id.sub contDiff_const)
  · simp only [hk, ↓reduceIte]
    exact contDiff_const
theorem angularBinKernel_derivative_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedDeriv j angularBinKernel t‖ ≤ C := by
  have hc : HasCompactSupport (iteratedDeriv j angularBinKernel) :=
    angularBinKernel_compact.of_isClosed_subset isClosed_closure (iteratedDeriv_tsupport j)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous
    (angularBinKernel_contDiff.continuous_iteratedDeriv j (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩
theorem angularBinSelection_derivative_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℤ → Prop) (t : ℝ),
      ‖iteratedDeriv j (angularBinSelection p) t‖ ≤ C := by
  classical
  obtain ⟨C, hC0, hC⟩ := angularBinKernel_derivative_bound j
  refine ⟨6*C, by positivity, ?_⟩
  intro p t
  rw [EventuallyEq.iteratedDeriv_eq j (angularBinSelection_local p t)]
  have hf (k : ℤ) : ContDiff ℝ ∞ (fun u => if p k then angularBinKernel (u-k) else 0) := by
    by_cases hk : p k
    · simp only [hk, ↓reduceIte]
      exact angularBinKernel_contDiff.comp (contDiff_id.sub contDiff_const)
    · simp only [hk, ↓reduceIte]
      exact contDiff_const
  rw [iteratedDeriv_fun_sum (fun k _ => ((hf k).of_le
    (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).contDiffAt)]
  calc
    _ ≤ ∑ k ∈ Finset.Icc (⌊t⌋-2) (⌊t⌋+3), C := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : p k
      · simp only [hk, ↓reduceIte, iteratedDeriv_comp_sub_const]
        exact hC _
      · simpa only [hk, ↓reduceIte, iteratedDeriv_fun_const_zero, norm_zero] using hC0
    _ = _ := by
      have hcard : (Finset.Icc (⌊t⌋-2) (⌊t⌋+3)).card = 6 := by
        rw [Int.card_Icc]
        omega
      simp [hcard]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff Topology
theorem angularBinSelection_periodic (p : ℤ → Prop) (n : ℤ)
    (hp : ∀ k, p (k+n) ↔ p k) : Function.Periodic (angularBinSelection p) (n : ℝ) := by
  intro t
  unfold angularBinSelection
  rw [← (Equiv.addRight n).tsum_eq]
  apply tsum_congr
  intro k
  change (if p (k+n) then angularBinKernel (t+(n:ℝ)-(k+n : ℤ)) else 0) = _
  rw [show t+(n:ℝ)-(k+n : ℤ) = t-k by push_cast; ring]
  simp only [hp]
theorem periodicAngularBin_periodic (n j : ℕ) :
    Function.Periodic (periodicAngularBin n j) (2*Real.pi) := by
  have hp := angularBinSelection_periodic (fun k => (k % (n : ℤ)).toNat = j) (n : ℤ)
    (fun k => by simp)
  intro θ
  unfold periodicAngularBin
  convert hp ((n : ℝ)/(2*Real.pi)*θ) using 1
  congr 1
  push_cast
  field_simp
theorem periodicAngularBin_contDiff (n j : ℕ) : ContDiff ℝ ∞ (periodicAngularBin n j) :=
  (angularBinSelection_contDiff _).comp (contDiff_const.mul contDiff_id)
theorem periodicAngularBin_bounds (n j : ℕ) (θ : ℝ) :
    0 ≤ periodicAngularBin n j θ ∧ periodicAngularBin n j θ ≤ 1 :=
  angularBinSelection_bounds _ _
theorem angularBinResidue_lt {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (k % (n : ℤ)).toNat < n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h0 := Int.emod_nonneg k hn'.ne'
  have h1 := Int.emod_lt_of_pos k hn'
  have he := Int.toNat_of_nonneg h0
  have ht : ((k % (n : ℤ)).toNat : ℤ) < n := by rwa [he]
  exact_mod_cast ht
theorem periodicAngularBin_partition {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    ∑ j ∈ Finset.range n, periodicAngularBin n j θ = 1 := by
  have hsum (k : ℤ) (w : ℝ) :
      (∑ j ∈ Finset.range n, if (k % (n : ℤ)).toNat = j then w else 0) = w := by
    calc
      _ = if (k % (n : ℤ)).toNat ∈ Finset.range n then w else 0 :=
        Finset.sum_ite_eq _ _ (fun _ => w)
      _ = _ := by simp [angularBinResidue_lt hn]
  unfold periodicAngularBin
  simp_rw [angularBinSelection_two_terms]
  rw [Finset.sum_add_distrib]
  let t := (n : ℝ)/(2*Real.pi)*θ
  convert (congrArg₂ (fun a b : ℝ => a+b)
    (hsum ⌊t⌋ (angularBinKernel (t-(⌊t⌋ : ℤ))))
    (hsum (⌊t⌋+1) (angularBinKernel (t-(⌊t⌋+1 : ℤ))))).trans
      (angularBinKernel_floor_partition t) using 1
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;> split_ifs <;> rfl
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
theorem periodicAngularBin_sum (n : ℕ) (S : Finset ℕ) :
    (fun θ => ∑ j ∈ S, periodicAngularBin n j θ) =
      fun θ => angularBinSelection (fun k => (k % (n : ℤ)).toNat ∈ S)
        ((n : ℝ)/(2*Real.pi)*θ) := by
  funext θ
  have hsum (q : ℕ) (w : ℝ) :
      (∑ j ∈ S, if q = j then w else 0) = if q ∈ S then w else 0 :=
    Finset.sum_ite_eq _ _ (fun _ => w)
  simp only [periodicAngularBin, angularBinSelection_two_terms, Finset.sum_add_distrib]
  let t := (n : ℝ)/(2*Real.pi)*θ
  convert congrArg₂ (fun a b : ℝ => a+b)
    (hsum (⌊t⌋ % (n : ℤ)).toNat (angularBinKernel (t-(⌊t⌋ : ℤ))))
    (hsum ((⌊t⌋+1) % (n : ℤ)).toNat (angularBinKernel (t-(⌊t⌋+1 : ℤ)))) using 1
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;> split_ifs <;> rfl
  congr 1 <;> split_ifs <;> rfl
theorem selectedAngularBins_bounds (n : ℕ) (S : Finset ℕ) (θ : ℝ) :
    0 ≤ ∑ j ∈ S, periodicAngularBin n j θ ∧
      (∑ j ∈ S, periodicAngularBin n j θ) ≤ 1 := by
  have he := congrFun (periodicAngularBin_sum n S) θ
  rw [he]
  exact angularBinSelection_bounds _ _
theorem selectedAngularBins_derivative_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (S : Finset ℕ) θ,
      ‖iteratedDeriv j (fun φ => ∑ k ∈ S, periodicAngularBin n k φ) θ‖ ≤
        C * ((n : ℝ)/(2*Real.pi))^j := by
  obtain ⟨C,hC0,hC⟩ := angularBinSelection_derivative_bound j
  refine ⟨C,hC0,?_⟩
  intro n S θ
  rw [periodicAngularBin_sum, iteratedDeriv_comp_const_mul
    ((angularBinSelection_contDiff _).of_le
      (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))]
  simp only [norm_mul, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)/(2*Real.pi))]
  simpa only [mul_comm, Real.norm_eq_abs] using mul_le_mul_of_nonneg_left (hC _ _)
    (by positivity : 0 ≤ ((n : ℝ)/(2*Real.pi))^j)
theorem selectedAngularBins_scale_derivatives (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ, 0 < δ → δ ≤ 2*Real.pi → ∀ (S : Finset ℕ) θ,
      ‖iteratedDeriv j (fun φ => ∑ k ∈ S, periodicAngularBin (angularBinCount δ) k φ) θ‖ ≤
        C * δ⁻¹^j := by
  obtain ⟨C,hC0,hC⟩ := selectedAngularBins_derivative_bound j
  refine ⟨C*2^j, by positivity, ?_⟩
  intro δ hδ hcap S θ
  apply (hC _ S θ).trans
  calc
    _ ≤ C*(2/δ)^j := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (angularBinCount_bounds hδ hcap).2 j) hC0
    _ = _ := by rw [div_eq_mul_inv, mul_pow]; ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
theorem scaledAngularTransportCost_nonneg {Q : ℕ → ℝ} (hQ : ∀ k, 0 ≤ Q k)
    (n m : ℕ) : 0 ≤ scaledAngularTransportCost Q n m := by
  induction n generalizing m with
  | zero => exact zero_le_one
  | succ n ih =>
    exact Finset.sum_nonneg (fun k _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hQ k)) (ih _))
theorem angularTransportIterate_scaled_bound {q f : ℝ → ℂ}
    (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f)
    {Q : ℕ → ℝ} (hQ : ∀ k, 0 ≤ Q k) {C U D : ℝ}
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hD : 0 ≤ D) (n m : ℕ) (x : ℝ)
    (hbq : ∀ k ≤ n+m, ‖iteratedDeriv k q x‖ ≤ Q k * U * D^k)
    (hbf : ∀ k ≤ n+m, ‖iteratedDeriv k f x‖ ≤ C * D^k) :
    ‖iteratedDeriv m (angularTransportIterate q n f) x‖ ≤
      scaledAngularTransportCost Q n m * C * U^n * D^(n+m) := by
  induction n generalizing m with
  | zero => simpa [angularTransportIterate, scaledAngularTransportCost] using hbf m (by omega)
  | succ n ih =>
    have hqn : ContDiffAt ℝ (m+1 : ℕ) q x :=
      (hq.of_le (WithTop.coe_le_coe.mpr (show ((m+1 : ℕ) : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
    have hfn : ContDiffAt ℝ (m+1 : ℕ) (angularTransportIterate q n f) x :=
      ((angularTransportIterate_contDiff hq hf n).of_le
        (WithTop.coe_le_coe.mpr (show ((m+1 : ℕ) : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
    change ‖iteratedDeriv m (deriv (fun y => q y * angularTransportIterate q n f y)) x‖ ≤ _
    rw [← iteratedDeriv_succ', iteratedDeriv_fun_mul hqn hfn]
    change ‖_‖ ≤ (∑ k ∈ Finset.range (m+2), _) * C * U^(n+1) * D^(n+1+m)
    simp only [Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k ≤ m+1 := by simp only [Finset.mem_range] at hk; omega
    have hl : n+(m+1-k) ≤ n+1+m := by omega
    have hb := ih (m+1-k) (fun j hj => hbq j (hj.trans hl))
      (fun j hj => hbf j (hj.trans hl))
    simp only [norm_mul, Complex.norm_natCast]
    calc
      _ ≤ ((m+1).choose k : ℝ) * (Q k * U * D^k) *
          (scaledAngularTransportCost Q n (m+1-k) * C * U^n * D^(n+(m+1-k))) := by
        apply mul_le_mul_of_nonneg
        · exact mul_le_mul_of_nonneg_left (hbq k (by omega)) (Nat.cast_nonneg _)
        · exact hb
        · exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
        · exact mul_nonneg
            (mul_nonneg (mul_nonneg (scaledAngularTransportCost_nonneg hQ _ _) hC)
              (pow_nonneg hU _)) (pow_nonneg hD _)
      _ = _ := by
        have he : k+(n+(m+1-k)) = n+1+m := by omega
        rw [pow_succ]
        calc
          _ = ((m+1).choose k : ℝ) * Q k * scaledAngularTransportCost Q n (m+1-k) *
              C * (U^n * U) * (D^k * D^(n+(m+1-k))) := by ring
          _ = _ := by rw [← pow_add, he]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
theorem reciprocal_sine_germ_derivatives (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℝ → ℝ), ContDiff ℝ ∞ q →
      ∀ η, 0 < η → η ≤ 1 → ∀ x, η ≤ |Real.sin x| →
      (fun y => q y * Real.sin y) =ᶠ[𝓝 x] (fun _ => 1) →
      |iteratedDeriv n q x| ≤ C * η⁻¹^(n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨1, zero_le_one, ?_⟩
      intro q hq η hη hη1 x hx he
      have heq := he.eq_of_nhds
      have hs : Real.sin x ≠ 0 := by intro hz; simp [hz] at hx; linarith
      have hqv : q x = (Real.sin x)⁻¹ := by
        calc
          q x = q x * Real.sin x * (Real.sin x)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hs, mul_one]
          _ = (Real.sin x)⁻¹ := by rw [heq, one_mul]
      simp only [iteratedDeriv_zero, hqv, abs_inv, Nat.zero_add, pow_one, one_mul]
      exact inv_le_inv₀ (lt_of_lt_of_le hη hx) hη |>.mpr hx
    | succ n =>
      classical
      let B : ℕ → ℝ := fun k => if hk : k < n+1 then (ih k hk).choose else 0
      have hB0 (k : ℕ) : 0 ≤ B k := by
        dsimp [B]
        split_ifs with hk
        · exact (ih k hk).choose_spec.1
        · exact le_rfl
      let C := ∑ k ∈ Finset.range (n+1), ((n+1).choose k : ℝ) * B k
      have hC : 0 ≤ C := Finset.sum_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hB0 k))
      refine ⟨C, hC, ?_⟩
      intro q hq η hη hη1 x hx he
      have hηinv : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
      have hqfin : ContDiffAt ℝ (n+1 : ℕ) q x :=
        (hq.of_le (WithTop.coe_le_coe.mpr (show ((n+1 : ℕ) : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
      have hsfin : ContDiffAt ℝ (n+1 : ℕ) Real.sin x := Real.contDiff_sin.contDiffAt
      have hid := he.iteratedDeriv_eq (n+1)
      rw [iteratedDeriv_fun_mul hqfin hsfin, Finset.sum_range_succ] at hid
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        iteratedDeriv_zero, iteratedDeriv_const, Nat.add_eq_zero_iff,
        Nat.one_ne_zero, and_false, ↓reduceIte] at hid
      have hlast : iteratedDeriv (n+1) q x * Real.sin x =
          -(∑ k ∈ Finset.range (n+1),
            ((n+1).choose k : ℝ) * iteratedDeriv k q x * iteratedDeriv (n+1-k) Real.sin x) := by
        linarith
      have hsum : |iteratedDeriv (n+1) q x| * |Real.sin x| ≤ C * η⁻¹^(n+1) := by
        rw [← abs_mul, hlast, abs_neg]
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        change _ ≤ (∑ k ∈ Finset.range (n+1), _) * _
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k < n+1 := Finset.mem_range.mp hk
        have hb := (ih k hk').choose_spec.2 q hq η hη hη1 x hx he
        change |iteratedDeriv k q x| ≤ (ih k hk').choose * η⁻¹^(k+1) at hb
        have hbk : |iteratedDeriv k q x| ≤ B k * η⁻¹^(n+1) := by
          have heB : B k = (ih k hk').choose := dif_pos hk'
          rw [heB]
          exact hb.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hηinv (by omega)) (ih k hk').choose_spec.1)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc
          _ ≤ ((n+1).choose k : ℝ) * (B k * η⁻¹^(n+1)) * 1 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hbk (Nat.cast_nonneg _))
              (Real.abs_iteratedDeriv_sin_le_one _ _) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (hB0 k) (pow_nonneg (le_of_lt (inv_pos.mpr hη)) _)))
          _ = _ := by ring
      have hsmall : |iteratedDeriv (n+1) q x| * η ≤ C * η⁻¹^(n+1) :=
        (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans hsum
      have hh := (le_div_iff₀ hη).mpr hsmall
      simpa only [div_eq_mul_inv, pow_succ, mul_assoc] using hh
theorem smoothInverseSine_half_germ {η : ℝ} (hη : 0 < η) {x : ℝ}
    (hx : η ≤ |Real.sin x|) :
    (fun y => smoothInverseSine (η/2) (half_pos hη) y * Real.sin y)
      =ᶠ[𝓝 x] (fun _ => 1) := by
  have hh : η/2 < |Real.sin x| := (half_lt_self hη).trans_le hx
  have he : ∀ᶠ y in 𝓝 x, η/2 < |Real.sin y| :=
    (Real.continuous_sin.abs.continuousAt.eventually (lt_mem_nhds hh))
  filter_upwards [he] with y hy
  simpa only [mul_comm] using smoothInverseSine_eq (half_pos hη) hy.le
theorem smoothInverseSine_half_derivatives (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η (hη : 0 < η), η ≤ 1 → ∀ x, η ≤ |Real.sin x| →
      ‖iteratedDeriv n (fun y => (smoothInverseSine (η/2) (half_pos hη) y : ℂ)) x‖ ≤
        C * η⁻¹^(n+1) := by
  obtain ⟨C,hC,hb⟩ := reciprocal_sine_germ_derivatives n
  refine ⟨C,hC,?_⟩
  intro η hη hη1 x hx
  rw [iteratedDeriv_ofReal (smoothInverseSine_contDiff _ _), Complex.norm_real, Real.norm_eq_abs]
  exact hb _ (smoothInverseSine_contDiff _ _) η hη hη1 x hx (smoothInverseSine_half_germ hη hx)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff SchwartzMap
theorem angular_nonstationary_scale_uniform {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ η, 0 < η → η ≤ 1 →
    ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → tsupport f ⊆ Icc a b →
    (∀ x ∈ tsupport f, η ≤ |Real.sin x|) →
    ∀ {C D Λ : ℝ}, 0 ≤ C → η⁻¹ ≤ D → 0 < Λ →
    (∀ k ≤ n, ∀ x ∈ tsupport f, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖∫ x : ℝ, cosineOscillator Λ x * f x‖ ≤ A*C*(D/(Λ*η))^n := by
  choose Q hQ hbQ using smoothInverseSine_half_derivatives
  let B := scaledAngularTransportCost Q n 0
  have hB : 0 ≤ B := scaledAngularTransportCost_nonneg hQ n 0
  refine ⟨B*(b-a), mul_nonneg hB (sub_nonneg.mpr hab), ?_⟩
  intro η hη hη1 f hf hs haway C D Λ hC hD hΛ hb
  let q : ℝ → ℂ := fun x => (smoothInverseSine (η/2) (half_pos hη) x : ℂ)
  have hq : ContDiff ℝ ∞ q :=
    Complex.ofRealCLM.contDiff.comp (smoothInverseSine_contDiff _ _)
  have hD0 : 0 ≤ D := (le_of_lt (inv_pos.mpr hη)).trans hD
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hqs : ∀ x ∈ tsupport f, (Real.sin x : ℂ)*q x = 1 := by
    intro x hx
    have hh := (smoothInverseSine_half_germ hη (haway x hx)).eq_of_nhds
    dsimp [q]
    exact_mod_cast (show Real.sin x * smoothInverseSine (η/2) (half_pos hη) x = 1 by
      simpa only [mul_comm] using hh)
  have hit := angularTransportIterate_contDiff hq hf n
  have hist : tsupport (angularTransportIterate q n f) ⊆ Icc a b :=
    (angularTransportIterate_support q f n).trans hs
  have hib : ∀ x, ‖angularTransportIterate q n f x‖ ≤ B*C*η⁻¹^n*D^n := by
    intro x
    by_cases hx : x ∈ tsupport f
    · have hbq : ∀ k ≤ n+0, ‖iteratedDeriv k q x‖ ≤ Q k * η⁻¹ * D^k := by
        intro k hk
        calc
          _ ≤ Q k * η⁻¹^(k+1) := hbQ k η hη hη1 x (haway x hx)
          _ = Q k * η⁻¹ * η⁻¹^k := by rw [pow_succ]; ring
          _ ≤ Q k * η⁻¹ * D^k := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hη)) hD k)
            (mul_nonneg (hQ k) (le_of_lt (inv_pos.mpr hη)))
      simpa only [iteratedDeriv_zero, Nat.add_zero] using
        angularTransportIterate_scaled_bound hq hf hQ hC (le_of_lt (inv_pos.mpr hη))
          hD0 n 0 x hbq (fun k hk => hb k (by simpa using hk) x hx)
    · rw [image_eq_zero_of_notMem_tsupport
        (fun hh => hx (angularTransportIterate_support q f n hh)), norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hB hC) (pow_nonneg (le_of_lt (inv_pos.mpr hη)) _))
        (pow_nonneg hD0 _)
  obtain ⟨φ,hφ⟩ := compact_smooth_to_schwartz hist hit
  have hsφ : tsupport (φ : ℝ → ℂ) ⊆ Icc a b := by simpa [hφ] using hist
  have hbφ : ∀ x, ‖iteratedDeriv 0 (φ : ℝ → ℂ) x‖ ≤ B*C*η⁻¹^n*D^n := by
    simpa [hφ] using hib
  have hL := compact_derivative_integral_bound φ hab hsφ 0 hbφ
  simp only [iteratedDeriv_zero] at hL
  have hφ' : ∀ x, φ x = angularTransportIterate q n f x := congrFun hφ
  simp only [hφ'] at hL
  have hi : ‖∫ x : ℝ, cosineOscillator Λ x * angularTransportIterate q n f x‖ ≤
      (B*C*η⁻¹^n*D^n)*(b-a) := by
    apply (norm_integral_le_integral_norm _).trans
    simpa only [norm_mul, cosineOscillator_norm, one_mul] using hL
  rw [angularTransportIterate_integral hq hf hc hqs Λ n, norm_mul, norm_pow, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛ] at hi
  have hh := (le_div_iff₀ (pow_pos hΛ n)).mpr (show
    ‖∫ x : ℝ, cosineOscillator Λ x * f x‖ * Λ^n ≤ (B*C*η⁻¹^n*D^n)*(b-a) by
      simpa only [mul_comm (Λ^n)] using hi)
  apply hh.trans_eq
  simp only [div_eq_mul_inv, mul_pow, mul_inv_rev, inv_pow]
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem complex_mul_derivative_scale {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {C B D E : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (j : ℕ) (x : ℝ)
    (hbf : ∀ k ≤ j, ‖iteratedDeriv k f x‖ ≤ C*D^k)
    (hbg : ∀ k ≤ j, ‖iteratedDeriv k g x‖ ≤ B*E^k) :
    ‖iteratedDeriv j (fun y => f y*g y) x‖ ≤ C*B*(D+E)^j := by
  have hf' : ContDiffAt ℝ j f x :=
    (hf.of_le (WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
  have hg' : ContDiffAt ℝ j g x :=
    (hg.of_le (WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
  rw [iteratedDeriv_fun_mul hf' hg', add_pow, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (j.choose k : ℝ) * (C*D^k) * (B*E^(j-k)) := by
      exact mul_le_mul_of_nonneg
        (mul_le_mul_of_nonneg le_rfl (hbf k hk') (Nat.cast_nonneg _)
          (mul_nonneg hC (pow_nonneg hD _)))
        (hbg (j-k) (Nat.sub_le _ _))
        (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        (mul_nonneg hB (pow_nonneg hE _))
    _ = _ := by ring
theorem selectedBinAmplitude_contDiff (δ : ℝ) (S : Finset ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (selectedBinAmplitude δ S f) :=
  (Complex.ofRealCLM.contDiff.comp
    (ContDiff.sum (fun k _ => periodicAngularBin_contDiff _ k))).mul hf
theorem selectedBinAmplitude_derivatives (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ, 0 < δ → δ ≤ 2*Real.pi → ∀ S : Finset ℕ,
    ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ∀ {C D : ℝ}, 0 ≤ C → 0 ≤ D →
    (∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ∀ j ≤ n, ∀ x, ‖iteratedDeriv j (selectedBinAmplitude δ S f) x‖ ≤
      A*C*(max D δ⁻¹)^j := by
  choose Q hQ hbQ using selectedAngularBins_scale_derivatives
  let B := ∑ j ∈ Finset.range (n+1), Q j
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => hQ j)
  refine ⟨B*2^n, by positivity, ?_⟩
  intro δ hδ hcap S f hf C D hC hD hb j hj x
  let g : ℝ → ℝ := fun θ => ∑ k ∈ S, periodicAngularBin (angularBinCount δ) k θ
  have hg : ContDiff ℝ ∞ g := ContDiff.sum (fun k _ => periodicAngularBin_contDiff _ k)
  have hbg : ∀ k ≤ j, ‖iteratedDeriv k (fun y => (g y : ℂ)) x‖ ≤ B*δ⁻¹^k := by
    intro k hk
    rw [iteratedDeriv_ofReal hg, Complex.norm_real]
    have hQB : Q k ≤ B := Finset.single_le_sum (fun l _ => hQ l)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans hj)))
    exact (hbQ k δ hδ hcap S x).trans
      (mul_le_mul_of_nonneg_right hQB (by positivity))
  have hm := complex_mul_derivative_scale (Complex.ofRealCLM.contDiff.comp hg) hf
    hB hC (inv_nonneg.mpr hδ.le) hD j x hbg (fun k hk => hb k (hk.trans hj) x)
  apply hm.trans
  have hscale : δ⁻¹+D ≤ 2*max D δ⁻¹ := by
    have h1 := le_max_left D δ⁻¹
    have h2 := le_max_right D δ⁻¹
    linarith
  calc
    _ ≤ B*C*(2*max D δ⁻¹)^j := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hscale j) (mul_nonneg hB hC)
    _ = (B*2^j)*C*(max D δ⁻¹)^j := by rw [mul_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hD.trans (le_max_left _ _)) _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) hB) hC
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
 theorem complex_pair_derivatives_upto {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {C B D : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (n : ℕ)
    (hbf : ∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k)
    (hbg : ∀ k ≤ n, ∀ x, ‖iteratedDeriv k g x‖ ≤ B*D^k) :
    ∀ j ≤ n, ∀ x, ‖iteratedDeriv j (fun y => f y*conj (g y)) x‖ ≤
      (C*B*2^n)*D^j := by
  intro j hj x
  have hbc : ∀ k ≤ j, ‖iteratedDeriv k (fun y => conj (g y)) x‖ ≤ B*D^k := by
    intro k hk
    rw [complex_iteratedDeriv_conj hg,Complex.norm_conj]
    exact hbg k (hk.trans hj) x
  apply (complex_mul_derivative_scale hf (Complex.conjCLE.contDiff.comp hg)
    hC hB hD hD j x (fun k hk => hbf k (hk.trans hj) x) hbc).trans
  calc
    _ = (C*B*2^j)*D^j := by rw [← two_mul,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hC hB))
      (pow_nonneg hD j)
 theorem uniform_actual_two_point_stationary {c sig T : ℝ}
    (hc : 0 < c) (hsig : 0 < sig) (K : ℕ) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L ≤ N, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Plane → ℂ) (x y : Plane),
    ‖h x‖ ≤ 1 → ‖h y‖ ≤ 1 →
    ∀ θ₀ Λ : ℝ, ((2:ℝ)^N)^(c*sig) ≤ Λ →
    sourceSymbolScale N sig L^2/Λ ≤ ((2:ℝ)^N)^(-c*sig) →
    let f := fun φ =>
      inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection φ) *
      conj (inheritedCircleSymbol S b k Q ρ m N lam sig J i h y (sourceUnitDirection φ))
    ‖(∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ (θ-θ₀)*f θ) -
      fullCircleStationaryExpansion Λ (fun θ => f (θ+θ₀)) n‖ ≤
      Λ^(-1/2:ℝ)*((2:ℝ)^N)^(-T) := by
  obtain ⟨n,hn⟩ := full_circle_stationary_power (T := T) hc hsig
  let q := 2*(n+1)+2
  obtain ⟨C,hC,N₁,h₁⟩ := uniform_actual_symbol_derivatives_upto hsig K q
  obtain ⟨N₂,h₂⟩ := hn (C*C*2^q) (by positivity)
  refine ⟨n,max N₁ N₂,?_⟩
  intro N hN ι inst S b k hcard hK L hLN hL Q hQ ρ m lam J i h x y hx hy θ₀ Λ hlower hratio
  let fx := fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection φ)
  let fy := fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h y (sourceUnitDirection φ)
  let f := fun φ => fx φ*conj (fy φ)
  have hfx : ContDiff ℝ ∞ fx := inheritedCircleSymbol_contDiff S b k Q hQ ρ m N lam sig J i h x
  have hfy : ContDiff ℝ ∞ fy := inheritedCircleSymbol_contDiff S b k Q hQ ρ m N lam sig J i h y
  have hf : ContDiff ℝ ∞ f := hfx.mul (Complex.conjCLE.contDiff.comp hfy)
  have hp : Function.Periodic f (2*Real.pi) := by
    intro θ
    have hpx : Function.Periodic fx (2*Real.pi) :=
      inheritedCircleSymbol_periodic S b k Q ρ m N lam sig J i h x
    have hpy : Function.Periodic fy (2*Real.pi) :=
      inheritedCircleSymbol_periodic S b k Q ρ m N lam sig J i h y
    change fx (θ+2*Real.pi)*conj (fy (θ+2*Real.pi)) = fx θ*conj (fy θ)
    rw [hpx,hpy]
  have hb := complex_pair_derivatives_upto hfx hfy hC hC (sourceSymbolScale_pos N sig L).le q
    (h₁ N ((le_max_left _ _).trans hN) S b k hcard hK L hL Q hQ ρ m lam J i h x hx)
    (h₁ N ((le_max_left _ _).trans hN) S b k hcard hK L hL Q hQ ρ m lam J i h y hy)
  have hfs : ContDiff ℝ ∞ (fun θ => f (θ+θ₀)) := hf.comp (contDiff_id.add contDiff_const)
  have hps : Function.Periodic (fun θ => f (θ+θ₀)) (2*Real.pi) := by
    intro θ
    change f (θ+2*Real.pi+θ₀) = f (θ+θ₀)
    rw [show θ+2*Real.pi+θ₀ = (θ+θ₀)+2*Real.pi by ring,hp]
  change ‖(∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ (θ-θ₀)*f θ) - _‖ ≤ _
  rw [rotated_circle_integral Λ θ₀ hp]
  apply h₂ N ((le_max_right _ _).trans hN) hfs hps (sourceSymbolScale_one_le N hsig.le L)
    hlower (sourceSymbolScale_upper N hsig.le hLN) hratio
  intro j hj θ
  rw [iteratedDeriv_comp_add_const]
  exact hb j hj _
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
 theorem uniform_actual_pair_derivatives {sig : ℝ} (hsig : 0 < sig) (K n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L : ℕ, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Plane → ℂ) (x y : Plane),
    ‖h x‖ ≤ 1 → ‖h y‖ ≤ 1 →
    let f := fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection φ) *
      conj (inheritedCircleSymbol S b k Q ρ m N lam sig J i h y (sourceUnitDirection φ))
    ContDiff ℝ ∞ f ∧ ∀ j ≤ n, ∀ θ, ‖iteratedDeriv j f θ‖ ≤ C*sourceSymbolScale N sig L^j := by
  obtain ⟨C,hC,N₀,h₀⟩ := uniform_actual_symbol_derivatives_upto hsig K n
  refine ⟨C*C*2^n,by positivity,N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ m lam J i h x y hx hy
  have hfx := inheritedCircleSymbol_contDiff S b k Q hQ ρ m N lam sig J i h x
  have hfy := inheritedCircleSymbol_contDiff S b k Q hQ ρ m N lam sig J i h y
  refine ⟨hfx.mul (Complex.conjCLE.contDiff.comp hfy),?_⟩
  exact complex_pair_derivatives_upto hfx hfy hC hC (sourceSymbolScale_pos N sig L).le n
    (h₀ N hN S b k hcard hK L hL Q hQ ρ m lam J i h x hx)
    (h₀ N hN S b k hcard hK L hL Q hQ ρ m lam J i h y hy)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem inheritedCircleSymbol_zero_assignment (S : Finset PolicyDescriptor)
    (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ)
    (lam sig : ℝ) (J i : ℕ) (x : Plane) (dir : UnitCircle) :
    inheritedCircleSymbol S id (fun _ => 0) Q ρ m N lam sig J i (fun _ => 1) x dir =
      (descriptorListMask Q ρ m N lam sig J i S x dir : ℂ) := by
  simp [inheritedCircleSymbol,inheritedMaskProduct,normalizedMaskFactor,
    descriptorAngleMask,descriptorListMask,sourceUnitDirection_sourceAngle]
namespace PositiveDistanceData
theorem pairMaskSymbol_radial (d : PositiveDistanceData) (z : Plane × Plane) :
    d.pairMaskSymbol z (sourceRadialUnit z.2 z.1) = (d.minimalMask z : ℂ) := by
  simp only [pairMaskSymbol,minimalMask,Complex.ofReal_mul]
theorem pairMaskSymbol_inherited (d : PositiveDistanceData) (z : Plane × Plane) (dir : UnitCircle) :
    let S := policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
    d.pairMaskSymbol z dir =
      inheritedCircleSymbol S id (fun _ => 0) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (fun _ => 1) z.1 dir *
      conj (inheritedCircleSymbol S id (fun _ => 0) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (fun _ => 1) z.2 dir) := by
  dsimp only
  rw [inheritedCircleSymbol_zero_assignment,inheritedCircleSymbol_zero_assignment]
  simp only [pairMaskSymbol,Complex.conj_ofReal]
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem policyDescriptor_real_length (A : ℕ → ℝ) {N q a t : ℕ}
    (hq : 0 < q) {d : PolicyDescriptor}
    (hd : d ∈ policyDescriptorList A N q a t) :
    2*(descriptorLength d:ℝ) ≤ (t:ℝ)-(a:ℝ) := by
  have h : (a:ℝ)+2*(descriptorLength d:ℝ) ≤ (t:ℝ) := by
    exact_mod_cast policyDescriptor_twice_length A hq hd
  linarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
namespace RootEndpointData
theorem symbol_zero (d : RootEndpointData) (N : ℕ) (sig : ℝ) (x : Plane) (dir : UnitCircle) :
    d.symbol N sig (fun _ => 0) (fun _ => 1) x dir = (d.mask N sig x dir : ℂ) :=
  inheritedCircleSymbol_zero_assignment _ _ _ _ _ _ _ _ _ _ _
theorem mask_bounds (d : RootEndpointData) (hQ : 0 < d.Q.side)
    (N : ℕ) (sig : ℝ) (x : Plane) (dir : UnitCircle) :
    0 ≤ d.mask N sig x dir ∧ d.mask N sig x dir ≤ 1 :=
  descriptorListMask_bounds _ hQ _ _ _ _ _ _ _ _ _ _
theorem mask_measurable (d : RootEndpointData) (N : ℕ) (sig : ℝ) :
    Measurable (fun z : Plane × UnitCircle => d.mask N sig z.1 z.2) :=
  measurable_descriptorListMask _ _ _ _ _ _ _ _ _
end RootEndpointData
theorem outerDescriptorList_length (m : ℝ → ℝ) {N q c : ℕ}
    (hq : 0 < q) {b : PolicyDescriptor} (hb : b ∈ outerDescriptorList m N q c) :
    descriptorLength b ≤ max c ((N-c)/2) := by
  obtain rfl | hb := Finset.mem_insert.mp hb
  · simp [descriptorLength]
  · exact (policyDescriptor_length_le_half _ hq hb).trans (le_max_right _ _)
theorem outerDescriptorList_half (m : ℝ → ℝ) {N q c : ℕ}
    (hq : 0 < q) (hc : 2*c ≤ N) {b : PolicyDescriptor}
    (hb : b ∈ outerDescriptorList m N q c) : descriptorLength b ≤ N/2 := by
  exact (outerDescriptorList_length m hq hb).trans (max_le (by omega) (by omega))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem uniform_root_pair_derivatives {sig : ℝ} (hsig : 0 < sig) (K n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ d e : RootEndpointData, 0 < d.Q.side → 0 < e.Q.side →
    d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    ∀ k l : PolicyDescriptor → ℕ, (∑ b ∈ d.S, k b) ≤ K → (∑ b ∈ e.S, l b) ≤ K →
    ∀ L : ℕ, (∀ b ∈ d.S, descriptorLength b ≤ L) →
    (∀ b ∈ e.S, descriptorLength b ≤ L) →
    ∀ (h g : Plane → ℂ) (x y : Plane), ‖h x‖ ≤ 1 → ‖g y‖ ≤ 1 →
    let f := fun θ => d.symbol N sig k h x (sourceUnitDirection θ) *
      conj (e.symbol N sig l g y (sourceUnitDirection θ))
    ContDiff ℝ ∞ f ∧ ∀ j ≤ n, ∀ θ, ‖iteratedDeriv j f θ‖ ≤ C*sourceSymbolScale N sig L^j := by
  obtain ⟨C,hC,N₀,h₀⟩ := uniform_actual_symbol_derivatives_upto hsig K n
  refine ⟨C*C*2^n,by positivity,N₀,?_⟩
  intro N hN d e hd he hc₁ hc₂ k l hk hl L hL₁ hL₂ h g x y hx hy
  have hf := inheritedCircleSymbol_contDiff d.S id k d.Q hd d.ρ d.mass N d.lam sig d.J d.i h x
  have hg := inheritedCircleSymbol_contDiff e.S id l e.Q he e.ρ e.mass N e.lam sig e.J e.i g y
  refine ⟨hf.mul (Complex.conjCLE.contDiff.comp hg),?_⟩
  exact complex_pair_derivatives_upto hf hg hC hC (sourceSymbolScale_pos N sig L).le n
    (h₀ N hN d.S id k hc₁ hk L hL₁ d.Q hd d.ρ d.mass d.lam d.J d.i h x hx)
    (h₀ N hN e.S id l hc₂ hl L hL₂ e.Q he e.ρ e.mass e.lam e.J e.i g y hy)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem rootPairSymbol_inherited (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) (dir : UnitCircle) :
    rootPairSymbol d e N sig z dir =
      d.symbol N sig (fun _ => 0) (fun _ => 1) z.1 dir *
      conj (e.symbol N sig (fun _ => 0) (fun _ => 1) z.2 dir) := by
  rw [RootEndpointData.symbol_zero,RootEndpointData.symbol_zero,Complex.conj_ofReal]
  rfl
theorem rootPairSymbol_radial (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) :
    rootPairSymbol d e N sig z (sourceRadialUnit z.2 z.1) = (rootPairMask d e N sig z : ℂ) := by
  simp only [rootPairSymbol,rootPairMask,Complex.ofReal_mul]
theorem rootPairMask_measurable (d e : RootEndpointData) (N : ℕ) (sig : ℝ) :
    Measurable (rootPairMask d e N sig) := by
  have h₁ := (d.mask_measurable N sig).comp
    (f := fun z : Plane × Plane => (z.1,sourceRadialUnit z.2 z.1))
    (measurable_fst.prodMk measurable_pairRadialUnit)
  have h₂ := (e.mask_measurable N sig).comp
    (f := fun z : Plane × Plane => (z.2,sourceRadialUnit z.2 z.1))
    (measurable_snd.prodMk measurable_pairRadialUnit)
  exact h₁.mul h₂
theorem rootPairMask_bounds (d e : RootEndpointData) (hd : 0 < d.Q.side) (he : 0 < e.Q.side)
    (N : ℕ) (sig : ℝ) (z : Plane × Plane) :
    0 ≤ rootPairMask d e N sig z ∧ rootPairMask d e N sig z ≤ 1 := by
  have h₁ := d.mask_bounds hd N sig z.1 (sourceRadialUnit z.2 z.1)
  have h₂ := e.mask_bounds he N sig z.2 (sourceRadialUnit z.2 z.1)
  exact ⟨mul_nonneg h₁.1 h₂.1,(mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2⟩
theorem rootSpatialWeight_measurable (d e : RootEndpointData) (N : ℕ) (sig : ℝ) :
    Measurable (rootSpatialWeight d e N sig) :=
  ((continuous_fst.dist continuous_snd).measurable.pow_const _).mul (rootPairMask_measurable d e N sig)
theorem rootSpatialWeight_nonneg (d e : RootEndpointData) (hd : 0 < d.Q.side) (he : 0 < e.Q.side)
    (N : ℕ) (sig : ℝ) (z : Plane × Plane) : 0 ≤ rootSpatialWeight d e N sig z :=
  mul_nonneg (Real.rpow_nonneg dist_nonneg _) (rootPairMask_bounds d e hd he N sig z).1
theorem rootSpatialWeight_le (d e : RootEndpointData) (hd : 0 < d.Q.side) (he : 0 < e.Q.side)
    (N : ℕ) (sig : ℝ) {δ : ℝ} (hδ : 0 < δ) {z : Plane × Plane} (hz : δ ≤ dist z.1 z.2) :
    rootSpatialWeight d e N sig z ≤ δ^(-(1/2:ℝ)) := by
  apply (mul_le_of_le_one_right (Real.rpow_nonneg dist_nonneg _)
    (rootPairMask_bounds d e hd he N sig z).2).trans
  exact Real.rpow_le_rpow_of_nonpos hδ hz (by norm_num)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
 theorem sourceSymbolScale_dyadic (N : ℕ) (sig : ℝ) (L : ℕ) :
    sourceSymbolScale N sig L =
      max ((2:ℝ)^((N:ℝ)*sig)) ((2:ℝ)^((L:ℝ)-49*(N:ℝ)*sig)) := by
  unfold sourceSymbolScale
  rw [mul_max_of_nonneg _ _ (by positivity),mul_one]
  congr 1
  · exact (Real.rpow_natCast_mul (by norm_num) N sig).symm
  · rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast]
    rw [← mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
 theorem sourceSymbolScale_far_square {sig L₀ : ℝ} (hsig : 0 ≤ sig)
    (N L : ℕ) (hL : (L:ℝ) ≤ L₀) (hL₀ : 10*sig*(N:ℝ) ≤ L₀) :
    sourceSymbolScale N sig L^2 ≤ (2:ℝ)^(2*L₀)*((2:ℝ)^N)^(-18*sig) := by
  have hn : 0 ≤ (N:ℝ)*sig := mul_nonneg (Nat.cast_nonneg _) hsig
  have hbase : sourceSymbolScale N sig L ≤ (2:ℝ)^(L₀-9*(N:ℝ)*sig) := by
    rw [sourceSymbolScale_dyadic]
    apply max_le
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      nlinarith
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      nlinarith
  apply (pow_le_pow_left₀ (sourceSymbolScale_pos N sig L).le hbase 2).trans_eq
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring
 theorem actual_far_stationary_slack {sig L₀ Λ : ℝ} (hsig : 0 ≤ sig)
    (N L : ℕ) (hL : (L:ℝ) ≤ L₀) (hL₀ : 10*sig*(N:ℝ) ≤ L₀)
    (hΛ : (2:ℝ)^(2*L₀) ≤ Λ) :
    ((2:ℝ)^N)^(18*sig) ≤ Λ ∧
      sourceSymbolScale N sig L^2/Λ ≤ ((2:ℝ)^N)^(-18*sig) := by
  have hΛpos : 0 < Λ := (by positivity : (0:ℝ) < (2:ℝ)^(2*L₀)).trans_le hΛ
  refine ⟨?_,(div_le_iff₀ hΛpos).mpr ?_⟩
  · apply le_trans _ hΛ
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    nlinarith [mul_nonneg (Nat.cast_nonneg N) hsig]
  · exact (sourceSymbolScale_far_square hsig N L hL hL₀).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hΛ (by positivity : 0 ≤ ((2:ℝ)^N)^(-18*sig)))
 theorem far_bump_frequency {v h L₀ d s : ℝ} (hv : v-h = 2*L₀)
    (hd : 4*(2:ℝ)^(-h) ≤ d) (hs : 1/4 ≤ s) :
    (2:ℝ)^(2*L₀) ≤ (2:ℝ)^v*s*d := by
  have hdpos : 0 < d := (by positivity : 0 < 4*(2:ℝ)^(-h)).trans_le hd
  calc
    _ = (2:ℝ)^v*(1/4)*(4*(2:ℝ)^(-h)) := by
      rw [← hv,sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hd
      (by positivity) (by positivity)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem root_symbol_scale_square {sig : ℝ} (hsig : 0 ≤ sig) (hsmall : sig ≤ 1/4)
    (N L : ℕ) (hL : 2*L ≤ N) :
    sourceSymbolScale N sig L^2 ≤ ((2:ℝ)^N)^(1-2*sig) := by
  have hL' : 2*(L:ℝ) ≤ (N:ℝ) := by exact_mod_cast hL
  have hn := Nat.cast_nonneg (α := ℝ) N
  have hns := mul_nonneg hn hsig
  have hbase : sourceSymbolScale N sig L ≤ (2:ℝ)^((N:ℝ)*(1/2-sig)) := by
    rw [sourceSymbolScale_dyadic]
    apply max_le <;> apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    · nlinarith [mul_nonneg hn (sub_nonneg.mpr hsmall)]
    · nlinarith
  apply (pow_le_pow_left₀ (sourceSymbolScale_pos N sig L).le hbase 2).trans_eq
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring
theorem root_frequency_lower {sig δ : ℝ} (hsig : 0 < sig) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r d : ℝ,
    (2:ℝ)^((N:ℝ)-1) ≤ r → δ ≤ d →
    ((2:ℝ)^N)^(1-sig) ≤ r*d := by
  obtain ⟨N₀,h₀⟩ := fixed_constant_absorbed hsig (2/δ)
  refine ⟨N₀,?_⟩
  intro N hN r d hr hd
  have hconst := (div_le_iff₀ hδ).mp (h₀ N hN)
  have hprod : (2:ℝ)^N/2*δ ≤ r*d := by
    have hr' : (2:ℝ)^N/2 ≤ r := by
      simpa [Real.rpow_sub (by norm_num : (0:ℝ) < 2)] using hr
    exact mul_le_mul hr' hd hδ.le ((by positivity : 0 < (2:ℝ)^N/2).trans_le hr').le
  apply le_trans _ hprod
  have hp : 0 < ((2:ℝ)^N)^sig := by positivity
  rw [Real.rpow_sub (by positivity : (0:ℝ) < (2:ℝ)^N),Real.rpow_one]
  apply (div_le_iff₀ hp).mpr
  have hh := mul_le_mul_of_nonneg_left hconst (by positivity : 0 ≤ (2:ℝ)^N/2)
  nlinarith
theorem root_stationary_slack {sig δ : ℝ} (hsig : 0 < sig) (hsmall : sig ≤ 1/4)
    (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L : ℕ, 2*L ≤ N → ∀ r d : ℝ,
    (2:ℝ)^((N:ℝ)-1) ≤ r → δ ≤ d →
    ((2:ℝ)^N)^sig ≤ r*d ∧
    sourceSymbolScale N sig L^2/(r*d) ≤ ((2:ℝ)^N)^(-sig) := by
  obtain ⟨N₀,h₀⟩ := root_frequency_lower hsig hδ
  refine ⟨N₀,?_⟩
  intro N hN L hL r d hr hd
  have hΛ := h₀ N hN r d hr hd
  have hΛpos : 0 < r*d := (by positivity : 0 < ((2:ℝ)^N)^(1-sig)).trans_le hΛ
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hR (by linarith : sig ≤ 1-sig)).trans hΛ,?_⟩
  apply (div_le_iff₀ hΛpos).mpr
  calc
    _ ≤ ((2:ℝ)^N)^(1-2*sig) := root_symbol_scale_square hsig.le hsmall N L hL
    _ = ((2:ℝ)^N)^(-sig)*((2:ℝ)^N)^(1-sig) := by
      rw [← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hΛ (by positivity)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
 theorem sourceArcLength_integral_period {F : UnitCircle → ℂ}
    (hF : AEStronglyMeasurable F sourceArcLength) :
    (∫ ω, F ω ∂sourceArcLength) = ∫ θ in (-Real.pi)..Real.pi, F (sourceUnitDirection θ) := by
  have he : (∫ ω, F ω ∂sourceArcLength) = ∫ θ in (0:ℝ)..2*Real.pi, F (sourceUnitDirection θ) := by
    rw [sourceArcLength,integral_map continuous_sourceUnitDirection.measurable.aemeasurable hF]
    exact (intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)).symm
  rw [he]
  have hp : Function.Periodic (fun θ => F (sourceUnitDirection θ)) (2*Real.pi) :=
    fun θ => congrArg F (sourceUnitDirection_periodic θ)
  have hh := hp.intervalIntegral_add_eq 0 (-Real.pi)
  have he' : -Real.pi+2*Real.pi = Real.pi := by ring
  simpa only [zero_add,he'] using hh
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff Topology
 theorem circleAngularBin_comp (n j : ℕ) (θ : ℝ) :
    circleAngularBin n j (sourceUnitDirection θ) = periodicAngularBin n j θ :=
  periodic_sourceAngle (periodicAngularBin_periodic n j) θ
 theorem circleAngularBin_continuous (n j : ℕ) : Continuous (circleAngularBin n j) := by
  let A := Icc (-Real.pi) Real.pi
  let : CompactSpace A := isCompact_iff_compactSpace.mp (show IsCompact A from isCompact_Icc)
  let f : A → UnitCircle := fun θ => sourceUnitDirection θ
  have hf : Continuous f := continuous_sourceUnitDirection.comp continuous_subtype_val
  have hs : Function.Surjective f := by
    intro dir
    refine ⟨⟨sourceAngle dir, (Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩,
      sourceUnitDirection_sourceAngle dir⟩
  apply (hf.isClosedMap.isQuotientMap hf hs).continuous_iff.mpr
  have he : circleAngularBin n j ∘ f = fun θ : A => periodicAngularBin n j θ := by
    funext θ
    exact circleAngularBin_comp n j θ
  rw [he]
  exact (periodicAngularBin_contDiff n j).continuous.comp continuous_subtype_val
 theorem circleAngularBin_partition {n : ℕ} (hn : 0 < n) (dir : UnitCircle) :
    ∑ j ∈ Finset.range n, circleAngularBin n j dir = 1 :=
  periodicAngularBin_partition hn (sourceAngle dir)
 theorem circleAngularBin_bounds (n j : ℕ) (dir : UnitCircle) :
    0 ≤ circleAngularBin n j dir ∧ circleAngularBin n j dir ≤ 1 :=
  periodicAngularBin_bounds n j (sourceAngle dir)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
namespace AngularDifferentialExpr
theorem cost_nonneg (p : AngularDifferentialExpr) : 0 ≤ p.cost := by
  induction p with
  | term c k => exact norm_nonneg c
  | add p q hp hq => exact add_nonneg hp hq
  | comp p q hp hq => exact mul_nonneg hp hq
theorem smooth_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
theorem apply_contDiff (p : AngularDifferentialExpr) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (p.apply f) := by
  induction p generalizing f with
  | term c k => exact contDiff_const.mul (smooth_iteratedDeriv hf k)
  | add p q hp hq => exact (hp hf).add (hq hf)
  | comp p q hp hq => exact hp (hq hf)
theorem iteratedDeriv_iterated (m k : ℕ) (f : ℝ → ℂ) :
    iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m+k) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
theorem sum_apply (ps : List AngularDifferentialExpr) (f : ℝ → ℂ) (x : ℝ) :
    (sum ps).apply f x = (ps.map (fun p => p.apply f x)).sum := by
  induction ps with
  | nil => simp [sum, apply]
  | cons p ps ih => simp [sum, apply, ih]
theorem sum_order_le (ps : List AngularDifferentialExpr) (n : ℕ)
    (h : ∀ p ∈ ps, p.order ≤ n) : (sum ps).order ≤ n := by
  induction ps with
  | nil => exact Nat.zero_le n
  | cons p ps ih =>
    exact max_le (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))
end AngularDifferentialExpr
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
theorem angularFiniteSum_apply {α : Type} (s : Finset α)
    (p : α → AngularDifferentialExpr) (f : ℝ → ℂ) (x : ℝ) :
    (angularFiniteSum s p).apply f x = ∑ a ∈ s, (p a).apply f x := by
  simp [angularFiniteSum, AngularDifferentialExpr.sum_apply, List.map_map,
    Finset.sum_map_toList, Function.comp_def]
theorem angularFiniteSum_order {α : Type} (s : Finset α)
    (p : α → AngularDifferentialExpr) (n : ℕ) (h : ∀ a ∈ s, (p a).order ≤ n) :
    (angularFiniteSum s p).order ≤ n := by
  apply AngularDifferentialExpr.sum_order_le
  intro q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  exact h a (Finset.mem_toList.mp ha)
theorem stationaryLeadingConstant_ne_zero : stationaryLeadingConstant ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
  · exact Complex.exp_ne_zero _
theorem stationaryJetExpr_order (n : ℕ) : (stationaryJetExpr n).order ≤ n := by
  apply angularFiniteSum_order
  intro k hk
  apply angularFiniteSum_order
  intro c _
  exact stationaryJet_order hk c
theorem stationaryJetExpr_apply (n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    (stationaryJetExpr n).apply f x = stationaryJet n (fun u => f (u+x)) := by
  simp only [stationaryJetExpr, angularFiniteSum_apply, AngularDifferentialExpr.apply,
    stationaryJet, iteratedDeriv_comp_add_const, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring
theorem directStationaryExpr_order (j : ℕ) : (directStationaryExpr j).order ≤ 2*j := by
  simpa [directStationaryExpr, AngularDifferentialExpr.order] using stationaryJetExpr_order (2*j)
theorem directStationaryExpr_apply (j : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    (directStationaryExpr j).apply f x = directStationaryOperator j f x := by
  simp [directStationaryExpr, AngularDifferentialExpr.apply, stationaryJetExpr_apply,
    directStationaryOperator, stationaryLeadingConstant]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
namespace AngularDifferentialExpr
theorem smooth_finite {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (m : ℕ) (x : ℝ) :
    ContDiffAt ℝ m f x :=
  (hf.of_le (WithTop.coe_le_coe.mpr (show (m:ℕ∞) ≤ ⊤ from le_top))).contDiffAt
theorem derivative_bound (p : AngularDifferentialExpr) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D)
    (m : ℕ) (x : ℝ)
    (hb : ∀ k ≤ m+p.order, ‖iteratedDeriv k f x‖ ≤ C*D^k) :
    ‖iteratedDeriv m (p.apply f) x‖ ≤ p.cost * (C*D^(m+p.order)) := by
  induction p generalizing f C m with
  | term c k =>
    simp only [apply, cost, order, iteratedDeriv_const_mul_field, iteratedDeriv_iterated,
      norm_mul]
    exact mul_le_mul_of_nonneg_left (hb (m+k) le_rfl) (norm_nonneg c)
  | add p q hp hq =>
    have hpord : m+p.order ≤ m+max p.order q.order := Nat.add_le_add_left (le_max_left _ _) _
    have hqord : m+q.order ≤ m+max p.order q.order := Nat.add_le_add_left (le_max_right _ _) _
    have hp' := hp hf hC m (fun k hk => hb k (hk.trans hpord))
    have hq' := hq hf hC m (fun k hk => hb k (hk.trans hqord))
    change ‖iteratedDeriv m (fun y => p.apply f y + q.apply f y) x‖ ≤ _
    rw [iteratedDeriv_fun_add (smooth_finite (p.apply_contDiff hf) m x)
      (smooth_finite (q.apply_contDiff hf) m x)]
    apply (norm_add_le _ _).trans
    calc
      _ ≤ p.cost * (C*D^(m+max p.order q.order)) +
          q.cost * (C*D^(m+max p.order q.order)) := add_le_add
        (hp'.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hpord) hC) p.cost_nonneg))
        (hq'.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hqord) hC) q.cost_nonneg))
      _ = _ := by simp only [cost, order]; ring
  | comp p q hp hq =>
    have hCq : 0 ≤ q.cost*C*D^q.order := by
      exact mul_nonneg (mul_nonneg q.cost_nonneg hC) (pow_nonneg (zero_le_one.trans hD) _)
    have hbq : ∀ k ≤ m+p.order,
        ‖iteratedDeriv k (q.apply f) x‖ ≤ (q.cost*C*D^q.order)*D^k := by
      intro k hk
      have h := hq hf hC k (fun l hl => hb l (by
        simp only [order]; omega))
      apply h.trans_eq
      rw [pow_add]
      ring
    have h := hp (q.apply_contDiff hf) hCq m hbq
    apply h.trans_eq
    simp only [cost, order, pow_add]
    ring
theorem derivative_bound_of_order_le (p : AngularDifferentialExpr) {n : ℕ}
    (hn : p.order ≤ n) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (m : ℕ) (x : ℝ)
    (hb : ∀ k ≤ m+n, ‖iteratedDeriv k f x‖ ≤ C*D^k) :
    ‖iteratedDeriv m (p.apply f) x‖ ≤ p.cost * (C*D^(m+n)) := by
  have hm := Nat.add_le_add_left hn m
  exact (p.derivative_bound hf hC hD m x (fun k hk => hb k (hk.trans hm))).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hm) hC) p.cost_nonneg)
theorem iteratedDeriv_tsupport (k : ℕ) (f : ℝ → ℂ) :
    tsupport (iteratedDeriv k f) ⊆ tsupport f := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
theorem apply_tsupport (p : AngularDifferentialExpr) (f : ℝ → ℂ) :
    tsupport (p.apply f) ⊆ tsupport f := by
  induction p generalizing f with
  | term c k => exact tsupport_mul_subset_right.trans (iteratedDeriv_tsupport k f)
  | add p q hp hq => exact (tsupport_add (p.apply f) (q.apply f)).trans (Set.union_subset (hp f) (hq f))
  | comp p q hp hq => exact (hp (q.apply f)).trans (hq f)
end AngularDifferentialExpr
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
theorem inverseStationaryExpr_order (n : ℕ) : (inverseStationaryExpr n).order ≤ 2*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [inverseStationaryExpr, AngularDifferentialExpr.order]
    | succ n =>
      simp only [inverseStationaryExpr, AngularDifferentialExpr.order, zero_add]
      apply angularFiniteSum_order
      intro k hk
      have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
      have hi := ih (n-k) (by omega)
      have hd := directStationaryExpr_order (k+1)
      change (directStationaryExpr (k+1)).order + (inverseStationaryExpr (n-k)).order ≤ _
      omega
theorem inverseStationaryOperator_contDiff (n : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (inverseStationaryOperator n f) :=
  (inverseStationaryExpr n).apply_contDiff hf
theorem inverseStationaryOperator_zero (f : ℝ → ℂ) (x : ℝ) :
    inverseStationaryOperator 0 f x = stationaryLeadingConstant⁻¹ * f x := by
  simp [inverseStationaryOperator, inverseStationaryExpr, AngularDifferentialExpr.apply]
theorem inverseStationaryOperator_succ (n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    inverseStationaryOperator (n+1) f x = -stationaryLeadingConstant⁻¹ *
      ∑ k ∈ Finset.range (n+1),
        directStationaryOperator (k+1) (inverseStationaryOperator (n-k) f) x := by
  simp only [inverseStationaryOperator, inverseStationaryExpr, AngularDifferentialExpr.apply,
    iteratedDeriv_zero, angularFiniteSum_apply, directStationaryExpr_apply]
theorem inverseStationaryOperator_derivative_bound (n m : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (x : ℝ)
    (hb : ∀ k ≤ m+2*n, ‖iteratedDeriv k f x‖ ≤ C*D^k) :
    ‖iteratedDeriv m (inverseStationaryOperator n f) x‖ ≤
      (inverseStationaryExpr n).cost * (C*D^(m+2*n)) :=
  (inverseStationaryExpr n).derivative_bound_of_order_le
    (inverseStationaryExpr_order n) hf hC hD m x hb
theorem inverseStationaryOperator_cancellation_zero {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    directStationaryOperator 0 (inverseStationaryOperator 0 f) x = f x := by
  rw [directStationaryOperator_zero (inverseStationaryOperator_contDiff 0 hf),
    inverseStationaryOperator_zero]
  change stationaryLeadingConstant * (stationaryLeadingConstant⁻¹ * f x) = f x
  rw [← mul_assoc, mul_inv_cancel₀ stationaryLeadingConstant_ne_zero, one_mul]
theorem inverseStationaryOperator_cancellation_succ (n : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    directStationaryOperator 0 (inverseStationaryOperator (n+1) f) x +
      (∑ k ∈ Finset.range (n+1),
        directStationaryOperator (k+1) (inverseStationaryOperator (n-k) f) x) = 0 := by
  rw [directStationaryOperator_zero (inverseStationaryOperator_contDiff (n+1) hf),
    inverseStationaryOperator_succ]
  change stationaryLeadingConstant * (-stationaryLeadingConstant⁻¹ * _) + _ = 0
  rw [← mul_assoc, mul_neg, mul_inv_cancel₀ stationaryLeadingConstant_ne_zero]
  ring
theorem inverseStationaryOperator_cancellation (n : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (∑ h ∈ Finset.range (n+1),
      directStationaryOperator h (inverseStationaryOperator (n-h) f) x) =
        if n = 0 then f x else 0 := by
  cases n with
  | zero => simpa using inverseStationaryOperator_cancellation_zero hf x
  | succ n =>
    rw [Finset.sum_range_succ']
    simpa [Nat.succ_sub_succ_eq_sub, add_comm] using
      inverseStationaryOperator_cancellation_succ n hf x
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology ComplexConjugate
 theorem stationaryJet_congr {f g : ℝ → ℂ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    stationaryJet n f = stationaryJet n g := by
  unfold stationaryJet
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [Filter.EventuallyEq.iteratedDeriv_eq c.length h]
 theorem stationaryJet_zero_germ {f : ℝ → ℂ} (h : f =ᶠ[𝓝 0] (fun _ => 0)) (n : ℕ) :
    stationaryJet n f = 0 := by
  rw [stationaryJet_congr h]
  simp [stationaryJet]
 theorem directStationaryOperator_congr {f g : ℝ → ℂ} {θ : ℝ}
    (h : f =ᶠ[𝓝 θ] g) (j : ℕ) : directStationaryOperator j f θ = directStationaryOperator j g θ := by
  have ht : Filter.Tendsto (fun u : ℝ => u+θ) (𝓝 0) (𝓝 θ) := by
    simpa only [ContinuousAt, zero_add] using (show Continuous (fun u : ℝ => u+θ) from
      continuous_id.add continuous_const).continuousAt (x := (0:ℝ))
  have he : (fun u => f (u+θ)) =ᶠ[𝓝 0] (fun u => g (u+θ)) := h.comp_tendsto ht
  unfold directStationaryOperator
  rw [stationaryJet_congr he]
 theorem stationaryDerivativeExpansion_zero_germ {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (h : f =ᶠ[𝓝 0] (fun _ => 0)) (n : ℕ) (Λ : ℝ) : stationaryDerivativeExpansion f n Λ = 0 := by
  unfold stationaryDerivativeExpansion
  apply Finset.sum_eq_zero
  intro k _
  rw [stationaryAmplitude_jet (2*k) hf,stationaryJet_zero_germ h]
  simp
 theorem fullCircleStationaryExpansion_one_sided {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (h : f =ᶠ[𝓝 Real.pi] (fun _ => 0)) (n : ℕ) (Λ : ℝ) :
    fullCircleStationaryExpansion Λ f n =
      Complex.exp (Complex.I*(Λ:ℂ))*(fresnelCoefficient (Λ/2)*stationaryDerivativeExpansion f n Λ) := by
  have ht : Filter.Tendsto (fun u : ℝ => u+Real.pi) (𝓝 0) (𝓝 Real.pi) := by
    simpa only [ContinuousAt, zero_add] using (show Continuous (fun u : ℝ => u+Real.pi) from
      continuous_id.add continuous_const).continuousAt (x := (0:ℝ))
  have he : (fun u => conj (f (u+Real.pi))) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [h.comp_tendsto ht] with u hu
    simp only [Function.comp_apply] at hu
    simp [hu]
  have hfs : ContDiff ℝ ∞ (fun u => conj (f (u+Real.pi))) :=
    Complex.conjCLE.contDiff.comp (hf.comp (contDiff_id.add contDiff_const))
  simp only [fullCircleStationaryExpansion,stationaryDerivativeExpansion_zero_germ hfs he,
    mul_zero,map_zero,add_zero]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
theorem AngularDifferentialExpr.apply_shift (p : AngularDifferentialExpr)
    (f : ℝ → ℂ) (a : ℝ) :
    p.apply (fun x => f (x+a)) = fun x => p.apply f (x+a) := by
  induction p generalizing f with
  | term c k => simp [apply, iteratedDeriv_comp_add_const]
  | add p q hp hq => simp [apply, hp, hq]
  | comp p q hp hq => simp only [apply, hq, hp]
theorem AngularDifferentialExpr.apply_periodic (p : AngularDifferentialExpr)
    {f : ℝ → ℂ} {a : ℝ} (hf : Function.Periodic f a) :
    Function.Periodic (p.apply f) a := by
  have he : (fun x => f (x+a)) = f := funext hf
  have h := p.apply_shift f a
  rw [he] at h
  intro x
  exact (congrFun h x).symm
theorem complex_product_derivative_bound {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {A B D : ℝ}
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hD : 0 ≤ D) (m : ℕ) (x : ℝ)
    (hfb : ∀ k ≤ m, ‖iteratedDeriv k f x‖ ≤ A*D^k)
    (hgb : ∀ k ≤ m, ‖iteratedDeriv k g x‖ ≤ B*D^k) :
    ‖iteratedDeriv m (fun y => f y*g y) x‖ ≤ 2^m*A*B*D^m := by
  rw [iteratedDeriv_fun_mul (AngularDifferentialExpr.smooth_finite hf m x)
    (AngularDifferentialExpr.smooth_finite hg m x)]
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*(A*D^k)*(B*D^(m-k)) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ≤ m := by have := Finset.mem_range.mp hk; omega
      simp only [norm_mul, Complex.norm_natCast]
      gcongr
      · exact hfb k hk'
      · exact hgb (m-k) (Nat.sub_le _ _)
    _ = A*B*(D+D)^m := by
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [← two_mul, mul_pow]; ring
theorem cutoff_inverse_derivative_bound (j K : ℕ) {ψ f : ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f) {P C D : ℝ}
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hbψ : ∀ k ≤ K, ∀ x, ‖iteratedDeriv k ψ x‖ ≤ P)
    (hbf : ∀ k ≤ K+2*j, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) :
    ∀ m ≤ K, ∀ x, ‖iteratedDeriv m
      (fun y => ψ y * inverseStationaryOperator j f y) x‖ ≤
        (2^K*P*(inverseStationaryExpr j).cost*C*D^(2*j))*D^m := by
  intro m hm x
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hCj : 0 ≤ (inverseStationaryExpr j).cost*C*D^(2*j) :=
    mul_nonneg (mul_nonneg (AngularDifferentialExpr.cost_nonneg _) hC) (pow_nonneg hD0 _)
  have h := complex_product_derivative_bound hψ (inverseStationaryOperator_contDiff j hf)
    hP hCj hD0 m x
    (fun k hk => (hbψ k (hk.trans hm) x).trans (by
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hD : 1 ≤ D^k) hP))
    (fun k hk => (inverseStationaryOperator_derivative_bound j k hf hC hD x
      (fun l hl => hbf l (by omega) x)).trans_eq (by rw [pow_add]; ring))
  apply h.trans
  calc
    _ ≤ 2^K*P*((inverseStationaryExpr j).cost*C*D^(2*j))*D^m := by
      gcongr
      norm_num
    _ = _ := by ring
theorem cutoff_inverse_jets (j h : ℕ) {ψ f : ℝ → ℂ} {x : ℝ}
    (hψ : ψ =ᶠ[𝓝 x] (fun _ => 1)) :
    directStationaryOperator h (fun y => ψ y*inverseStationaryOperator j f y) x =
      directStationaryOperator h (inverseStationaryOperator j f) x := by
  apply directStationaryOperator_congr
  filter_upwards [hψ] with y hy
  simp [hy]
theorem cutoff_inverse_opposite (j : ℕ) {ψ f : ℝ → ℂ}
    (hψ : ψ =ᶠ[𝓝 Real.pi] (fun _ => 0)) :
    (fun y => ψ y*inverseStationaryOperator j f y) =ᶠ[𝓝 Real.pi] (fun _ => 0) := by
  filter_upwards [hψ] with y hy
  simp [hy]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
theorem cutoff_inverse_expansion_eq (q j : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    {ψ f : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f)
    (hψ₀ : ψ =ᶠ[𝓝 0] (fun _ => 1)) (hψπ : ψ =ᶠ[𝓝 Real.pi] (fun _ => 0)) :
    fullCircleStationaryExpansion Λ (fun y => ψ y*inverseStationaryOperator j f y) q =
      inverseDirectExpansion q j Λ f := by
  have hs := hψ.mul (inverseStationaryOperator_contDiff j hf)
  rw [fullCircleStationaryExpansion_one_sided hs (cutoff_inverse_opposite j hψπ),
    stationary_expansion_direct_operators hΛ hs]
  unfold inverseDirectExpansion
  rw [mul_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro h _
  rw [cutoff_inverse_jets j h hψ₀]
theorem cutoff_inverse_raw_remainder (q j M : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ {ψ f : ℝ → ℂ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ f →
    Function.Periodic ψ (2*Real.pi) → Function.Periodic f (2*Real.pi) →
    ψ =ᶠ[𝓝 0] (fun _ => 1) → ψ =ᶠ[𝓝 Real.pi] (fun _ => 0) →
    ∀ {P C D Λ : ℝ}, 0 ≤ P → 0 ≤ C → 1 ≤ D → 0 < Λ →
    (∀ k ≤ max (2*(q+1)+2) M, ∀ x, ‖iteratedDeriv k ψ x‖ ≤ P) →
    (∀ k ≤ max (2*(q+1)+2) M + 2*j, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖(∫ θ in (-Real.pi)..Real.pi,
        cosineOscillator Λ θ * (ψ θ * inverseStationaryOperator j f θ)) -
          inverseDirectExpansion q j Λ f‖ ≤
      Λ^(-1/2:ℝ)*A*P*C*D^(2*j+2)*(D^2/Λ)^(q+1) +
        B*P*C*D^(2*j+M)/Λ^M := by
  obtain ⟨A,B,hA,hB,hbound⟩ := full_circle_stationary_expansion q M
  let K := max (2*(q+1)+2) M
  let V : ℝ := 2^K*(inverseStationaryExpr j).cost
  have hV : 0 ≤ V := mul_nonneg (by positivity) (AngularDifferentialExpr.cost_nonneg _)
  refine ⟨Real.sqrt (2*Real.pi)*((2*Real.pi^2)^(q+1)/(q.factorial:ℝ))*A*V,
    B*V, by positivity, mul_nonneg hB hV, ?_⟩
  intro ψ f hψ hf hpψ hpf hψ₀ hψπ P C D Λ hP hC hD hΛ hbψ hbf
  have hs := hψ.mul (inverseStationaryOperator_contDiff j hf)
  have hp : Function.Periodic (fun y => ψ y*inverseStationaryOperator j f y) (2*Real.pi) :=
    hpψ.mul ((inverseStationaryExpr j).apply_periodic hpf)
  have hb := cutoff_inverse_derivative_bound j K hψ hf hP hC hD hbψ hbf
  have hCj : 0 ≤ 2^K*P*(inverseStationaryExpr j).cost*C*D^(2*j) := by
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hP)
        (AngularDifferentialExpr.cost_nonneg _)) hC
    · exact pow_nonneg (zero_le_one.trans hD) _
  have h := hbound hs hp hΛ hCj hD hb
  rw [cutoff_inverse_expansion_eq q j hΛ hψ hf hψ₀ hψπ] at h
  apply h.trans_eq
  rw [mul_assoc, stationary_remainder_factor, quadratic_scale_half hΛ]
  dsimp [V]
  simp only [pow_add]
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem stationary_half_cancel {Λ : ℝ} (hΛ : 0 < Λ) :
    Λ^(1/2:ℝ)*Λ^(-1/2:ℝ) = 1 := by
  rw [← Real.rpow_add hΛ]
  norm_num
theorem inverse_local_remainder_factor (q j : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    (A P C D : ℝ) :
    (Λ^(1/2:ℝ)*(Λ⁻¹)^j) *
      (Λ^(-1/2:ℝ)*A*P*C*D^(2*j+2)*(D^2/Λ)^(q+1)) =
        A*P*C*D^2*(D^2/Λ)^(q+1+j) := by
  calc
    _ = (Λ^(1/2:ℝ)*Λ^(-1/2:ℝ)) *
        (A*P*C*D^2*((Λ⁻¹)^j*D^(2*j))*(D^2/Λ)^(q+1)) := by
      rw [pow_add D (2*j) 2]; ring
    _ = A*P*C*D^2*(D^2/Λ)^(q+1+j) := by
      rw [stationary_half_cancel hΛ]
      simp only [div_pow, pow_add, pow_mul]
      ring
theorem inverse_nonstationary_remainder_factor (j J : ℕ) (Λ B P C D : ℝ) :
    (Λ^(1/2:ℝ)*(Λ⁻¹)^j) * (B*P*C*D^(2*j+2*J)/Λ^(2*J)) =
      B*P*C*(D^2/Λ)^j*(D^2/Λ)^J*(Λ^(1/2:ℝ)*(Λ^J)⁻¹) := by
  simp only [div_pow, pow_add, pow_mul]
  ring
theorem inverse_nonstationary_remainder_bound (j J : ℕ) (hJ : 1 ≤ J)
    {Λ B P C D : ℝ} (hΛ : 1 ≤ Λ) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hC : 0 ≤ C) (hD : 1 ≤ D) (hratio : D^2/Λ ≤ 1) :
    (Λ^(1/2:ℝ)*(Λ⁻¹)^j) * (B*P*C*D^(2*j+2*J)/Λ^(2*J)) ≤
      B*P*C*D^2*(D^2/Λ)^J := by
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hr0 : 0 ≤ D^2/Λ := by positivity
  have hrj : (D^2/Λ)^j ≤ 1 := pow_le_one₀ hr0 hratio
  have hh : Λ^(1/2:ℝ)*(Λ^J)⁻¹ ≤ 1 := by
    calc
      _ ≤ Λ^(1/2:ℝ)*Λ^(-1/2:ℝ) :=
        mul_le_mul_of_nonneg_left (angular_even_decay_half hΛ hJ) (by positivity)
      _ = 1 := stationary_half_cancel hΛp
  have hD2 : 1 ≤ D^2 := one_le_pow₀ hD
  rw [inverse_nonstationary_remainder_factor]
  calc
    _ ≤ B*P*C*1*(D^2/Λ)^J*1 := by gcongr
    _ ≤ B*P*C*D^2*(D^2/Λ)^J := by
      simp only [mul_one]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hD2) (by positivity)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
theorem inverseStationaryWeight_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (j : ℕ) :
    0 ≤ inverseStationaryWeight Λ j := by
  unfold inverseStationaryWeight
  positivity
theorem cutoff_inverse_weighted_remainder (n j : ℕ) (hj : j ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ {ψ f : ℝ → ℂ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ f →
    Function.Periodic ψ (2*Real.pi) → Function.Periodic f (2*Real.pi) →
    ψ =ᶠ[𝓝 0] (fun _ => 1) → ψ =ᶠ[𝓝 Real.pi] (fun _ => 0) →
    ∀ {P C D Λ : ℝ}, 0 ≤ P → 0 ≤ C → 1 ≤ D → 1 ≤ Λ → D^2/Λ ≤ 1 →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k ψ x‖ ≤ P) →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖(inverseStationaryWeight Λ j:ℂ) *
      ((∫ θ in (-Real.pi)..Real.pi,
        cosineOscillator Λ θ * (ψ θ * inverseStationaryOperator j f θ)) -
          inverseDirectExpansion (n-j) j Λ f)‖ ≤
        A*P*C*D^2*(D^2/Λ)^(n+1) := by
  obtain ⟨A,B,hA,hB,hh⟩ := cutoff_inverse_raw_remainder (n-j) j (2*(n+1))
  refine ⟨A+B, add_nonneg hA hB, ?_⟩
  intro ψ f hψ hf hpψ hpf hψ₀ hψπ P C D Λ hP hC hD hΛ hr hbψ hbf
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hk : max (2*(n-j+1)+2) (2*(n+1)) + 2*j ≤ 4*(n+1)+2 := by omega
  have h := hh hψ hf hpψ hpf hψ₀ hψπ hP hC hD hΛp
    (fun k hk' => hbψ k (by omega)) (fun k hk' => hbf k (hk'.trans hk))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inverseStationaryWeight_nonneg hΛp.le j)]
  apply (mul_le_mul_of_nonneg_left h (inverseStationaryWeight_nonneg hΛp.le j)).trans
  rw [mul_add]
  change (Λ^(1/2:ℝ)*(Λ⁻¹)^j) * _ + (Λ^(1/2:ℝ)*(Λ⁻¹)^j) * _ ≤ _
  rw [inverse_local_remainder_factor _ _ hΛp]
  have he : n-j+1+j = n+1 := by omega
  rw [he]
  have hn := inverse_nonstationary_remainder_bound j (n+1) (by omega)
    hΛ hB hP hC hD hr
  calc
    _ ≤ A*P*C*D^2*(D^2/Λ)^(n+1) + B*P*C*D^2*(D^2/Λ)^(n+1) :=
      add_le_add (le_refl _) hn
    _ = _ := by ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
theorem inverseStationaryOperator_cancellation_reverse (n : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (∑ j ∈ Finset.range (n+1),
      directStationaryOperator (n-j) (inverseStationaryOperator j f) x) =
        if n = 0 then f x else 0 := by
  rw [← inverseStationaryOperator_cancellation n hf x,
    ← Finset.sum_range_reflect (fun h =>
      directStationaryOperator h (inverseStationaryOperator (n-h) f) x) (n+1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
  simp [Nat.sub_sub_self hj']
theorem inverseStationaryOperator_triangle_reverse (n : ℕ) (z : ℂ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (∑ j ∈ Finset.range (n+1), ∑ h ∈ Finset.range (n+1-j),
      z^(j+h) * directStationaryOperator h (inverseStationaryOperator j f) x) = f x := by
  rw [← Finset.sum_range_diag_flip]
  have he : ∀ k ∈ Finset.range (n+1),
      (∑ j ∈ Finset.range (k+1),
        z^(j+(k-j)) * directStationaryOperator (k-j) (inverseStationaryOperator j f) x) =
          z^k * (if k = 0 then f x else 0) := by
    intro k hk
    rw [← inverseStationaryOperator_cancellation_reverse k hf x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ k := by have := Finset.mem_range.mp hj; omega
    rw [Nat.add_sub_of_le hj']
  rw [Finset.sum_congr rfl he]
  simp
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
theorem inverseCircleIntegral_weighted (n : ℕ) (Λ : ℝ) (ψ f : ℝ → ℂ) :
    inverseCircleIntegral n Λ ψ f =
      ∑ j ∈ Finset.range (n+1), (inverseStationaryWeight Λ j:ℂ) *
        ∫ θ in (-Real.pi)..Real.pi,
          cosineOscillator Λ θ * (ψ θ * inverseStationaryOperator j f θ) := by
  simp [inverseCircleIntegral, inverseStationaryWeight, Finset.mul_sum, mul_assoc]
theorem weighted_inverse_expansions_cancel (n : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    (∑ j ∈ Finset.range (n+1), (inverseStationaryWeight Λ j:ℂ) *
      inverseDirectExpansion (n-j) j Λ f) = Complex.exp (Complex.I*(Λ:ℂ))*f 0 := by
  have hhalf : ((Λ^(1/2:ℝ):ℝ):ℂ)*((Λ^(-1/2:ℝ):ℝ):ℂ) = 1 := by
    exact_mod_cast stationary_half_cancel hΛ
  conv_rhs => rw [← inverseStationaryOperator_triangle_reverse n ((Λ⁻¹:ℝ):ℂ) hf 0]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : n-j+1 = n+1-j := by omega
  simp only [inverseStationaryWeight, Complex.ofReal_mul, Complex.ofReal_pow,
    inverseDirectExpansion, he]
  calc
    _ = Complex.exp (Complex.I*(Λ:ℂ)) *
        (((Λ^(1/2:ℝ):ℝ):ℂ)*((Λ^(-1/2:ℝ):ℝ):ℂ)) *
          (((Λ⁻¹:ℝ):ℂ)^j * ∑ h ∈ Finset.range (n+1-j),
            ((Λ⁻¹:ℝ):ℂ)^h * directStationaryOperator h (inverseStationaryOperator j f) 0) := by ring
    _ = _ := by simp only [hhalf, mul_one, Finset.mul_sum, pow_add, mul_assoc]
theorem inverse_circle_ratio_remainder (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ {ψ f : ℝ → ℂ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ f →
    Function.Periodic ψ (2*Real.pi) → Function.Periodic f (2*Real.pi) →
    ψ =ᶠ[𝓝 0] (fun _ => 1) → ψ =ᶠ[𝓝 Real.pi] (fun _ => 0) →
    ∀ {P C D Λ : ℝ}, 0 ≤ P → 0 ≤ C → 1 ≤ D → 1 ≤ Λ → D^2/Λ ≤ 1 →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k ψ x‖ ≤ P) →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖inverseCircleIntegral n Λ ψ f - Complex.exp (Complex.I*(Λ:ℂ))*f 0‖ ≤
      A*P*C*D^2*(D^2/Λ)^(n+1) := by
  choose A hA hbound using fun j : ℕ =>
    cutoff_inverse_weighted_remainder n (min j n) (min_le_right _ _)
  refine ⟨∑ j ∈ Finset.range (n+1), A j, Finset.sum_nonneg (fun j _ => hA j), ?_⟩
  intro ψ f hψ hf hpψ hpf hψ₀ hψπ P C D Λ hP hC hD hΛ hr hbψ hbf
  rw [inverseCircleIntegral_weighted,
    ← weighted_inverse_expansions_cancel n (zero_lt_one.trans_le hΛ) hf,
    ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), A j*P*C*D^2*(D^2/Λ)^(n+1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simpa only [min_eq_left hj'] using
        hbound j hψ hf hpψ hpf hψ₀ hψπ hP hC hD hΛ hr hbψ hbf
    _ = _ := by simp only [Finset.sum_mul]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
theorem inverse_circle_stationary_power {c sig T : ℝ} (hc : 0 < c) (hsig : 0 < sig) :
    ∃ n : ℕ, ∀ P C : ℝ, 0 ≤ P → 0 ≤ C → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ψ f : ℝ → ℂ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ f →
    Function.Periodic ψ (2*Real.pi) → Function.Periodic f (2*Real.pi) →
    ψ =ᶠ[𝓝 0] (fun _ => 1) → ψ =ᶠ[𝓝 Real.pi] (fun _ => 0) →
    ∀ {D Λ : ℝ}, 1 ≤ D → ((2:ℝ)^N)^(c*sig) ≤ Λ →
    D ≤ ((2:ℝ)^N)^(1+sig) → D^2/Λ ≤ ((2:ℝ)^N)^(-c*sig) →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k ψ x‖ ≤ P) →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖Complex.exp (Complex.I*(Λ:ℂ))*f 0 - inverseCircleIntegral n Λ ψ f‖ ≤
      ((2:ℝ)^N)^(-T) := by
  have hcs : 0 < c*sig := mul_pos hc hsig
  obtain ⟨n, hn⟩ := exists_nat_gt ((T+3+2*sig)/(c*sig))
  have hn' : T+3+2*sig < (n:ℝ)*(c*sig) := (div_lt_iff₀ hcs).mp hn
  have hexp : 2+2*sig-c*sig*((n+1:ℕ):ℝ) ≤ -T-1 := by push_cast; nlinarith
  obtain ⟨A,hA,hbound⟩ := inverse_circle_ratio_remainder n
  refine ⟨n, ?_⟩
  intro P C hP hC
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed (by norm_num : (0:ℝ)<1) (A*P*C)
  refine ⟨N₀, ?_⟩
  intro N hN ψ f hψ hf hpψ hpf hψ₀ hψπ D Λ hD hlower hupper hratio hbψ hbf
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hRp : 0 < (2:ℝ)^N := by positivity
  have hΛ : 1 ≤ Λ := (Real.one_le_rpow hR hcs.le).trans hlower
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hr : D^2/Λ ≤ 1 := hratio.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hR (by nlinarith))
  have hpow : D^2*(D^2/Λ)^(n+1) ≤ ((2:ℝ)^N)^(-T-1) :=
    (stationary_slack_power hR (zero_le_one.trans hD) hΛp hupper hratio (n+1)).trans
      (Real.rpow_le_rpow_of_exponent_le hR hexp)
  have hconst : A*P*C ≤ (2:ℝ)^N := by simpa using hN₀ N hN
  rw [norm_sub_rev]
  apply (hbound hψ hf hpψ hpf hψ₀ hψπ hP hC hD hΛ hr hbψ hbf).trans
  calc
    _ = (A*P*C)*(D^2*(D^2/Λ)^(n+1)) := by ring
    _ ≤ (2:ℝ)^N*((2:ℝ)^N)^(-T-1) :=
      mul_le_mul hconst hpow (by positivity) hRp.le
    _ = _ := by
      conv_lhs => arg 1; rw [← Real.rpow_one ((2:ℝ)^N)]
      rw [← Real.rpow_add hRp]
      congr 1
      ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
theorem rotatedInverseCircleIntegral_eq (n : ℕ) (Λ θ₀ : ℝ) {ψ f : ℝ → ℂ}
    (hpψ : Function.Periodic ψ (2*Real.pi)) (hpf : Function.Periodic f (2*Real.pi)) :
    rotatedInverseCircleIntegral n Λ θ₀ ψ f =
      inverseCircleIntegral n Λ (fun θ => ψ (θ+θ₀)) (fun θ => f (θ+θ₀)) := by
  unfold rotatedInverseCircleIntegral inverseCircleIntegral
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hp : Function.Periodic (fun θ => ψ θ * inverseStationaryOperator j f θ) (2*Real.pi) :=
    hpψ.mul ((inverseStationaryExpr j).apply_periodic hpf)
  rw [rotated_circle_integral Λ θ₀ hp]
  simp only [inverseStationaryOperator, AngularDifferentialExpr.apply_shift]
theorem shifted_periodic {f : ℝ → ℂ} {a : ℝ} (hf : Function.Periodic f a) (b : ℝ) :
    Function.Periodic (fun x => f (x+b)) a := by
  intro x
  change f (x+a+b) = f (x+b)
  rw [show x+a+b = (x+b)+a by ring, hf]
theorem shifted_germ {f g : ℝ → ℂ} {a b : ℝ} (h : f =ᶠ[𝓝 (a+b)] g) :
    (fun x => f (x+b)) =ᶠ[𝓝 a] (fun x => g (x+b)) := by
  exact h.comp_tendsto
    ((show Continuous (fun x : ℝ => x+b) from continuous_id.add continuous_const).continuousAt)
theorem rotated_inverse_circle_power {c sig T : ℝ} (hc : 0 < c) (hsig : 0 < sig) :
    ∃ n : ℕ, ∀ P C : ℝ, 0 ≤ P → 0 ≤ C → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ψ f : ℝ → ℂ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ f →
    Function.Periodic ψ (2*Real.pi) → Function.Periodic f (2*Real.pi) →
    ∀ θ₀ : ℝ, ψ =ᶠ[𝓝 θ₀] (fun _ => 1) → ψ =ᶠ[𝓝 (θ₀+Real.pi)] (fun _ => 0) →
    ∀ {D Λ : ℝ}, 1 ≤ D → ((2:ℝ)^N)^(c*sig) ≤ Λ →
    D ≤ ((2:ℝ)^N)^(1+sig) → D^2/Λ ≤ ((2:ℝ)^N)^(-c*sig) →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k ψ x‖ ≤ P) →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖Complex.exp (Complex.I*(Λ:ℂ))*f θ₀ - rotatedInverseCircleIntegral n Λ θ₀ ψ f‖ ≤
      ((2:ℝ)^N)^(-T) := by
  obtain ⟨n,hn⟩ := inverse_circle_stationary_power (T := T) hc hsig
  refine ⟨n, ?_⟩
  intro P C hP hC
  obtain ⟨N₀,hN₀⟩ := hn P C hP hC
  refine ⟨N₀, ?_⟩
  intro N hN ψ f hψ hf hpψ hpf θ₀ hψ₀ hψπ D Λ hD hlower hupper hratio hbψ hbf
  have hzero : (fun θ => ψ (θ+θ₀)) =ᶠ[𝓝 0] (fun _ => 1) :=
    shifted_germ (a := 0) (b := θ₀) (f := ψ) (g := fun _ => 1) (by simpa using hψ₀)
  have hpi : (fun θ => ψ (θ+θ₀)) =ᶠ[𝓝 Real.pi] (fun _ => 0) :=
    shifted_germ (a := Real.pi) (b := θ₀) (f := ψ) (g := fun _ => 0)
      (by simpa only [add_comm] using hψπ)
  rw [rotatedInverseCircleIntegral_eq n Λ θ₀ hpψ hpf]
  simpa only [zero_add] using hN₀ N hN
    (ψ := fun θ => ψ (θ+θ₀)) (f := fun θ => f (θ+θ₀))
    (hψ.comp (contDiff_id.add contDiff_const)) (hf.comp (contDiff_id.add contDiff_const))
    (shifted_periodic hpψ θ₀) (shifted_periodic hpf θ₀) hzero hpi
    hD hlower hupper hratio
    (fun k hk x => by rw [iteratedDeriv_comp_add_const]; exact hbψ k hk _)
    (fun k hk x => by rw [iteratedDeriv_comp_add_const]; exact hbf k hk _)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
theorem periodic_sourceAngle_complex {f : ℝ → ℂ}
    (hf : Function.Periodic f (2*Real.pi)) (θ : ℝ) :
    f (sourceAngle (sourceUnitDirection θ)) = f θ := by
  rw [sourceAngle_sourceUnitDirection]
  have he := Complex.arg_cos_add_sin_mul_I_sub θ
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin] at he
  rw [sub_eq_iff_eq_add] at he
  rw [he]
  have hp := hf.int_mul ⌊(Real.pi-θ)/(2*Real.pi)⌋
  simpa only [mul_comm, add_comm] using hp θ
theorem inverseCircleOperator_comp (j : ℕ) (b : UnitCircle → ℂ) (θ : ℝ) :
    inverseCircleOperator j b (sourceUnitDirection θ) =
      inverseStationaryOperator j (fun φ => b (sourceUnitDirection φ)) θ := by
  have hp : Function.Periodic (fun φ => b (sourceUnitDirection φ)) (2*Real.pi) :=
    fun φ => congrArg b (sourceUnitDirection_periodic φ)
  exact periodic_sourceAngle_complex ((inverseStationaryExpr j).apply_periodic hp) θ
theorem circle_measurable_of_angular {b : UnitCircle → ℂ}
    (hb : Continuous (fun θ => b (sourceUnitDirection θ))) : Measurable b := by
  have he : b = (fun θ => b (sourceUnitDirection θ)) ∘ sourceAngle := by
    funext dir
    simp [sourceUnitDirection_sourceAngle]
  rw [he]
  exact hb.measurable.comp measurable_sourceAngle
theorem inverseCircleOperator_measurable (j : ℕ) {b : UnitCircle → ℂ}
    (hb : ContDiff ℝ ∞ (fun θ => b (sourceUnitDirection θ))) :
    Measurable (inverseCircleOperator j b) :=
  (inverseStationaryOperator_contDiff j hb).continuous.measurable.comp measurable_sourceAngle
theorem sourceInverseCircleIntegral_eq (n : ℕ) (r θ₀ : ℝ) {Δ : Plane}
    (hΔ : Δ = ‖Δ‖ • sourceDirection θ₀) {ψ b : UnitCircle → ℂ}
    (hψ : Continuous (fun θ => ψ (sourceUnitDirection θ)))
    (hb : ContDiff ℝ ∞ (fun θ => b (sourceUnitDirection θ))) :
    sourceInverseCircleIntegral n r Δ ψ b =
      rotatedInverseCircleIntegral n (r*‖Δ‖) θ₀
        (fun θ => ψ (sourceUnitDirection θ)) (fun θ => b (sourceUnitDirection θ)) := by
  unfold sourceInverseCircleIntegral rotatedInverseCircleIntegral
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hmeas : Measurable (fun dir : UnitCircle =>
      Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (dir:Plane) Δ:ℂ)) *
        (ψ dir * inverseCircleOperator j b dir)) := by
    apply Measurable.mul
    · fun_prop
    · exact (circle_measurable_of_angular hψ).mul (inverseCircleOperator_measurable j hb)
  rw [sourceArcLength_integral_period hmeas.aestronglyMeasurable]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [inverseCircleOperator_comp]
  congr 1
  have he : inner ℝ (sourceDirection θ) Δ = ‖Δ‖*Real.cos (θ-θ₀) := by
    calc
      _ = inner ℝ (sourceDirection θ) (‖Δ‖ • sourceDirection θ₀) :=
        congrArg (inner ℝ (sourceDirection θ)) hΔ
      _ = _ := by rw [inner_smul_right, inner_sourceDirection]
  change Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (sourceDirection θ) Δ:ℂ)) = _
  rw [he]
  simp only [cosineOscillator, Complex.ofReal_mul]
  congr 1
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff Topology
theorem inactiveAngularLabels_separation (n : ℕ) (e : UnitCircle) (radius : ℝ)
    {j : ℕ} (hj : j ∈ inactiveAngularLabels n e radius)
    {dir : UnitCircle} (hd : dir ∈ tsupport (circleAngularBin n j)) :
    radius ≤ dist e dir := by
  classical
  exact le_of_not_gt (fun hh => (Finset.mem_filter.mp hj).2 ⟨dir,hd,hh⟩)
theorem inactive_angular_sum_support (n : ℕ) (e : UnitCircle) (radius : ℝ) :
    tsupport (fun θ => ∑ j ∈ inactiveAngularLabels n e radius, periodicAngularBin n j θ) ⊆
      {θ | radius ≤ dist e (sourceUnitDirection θ)} := by
  apply closure_minimal
  · intro θ hθ
    by_contra hh
    apply hθ
    apply Finset.sum_eq_zero
    intro j hj
    by_contra hj0
    have hmem : sourceUnitDirection θ ∈ tsupport (circleAngularBin n j) := by
      apply subset_closure
      simpa only [Function.mem_support, circleAngularBin_comp] using hj0
    exact hh (inactiveAngularLabels_separation n e radius hj hmem)
  · exact isClosed_le continuous_const (continuous_const.dist continuous_sourceUnitDirection)
theorem sine_separation_of_forward_chord {θ φ δ : ℝ} (hδ : 0 ≤ δ)
    (hcos : 0 ≤ Real.cos (θ-φ))
    (hd : 2*δ ≤ dist (sourceUnitDirection θ) (sourceUnitDirection φ)) :
    δ ≤ |Real.sin (θ-φ)| := by
  have he := sourceUnitDirection_dist_sq θ φ
  have htrig := Real.sin_sq_add_cos_sq (θ-φ)
  have hc := Real.cos_le_one (θ-φ)
  have hsq := sq_le_sq₀ (by positivity : 0 ≤ 2*δ) dist_nonneg |>.mpr hd
  have hprod : 0 ≤ Real.cos (θ-φ)*(1-Real.cos (θ-φ)) := mul_nonneg hcos (sub_nonneg.mpr hc)
  have habs := sq_abs (Real.sin (θ-φ))
  nlinarith [abs_nonneg (Real.sin (θ-φ))]
theorem inactive_bin_sine_separation {δ φ : ℝ} (hδ : 0 < δ) (e : UnitCircle)
    (hmove : dist (sourceUnitDirection φ) e ≤ δ) {w f : ℝ → ℂ}
    (hcone : ∀ θ ∈ tsupport w, 0 ≤ Real.cos (θ-φ))
    {θ : ℝ}
    (hθ : θ ∈ tsupport (fun y => w y * selectedBinAmplitude δ
      (inactiveAngularLabels (angularBinCount δ) e (3*δ)) f y)) :
    δ ≤ |Real.sin (θ-φ)| := by
  have hw : θ ∈ tsupport w := tsupport_mul_subset_left hθ
  have hs : θ ∈ tsupport (fun y => ∑ j ∈ inactiveAngularLabels (angularBinCount δ) e (3*δ),
      periodicAngularBin (angularBinCount δ) j y) := by
    have hb := tsupport_mul_subset_left (tsupport_mul_subset_right hθ)
    apply closure_minimal (s := Function.support (fun y =>
      ((∑ j ∈ inactiveAngularLabels (angularBinCount δ) e (3*δ),
        periodicAngularBin (angularBinCount δ) j y : ℝ) : ℂ)))
      (fun y hy => subset_closure (by simpa only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using hy))
      isClosed_closure hb
  have hsep := inactive_angular_sum_support (angularBinCount δ) e (3*δ) hs
  have hchord := excluded_direction_separation (δ := δ) (ε := δ) (K := 3) hmove hsep
  apply sine_separation_of_forward_chord hδ.le (hcone θ hw)
  rw [dist_comm] at hchord
  linarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem sourceCircleRotate_integral (axis : ℝ) {F : UnitCircle → ℂ} (hF : Measurable F) :
    (∫ dir, F (sourceCircleRotate axis dir) ∂sourceArcLength) = ∫ dir, F dir ∂sourceArcLength := by
  change (∫ dir, (F ∘ sourceCircleRotate axis) dir ∂sourceArcLength) = _
  rw [sourceArcLength_integral_period
    (hF.comp (sourceCircleRotate_isometry axis).continuous.measurable).aestronglyMeasurable,
    sourceArcLength_integral_period hF.aestronglyMeasurable]
  simp only [Function.comp_def, sourceCircleRotate_comp]
  rw [intervalIntegral.integral_comp_add_right (fun θ => F (sourceUnitDirection θ))]
  have hp : Function.Periodic (fun θ => F (sourceUnitDirection θ)) (2*Real.pi) :=
    fun θ => congrArg F (sourceUnitDirection_periodic θ)
  have hh := hp.intervalIntegral_add_eq (-Real.pi+axis) (-Real.pi)
  convert hh using 1 <;> congr 1 <;> ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
theorem DyadicSquare.dist_center_le_three_quarters (Q : DyadicSquare)
    (hQ : 0 ≤ Q.side) {x : Plane} (hx : x ∈ Q.carrier) :
    dist x Q.center ≤ 3/4*Q.side := by
  have h0 : |x 0 - Q.center 0| ≤ Q.side/2 := by
    simp only [DyadicSquare.center, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    apply abs_le.mpr
    constructor <;> linarith [hx.1, hx.2.1]
  have h1 : |x 1 - Q.center 1| ≤ Q.side/2 := by
    simp only [DyadicSquare.center, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
    apply abs_le.mpr
    constructor <;> linarith [hx.2.2.1, hx.2.2.2]
  have hs := EuclideanSpace.dist_sq_eq x Q.center
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs] at hs
  have hs0 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Q.side/2)).mpr h0
  have hs1 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Q.side/2)).mpr h1
  rw [sq_abs] at hs0 hs1
  nlinarith [sq_nonneg Q.side, dist_nonneg (x := x) (y := Q.center)]
theorem strong_separation_direction_chord (P Q : DyadicSquare)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {s : ℝ}
    (hp : P.side ≤ s) (hq : Q.side ≤ s)
    (hl : 100*s ≤ dist P.center Q.center)
    {x y : Plane} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    dist (sourceRadialUnit y x) (sourceRadialUnit Q.center P.center) ≤ 1/32 := by
  have hs : 0 < s := hP.trans_le hp
  have hc : P.center ≠ Q.center := dist_pos.mp ((by positivity : 0 < 100*s).trans_le hl)
  have hx' := P.dist_center_le_three_quarters hP.le hx
  have hy' := Q.dist_center_le_three_quarters hQ.le hy
  have ht := dist_triangle P.center x Q.center
  have ht' := dist_triangle x y Q.center
  rw [dist_comm P.center x] at ht
  have hdist : 96*s ≤ dist x y := by linarith
  have hxy : x ≠ y := dist_pos.mp ((by positivity : 0 < 96*s).trans_le hdist)
  have he := endpoint_direction_dist_le (x := y) (y := x)
    (c := Q.center) (d := P.center) hxy hc
  rw [dist_comm y x] at he
  apply he.trans
  apply (div_le_iff₀ (dist_pos.mpr hxy)).mpr
  linarith
theorem small_chord_principal_angle {φ : ℝ} (hφ : |φ| ≤ Real.pi)
    (hd : dist (sourceUnitDirection φ) (sourceUnitDirection 0) ≤ 1/32) :
    |φ| ≤ 1/20 := by
  have he := sourceUnitDirection_dist_sq φ 0
  simp only [sub_zero] at he
  have hd2 := (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1/32)).mpr hd
  have hc := Real.cos_le_one_sub_mul_cos_sq hφ
  have hm := mul_le_mul_of_nonneg_left hc (sq_nonneg Real.pi)
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hid : Real.pi^2 * (1-2/Real.pi^2*φ^2) = Real.pi^2-2*φ^2 := by
    field_simp
  rw [hid] at hm
  have hc0 : 0 ≤ 1-Real.cos φ := sub_nonneg.mpr (Real.cos_le_one φ)
  have hpi : Real.pi^2 ≤ (16/5:ℝ)^2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hb := mul_le_mul_of_nonneg_left (show 1-Real.cos φ ≤ (1:ℝ)/2048 by nlinarith) (sq_nonneg Real.pi)
  have ha := sq_abs φ
  nlinarith [abs_nonneg φ]
theorem strong_separation_parent_angle (P Q : DyadicSquare)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {s : ℝ}
    (hp : P.side ≤ s) (hq : Q.side ≤ s)
    (hl : 100*s ≤ dist P.center Q.center)
    {x y : Plane} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    ∃ φ : ℝ, |φ| ≤ 1/20 ∧
      sourceUnitDirection φ = sourceCircleRotate (-sourceParentAxis P Q) (sourceRadialUnit y x) ∧
      x-y = ‖x-y‖ • sourceDirection (φ+sourceParentAxis P Q) := by
  let axis := sourceParentAxis P Q
  let e := sourceRadialUnit Q.center P.center
  let dir := sourceCircleRotate (-axis) (sourceRadialUnit y x)
  let φ := sourceAngle dir
  have hφdir : sourceUnitDirection φ = dir := sourceUnitDirection_sourceAngle dir
  have hzero : sourceCircleRotate (-axis) e = sourceUnitDirection 0 := by
    change sourceUnitDirection (sourceAngle e + -sourceAngle e) = _
    rw [add_neg_cancel]
  have hchord := strong_separation_direction_chord P Q hP hQ hp hq hl hx hy
  have hd : dist (sourceUnitDirection φ) (sourceUnitDirection 0) ≤ 1/32 := by
    rw [hφdir, ← hzero, sourceCircleRotate_dist]
    exact hchord
  have hφpi : |φ| ≤ Real.pi := by
    exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  refine ⟨φ, small_chord_principal_angle hφpi hd, hφdir, ?_⟩
  have hrot := congrArg (sourceCircleRotate axis) hφdir
  simp only [dir, sourceCircleRotate_comp, sourceCircleRotate_add,
    neg_add_cancel, sourceCircleRotate_zero] at hrot
  have hv := congrArg (fun d : UnitCircle => (d : Plane)) hrot
  change sourceDirection (φ+axis) = sourceRadialVector y x at hv
  have hs : 0 < s := hP.trans_le hp
  have hx' := P.dist_le hP.le hx (P.center_mem hP)
  have hy' := Q.dist_le hQ.le hy (Q.center_mem hQ)
  have ht := dist_triangle P.center x Q.center
  have ht' := dist_triangle x y Q.center
  rw [dist_comm P.center x] at ht
  have hdist : 0 < dist x y := by linarith
  have hxy : x ≠ y := dist_pos.mp hdist
  rw [hv, sourceRadialVector, if_neg hxy, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)), one_smul]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
theorem uniform_parent_cell_geometry {sig : ℝ} (hsig : 0 < sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a p : ℝ, ∀ X Y P Q : DyadicSquare,
    0 < X.side → 0 < Y.side → 0 < P.side → 0 < Q.side →
    X.side ≤ (2:ℝ)^(-a) → Y.side ≤ (2:ℝ)^(-a) →
    P.side ≤ (2:ℝ)^(-p) → Q.side ≤ (2:ℝ)^(-p) →
    P.carrier ⊆ X.carrier → Q.carrier ⊆ Y.carrier →
    100*(2:ℝ)^(-a) ≤ dist X.center Y.center →
    dist X.center Y.center ≤ 2000*(2:ℝ)^(-a) →
    ∀ x ∈ P.carrier, ∀ y ∈ Q.carrier, ∃ φ : ℝ,
      |φ| ≤ 1/20 ∧
      dist (sourceUnitDirection φ) (sourceCenteredCellDirection X Y P Q) ≤
        graphUncappedAngularScale N sig (p-a) ∧
      x-y = ‖x-y‖ • sourceDirection (φ+sourceParentAxis X Y) := by
  obtain ⟨N₀, hN₀⟩ := dyadic_direction_within_graph_scale (c := 96) (s := 1)
    hsig (by norm_num) (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N hN a p X Y P Q hX hY hP hQ hXa hYa hPp hQp hPX hQY hlo hhi x hx y hy
  obtain ⟨φ,hφ,he,hΔ⟩ := strong_separation_parent_angle X Y hX hY hXa hYa hlo (hPX hx) (hQY hy)
  have hd := dyadic_strong_separation_endpoints X Y hX hY hXa hYa hlo hhi (hPX hx) (hQY hy)
  have hcent := dyadic_strong_separation_endpoints X Y hX hY hXa hYa hlo hhi
    (hPX (P.center_mem hP)) (hQY (Q.center_mem hQ))
  have hc : P.center ≠ Q.center := dist_pos.mp
    ((by positivity : 0 < 96*(2:ℝ)^(-a)).trans_le hcent.1)
  have hmove := hN₀ N hN a p Q P hQ hP
    (by simpa only [one_mul] using hQp) (by simpa only [one_mul] using hPp)
    y hy x hx (by simpa only [dist_comm] using hd.1) hc
  refine ⟨φ,hφ,?_,hΔ⟩
  rw [he, sourceCenteredCellDirection, sourceCircleRotate_dist]
  exact hmove
theorem uniform_parent_cell_geometry_frequency {sig : ℝ} (hsig : 0 < sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a p v : ℝ, ∀ X Y P Q : DyadicSquare,
    0 < X.side → 0 < Y.side → 0 < P.side → 0 < Q.side →
    X.side ≤ (2:ℝ)^(-a) → Y.side ≤ (2:ℝ)^(-a) →
    P.side ≤ (2:ℝ)^(-p) → Q.side ≤ (2:ℝ)^(-p) →
    P.carrier ⊆ X.carrier → Q.carrier ⊆ Y.carrier →
    100*(2:ℝ)^(-a) ≤ dist X.center Y.center →
    dist X.center Y.center ≤ 2000*(2:ℝ)^(-a) →
    ∀ Ψ : ℝ → ℝ, (∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4) →
    ∀ r : ℝ, Ψ (r/(2:ℝ)^v) ≠ 0 →
    ∀ x ∈ P.carrier, ∀ y ∈ Q.carrier, ∃ φ : ℝ,
      |φ| ≤ 1/20 ∧
      dist (sourceUnitDirection φ) (sourceCenteredCellDirection X Y P Q) ≤
        graphUncappedAngularScale N sig (p-a) ∧
      x-y = ‖x-y‖ • sourceDirection (φ+sourceParentAxis X Y) ∧
      24*(2:ℝ)^((p-a)+(v-p)) ≤ r*‖x-y‖ ∧
      r*‖x-y‖ ≤ 8016*(2:ℝ)^(v-a) := by
  obtain ⟨N₀,hN₀⟩ := uniform_parent_cell_geometry hsig
  refine ⟨N₀,?_⟩
  intro N hN a p v X Y P Q hX hY hP hQ hXa hYa hPp hQp hPX hQY hlo hhi Ψ hΨ r hr x hx y hy
  obtain ⟨φ,hφ,he,hΔ⟩ := hN₀ N hN a p X Y P Q hX hY hP hQ hXa hYa hPp hQp
    hPX hQY hlo hhi x hx y hy
  have hf := source_strong_separation_frequency X Y hX hY a v hXa hYa hlo hhi Ψ hΨ
    (hPX hx) (hQY hy) hr
  refine ⟨φ,hφ,he,hΔ,?_,hf.2.2.2⟩
  simpa only [show p-a+(v-p) = v-a by ring] using hf.2.2.1
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff
theorem graphConeCutoff_contDiff : ContDiff ℝ ∞ graphConeCutoff :=
  Complex.ofRealCLM.contDiff.comp graphConeBump.contDiff
theorem graphConeCutoff_one {θ : ℝ} (hθ : |θ| ≤ 1/10) : graphConeCutoff θ = 1 := by
  have hb : graphConeBump θ = 1 := graphConeBump.one_of_mem_closedBall
    (by simpa [graphConeBump, Real.dist_eq] using hθ)
  simp only [graphConeCutoff, hb, Complex.ofReal_one]
theorem graphConeCutoff_forward {φ : ℝ} (hφ : |φ| ≤ 1/20) :
    ∀ θ ∈ tsupport graphConeCutoff, 0 ≤ Real.cos (θ-φ) := by
  intro θ hθ
  have ht := graphConeCutoff_support hθ
  have hp := abs_le.mp hφ
  have hpi := Real.one_le_pi_div_two
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1,hp.2]) (by linarith [ht.2,hp.1])
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem DyadicSquare.biUnion_descendants (Q : DyadicSquare) (hQ : 0 < Q.side)
    (n : ℕ) : (⋃ P ∈ dyadicPaths n, (Q.descendant P).carrier) = Q.carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨P, _, hx⟩ := mem_iUnion₂.mp hx
    exact Q.descendant_subset hQ P hx
  · intro hx
    obtain ⟨P, hP, hxP⟩ := Q.mem_descendant_at_depth n hx
    exact mem_iUnion₂.mpr ⟨P, hP, hxP⟩
theorem DyadicSquare.integral_split (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (n : ℕ) (f : Plane → ℂ)
    (hf : IntegrableOn f Q.carrier ρ) :
    (∫ x in Q.carrier, f x ∂ρ) =
      ∑ P ∈ dyadicPaths n, ∫ x in (Q.descendant P).carrier, f x ∂ρ := by
  rw [← Q.biUnion_descendants hQ n]
  apply integral_biUnion_finset
  · exact fun P _ => (Q.descendant P).measurable
  · intro P hP S hS hne
    exact Q.descendants_disjoint hQ
      (((mem_dyadicPaths n P).mp hP).trans ((mem_dyadicPaths n S).mp hS).symm) hne
  · exact fun P _ => hf.mono_set (Q.descendant_subset hQ P)
theorem DyadicSquare.integral_split_occupied (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (n : ℕ) (f : Plane → ℂ)
    (hf : IntegrableOn f Q.carrier ρ) :
    (∫ x in Q.carrier, f x ∂ρ) =
      ∑ P ∈ occupiedAnchorPaths Q ρ n, ∫ x in (Q.descendant P).carrier, f x ∂ρ := by
  classical
  rw [Q.integral_split hQ ρ n f hf]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro P hP hnot
  have hz : ρ (Q.descendant P).carrier = 0 := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hP, bot_lt_iff_ne_bot.mpr hne⟩)
  rw [Measure.restrict_eq_zero.mpr hz, integral_zero_measure]
theorem DyadicSquare.mass_split_occupied (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (n : ℕ) :
    ρ Q.carrier = ∑ P ∈ occupiedAnchorPaths Q ρ n, ρ (Q.descendant P).carrier := by
  classical
  have hall : ρ Q.carrier = ∑ P ∈ dyadicPaths n, ρ (Q.descendant P).carrier := by
    rw [← Q.biUnion_descendants hQ n]
    apply measure_biUnion_finset
    · intro P hP S hS hne
      exact Q.descendants_disjoint hQ
        (((mem_dyadicPaths n P).mp hP).trans ((mem_dyadicPaths n S).mp hS).symm) hne
    · exact fun P _ => (Q.descendant P).measurable
  rw [hall]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro P hP hnot
  by_contra hne
  exact hnot (Finset.mem_filter.mpr ⟨hP, bot_lt_iff_ne_bot.mpr hne⟩)
theorem DyadicSquare.normalized_mass_split (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) [IsFiniteMeasure ρ] (n : ℕ) (M : ℝ) :
    (∑ P ∈ occupiedAnchorPaths Q ρ n, (ρ (Q.descendant P).carrier).toReal / M) =
      (ρ Q.carrier).toReal / M := by
  rw [← Finset.sum_div, Q.mass_split_occupied hQ ρ n, ENNReal.toReal_sum]
  exact fun P _ => measure_ne_top ρ _
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem angular_integrand_norm (r : ℝ) (ω : UnitCircle) (x : Plane)
    (b : Plane → UnitCircle → ℂ) :
    ‖Complex.exp (Complex.I * (r : ℂ) * (inner ℝ (ω : Plane) x : ℂ)) * b x ω‖ =
      ‖b x ω‖ := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
theorem integrableOn_angular_integrand (ρ : Measure Plane) [IsFiniteMeasure ρ]
    (X : Set Plane) (b : Plane → UnitCircle → ℂ)
    (hb : Measurable (fun z : Plane × UnitCircle => b z.1 z.2))
    (C : ℝ) (hC : ∀ x ω, ‖b x ω‖ ≤ C) (r : ℝ) (ω : UnitCircle) :
    IntegrableOn (fun x =>
      Complex.exp (Complex.I * (r : ℂ) * (inner ℝ (ω : Plane) x : ℂ)) * b x ω) X ρ := by
  apply (integrable_const C).mono
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · fun_prop
    · exact hb.comp (measurable_id.prodMk measurable_const)
  · filter_upwards with x
    rw [angular_integrand_norm]
    exact (hC x ω).trans (le_abs_self C)
theorem sourceAngularTransform_split (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) [IsFiniteMeasure ρ] (n : ℕ) (Ma Mp : ℝ) (hMp : Mp ≠ 0)
    (b : Plane → UnitCircle → ℂ)
    (hb : Measurable (fun z : Plane × UnitCircle => b z.1 z.2))
    (C : ℝ) (hC : ∀ x ω, ‖b x ω‖ ≤ C) (r : ℝ) (ω : UnitCircle) :
    sourceAngularTransform ρ Q.carrier Ma b r ω =
      (Mp / Ma) • ∑ P ∈ occupiedAnchorPaths Q ρ n,
        sourceAngularTransform ρ (Q.descendant P).carrier Mp b r ω := by
  unfold sourceAngularTransform
  rw [Q.integral_split_occupied hQ ρ n _ (integrableOn_angular_integrand ρ _ b hb C hC r ω)]
  rw [← Finset.smul_sum, smul_smul]
  congr 1
  rw [div_mul_eq_mul_div, mul_inv_cancel₀ hMp, one_div]
theorem sourceAngularTransform_norm_le (ρ : Measure Plane) [IsFiniteMeasure ρ]
    (X : Set Plane) (M : ℝ) (hM : 0 < M) (b : Plane → UnitCircle → ℂ)
    (C : ℝ) (hC : ∀ x ∈ X, ∀ ω, ‖b x ω‖ ≤ C) (r : ℝ) (ω : UnitCircle) :
    ‖sourceAngularTransform ρ X M b r ω‖ ≤ C * (ρ X).toReal / M := by
  unfold sourceAngularTransform
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM)]
  have hb := norm_setIntegral_le_of_norm_le_const (measure_lt_top ρ X)
    (fun x hx => (angular_integrand_norm r ω x b).trans_le (hC x hx ω))
  calc
    _ ≤ M⁻¹ * (C * (ρ X).toReal) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hM.le)
    _ = _ := by ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate ENNReal
theorem sourcePlaneWave_norm (r : ℝ) (ω : UnitCircle) (x : Plane) :
    ‖sourcePlaneWave r ω x‖ = 1 := by
  simpa only [sourcePlaneWave, mul_one, norm_one] using angular_integrand_norm r ω x (fun _ _ => 1)
theorem sourcePlaneWave_sub (r : ℝ) (ω : UnitCircle) (x y : Plane) :
    sourcePlaneWave r ω x * conj (sourcePlaneWave r ω y) =
      sourcePlaneWave r ω (x-y) := by
  simp only [sourcePlaneWave, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, ← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
  congr 1
  ring
theorem measurable_sourceDistanceF (ψ : UnitCircle → ℂ)
    (U V : ℝ × UnitCircle → ℂ) (hψ : Measurable ψ)
    (hU : Measurable U) (hV : Measurable V) :
    Measurable (sourceDistanceF ψ U V) := by
  exact (((hψ.comp measurable_snd).mul hU).mul
    (Complex.continuous_conj.measurable.comp hV)).stronglyMeasurable.integral_prod_right'.measurable
theorem sourceAngularTransform_product (ρ ν : Measure Plane) (X Y : Set Plane)
    (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ) (r : ℝ) (ω : UnitCircle) :
    sourceAngularTransform ρ X M₁ b₁ r ω *
      conj (sourceAngularTransform ν Y M₂ b₂ r ω) =
    (M₁*M₂)⁻¹ • (∫ x in X, ∫ y in Y,
      sourcePlaneWave r ω (x-y) * (b₁ x ω * conj (b₂ y ω)) ∂ν ∂ρ) := by
  have he (x y : Plane) :
      sourcePlaneWave r ω (x-y) * (b₁ x ω * conj (b₂ y ω)) =
      (sourcePlaneWave r ω x * b₁ x ω) * conj (sourcePlaneWave r ω y * b₂ y ω) := by
    rw [← sourcePlaneWave_sub, map_mul]
    ring
  simp_rw [he, integral_const_mul, integral_mul_const, integral_conj]
  simp only [sourceAngularTransform, sourcePlaneWave, Complex.real_smul,
    map_mul, Complex.conj_ofReal, mul_inv_rev, Complex.ofReal_mul]
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem normalized_pair_integral_norm_le (ρ ν : Measure Plane)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (X Y : Set Plane)
    {M₁ M₂ ε : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (F : Plane → Plane → ℂ) (hb : ∀ x ∈ X, ∀ y ∈ Y, ‖F x y‖ ≤ ε) :
    ‖(M₁*M₂)⁻¹ • (∫ x in X, ∫ y in Y, F x y ∂ν ∂ρ)‖ ≤
      ε * ((ρ X).toReal/M₁) * ((ν Y).toReal/M₂) := by
  have hy (x : Plane) (hx : x ∈ X) : ‖∫ y in Y, F x y ∂ν‖ ≤ ε*(ν Y).toReal :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top ν Y) (hb x hx)
  have hx := norm_setIntegral_le_of_norm_le_const (measure_lt_top ρ X) hy
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hM₁ hM₂))]
  apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (M₁*M₂)⁻¹)).trans_eq
  simp only [div_eq_mul_inv, mul_inv_rev, Measure.real]
  ac_rfl
theorem occupied_pair_error_sum_le (P Q : DyadicSquare) (hP : 0 < P.side) (hQ : 0 < Q.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n m : ℕ)
    {M₁ M₂ ε : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (F : CellPath → CellPath → Plane → Plane → ℂ)
    (hb : ∀ A ∈ occupiedAnchorPaths P ρ n, ∀ B ∈ occupiedAnchorPaths Q ν m,
      ∀ x ∈ (P.descendant A).carrier, ∀ y ∈ (Q.descendant B).carrier, ‖F A B x y‖ ≤ ε) :
    ‖∑ A ∈ occupiedAnchorPaths P ρ n, ∑ B ∈ occupiedAnchorPaths Q ν m,
      (M₁*M₂)⁻¹ • (∫ x in (P.descendant A).carrier, ∫ y in (Q.descendant B).carrier,
        F A B x y ∂ν ∂ρ)‖ ≤ ε*((ρ P.carrier).toReal/M₁)*((ν Q.carrier).toReal/M₂) := by
  calc
    _ ≤ ∑ A ∈ occupiedAnchorPaths P ρ n, ∑ B ∈ occupiedAnchorPaths Q ν m,
        ε*((ρ (P.descendant A).carrier).toReal/M₁)*((ν (Q.descendant B).carrier).toReal/M₂) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro A hA
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro B hB
      exact normalized_pair_integral_norm_le ρ ν _ _ hM₁ hM₂ _ (hb A hA B hB)
    _ = _ := by
      simp only [← Finset.mul_sum]
      rw [Q.normalized_mass_split hQ ν m M₂, ← Finset.sum_mul, ← Finset.mul_sum,
        P.normalized_mass_split hP ρ n M₁]
theorem complex_squared_norm_error (z e : ℂ) :
    |‖z+e‖^2-‖z‖^2| ≤ 2*‖z‖*‖e‖+‖e‖^2 := by
  have htri := norm_add_le z e
  have hrev := norm_add_le (z+e) (-e)
  simp only [add_neg_cancel_right, norm_neg] at hrev
  have hd := abs_norm_sub_norm_le (z+e) z
  simp only [add_sub_cancel_left] at hd
  have hid : ‖z+e‖^2-‖z‖^2 = (‖z+e‖-‖z‖)*(‖z+e‖+‖z‖) := by ring
  rw [hid, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ ‖e‖*(2*‖z‖+‖e‖) := mul_le_mul hd (by linarith) (by positivity) (norm_nonneg _)
    _ = _ := by ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem finite_three_integral_swap {α β γ : Type}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (τ : Measure γ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (f : α → β → γ → ℂ)
    (hf : Measurable (fun z : (α × β) × γ => f z.1.1 z.1.2 z.2))
    (C : ℝ) (hC : ∀ a b c, ‖f a b c‖ ≤ C) :
    (∫ a, ∫ b, ∫ c, f a b c ∂τ ∂ν ∂μ) =
      ∫ b, ∫ c, ∫ a, f a b c ∂μ ∂τ ∂ν := by
  have hi : Integrable (fun z : (α × β) × γ => f z.1.1 z.1.2 z.2)
      ((μ.prod ν).prod τ) :=
    (integrable_const C).mono hf.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun point =>
        (hC point.1.1 point.1.2 point.2).trans (le_abs_self C)))
  rw [integral_integral_swap hi.integral_prod_left]
  apply integral_congr_ae
  filter_upwards with b
  apply integral_integral_swap
  apply (integrable_const C).mono
  · exact (hf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aestronglyMeasurable
  · filter_upwards with z
    exact (hC z.1 b z.2).trans (le_abs_self C)
theorem measurable_distance_integrand (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2)) (r : ℝ) :
    Measurable (fun z : (UnitCircle × Plane) × Plane =>
      sourcePlaneWave r z.1.1 (z.1.2-z.2) *
        (ψ z.1.1 * b₁ z.1.2 z.1.1 * conj (b₂ z.2 z.1.1))) := by
  apply Measurable.mul
  · unfold sourcePlaneWave
    fun_prop
  · exact ((hψ.comp (measurable_fst.comp measurable_fst)).mul
      (h₁.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)))).mul
      (Complex.continuous_conj.measurable.comp
        (h₂.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))
theorem distance_integrand_norm_le (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) {P B₁ B₂ : ℝ}
    (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (_ : 0 ≤ B₂)
    (hp : ∀ ω, ‖ψ ω‖ ≤ P) (hb₁ : ∀ x ω, ‖b₁ x ω‖ ≤ B₁)
    (hb₂ : ∀ y ω, ‖b₂ y ω‖ ≤ B₂) (r : ℝ) (ω : UnitCircle) (x y : Plane) :
    ‖sourcePlaneWave r ω (x-y) * (ψ ω * b₁ x ω * conj (b₂ y ω))‖ ≤ P*B₁*B₂ := by
  simp only [norm_mul, sourcePlaneWave_norm, Complex.norm_conj, one_mul]
  exact mul_le_mul (mul_le_mul (hp ω) (hb₁ x ω) (norm_nonneg _) hP)
    (hb₂ y ω) (norm_nonneg _) (mul_nonneg hP hB₁)
theorem sourceDistanceF_endpoint_integral (ρ ν : Measure Plane)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (X Y : Set Plane)
    (M₁ M₂ : ℝ) (ψ : UnitCircle → ℂ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {P B₁ B₂ : ℝ} (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hp : ∀ ω, ‖ψ ω‖ ≤ P) (hb₁ : ∀ x ω, ‖b₁ x ω‖ ≤ B₁)
    (hb₂ : ∀ y ω, ‖b₂ y ω‖ ≤ B₂) (r : ℝ) :
    sourceDistanceF ψ (fun z => sourceAngularTransform ρ X M₁ b₁ z.1 z.2)
      (fun z => sourceAngularTransform ν Y M₂ b₂ z.1 z.2) r =
      (M₁*M₂)⁻¹ • (∫ x in X, ∫ y in Y, sourceDistanceKernel ψ b₁ b₂ r x y ∂ν ∂ρ) := by
  unfold sourceDistanceF
  simp_rw [mul_assoc, sourceAngularTransform_product, mul_smul_comm,
    ← integral_const_mul]
  have he (ω : UnitCircle) (x y : Plane) :
      ψ ω * (sourcePlaneWave r ω (x-y) * (b₁ x ω * conj (b₂ y ω))) =
        sourcePlaneWave r ω (x-y) * (ψ ω * b₁ x ω * conj (b₂ y ω)) := by ring
  simp_rw [he]
  rw [integral_smul]
  congr 1
  exact finite_three_integral_swap sourceArcLength (ρ.restrict X) (ν.restrict Y) _
    (measurable_distance_integrand ψ b₁ b₂ hψ h₁ h₂ r) (P*B₁*B₂)
    (distance_integrand_norm_le ψ b₁ b₂ hP hB₁ hB₂ hp hb₁ hb₂ r)
theorem sourceDistanceF_norm_le (ρ ν : Measure Plane)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (X Y : Set Plane)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (ψ : UnitCircle → ℂ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    {P B₁ B₂ : ℝ} (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (_ : 0 ≤ B₂)
    (hp : ∀ ω, ‖ψ ω‖ ≤ P) (hb₁ : ∀ x ∈ X, ∀ ω, ‖b₁ x ω‖ ≤ B₁)
    (hb₂ : ∀ y ∈ Y, ∀ ω, ‖b₂ y ω‖ ≤ B₂) (r : ℝ) :
    ‖sourceDistanceF ψ (fun z => sourceAngularTransform ρ X M₁ b₁ z.1 z.2)
      (fun z => sourceAngularTransform ν Y M₂ b₂ z.1 z.2) r‖ ≤
      (P*B₁*B₂*sourceArcLength.real univ) *
        ((ρ X).toReal/M₁) * ((ν Y).toReal/M₂) := by
  have hh := norm_integral_le_of_norm_le_const (μ := sourceArcLength)
    (f := fun ω => ψ ω * sourceAngularTransform ρ X M₁ b₁ r ω *
      conj (sourceAngularTransform ν Y M₂ b₂ r ω))
    (C := P*(B₁*(ρ X).toReal/M₁)*(B₂*(ν Y).toReal/M₂))
    (Filter.Eventually.of_forall (fun ω => by
      simp only [norm_mul, Complex.norm_conj]
      exact mul_le_mul
        (mul_le_mul (hp ω) (sourceAngularTransform_norm_le ρ X M₁ hM₁ b₁ B₁ hb₁ r ω)
          (norm_nonneg _) hP)
        (sourceAngularTransform_norm_le ν Y M₂ hM₂ b₂ B₂ hb₂ r ω)
        (norm_nonneg _) (by positivity)))
  apply hh.trans_eq
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate ContDiff
theorem measurable_sourceConeCircle (axis : ℝ) : Measurable (sourceConeCircle axis) :=
  graphConeCutoff_contDiff.continuous.measurable.comp
    (measurable_sourceAngle.comp (sourceCircleRotate_isometry (-axis)).continuous.measurable)
theorem measurable_rotatedBinSelection (n : ℕ) (S : Finset ℕ) (axis : ℝ) :
    Measurable (rotatedBinSelection n S axis) := by
  apply Complex.measurable_ofReal.comp
  exact (Finset.measurable_sum S (fun j _ =>
    (circleAngularBin_continuous n j).measurable.comp
      (sourceCircleRotate_isometry (-axis)).continuous.measurable))
theorem sourceConeCircle_norm_le (axis : ℝ) (dir : UnitCircle) :
    ‖sourceConeCircle axis dir‖ ≤ 1 := by
  simp only [sourceConeCircle, graphConeCutoff, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg graphConeBump.nonneg]
  exact graphConeBump.le_one
theorem rotatedBinSelection_norm_le (n : ℕ) (S : Finset ℕ) (axis : ℝ) (dir : UnitCircle) :
    ‖rotatedBinSelection n S axis dir‖ ≤ 1 := by
  have hb := selectedAngularBins_bounds n S (sourceAngle (sourceCircleRotate (-axis) dir))
  simpa only [rotatedBinSelection, circleAngularBin, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hb.1] using hb.2
theorem sourceAngle_comp_on_period {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    sourceAngle (sourceUnitDirection θ) = θ := by
  rw [sourceAngle_sourceUnitDirection]
  exact_mod_cast Complex.arg_cos_add_sin_mul_I hθ
theorem sourceConeCircle_rotate (axis θ : ℝ) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    sourceConeCircle axis (sourceCircleRotate axis (sourceUnitDirection θ)) = graphConeCutoff θ := by
  simp only [sourceConeCircle, sourceCircleRotate_add, add_neg_cancel, sourceCircleRotate_zero,
    sourceAngle_comp_on_period hθ]
theorem rotatedBinSelection_rotate (n : ℕ) (S : Finset ℕ) (axis θ : ℝ) :
    rotatedBinSelection n S axis (sourceCircleRotate axis (sourceUnitDirection θ)) =
      ((∑ j ∈ S, periodicAngularBin n j θ : ℝ) : ℂ) := by
  simp only [rotatedBinSelection, sourceCircleRotate_add, add_neg_cancel,
    sourceCircleRotate_zero, circleAngularBin_comp]
theorem sourcePlaneWave_rotated (r axis φ θ : ℝ) {Δ : Plane}
    (hΔ : Δ = ‖Δ‖ • sourceDirection (φ+axis)) :
    sourcePlaneWave r (sourceCircleRotate axis (sourceUnitDirection θ)) Δ =
      cosineOscillator (r*‖Δ‖) (θ-φ) := by
  rw [sourceCircleRotate_comp]
  unfold sourcePlaneWave cosineOscillator
  change Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (sourceDirection (θ+axis)) Δ : ℂ)) = _
  conv_lhs => rw [hΔ, inner_smul_right, inner_sourceDirection]
  rw [show θ+axis-(φ+axis) = θ-φ by ring]
  push_cast
  congr 1
  ring
theorem sourceDistanceKernel_rotated_bins (axis r φ : ℝ) (δ : ℝ) (S : Finset ℕ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (x y : Plane)
    (hb₁ : Measurable (b₁ x)) (hb₂ : Measurable (b₂ y))
    (hΔ : x-y = ‖x-y‖ • sourceDirection (φ+axis)) :
    sourceDistanceKernel
      (fun dir => sourceConeCircle axis dir * rotatedBinSelection (angularBinCount δ) S axis dir)
      b₁ b₂ r x y =
    ∫ θ : ℝ, cosineOscillator (r*‖x-y‖) (θ-φ) *
      (graphConeCutoff θ * selectedBinAmplitude δ S
        (fun t => b₁ x (sourceUnitDirection (t+axis)) * conj (b₂ y (sourceUnitDirection (t+axis)))) θ) := by
  let F : UnitCircle → ℂ := fun dir => sourcePlaneWave r dir (x-y) *
    ((sourceConeCircle axis dir * rotatedBinSelection (angularBinCount δ) S axis dir) *
      b₁ x dir * conj (b₂ y dir))
  have hF : Measurable F := by
    apply Measurable.mul
    · unfold sourcePlaneWave
      fun_prop
    · exact (((measurable_sourceConeCircle axis).mul
        (measurable_rotatedBinSelection _ S axis)).mul hb₁).mul
        (Complex.continuous_conj.measurable.comp hb₂)
  change (∫ dir, F dir ∂sourceArcLength) = _
  rw [← sourceCircleRotate_integral axis hF]
  have hrot : AEStronglyMeasurable (fun dir => F (sourceCircleRotate axis dir)) sourceArcLength :=
    (hF.comp (sourceCircleRotate_isometry axis).continuous.measurable).aestronglyMeasurable
  rw [sourceArcLength_integral_period hrot]
  let G : ℝ → ℂ := fun θ => cosineOscillator (r*‖x-y‖) (θ-φ) *
    (graphConeCutoff θ * selectedBinAmplitude δ S
      (fun t => b₁ x (sourceUnitDirection (t+axis)) * conj (b₂ y (sourceUnitDirection (t+axis)))) θ)
  have hs : Function.support G ⊆ Ioc (-Real.pi) Real.pi := by
    intro θ hθ
    have hw : graphConeCutoff θ ≠ 0 := by
      intro hz
      exact hθ (by simp [G, hz])
    have ht := graphConeCutoff_support (subset_closure hw)
    have hp := Real.one_le_pi_div_two
    exact ⟨by linarith only [ht.1, hp], by linarith only [ht.2, hp]⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with θ hθ
  have ht : θ ∈ Ioc (-Real.pi) Real.pi := by
    simpa only [uIoc_of_le (neg_le_self Real.pi_pos.le)] using hθ
  dsimp only [F, G]
  rw [sourcePlaneWave_rotated r axis φ θ hΔ, sourceConeCircle_rotate axis θ ht,
    rotatedBinSelection_rotate, sourceCircleRotate_comp]
  unfold selectedBinAmplitude
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Filter
open scoped ContDiff Topology
theorem periodic_contDiff_of_principal {f : ℝ → ℂ}
    (hp : Function.Periodic f (2*Real.pi))
    (hf : ∀ θ ∈ Ioc (-Real.pi) Real.pi, ContDiffAt ℝ ∞ f θ) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro θ
  have hr : sourceAngle (sourceUnitDirection θ) ∈ Ioc (-Real.pi) Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hh := hf _ hr
  have he := Complex.arg_cos_add_sin_mul_I_sub θ
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin] at he
  rw [sub_eq_iff_eq_add] at he
  rw [sourceAngle_sourceUnitDirection, he] at hh
  let c : ℝ := 2*Real.pi*(⌊(Real.pi-θ)/(2*Real.pi)⌋ : ℤ)
  have ht : ContDiffAt ℝ ∞ (fun t : ℝ => t+c) θ := contDiffAt_id.add contDiffAt_const
  have hc : ContDiffAt ℝ ∞ f (θ+c) := by simpa only [c, add_comm] using hh
  have hcomp := hc.comp θ ht
  have heq : (fun t => f (t+c)) = f := by
    funext t
    simpa only [c, mul_comm] using hp.int_mul ⌊(Real.pi-θ)/(2*Real.pi)⌋ t
  simpa only [Function.comp_def, heq] using hcomp
theorem sourceConeCircle_angular_contDiff :
    ContDiff ℝ ∞ (fun θ => sourceConeCircle 0 (sourceUnitDirection θ)) := by
  let f : ℝ → ℂ := fun θ => sourceConeCircle 0 (sourceUnitDirection θ)
  have hp : Function.Periodic f (2*Real.pi) :=
    fun θ => congrArg (sourceConeCircle 0) (sourceUnitDirection_periodic θ)
  have hlocal {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi) : f θ = graphConeCutoff θ := by
    simp only [f, sourceConeCircle, neg_zero, sourceCircleRotate_zero, sourceAngle_comp_on_period hθ]
  have hzero (θ : ℝ) (hc : Real.cos θ < 0) : f θ = 0 := by
    by_contra hn
    have hs : sourceAngle (sourceUnitDirection θ) ∈ Icc (-1/5 : ℝ) (1/5) := by
      apply graphConeCutoff_support
      apply subset_closure
      simpa only [Function.mem_support, f, sourceConeCircle, neg_zero, sourceCircleRotate_zero] using hn
    have hcos : 0 ≤ Real.cos (sourceAngle (sourceUnitDirection θ)) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by have := Real.one_le_pi_div_two; linarith [hs.1])
        (by have := Real.one_le_pi_div_two; linarith [hs.2])
    have he := periodic_sourceAngle (show Function.Periodic Real.cos (2*Real.pi) from Real.cos_periodic) θ
    rw [he] at hcos
    linarith
  apply periodic_contDiff_of_principal hp
  intro θ hθ
  by_cases hlt : θ < Real.pi
  · apply graphConeCutoff_contDiff.contDiffAt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hθ.1, hlt⟩] with t ht
    exact hlocal ⟨ht.1, ht.2.le⟩
  · have hθπ : θ = Real.pi := le_antisymm hθ.2 (le_of_not_gt hlt)
    rw [hθπ]
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    have hn : {t : ℝ | Real.cos t < 0} ∈ 𝓝 Real.pi :=
      (isOpen_lt Real.continuous_cos continuous_const).mem_nhds (by simp)
    filter_upwards [hn] with t ht
    exact hzero t ht
theorem sourceConeCircle_rotated_contDiff (axis : ℝ) :
    ContDiff ℝ ∞ (fun θ => sourceConeCircle axis (sourceUnitDirection θ)) := by
  have he : (fun θ => sourceConeCircle axis (sourceUnitDirection θ)) =
      fun θ => sourceConeCircle 0 (sourceUnitDirection (θ-axis)) := by
    funext θ
    simp only [sourceConeCircle, sourceCircleRotate_comp, neg_zero,
      sub_eq_add_neg, add_zero]
  rw [he]
  exact sourceConeCircle_angular_contDiff.comp (contDiff_id.sub contDiff_const)
theorem sourceConeCircle_rotated_deriv (axis : ℝ) (j : ℕ) (θ : ℝ) :
    iteratedDeriv j (fun t => sourceConeCircle axis (sourceUnitDirection t)) θ =
      iteratedDeriv j (fun t => sourceConeCircle 0 (sourceUnitDirection t)) (θ-axis) := by
  have he : (fun t => sourceConeCircle axis (sourceUnitDirection t)) =
      fun t => sourceConeCircle 0 (sourceUnitDirection (t-axis)) := by
    funext t
    simp only [sourceConeCircle, sourceCircleRotate_comp, neg_zero,
      sub_eq_add_neg, add_zero]
  rw [he]
  exact congrFun (iteratedDeriv_comp_sub_const j
    (fun t => sourceConeCircle 0 (sourceUnitDirection t)) axis) θ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem measurable_sourceDistanceKernel (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2)) :
    Measurable (fun z : ℝ × (Plane × Plane) => sourceDistanceKernel ψ b₁ b₂ z.1 z.2.1 z.2.2) := by
  have hf : Measurable (fun z : (ℝ × (Plane × Plane)) × UnitCircle =>
      sourcePlaneWave z.1.1 z.2 (z.1.2.1-z.1.2.2) *
        (ψ z.2 * b₁ z.1.2.1 z.2 * conj (b₂ z.1.2.2 z.2))) := by
    apply Measurable.mul
    · unfold sourcePlaneWave
      fun_prop
    · exact (((hψ.comp measurable_snd).mul
        (h₁.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))).mul
        (Complex.continuous_conj.measurable.comp
          (h₂.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
  exact hf.stronglyMeasurable.integral_prod_right'.measurable
theorem sourceDistanceKernel_norm_le (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) {P B₁ B₂ : ℝ}
    (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁)
    (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂) (r : ℝ) (x y : Plane) :
    ‖sourceDistanceKernel ψ b₁ b₂ r x y‖ ≤ P*B₁*B₂*sourceArcLength.real univ :=
  norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun dir =>
    distance_integrand_norm_le ψ b₁ b₂ hP hB₁ hB₂ hp hb₁ hb₂ r dir x y))
theorem DyadicSquare.pair_integral_split_occupied
    (P Q : DyadicSquare) (hP : 0 < P.side) (hQ : 0 < Q.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n m : ℕ)
    (F : Plane → Plane → ℂ) (hF : Measurable (fun z : Plane × Plane => F z.1 z.2))
    (C : ℝ) (hC : ∀ x y, ‖F x y‖ ≤ C) :
    (∫ x in P.carrier, ∫ y in Q.carrier, F x y ∂ν ∂ρ) =
      ∑ A ∈ occupiedAnchorPaths P ρ n, ∑ B ∈ occupiedAnchorPaths Q ν m,
        ∫ x in (P.descendant A).carrier, ∫ y in (Q.descendant B).carrier, F x y ∂ν ∂ρ := by
  have hi (X Y : Set Plane) : Integrable (fun z : Plane × Plane => F z.1 z.2)
      ((ρ.restrict X).prod (ν.restrict Y)) :=
    (integrable_const C).mono hF.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => (hC z.1 z.2).trans (le_abs_self C)))
  have hy (x : Plane) : IntegrableOn (F x) Q.carrier ν :=
    (integrable_const C).mono
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => (hC x y).trans (le_abs_self C)))
  rw [P.integral_split_occupied hP ρ n _ (hi _ _).integral_prod_left]
  apply Finset.sum_congr rfl
  intro A _
  simp_rw [Q.integral_split_occupied hQ ν m _ (hy _)]
  apply integral_finsetSum
  intro B _
  exact (hi _ _).integral_prod_left
theorem sourceDistanceF_split (P Q : DyadicSquare) (hP : 0 < P.side) (hQ : 0 < Q.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n m : ℕ)
    (Ma₁ Ma₂ Mp₁ Mp₂ : ℝ) (hMp₁ : Mp₁ ≠ 0) (hMp₂ : Mp₂ ≠ 0)
    (ψ : UnitCircle → ℂ) (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {W B₁ B₂ : ℝ} (hW : 0 ≤ W) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw : ∀ dir, ‖ψ dir‖ ≤ W) (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁)
    (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂) (r : ℝ) :
    sourceDistanceF ψ (fun z => sourceAngularTransform ρ P.carrier Ma₁ b₁ z.1 z.2)
      (fun z => sourceAngularTransform ν Q.carrier Ma₂ b₂ z.1 z.2) r =
      ((Mp₁/Ma₁)*(Mp₂/Ma₂)) •
        ∑ A ∈ occupiedAnchorPaths P ρ n, ∑ B ∈ occupiedAnchorPaths Q ν m,
          sourceDistanceF ψ
            (fun z => sourceAngularTransform ρ (P.descendant A).carrier Mp₁ b₁ z.1 z.2)
            (fun z => sourceAngularTransform ν (Q.descendant B).carrier Mp₂ b₂ z.1 z.2) r := by
  simp_rw [sourceDistanceF_endpoint_integral ρ ν _ _ _ _ ψ b₁ b₂ hψ h₁ h₂ hW hB₁ hB₂ hw hb₁ hb₂]
  rw [P.pair_integral_split_occupied Q hP hQ ρ ν n m _
    ((measurable_sourceDistanceKernel ψ b₁ b₂ hψ h₁ h₂).comp (measurable_const.prodMk measurable_id))
    (W*B₁*B₂*sourceArcLength.real univ)
    (sourceDistanceKernel_norm_le ψ b₁ b₂ hW hB₁ hB₂ hw hb₁ hb₂ r)]
  simp only [← Finset.smul_sum, smul_smul]
  congr 1
  field_simp
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem integrable_distanceFormIntegrand (ψ U V : UnitCircle → ℂ)
    (hψ : Measurable ψ) (hU : Measurable U) (hV : Measurable V)
    {P B C : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) (hb : ∀ dir, ‖U dir‖ ≤ B)
    (hc : ∀ dir, ‖V dir‖ ≤ C) :
    Integrable (fun dir => ψ dir * U dir * conj (V dir)) sourceArcLength := by
  apply (integrable_const (P*B*C)).mono
  · exact ((hψ.mul hU).mul (Complex.continuous_conj.measurable.comp hV)).aestronglyMeasurable
  · filter_upwards with dir
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact (mul_le_mul (mul_le_mul (hp dir) (hb dir) (norm_nonneg _) hP)
      (hc dir) (norm_nonneg _) (mul_nonneg hP hB)).trans (le_abs_self _)
theorem sourceDistanceF_retained_add_discarded (ψ χ : UnitCircle → ℂ)
    (U V : ℝ × UnitCircle → ℂ) (r : ℝ)
    (hψ : Measurable ψ) (hχ : Measurable χ)
    (hU : Measurable (fun dir => U (r,dir))) (hV : Measurable (fun dir => V (r,dir)))
    {P B C : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) (hχb : ∀ dir, ‖χ dir‖ ≤ 1)
    (hb : ∀ dir, ‖U (r,dir)‖ ≤ B) (hc : ∀ dir, ‖V (r,dir)‖ ≤ C) :
    sourceDistanceF ψ U V r =
      sourceDistanceF (fun dir => ψ dir*(1-χ dir)) U V r +
        sourceDistanceF (fun dir => ψ dir*χ dir) U V r := by
  have hfull := integrable_distanceFormIntegrand ψ _ _ hψ hU hV hP hB hp hb hc
  have hdisc := integrable_distanceFormIntegrand (fun dir => ψ dir*χ dir) _ _
    (hψ.mul hχ) hU hV hP hB
    (fun dir => by
      rw [norm_mul]
      exact (mul_le_mul (hp dir) (hχb dir) (norm_nonneg _) hP).trans_eq (mul_one P)) hb hc
  have he : (fun dir => ψ dir*(1-χ dir)*U (r,dir)*conj (V (r,dir))) =
      fun dir => ψ dir*U (r,dir)*conj (V (r,dir)) -
        (ψ dir*χ dir)*U (r,dir)*conj (V (r,dir)) := by funext dir; ring
  unfold sourceDistanceF
  rw [he, integral_sub hfull hdisc, sub_add_cancel]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
theorem rotatedBinSelection_complement {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hS : S ⊆ Finset.range n) (axis : ℝ) (dir : UnitCircle) :
    rotatedBinSelection n (Finset.range n \ S) axis dir =
      1-rotatedBinSelection n S axis dir := by
  simp only [rotatedBinSelection, Finset.sum_sdiff_eq_sub hS, circleAngularBin_partition hn,
    Complex.ofReal_sub, Complex.ofReal_one]
theorem inactive_rotated_complement (n : ℕ) (hn : 0 < n) (e : UnitCircle)
    (radius axis : ℝ) (dir : UnitCircle) :
    rotatedBinSelection n (Finset.range n \ inactiveAngularLabels n e radius) axis dir =
      1-rotatedBinSelection n (inactiveAngularLabels n e radius) axis dir :=
  rotatedBinSelection_complement hn _ (Finset.filter_subset _ _) axis dir
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceParentInactiveSelection_measurable (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (A B : CellPath) :
    Measurable (sourceParentInactiveSelection N sig t X Y A B) :=
  measurable_rotatedBinSelection _ _ _
theorem sourceParentInactiveSelection_norm_le (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (A B : CellPath) (dir : UnitCircle) :
    ‖sourceParentInactiveSelection N sig t X Y A B dir‖ ≤ 1 :=
  rotatedBinSelection_norm_le _ _ _ _
theorem DyadicSquare.descendant_side_at_depth (X : DyadicSquare) {a : ℝ}
    (hX : X.side ≤ (2:ℝ)^(-a)) {A : CellPath} {n : ℕ} (hA : A.length = n) :
    (X.descendant A).side ≤ (2:ℝ)^(-(a+n)) := by
  rw [X.descendant_side, hA]
  calc
    _ ≤ (2:ℝ)^(-a)/(2:ℝ)^n := div_le_div_of_nonneg_right hX (by positivity)
    _ = _ := by
      rw [show -(a+(n:ℝ)) = -a-(n:ℝ) by ring, Real.rpow_sub (by norm_num : (0:ℝ) < 2),
        Real.rpow_natCast]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
theorem sourceConeCircle_one_near_centered_angle (axis : ℝ) {φ θ : ℝ}
    (hφ : |φ| ≤ 1/20) (hθ : |θ-φ| ≤ 1/20) :
    sourceConeCircle axis (sourceUnitDirection (θ+axis)) = 1 := by
  have ht : |θ| ≤ 1/10 := by
    have hh := abs_add_le (θ-φ) φ
    rw [sub_add_cancel] at hh
    linarith
  have hperiod : θ ∈ Ioc (-Real.pi) Real.pi := by
    have hh := abs_le.mp ht
    exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  simp only [sourceConeCircle, sourceCircleRotate_comp, add_neg_cancel_right,
    sourceAngle_comp_on_period hperiod]
  exact graphConeCutoff_one ht
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Filter
open scoped ContDiff Topology
theorem sourceConeCircle_zero_of_cos_neg (axis θ : ℝ)
    (hc : Real.cos (θ-axis) < 0) : sourceConeCircle axis (sourceUnitDirection θ) = 0 := by
  by_contra hn
  have hs : sourceAngle (sourceUnitDirection (θ-axis)) ∈ Icc (-1/5:ℝ) (1/5) := by
    apply graphConeCutoff_support
    apply subset_closure
    simpa only [Function.mem_support,sourceConeCircle,sourceCircleRotate_comp,
      sub_eq_add_neg] using hn
  have hcos : 0 ≤ Real.cos (sourceAngle (sourceUnitDirection (θ-axis))) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith only [hs.1, Real.one_le_pi_div_two])
      (by linarith only [hs.2, Real.one_le_pi_div_two])
  rw [periodic_sourceAngle Real.cos_periodic] at hcos
  exact (not_lt_of_ge hcos) hc
theorem sourceConeCircle_inverse_germs (axis : ℝ) {φ : ℝ} (hφ : |φ| ≤ 1/20) :
    (fun θ => sourceConeCircle axis (sourceUnitDirection θ)) =ᶠ[𝓝 (φ+axis)] (fun _ => 1) ∧
    (fun θ => sourceConeCircle axis (sourceUnitDirection θ)) =ᶠ[𝓝 (φ+axis+Real.pi)] (fun _ => 0) := by
  constructor
  · filter_upwards [Metric.ball_mem_nhds (φ+axis) (by norm_num : (0:ℝ) < 1/20)] with θ hθ
    have hh : |(θ-axis)-φ| ≤ 1/20 := by
      rw [Metric.mem_ball,Real.dist_eq] at hθ
      convert hθ.le using 1
      congr 1
      ring
    simpa using sourceConeCircle_one_near_centered_angle axis hφ hh
  · have hc : Real.cos (φ+axis+Real.pi-axis) < 0 := by
      have hp : -(Real.pi/2) < φ ∧ φ < Real.pi/2 := by
        have hh := abs_le.mp hφ
        constructor
        · linarith only [hh.1, Real.pi_gt_three]
        · linarith only [hh.2, Real.pi_gt_three]
      rw [show φ+axis+Real.pi-axis = φ+Real.pi by ring,Real.cos_add_pi]
      exact neg_neg_of_pos (Real.cos_pos_of_mem_Ioo hp)
    have hne : {θ : ℝ | Real.cos (θ-axis) < 0} ∈ 𝓝 (φ+axis+Real.pi) :=
      (isOpen_lt (Real.continuous_cos.comp (continuous_id.sub continuous_const))
        continuous_const).mem_nhds hc
    filter_upwards [hne] with θ hθ
    exact sourceConeCircle_zero_of_cos_neg axis θ hθ
theorem sourceConeCircle_uniform_derivatives (n : ℕ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ axis : ℝ, ∀ j ≤ n, ∀ θ,
      ‖iteratedDeriv j (fun t => sourceConeCircle axis (sourceUnitDirection t)) θ‖ ≤ P := by
  let f := fun θ => sourceConeCircle 0 (sourceUnitDirection θ)
  have hf : ContDiff ℝ ∞ f := sourceConeCircle_angular_contDiff
  have hp : Function.Periodic f (2*Real.pi) :=
    fun θ => congrArg (sourceConeCircle 0) (sourceUnitDirection_periodic θ)
  have hj (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ θ, ‖iteratedDeriv j f θ‖ ≤ B := by
    have hpj : Function.Periodic (iteratedDeriv j f) (2*Real.pi) := by
      have he : (fun x => f (x+2*Real.pi)) = f := funext hp
      have hh := iteratedDeriv_comp_add_const j f (2*Real.pi)
      rw [he] at hh
      intro x
      exact (congrFun hh x).symm
    obtain ⟨B,hB⟩ := (hpj.isBounded_of_continuous
      (by positivity : 2*Real.pi ≠ 0) (hf.continuous_iteratedDeriv j
        (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)))).exists_norm_le
    exact ⟨max 0 B,le_max_left _ _,fun θ => (hB _ ⟨θ,rfl⟩).trans (le_max_right _ _)⟩
  choose B hB hb using hj
  refine ⟨∑ j ∈ Finset.range (n+1), B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro axis j hj θ
  rw [sourceConeCircle_rotated_deriv]
  exact (hb j (θ-axis)).trans (Finset.single_le_sum (fun k _ => hB k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology ComplexConjugate
theorem uniform_root_high_shell_inverse {sig δ T : ℝ}
    (hsig : 0 < sig) (hsmall : sig ≤ 1/4) (hδ : 0 < δ) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀, ∀ d e : RootEndpointData,
    0 < d.Q.side → 0 < e.Q.side →
    d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    (∀ b ∈ d.S, descriptorLength b ≤ N/2) →
    (∀ b ∈ e.S, descriptorLength b ≤ N/2) →
    ∀ U V : DyadicSquare, 0 < U.side → 0 < V.side →
    ∀ s : ℝ, U.side ≤ s → V.side ≤ s → 100*s ≤ dist U.center V.center →
    ∀ r : ℝ, (2:ℝ)^((N:ℝ)-1) ≤ r →
    ∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ dist x y →
    ‖Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ))*(rootPairMask d e N sig (x,y):ℂ) -
      sourceInverseCircleIntegral n r (x-y) (sourceConeCircle (sourceParentAxis U V))
        (rootPairSymbol d e N sig (x,y))‖ ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨n,hn⟩ := rotated_inverse_circle_power (T := T) (c := 1) (by norm_num) hsig
  obtain ⟨P,hP,hPb⟩ := sourceConeCircle_uniform_derivatives (4*(n+1)+2)
  obtain ⟨C,hC,N₁,h₁⟩ := uniform_root_pair_derivatives hsig 0 (4*(n+1)+2)
  obtain ⟨N₂,h₂⟩ := hn P C hP hC
  obtain ⟨N₃,h₃⟩ := root_stationary_slack hsig hsmall hδ
  refine ⟨n,max (max N₁ N₂) N₃,?_⟩
  intro N hN d e hd he hc₁ hc₂ hL₁ hL₂ U V hU hV s hUs hVs hsep r hr x hx y hy hxy
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN₃ : N₃ ≤ N := (le_max_right _ _).trans hN
  have hder := h₁ N hN₁ d e hd he hc₁ hc₂ (fun _ => 0) (fun _ => 0)
    (by simp) (by simp) (N/2) hL₁ hL₂ (fun _ => 1) (fun _ => 1) x y (by simp) (by simp)
  let f := fun θ => rootPairSymbol d e N sig (x,y) (sourceUnitDirection θ)
  have hf : ContDiff ℝ ∞ f := by
    simpa only [f,rootPairSymbol_inherited] using hder.1
  have hb : ∀ j ≤ 4*(n+1)+2, ∀ θ, ‖iteratedDeriv j f θ‖ ≤ C*sourceSymbolScale N sig (N/2)^j := by
    simpa only [f,rootPairSymbol_inherited] using hder.2
  let axis := sourceParentAxis U V
  obtain ⟨φ,hφ,hdir,hgeom⟩ := strong_separation_parent_angle U V hU hV hUs hVs hsep hx hy
  have hdir' : sourceUnitDirection (φ+axis) = sourceRadialUnit y x := by
    have hh := congrArg (sourceCircleRotate axis) hdir
    simpa only [axis,sourceCircleRotate_comp,sourceCircleRotate_add,neg_add_cancel,
      sourceCircleRotate_zero] using hh
  have hval : f (φ+axis) = (rootPairMask d e N sig (x,y):ℂ) := by
    change rootPairSymbol d e N sig (x,y) (sourceUnitDirection (φ+axis)) = _
    rw [hdir',rootPairSymbol_radial]
  have hslack := h₃ N hN₃ (N/2) (by omega) r (dist x y) hr hxy
  have hψ := sourceConeCircle_rotated_contDiff axis
  obtain ⟨hg₁,hg₂⟩ := sourceConeCircle_inverse_germs axis hφ
  have hpψ : Function.Periodic (fun θ => sourceConeCircle axis (sourceUnitDirection θ)) (2*Real.pi) :=
    fun θ => congrArg (sourceConeCircle axis) (sourceUnitDirection_periodic θ)
  have hpf : Function.Periodic f (2*Real.pi) :=
    fun θ => congrArg (rootPairSymbol d e N sig (x,y)) (sourceUnitDirection_periodic θ)
  have hh := h₂ N hN₂ hψ hf hpψ hpf (φ+axis) hg₁ hg₂
    (sourceSymbolScale_one_le N hsig.le (N/2))
    (by simpa only [one_mul] using hslack.1)
    (sourceSymbolScale_upper N hsig.le (Nat.div_le_self N 2))
    (by simpa only [neg_mul,one_mul] using hslack.2) (hPb axis) hb
  rw [hval] at hh
  rw [sourceInverseCircleIntegral_eq n r (φ+axis) hgeom hψ.continuous hf]
  simpa only [dist_eq_norm] using hh
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem uniform_root_weighted_inverse {sig δ T : ℝ}
    (hsig : 0 < sig) (hsmall : sig ≤ 1/4) (hδ : 0 < δ) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀, ∀ d e : RootEndpointData,
    0 < d.Q.side → 0 < e.Q.side →
    d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    (∀ b ∈ d.S, descriptorLength b ≤ N/2) →
    (∀ b ∈ e.S, descriptorLength b ≤ N/2) →
    ∀ U V : DyadicSquare, 0 < U.side → 0 < V.side →
    ∀ s : ℝ, U.side ≤ s → V.side ≤ s → 100*s ≤ dist U.center V.center →
    ∀ r : ℝ, (2:ℝ)^((N:ℝ)-1) ≤ r →
    ∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ dist x y →
    ‖(rootSpatialWeight d e N sig (x,y):ℂ)*Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ)) -
      (((dist x y)^(-(1/2:ℝ)):ℝ):ℂ) *
        sourceInverseCircleIntegral n r (x-y) (sourceConeCircle (sourceParentAxis U V))
          (rootPairSymbol d e N sig (x,y))‖ ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨n,N₁,h₁⟩ := uniform_root_high_shell_inverse (T := T+1) hsig hsmall hδ
  obtain ⟨N₂,h₂⟩ := fixed_constant_absorbed (by norm_num : (0:ℝ) < 1) (δ^(-(1/2:ℝ)))
  refine ⟨n,max N₁ N₂,?_⟩
  intro N hN d e hd he hc₁ hc₂ hL₁ hL₂ U V hU hV s hUs hVs hsep r hr x hx y hy hxy
  have hb := h₁ N ((le_max_left _ _).trans hN) d e hd he hc₁ hc₂ hL₁ hL₂
    U V hU hV s hUs hVs hsep r hr x hx y hy hxy
  have hw0 : 0 ≤ (dist x y)^(-(1/2:ℝ)) := Real.rpow_nonneg dist_nonneg _
  have hw : (dist x y)^(-(1/2:ℝ)) ≤ ((2:ℝ)^N)^(1:ℝ) :=
    (Real.rpow_le_rpow_of_nonpos hδ hxy (by norm_num)).trans (h₂ N ((le_max_right _ _).trans hN))
  have hexp : ((2:ℝ)^N)^(1:ℝ)*((2:ℝ)^N)^(-(T+1)) = ((2:ℝ)^N)^(-T) := by
    rw [← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]
    congr 1
    ring
  have heq : (rootSpatialWeight d e N sig (x,y):ℂ)*Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ)) -
      (((dist x y)^(-(1/2:ℝ)):ℝ):ℂ) *
        sourceInverseCircleIntegral n r (x-y) (sourceConeCircle (sourceParentAxis U V))
          (rootPairSymbol d e N sig (x,y)) =
      (((dist x y)^(-(1/2:ℝ)):ℝ):ℂ) *
        (Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ))*(rootPairMask d e N sig (x,y):ℂ) -
          sourceInverseCircleIntegral n r (x-y) (sourceConeCircle (sourceParentAxis U V))
            (rootPairSymbol d e N sig (x,y))) := by
    simp only [rootSpatialWeight,Complex.ofReal_mul]
    ring
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw0]
  exact (mul_le_mul hw hb (norm_nonneg _) (by positivity)).trans_eq hexp
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
theorem orderedDerivAssignments_length {ι : Type} [DecidableEq ι]
    (S : Finset ι) (n : ℕ) : (orderedDerivAssignments S n).length = S.card^n := by
  induction n with
  | zero => simp [orderedDerivAssignments]
  | succ n ih => simp [orderedDerivAssignments,List.length_flatMap,ih,pow_succ]
theorem orderedDerivAssignments_budget {ι : Type} [DecidableEq ι]
    (S : Finset ι) (n : ℕ) {k : ι → ℕ} (hk : k ∈ orderedDerivAssignments S n) :
    ∑ i ∈ S, k i = n := by
  induction n generalizing k with
  | zero => simp only [orderedDerivAssignments,List.mem_singleton] at hk; subst k; simp
  | succ n ih =>
    obtain ⟨l,hl,hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    have hi : i ∈ S := Finset.mem_toList.mp hi
    rw [Finset.sum_update_of_mem hi,Finset.sdiff_singleton_eq_erase]
    have he := Finset.add_sum_erase S l hi
    rw [ih hl] at he
    omega
theorem assignedDerivProduct_contDiff {ι : Type} (S : Finset ι)
    (f : ι → ℝ → ℂ) (k : ι → ℕ) (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (assignedDerivProduct S f k) :=
  contDiff_prod (fun i hi => AngularDifferentialExpr.smooth_iteratedDeriv (hf i hi) (k i))
theorem assignedDerivProduct_deriv {ι : Type} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℝ → ℂ) (k : ι → ℕ) (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) (x : ℝ) :
    deriv (assignedDerivProduct S f k) x =
      ∑ i ∈ S, assignedDerivProduct S f (Function.update k i (k i+1)) x := by
  unfold assignedDerivProduct
  rw [deriv_fun_finsetProd (fun i hi =>
    (AngularDifferentialExpr.smooth_iteratedDeriv (hf i hi) _).differentiable (by simp) |>.differentiableAt)]
  apply Finset.sum_congr rfl
  intro i hi
  have he : (fun j => iteratedDeriv (Function.update k i (k i+1) j) (f j) x) =
      Function.update (fun j => iteratedDeriv (k j) (f j) x) i (iteratedDeriv (k i+1) (f i) x) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [he,Finset.prod_update_of_mem hi]
  simp [iteratedDeriv_succ,smul_eq_mul,mul_comm,Finset.sdiff_singleton_eq_erase]
theorem contDiff_list_sum {α : Type} (L : List α) (g : α → ℝ → ℂ)
    (hg : ∀ i ∈ L, ContDiff ℝ ∞ (g i)) :
    ContDiff ℝ ∞ (fun x => (L.map (fun i => g i x)).sum) := by
  induction L with
  | nil => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0:ℂ)))
  | cons a L ih =>
    simpa using (hg a (by simp)).add (ih (fun i hi => hg i (by simp [hi])))
theorem deriv_list_sum {α : Type} (L : List α) (g : α → ℝ → ℂ)
    (hg : ∀ i ∈ L, ContDiff ℝ ∞ (g i)) (x : ℝ) :
    deriv (fun x => (L.map (fun i => g i x)).sum) x =
      (L.map (fun i => deriv (g i) x)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [deriv_fun_add ((hg a (by simp)).differentiable (by simp)).differentiableAt
      ((contDiff_list_sum L g (fun i hi => hg i (by simp [hi]))).differentiable (by simp)).differentiableAt]
    rw [ih (fun i hi => hg i (by simp [hi]))]
theorem iteratedDeriv_ordered_product {ι : Type} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) (n : ℕ) :
    iteratedDeriv n (fun x => ∏ i ∈ S, f i x) =
      fun x => ((orderedDerivAssignments S n).map (fun k => assignedDerivProduct S f k x)).sum := by
  induction n with
  | zero => simp [orderedDerivAssignments,assignedDerivProduct]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    rw [deriv_list_sum _ _ (fun k _ => assignedDerivProduct_contDiff S f k hf)]
    simp only [orderedDerivAssignments,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    rw [assignedDerivProduct_deriv S f k hf]
    simp
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem high_shell_gap {sig : ℝ} {N q a t : ℕ} {v : ℝ}
    (hq : sig*(N:ℝ) ≤ (q:ℝ)) (hw : a+100*q < t)
    (hv : (t:ℝ)-sig*N ≤ v) : 99*sig*N ≤ v-a := by
  have hw' : (a:ℝ)+100*(q:ℝ) < (t:ℝ) := by exact_mod_cast hw
  linarith
theorem high_shell_stationary_slack {sig v Λ : ℝ} (hsig : 0 ≤ sig)
    (N L a t : ℕ) (hL : 2*(L:ℝ) ≤ (t:ℝ)-a)
    (hgap : 99*sig*N ≤ v-a) (hv : (t:ℝ)-sig*N ≤ v)
    (hΛ : (2:ℝ)^(v-a) ≤ Λ) :
    ((2:ℝ)^N)^(90*sig) ≤ Λ ∧
    sourceSymbolScale N sig L^2/Λ ≤ ((2:ℝ)^N)^(-90*sig) := by
  have hn : 0 ≤ (N:ℝ)*sig := mul_nonneg (Nat.cast_nonneg _) hsig
  have hΛpos : 0 < Λ := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hΛ
  have hD : sourceSymbolScale N sig L ≤ (2:ℝ)^((v-a-90*(N:ℝ)*sig)/2) := by
    rw [sourceSymbolScale_dyadic]
    apply max_le <;> apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    · nlinarith
    · nlinarith
  have hD2 : sourceSymbolScale N sig L^2 ≤ (2:ℝ)^(v-a)*((2:ℝ)^N)^(-90*sig) := by
    apply (pow_le_pow_left₀ (sourceSymbolScale_pos N sig L).le hD 2).trans_eq
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    push_cast
    ring
  refine ⟨?_,(div_le_iff₀ hΛpos).mpr ?_⟩
  · apply le_trans _ hΛ
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    nlinarith
  · exact hD2.trans (by simpa [mul_comm] using
      mul_le_mul_of_nonneg_right hΛ (by positivity : 0 ≤ ((2:ℝ)^N)^(-90*sig)))
theorem high_shell_frequency {a v r d : ℝ}
    (hr : (2:ℝ)^(v-1) ≤ r) (hd : 96*(2:ℝ)^(-a) ≤ d) :
    (2:ℝ)^(v-a) ≤ r*d := by
  have hprod := mul_le_mul hr hd (by positivity : 0 ≤ 96*(2:ℝ)^(-a))
    ((Real.rpow_pos_of_pos (by norm_num) _).trans_le hr).le
  have he : (2:ℝ)^(v-1)*(96*(2:ℝ)^(-a)) = 48*(2:ℝ)^(v-a) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
    rw [show v-a = v+(-a) by ring,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    ring
  rw [he] at hprod
  linarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (v-a)]
namespace PositiveDistanceData
theorem actual_high_shell_stationary_slack (d : PositiveDistanceData)
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) (hsig : 0 ≤ d.sig)
    (hq : d.sig*d.N ≤ (d.q:ℝ)) (hw : d.a+100*d.q < d.t)
    {v r : ℝ} (hv : (d.t:ℝ)-d.sig*d.N ≤ v) (hr : (2:ℝ)^(v-1) ≤ r)
    {z : Plane × Plane} (hx : z.1 ∈ (d.Q.descendant d.X).carrier)
    (hy : z.2 ∈ (d.Q.descendant d.Y).carrier) :
    ((2:ℝ)^d.N)^(90*d.sig) ≤ r*dist z.1 z.2 ∧
    sourceSymbolScale d.N d.sig ((d.t-d.a)/2)^2/(r*dist z.1 z.2) ≤
      ((2:ℝ)^d.N)^(-90*d.sig) := by
  have hat : d.a ≤ d.t := by omega
  have hl : 2*(((d.t-d.a)/2:ℕ):ℝ) ≤ (d.t:ℝ)-d.a := by
    have hh : 2*((d.t-d.a)/2) ≤ d.t-d.a := by omega
    have := (show (2:ℝ)*(((d.t-d.a)/2:ℕ):ℝ) ≤ ((d.t-d.a:ℕ):ℝ) by exact_mod_cast hh)
    simpa [Nat.cast_sub hat] using this
  have hd := (le_div_iff₀ (by positivity)).mp (d.separated_distance_ratio hQ hs hx hy).1
  exact high_shell_stationary_slack hsig d.N _ d.a d.t hl
    (high_shell_gap hq hw hv) hv (high_shell_frequency hr hd)
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem high_shell_descriptor_scale {sig v : ℝ} (hsig : 0 ≤ sig)
    (N l a t : ℕ) (hl : 2*(l:ℝ) ≤ (t:ℝ)-a)
    (hgap : 0 ≤ v-a) (hv : (t:ℝ)-sig*N ≤ v) :
    (sourceAngularRadius N sig l)⁻¹ ≤ (2:ℝ)^((v-a)/2) := by
  rw [sourceAngularRadius_inv]
  apply max_le
  · exact Real.one_le_rpow (by norm_num) (by linarith)
  · rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    nlinarith [mul_nonneg (Nat.cast_nonneg N) hsig]
theorem high_shell_extracted_scale {ι : Type} (S : Finset ι)
    (b : ι → PolicyDescriptor) (k : ι → ℕ) {sig v : ℝ}
    (hsig : 0 ≤ sig) (N a t j : ℕ)
    (hl : ∀ i ∈ S, 2*(descriptorLength (b i):ℝ) ≤ (t:ℝ)-a)
    (hgap : 0 ≤ v-a) (hv : (t:ℝ)-sig*N ≤ v) (hk : ∑ i ∈ S, k i ≤ 2*j) :
    (∏ i ∈ S, ((sourceAngularRadius N sig (descriptorLength (b i)))⁻¹)^(k i)) ≤
      (2:ℝ)^((j:ℝ)*(v-a)) := by
  calc
    _ ≤ ∏ i ∈ S, ((2:ℝ)^((v-a)/2))^(k i) := by
      apply Finset.prod_le_prod (fun index _ =>
        pow_nonneg (inv_nonneg.mpr (sourceAngularRadius_pos N sig (descriptorLength (b index))).le) _)
      intro i hi
      exact pow_le_pow_left₀ (inv_nonneg.mpr (sourceAngularRadius_pos _ _ _).le)
        (high_shell_descriptor_scale hsig N _ a t (hl i hi) hgap hv) _
    _ = ((2:ℝ)^((v-a)/2))^(∑ i ∈ S, k i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ ((2:ℝ)^((v-a)/2))^(2*j) :=
      pow_le_pow_right₀ (Real.one_le_rpow (by norm_num) (by linarith)) hk
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
theorem high_shell_inverse_power_split (a v r d : ℝ) (j : ℕ) :
    ((r*d)⁻¹)^j = ((2:ℝ)^(-(j:ℝ)*(v-a))) *
      ((r/(2:ℝ)^v)⁻¹)^j * ((d/(2:ℝ)^(-a))⁻¹)^j := by
  have hp : (2:ℝ)^(v-a) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have he : (2:ℝ)^(-(j:ℝ)*(v-a)) = (((2:ℝ)^(v-a))⁻¹)^j := by
    rw [← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  rw [he,← mul_pow,← mul_pow]
  congr 1
  rw [inv_div,inv_div,mul_inv_rev]
  have he : (2:ℝ)^v*(2:ℝ)^(-a) = (2:ℝ)^(v-a) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; rfl
  symm
  calc
    _ = r⁻¹*d⁻¹*(((2:ℝ)^(v-a))⁻¹*((2:ℝ)^v*(2:ℝ)^(-a))) := by ring
    _ = _ := by rw [he,inv_mul_cancel₀ hp]; ring
theorem high_shell_weight_cancellation {r d s : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hs : 0 < s) :
    (d/s)^(-(1/2:ℝ))*(r*d)^(1/2:ℝ) = (r*s)^(1/2:ℝ) := by
  rw [Real.div_rpow hd.le hs.le, Real.mul_rpow hr.le hd.le,
    Real.mul_rpow hr.le hs.le]
  have he : d^(-(1/2:ℝ))*d^(1/2:ℝ) = 1 := by
    rw [← Real.rpow_add hd]; norm_num
  have hs' : s^(-(1/2:ℝ)) = (s^(1/2:ℝ))⁻¹ := Real.rpow_neg hs.le _
  rw [hs',div_inv_eq_mul]
  calc
    _ = r^(1/2:ℝ)*s^(1/2:ℝ)*(d^(-(1/2:ℝ))*d^(1/2:ℝ)) := by ring
    _ = _ := by rw [he,mul_one]
theorem high_shell_energy_prefactor (a v : ℝ) :
    (2:ℝ)^(-a)*(2:ℝ)^v*(2:ℝ)^(v-a) = (2:ℝ)^(2*(v-a)) := by
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem normalizedMaskFactor_extract {w : ℝ → ℝ} {d : ℝ} (hd : d ≠ 0)
    (k : ℕ) (θ : ℝ) :
    (d⁻¹)^k * normalizedMaskFactor w d k θ = iteratedDeriv k w θ := by
  unfold normalizedMaskFactor
  rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ hd,one_pow,one_mul]
theorem assignedDerivProduct_normalized {ι : Type} (S : Finset ι)
    (w : ι → ℝ → ℝ) (d : ι → ℝ) (k : ι → ℕ)
    (hw : ∀ i ∈ S, ContDiff ℝ ∞ (w i)) (hd : ∀ i ∈ S, d i ≠ 0) (θ : ℝ) :
    assignedDerivProduct S (fun i t => (w i t : ℂ)) k θ =
      ((∏ i ∈ S, (d i)⁻¹^(k i) : ℝ):ℂ) *
        ((∏ i ∈ S, normalizedMaskFactor (w i) (d i) (k i) θ : ℝ):ℂ) := by
  simp only [assignedDerivProduct,← Complex.ofReal_mul,← Finset.prod_mul_distrib,Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [normalizedMaskFactor_extract (hd i hi),iteratedDeriv_ofReal (hw i hi)]
 theorem actual_assignment_normalized {ι : Type} (S : Finset ι)
    (b : ι → PolicyDescriptor) (k : ι → ℕ) (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (x : ι → Plane) (θ : ℝ) :
    assignedDerivProduct S
      (fun a t => (descriptorAngleMask Q ρ m N lam sig J i (b a) (x a) t : ℂ)) k θ =
      ((∏ a ∈ S, (sourceAngularRadius N sig (descriptorLength (b a)))⁻¹^(k a) : ℝ):ℂ) *
        (inheritedMaskProduct S b k Q ρ m N lam sig J i x θ : ℂ) := by
  exact assignedDerivProduct_normalized S _ _ k
    (fun a _ => descriptorAngleMask_contDiff Q hQ ρ m N lam sig J i (b a) (x a))
    (fun a _ => (sourceAngularRadius_pos _ _ _).ne') θ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
namespace AngularDifferentialExpr
theorem terms_order (p : AngularDifferentialExpr) {a : ℂ × ℕ} (ha : a ∈ p.terms) :
    a.2 ≤ p.order := by
  induction p generalizing a with
  | term c k =>
    have he : a = (c,k) := List.mem_singleton.mp ha
    subst a
    exact le_rfl
  | add p q hp hq =>
    obtain ha | ha := List.mem_append.mp ha
    · exact (hp ha).trans (le_max_left _ _)
    · exact (hq ha).trans (le_max_right _ _)
  | comp p q hp hq =>
    obtain ⟨b,hb,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    exact Nat.add_le_add (hp hb) (hq hc)
theorem terms_cost (p : AngularDifferentialExpr) :
    (p.terms.map (fun a => ‖a.1‖)).sum = p.cost := by
  induction p with
  | term c k => simp [terms,cost]
  | add p q hp hq => simp [terms,cost,hp,hq]
  | comp p q hp hq =>
    simp only [terms,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,
      Function.comp_def,norm_mul,List.sum_map_mul_left,List.sum_map_mul_right,hp,hq,cost]
theorem terms_derivative (p : AngularDifferentialExpr) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (p.apply f) x =
      (p.terms.map (fun a => a.1*iteratedDeriv (n+a.2) f x)).sum := by
  induction p generalizing f n with
  | term c k => simp [terms,apply,iteratedDeriv_const_mul_field,iteratedDeriv_iterated]
  | add p q hp hq =>
    simp only [terms,List.map_append,List.sum_append,apply]
    rw [iteratedDeriv_fun_add (smooth_finite (p.apply_contDiff hf) n x)
      (smooth_finite (q.apply_contDiff hf) n x),hp hf,hq hf]
  | comp p q hp hq =>
    change iteratedDeriv n (p.apply (q.apply f)) x = _
    rw [hp (q.apply_contDiff hf)]
    simp only [terms,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,
      Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    rw [hq hf,← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    simp [Nat.add_assoc,mul_assoc]
theorem terms_apply (p : AngularDifferentialExpr) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    p.apply f x = (p.terms.map (fun a => a.1*iteratedDeriv a.2 f x)).sum := by
  simpa using p.terms_derivative hf 0 x
end AngularDifferentialExpr
theorem inverseStationaryOperator_terms (j : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    inverseStationaryOperator j f x =
      ((inverseStationaryExpr j).terms.map (fun a => a.1*iteratedDeriv a.2 f x)).sum :=
  (inverseStationaryExpr j).terms_apply hf x
theorem inverseStationaryOperator_terms_order (j : ℕ) {a : ℂ × ℕ}
    (ha : a ∈ (inverseStationaryExpr j).terms) : a.2 ≤ 2*j :=
  ((inverseStationaryExpr j).terms_order ha).trans (inverseStationaryExpr_order j)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
theorem inverseLeibnizTerms_budget {ι : Type} [DecidableEq ι] (j : ℕ) (S : Finset ι)
    {a : ℂ × (ι → ℕ)} (ha : a ∈ inverseLeibnizTerms j S) :
    ∑ i ∈ S, a.2 i ≤ 2*j := by
  obtain ⟨b,hb,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  rw [orderedDerivAssignments_budget S b.2 hk]
  exact inverseStationaryOperator_terms_order j hb
theorem inverseLeibnizTerms_expansion {ι : Type} [DecidableEq ι] (j : ℕ) (S : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) (x : ℝ) :
    inverseStationaryOperator j (fun x => ∏ i ∈ S, f i x) x =
      ((inverseLeibnizTerms j S).map (fun a => a.1*assignedDerivProduct S f a.2 x)).sum := by
  rw [inverseStationaryOperator_terms j (contDiff_prod hf)]
  simp only [inverseLeibnizTerms,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,
    Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [iteratedDeriv_ordered_product S f hf a.2]
  exact (List.sum_map_mul_left _ _ _).symm
theorem inverseLeibnizTerms_cost {ι : Type} [DecidableEq ι] (j : ℕ) (S : Finset ι) :
    ((inverseLeibnizTerms j S).map (fun a => ‖a.1‖)).sum ≤
      (inverseStationaryExpr j).cost * (max 1 (S.card:ℝ))^(2*j) := by
  simp only [inverseLeibnizTerms,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,
    Function.comp_def]
  calc
    _ ≤ ((inverseStationaryExpr j).terms.map
        (fun a => ‖a.1‖*(max 1 (S.card:ℝ))^(2*j))).sum := by
      apply List.sum_le_sum
      intro a ha
      simp only [List.map_const',List.sum_replicate,orderedDerivAssignments_length,nsmul_eq_mul,
        Nat.cast_pow]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right 1 (S.card:ℝ)) a.2).trans
        (pow_le_pow_right₀ (le_max_left _ _) (inverseStationaryOperator_terms_order j ha))
    _ = _ := by rw [List.sum_map_mul_right,AngularDifferentialExpr.terms_cost]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem rootAngleFactor_contDiff (d e : RootEndpointData) (hd : 0 < d.Q.side) (he : 0 < e.Q.side)
    (N : ℕ) (sig : ℝ) (z : Plane × Plane) (b : RootMaskIndex) :
    ContDiff ℝ ∞ (rootAngleFactor d e N sig z b) := by
  cases b with
  | inl b => exact descriptorAngleMask_contDiff _ hd _ _ _ _ _ _ _ _ _
  | inr b => exact descriptorAngleMask_contDiff _ he _ _ _ _ _ _ _ _ _
theorem rootPairSymbol_product (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) (θ : ℝ) :
    rootPairSymbol d e N sig z (sourceUnitDirection θ) =
      ∏ b ∈ rootMaskIndices d e, (rootAngleFactor d e N sig z b θ : ℂ) := by
  simp [rootPairSymbol,RootEndpointData.mask,descriptorListMask,rootMaskIndices,
    Finset.prod_disjSum,rootAngleFactor,descriptorAngleMask,Complex.ofReal_prod]
theorem root_assignment_normalized (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ)
    (k : RootMaskIndex → ℕ) (z : Plane × Plane) (θ : ℝ) :
    assignedDerivProduct (rootMaskIndices d e) (fun b t => (rootAngleFactor d e N sig z b t : ℂ)) k θ =
      (rootAssignmentScale d e N sig k : ℂ) *
        (d.symbol N sig (fun b => k (.inl b)) (fun _ => 1) z.1 (sourceUnitDirection θ) *
          conj (e.symbol N sig (fun b => k (.inr b)) (fun _ => 1) z.2 (sourceUnitDirection θ))) := by
  rw [assignedDerivProduct_normalized _ _ _ k
    (fun b _ => rootAngleFactor_contDiff d e hd he N sig z b)
    (fun b _ => (sourceAngularRadius_pos N sig (descriptorLength (rootMaskDescriptor b))).ne') θ]
  congr 1
  simp only [RootEndpointData.symbol,inheritedCircleSymbol_comp,one_mul,Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  congr 1
  simp [rootMaskIndices,Finset.prod_disjSum,rootAngleFactor,rootMaskDescriptor,inheritedMaskProduct]
theorem rootPairSymbol_inverse_leibniz (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) (j : ℕ) (θ : ℝ) :
    inverseStationaryOperator j (fun t => rootPairSymbol d e N sig z (sourceUnitDirection t)) θ =
      ((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun a =>
        a.1 * ((rootAssignmentScale d e N sig a.2 : ℂ) *
          (d.symbol N sig (fun b => a.2 (.inl b)) (fun _ => 1) z.1 (sourceUnitDirection θ) *
            conj (e.symbol N sig (fun b => a.2 (.inr b)) (fun _ => 1) z.2 (sourceUnitDirection θ)))))).sum := by
  simp_rw [rootPairSymbol_product]
  rw [inverseLeibnizTerms_expansion j (rootMaskIndices d e)
    (fun b t => (rootAngleFactor d e N sig z b t : ℂ))
    (fun b _ => Complex.ofRealCLM.contDiff.comp (rootAngleFactor_contDiff d e hd he N sig z b))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [root_assignment_normalized d e hd he N sig a.2 z θ]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem quarterTurn_smul (r : ℝ) (v : Plane) : quarterTurn (r • v) = r • quarterTurn v := by
  ext i
  fin_cases i <;> simp [quarterTurn]
theorem graph_chart_endpoints (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : u+v ≠ 0) : u = graphB (graphChartZ u v) (u+v) ∧
      v = graphA (graphChartZ u v) (u+v) := by
  have hd := graph_chart_difference u v hu hv hw
  constructor
  · rw [graphB, ← hd, smul_add, smul_sub]
    module
  · rw [graphA, ← hd, smul_sub, smul_add, smul_sub]
    module
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
theorem graphSignPlus_contDiff : ContDiff ℝ ∞ graphSignPlus := by
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_fst.add contDiff_snd).norm_sq ℝ).sub contDiff_const |>.div_const 2)
theorem graphSignMinus_contDiff : ContDiff ℝ ∞ graphSignMinus :=
  contDiff_const.sub graphSignPlus_contDiff
theorem graphSignPartition_bounds (p : Plane × Plane) :
    0 ≤ graphSignPlus p ∧ graphSignPlus p ≤ 1 ∧
    0 ≤ graphSignMinus p ∧ graphSignMinus p ≤ 1 ∧
    graphSignPlus p+graphSignMinus p = 1 := by
  have h₀ := Real.smoothTransition.nonneg ((‖p.1+p.2‖^2-1)/2)
  have h₁ := Real.smoothTransition.le_one ((‖p.1+p.2‖^2-1)/2)
  dsimp [graphSignPlus, graphSignMinus]
  exact ⟨h₀, h₁, sub_nonneg.mpr h₁, sub_le_self _ h₀, by ring⟩
theorem circleGraphSignPartition (p : UnitCircle × UnitCircle) :
    0 ≤ circleGraphSignPlus p ∧ 0 ≤ circleGraphSignMinus p ∧
      circleGraphSignPlus p+circleGraphSignMinus p = 1 :=
  ⟨(graphSignPartition_bounds (p.1,p.2)).1,
    (graphSignPartition_bounds (p.1,p.2)).2.2.1,
    (graphSignPartition_bounds (p.1,p.2)).2.2.2.2⟩
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem continuous_circle_of_direction {E : Type} [TopologicalSpace E]
    (f : UnitCircle → E) (hf : Continuous (fun θ => f (sourceUnitDirection θ))) :
    Continuous f := by
  let A := Icc (-Real.pi) Real.pi
  let : CompactSpace A := isCompact_iff_compactSpace.mp (show IsCompact A from isCompact_Icc)
  let q : A → UnitCircle := fun θ => sourceUnitDirection θ
  have hq : Continuous q := continuous_sourceUnitDirection.comp continuous_subtype_val
  have hs : Function.Surjective q := by
    intro ω
    exact ⟨⟨sourceAngle ω, (Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩,
      sourceUnitDirection_sourceAngle ω⟩
  exact (hq.isClosedMap.isQuotientMap hq hs).continuous_iff.mpr
    (hf.comp continuous_subtype_val)
theorem inheritedCircleSymbol_continuous {ι : Type} (S : Finset ι)
    (b : ι → PolicyDescriptor) (k : ι → ℕ) (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (h : Plane → ℂ) (x : Plane) :
    Continuous (inheritedCircleSymbol S b k Q ρ m N lam sig J i h x) :=
  continuous_circle_of_direction _
    (inheritedCircleSymbol_contDiff S b k Q hQ ρ m N lam sig J i h x).continuous
theorem sourceConeCircle_continuous (axis : ℝ) : Continuous (sourceConeCircle axis) :=
  continuous_circle_of_direction _ (sourceConeCircle_rotated_contDiff axis).continuous
theorem circleGraphSignPlus_continuous : Continuous circleGraphSignPlus := by
  exact graphSignPlus_contDiff.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
theorem circleGraphSignMinus_continuous : Continuous circleGraphSignMinus := by
  exact graphSignMinus_contDiff.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
theorem sourcePlaneWave_continuous (x : Plane) :
    Continuous (fun p : ℝ × UnitCircle => sourcePlaneWave p.1 p.2 x) := by
  unfold sourcePlaneWave
  fun_prop
theorem graphBinWeight_continuous (n j k : ℕ) : Continuous (graphBinWeight n j k) :=
  ((circleAngularBin_continuous n j).comp continuous_fst).mul
    ((circleAngularBin_continuous n k).comp continuous_snd)
theorem graphDistanceWeight_continuous (axis : ℝ) (n j k : ℕ) :
    Continuous (graphDistanceWeight axis n j k) := by
  exact ((Complex.continuous_ofReal.comp (graphBinWeight_continuous n j k)).mul
    ((sourceConeCircle_continuous axis).comp continuous_fst)).mul
      (Complex.continuous_conj.comp ((sourceConeCircle_continuous axis).comp continuous_snd))
theorem graphProductWeight_continuous (plus : Bool) (n j k : ℕ) :
    Continuous (graphProductWeight plus n j k) := by
  cases plus <;> exact Complex.continuous_ofReal.comp
    ((graphBinWeight_continuous n j k).mul (by first
      | exact circleGraphSignMinus_continuous
      | exact circleGraphSignPlus_continuous))
theorem graphProductWeight_partition (n j k : ℕ) (p : UnitCircle × UnitCircle) :
    graphProductWeight true n j k p + graphProductWeight false n j k p =
      (graphBinWeight n j k p : ℂ) := by
  simp only [graphProductWeight, Bool.false_eq_true, ↓reduceIte, ← Complex.ofReal_add]
  rw [← mul_add, (circleGraphSignPartition p).2.2, mul_one]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem continuous_interval_integral_swap {f : ℝ → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f)) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x in a..b, ∫ y in c..d, f x y) =
      ∫ y in c..d, ∫ x in a..b, f x y := by
  have hi : IntegrableOn (Function.uncurry f) ((Icc a b) ×ˢ (Icc c d)) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi' : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simpa only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    using integral_integral_swap hi'
theorem periodic_half_difference_integral {f : ℝ → ℂ}
    (hp : Function.Periodic f (2*Real.pi)) (θ : ℝ) :
    (∫ u in (-Real.pi)..Real.pi, f u) =
      (2 : ℝ) • ∫ α in (-Real.pi/2)..(Real.pi/2), f (θ-2*α) := by
  rw [intervalIntegral.smul_integral_comp_sub_mul]
  have h := hp.intervalIntegral_add_eq (-Real.pi) (θ-Real.pi)
  convert h using 1 <;> congr 1 <;> ring
theorem periodic_mean_angle_integral {F : ℝ → ℝ → ℂ}
    (hp : ∀ u v, F (u+2*Real.pi) (v+2*Real.pi) = F u v) (α : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, F θ (θ-2*α)) =
      ∫ φ in (-Real.pi)..Real.pi, F (φ+α) (φ-α) := by
  let g : ℝ → ℂ := fun θ => F θ (θ-2*α)
  have hg : Function.Periodic g (2*Real.pi) := by
    intro θ
    dsimp [g]
    rw [show θ+2*Real.pi-2*α = (θ-2*α)+2*Real.pi by ring]
    exact hp θ (θ-2*α)
  have he : (fun φ => F (φ+α) (φ-α)) = fun φ => g (φ+α) := by
    funext φ
    dsimp [g]
    congr 1
    ring
  rw [he, intervalIntegral.integral_comp_add_right]
  have h := hg.intervalIntegral_add_eq (-Real.pi) (-Real.pi+α)
  convert h using 1 <;> congr 1 <;> ring
theorem graph_torus_mean_half_difference {F : ℝ → ℝ → ℂ}
    (hF : Continuous (Function.uncurry F))
    (h₁ : ∀ v, Function.Periodic (fun u => F u v) (2*Real.pi))
    (h₂ : ∀ u, Function.Periodic (F u) (2*Real.pi)) :
    (∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi, F θ₁ θ₂) =
      (2 : ℝ) • ∫ α in (-Real.pi/2)..(Real.pi/2),
        ∫ φ in (-Real.pi)..Real.pi, F (φ+α) (φ-α) := by
  have he : (fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi, F θ₁ θ₂) =
      fun θ₁ => (2 : ℝ) • ∫ α in (-Real.pi/2)..(Real.pi/2), F θ₁ (θ₁-2*α) := by
    funext θ₁
    exact periodic_half_difference_integral (h₂ θ₁) θ₁
  rw [he]
  rw [intervalIntegral.integral_smul]
  have hc : Continuous (fun p : ℝ × ℝ => F p.1 (p.1-2*p.2)) :=
    hF.comp (continuous_fst.prodMk (continuous_fst.sub (continuous_const.mul continuous_snd)))
  rw [continuous_interval_integral_swap (f := fun θ α => F θ (θ-2*α)) hc (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])]
  congr 1
  apply intervalIntegral.integral_congr
  intro α hα
  exact periodic_mean_angle_integral (fun u v => (h₁ (v+2*Real.pi) u).trans (h₂ u v)) α
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceArcLength_pair_integral_period {F : UnitCircle → UnitCircle → ℂ}
    (hF : Measurable (Function.uncurry F)) :
    (∫ u, ∫ v, F u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        F (sourceUnitDirection θ₁) (sourceUnitDirection θ₂) := by
  rw [sourceArcLength_integral_period hF.stronglyMeasurable.integral_prod_right.aestronglyMeasurable]
  apply intervalIntegral.integral_congr
  intro θ _
  exact sourceArcLength_integral_period
    (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
theorem arctan_interval_integral (g : ℝ → ℂ) :
    (∫ α in (-Real.pi/2)..(Real.pi/2), g α) =
      ∫ z : ℝ, (1+z^2)⁻¹ • g (Real.arctan z) := by
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun z (_ : z ∈ (univ : Set ℝ)) => (Real.hasDerivAt_arctan' z).hasDerivWithinAt)
    Real.arctan_injective.injOn g
  have habs (z : ℝ) : |(1+z^2)⁻¹| = (1+z^2)⁻¹ := abs_of_nonneg (by positivity)
  simp only [image_univ, Real.range_arctan, Measure.restrict_univ, habs] at he
  rw [intervalIntegral.integral_of_le
    (by simpa only [neg_div] using neg_le_self (half_pos Real.pi_pos).le),
    integral_Ioc_eq_integral_Ioo]
  simpa only [neg_div] using he
theorem sourceArcLength_pair_graph_angles {F : UnitCircle → UnitCircle → ℂ}
    (hF : Measurable (Function.uncurry F))
    (hc : Continuous (fun p : ℝ × ℝ =>
      F (sourceUnitDirection p.1) (sourceUnitDirection p.2))) :
    (∫ u, ∫ v, F u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, (2/(1+z^2)) • ∫ φ in (-Real.pi)..Real.pi,
        F (sourceUnitDirection (φ+Real.arctan z))
          (sourceUnitDirection (φ-Real.arctan z)) := by
  rw [sourceArcLength_pair_integral_period hF,
    graph_torus_mean_half_difference (F := fun u v => F (sourceUnitDirection u)
      (sourceUnitDirection v)) hc
      (fun v u => congrArg (fun w => F w (sourceUnitDirection v)) (sourceUnitDirection_periodic u))
      (fun u v => congrArg (F (sourceUnitDirection u)) (sourceUnitDirection_periodic v)),
    arctan_interval_integral, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  rw [smul_smul, div_eq_mul_inv]
theorem sourceArcLength_pair_rotate_right (axis : ℝ)
    {F : UnitCircle → UnitCircle → ℂ} (hF : Measurable (Function.uncurry F)) :
    (∫ u, ∫ v, F u (sourceCircleRotate axis v) ∂sourceArcLength ∂sourceArcLength) =
      ∫ u, ∫ v, F u v ∂sourceArcLength ∂sourceArcLength := by
  apply integral_congr_ae
  filter_upwards with u
  exact sourceCircleRotate_integral axis (hF.comp (measurable_const.prodMk measurable_id))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
theorem sourceDirection_add_arctan (φ z : ℝ) :
    sourceDirection (φ+Real.arctan z) =
      (Real.sqrt (1+z^2))⁻¹ • (sourceDirection φ+z • quarterTurn (sourceDirection φ)) := by
  ext i
  fin_cases i <;>
    simp [sourceDirection, quarterTurn, Complex.orthonormalBasisOneI_repr_apply,
      Real.cos_add, Real.sin_add, Real.cos_arctan, Real.sin_arctan,
      -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring
theorem sourceDirection_sub_arctan (φ z : ℝ) :
    sourceDirection (φ-Real.arctan z) =
      (Real.sqrt (1+z^2))⁻¹ • (sourceDirection φ-z • quarterTurn (sourceDirection φ)) := by
  simpa only [Real.arctan_neg, neg_sq, neg_smul, sub_eq_add_neg] using
    sourceDirection_add_arctan φ (-z)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graph_radial_interval_normalization (f : ℝ → ℂ) {R : ℝ}
    (hR : 0 < R) (a b : ℝ) :
    R⁻¹ • (∫ r in (R*a)..(R*b), f r) = ∫ t in a..b, f (R*t) := by
  rw [intervalIntegral.integral_comp_mul_left f hR.ne']
theorem graph_radial_angular_density_interval (f : ℝ → ℂ) (z a b : ℝ) :
    (2/(1+z^2)) • (∫ t in a..b, f t) =
      (Real.sqrt (1+z^2))⁻¹ •
        ∫ ρ in (2*a/Real.sqrt (1+z^2))..(2*b/Real.sqrt (1+z^2)),
          f (ρ*Real.sqrt (1+z^2)/2) := by
  have hs : 0 < Real.sqrt (1+z^2) := Real.sqrt_pos.2 (by positivity)
  have he : (fun ρ => f (ρ*Real.sqrt (1+z^2)/2)) =
      fun ρ => f (ρ*(Real.sqrt (1+z^2)/2)) := by
    funext ρ
    congr 1
    ring
  have ha : (2*a/Real.sqrt (1+z^2))*(Real.sqrt (1+z^2)/2) = a := by field_simp
  have hb : (2*b/Real.sqrt (1+z^2))*(Real.sqrt (1+z^2)/2) = b := by field_simp
  rw [he, intervalIntegral.integral_comp_mul_right f (half_pos hs).ne', ha, hb, smul_smul]
  congr 1
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1+z^2)
  field_simp
  nlinarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem continuous_radial_interval_integral
    {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {f : X → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) {a b : ℝ} (hab : a ≤ b) :
    Continuous (fun x => ∫ t in a..b, f x t) := by
  have h := continuous_parametric_integral_of_continuous (μ := volume) (s := Icc a b) hf isCompact_Icc
  simpa only [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc] using h
theorem circle_pair_radial_interval_swap {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, ∫ u, ∫ v, F t u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ u, ∫ v, (∫ t in a..b, F t u v) ∂sourceArcLength ∂sourceArcLength := by
  let μ := sourceArcLength.prod sourceArcLength
  have hi : Integrable (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2)
      ((volume.restrict (Ioc a b)).prod μ) := by
    have hc : IntegrableOn (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2)
        ((Icc a b) ×ˢ univ) (volume.prod μ) :=
      hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
    rw [show (volume.restrict (Ioc a b)).prod μ =
      (volume.prod μ).restrict ((Ioc a b) ×ˢ univ) by
        simpa only [Measure.restrict_univ] using Measure.prod_restrict (μ := volume) (ν := μ) (Ioc a b) univ]
    exact hc.mono_set (Set.prod_mono Ioc_subset_Icc_self (Subset.refl _))
  have hs (t : ℝ) : Integrable (fun p : UnitCircle × UnitCircle => F t p.1 p.2) μ := by
    have hc : Continuous (fun p : UnitCircle × UnitCircle => F t p.1 p.2) :=
      hF.comp (continuous_const.prodMk continuous_id)
    simpa only [integrableOn_univ] using
      (hc.continuousOn.integrableOn_compact (μ := μ) isCompact_univ)
  simp only [intervalIntegral.integral_of_le hab]
  calc
    _ = ∫ t in Ioc a b, ∫ p, F t p.1 p.2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with t
      exact (integral_prod _ (hs t)).symm
    _ = ∫ p, (∫ t in Ioc a b, F t p.1 p.2) ∂μ := integral_integral_swap hi
    _ = _ := integral_prod _ hi.integral_prod_right
theorem sourceArcLength_pair_graph_radial_interval
    {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, ∫ u, ∫ v, F t u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, (Real.sqrt (1+z^2))⁻¹ • ∫ φ in (-Real.pi)..Real.pi,
        ∫ ρ in (2*a/Real.sqrt (1+z^2))..(2*b/Real.sqrt (1+z^2)),
          F (ρ*Real.sqrt (1+z^2)/2)
            (sourceUnitDirection (φ+Real.arctan z))
            (sourceUnitDirection (φ-Real.arctan z)) := by
  let G : UnitCircle → UnitCircle → ℂ := fun u v => ∫ t in a..b, F t u v
  have hc : Continuous (Function.uncurry G) :=
    continuous_radial_interval_integral (f := fun (p : UnitCircle × UnitCircle) t => F t p.1 p.2)
      (hF.comp continuous_swap) hab
  rw [circle_pair_radial_interval_swap hF hab]
  change (∫ u, ∫ v, G u v ∂sourceArcLength ∂sourceArcLength) = _
  rw [sourceArcLength_pair_graph_angles hc.measurable
    (hc.comp (continuous_sourceUnitDirection.prodMap continuous_sourceUnitDirection))]
  apply integral_congr_ae
  filter_upwards with z
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro φ hφ
  exact graph_radial_angular_density_interval
    (fun t => F t (sourceUnitDirection (φ+Real.arctan z))
      (sourceUnitDirection (φ-Real.arctan z))) z a b
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem graphCartesianFrequency_polar (p : GraphLiftSpace) :
    graphCartesianFrequency (graphPolarMap p) = p 0 • sourceDirection (p 1) := by
  ext i
  fin_cases i <;> simp [graphCartesianFrequency, graphPolarMap, sourceDirection,
    Complex.orthonormalBasisOneI_repr_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
theorem graphLiftMap_endpoint_frequencies (p : GraphLiftSpace) :
    (graphLiftMap p) 0 • sourceDirection ((graphLiftMap p) 1) =
      graphB (p 2) (graphCartesianFrequency (graphPolarMap p)) ∧
    (graphLiftMap p) 0 • sourceDirection ((graphLiftMap p) 2) =
      graphA (p 2) (graphCartesianFrequency (graphPolarMap p)) := by
  have hs : Real.sqrt (1+(p 2)^2) ≠ 0 := by positivity
  have hscale : p 0*Real.sqrt (1+(p 2)^2)/2*(Real.sqrt (1+(p 2)^2))⁻¹ = (1/2:ℝ)*p 0 := by
    field_simp
  rw [graphCartesianFrequency_polar]
  constructor
  · change (p 0*Real.sqrt (1+(p 2)^2)/2) • sourceDirection (p 1+Real.arctan (p 2)) = _
    rw [sourceDirection_add_arctan, smul_smul]
    rw [hscale,graphB,quarterTurn_smul,smul_comm (p 2),← smul_add,smul_smul]
  · change (p 0*Real.sqrt (1+(p 2)^2)/2) • sourceDirection (p 1-Real.arctan (p 2)) = _
    rw [sourceDirection_sub_arctan, smul_smul]
    rw [hscale,graphA,quarterTurn_smul,smul_comm (p 2),← smul_sub,smul_smul]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graphPolarRectangle_subset {a b : ℝ} (ha : 0 < a) :
    graphPolarRectangle a b ⊆ polarCoord.target := by
  intro p hp
  exact ⟨ha.trans hp.1.1, hp.2⟩
theorem graph_polar_rectangle_integral (f : ℝ × ℝ → ℂ)
    (hf : Continuous f) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in polarCoord.symm '' graphPolarRectangle a b,
      (polarCoord x).1⁻¹ • f (polarCoord x)) =
      ∫ φ in (-Real.pi)..Real.pi, ∫ ρ in a..b, f (ρ,φ) := by
  have hS : MeasurableSet (graphPolarRectangle a b) := measurableSet_Ioo.prod measurableSet_Ioo
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun p (_ : p ∈ graphPolarRectangle a b) => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono (graphPolarRectangle_subset ha))
    (fun x => (polarCoord x).1⁻¹ • f (polarCoord x))
  have hcancel : (∫ p in graphPolarRectangle a b,
      |(fderivPolarCoordSymm p).det| • ((polarCoord (polarCoord.symm p)).1⁻¹ •
        f (polarCoord (polarCoord.symm p)))) = ∫ p in graphPolarRectangle a b, f p := by
    apply setIntegral_congr_fun hS
    intro p hp
    have hr := (graphPolarRectangle_subset ha hp).1
    dsimp only
    rw [polarCoord.right_inv (graphPolarRectangle_subset ha hp), det_fderivPolarCoordSymm,
      abs_of_pos hr, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [he, hcancel]
  have hi : Integrable f ((volume.restrict (Ioo a b)).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hi' := integral_prod_symm f hi
  rw [Measure.prod_restrict] at hi'
  simpa only [graphPolarRectangle, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    integral_Ioc_eq_integral_Ioo, ← Measure.volume_eq_prod] using hi'
theorem graphPlaneEquiv_volume_preserving : MeasurePreserving graphPlaneEquiv :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)
theorem graphPlaneEquiv_norm (x : ℝ × ℝ) :
    ‖graphPlaneEquiv x‖ = (polarCoord x).1 := by
  change ‖(WithLp.toLp 2 ![x.1,x.2] : Plane)‖ = Real.sqrt (x.1^2+x.2^2)
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
theorem graph_plane_rectangle_integral (f : ℝ × ℝ → ℂ)
    (hf : Continuous f) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ η in graphPlaneEquiv '' (polarCoord.symm '' graphPolarRectangle a b),
      ‖η‖⁻¹ • f (polarCoord (graphPlaneEquiv.symm η))) =
      ∫ φ in (-Real.pi)..Real.pi, ∫ ρ in a..b, f (ρ,φ) := by
  rw [graphPlaneEquiv_volume_preserving.setIntegral_image_emb graphPlaneEquiv.measurableEmbedding]
  simp only [MeasurableEquiv.symm_apply_apply, graphPlaneEquiv_norm]
  exact graph_polar_rectangle_integral f hf ha hab
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graphPlaneEquiv_symm_radius (η : Plane) :
    (polarCoord (graphPlaneEquiv.symm η)).1 = ‖η‖ := by
  rw [← graphPlaneEquiv_norm, MeasurableEquiv.apply_symm_apply]
theorem sourceArcLength_pair_graph_plane_interval
    {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, ∫ u, ∫ v, F t u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, ∫ η in graphGlobalSlice a b z,
        (‖η‖*Real.sqrt (1+z^2))⁻¹ •
          F (‖η‖*Real.sqrt (1+z^2)/2)
            (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
            (sourceUnitDirection (graphPlaneAngle η-Real.arctan z)) := by
  rw [sourceArcLength_pair_graph_radial_interval hF hab]
  apply integral_congr_ae
  filter_upwards with z
  have hs : 0 < Real.sqrt (1+z^2) := by positivity
  let f : ℝ × ℝ → ℂ := fun p => F (p.1*Real.sqrt (1+z^2)/2)
    (sourceUnitDirection (p.2+Real.arctan z))
    (sourceUnitDirection (p.2-Real.arctan z))
  have hf : Continuous f := hF.comp
    (((continuous_fst.mul continuous_const).div_const 2).prodMk
      ((continuous_sourceUnitDirection.comp (continuous_snd.add continuous_const)).prodMk
        (continuous_sourceUnitDirection.comp (continuous_snd.sub continuous_const))))
  have he := graph_plane_rectangle_integral f hf
    (by positivity : 0 < 2*a/Real.sqrt (1+z^2))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by norm_num)) hs.le)
  rw [← he, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with η
  dsimp only [f, graphPlaneAngle]
  rw [graphPlaneEquiv_symm_radius, smul_smul, mul_inv_rev]
theorem sourceArcLength_pair_graph_plane_rotated
    {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (axis : ℝ) :
    (∫ t in a..b, ∫ u, ∫ v, F t u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, ∫ η in graphGlobalSlice a b z,
        (‖η‖*Real.sqrt (1+z^2))⁻¹ •
          F (‖η‖*Real.sqrt (1+z^2)/2)
            (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
            (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+axis)) := by
  let G : ℝ → UnitCircle → UnitCircle → ℂ := fun t u v => F t u (sourceCircleRotate axis v)
  have hg : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => G p.1 p.2.1 p.2.2) :=
    hF.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((sourceCircleRotate_isometry axis).continuous.comp (continuous_snd.comp continuous_snd))))
  have he : (∫ t in a..b, ∫ u, ∫ v, F t u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ t in a..b, ∫ u, ∫ v, G t u v ∂sourceArcLength ∂sourceArcLength := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact (sourceArcLength_pair_rotate_right (F := F t) axis
      (hF.comp (continuous_const.prodMk continuous_id)).measurable).symm
  rw [he, sourceArcLength_pair_graph_plane_interval hg ha hab]
  simp only [G, sourceCircleRotate_comp]
theorem sourceArcLength_pair_graph_plane_normalized
    {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (axis : ℝ) :
    R⁻¹ • (∫ r in (R*a)..(R*b), ∫ u, ∫ v, F r u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, ∫ η in graphGlobalSlice a b z,
        (‖η‖*Real.sqrt (1+z^2))⁻¹ •
          F (R*(‖η‖*Real.sqrt (1+z^2)/2))
            (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
            (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+axis)) := by
  rw [graph_radial_interval_normalization _ hR]
  exact sourceArcLength_pair_graph_plane_rotated
    (F := fun t u v => F (R*t) u v)
    (hF.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)) ha hab axis
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceArcLength_pair_graph_plane_supported
    {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R)
    (hsupp : ∀ r u v, F r u v ≠ 0 → r/R ∈ Icc a b) (axis : ℝ) :
    R⁻¹ • (∫ r : ℝ, ∫ u, ∫ v, F r u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, ∫ η in graphGlobalSlice a b z,
        (‖η‖*Real.sqrt (1+z^2))⁻¹ •
          F (R*(‖η‖*Real.sqrt (1+z^2)/2))
            (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
            (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+axis)) := by
  have hz : ∀ r, r ∉ Icc (R*a) (R*b) →
      (∫ u, ∫ v, F r u v ∂sourceArcLength ∂sourceArcLength) = 0 := by
    intro r hr
    have he : ∀ u v, F r u v = 0 := by
      intro u v
      by_contra hn
      have hh := hsupp r u v hn
      apply hr
      exact ⟨by nlinarith [(le_div_iff₀ hR).mp hh.1],
        by nlinarith [(div_le_iff₀ hR).mp hh.2]⟩
    simp only [he, integral_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hab hR.le)]
  exact sourceArcLength_pair_graph_plane_normalized hF ha hab hR axis
theorem sourceArcLength_pair_graph_plane_bump
    {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {R : ℝ} (hR : 0 < R) (axis : ℝ) :
    R⁻¹ • (∫ r : ℝ, ∫ u, ∫ v, Ψ (r/R) • F r u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, ∫ η in graphGlobalSlice (1/4) 4 z,
        (‖η‖*Real.sqrt (1+z^2))⁻¹ •
          (Ψ (‖η‖*Real.sqrt (1+z^2)/2) •
            F (R*(‖η‖*Real.sqrt (1+z^2)/2))
              (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
              (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+axis))) := by
  have hc : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) =>
      Ψ (p.1/R) • F p.1 p.2.1 p.2.2) :=
    (hΨ.comp (continuous_fst.div_const R)).smul hF
  have hb : ∀ r u v, Ψ (r/R) • F r u v ≠ 0 → r/R ∈ Icc (1/4:ℝ) 4 := by
    intro r u v h
    have hn : Ψ (r/R) ≠ 0 := by intro he; exact h (by rw [he, zero_smul])
    exact Ioo_subset_Icc_self (hsupp (r/R) hn)
  have he := sourceArcLength_pair_graph_plane_supported hc
    (by norm_num : (0:ℝ) < 1/4) (by norm_num : (1/4:ℝ) ≤ 4) hR hb axis
  simpa only [mul_div_cancel_left₀ _ hR.ne'] using he
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graphGlobalSlice_eq {a b : ℝ} (ha : 0 < a) (z : ℝ) :
    graphGlobalSlice a b z = graphPlaneSlit ∩ graphGlobalAnnulus a b z := by
  ext η
  have hs : 0 < Real.sqrt (1+z^2) := by positivity
  constructor
  · rintro ⟨x,⟨p,hp,rfl⟩,rfl⟩
    have hdom := graphPolarRectangle_subset
      (by positivity : 0 < 2*a/Real.sqrt (1+z^2)) hp
    constructor
    · change graphPlaneEquiv.symm (graphPlaneEquiv (polarCoord.symm p)) ∈ polarCoord.source
      rw [MeasurableEquiv.symm_apply_apply]
      exact polarCoord.map_target hdom
    · change ‖graphPlaneEquiv (polarCoord.symm p)‖*Real.sqrt (1+z^2)/2 ∈ Ioo a b
      rw [graphPlaneEquiv_norm, polarCoord.right_inv hdom]
      have hlo := (div_lt_iff₀ hs).mp hp.1.1
      have hhi := (lt_div_iff₀ hs).mp hp.1.2
      constructor <;> linarith
  · rintro ⟨hslit,hrad⟩
    change graphPlaneEquiv.symm η ∈ polarCoord.source at hslit
    change a < ‖η‖*Real.sqrt (1+z^2)/2 ∧ ‖η‖*Real.sqrt (1+z^2)/2 < b at hrad
    refine ⟨graphPlaneEquiv.symm η, ?_, MeasurableEquiv.apply_symm_apply _ _⟩
    refine ⟨polarCoord (graphPlaneEquiv.symm η), ?_, polarCoord.left_inv hslit⟩
    refine ⟨?_, (polarCoord.map_source hslit).2⟩
    rw [graphPlaneEquiv_symm_radius]
    exact ⟨(div_lt_iff₀ hs).mpr (by linarith [hrad.1]),
      (lt_div_iff₀ hs).mpr (by linarith [hrad.2])⟩
theorem graphPlaneSlit_ae_eq_univ : graphPlaneSlit =ᵐ[volume] univ := by
  have h := ((graphPlaneEquiv_volume_preserving.symm graphPlaneEquiv).quasiMeasurePreserving).preimage_ae_eq
    polarCoord_source_ae_eq_univ
  simpa only [graphPlaneSlit, preimage_univ] using h
theorem graphGlobalSlice_ae_eq_annulus {a b : ℝ} (ha : 0 < a) (z : ℝ) :
    graphGlobalSlice a b z =ᵐ[volume] graphGlobalAnnulus a b z := by
  rw [graphGlobalSlice_eq ha]
  filter_upwards [graphPlaneSlit_ae_eq_univ] with η hη
  change (η ∈ graphPlaneSlit) = True at hη
  have hm : η ∈ graphPlaneSlit := Eq.mp hη.symm trivial
  change (η ∈ graphPlaneSlit ∧ η ∈ graphGlobalAnnulus a b z) = (η ∈ graphGlobalAnnulus a b z)
  simp only [hm, true_and]
theorem sourceArcLength_pair_graph_annulus_bump
    {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {R : ℝ} (hR : 0 < R) (axis : ℝ) :
    R⁻¹ • (∫ r : ℝ, ∫ u, ∫ v, Ψ (r/R) • F r u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, ∫ η in graphGlobalAnnulus (1/4) 4 z,
        (‖η‖*Real.sqrt (1+z^2))⁻¹ •
          (Ψ (‖η‖*Real.sqrt (1+z^2)/2) •
            F (R*(‖η‖*Real.sqrt (1+z^2)/2))
              (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
              (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+axis))) := by
  rw [sourceArcLength_pair_graph_plane_bump hF hΨ hsupp hR axis]
  apply integral_congr_ae
  filter_upwards with z
  exact setIntegral_congr_set (graphGlobalSlice_ae_eq_annulus (by norm_num) z)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graphPlaneEquiv_polar (p : ℝ × ℝ) :
    graphPlaneEquiv (polarCoord.symm p) = p.1 • sourceDirection p.2 := by
  ext i
  fin_cases i <;> simp [graphPlaneEquiv, sourceDirection, Complex.orthonormalBasisOneI_repr_apply,
    polarCoord, MeasurableEquiv.finTwoArrow, -Complex.ofReal_cos, -Complex.ofReal_sin]
theorem graph_plane_axis {η : Plane} (hη : η ∈ graphPlaneSlit) :
    ‖η‖ • sourceDirection (graphPlaneAngle η) = η := by
  have he := graphPlaneEquiv_polar (polarCoord (graphPlaneEquiv.symm η))
  rw [polarCoord.left_inv hη, MeasurableEquiv.apply_symm_apply,
    graphPlaneEquiv_symm_radius] at he
  exact he.symm
theorem graph_global_endpoint_frequencies {η : Plane} (hη : η ∈ graphPlaneSlit) (z : ℝ) :
    (‖η‖*Real.sqrt (1+z^2)/2) • sourceDirection (graphPlaneAngle η+Real.arctan z) = graphB z η ∧
    (‖η‖*Real.sqrt (1+z^2)/2) • sourceDirection (graphPlaneAngle η-Real.arctan z) = graphA z η := by
  have he := graphLiftMap_endpoint_frequencies ![‖η‖,graphPlaneAngle η,z]
  simp only [graphCartesianFrequency_polar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, graph_plane_axis hη] at he
  exact he
theorem graphB_inner (z : ℝ) (η x : Plane) :
    inner ℝ (graphB z η) x = inner ℝ η (graphA z x) := by
  have hq : inner ℝ (quarterTurn η) x = -inner ℝ η (quarterTurn x) := by
    simp [quarterTurn, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [graphA, graphB, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_sub_right, hq]
  ring
theorem graphA_inner (z : ℝ) (η x : Plane) :
    inner ℝ (graphA z η) x = inner ℝ η (graphB z x) := by
  simpa only [graphA, graphB, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg] using graphB_inner (-z) η x
theorem graph_global_plane_wave_phase {η : Plane} (hη : η ∈ graphPlaneSlit)
    (z R : ℝ) (x y : Plane) :
    sourcePlaneWave (R*(‖η‖*Real.sqrt (1+z^2)/2))
        (sourceUnitDirection (graphPlaneAngle η+Real.arctan z)) x *
      sourcePlaneWave (R*(‖η‖*Real.sqrt (1+z^2)/2))
        (sourceUnitDirection (graphPlaneAngle η-Real.arctan z)) y =
      Complex.exp (Complex.I*(R:ℂ)*(inner ℝ η (graphA z x+graphB z y) : ℂ)) := by
  have he := graph_global_endpoint_frequencies hη z
  have hx := congrArg (fun w : Plane => inner ℝ w x) he.1
  have hy := congrArg (fun w : Plane => inner ℝ w y) he.2
  simp only [real_inner_smul_left, graphB_inner, graphA_inner] at hx hy
  simp only [sourcePlaneWave, ← Complex.exp_add, Complex.ofReal_mul]
  change Complex.exp (Complex.I*(↑R*↑(‖η‖*Real.sqrt (1+z^2)/2))*↑(inner ℝ
      (sourceDirection (graphPlaneAngle η+Real.arctan z)) x) +
    Complex.I*(↑R*↑(‖η‖*Real.sqrt (1+z^2)/2))*↑(inner ℝ
      (sourceDirection (graphPlaneAngle η-Real.arctan z)) y)) = _
  have hx' := congrArg (fun r : ℝ => (r:ℂ)) hx
  have hy' := congrArg (fun r : ℝ => (r:ℂ)) hy
  simp only [Complex.ofReal_mul] at hx' hy'
  rw [inner_add_right, Complex.ofReal_add]
  congr 1
  linear_combination Complex.I*(R:ℂ)*hx' + Complex.I*(R:ℂ)*hy'
theorem sourcePlaneWave_add_pi (r θ : ℝ) (x : Plane) :
    sourcePlaneWave r (sourceUnitDirection (θ+Real.pi)) x =
      sourcePlaneWave r (sourceUnitDirection θ) (-x) := by
  change Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (sourceDirection (θ+Real.pi)) x : ℂ)) =
    Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (sourceDirection θ) (-x) : ℂ))
  rw [sourceDirection_add_pi, inner_neg_left, inner_neg_right]
theorem graph_global_plane_wave_phase_minus {η : Plane} (hη : η ∈ graphPlaneSlit)
    (z R : ℝ) (x y : Plane) :
    sourcePlaneWave (R*(‖η‖*Real.sqrt (1+z^2)/2))
        (sourceUnitDirection (graphPlaneAngle η+Real.arctan z)) x *
      sourcePlaneWave (R*(‖η‖*Real.sqrt (1+z^2)/2))
        (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+Real.pi)) y =
      Complex.exp (Complex.I*(R:ℂ)*(inner ℝ η (graphA z x-graphB z y) : ℂ)) := by
  rw [sourcePlaneWave_add_pi, graph_global_plane_wave_phase hη]
  have hn : graphB z (-y) = -graphB z y := by
    ext i
    fin_cases i <;> simp [graphB, quarterTurn] <;> ring
  rw [hn, ← sub_eq_add_neg]
theorem graph_phase_affine (z s : ℝ) (x y : Plane) :
    graphA z x+s • graphB z y = (1/2:ℝ) • (x+s • y) + z • graphDerivative s x y := by
  ext i
  fin_cases i <;> simp [graphA,graphB,graphDerivative,quarterTurn] <;> ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem graphFourKernel_continuous (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (x : Fin 4 → Plane)
    (hb : ∀ i, Continuous (b i (x i))) (hW : Continuous W) :
    Continuous (fun p : ℝ × (UnitCircle × UnitCircle) =>
      graphFourKernel b W x p.1 p.2.1 p.2.2) := by
  have hu : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hv : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => p.2.2) :=
    continuous_snd.comp continuous_snd
  exact (((sourcePlaneWave_continuous _).comp (continuous_fst.prodMk hu)).mul
    ((sourcePlaneWave_continuous _).comp (continuous_fst.prodMk hv))).mul
      (((hW.comp continuous_snd).mul
        ((hb 0 |>.comp hu).mul (Complex.continuous_conj.comp (hb 1 |>.comp hu)))).mul
        ((hb 2 |>.comp hv).mul (Complex.continuous_conj.comp (hb 3 |>.comp hv))))
theorem graphFourKernel_chart (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (x : Fin 4 → Plane)
    (hb : ∀ i, Continuous (b i (x i))) (hW : Continuous W)
    {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {R : ℝ} (hR : 0 < R) (axis : ℝ) :
    R⁻¹ • (∫ r : ℝ, ∫ u, ∫ v, Ψ (r/R) • graphFourKernel b W x r u v
      ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, ∫ η in graphGlobalAnnulus (1/4) 4 z,
        (‖η‖*Real.sqrt (1+z^2))⁻¹ •
          (Ψ (‖η‖*Real.sqrt (1+z^2)/2) •
            graphFourKernel b W x (R*(‖η‖*Real.sqrt (1+z^2)/2))
              (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
              (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+axis))) :=
  sourceArcLength_pair_graph_annulus_bump (graphFourKernel_continuous b W x hb hW)
    hΨ hsupp hR axis
theorem graphFourKernel_phase_plus (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (x : Fin 4 → Plane)
    {η : Plane} (hη : η ∈ graphPlaneSlit) (z R : ℝ) :
    graphFourKernel b W x (R*(‖η‖*Real.sqrt (1+z^2)/2))
        (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
        (sourceUnitDirection (graphPlaneAngle η-Real.arctan z)) =
      Complex.exp (Complex.I*(R:ℂ)*
        (inner ℝ η (graphA z (x 0-x 1)+graphB z (x 2-x 3)) : ℂ)) *
        graphFourAmplitude b W x
          (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
          (sourceUnitDirection (graphPlaneAngle η-Real.arctan z)) := by
  rw [graphFourKernel, graph_global_plane_wave_phase hη]
theorem graphFourKernel_phase_minus (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (x : Fin 4 → Plane)
    {η : Plane} (hη : η ∈ graphPlaneSlit) (z R : ℝ) :
    graphFourKernel b W x (R*(‖η‖*Real.sqrt (1+z^2)/2))
        (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
        (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+Real.pi)) =
      Complex.exp (Complex.I*(R:ℂ)*
        (inner ℝ η (graphA z (x 0-x 1)-graphB z (x 2-x 3)) : ℂ)) *
        graphFourAmplitude b W x
          (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
          (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+Real.pi)) := by
  rw [graphFourKernel, graph_global_plane_wave_phase_minus hη]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem inheritedCircleSymbol_norm_le {ι : Type} (S : Finset ι)
    (b : ι → PolicyDescriptor) (k : ι → ℕ) (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (h : Plane → ℂ) (K : ℕ) (hK : ∑ a ∈ S, k a ≤ K)
    (x : Plane) (hx : ‖h x‖ ≤ 1) (ω : UnitCircle) :
    ‖inheritedCircleSymbol S b k Q ρ m N lam sig J i h x ω‖ ≤
      symbolDerivativeConstant K^K := by
  classical
  simp only [inheritedCircleSymbol, norm_mul, Complex.norm_real]
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans
    (by simpa using (inheritedMaskProduct_zero_bound S b k Q hQ ρ m N lam sig J i
      (fun _ => x) K hK (sourceAngle ω)))
theorem graphBinWeight_bounds (n j k : ℕ) (p : UnitCircle × UnitCircle) :
    0 ≤ graphBinWeight n j k p ∧ graphBinWeight n j k p ≤ 1 := by
  have hu := circleAngularBin_bounds n j p.1
  have hv := circleAngularBin_bounds n k p.2
  exact ⟨mul_nonneg hu.1 hv.1, by simpa [graphBinWeight] using mul_le_mul hu.2 hv.2 hv.1 zero_le_one⟩
theorem graphDistanceWeight_norm_le (axis : ℝ) (n j k : ℕ) (p : UnitCircle × UnitCircle) :
    ‖graphDistanceWeight axis n j k p‖ ≤ 1 := by
  have hb := graphBinWeight_bounds n j k p
  simp only [graphDistanceWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hb.1, Complex.norm_conj]
  exact (mul_le_mul (mul_le_mul hb.2 (sourceConeCircle_norm_le axis p.1)
    (norm_nonneg _) zero_le_one) (sourceConeCircle_norm_le axis p.2)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
theorem graphProductWeight_norm_le (plus : Bool) (n j k : ℕ) (p : UnitCircle × UnitCircle) :
    ‖graphProductWeight plus n j k p‖ ≤ 1 := by
  have hb := graphBinWeight_bounds n j k p
  have hs := graphSignPartition_bounds (p.1,p.2)
  cases plus <;> simp only [graphProductWeight, Bool.false_eq_true, ↓reduceIte,
    Complex.norm_real, Real.norm_eq_abs, circleGraphSignPlus, circleGraphSignMinus]
  · rw [abs_of_nonneg (mul_nonneg hb.1 hs.2.2.1)]
    exact (mul_le_mul hb.2 hs.2.2.2.1 hs.2.2.1 zero_le_one).trans_eq (by ring)
  · rw [abs_of_nonneg (mul_nonneg hb.1 hs.1)]
    exact (mul_le_mul hb.2 hs.2.1 hs.1 zero_le_one).trans_eq (by ring)
theorem graphFourKernel_norm_le (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (B : Fin 4 → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hb : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hW : ∀ p, ‖W p‖ ≤ 1) (x : Fin 4 → Plane) (r : ℝ) (u v : UnitCircle) :
    ‖graphFourKernel b W x r u v‖ ≤ (B 0*B 1)*(B 2*B 3) := by
  simp only [graphFourKernel, graphFourAmplitude, norm_mul, sourcePlaneWave_norm,
    one_mul, Complex.norm_conj]
  exact (mul_le_mul
    (mul_le_mul (hW (u,v))
      (mul_le_mul (hb 0 _ _) (hb 1 _ _) (norm_nonneg _) (hB 0))
      (by positivity) zero_le_one)
    (mul_le_mul (hb 2 _ _) (hb 3 _ _) (norm_nonneg _) (hB 2))
    (by positivity) (mul_nonneg zero_le_one (mul_nonneg (hB 0) (hB 1)))).trans_eq (by ring)
theorem graphFourKernel_measurable (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2))
    (hW : Measurable W) :
    Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
      graphFourKernel b W p.2 p.1.1 p.1.2.1 p.1.2.2) := by
  unfold graphFourKernel graphFourAmplitude sourcePlaneWave
  have h0 : Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
      b 0 (p.2 0) p.1.2.1) := (hb 0).comp
        (show Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
          (p.2 0, p.1.2.1)) from by fun_prop)
  have h1 : Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
      b 1 (p.2 1) p.1.2.1) := (hb 1).comp
        (show Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
          (p.2 1, p.1.2.1)) from by fun_prop)
  have h2 : Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
      b 2 (p.2 2) p.1.2.2) := (hb 2).comp
        (show Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
          (p.2 2, p.1.2.2)) from by fun_prop)
  have h3 : Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
      b 3 (p.2 3) p.1.2.2) := (hb 3).comp
        (show Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
          (p.2 3, p.1.2.2)) from by fun_prop)
  apply Measurable.mul
  · fun_prop
  · exact (((hW.comp (measurable_snd.comp measurable_fst)).mul
      (h0.mul (Complex.continuous_conj.measurable.comp h1))).mul
      (h2.mul (Complex.continuous_conj.measurable.comp h3)))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem root_assignment_budgets (d e : RootEndpointData) (k : RootMaskIndex → ℕ)
    (K : ℕ) (hk : ∑ b ∈ rootMaskIndices d e, k b ≤ K) :
    (∑ b ∈ d.S, k (.inl b)) ≤ K ∧ (∑ b ∈ e.S, k (.inr b)) ≤ K := by
  simp only [rootMaskIndices,Finset.sum_disjSum] at hk
  constructor <;> omega
theorem root_assignment_scale (d e : RootEndpointData) (N j : ℕ) {sig : ℝ} (hsig : 0 ≤ sig)
    (hL₁ : ∀ b ∈ d.S, descriptorLength b ≤ N/2)
    (hL₂ : ∀ b ∈ e.S, descriptorLength b ≤ N/2)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (rootMaskIndices d e)) :
    rootAssignmentScale d e N sig b.2 ≤ (2:ℝ)^((j:ℝ)*(N:ℝ)) := by
  have hh := high_shell_extracted_scale (rootMaskIndices d e) rootMaskDescriptor b.2 (v := (N:ℝ)) hsig N 0 N j
  simp only [Nat.cast_zero,sub_zero] at hh
  apply hh
  · intro a ha
    have ha' : descriptorLength (rootMaskDescriptor a) ≤ N/2 := by
      cases a with
      | inl a => exact hL₁ a (by simpa [rootMaskIndices] using ha)
      | inr a => exact hL₂ a (by simpa [rootMaskIndices] using ha)
    have hn : 2*descriptorLength (rootMaskDescriptor a) ≤ N := by omega
    exact_mod_cast hn
  · exact Nat.cast_nonneg N
  · nlinarith [mul_nonneg hsig (Nat.cast_nonneg (α := ℝ) N)]
  · exact inverseLeibnizTerms_budget j _ hb
theorem root_assignment_scale_absorbed (d e : RootEndpointData) (N j : ℕ) {sig : ℝ}
    (hsig : 0 ≤ sig)
    (hL₁ : ∀ b ∈ d.S, descriptorLength b ≤ N/2)
    (hL₂ : ∀ b ∈ e.S, descriptorLength b ≤ N/2)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (rootMaskIndices d e)) :
    0 ≤ (2:ℝ)^(-(j:ℝ)*(N:ℝ))*rootAssignmentScale d e N sig b.2 ∧
    (2:ℝ)^(-(j:ℝ)*(N:ℝ))*rootAssignmentScale d e N sig b.2 ≤ 1 := by
  have hpos : 0 ≤ rootAssignmentScale d e N sig b.2 :=
    Finset.prod_nonneg (fun c _ => pow_nonneg (inv_nonneg.mpr (sourceAngularRadius_pos _ _ _).le) _)
  refine ⟨mul_nonneg (by positivity) hpos,?_⟩
  apply (mul_le_mul_of_nonneg_left (root_assignment_scale d e N j hsig hL₁ hL₂ hb)
    (by positivity : 0 ≤ (2:ℝ)^(-(j:ℝ)*(N:ℝ)))).trans_eq
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  convert Real.rpow_zero 2 using 2
  ring
theorem root_inverseLeibniz_cost (d e : RootEndpointData) (N j : ℕ)
    (hd : d.S.card ≤ (N+1)^3+1) (he : e.S.card ≤ (N+1)^3+1) :
    ((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun b => ‖b.1‖)).sum ≤
      (inverseStationaryExpr j).cost * (4*((N:ℝ)+1)^3)^(2*j) := by
  apply (inverseLeibnizTerms_cost j _).trans
  apply mul_le_mul_of_nonneg_left _ (inverseStationaryExpr j).cost_nonneg
  apply pow_le_pow_left₀ (by positivity)
  have hd' : (d.S.card:ℝ) ≤ ((N:ℝ)+1)^3+1 := by exact_mod_cast hd
  have he' : (e.S.card:ℝ) ≤ ((N:ℝ)+1)^3+1 := by exact_mod_cast he
  have hp : 1 ≤ ((N:ℝ)+1)^3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  simp only [rootMaskIndices,Finset.card_disjSum,Nat.cast_add]
  apply max_le <;> linarith
namespace RootEndpointData
theorem symbol_measurable (d : RootEndpointData) (N : ℕ) (sig : ℝ) (k : PolicyDescriptor → ℕ) :
    Measurable (fun z : Plane × UnitCircle => d.symbol N sig k (fun _ => 1) z.1 z.2) :=
  measurable_inheritedCircleSymbol _ _ _ _ _ _ _ _ _ _ _ _ measurable_const
theorem symbol_norm (d : RootEndpointData) (hd : 0 < d.Q.side) (N : ℕ) (sig : ℝ)
    (k : PolicyDescriptor → ℕ) (K : ℕ) (hk : ∑ b ∈ d.S, k b ≤ K) (x : Plane) (dir : UnitCircle) :
    ‖d.symbol N sig k (fun _ => 1) x dir‖ ≤ symbolDerivativeConstant K^K :=
  inheritedCircleSymbol_norm_le _ _ _ _ hd _ _ _ _ _ _ _ _ K hk x (by simp) dir
end RootEndpointData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem rootLeftSymbol_measurable (d : RootEndpointData) (N : ℕ) (sig : ℝ) (k : RootMaskIndex → ℕ) :
    Measurable (fun z : Plane × UnitCircle => rootLeftSymbol d N sig k z.1 z.2) :=
  d.symbol_measurable N sig _
theorem rootRightSymbol_measurable (e : RootEndpointData) (N : ℕ) (sig : ℝ) (k : RootMaskIndex → ℕ) :
    Measurable (fun z : Plane × UnitCircle => rootRightSymbol e N sig k z.1 z.2) :=
  e.symbol_measurable N sig _
theorem rootLeftSymbol_norm (d e : RootEndpointData) (hd : 0 < d.Q.side) (N j : ℕ) (sig : ℝ)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (rootMaskIndices d e))
    (x : Plane) (dir : UnitCircle) :
    ‖rootLeftSymbol d N sig b.2 x dir‖ ≤ symbolDerivativeConstant (2*j)^(2*j) :=
  d.symbol_norm hd N sig _ (2*j)
    (root_assignment_budgets d e _ _ (inverseLeibnizTerms_budget j _ hb)).1 x dir
theorem rootRightSymbol_norm (d e : RootEndpointData) (he : 0 < e.Q.side) (N j : ℕ) (sig : ℝ)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (rootMaskIndices d e))
    (y : Plane) (dir : UnitCircle) :
    ‖rootRightSymbol e N sig b.2 y dir‖ ≤ symbolDerivativeConstant (2*j)^(2*j) :=
  e.symbol_norm he N sig _ (2*j)
    (root_assignment_budgets d e _ _ (inverseLeibnizTerms_budget j _ hb)).2 y dir
theorem root_inverseCircleOperator_terms (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) (j : ℕ) (dir : UnitCircle) :
    inverseCircleOperator j (rootPairSymbol d e N sig z) dir =
      ((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun b =>
        b.1 * ((rootAssignmentScale d e N sig b.2:ℂ) *
          (rootLeftSymbol d N sig b.2 z.1 dir * conj (rootRightSymbol e N sig b.2 z.2 dir))))).sum := by
  simpa only [inverseCircleOperator,sourceUnitDirection_sourceAngle,rootLeftSymbol,rootRightSymbol] using
    rootPairSymbol_inverse_leibniz d e hd he N sig z j (sourceAngle dir)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem paired_inheritedMaskProduct (S : Finset PolicyDescriptor) (k : PairMaskIndex → ℕ)
    (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (x : Fin 2 → Plane) (θ : ℝ) :
    (inheritedMaskProduct (pairMaskIndices S) Prod.fst k Q ρ m N lam sig J i (fun a => x a.2) θ : ℂ) =
      inheritedCircleSymbol S id (fun b => k (b,0)) Q ρ m N lam sig J i (fun _ => 1) (x 0) (sourceUnitDirection θ) *
      conj (inheritedCircleSymbol S id (fun b => k (b,1)) Q ρ m N lam sig J i (fun _ => 1) (x 1) (sourceUnitDirection θ)) := by
  rw [inheritedCircleSymbol_comp,inheritedCircleSymbol_comp]
  simp only [one_mul,Complex.conj_ofReal,← Complex.ofReal_mul]
  congr 1
  simp [inheritedMaskProduct,pairMaskIndices,Finset.prod_product,Fin.prod_univ_two,
    Finset.prod_mul_distrib]
theorem paired_assignment_normalized (S : Finset PolicyDescriptor) (k : PairMaskIndex → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : Fin 2 → Plane) (θ : ℝ) :
    assignedDerivProduct (pairMaskIndices S)
      (fun a t => (descriptorAngleMask Q ρ m N lam sig J i a.1 (x a.2) t : ℂ)) k θ =
    (assignmentScale S N sig k : ℂ) *
      (inheritedCircleSymbol S id (fun b => k (b,0)) Q ρ m N lam sig J i (fun _ => 1) (x 0) (sourceUnitDirection θ) *
      conj (inheritedCircleSymbol S id (fun b => k (b,1)) Q ρ m N lam sig J i (fun _ => 1) (x 1) (sourceUnitDirection θ))) := by
  rw [actual_assignment_normalized _ _ _ _ hQ,paired_inheritedMaskProduct]
  rfl
namespace PositiveDistanceData
theorem pairMaskSymbol_product (d : PositiveDistanceData) (z : Plane × Plane) (θ : ℝ) :
    let S := policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
    d.pairMaskSymbol z (sourceUnitDirection θ) =
      ∏ a ∈ pairMaskIndices S,
        (descriptorAngleMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i a.1 (![z.1,z.2] a.2) θ : ℂ) := by
  simp [pairMaskSymbol,pairMaskIndices,Finset.prod_product,Fin.prod_univ_two,
    Finset.prod_mul_distrib,descriptorAngleMask,descriptorListMask]
theorem pairMaskSymbol_inverse_leibniz (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (z : Plane × Plane) (j : ℕ) (θ : ℝ) :
    let S := policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
    inverseStationaryOperator j (fun t => d.pairMaskSymbol z (sourceUnitDirection t)) θ =
      ((inverseLeibnizTerms j (pairMaskIndices S)).map (fun a =>
        a.1 * ((assignmentScale S d.N d.sig a.2:ℂ) *
          (inheritedCircleSymbol S id (fun b => a.2 (b,0)) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (fun _ => 1) z.1 (sourceUnitDirection θ) *
            conj (inheritedCircleSymbol S id (fun b => a.2 (b,1)) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (fun _ => 1) z.2 (sourceUnitDirection θ)))))).sum := by
  dsimp only
  let S := policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
  let f : PairMaskIndex → ℝ → ℂ := fun a t =>
    (descriptorAngleMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i a.1 (![z.1,z.2] a.2) t : ℂ)
  have hf : ∀ a ∈ pairMaskIndices S, ContDiff ℝ ∞ (f a) := by
    intro a ha
    exact Complex.ofRealCLM.contDiff.comp
      (descriptorAngleMask_contDiff d.Q hQ d.ρ d.mass d.N d.lam d.sig d.J d.i a.1 (![z.1,z.2] a.2))
  simp_rw [pairMaskSymbol_product]
  change inverseStationaryOperator j (fun t => ∏ a ∈ pairMaskIndices S, f a t) θ = _
  rw [inverseLeibnizTerms_expansion j (pairMaskIndices S) f hf]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  change a.1 * assignedDerivProduct (pairMaskIndices S)
    (fun b t => (descriptorAngleMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i b.1 (![z.1,z.2] b.2) t : ℂ)) a.2 θ = _
  rw [paired_assignment_normalized _ _ _ hQ]
  rfl
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem pair_assignment_endpoint_budget (S : Finset PolicyDescriptor) (k : PairMaskIndex → ℕ)
    (K : ℕ) (hk : ∑ a ∈ pairMaskIndices S, k a ≤ K) (l : Fin 2) :
    ∑ b ∈ S, k (b,l) ≤ K := by
  apply le_trans _ hk
  change (∑ b ∈ S, k (b,l)) ≤ ∑ a ∈ S.product (Finset.univ : Finset (Fin 2)), k a
  rw [Finset.product_eq_sprod,Finset.sum_product S (Finset.univ : Finset (Fin 2)) k]
  apply Finset.sum_le_sum
  intro b hb
  exact Finset.single_le_sum (f := fun y : Fin 2 => k (b,y)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
theorem minimal_assignment_scale (A : ℕ → ℝ) {N q a t j : ℕ} {sig v : ℝ}
    (hsig : 0 ≤ sig) (hq : 0 < q) (hqscale : sig*N ≤ (q:ℝ))
    (hw : a+100*q < t) (hv : (t:ℝ)-sig*N ≤ v)
    {b : ℂ × (PairMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (pairMaskIndices (policyDescriptorList A N q a t))) :
    assignmentScale (policyDescriptorList A N q a t) N sig b.2 ≤
      (2:ℝ)^((j:ℝ)*(v-a)) := by
  apply high_shell_extracted_scale _ Prod.fst b.2 hsig N a t j
  · intro c hc
    exact policyDescriptor_real_length A hq (Finset.mem_product.mp hc).1
  · have hg := high_shell_gap hqscale hw hv
    have hn : 0 ≤ sig*(N:ℝ) := mul_nonneg hsig (Nat.cast_nonneg _)
    linarith
  · exact hv
  · exact inverseLeibnizTerms_budget j _ hb
theorem minimal_assignment_scale_absorbed (A : ℕ → ℝ) {N q a t j : ℕ} {sig v : ℝ}
    (hsig : 0 ≤ sig) (hq : 0 < q) (hqscale : sig*N ≤ (q:ℝ))
    (hw : a+100*q < t) (hv : (t:ℝ)-sig*N ≤ v)
    {b : ℂ × (PairMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (pairMaskIndices (policyDescriptorList A N q a t))) :
    0 ≤ (2:ℝ)^(-(j:ℝ)*(v-a))*assignmentScale (policyDescriptorList A N q a t) N sig b.2 ∧
    (2:ℝ)^(-(j:ℝ)*(v-a))*assignmentScale (policyDescriptorList A N q a t) N sig b.2 ≤ 1 := by
  have hpos : 0 ≤ assignmentScale (policyDescriptorList A N q a t) N sig b.2 :=
    Finset.prod_nonneg (fun c _ => pow_nonneg (inv_nonneg.mpr (sourceAngularRadius_pos _ _ _).le) _)
  refine ⟨mul_nonneg (by positivity) hpos,?_⟩
  apply (mul_le_mul_of_nonneg_left (minimal_assignment_scale A hsig hq hqscale hw hv hb)
    (by positivity : 0 ≤ (2:ℝ)^(-(j:ℝ)*(v-a)))).trans_eq
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  convert Real.rpow_zero 2 using 2
  ring
theorem minimal_inverseLeibniz_cost (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q) (j : ℕ) :
    ((inverseLeibnizTerms j (pairMaskIndices (policyDescriptorList A N q a t))).map
      (fun b => ‖b.1‖)).sum ≤
    (inverseStationaryExpr j).cost * (2*((N:ℝ)+1)^3)^(2*j) := by
  apply (inverseLeibnizTerms_cost j _).trans
  apply mul_le_mul_of_nonneg_left _ (inverseStationaryExpr j).cost_nonneg
  apply pow_le_pow_left₀ (by positivity)
  apply max_le
  · have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
    nlinarith [one_le_pow₀ (by linarith : (1:ℝ) ≤ (N:ℝ)+1) (n := 3)]
  · have hc : ((policyDescriptorList A N q a t).card:ℝ) ≤ ((N:ℝ)+1)^3 := by
      exact_mod_cast policyDescriptorList_card A hq
    change ((Finset.product (policyDescriptorList A N q a t) (Finset.univ : Finset (Fin 2))).card:ℝ) ≤ _
    rw [Finset.product_eq_sprod,Finset.card_product (policyDescriptorList A N q a t) (Finset.univ : Finset (Fin 2))]
    simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    linarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ComplexConjugate
namespace PositiveDistanceData
 theorem inverseEndpointSymbol_measurable (d : PositiveDistanceData) (k : PairMaskIndex → ℕ)
    (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => d.inverseEndpointSymbol k l z.1 z.2) :=
  measurable_inheritedCircleSymbol _ _ _ _ _ _ _ _ _ _ _ _ measurable_const
 theorem inverseEndpointSymbol_norm (d : PositiveDistanceData) (hQ : 0 < d.Q.side) (j : ℕ)
    {b : ℂ × (PairMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList))
    (l : Fin 2) (x : Plane) (dir : UnitCircle) :
    ‖d.inverseEndpointSymbol b.2 l x dir‖ ≤ symbolDerivativeConstant (2*j)^(2*j) := by
  exact inheritedCircleSymbol_norm_le _ _ _ _ hQ _ _ _ _ _ _ _ _ (2*j)
    (pair_assignment_endpoint_budget _ _ _ (inverseLeibnizTerms_budget j _ hb) l) x (by simp) dir
 theorem inverseCircleOperator_pair_terms (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (z : Plane × Plane) (j : ℕ) (dir : UnitCircle) :
    inverseCircleOperator j (d.pairMaskSymbol z) dir =
      ((inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)).map (fun b =>
        b.1 * ((assignmentScale d.inverseDescriptorList d.N d.sig b.2:ℂ) *
          (d.inverseEndpointSymbol b.2 0 z.1 dir * conj (d.inverseEndpointSymbol b.2 1 z.2 dir))))).sum := by
  have h := d.pairMaskSymbol_inverse_leibniz hQ z j (sourceAngle dir)
  simpa only [inverseCircleOperator, sourceUnitDirection_sourceAngle,
    inverseDescriptorList, inverseEndpointSymbol] using h
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
 theorem integrable_list_sum {α ι : Type} [MeasurableSpace α] (μ : Measure α)
    (L : List ι) (f : ι → α → ℂ) (hf : ∀ i ∈ L, Integrable (f i) μ) :
    Integrable (fun x => (L.map (fun i => f i x)).sum) μ := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (hf i (by simp)).add (ih (fun a ha => hf a (by simp [ha])))
 theorem integral_list_sum {α ι : Type} [MeasurableSpace α] (μ : Measure α)
    (L : List ι) (f : ι → α → ℂ) (hf : ∀ i ∈ L, Integrable (f i) μ) :
    (∫ x, (L.map (fun i => f i x)).sum ∂μ) = (L.map (fun i => ∫ x, f i x ∂μ)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [integral_add (hf i (by simp)) (integrable_list_sum μ L f (fun a ha => hf a (by simp [ha]))),
      ih (fun a ha => hf a (by simp [ha]))]
namespace PositiveDistanceData
 theorem inverse_angular_kernel_terms (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (j : ℕ) (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) (r : ℝ) (z : Plane × Plane) :
    (∫ dir, sourcePlaneWave r dir (z.1-z.2) *
      (ψ dir * inverseCircleOperator j (d.pairMaskSymbol z) dir) ∂sourceArcLength) =
      ((inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)).map (fun b =>
        b.1 * ((assignmentScale d.inverseDescriptorList d.N d.sig b.2:ℂ) *
          sourceDistanceKernel ψ (d.inverseEndpointSymbol b.2 0)
            (d.inverseEndpointSymbol b.2 1) r z.1 z.2))).sum := by
  let L := inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)
  let f := fun (b : ℂ × (PairMaskIndex → ℕ)) (dir : UnitCircle) =>
    b.1 * ((assignmentScale d.inverseDescriptorList d.N d.sig b.2:ℂ) *
      (sourcePlaneWave r dir (z.1-z.2) * (ψ dir * d.inverseEndpointSymbol b.2 0 z.1 dir *
        conj (d.inverseEndpointSymbol b.2 1 z.2 dir))))
  have he (dir : UnitCircle) : sourcePlaneWave r dir (z.1-z.2) *
      (ψ dir * inverseCircleOperator j (d.pairMaskSymbol z) dir) = (L.map (fun b => f b dir)).sum := by
    rw [d.inverseCircleOperator_pair_terms hQ]
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    dsimp [f]
    ring
  have hi : ∀ b ∈ L, Integrable (f b) sourceArcLength := by
    intro b hb
    have hm₁ : Measurable (fun dir => d.inverseEndpointSymbol b.2 0 z.1 dir) :=
      (d.inverseEndpointSymbol_measurable b.2 0).comp
        (f := fun dir : UnitCircle => (z.1,dir)) (measurable_const.prodMk measurable_id)
    have hm₂ : Measurable (fun dir => d.inverseEndpointSymbol b.2 1 z.2 dir) :=
      (d.inverseEndpointSymbol_measurable b.2 1).comp
        (f := fun dir : UnitCircle => (z.2,dir)) (measurable_const.prodMk measurable_id)
    apply Integrable.const_mul
    apply Integrable.const_mul
    refine Integrable.of_bound ?_
      (P*(symbolDerivativeConstant (2*j)^(2*j))*(symbolDerivativeConstant (2*j)^(2*j))) ?_
    · apply Measurable.aestronglyMeasurable
      apply Measurable.mul
      · unfold sourcePlaneWave; fun_prop
      · exact (hψ.mul hm₁).mul (Complex.continuous_conj.measurable.comp hm₂)
    · filter_upwards with dir
      exact distance_integrand_norm_le ψ _ _ hP
        (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _)
        (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _) hp
        (d.inverseEndpointSymbol_norm hQ j hb 0) (d.inverseEndpointSymbol_norm hQ j hb 1) r dir z.1 z.2
  simp_rw [he]
  rw [integral_list_sum sourceArcLength L f hi]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  simp only [f, integral_const_mul, sourceDistanceKernel]
 theorem inverseCircleIntegral_kernel_terms (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (n : ℕ) (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) (r : ℝ) (z : Plane × Plane) :
    sourceInverseCircleIntegral n r (z.1-z.2) ψ (d.pairMaskSymbol z) =
      (((r*dist z.1 z.2)^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1),
        (((r*dist z.1 z.2)⁻¹:ℝ):ℂ)^j *
          ((inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)).map (fun b =>
            b.1 * ((assignmentScale d.inverseDescriptorList d.N d.sig b.2:ℂ) *
              sourceDistanceKernel ψ (d.inverseEndpointSymbol b.2 0)
                (d.inverseEndpointSymbol b.2 1) r z.1 z.2))).sum := by
  unfold sourceInverseCircleIntegral
  simp only [← dist_eq_norm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact d.inverse_angular_kernel_terms hQ j ψ hψ hP hp r z
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
 theorem root_inverse_angular_kernel_terms (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ)
    (j : ℕ) (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) (r : ℝ) (z : Plane × Plane) :
    (∫ dir, sourcePlaneWave r dir (z.1-z.2) *
      (ψ dir * inverseCircleOperator j (rootPairSymbol d e N sig z) dir) ∂sourceArcLength) =
      ((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun b =>
        b.1 * ((rootAssignmentScale d e N sig b.2:ℂ) *
          sourceDistanceKernel ψ (rootLeftSymbol d N sig b.2)
            (rootRightSymbol e N sig b.2) r z.1 z.2))).sum := by
  let L := inverseLeibnizTerms j (rootMaskIndices d e)
  let f := fun (b : ℂ × (RootMaskIndex → ℕ)) (dir : UnitCircle) =>
    b.1 * ((rootAssignmentScale d e N sig b.2:ℂ) *
      (sourcePlaneWave r dir (z.1-z.2) * (ψ dir * rootLeftSymbol d N sig b.2 z.1 dir *
        conj (rootRightSymbol e N sig b.2 z.2 dir))))
  have heq (dir : UnitCircle) : sourcePlaneWave r dir (z.1-z.2) *
      (ψ dir * inverseCircleOperator j (rootPairSymbol d e N sig z) dir) = (L.map (fun b => f b dir)).sum := by
    rw [root_inverseCircleOperator_terms d e hd he N sig]
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    dsimp [f]
    ring
  have hi : ∀ b ∈ L, Integrable (f b) sourceArcLength := by
    intro b hb
    have hm₁ : Measurable (fun dir => rootLeftSymbol d N sig b.2 z.1 dir) :=
      (rootLeftSymbol_measurable d N sig b.2).comp
        (f := fun dir : UnitCircle => (z.1,dir)) (measurable_const.prodMk measurable_id)
    have hm₂ : Measurable (fun dir => rootRightSymbol e N sig b.2 z.2 dir) :=
      (rootRightSymbol_measurable e N sig b.2).comp
        (f := fun dir : UnitCircle => (z.2,dir)) (measurable_const.prodMk measurable_id)
    apply Integrable.const_mul
    apply Integrable.const_mul
    refine Integrable.of_bound ?_
      (P*(symbolDerivativeConstant (2*j)^(2*j))*(symbolDerivativeConstant (2*j)^(2*j))) ?_
    · apply Measurable.aestronglyMeasurable
      apply Measurable.mul
      · unfold sourcePlaneWave; fun_prop
      · exact (hψ.mul hm₁).mul (Complex.continuous_conj.measurable.comp hm₂)
    · filter_upwards with dir
      exact distance_integrand_norm_le ψ _ _ hP
        (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _)
        (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _) hp
        (rootLeftSymbol_norm d e hd N j sig hb) (rootRightSymbol_norm d e he N j sig hb) r dir z.1 z.2
  simp_rw [heq]
  rw [integral_list_sum sourceArcLength L f hi]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  simp only [f, integral_const_mul, sourceDistanceKernel]
 theorem root_inverseCircleIntegral_kernel_terms (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ)
    (n : ℕ) (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) (r : ℝ) (z : Plane × Plane) :
    sourceInverseCircleIntegral n r (z.1-z.2) ψ (rootPairSymbol d e N sig z) =
      (((r*dist z.1 z.2)^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1),
        (((r*dist z.1 z.2)⁻¹:ℝ):ℂ)^j *
          ((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun b =>
            b.1 * ((rootAssignmentScale d e N sig b.2:ℂ) *
              sourceDistanceKernel ψ (rootLeftSymbol d N sig b.2)
                (rootRightSymbol e N sig b.2) r z.1 z.2))).sum := by
  unfold sourceInverseCircleIntegral
  simp only [← dist_eq_norm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact root_inverse_angular_kernel_terms d e hd he N sig j ψ hψ hP hp r z
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
 theorem root_weightedInverseCircle_normalized (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) {z : Plane × Plane} (hz : 0 < dist z.1 z.2)
    (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) :
    (((dist z.1 z.2/(2:ℝ)^(-(0:ℝ)))^(-(1/2:ℝ)):ℝ):ℂ) *
      sourceInverseCircleIntegral n r (z.1-z.2) ψ (rootPairSymbol d e N sig z) =
      rootNormalizedKernel d e N sig n r ψ z := by
  rw [root_inverseCircleIntegral_kernel_terms d e hd he N sig n ψ hψ hP hp r z,
    ← mul_assoc, ← Complex.ofReal_mul,
    high_shell_weight_cancellation hr hz (by positivity)]
  unfold rootNormalizedKernel
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Complex.ofReal_pow, high_shell_inverse_power_split]
  simp only [Complex.ofReal_mul, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  simp only [rootAbsorbedCoefficient, Complex.ofReal_mul]
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
namespace PositiveDistanceData
 theorem absorbedInverseCoefficient_norm (d : PositiveDistanceData)
    (hsig : 0 ≤ d.sig) (hq : 0 < d.q) (hqs : d.sig*d.N ≤ (d.q:ℝ))
    (hw : d.a+100*d.q < d.t) {v : ℝ} (hv : (d.t:ℝ)-d.sig*d.N ≤ v) (j : ℕ)
    {b : ℂ × (PairMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)) :
    ‖d.absorbedInverseCoefficient j v b‖ ≤ ‖b.1‖ := by
  have he := minimal_assignment_scale_absorbed (fun n => d.mass n-(n:ℝ)/(d.N:ℝ))
    hsig hq hqs hw hv hb
  rw [absorbedInverseCoefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  simp only [inverseDescriptorList]
  rw [abs_of_nonneg he.1]
  exact (mul_le_mul_of_nonneg_left he.2 (norm_nonneg _)).trans_eq (mul_one _)
 theorem weightedInverseCircle_normalized (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (n : ℕ) (v : ℝ) {r : ℝ} (hr : 0 < r) {z : Plane × Plane} (hz : 0 < dist z.1 z.2)
    (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) :
    (((dist z.1 z.2/(2:ℝ)^(-(d.a:ℝ)))^(-(1/2:ℝ)):ℝ):ℂ) *
      sourceInverseCircleIntegral n r (z.1-z.2) ψ (d.pairMaskSymbol z) =
      d.normalizedHighShellKernel n v r ψ z := by
  rw [d.inverseCircleIntegral_kernel_terms hQ n ψ hψ hP hp r z,
    ← mul_assoc, ← Complex.ofReal_mul,
    high_shell_weight_cancellation hr hz (by positivity)]
  unfold normalizedHighShellKernel
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Complex.ofReal_pow, high_shell_inverse_power_split]
  simp only [Complex.ofReal_mul, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  simp only [absorbedInverseCoefficient, Complex.ofReal_mul]
  ring
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology ComplexConjugate
namespace PositiveDistanceData
theorem uniform_actual_high_shell_inverse {sig T : ℝ} (hsig : 0 < sig) :
    ∃ n N₀ : ℕ, ∀ d : PositiveDistanceData, N₀ ≤ d.N → d.sig = sig →
    0 < d.Q.side → d.StronglySeparated → 0 < d.q →
    d.sig*d.N ≤ (d.q:ℝ) → d.a+100*d.q < d.t → d.t ≤ d.N →
    ∀ v r : ℝ, (d.t:ℝ)-d.sig*d.N ≤ v → (2:ℝ)^(v-1) ≤ r →
    ∀ x ∈ (d.Q.descendant d.X).carrier, ∀ y ∈ (d.Q.descendant d.Y).carrier,
    ‖Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ))*(d.minimalMask (x,y):ℂ) -
      sourceInverseCircleIntegral n r (x-y)
        (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)))
        (d.pairMaskSymbol (x,y))‖ ≤ ((2:ℝ)^d.N)^(-T) := by
  obtain ⟨n,hn⟩ := rotated_inverse_circle_power (T := T) (c := 90) (by norm_num) hsig
  obtain ⟨P,hP,hPb⟩ := sourceConeCircle_uniform_derivatives (4*(n+1)+2)
  obtain ⟨C,hC,N₁,h₁⟩ := uniform_actual_pair_derivatives hsig 0 (4*(n+1)+2)
  obtain ⟨N₂,h₂⟩ := hn P C hP hC
  refine ⟨n,max N₁ N₂,?_⟩
  intro d hN hdsig hQ hs hq hqscale hw ht v r hv hr x hx y hy
  subst sig
  let S := policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
  let L := (d.t-d.a)/2
  have hLN : L ≤ d.N := by dsimp [L]; omega
  have hcard : S.card ≤ (d.N+1)^3+1 := (policyDescriptorList_card _ hq).trans (by omega)
  have hL : ∀ b ∈ S, descriptorLength b ≤ L := fun b hb => policyDescriptor_length_le_half _ hq hb
  have hder := h₁ d.N ((le_max_left _ _).trans hN) S id (fun _ => 0) hcard
    (by simp) L hL d.Q hQ d.ρ d.mass d.lam d.J d.i (fun _ => 1) x y (by simp) (by simp)
  let f := fun θ => d.pairMaskSymbol (x,y) (sourceUnitDirection θ)
  have he : f = fun θ =>
      inheritedCircleSymbol S id (fun _ => 0) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (fun _ => 1) x (sourceUnitDirection θ) *
      conj (inheritedCircleSymbol S id (fun _ => 0) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (fun _ => 1) y (sourceUnitDirection θ)) :=
    funext (fun θ => d.pairMaskSymbol_inherited (x,y) (sourceUnitDirection θ))
  have hf : ContDiff ℝ ∞ f := by rw [he]; exact hder.1
  have hb : ∀ j ≤ 4*(n+1)+2, ∀ θ, ‖iteratedDeriv j f θ‖ ≤ C*sourceSymbolScale d.N d.sig L^j := by
    rw [he]; exact hder.2
  let axis := sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)
  obtain ⟨φ,hφ,hdir,hgeom⟩ := strong_separation_parent_angle _ _
    (d.Q.descendant_side_pos hQ _) (d.Q.descendant_side_pos hQ _)
    hs.1 hs.2.1 hs.2.2.1 hx hy
  have hdir' : sourceUnitDirection (φ+axis) = sourceRadialUnit y x := by
    have hh := congrArg (sourceCircleRotate axis) hdir
    simpa only [axis,sourceCircleRotate_comp,sourceCircleRotate_add,neg_add_cancel,
      sourceCircleRotate_zero] using hh
  have hval : f (φ+axis) = (d.minimalMask (x,y):ℂ) := by
    change d.pairMaskSymbol (x,y) (sourceUnitDirection (φ+axis)) = _
    rw [hdir',pairMaskSymbol_radial]
  have hslack := d.actual_high_shell_stationary_slack hQ hs hsig.le hqscale hw hv hr (z := (x,y)) hx hy
  have hψ := sourceConeCircle_rotated_contDiff axis
  obtain ⟨hg₁,hg₂⟩ := sourceConeCircle_inverse_germs axis hφ
  have hpψ : Function.Periodic (fun θ => sourceConeCircle axis (sourceUnitDirection θ)) (2*Real.pi) :=
    fun θ => congrArg (sourceConeCircle axis) (sourceUnitDirection_periodic θ)
  have hpf : Function.Periodic f (2*Real.pi) :=
    fun θ => congrArg (d.pairMaskSymbol (x,y)) (sourceUnitDirection_periodic θ)
  have hh := h₂ d.N ((le_max_right _ _).trans hN) hψ hf hpψ hpf (φ+axis)
    hg₁ hg₂ (sourceSymbolScale_one_le d.N hsig.le L) hslack.1
    (sourceSymbolScale_upper d.N hsig.le hLN) hslack.2 (hPb axis) hb
  rw [hval] at hh
  rw [sourceInverseCircleIntegral_eq n r (φ+axis) hgeom hψ.continuous hf]
  simpa only [dist_eq_norm] using hh
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
theorem uniform_weighted_high_shell_inverse {sig T : ℝ} (hsig : 0 < sig) :
    ∃ n N₀ : ℕ, ∀ d : PositiveDistanceData, N₀ ≤ d.N → d.sig = sig →
    0 < d.Q.side → d.StronglySeparated → 0 < d.q →
    d.sig*d.N ≤ (d.q:ℝ) → d.a+100*d.q < d.t → d.t ≤ d.N →
    ∀ v r : ℝ, (d.t:ℝ)-d.sig*d.N ≤ v → (2:ℝ)^(v-1) ≤ r →
    ∀ x ∈ (d.Q.descendant d.X).carrier, ∀ y ∈ (d.Q.descendant d.Y).carrier,
    ‖(d.spatialWeight (x,y):ℂ)*Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ)) -
      (((dist x y/(2:ℝ)^(-(d.a:ℝ)))^(-(1/2:ℝ)):ℝ):ℂ) *
      sourceInverseCircleIntegral n r (x-y)
        (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)))
        (d.pairMaskSymbol (x,y))‖ ≤ ((2:ℝ)^d.N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_actual_high_shell_inverse (T := T) hsig
  refine ⟨n,N₀,?_⟩
  intro d hN hd hQ hs hq hqs hw ht v r hv hr x hx y hy
  have hb := h₀ d hN hd hQ hs hq hqs hw ht v r hv hr x hx y hy
  have hratio := d.separated_distance_ratio hQ hs (z := (x,y)) hx hy
  let w := (dist x y/(2:ℝ)^(-(d.a:ℝ)))^(-(1/2:ℝ))
  have hw0 : 0 ≤ w := Real.rpow_nonneg (by positivity) _
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith :
    1 ≤ dist x y/(2:ℝ)^(-(d.a:ℝ))) (by norm_num)
  have he : (d.spatialWeight (x,y):ℂ)*Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ)) -
      (w:ℂ)*sourceInverseCircleIntegral n r (x-y)
        (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)))
        (d.pairMaskSymbol (x,y)) =
      (w:ℂ)*(Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ))*(d.minimalMask (x,y):ℂ) -
        sourceInverseCircleIntegral n r (x-y)
          (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)))
          (d.pairMaskSymbol (x,y))) := by
    simp only [spatialWeight,Complex.ofReal_mul]
    dsimp [w]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw0]
  exact (mul_le_mul_of_nonneg_left hb hw0).trans
    (by simpa using mul_le_mul_of_nonneg_right hw1 (by positivity : 0 ≤ ((2:ℝ)^d.N)^(-T)))
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
 theorem measurable_list_sum {α ι : Type} [MeasurableSpace α] (L : List ι)
    (f : ι → α → ℂ) (hf : ∀ i ∈ L, Measurable (f i)) :
    Measurable (fun x => (L.map (fun i => f i x)).sum) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (hf i (by simp)).add (ih (fun a ha => hf a (by simp [ha])))
namespace PositiveDistanceData
 theorem normalizedHighShellKernel_measurable (d : PositiveDistanceData) (n : ℕ)
    (v : ℝ) (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) :
    Measurable (fun p : ℝ × (Plane × Plane) => d.normalizedHighShellKernel n v p.1 ψ p.2) := by
  unfold normalizedHighShellKernel
  apply Measurable.mul
  · fun_prop
  · apply Finset.measurable_sum
    intro j _
    apply Measurable.mul
    · fun_prop
    · apply measurable_list_sum
      intro b _
      apply Measurable.const_mul
      apply Measurable.mul
      · fun_prop
      · exact measurable_sourceDistanceKernel ψ _ _ hψ
          (d.inverseEndpointSymbol_measurable b.2 0) (d.inverseEndpointSymbol_measurable b.2 1)
 theorem uniform_normalized_high_shell_error {sig T : ℝ} (hsig : 0 < sig) :
    ∃ n N₀ : ℕ, ∀ d : PositiveDistanceData, N₀ ≤ d.N → d.sig = sig →
    0 < d.Q.side → d.StronglySeparated → 0 < d.q →
    d.sig*d.N ≤ (d.q:ℝ) → d.a+100*d.q < d.t → d.t ≤ d.N →
    ∀ v r : ℝ, (d.t:ℝ)-d.sig*d.N ≤ v → (2:ℝ)^(v-1) ≤ r →
    ∀ x ∈ (d.Q.descendant d.X).carrier, ∀ y ∈ (d.Q.descendant d.Y).carrier,
    ‖(d.spatialWeight (x,y):ℂ)*Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ)) -
      d.normalizedHighShellKernel n v r
        (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y))) (x,y)‖ ≤
      ((2:ℝ)^d.N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_weighted_high_shell_inverse (T := T) hsig
  refine ⟨n,N₀,?_⟩
  intro d hN hd hQ hs hq hqs hw ht v r hv hr x hx y hy
  have he := h₀ d hN hd hQ hs hq hqs hw ht v r hv hr x hx y hy
  have hrp : 0 < r := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hr
  have hdist : 0 < dist x y := by
    have h := (d.separated_distance_ratio hQ hs (z := (x,y)) hx hy).1
    have hp : 0 < (2:ℝ)^(-(d.a:ℝ)) := by positivity
    exact (mul_pos (by norm_num : (0:ℝ) < 96) hp).trans_le ((le_div_iff₀ hp).mp h)
  rw [d.weightedInverseCircle_normalized hQ n v (r := r) hrp (z := (x,y)) hdist _
    (measurable_sourceConeCircle _) (by norm_num : (0:ℝ) ≤ 1) (sourceConeCircle_norm_le _)] at he
  exact he
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem rootNormalizedKernel_measurable (d e : RootEndpointData) (N : ℕ) (sig : ℝ) (n : ℕ)
    (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) :
    Measurable (fun p : ℝ × (Plane × Plane) => rootNormalizedKernel d e N sig n p.1 ψ p.2) := by
  unfold rootNormalizedKernel
  apply Measurable.mul
  · fun_prop
  · apply Finset.measurable_sum
    intro j _hj
    apply Measurable.mul
    · fun_prop
    · apply measurable_list_sum
      intro b _hb
      apply Measurable.const_mul
      apply Measurable.mul
      · fun_prop
      · exact measurable_sourceDistanceKernel ψ _ _ hψ
          (rootLeftSymbol_measurable d N sig b.2) (rootRightSymbol_measurable e N sig b.2)
theorem uniform_root_normalized_error {sig δ T : ℝ}
    (hsig : 0 < sig) (hsmall : sig ≤ 1/4) (hδ : 0 < δ) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀, ∀ d e : RootEndpointData,
    0 < d.Q.side → 0 < e.Q.side →
    d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    (∀ b ∈ d.S, descriptorLength b ≤ N/2) →
    (∀ b ∈ e.S, descriptorLength b ≤ N/2) →
    ∀ U V : DyadicSquare, 0 < U.side → 0 < V.side →
    ∀ s : ℝ, U.side ≤ s → V.side ≤ s → 100*s ≤ dist U.center V.center →
    ∀ r : ℝ, (2:ℝ)^((N:ℝ)-1) ≤ r →
    ∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ dist x y →
    ‖(rootSpatialWeight d e N sig (x,y):ℂ)*Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ)) -
      rootNormalizedKernel d e N sig n r (sourceConeCircle (sourceParentAxis U V)) (x,y)‖ ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_root_weighted_inverse (T := T) hsig hsmall hδ
  refine ⟨n,N₀,?_⟩
  intro N hN d e hd he hc₁ hc₂ hL₁ hL₂ U V hU hV s hUs hVs hsep r hr x hx y hy hxy
  have hb := h₀ N hN d e hd he hc₁ hc₂ hL₁ hL₂ U V hU hV s hUs hVs hsep r hr x hx y hy hxy
  have hrp : 0 < r := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hr
  have hdist : 0 < dist x y := hδ.trans_le hxy
  have heq := root_weightedInverseCircle_normalized d e hd he N sig n (r := r) hrp (z := (x,y)) hdist
    (sourceConeCircle (sourceParentAxis U V)) (measurable_sourceConeCircle _)
    (by norm_num : (0:ℝ) ≤ 1) (sourceConeCircle_norm_le _)
  simp only [neg_zero,Real.rpow_zero,div_one] at heq
  rw [heq] at hb
  exact hb
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal
theorem rootWeightedPair_le (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᵐ z ∂d.ρ.prod e.ρ, δ ≤ dist z.1 z.2) :
    rootWeightedPair d e N sig ≤ ENNReal.ofReal (δ^(-(1/2:ℝ))) • d.ρ.prod e.ρ := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [hsep] with z hz
  exact ENNReal.ofReal_le_ofReal (rootSpatialWeight_le d e hd he N sig hδ hz)
theorem rootWeightedPair_isFinite (d e : RootEndpointData) [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (N : ℕ) (sig : ℝ) (hd : 0 < d.Q.side) (he : 0 < e.Q.side) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᵐ z ∂d.ρ.prod e.ρ, δ ≤ dist z.1 z.2) :
    IsFiniteMeasure (rootWeightedPair d e N sig) := by
  constructor
  apply (Measure.le_iff.mp (rootWeightedPair_le d e N sig hd he hδ hsep) univ MeasurableSet.univ).trans_lt
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
theorem rootWeightedDistance_isFinite (d e : RootEndpointData) [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (N : ℕ) (sig : ℝ) (hd : 0 < d.Q.side) (he : 0 < e.Q.side) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᵐ z ∂d.ρ.prod e.ρ, δ ≤ dist z.1 z.2) :
    IsFiniteMeasure (rootWeightedDistance d e N sig) := by
  let := rootWeightedPair_isFinite d e N sig hd he hδ hsep
  unfold rootWeightedDistance
  infer_instance
theorem integral_rootWeightedDistance (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ)
    (F : ℝ → ℂ) (hF : AEStronglyMeasurable F (rootWeightedDistance d e N sig)) :
    (∫ t, F t ∂rootWeightedDistance d e N sig) =
      ∫ z, rootSpatialWeight d e N sig z • F (dist z.1 z.2) ∂d.ρ.prod e.ρ := by
  rw [rootWeightedDistance,integral_map (by fun_prop) hF,rootWeightedPair]
  calc
    _ = ∫ z, (ENNReal.ofReal (rootSpatialWeight d e N sig z)).toReal • F (dist z.1 z.2) ∂d.ρ.prod e.ρ :=
      integral_withDensity_eq_integral_toReal_smul
        (rootSpatialWeight_measurable d e N sig).ennreal_ofReal
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [ENNReal.toReal_ofReal (rootSpatialWeight_nonneg d e hd he N sig z)]
theorem rootWeightedDistance_fourier (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig r : ℝ) :
    charFun (rootWeightedDistance d e N sig) r =
      ∫ z, (rootSpatialWeight d e N sig z : ℂ)*Complex.exp (Complex.I*((r*dist z.1 z.2:ℝ):ℂ))
        ∂d.ρ.prod e.ρ := by
  rw [charFun_apply_real,integral_rootWeightedDistance d e hd he N sig _ (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring_nf
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
theorem rootNormalizedF_error_of_pointwise (d e : RootEndpointData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ)
    (n : ℕ) (U V : DyadicSquare) (r ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᵐ z ∂d.ρ.prod e.ρ, δ ≤ dist z.1 z.2)
    (herr : ∀ᵐ z ∂d.ρ.prod e.ρ,
      ‖(rootSpatialWeight d e N sig z:ℂ)*Complex.exp (Complex.I*((r*dist z.1 z.2:ℝ):ℂ)) -
        rootNormalizedKernel d e N sig n r (sourceConeCircle (sourceParentAxis U V)) z‖ ≤ ε) :
    Integrable (rootNormalizedKernel d e N sig n r (sourceConeCircle (sourceParentAxis U V)))
      (d.ρ.prod e.ρ) ∧
    ‖charFun (rootWeightedDistance d e N sig) r - rootNormalizedF d e N sig n U V r‖ ≤
      (d.ρ.prod e.ρ).real univ * ε := by
  let μ := d.ρ.prod e.ρ
  let ψ := sourceConeCircle (sourceParentAxis U V)
  let K := rootNormalizedKernel d e N sig n r ψ
  let f := fun z : Plane × Plane =>
    (rootSpatialWeight d e N sig z:ℂ)*Complex.exp (Complex.I*((r*dist z.1 z.2:ℝ):ℂ))
  have hfm : Measurable f := by
    apply Measurable.mul (Complex.measurable_ofReal.comp (rootSpatialWeight_measurable d e N sig))
    fun_prop
  have hfb : ∀ᵐ z ∂μ, ‖f z‖ ≤ δ^(-(1/2:ℝ)) := by
    filter_upwards [hsep] with z hz
    have hw := rootSpatialWeight_le d e hd he N sig hδ hz
    have hw0 := rootSpatialWeight_nonneg d e hd he N sig z
    simpa [f,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.mul_im,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw0] using hw
  have hfi : Integrable f μ := Integrable.of_bound hfm.aestronglyMeasurable _ hfb
  have hkm : Measurable K := (rootNormalizedKernel_measurable d e N sig n ψ
    (measurable_sourceConeCircle _)).comp (f := fun z : Plane × Plane => (r,z))
      (measurable_const.prodMk measurable_id)
  have hki : Integrable K μ := by
    refine Integrable.of_bound hkm.aestronglyMeasurable (ε+δ^(-(1/2:ℝ))) ?_
    filter_upwards [herr,hfb] with z hz hb
    calc
      ‖K z‖ = ‖(K z-f z)+f z‖ := by rw [sub_add_cancel]
      _ ≤ ‖K z-f z‖+‖f z‖ := norm_add_le _ _
      _ ≤ ε+δ^(-(1/2:ℝ)) := add_le_add (by simpa only [norm_sub_rev] using hz) hb
  refine ⟨hki,?_⟩
  rw [rootWeightedDistance_fourier d e hd he N sig r,rootNormalizedF]
  change ‖(∫ z, f z ∂μ)-(∫ z, K z ∂μ)‖ ≤ _
  rw [← integral_sub hfi hki]
  exact (norm_integral_le_of_norm_le_const herr).trans_eq (mul_comm _ _)
theorem rootNormalizedF_measurable (d e : RootEndpointData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ] (N : ℕ) (sig : ℝ)
    (n : ℕ) (U V : DyadicSquare) : Measurable (rootNormalizedF d e N sig n U V) :=
  (rootNormalizedKernel_measurable d e N sig n _ (measurable_sourceConeCircle _)).stronglyMeasurable.integral_prod_right'.measurable
theorem root_pair_ae_patches (d e : RootEndpointData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ] (U V : DyadicSquare)
    (hU : ∀ᵐ x ∂d.ρ, x ∈ U.carrier) (hV : ∀ᵐ y ∂e.ρ, y ∈ V.carrier) :
    ∀ᵐ z ∂d.ρ.prod e.ρ, z.1 ∈ U.carrier ∧ z.2 ∈ V.carrier :=
  (Measure.quasiMeasurePreserving_fst.ae hU).and (Measure.quasiMeasurePreserving_snd.ae hV)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Filter
open scoped ComplexConjugate
theorem spatialPairPhase_continuous (s : ℝ) :
    Continuous (fun p : Plane × (Plane × Plane) => spatialPairPhase s p.1 p.2) := by
  unfold spatialPairPhase spatialFourierPhase
  fun_prop
theorem spatialPairPhase_norm (s : ℝ) (ξ : Plane) (z : Plane × Plane) :
    ‖spatialPairPhase s ξ z‖ = 1 := by
  simp [spatialPairPhase, spatialFourierPhase_norm]
theorem spatialFourier_joint_integrable (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (μ : Measure (Plane × Plane)) [IsFiniteMeasure μ]
    (A : Plane × Plane → ℂ) (hA : Measurable A) {C : ℝ}
    (hb : ∀ z, ‖A z‖ ≤ C) :
    Integrable (fun p : Plane × (Plane × Plane) =>
      spatialFourierCoeff δ L hδ hL j p.1 * (spatialPairPhase s p.1 p.2 * A p.2))
      (volume.prod μ) := by
  have hm : AEStronglyMeasurable (fun p : Plane × (Plane × Plane) =>
      spatialFourierCoeff δ L hδ hL j p.1 * (spatialPairPhase s p.1 p.2 * A p.2))
      (volume.prod μ) :=
    (spatialFourierCoeff δ L hδ hL j).continuous.aestronglyMeasurable.comp_fst.mul
      ((spatialPairPhase_continuous s).aestronglyMeasurable.mul
        hA.aestronglyMeasurable.comp_snd)
  apply (((spatialFourierCoeff_integrable δ L hδ hL j).norm.comp_fst μ).mul_const C).mono' hm
  filter_upwards with p
  simp only [norm_mul, spatialPairPhase_norm, one_mul]
  exact mul_le_mul_of_nonneg_left (hb p.2) (norm_nonneg _)
theorem spatialFourier_integral_swap (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (μ : Measure (Plane × Plane)) [IsFiniteMeasure μ]
    (A : Plane × Plane → ℂ) (hA : Measurable A) {C : ℝ}
    (hb : ∀ z, ‖A z‖ ≤ C) :
    (∫ z, spatialAnnulusKernel δ L hδ hL j (s⁻¹ • (z.1-z.2)) * A z ∂μ) =
      ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ *
        ∫ z, spatialPairPhase s ξ z * A z ∂μ := by
  have he (z : Plane × Plane) :
      spatialAnnulusKernel δ L hδ hL j (s⁻¹ • (z.1-z.2)) * A z =
        ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ * (spatialPairPhase s ξ z * A z) := by
    rw [← spatialFourierSeparation, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with ξ
    dsimp [spatialPairPhase]
    ring
  simp_rw [he]
  simpa only [integral_const_mul] using
    (integral_integral_swap (f := fun ξ z => spatialFourierCoeff δ L hδ hL j ξ *
      (spatialPairPhase s ξ z * A z))
      (spatialFourier_joint_integrable δ L hδ hL j s μ A hA hb)).symm
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ComplexConjugate
theorem spatialPhasedSymbol_norm (s : ℝ) (ξ : Plane)
    (b : Plane → UnitCircle → ℂ) (x : Plane) (ω : UnitCircle) :
    ‖spatialPhasedSymbol s ξ b x ω‖ = ‖b x ω‖ := by
  simp [spatialPhasedSymbol, spatialFourierPhase_norm]
theorem spatialPhasedSymbol_measurable (s : ℝ) (ξ : Plane)
    (b : Plane → UnitCircle → ℂ)
    (hb : Measurable (fun z : Plane × UnitCircle => b z.1 z.2)) :
    Measurable (fun z : Plane × UnitCircle => spatialPhasedSymbol s ξ b z.1 z.2) := by
  apply Measurable.mul _ hb
  unfold spatialFourierPhase
  fun_prop
theorem spatialPhased_inherited {ι : Type} (S : Finset ι) (d : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (s : ℝ) (ξ x : Plane) (ω : UnitCircle) :
    spatialPhasedSymbol s ξ (inheritedCircleSymbol S d k Q ρ m N lam sig J i h) x ω =
      inheritedCircleSymbol S d k Q ρ m N lam sig J i
        (fun x => spatialFourierPhase s ξ x * h x) x ω := by
  simp only [spatialPhasedSymbol, inheritedCircleSymbol, mul_assoc]
theorem sourceDistanceKernel_phased (s : ℝ) (ξ : Plane) (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (r : ℝ) (x y : Plane) :
    sourceDistanceKernel ψ (spatialPhasedSymbol s ξ b₁) (spatialPhasedSymbol s ξ b₂) r x y =
      spatialPairPhase s ξ (x,y) * sourceDistanceKernel ψ b₁ b₂ r x y := by
  simp only [sourceDistanceKernel, spatialPhasedSymbol, spatialPairPhase, map_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ComplexConjugate
 theorem spatialDistanceForm_separation (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (X Y : Set Plane) (M₁ M₂ : ℝ) (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {P B₁ B₂ : ℝ} (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hp : ∀ ω, ‖ψ ω‖ ≤ P) (hb₁ : ∀ x ω, ‖b₁ x ω‖ ≤ B₁)
    (hb₂ : ∀ y ω, ‖b₂ y ω‖ ≤ B₂) (r : ℝ) :
    (M₁*M₂)⁻¹ • (∫ z, spatialAnnulusKernel δ L hδ hL j (s⁻¹ • (z.1-z.2)) *
      sourceDistanceKernel ψ b₁ b₂ r z.1 z.2 ∂((ρ.restrict X).prod (ν.restrict Y))) =
      ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ *
        sourceDistanceF ψ
          (fun z => sourceAngularTransform ρ X M₁ (spatialPhasedSymbol s ξ b₁) z.1 z.2)
          (fun z => sourceAngularTransform ν Y M₂ (spatialPhasedSymbol s ξ b₂) z.1 z.2) r := by
  have hmk : Measurable (fun z : Plane × Plane => sourceDistanceKernel ψ b₁ b₂ r z.1 z.2) :=
    (measurable_sourceDistanceKernel ψ b₁ b₂ hψ h₁ h₂).comp (f := fun z : Plane × Plane => (r,z))
      (show Measurable (fun z : Plane × Plane => (r,z)) from measurable_const.prodMk measurable_id)
  have hbk := sourceDistanceKernel_norm_le ψ b₁ b₂ hP hB₁ hB₂ hp hb₁ hb₂ r
  rw [spatialFourier_integral_swap δ L hδ hL j s _ _ hmk (fun z => hbk z.1 z.2),
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with ξ
  have hm₁ := spatialPhasedSymbol_measurable s ξ b₁ h₁
  have hm₂ := spatialPhasedSymbol_measurable s ξ b₂ h₂
  have hb₁' : ∀ x ω, ‖spatialPhasedSymbol s ξ b₁ x ω‖ ≤ B₁ := by
    intro x ω
    rw [spatialPhasedSymbol_norm]
    exact hb₁ x ω
  have hb₂' : ∀ x ω, ‖spatialPhasedSymbol s ξ b₂ x ω‖ ≤ B₂ := by
    intro x ω
    rw [spatialPhasedSymbol_norm]
    exact hb₂ x ω
  rw [sourceDistanceF_endpoint_integral ρ ν X Y M₁ M₂ ψ _ _ hψ hm₁ hm₂
    hP hB₁ hB₂ hp hb₁' hb₂']
  have hm : Measurable (fun z : Plane × Plane => sourceDistanceKernel ψ
      (spatialPhasedSymbol s ξ b₁) (spatialPhasedSymbol s ξ b₂) r z.1 z.2) :=
    (measurable_sourceDistanceKernel ψ _ _ hψ hm₁ hm₂).comp (f := fun z : Plane × Plane => (r,z)) (show Measurable (fun z : Plane × Plane => (r,z)) from measurable_const.prodMk measurable_id)
  have hi : Integrable (fun z : Plane × Plane => sourceDistanceKernel ψ
      (spatialPhasedSymbol s ξ b₁) (spatialPhasedSymbol s ξ b₂) r z.1 z.2)
      ((ρ.restrict X).prod (ν.restrict Y)) :=
    Integrable.of_bound hm.aestronglyMeasurable (P*B₁*B₂*sourceArcLength.real univ)
      (Eventually.of_forall (fun z => sourceDistanceKernel_norm_le ψ _ _ hP hB₁ hB₂
        hp hb₁' hb₂' r z.1 z.2))
  rw [← integral_prod _ hi]
  simp_rw [sourceDistanceKernel_phased]
  simp only [Complex.real_smul]
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
 theorem separatedSpatialDistanceForm (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) {s : ℝ} (hs : 0 < s) (ρ ν : Measure Plane)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (X Y : Set Plane)
    (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, δ ≤ dist x y / s ∧ dist x y / s ≤ L)
    (M₁ M₂ : ℝ) (ψ : UnitCircle → ℂ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {P B₁ B₂ : ℝ} (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hp : ∀ ω, ‖ψ ω‖ ≤ P) (hb₁ : ∀ x ω, ‖b₁ x ω‖ ≤ B₁)
    (hb₂ : ∀ y ω, ‖b₂ y ω‖ ≤ B₂) (r : ℝ) :
    (M₁*M₂)⁻¹ • (∫ z, (↑((dist z.1 z.2 / s)^j)⁻¹ : ℂ) *
      sourceDistanceKernel ψ b₁ b₂ r z.1 z.2 ∂((ρ.restrict X).prod (ν.restrict Y))) =
      ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ *
        sourceDistanceF ψ
          (fun z => sourceAngularTransform ρ X M₁ (spatialPhasedSymbol s ξ b₁) z.1 z.2)
          (fun z => sourceAngularTransform ν Y M₂ (spatialPhasedSymbol s ξ b₂) z.1 z.2) r := by
  rw [← spatialDistanceForm_separation δ L hδ hL j s ρ ν X Y M₁ M₂ ψ b₁ b₂
    hψ h₁ h₂ hP hB₁ hB₂ hp hb₁ hb₂]
  congr 1
  apply integral_congr_ae
  have hx : ∀ᵐ z ∂((ρ.restrict X).prod (ν.restrict Y)), z.1 ∈ X :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hX)
  have hy : ∀ᵐ z ∂((ρ.restrict X).prod (ν.restrict Y)), z.2 ∈ Y :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hY)
  filter_upwards [hx,hy] with z hz₁ hz₂
  have hd := hsep z.1 hz₁ z.2 hz₂
  have he := spatialInverseDistance_separation δ L hδ hL j hs hd.1 hd.2
  rw [spatialFourierSeparation] at he
  rw [he]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem measurable_sourceCellwiseDistanceF (P Q : DyadicSquare)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (n m : ℕ) (M₁ M₂ : ℝ) (ψ : CellPath → CellPath → UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : ∀ A B, Measurable (ψ A B))
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2)) :
    Measurable (sourceCellwiseDistanceF P Q ρ ν n m M₁ M₂ ψ b₁ b₂) := by
  unfold sourceCellwiseDistanceF
  apply Finset.measurable_sum
  intro A _
  apply Finset.measurable_sum
  intro B _
  exact measurable_sourceDistanceF _ _ _ (hψ A B)
    (measurable_sourceAngularTransform ρ _ M₁ b₁ h₁)
    (measurable_sourceAngularTransform ν _ M₂ b₂ h₂)
theorem sourceCellwiseDistanceF_constant (P Q : DyadicSquare) (hP : 0 < P.side) (hQ : 0 < Q.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n m : ℕ)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (ψ : UnitCircle → ℂ) (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {W B₁ B₂ : ℝ} (hW : 0 ≤ W) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw : ∀ dir, ‖ψ dir‖ ≤ W) (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁)
    (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂) (r : ℝ) :
    sourceCellwiseDistanceF P Q ρ ν n m M₁ M₂ (fun _ _ => ψ) b₁ b₂ r =
      sourceDistanceF ψ (fun z => sourceAngularTransform ρ P.carrier M₁ b₁ z.1 z.2)
        (fun z => sourceAngularTransform ν Q.carrier M₂ b₂ z.1 z.2) r := by
  have hh := sourceDistanceF_split P Q hP hQ ρ ν n m M₁ M₂ M₁ M₂ hM₁.ne' hM₂.ne'
    ψ b₁ b₂ hψ h₁ h₂ hW hB₁ hB₂ hw hb₁ hb₂ r
  simpa only [sourceCellwiseDistanceF, div_self hM₁.ne', div_self hM₂.ne', one_mul, one_smul] using hh.symm
theorem sourceCellwiseDistanceF_kernel_bound (P Q : DyadicSquare) (hP : 0 < P.side) (hQ : 0 < Q.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n m : ℕ)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (ψ : CellPath → CellPath → UnitCircle → ℂ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (hψ : ∀ A B, Measurable (ψ A B))
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {W B₁ B₂ ε : ℝ} (hW : 0 ≤ W) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw : ∀ A B dir, ‖ψ A B dir‖ ≤ W) (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁)
    (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂) (r : ℝ)
    (he : ∀ A ∈ occupiedAnchorPaths P ρ n, ∀ B ∈ occupiedAnchorPaths Q ν m,
      ∀ x ∈ (P.descendant A).carrier, ∀ y ∈ (Q.descendant B).carrier,
      ‖sourceDistanceKernel (ψ A B) b₁ b₂ r x y‖ ≤ ε) :
    ‖sourceCellwiseDistanceF P Q ρ ν n m M₁ M₂ ψ b₁ b₂ r‖ ≤
      ε*((ρ P.carrier).toReal/M₁)*((ν Q.carrier).toReal/M₂) := by
  unfold sourceCellwiseDistanceF
  simp_rw [sourceDistanceF_endpoint_integral ρ ν _ _ _ _ _ b₁ b₂ (hψ _ _) h₁ h₂
    hW hB₁ hB₂ (hw _ _) hb₁ hb₂]
  exact occupied_pair_error_sum_le P Q hP hQ ρ ν n m hM₁ hM₂ _ he
theorem sourceCellwiseDistanceF_partition (P Q : DyadicSquare) (hP : 0 < P.side) (hQ : 0 < Q.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n m : ℕ)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (ψ : UnitCircle → ℂ) (χ : CellPath → CellPath → UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ) (hχ : ∀ A B, Measurable (χ A B))
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {W B₁ B₂ : ℝ} (hW : 0 ≤ W) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw : ∀ dir, ‖ψ dir‖ ≤ W) (hc : ∀ A B dir, ‖χ A B dir‖ ≤ 1)
    (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂) (r : ℝ) :
    sourceDistanceF ψ (fun z => sourceAngularTransform ρ P.carrier M₁ b₁ z.1 z.2)
      (fun z => sourceAngularTransform ν Q.carrier M₂ b₂ z.1 z.2) r =
      sourceCellwiseDistanceF P Q ρ ν n m M₁ M₂ (fun A B dir => ψ dir*(1-χ A B dir)) b₁ b₂ r +
      sourceCellwiseDistanceF P Q ρ ν n m M₁ M₂ (fun A B dir => ψ dir*χ A B dir) b₁ b₂ r := by
  rw [← sourceCellwiseDistanceF_constant P Q hP hQ ρ ν n m hM₁ hM₂ ψ b₁ b₂ hψ h₁ h₂
    hW hB₁ hB₂ hw hb₁ hb₂ r]
  unfold sourceCellwiseDistanceF
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B _
  exact sourceDistanceF_retained_add_discarded ψ (χ A B) _ _ r hψ (hχ A B)
    ((measurable_sourceAngularTransform ρ _ M₁ b₁ h₁).comp (measurable_const.prodMk measurable_id))
    ((measurable_sourceAngularTransform ν _ M₂ b₂ h₂).comp (measurable_const.prodMk measurable_id))
    hW (by positivity) hw (hc A B)
    (sourceAngularTransform_norm_le ρ _ M₁ hM₁ b₁ B₁ (fun x _ => hb₁ x) r)
    (sourceAngularTransform_norm_le ν _ M₂ hM₂ b₂ B₂ (fun y _ => hb₂ y) r)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem integrable_norm_square_bounded (μ : Measure ℝ) [IsFiniteMeasure μ]
    (F : ℝ → ℂ) (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ r ∂μ, ‖F r‖ ≤ B) : Integrable (fun r => ‖F r‖^2) μ := by
  apply (integrable_const (B^2)).mono (hF.norm.pow_const 2).aestronglyMeasurable
  filter_upwards [hb] with r hr
  simp only [norm_pow, Real.norm_eq_abs, abs_of_nonneg hB, abs_of_nonneg (norm_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hr 2
theorem sourceDistanceHF_eq_ofReal (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (sourceAngularShellMeasure v Ψ)]
    (ψ : UnitCircle → ℂ) (U V : ℝ × UnitCircle → ℂ)
    (hF : Measurable (sourceDistanceF ψ U V)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ r ∂sourceAngularShellMeasure v Ψ, ‖sourceDistanceF ψ U V r‖ ≤ B) :
    sourceDistanceHF a v Ψ ψ U V =
      ENNReal.ofReal (sourceRadialSquareEnergy a v Ψ (sourceDistanceF ψ U V)) := by
  have hi := integrable_norm_square_bounded (sourceAngularShellMeasure v Ψ) _ hF hB hb
  have he : (∫⁻ r, ‖sourceDistanceF ψ U V r‖ₑ^2 ∂sourceAngularShellMeasure v Ψ) =
      ENNReal.ofReal (∫ r, ‖sourceDistanceF ψ U V r‖^2 ∂sourceAngularShellMeasure v Ψ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (fun r => sq_nonneg _))]
    apply lintegral_congr
    intro r
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [sourceDistanceHF, he, ← ENNReal.ofReal_mul (by positivity)]
  rfl
theorem sourceRadialSquareEnergy_error_le (a v : ℝ) (Ψ : ℝ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hΨ : ∀ t, Ψ t ≤ W) (hs : ∀ t, 4 < t → Ψ t = 0)
    (F G : ℝ → ℂ) (hF : Measurable F) (hG : Measurable G)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hGb : ∀ᵐ r ∂sourceAngularShellMeasure v Ψ, ‖G r‖ ≤ B)
    (he : ∀ᵐ r ∂sourceAngularShellMeasure v Ψ, ‖F r-G r‖ ≤ ε) :
    |sourceRadialSquareEnergy a v Ψ F - sourceRadialSquareEnergy a v Ψ G| ≤
      (2:ℝ)^(2*(v-a)) * (2*B*ε+ε^2) * (4*W) := by
  let μ := sourceAngularShellMeasure v Ψ
  let : IsFiniteMeasure μ := sourceAngularShellMeasure_finite v Ψ hW hΨ hs
  have hFb : ∀ᵐ r ∂μ, ‖F r‖ ≤ B+ε := by
    filter_upwards [hGb, he] with r hgr her
    have ht := norm_add_le (G r) (F r-G r)
    rw [add_sub_cancel] at ht
    exact ht.trans (add_le_add hgr her)
  have hFi := integrable_norm_square_bounded μ F hF (add_nonneg hB hε) hFb
  have hGi := integrable_norm_square_bounded μ G hG hB hGb
  have herr : ∀ᵐ r ∂μ, ‖‖F r‖^2-‖G r‖^2‖ ≤ 2*B*ε+ε^2 := by
    filter_upwards [hGb, he] with r hgr her
    have hh := complex_squared_norm_error (G r) (F r-G r)
    rw [add_sub_cancel] at hh
    apply hh.trans
    gcongr
  have hi := norm_integral_le_of_norm_le_const herr
  have hmass := sourceAngularShellMeasure_real_mass_le v Ψ hW hΨ hs
  unfold sourceRadialSquareEnergy
  rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
    ← integral_sub hFi hGi]
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2:ℝ)^(2*(v-a)))).trans
  calc
    _ = (2:ℝ)^(2*(v-a)) * (2*B*ε+ε^2) * μ.real univ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceAngularShellMeasure_ae_nonzero (v : ℝ) (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) :
    ∀ᵐ r ∂sourceAngularShellMeasure v Ψ, Ψ (r/(2:ℝ)^v) ≠ 0 := by
  unfold sourceAngularShellMeasure
  apply (ae_withDensity_iff (by fun_prop)).mpr
  filter_upwards with r hr
  intro hz
  apply hr
  simp only [hz, zero_div, ENNReal.ofReal_zero]
theorem sourceParentF_partition (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (hX : 0 < X.side) (hY : 0 < Y.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n : ℕ)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂) (r : ℝ) :
    sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂ r =
      sourceParentRetainedF N sig t X Y ρ ν n M₁ M₂ b₁ b₂ r +
      sourceParentDiscardedF N sig t X Y ρ ν n M₁ M₂ b₁ b₂ r :=
  sourceCellwiseDistanceF_partition X Y hX hY ρ ν n n hM₁ hM₂ _ _ b₁ b₂
    (measurable_sourceConeCircle _) (sourceParentInactiveSelection_measurable _ _ _ _ _)
    h₁ h₂ (by norm_num) hB₁ hB₂ (sourceConeCircle_norm_le _)
    (sourceParentInactiveSelection_norm_le _ _ _ _ _) hb₁ hb₂ r
theorem sourceParentRetainedF_measurable (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (n : ℕ) (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2)) :
    Measurable (sourceParentRetainedF N sig t X Y ρ ν n M₁ M₂ b₁ b₂) :=
  measurable_sourceCellwiseDistanceF X Y ρ ν n n M₁ M₂ _ _ _
    (fun A B => (measurable_sourceConeCircle _).mul
      (measurable_const.sub (sourceParentInactiveSelection_measurable _ _ _ _ _ A B))) h₁ h₂
theorem sourceParentDistanceF_measurable (X Y : DyadicSquare) (ρ ν : Measure Plane)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2)) :
    Measurable (sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂) :=
  measurable_sourceDistanceF _ _ _ (measurable_sourceConeCircle _)
    (measurable_sourceAngularTransform ρ _ _ b₁ h₁)
    (measurable_sourceAngularTransform ν _ _ b₂ h₂)
theorem parent_retained_energy_error_le (N : ℕ) (sig t a v : ℝ)
    (X Y : DyadicSquare) (hX : 0 < X.side) (hY : 0 < Y.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n : ℕ)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) {W : ℝ} (hW : 0 ≤ W)
    (hΨW : ∀ t, Ψ t ≤ W) (hs : ∀ t, 4 < t → Ψ t = 0)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hfull : ∀ r, ‖sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂ r‖ ≤ C)
    (he : ∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 →
      ‖sourceParentDiscardedF N sig t X Y ρ ν n M₁ M₂ b₁ b₂ r‖ ≤ ε) :
    |sourceRadialSquareEnergy a v Ψ (sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂) -
      sourceRadialSquareEnergy a v Ψ (sourceParentRetainedF N sig t X Y ρ ν n M₁ M₂ b₁ b₂)| ≤
      (2:ℝ)^(2*(v-a)) * (2*C*ε+ε^2) * (4*W) := by
  rw [abs_sub_comm]
  apply sourceRadialSquareEnergy_error_le a v Ψ hW hΨW hs _ _
    (sourceParentRetainedF_measurable N sig t X Y ρ ν n M₁ M₂ b₁ b₂ h₁ h₂)
    (sourceParentDistanceF_measurable X Y ρ ν M₁ M₂ b₁ b₂ h₁ h₂) hC hε
    (Filter.Eventually.of_forall hfull)
  filter_upwards [sourceAngularShellMeasure_ae_nonzero v Ψ hΨ] with r hr
  rw [sourceParentF_partition N sig t X Y hX hY ρ ν n hM₁ hM₂ b₁ b₂ h₁ h₂ hB₁ hB₂ hb₁ hb₂,
    sub_add_cancel_left, norm_neg]
  exact he r hr
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
theorem rootDistanceEndpointKernel_measurable (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (U V : DyadicSquare) (j : ℕ) (k : RootMaskIndex → ℕ) (r : ℝ) :
    Measurable (rootDistanceEndpointKernel d e N sig U V j k r) := by
  unfold rootDistanceEndpointKernel
  apply Measurable.mul
  · fun_prop
  · exact (measurable_sourceDistanceKernel _ _ _ (measurable_sourceConeCircle _)
      (rootLeftSymbol_measurable d N sig k) (rootRightSymbol_measurable e N sig k)).comp
      (f := fun z : Plane × Plane => (r,z)) (measurable_const.prodMk measurable_id)
theorem rootDistanceEndpointKernel_integrable (d e : RootEndpointData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ] (N : ℕ) (sig : ℝ)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (U V : DyadicSquare)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ᵐ z ∂d.ρ.prod e.ρ, δ ≤ dist z.1 z.2)
    (j : ℕ) {b : ℂ × (RootMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (rootMaskIndices d e)) (r : ℝ) :
    Integrable (rootDistanceEndpointKernel d e N sig U V j b.2 r) (d.ρ.prod e.ρ) := by
  let C := symbolDerivativeConstant (2*j)^(2*j)
  have hC : 0 ≤ C := pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  refine Integrable.of_bound (rootDistanceEndpointKernel_measurable d e N sig U V j b.2 r).aestronglyMeasurable
    (δ⁻¹^j*(1*C*C*sourceArcLength.real univ)) ?_
  filter_upwards [hsep] with z hz
  have hinv := inv_anti₀ hδ hz
  have hn : ‖((((dist z.1 z.2)⁻¹)^j:ℝ):ℂ)‖ ≤ δ⁻¹^j := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) hinv j
  have hk := sourceDistanceKernel_norm_le (sourceConeCircle (sourceParentAxis U V)) _ _ (by norm_num : (0:ℝ) ≤ 1) hC hC
    (sourceConeCircle_norm_le (sourceParentAxis U V)) (rootLeftSymbol_norm d e hd N j sig hb)
    (rootRightSymbol_norm d e he N j sig hb) r z.1 z.2
  change ‖_ * _‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul hn hk (norm_nonneg _) (by positivity)
theorem rootDistanceEndpointKernel_form (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (d e : RootEndpointData) [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (N : ℕ) (sig : ℝ) (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (U V : DyadicSquare)
    (hcarry₁ : ∀ᵐ x ∂d.ρ, x ∈ U.carrier) (hcarry₂ : ∀ᵐ y ∂e.ρ, y ∈ V.carrier)
    (hsep : ∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ dist x y ∧ dist x y ≤ L)
    (j : ℕ) {b : ℂ × (RootMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (rootMaskIndices d e)) (r : ℝ) :
    (∫ z, rootDistanceEndpointKernel d e N sig U V j b.2 r z ∂d.ρ.prod e.ρ) =
      ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ *
        sourceParentDistanceF U V d.ρ e.ρ 1 1
          (spatialPhasedSymbol 1 ξ (rootLeftSymbol d N sig b.2))
          (spatialPhasedSymbol 1 ξ (rootRightSymbol e N sig b.2)) r := by
  have hC : 0 ≤ symbolDerivativeConstant (2*j)^(2*j) :=
    pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  have hh := separatedSpatialDistanceForm δ L hδ hL j (s := 1) (by norm_num)
    d.ρ e.ρ U.carrier V.carrier U.measurable V.measurable
    (fun x hx y hy => by simpa only [div_one] using hsep x hx y hy)
    1 1 _ _ _ (measurable_sourceConeCircle (sourceParentAxis U V))
    (rootLeftSymbol_measurable d N sig b.2) (rootRightSymbol_measurable e N sig b.2)
    (by norm_num : (0:ℝ) ≤ 1) hC hC (sourceConeCircle_norm_le _)
    (rootLeftSymbol_norm d e hd N j sig hb) (rootRightSymbol_norm d e he N j sig hb) r
  rw [Measure.restrict_eq_self_of_ae_mem hcarry₁,Measure.restrict_eq_self_of_ae_mem hcarry₂] at hh
  simpa only [one_mul,inv_one,one_smul,div_one,inv_pow,rootDistanceEndpointKernel,sourceParentDistanceF] using hh
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
theorem rootNormalizedF_finite_separation (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (d e : RootEndpointData) [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (N : ℕ) (sig : ℝ) (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (U V : DyadicSquare)
    (hcarry₁ : ∀ᵐ x ∂d.ρ, x ∈ U.carrier) (hcarry₂ : ∀ᵐ y ∂e.ρ, y ∈ V.carrier)
    (hsep : ∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ dist x y ∧ dist x y ≤ L)
    (n : ℕ) (r : ℝ) :
    rootNormalizedF d e N sig n U V r =
      (((r^(1/2:ℝ)):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1),
        ((((r/(2:ℝ)^(N:ℝ))⁻¹)^j:ℝ):ℂ) *
          ((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun b =>
            rootAbsorbedCoefficient d e N sig j b *
              ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ *
                sourceParentDistanceF U V d.ρ e.ρ 1 1
                  (spatialPhasedSymbol 1 ξ (rootLeftSymbol d N sig b.2))
                  (spatialPhasedSymbol 1 ξ (rootRightSymbol e N sig b.2)) r)).sum := by
  let I := fun j => inverseLeibnizTerms j (rootMaskIndices d e)
  let R := fun j => ((((r/(2:ℝ)^(N:ℝ))⁻¹)^j:ℝ):ℂ)
  let A := (((r^(1/2:ℝ)):ℝ):ℂ)
  let K := fun j (b : ℂ × (RootMaskIndex → ℕ)) => rootDistanceEndpointKernel d e N sig U V j b.2 r
  let c := fun j b => rootAbsorbedCoefficient d e N sig j b
  have hdist : ∀ᵐ z ∂d.ρ.prod e.ρ, δ ≤ dist z.1 z.2 := by
    filter_upwards [root_pair_ae_patches d e U V hcarry₁ hcarry₂] with z hz
    exact (hsep z.1 hz.1 z.2 hz.2).1
  have hi (j : ℕ) (b : ℂ × (RootMaskIndex → ℕ)) (hb : b ∈ I j) :
      Integrable (fun z => c j b * K j b z) (d.ρ.prod e.ρ) :=
    (rootDistanceEndpointKernel_integrable d e N sig hd he U V hδ hdist j hb r).const_mul (c j b)
  have hiJ (j : ℕ) : Integrable (fun z => R j * ((I j).map (fun b => c j b * K j b z)).sum) (d.ρ.prod e.ρ) :=
    (integrable_list_sum (d.ρ.prod e.ρ) (I j) (fun b z => c j b * K j b z) (hi j)).const_mul (R j)
  have heJ (j : ℕ) :
      (∫ z, R j * ((I j).map (fun b => c j b * K j b z)).sum ∂d.ρ.prod e.ρ) =
        R j * ((I j).map (fun b => c j b * ∫ z, K j b z ∂d.ρ.prod e.ρ)).sum := by
    rw [integral_const_mul,integral_list_sum (d.ρ.prod e.ρ) (I j) _ (hi j)]
    simp_rw [integral_const_mul]
  have hk (z : Plane × Plane) : rootNormalizedKernel d e N sig n r
      (sourceConeCircle (sourceParentAxis U V)) z =
      A * ∑ j ∈ Finset.range (n+1), R j * ((I j).map (fun b => c j b * K j b z)).sum := by
    simp only [rootNormalizedKernel,neg_zero,Real.rpow_zero,mul_one,div_one,
      A,R,I,c,K,rootDistanceEndpointKernel]
  unfold rootNormalizedF
  simp_rw [hk]
  rw [integral_const_mul,integral_finsetSum (Finset.range (n+1)) (fun j _ => hiJ j)]
  simp_rw [heJ]
  congr 1
  apply Finset.sum_congr rfl
  intro j _hj
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  rw [show (∫ z, K j b z ∂d.ρ.prod e.ρ) = _ from
    rootDistanceEndpointKernel_form δ L hδ hL d e N sig hd he U V hcarry₁ hcarry₂ hsep j hb r]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem uniform_minimal_inverseLeibniz_subpower {eps : ℝ} (heps : 0 < eps) (j : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (A : ℕ → ℝ) (q a t : ℕ), 0 < q →
    ((inverseLeibnizTerms j (pairMaskIndices (policyDescriptorList A N q a t))).map
      (fun b => ‖b.1‖)).sum * (2:ℝ)^j ≤ ((2:ℝ)^N)^eps := by
  let C := (inverseStationaryExpr j).cost * (2:ℝ)^(2*j) * (2:ℝ)^j
  obtain ⟨N₁,h₁⟩ := fixed_constant_absorbed (half_pos heps) C
  obtain ⟨N₂,h₂⟩ := fixed_polynomial_subpower (6*j) (half_pos heps)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN A q a t hq
  have hpoly : (((N:ℝ)+1)^3)^(2*j) = ((N:ℝ)+1)^(6*j) := by
    rw [← pow_mul]
    congr 1
    omega
  have hbound := mul_le_mul_of_nonneg_right (minimal_inverseLeibniz_cost A (N := N) (a := a) (t := t) hq j)
    (by positivity : 0 ≤ (2:ℝ)^j)
  apply hbound.trans
  calc
    _ = C*((N:ℝ)+1)^(6*j) := by rw [mul_pow,hpoly]; dsimp [C]; ring
    _ ≤ C*(4*(N:ℝ)+1)^(6*j) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by have := Nat.cast_nonneg (α := ℝ) N; linarith) _)
      (by dsimp [C]; exact mul_nonneg (mul_nonneg (inverseStationaryExpr j).cost_nonneg (by positivity)) (by positivity))
    _ ≤ ((2:ℝ)^N)^(eps/2)*((2:ℝ)^N)^(eps/2) :=
      mul_le_mul (h₁ N ((le_max_left _ _).trans hN)) (h₂ N ((le_max_right _ _).trans hN))
        (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem uniform_root_inverseLeibniz_subpower {eps : ℝ} (heps : 0 < eps) (j : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d e : RootEndpointData,
      d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    ((inverseLeibnizTerms j (rootMaskIndices d e)).map
      (fun b => ‖b.1‖)).sum * (2:ℝ)^j ≤ ((2:ℝ)^N)^eps := by
  let C := (inverseStationaryExpr j).cost * (4:ℝ)^(2*j) * (2:ℝ)^j
  obtain ⟨N₁,h₁⟩ := fixed_constant_absorbed (half_pos heps) C
  obtain ⟨N₂,h₂⟩ := fixed_polynomial_subpower (6*j) (half_pos heps)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN d e hd he
  have hpoly : (((N:ℝ)+1)^3)^(2*j) = ((N:ℝ)+1)^(6*j) := by
    rw [← pow_mul]
    congr 1
    omega
  have hbound := mul_le_mul_of_nonneg_right (root_inverseLeibniz_cost d e N j hd he)
    (by positivity : 0 ≤ (2:ℝ)^j)
  apply hbound.trans
  calc
    _ = C*((N:ℝ)+1)^(6*j) := by rw [mul_pow,hpoly]; dsimp [C]; ring
    _ ≤ C*(4*(N:ℝ)+1)^(6*j) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by have := Nat.cast_nonneg (α := ℝ) N; linarith) _)
      (by dsimp [C]; exact mul_nonneg (mul_nonneg (inverseStationaryExpr j).cost_nonneg (by positivity)) (by positivity))
    _ ≤ ((2:ℝ)^N)^(eps/2)*((2:ℝ)^N)^(eps/2) :=
      mul_le_mul (h₁ N ((le_max_left _ _).trans hN)) (h₂ N ((le_max_right _ _).trans hN))
        (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem rootAbsorbedCoefficient_norm (d e : RootEndpointData) (N j : ℕ) {sig : ℝ}
    (hsig : 0 ≤ sig)
    (hL₁ : ∀ b ∈ d.S, descriptorLength b ≤ N/2)
    (hL₂ : ∀ b ∈ e.S, descriptorLength b ≤ N/2)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (rootMaskIndices d e)) :
    ‖rootAbsorbedCoefficient d e N sig j b‖ ≤ ‖b.1‖ := by
  have hh := root_assignment_scale_absorbed d e N j hsig hL₁ hL₂ hb
  rw [rootAbsorbedCoefficient,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh.1]
  exact (mul_le_mul_of_nonneg_left hh.2 (norm_nonneg _)).trans_eq (mul_one _)
theorem uniform_root_spatialLeibniz_subpower (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    {eps : ℝ} (heps : 0 < eps) (j : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d e : RootEndpointData,
    d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    rootSpatialLeibnizCost δ L hδ hL d e j ≤ ((2:ℝ)^N)^eps := by
  obtain ⟨N₁,h₁⟩ := fixed_constant_absorbed (half_pos heps) (spatialFourierCost δ L hδ hL j)
  obtain ⟨N₂,h₂⟩ := uniform_root_inverseLeibniz_subpower (half_pos heps) j
  refine ⟨max N₁ N₂,?_⟩
  intro N hN d e hd he
  unfold rootSpatialLeibnizCost
  calc
    _ ≤ spatialFourierCost δ L hδ hL j * ((2:ℝ)^N)^(eps/2) :=
      mul_le_mul_of_nonneg_left (h₂ N ((le_max_right _ _).trans hN) d e hd he)
        (spatialFourierCost_nonneg δ L hδ hL j)
    _ ≤ ((2:ℝ)^N)^(eps/2)*((2:ℝ)^N)^(eps/2) :=
      mul_le_mul_of_nonneg_right (h₁ N ((le_max_left _ _).trans hN)) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
theorem uniform_root_spatialLeibniz_sum_subpower (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    {eps : ℝ} (heps : 0 < eps) (n : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d e : RootEndpointData,
    d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    (∑ j ∈ Finset.range (n+1), rootSpatialLeibnizCost δ L hδ hL d e j) ≤ ((2:ℝ)^N)^eps := by
  classical
  choose K hK using (fun j => uniform_root_spatialLeibniz_subpower δ L hδ hL (half_pos heps) j)
  obtain ⟨N₁,h₁⟩ := fixed_constant_absorbed (half_pos heps) ((n:ℝ)+1)
  refine ⟨max N₁ ((Finset.range (n+1)).sup K),?_⟩
  intro N hN d e hd he
  have hb : ∀ j ∈ Finset.range (n+1), rootSpatialLeibnizCost δ L hδ hL d e j ≤ ((2:ℝ)^N)^(eps/2) := by
    intro j hj
    exact hK j N ((Finset.le_sup hj).trans ((le_max_right _ _).trans hN)) d e hd he
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), ((2:ℝ)^N)^(eps/2) := Finset.sum_le_sum hb
    _ = ((n:ℝ)+1)*((2:ℝ)^N)^(eps/2) := by simp
    _ ≤ ((2:ℝ)^N)^(eps/2)*((2:ℝ)^N)^(eps/2) :=
      mul_le_mul_of_nonneg_right (h₁ N ((le_max_left _ _).trans hN)) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace RootShellData
theorem endpointLeft_measurable (d : RootShellData) (k : RootMaskIndex → ℕ) :
    Measurable (fun z : Plane × UnitCircle => d.endpointLeft k z.1 z.2) :=
  rootLeftSymbol_measurable d.left d.N d.sig k
theorem endpointRight_measurable (d : RootShellData) (k : RootMaskIndex → ℕ) :
    Measurable (fun z : Plane × UnitCircle => d.endpointRight k z.1 z.2) :=
  rootRightSymbol_measurable d.right d.N d.sig k
theorem endpointLeft_norm (d : RootShellData) (hd : 0 < d.left.Q.side) (j : ℕ)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j d.indices) (x : Plane) (dir : UnitCircle) :
    ‖d.endpointLeft b.2 x dir‖ ≤ symbolDerivativeConstant (2*j)^(2*j) :=
  rootLeftSymbol_norm d.left d.right hd d.N j d.sig hb x dir
theorem endpointRight_norm (d : RootShellData) (he : 0 < d.right.Q.side) (j : ℕ)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j d.indices) (x : Plane) (dir : UnitCircle) :
    ‖d.endpointRight b.2 x dir‖ ≤ symbolDerivativeConstant (2*j)^(2*j) :=
  rootRightSymbol_norm d.left d.right he d.N j d.sig hb x dir
theorem coefficient_norm (d : RootShellData) (hsig : 0 ≤ d.sig)
    (hL₁ : ∀ b ∈ d.left.S, descriptorLength b ≤ d.N/2)
    (hL₂ : ∀ b ∈ d.right.S, descriptorLength b ≤ d.N/2) (j : ℕ)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j d.indices) :
    ‖d.coefficient j b‖ ≤ ‖b.1‖ := rootAbsorbedCoefficient_norm d.left d.right d.N j hsig hL₁ hL₂ hb
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Filter
 theorem integrable_coeff_norm_power {α : Type} [MeasurableSpace α] (μ : Measure α)
    (c F : α → ℂ) (hic : Integrable c μ) (hF : Measurable F)
    {C : ℝ} (_ : 0 ≤ C) (hb : ∀ x, ‖F x‖ ≤ C) (n : ℕ) :
    Integrable (fun x => ‖c x‖ * ‖F x‖^n) μ := by
  apply (hic.norm.mul_const (C^n)).mono'
    (hic.aestronglyMeasurable.norm.mul (hF.aestronglyMeasurable.norm.pow n))
  filter_upwards with x
  change ‖‖c x‖ * ‖F x‖^n‖ ≤ ‖c x‖ * C^n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb x) n) (norm_nonneg _)
 theorem continuous_coefficient_shell_square (μ : Measure ℝ) [IsFiniteMeasure μ]
    (c : Plane → ℂ) (hc : Measurable c) (hic : Integrable c)
    (F : Plane × ℝ → ℂ) (hF : Measurable F)
    {C B : ℝ} (hC : 0 ≤ C) (hb : ∀ p, ‖F p‖ ≤ C)
    (hB : ∀ ξ, (∫ r, ‖F (ξ,r)‖^2 ∂μ) ≤ B) :
    (∫ r, ‖∫ ξ, c ξ * F (ξ,r)‖^2 ∂μ) ≤ (∫ ξ, ‖c ξ‖)^2 * B := by
  let W := ∫ ξ, ‖c ξ‖
  have hW : 0 ≤ W := integral_nonneg (fun _ => norm_nonneg _)
  have hiJoint : Integrable (fun p : Plane × ℝ => ‖c p.1‖ * ‖F p‖^2)
      (volume.prod μ) := by
    apply ((hic.norm.comp_fst μ).mul_const (C^2)).mono'
      ((hic.aestronglyMeasurable.norm.comp_fst).mul (hF.aestronglyMeasurable.norm.pow 2))
    filter_upwards with p
    change ‖‖c p.1‖ * ‖F p‖^2‖ ≤ ‖c p.1‖ * C^2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb p) 2) (norm_nonneg _)
  have hPoint (r : ℝ) : ‖∫ ξ, c ξ * F (ξ,r)‖^2 ≤
      W * (∫ ξ, ‖c ξ‖ * ‖F (ξ,r)‖^2) := by
    have hmF : Measurable (fun ξ => F (ξ,r)) := hF.comp (measurable_id.prodMk measurable_const)
    have hi₁ := integrable_coeff_norm_power volume c (fun ξ => F (ξ,r)) hic hmF hC (fun ξ => hb (ξ,r)) 1
    have hi₂ := integrable_coeff_norm_power volume c (fun ξ => F (ξ,r)) hic hmF hC (fun ξ => hb (ξ,r)) 2
    exact norm_integral_coeff_square volume c (fun ξ => F (ξ,r)) hic
      (by simpa only [pow_one] using hi₁) hi₂
  have hm : Measurable (fun r => ∫ ξ, c ξ * F (ξ,r)) :=
    ((hc.comp measurable_fst).mul hF).stronglyMeasurable.integral_prod_left'.measurable
  have hiBound : Integrable (fun r => W * (∫ ξ, ‖c ξ‖ * ‖F (ξ,r)‖^2)) μ :=
    hiJoint.integral_prod_right.const_mul W
  have hiMix : Integrable (fun r => ‖∫ ξ, c ξ * F (ξ,r)‖^2) μ :=
    hiBound.mono' (hm.norm.pow_const 2).aestronglyMeasurable (by
      filter_upwards with r
      change ‖‖∫ ξ, c ξ * F (ξ,r)‖^2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖∫ ξ, c ξ * F (ξ,r)‖))]
      exact hPoint r)
  calc
    _ ≤ ∫ r, W * (∫ ξ, ‖c ξ‖ * ‖F (ξ,r)‖^2) ∂μ :=
      integral_mono hiMix hiBound hPoint
    _ = W * (∫ ξ, ‖c ξ‖ * (∫ r, ‖F (ξ,r)‖^2 ∂μ)) := by
      rw [integral_const_mul, ← integral_integral_swap
        (f := fun ξ r => ‖c ξ‖ * ‖F (ξ,r)‖^2) hiJoint]
      simp_rw [integral_const_mul]
    _ ≤ W * (∫ ξ, ‖c ξ‖ * B) := by
      apply mul_le_mul_of_nonneg_left _ hW
      apply integral_mono
      · simpa only [integral_const_mul] using hiJoint.integral_prod_left
      · exact hic.norm.mul_const B
      · intro ξ
        exact mul_le_mul_of_nonneg_left (hB ξ) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const]; dsimp [W]; ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Filter
theorem finite_weighted_shell_square {ι : Type} (s : Finset ι)
    (μ : Measure ℝ) (F : ι → ℝ → ℂ) (w : ι → ℝ) {B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hi : ∀ i ∈ s, Integrable (fun r => ‖F i r‖^2) μ)
    (hm : ∀ i ∈ s, AEStronglyMeasurable (F i) μ)
    (hB : ∀ i ∈ s, (∫ r, ‖F i r‖^2 ∂μ) ≤ (w i)^2*B) :
    (∫ r, ‖∑ i ∈ s, F i r‖^2 ∂μ) ≤ (∑ i ∈ s, w i)^2*B := by
  classical
  have hz (i : ι) (his : i ∈ s) (hwi : w i = 0) :
      ∀ᵐ r ∂μ, F i r = 0 := by
    have he : (∫ r, ‖F i r‖^2 ∂μ) = 0 :=
      le_antisymm (by simpa [hwi] using hB i his)
        (integral_nonneg (fun _ => sq_nonneg _))
    have hh := (integral_eq_zero_iff_of_nonneg (fun r => sq_nonneg (‖F i r‖)) (hi i his)).mp he
    filter_upwards [hh] with r hr
    simpa using hr
  have hae : ∀ᵐ r ∂μ, ∀ i ∈ s, w i = 0 → F i r = 0 := by
    exact (eventually_all_finset s).mpr (fun i his =>
      (ae_all_iff).mpr (fun hwi => hz i his hwi))
  let G : ℝ → ℝ := fun r => ∑ i ∈ s, ‖F i r‖^2 / w i
  let W : ℝ := ∑ i ∈ s, w i
  have hW : 0 ≤ W := Finset.sum_nonneg hw
  have hgi : Integrable G μ := integrable_finsetSum s
    (fun i his => (hi i his).div_const (w i))
  have hpoint : ∀ᵐ r ∂μ, ‖∑ i ∈ s, F i r‖^2 ≤ W*G r := by
    filter_upwards [hae] with r hr
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s _) 2).trans
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
      (fun i his => div_nonneg (sq_nonneg _) (hw i his))
    intro i his
    by_cases hwi : w i = 0
    · simp [hwi,hr i his hwi]
    · rw [mul_div_cancel₀ _ hwi]
  have hsi : Integrable (fun r => ‖∑ i ∈ s, F i r‖^2) μ := by
    have hsm : AEStronglyMeasurable (fun r => ∑ i ∈ s, F i r) μ := by
      convert Finset.aestronglyMeasurable_sum s hm using 1
      ext r
      simp
    apply (hgi.const_mul W).mono' (hsm.norm.pow 2)
    filter_upwards [hpoint] with r hr
    change ‖‖∑ i ∈ s, F i r‖^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hr
  have hBi (i : ι) (his : i ∈ s) :
      (∫ r, ‖F i r‖^2 ∂μ) / w i ≤ w i*B := by
    by_cases hwi : w i = 0
    · simp [hwi]
    · apply (div_le_iff₀ (lt_of_le_of_ne (hw i his) (Ne.symm hwi))).mpr
      nlinarith [hB i his]
  calc
    _ ≤ ∫ r, W*G r ∂μ := integral_mono_ae hsi (hgi.const_mul W) hpoint
    _ = W * ∑ i ∈ s, (∫ r, ‖F i r‖^2 ∂μ) / w i := by
      rw [integral_const_mul,integral_finsetSum s (fun i his => (hi i his).div_const (w i))]
      simp only [integral_div]
    _ ≤ W * ∑ i ∈ s, w i*B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hBi) hW
    _ = _ := by rw [← Finset.sum_mul]; dsimp [W]; ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
theorem list_weighted_shell_square {ι : Type} (L : List ι)
    (μ : Measure ℝ) (F : ι → ℝ → ℂ) (w : ι → ℝ) {B : ℝ}
    (hw : ∀ i ∈ L, 0 ≤ w i)
    (hi : ∀ i ∈ L, Integrable (fun r => ‖F i r‖^2) μ)
    (hm : ∀ i ∈ L, AEStronglyMeasurable (F i) μ)
    (hB : ∀ i ∈ L, (∫ r, ‖F i r‖^2 ∂μ) ≤ (w i)^2*B) :
    (∫ r, ‖(L.map (fun i => F i r)).sum‖^2 ∂μ) ≤ (L.map w).sum^2*B := by
  have hh := finite_weighted_shell_square (Finset.univ : Finset (Fin L.length)) μ
    (fun i => F L[i]) (fun i => w L[i])
    (fun i _ => hw _ (List.getElem_mem i.isLt))
    (fun i _ => hi _ (List.getElem_mem i.isLt))
    (fun i _ => hm _ (List.getElem_mem i.isLt))
    (fun i _ => hB _ (List.getElem_mem i.isLt))
  have he (f : ι → ℂ) : (∑ i : Fin L.length, f L[i]) = (L.map f).sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map L f
  have hw' : (∑ i : Fin L.length, w L[i]) = (L.map w).sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map L w
  simp_rw [show ∀ r, (∑ i : Fin L.length, F L[i] r) =
    (L.map (fun i => F i r)).sum from fun r => he (fun i => F i r),hw'] at hh
  exact hh
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Filter
theorem shell_multiplier_square (μ : Measure ℝ) (u F : ℝ → ℂ)
    (hu : Measurable u) (hF : Measurable F)
    (hi : Integrable (fun r => ‖F r‖^2) μ) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ᵐ r ∂μ, ‖u r‖ ≤ A) :
    Integrable (fun r => ‖u r*F r‖^2) μ ∧
      (∫ r, ‖u r*F r‖^2 ∂μ) ≤ A^2*(∫ r, ‖F r‖^2 ∂μ) := by
  have hp : ∀ᵐ r ∂μ, ‖u r*F r‖^2 ≤ A^2*‖F r‖^2 := by
    filter_upwards [hb] with r hr
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hA).mpr hr) (sq_nonneg _)
  have hi' : Integrable (fun r => ‖u r*F r‖^2) μ := by
    apply (hi.const_mul (A^2)).mono' ((hu.mul hF).norm.pow_const 2).aestronglyMeasurable
    filter_upwards [hp] with r hr
    change ‖‖u r*F r‖^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hr
  exact ⟨hi', (integral_mono_ae hi' (hi.const_mul (A^2)) hp).trans_eq (integral_const_mul _ _)⟩
theorem continuous_shell_mixture_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (c : Plane → ℂ) (hc : Measurable c) (hic : Integrable c)
    (F : Plane × ℝ → ℂ) (hF : Measurable F)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, ‖F p‖ ≤ C) :
    Measurable (fun r => ∫ ξ, c ξ*F (ξ,r)) ∧
    (∀ r, ‖∫ ξ, c ξ*F (ξ,r)‖ ≤ (∫ ξ, ‖c ξ‖)*C) ∧
    Integrable (fun r => ‖∫ ξ, c ξ*F (ξ,r)‖^2) μ := by
  have hm : Measurable (fun r => ∫ ξ, c ξ*F (ξ,r)) :=
    ((hc.comp measurable_fst).mul hF).stronglyMeasurable.integral_prod_left'.measurable
  have hn (r : ℝ) : ‖∫ ξ, c ξ*F (ξ,r)‖ ≤ (∫ ξ, ‖c ξ‖)*C := by
    apply (norm_integral_le_integral_norm _).trans
    simp only [norm_mul]
    have hi := integrable_coeff_norm_power volume c (fun ξ => F (ξ,r)) hic
      (hF.comp (measurable_id.prodMk measurable_const)) hC (fun ξ => hb (ξ,r)) 1
    apply (integral_mono (by simpa using hi) (hic.norm.mul_const C)
      (fun ξ => mul_le_mul_of_nonneg_left (hb (ξ,r)) (norm_nonneg _))).trans_eq
    exact integral_mul_const _ _
  refine ⟨hm,hn,?_⟩
  apply Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable
    (((∫ ξ, ‖c ξ‖)*C)^2)
  filter_upwards with r
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hn r) 2
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
 theorem spatialPhasedDistanceF_formula (s : ℝ) (ξ : Plane)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (X Y : Set Plane) (M₁ M₂ : ℝ) (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {P B₁ B₂ : ℝ} (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hp : ∀ ω, ‖ψ ω‖ ≤ P) (hb₁ : ∀ x ω, ‖b₁ x ω‖ ≤ B₁)
    (hb₂ : ∀ y ω, ‖b₂ y ω‖ ≤ B₂) (r : ℝ) :
    sourceDistanceF ψ
      (fun z => sourceAngularTransform ρ X M₁ (spatialPhasedSymbol s ξ b₁) z.1 z.2)
      (fun z => sourceAngularTransform ν Y M₂ (spatialPhasedSymbol s ξ b₂) z.1 z.2) r =
      (M₁*M₂)⁻¹ • (∫ z, spatialPairPhase s ξ z * sourceDistanceKernel ψ b₁ b₂ r z.1 z.2
        ∂((ρ.restrict X).prod (ν.restrict Y))) := by
  have hm₁ := spatialPhasedSymbol_measurable s ξ b₁ h₁
  have hm₂ := spatialPhasedSymbol_measurable s ξ b₂ h₂
  have hb₁' : ∀ x ω, ‖spatialPhasedSymbol s ξ b₁ x ω‖ ≤ B₁ := by
    intro x ω; rw [spatialPhasedSymbol_norm]; exact hb₁ x ω
  have hb₂' : ∀ x ω, ‖spatialPhasedSymbol s ξ b₂ x ω‖ ≤ B₂ := by
    intro x ω; rw [spatialPhasedSymbol_norm]; exact hb₂ x ω
  rw [sourceDistanceF_endpoint_integral ρ ν X Y M₁ M₂ ψ _ _ hψ hm₁ hm₂
    hP hB₁ hB₂ hp hb₁' hb₂']
  have hm : Measurable (fun z : Plane × Plane => sourceDistanceKernel ψ
      (spatialPhasedSymbol s ξ b₁) (spatialPhasedSymbol s ξ b₂) r z.1 z.2) :=
    (measurable_sourceDistanceKernel ψ _ _ hψ hm₁ hm₂).comp (f := fun z : Plane × Plane => (r,z))
      (show Measurable (fun z : Plane × Plane => (r,z)) from measurable_const.prodMk measurable_id)
  have hi : Integrable (fun z : Plane × Plane => sourceDistanceKernel ψ
      (spatialPhasedSymbol s ξ b₁) (spatialPhasedSymbol s ξ b₂) r z.1 z.2)
      ((ρ.restrict X).prod (ν.restrict Y)) :=
    Integrable.of_bound hm.aestronglyMeasurable (P*B₁*B₂*sourceArcLength.real univ)
      (Eventually.of_forall (fun z => sourceDistanceKernel_norm_le ψ _ _ hP hB₁ hB₂
        hp hb₁' hb₂' r z.1 z.2))
  rw [← integral_prod _ hi]
  simp_rw [sourceDistanceKernel_phased]
 theorem spatialPhasedDistanceF_joint_measurable (s : ℝ)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (X Y : Set Plane) (M₁ M₂ : ℝ) (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {P B₁ B₂ : ℝ} (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hp : ∀ ω, ‖ψ ω‖ ≤ P) (hb₁ : ∀ x ω, ‖b₁ x ω‖ ≤ B₁)
    (hb₂ : ∀ y ω, ‖b₂ y ω‖ ≤ B₂) :
    Measurable (fun p : Plane × ℝ => sourceDistanceF ψ
      (fun z => sourceAngularTransform ρ X M₁ (spatialPhasedSymbol s p.1 b₁) z.1 z.2)
      (fun z => sourceAngularTransform ν Y M₂ (spatialPhasedSymbol s p.1 b₂) z.1 z.2) p.2) := by
  simp_rw [spatialPhasedDistanceF_formula s _ ρ ν X Y M₁ M₂ ψ b₁ b₂ hψ h₁ h₂
    hP hB₁ hB₂ hp hb₁ hb₂]
  have hphase : Measurable (fun p : (Plane × ℝ) × (Plane × Plane) =>
      spatialPairPhase s p.1.1 p.2) :=
    (spatialPairPhase_continuous s).measurable.comp (f := fun p : (Plane × ℝ) × (Plane × Plane) => (p.1.1,p.2))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hkernel : Measurable (fun p : (Plane × ℝ) × (Plane × Plane) =>
      sourceDistanceKernel ψ b₁ b₂ p.1.2 p.2.1 p.2.2) :=
    (measurable_sourceDistanceKernel ψ b₁ b₂ hψ h₁ h₂).comp (f := fun p : (Plane × ℝ) × (Plane × Plane) => (p.1.2,p.2))
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hm : Measurable (fun p : Plane × ℝ =>
      ∫ z, spatialPairPhase s p.1 z * sourceDistanceKernel ψ b₁ b₂ p.2 z.1 z.2
        ∂((ρ.restrict X).prod (ν.restrict Y))) :=
    (hphase.mul hkernel).stronglyMeasurable.integral_prod_right'.measurable
  exact hm.const_smul ((M₁*M₂)⁻¹ : ℝ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace RootShellData
theorem inversePhasedBound_nonneg (d : RootShellData) (j : ℕ) :
    0 ≤ d.inversePhasedBound j := by
  have hC := zero_le_one.trans (symbolDerivativeConstant_one_le (2*j))
  unfold inversePhasedBound
  positivity
theorem inversePhasedForm_data (d : RootShellData) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (j : ℕ) {b : ℂ × (RootMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (d.indices)) :
    Measurable (fun p : Plane × ℝ => d.inversePhasedForm b.2 p.1 p.2) ∧
      ∀ p : Plane × ℝ, ‖d.inversePhasedForm b.2 p.1 p.2‖ ≤ d.inversePhasedBound j := by
  have hC : 0 ≤ symbolDerivativeConstant (2*j)^(2*j) :=
    pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  constructor
  · exact spatialPhasedDistanceF_joint_measurable 1 d.left.ρ d.right.ρ d.U.carrier d.V.carrier 1 1
      _ _ _ (measurable_sourceConeCircle _) (d.endpointLeft_measurable b.2)
      (d.endpointRight_measurable b.2) (by norm_num) hC hC
      (sourceConeCircle_norm_le _) (d.endpointLeft_norm hd j hb)
      (d.endpointRight_norm he j hb)
  · intro p
    apply sourceDistanceF_norm_le d.left.ρ d.right.ρ d.U.carrier d.V.carrier
      (show (0:ℝ) < 1 by norm_num)
      (show (0:ℝ) < 1 by norm_num)
      _ _ _ (by norm_num) hC hC (sourceConeCircle_norm_le _)
    · intro x hx ω
      rw [spatialPhasedSymbol_norm]
      exact d.endpointLeft_norm hd j hb x ω
    · intro y hy ω
      rw [spatialPhasedSymbol_norm]
      exact d.endpointRight_norm he j hb y ω
theorem inverseSpatialMixture_data (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (j : ℕ) {b : ℂ × (RootMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (d.indices))
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (d.inverseSpatialMixture δ L hδ hL j b.2) ∧
    (∀ r, ‖d.inverseSpatialMixture δ L hδ hL j b.2 r‖ ≤
      spatialFourierCost δ L hδ hL j*d.inversePhasedBound j) ∧
    Integrable (fun r => ‖d.inverseSpatialMixture δ L hδ hL j b.2 r‖^2) μ := by
  have hd := d.inversePhasedForm_data hd he j hb
  exact continuous_shell_mixture_bound μ _
    (spatialFourierCoeff δ L hδ hL j).continuous.measurable
    (spatialFourierCoeff_integrable _ _ _ _ _) _ hd.1 (d.inversePhasedBound_nonneg j) hd.2
theorem inverseSpatialMixture_shell (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (j : ℕ) {b : ℂ × (RootMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (d.indices))
    (μ : Measure ℝ) [IsFiniteMeasure μ] {B : ℝ}
    (hB : ∀ ξ, (∫ r, ‖d.inversePhasedForm b.2 ξ r‖^2 ∂μ) ≤ B) :
    (∫ r, ‖d.inverseSpatialMixture δ L hδ hL j b.2 r‖^2 ∂μ) ≤
      (spatialFourierCost δ L hδ hL j)^2*B := by
  have hd := d.inversePhasedForm_data hd he j hb
  exact continuous_coefficient_shell_square μ _
    (spatialFourierCoeff δ L hδ hL j).continuous.measurable
    (spatialFourierCoeff_integrable _ _ _ _ _) _ hd.1 (d.inversePhasedBound_nonneg j) hd.2 hB
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
theorem list_sum_measurable_bounded {ι : Type} (L : List ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ L, Measurable (F i) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r, ‖F i r‖ ≤ C) :
    Measurable (fun r => (L.map (fun i => F i r)).sum) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r, ‖(L.map (fun i => F i r)).sum‖ ≤ C := by
  induction L with
  | nil => exact ⟨by simp,
      0,le_rfl,by simp⟩
  | cons a L ih =>
    obtain ⟨ha,A,hA,hAb⟩ := hF a (by simp)
    obtain ⟨hl,D,hD,hDb⟩ := ih (fun i hi => hF i (by simp [hi]))
    refine ⟨?_,A+D,add_nonneg hA hD,?_⟩
    · exact ha.add hl
    intro r
    simpa using (norm_add_le (F a r) ((L.map (fun i => F i r)).sum)).trans
      (add_le_add (hAb r) (hDb r))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace RootShellData
theorem inverseOrderForm_data (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (j : ℕ) :
    Measurable (d.inverseOrderForm δ L hδ hL j) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r, ‖d.inverseOrderForm δ L hδ hL j r‖ ≤ C := by
  apply list_sum_measurable_bounded
  intro b hb
  have hmdata := d.inverseSpatialMixture_data δ L hδ hL hd he j hb (Measure.dirac (0:ℝ))
  refine ⟨hmdata.1.const_mul _,
    ‖d.coefficient j b‖*
      (spatialFourierCost δ L hδ hL j*d.inversePhasedBound j),?_,?_⟩
  · exact mul_nonneg (norm_nonneg _) (mul_nonneg (spatialFourierCost_nonneg ..) (d.inversePhasedBound_nonneg j))
  · intro r
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hmdata.2.1 r) (norm_nonneg _)
theorem inverseOrderForm_shell (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (hsig : 0 ≤ d.sig)
    (hL₁ : ∀ b ∈ d.left.S, descriptorLength b ≤ d.N/2)
    (hL₂ : ∀ b ∈ d.right.S, descriptorLength b ≤ d.N/2) (j : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] {B : ℝ} (_hB0 : 0 ≤ B)
    (hB : ∀ b ∈ inverseLeibnizTerms j (d.indices), ∀ ξ,
      (∫ r, ‖d.inversePhasedForm b.2 ξ r‖^2 ∂μ) ≤ B) :
    (∫ r, ‖d.inverseOrderForm δ L hδ hL j r‖^2 ∂μ) ≤
      (spatialFourierCost δ L hδ hL j *
        ((inverseLeibnizTerms j (d.indices)).map (fun b => ‖b.1‖)).sum)^2*B := by
  let C := spatialFourierCost δ L hδ hL j
  have hC : 0 ≤ C := spatialFourierCost_nonneg ..
  let I := inverseLeibnizTerms j (d.indices)
  let F := fun b : ℂ × (RootMaskIndex → ℕ) =>
    fun r => d.coefficient j b*d.inverseSpatialMixture δ L hδ hL j b.2 r
  have ht (b : ℂ × (RootMaskIndex → ℕ)) (hb : b ∈ I) :
      Measurable (F b) ∧ Integrable (fun r => ‖F b r‖^2) μ ∧
        (∫ r, ‖F b r‖^2 ∂μ) ≤ (‖b.1‖*C)^2*B := by
    have hmdata := d.inverseSpatialMixture_data δ L hδ hL hd he j hb μ
    have hcoeff := d.coefficient_norm hsig hL₁ hL₂ j hb
    have hm := shell_multiplier_square μ (fun _ => d.coefficient j b)
      (d.inverseSpatialMixture δ L hδ hL j b.2) measurable_const hmdata.1 hmdata.2.2 (norm_nonneg b.1)
      (Eventually.of_forall (fun _ => hcoeff))
    refine ⟨hmdata.1.const_mul _,hm.1,?_⟩
    apply hm.2.trans
    apply (mul_le_mul_of_nonneg_left (d.inverseSpatialMixture_shell δ L hδ hL hd he j hb μ (hB b hb))
      (sq_nonneg ‖b.1‖)).trans_eq
    dsimp [C]
    ring
  have hh := list_weighted_shell_square I μ F (fun b => ‖b.1‖*C)
    (fun b _ => mul_nonneg (norm_nonneg _) hC)
    (fun b hb => (ht b hb).2.1) (fun b hb => (ht b hb).1.aestronglyMeasurable)
    (fun b hb => (ht b hb).2.2)
  have he : (I.map (fun b => ‖b.1‖*C)).sum = C*(I.map (fun b => ‖b.1‖)).sum := by
    rw [List.sum_map_mul_right]
    ring
  rw [he] at hh
  exact hh
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem high_shell_radial_inverse {v r : ℝ} (hr : (2:ℝ)^(v-1) ≤ r) (j : ℕ) :
    ‖((((r/(2:ℝ)^v)⁻¹)^j:ℝ):ℂ)‖ ≤ (2:ℝ)^j := by
  have hp : 0 < r := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hr
  have he : (2:ℝ)^(v-1) = (2:ℝ)^v/2 := by rw [Real.rpow_sub (by norm_num)]; norm_num
  have hi : (r/(2:ℝ)^v)⁻¹ ≤ 2 := by
    rw [inv_div,div_le_iff₀ hp]
    rw [he] at hr
    linarith
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) hi j
theorem high_shell_radial_sqrt {a v r : ℝ}
    (hr : r ∈ Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))) :
    ‖(((r*(2:ℝ)^(-a))^(1/2:ℝ):ℝ):ℂ)‖ ≤ Real.sqrt (2*(2:ℝ)^(v-a)) := by
  have hp : 0 ≤ r := (Real.rpow_pos_of_pos (by norm_num) _).le.trans hr.1
  have he : (2:ℝ)^(v+1)*(2:ℝ)^(-a) = 2*(2:ℝ)^(v-a) := by
    rw [Real.rpow_add (by norm_num),Real.rpow_one]
    have hh : (2:ℝ)^v*(2:ℝ)^(-a) = (2:ℝ)^(v-a) := by
      rw [← Real.rpow_add (by norm_num)]; rfl
    calc
      _ = 2*((2:ℝ)^v*(2:ℝ)^(-a)) := by ring
      _ = _ := by rw [hh]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hr.2 (by positivity)).trans_eq he)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
theorem finite_sum_square_integrable {ι : Type} (s : Finset ι)
    (μ : Measure ℝ) (F : ι → ℝ → ℂ)
    (hm : ∀ i ∈ s, Measurable (F i))
    (hi : ∀ i ∈ s, Integrable (fun r => ‖F i r‖^2) μ) :
    Integrable (fun r => ‖∑ i ∈ s, F i r‖^2) μ := by
  have hsm : Measurable (fun r => ∑ i ∈ s, F i r) := by
    exact Finset.measurable_sum s hm
  have hb := (integrable_finsetSum s hi).const_mul (∑ _i ∈ s, (1:ℝ))
  apply hb.mono' (hsm.norm.pow_const 2).aestronglyMeasurable
  filter_upwards with r
  change ‖‖∑ i ∈ s, F i r‖^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s _) 2).trans
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := fun _ => (1:ℝ)) (g := fun i => ‖F i r‖^2) (r := fun i => ‖F i r‖)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace RootShellData
theorem mainF_shell (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (hsig : 0 ≤ d.sig)
    (hL₁ : ∀ b ∈ d.left.S, descriptorLength b ≤ d.N/2)
    (hL₂ : ∀ b ∈ d.right.S, descriptorLength b ≤ d.N/2)
    (hcarry₁ : ∀ᵐ x ∂d.left.ρ, x ∈ d.U.carrier) (hcarry₂ : ∀ᵐ y ∂d.right.ρ, y ∈ d.V.carrier)
    (hsep : ∀ x ∈ d.U.carrier, ∀ y ∈ d.V.carrier, δ ≤ dist x y ∧ dist x y ≤ L) (n : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ j ∈ Finset.range (n+1),
      ∀ b ∈ inverseLeibnizTerms j (d.indices), ∀ ξ,
      (∫ r in Icc ((2:ℝ)^((d.N:ℝ)-1)) ((2:ℝ)^((d.N:ℝ)+1)), ‖d.inversePhasedForm b.2 ξ r‖^2) ≤ B) :
    (∫ r in Icc ((2:ℝ)^((d.N:ℝ)-1)) ((2:ℝ)^((d.N:ℝ)+1)), ‖d.mainF n r‖^2) ≤
      2*(2:ℝ)^((d.N:ℝ)) *
        (∑ j ∈ Finset.range (n+1), d.cost δ L hδ hL j)^2*B := by
  let μ := volume.restrict (Icc ((2:ℝ)^((d.N:ℝ)-1)) ((2:ℝ)^((d.N:ℝ)+1)))
  let u := fun j (r : ℝ) => ((((r/(2:ℝ)^(d.N:ℝ))⁻¹)^j:ℝ):ℂ)
  let F := fun j r => u j r*d.inverseOrderForm δ L hδ hL j r
  let w := fun j => d.cost δ L hδ hL j
  have hu (j : ℕ) : Measurable (u j) := by dsimp [u]; fun_prop
  have huw (j : ℕ) : ∀ᵐ r ∂μ, ‖u j r‖ ≤ (2:ℝ)^j := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact high_shell_radial_inverse hr.1 j
  have hwn (j : ℕ) : 0 ≤ w j := by
    apply mul_nonneg (spatialFourierCost_nonneg ..)
    apply mul_nonneg _ (by positivity)
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    positivity
  have hm (j : ℕ) : Measurable (F j) := (hu j).mul (d.inverseOrderForm_data δ L hδ hL hd he j).1
  have hi (j : ℕ) : Integrable (fun r => ‖F j r‖^2) μ := by
    obtain ⟨hm,C,hC,hCb⟩ := d.inverseOrderForm_data δ L hδ hL hd he j
    exact (shell_multiplier_square μ (u j) _ (hu j) hm
      (integrable_norm_square_bounded μ _ hm hC (Eventually.of_forall hCb))
      (by positivity) (huw j)).1
  have hE (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      (∫ r, ‖F j r‖^2 ∂μ) ≤ (w j)^2*B := by
    obtain ⟨hm,C,hC,hCb⟩ := d.inverseOrderForm_data δ L hδ hL hd he j
    have hmul := (shell_multiplier_square μ (u j) _ (hu j) hm
      (integrable_norm_square_bounded μ _ hm hC (Eventually.of_forall hCb))
      (by positivity) (huw j)).2
    apply hmul.trans
    apply (mul_le_mul_of_nonneg_left
      (d.inverseOrderForm_shell δ L hδ hL hd he hsig hL₁ hL₂ j μ hB0 (hB j hj))
      (sq_nonneg ((2:ℝ)^j))).trans_eq
    dsimp [w,cost,rootSpatialLeibnizCost,indices]
    ring
  let G := fun r => ∑ j ∈ Finset.range (n+1), F j r
  have hGm : Measurable G := Finset.measurable_sum _ (fun j _ => hm j)
  have hGi : Integrable (fun r => ‖G r‖^2) μ :=
    finite_sum_square_integrable _ μ F (fun j _ => hm j) (fun j _ => hi j)
  have hGE := finite_weighted_shell_square (Finset.range (n+1)) μ F w
    (fun j _ => hwn j) (fun j _ => hi j) (fun j _ => (hm j).aestronglyMeasurable) hE
  let p := fun r : ℝ => (((r)^(1/2:ℝ):ℝ):ℂ)
  have hpm : Measurable p := by dsimp [p]; fun_prop
  have hp : ∀ᵐ r ∂μ, ‖p r‖ ≤ Real.sqrt (2*(2:ℝ)^((d.N:ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa only [sub_zero,neg_zero,Real.rpow_zero,mul_one] using (high_shell_radial_sqrt (a := 0) hr)
  have hE' := (shell_multiplier_square μ p G hpm hGm hGi (Real.sqrt_nonneg _) hp).2
  rw [Real.sq_sqrt (by positivity)] at hE'
  have he (r : ℝ) : d.mainF n r = p r*G r :=
    by
      simpa only [p,G,F,u,mainF,indices,coefficient,endpointLeft,endpointRight,inverseOrderForm,
        inverseSpatialMixture,inversePhasedForm] using
        rootNormalizedF_finite_separation δ L hδ hL d.left d.right d.N d.sig hd he d.U d.V
          hcarry₁ hcarry₂ hsep n r
  simp_rw [he]
  exact hE'.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hGE
      (show 0 ≤ 2*(2:ℝ)^((d.N:ℝ)) by positivity))
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceAngularShellMeasure_integral {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : ℝ) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hpos : ∀ t, 0 ≤ Ψ t) (hzero : ∀ t ≤ 0, Ψ t = 0) (f : ℝ → E) :
    (∫ r, f r ∂sourceAngularShellMeasure v Ψ) =
      ((2:ℝ)^v)⁻¹ • ∫ r : ℝ, Ψ (r/(2:ℝ)^v) • f r := by
  have hR : 0 < (2:ℝ)^v := by positivity
  rw [sourceAngularShellMeasure, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (hpos _) hR.le)]
  have he : (fun r => (Ψ (r/(2:ℝ)^v)/(2:ℝ)^v) • f r) =
      fun r => ((2:ℝ)^v)⁻¹ • (Ψ (r/(2:ℝ)^v) • f r) := by
    funext r
    rw [smul_smul]
    congr 1
    ring
  rw [he, integral_smul]
  congr 1
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : r ∈ Ioi (0:ℝ)
  · exact Set.indicator_of_mem hr _
  · have hz : Ψ (r/(2:ℝ)^v) = 0 := hzero _ (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr) hR.le)
    simp [hr,hz]
theorem sourceRadialSquareEnergy_complex (a v : ℝ) {Ψ : ℝ → ℝ}
    (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t) (hzero : ∀ t ≤ 0, Ψ t = 0)
    (F : ℝ → ℂ) :
    (sourceRadialSquareEnergy a v Ψ F : ℂ) =
      ((2:ℝ)^(2*(v-a))) • (((2:ℝ)^v)⁻¹ •
        ∫ r : ℝ, Ψ (r/(2:ℝ)^v) • ((‖F r‖^2 : ℝ) : ℂ)) := by
  rw [sourceRadialSquareEnergy, Complex.ofReal_mul, ← integral_complex_ofReal]
  rw [sourceAngularShellMeasure_integral v hΨ hpos hzero]
  rfl
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
private theorem quarterTurn_sub_f03 (u v : Plane) : quarterTurn (u-v) = quarterTurn u-quarterTurn v := by
  ext i
  fin_cases i <;> simp [quarterTurn]
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graph_directions_sum (φ z : ℝ) :
    sourceDirection (φ+Real.arctan z) + sourceDirection (φ-Real.arctan z) =
      (2/Real.sqrt (1+z^2)) • sourceDirection φ := by
  rw [sourceDirection_add_arctan, sourceDirection_sub_arctan, ← smul_add]
  have he (u v : Plane) : (u+v)+(u-v) = (2:ℝ) • u := by
    simp [two_smul, sub_eq_add_neg, add_assoc, add_left_comm]
  rw [he, smul_smul]
  congr 1
  ring
theorem graph_directions_sum_norm (φ z : ℝ) :
    ‖sourceDirection (φ+Real.arctan z) + sourceDirection (φ-Real.arctan z)‖ =
      2/Real.sqrt (1+z^2) := by
  rw [graph_directions_sum, norm_smul, Real.norm_eq_abs, norm_sourceDirection,
    mul_one, abs_of_nonneg (by positivity)]
theorem graph_parameter_bound (φ z : ℝ)
    (hc : 1/2 ≤ ‖sourceDirection (φ+Real.arctan z) + sourceDirection (φ-Real.arctan z)‖) :
    Real.sqrt (1+z^2) ≤ 4 ∧ |z| ≤ 4 := by
  rw [graph_directions_sum_norm] at hc
  have hs : 0 < Real.sqrt (1+z^2) := by positivity
  have hh := (le_div_iff₀ hs).mp hc
  have hb : Real.sqrt (1+z^2) ≤ 4 := by linarith
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1+z^2)
  exact ⟨hb, by nlinarith [sq_abs z, abs_nonneg z]⟩
theorem graph_plus_support_parameter (φ z : ℝ)
    (hc : (sourceUnitDirection (φ+Real.arctan z), sourceUnitDirection (φ-Real.arctan z)) ∈
      tsupport circleGraphSignPlus) :
    |z| ≤ 4 := by
  have hh := circleGraphSignPlus_tsupport hc
  change 1 ≤ ‖(sourceUnitDirection (φ+Real.arctan z) : Plane) +
    (sourceUnitDirection (φ-Real.arctan z) : Plane)‖ at hh
  apply (graph_parameter_bound φ z _).2
  change 1/2 ≤ ‖(sourceUnitDirection (φ+Real.arctan z) : Plane) +
    (sourceUnitDirection (φ-Real.arctan z) : Plane)‖
  linarith
theorem graph_minus_support_parameter (φ z : ℝ)
    (hc : (sourceUnitDirection (φ+Real.arctan z), sourceUnitDirection (φ-Real.arctan z+Real.pi)) ∈
      tsupport circleGraphSignMinus) : |z| ≤ 4 := by
  have hh := circleGraphSignMinus_tsupport hc
  change 1 ≤ ‖sourceDirection (φ+Real.arctan z) -
    sourceDirection (φ-Real.arctan z+Real.pi)‖ at hh
  rw [sourceDirection_add_pi, sub_neg_eq_add] at hh
  exact (graph_parameter_bound φ z (by linarith)).2
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graphTransportBox_compact : IsCompact graphTransportBox :=
  isCompact_Icc.prod (isCompact_closedBall 0 8)
theorem graphPlaneAngle_measurable : Measurable graphPlaneAngle := by
  change Measurable (fun η => Complex.arg (Complex.equivRealProd.symm (graphPlaneEquiv.symm η)))
  exact Complex.measurable_arg.comp
    (Complex.measurableEquivRealProd.symm.measurable.comp graphPlaneEquiv.symm.measurable)
theorem graphTransport_measurable {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Measurable (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (R axis : ℝ) :
    Measurable (graphTransport F Ψ R axis) := by
  have ha : Measurable (fun p : ℝ × Plane => graphPlaneAngle p.2) :=
    graphPlaneAngle_measurable.comp measurable_snd
  have hu : Measurable (fun p : ℝ × Plane =>
      sourceUnitDirection (graphPlaneAngle p.2+Real.arctan p.1)) := continuous_sourceUnitDirection.measurable.comp (ha.add (Real.continuous_arctan.measurable.comp measurable_fst))
  have hv : Measurable (fun p : ℝ × Plane =>
      sourceUnitDirection (graphPlaneAngle p.2-Real.arctan p.1+axis)) := continuous_sourceUnitDirection.measurable.comp ((ha.sub (Real.continuous_arctan.measurable.comp measurable_fst)).add measurable_const)
  unfold graphTransport
  simp only [Complex.real_smul]
  apply Measurable.mul
  · fun_prop
  · apply Measurable.mul
    · apply Complex.measurable_ofReal.comp
      exact hΨ.comp (show Measurable (fun p : ℝ × Plane =>
        ‖p.2‖*Real.sqrt (1+p.1^2)/2) from by fun_prop)
    · exact hF.comp (show Measurable (fun p : ℝ × Plane =>
        (R*(‖p.2‖*Real.sqrt (1+p.1^2)/2),
          (sourceUnitDirection (graphPlaneAngle p.2+Real.arctan p.1),
           sourceUnitDirection (graphPlaneAngle p.2-Real.arctan p.1+axis)))) from
        (by fun_prop))
theorem graphTransport_support {F : ℝ → UnitCircle → UnitCircle → ℂ}
    {Ψ : ℝ → ℝ} (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (R axis : ℝ)
    (hchart : ∀ r φ z, F r (sourceUnitDirection (φ+Real.arctan z))
      (sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4) :
    Function.support (graphTransport F Ψ R axis) ⊆ graphTransportBox := by
  intro p hp
  have hb : Ψ (‖p.2‖*Real.sqrt (1+p.1^2)/2) ≠ 0 := by
    intro hz; exact hp (by simp [graphTransport, hz])
  have hf : F (R*(‖p.2‖*Real.sqrt (1+p.1^2)/2))
      (sourceUnitDirection (graphPlaneAngle p.2+Real.arctan p.1))
      (sourceUnitDirection (graphPlaneAngle p.2-Real.arctan p.1+axis)) ≠ 0 := by
    intro hz; exact hp (by simp [graphTransport, hz])
  have hr := hsupp _ hb
  have hz := hchart _ _ _ hf
  have hs : 1 ≤ Real.sqrt (1+p.1^2) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg p.1))
  refine ⟨abs_le.mp hz, ?_⟩
  change dist p.2 0 ≤ 8
  rw [dist_zero_right]
  nlinarith [hr.2, mul_le_mul_of_nonneg_left hs (norm_nonneg p.2)]
theorem graphTransport_norm_le {F : ℝ → UnitCircle → UnitCircle → ℂ}
    {Ψ : ℝ → ℝ} (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hF : ∀ r u v, ‖F r u v‖ ≤ C) (hΨ : ∀ t, |Ψ t| ≤ B)
    (R axis : ℝ) (p : ℝ × Plane) : ‖graphTransport F Ψ R axis p‖ ≤ 2*(B*C) := by
  by_cases hz : Ψ (‖p.2‖*Real.sqrt (1+p.1^2)/2) = 0
  · simp [graphTransport, hz, mul_nonneg hB hC]
  have hr := (hsupp _ hz).1
  have hd : (0:ℝ) < ‖p.2‖*Real.sqrt (1+p.1^2) := by linarith
  have hi : (‖p.2‖*Real.sqrt (1+p.1^2))⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hd).mpr
    linarith
  simp only [graphTransport, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hd]
  exact mul_le_mul hi (mul_le_mul (hΨ _) (hF _ _ _) (norm_nonneg _) hB)
    (by positivity) (by norm_num)
theorem graphTransport_integrable {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Measurable (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hbound : ∀ r u v, ‖F r u v‖ ≤ C) (hbump : ∀ t, |Ψ t| ≤ B)
    (R axis : ℝ)
    (hchart : ∀ r φ z, F r (sourceUnitDirection (φ+Real.arctan z))
      (sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4) :
    Integrable (graphTransport F Ψ R axis) := by
  apply (integrableOn_iff_integrable_of_support_subset
    (graphTransport_support hsupp R axis hchart)).mp
  exact IntegrableOn.of_bound graphTransportBox_compact.measure_lt_top
    (graphTransport_measurable hF hΨ R axis).aestronglyMeasurable
    (2*(B*C)) (Filter.Eventually.of_forall (graphTransport_norm_le hsupp hC hB hbound hbump R axis))
theorem graphTransport_annulus_integral (F : ℝ → UnitCircle → UnitCircle → ℂ)
    {Ψ : ℝ → ℝ} (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (R axis z : ℝ) :
    (∫ η in graphGlobalAnnulus (1/4) 4 z, graphTransport F Ψ R axis (z,η)) =
      ∫ η, graphTransport F Ψ R axis (z,η) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro η hη
  have hz : Ψ (‖η‖*Real.sqrt (1+z^2)/2) = 0 := by
    by_contra hn
    exact hη (hsupp _ hn)
  simp [graphTransport, hz]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem graphFourKernel_weight_ne_zero (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (x : Fin 4 → Plane) (r : ℝ) (u v : UnitCircle)
    (h : graphFourKernel b W x r u v ≠ 0) : W (u,v) ≠ 0 := by
  intro hz
  exact h (by simp [graphFourKernel, graphFourAmplitude, hz])
theorem graphProductWeight_parameter (plus : Bool) (n j k : ℕ) (φ z : ℝ)
    (h : graphProductWeight plus n j k
      (sourceUnitDirection (φ+Real.arctan z),
        sourceUnitDirection (φ-Real.arctan z+(if plus then 0 else Real.pi))) ≠ 0) :
    |z| ≤ 4 := by
  cases plus
  · apply graph_minus_support_parameter φ z
    apply subset_closure
    intro hz
    exact h (by simp [graphProductWeight, hz])
  · apply graph_plus_support_parameter φ z
    apply subset_closure
    intro hz
    exact h (by simp [graphProductWeight, hz])
theorem graphFourKernel_transport_integrable
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i x, Continuous (b i x)) (hW : Continuous W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) (R axis : ℝ)
    (hchart : ∀ φ z, W (sourceUnitDirection (φ+Real.arctan z),
      sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4)
    (x : Fin 4 → Plane) :
    Integrable (graphTransport (graphFourKernel b W x) Ψ R axis) := by
  apply graphTransport_integrable (graphFourKernel_continuous b W x
    (fun i => hb i (x i)) hW).measurable hΨ.measurable hsupp
    (mul_nonneg (mul_nonneg (hB 0) (hB 1)) (mul_nonneg (hB 2) (hB 3))) hC
    (graphFourKernel_norm_le b W B hB hbound hw x) hc R axis
  intro r φ z hn
  exact hchart φ z (graphFourKernel_weight_ne_zero b W x r _ _ hn)
theorem graphFourKernel_chart_product
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i x, Continuous (b i x)) (hW : Continuous W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) {R : ℝ} (hR : 0 < R) (axis : ℝ)
    (hchart : ∀ φ z, W (sourceUnitDirection (φ+Real.arctan z),
      sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4)
    (x : Fin 4 → Plane) :
    R⁻¹ • (∫ r : ℝ, ∫ u, ∫ v, Ψ (r/R) • graphFourKernel b W x r u v
      ∂sourceArcLength ∂sourceArcLength) =
      ∫ p : ℝ × Plane, graphTransport (graphFourKernel b W x) Ψ R axis p := by
  have hi := graphFourKernel_transport_integrable b W hb hW B hB hbound hw hΨ
    hsupp hC hc R axis hchart x
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  calc
    _ = ∫ z : ℝ, ∫ η in graphGlobalAnnulus (1/4) 4 z,
        graphTransport (graphFourKernel b W x) Ψ R axis (z,η) :=
      graphFourKernel_chart b W x (fun i => hb i (x i)) hW hΨ hsupp hR axis
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun parameter =>
      graphTransport_annulus_integral _ hsupp R axis parameter)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem compact_finite_spatial_integrable {α β : Type}
    [MeasurableSpace α] [MeasurableSpace β] (ν : Measure α) (μ : Measure β)
    [IsFiniteMeasure μ] {K : Set α} (hK : MeasurableSet K) (hfinite : ν K < ∞)
    {f : α × β → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p, ‖f p‖ ≤ C) (hsupp : ∀ p, f p ≠ 0 → p.1 ∈ K) :
    Integrable f (ν.prod μ) := by
  have hi : Integrable (K.indicator (fun _ : α => C)) ν :=
    (integrableOn_const hfinite.ne).integrable_indicator hK
  apply (hi.comp_fst μ).mono hf.aestronglyMeasurable
  filter_upwards with p
  by_cases hp : p.1 ∈ K
  · simpa only [indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg hC] using hbound p
  · have hz : f p = 0 := by by_contra hn; exact hp (hsupp p hn)
    simp [indicator_of_notMem hp, hz]
theorem graphTransport_family_measurable {α : Type} [MeasurableSpace α]
    (F : α → ℝ → UnitCircle → UnitCircle → ℂ)
    (hF : Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × α =>
      F p.2 p.1.1 p.1.2.1 p.1.2.2)) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (R axis : ℝ) :
    Measurable (fun p : (ℝ × Plane) × α => graphTransport (F p.2) Ψ R axis p.1) := by
  have ha : Measurable (fun p : (ℝ × Plane) × α => graphPlaneAngle p.1.2) :=
    graphPlaneAngle_measurable.comp (measurable_snd.comp measurable_fst)
  have hg : Measurable (fun p : (ℝ × Plane) × α =>
      F p.2 (R*(‖p.1.2‖*Real.sqrt (1+p.1.1^2)/2))
        (sourceUnitDirection (graphPlaneAngle p.1.2+Real.arctan p.1.1))
        (sourceUnitDirection (graphPlaneAngle p.1.2-Real.arctan p.1.1+axis))) :=
    hF.comp (show Measurable (fun p : (ℝ × Plane) × α =>
      ((R*(‖p.1.2‖*Real.sqrt (1+p.1.1^2)/2),
        (sourceUnitDirection (graphPlaneAngle p.1.2+Real.arctan p.1.1),
         sourceUnitDirection (graphPlaneAngle p.1.2-Real.arctan p.1.1+axis))), p.2)) from by
      refine Measurable.prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)) measurable_snd
      · exact measurable_const.mul (((continuous_norm.measurable.comp (measurable_snd.comp measurable_fst)).mul (Real.continuous_sqrt.measurable.comp (measurable_const.add ((measurable_fst.comp measurable_fst).pow_const 2)))).div_const 2)
      · exact continuous_sourceUnitDirection.measurable.comp ((graphPlaneAngle_measurable.comp (measurable_snd.comp measurable_fst)).add (Real.continuous_arctan.measurable.comp (measurable_fst.comp measurable_fst)))
      · exact continuous_sourceUnitDirection.measurable.comp (((graphPlaneAngle_measurable.comp (measurable_snd.comp measurable_fst)).sub (Real.continuous_arctan.measurable.comp (measurable_fst.comp measurable_fst))).add measurable_const))
  unfold graphTransport
  simp only [Complex.real_smul]
  apply Measurable.mul
  · fun_prop
  · apply Measurable.mul
    · apply Complex.measurable_ofReal.comp
      exact hΨ.comp (show Measurable (fun p : (ℝ × Plane) × α =>
        ‖p.1.2‖*Real.sqrt (1+p.1.1^2)/2) from by fun_prop)
    · exact hg
theorem graphFourKernel_spatial_integrable
    (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ]
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2)) (hW : Measurable W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) (R axis : ℝ)
    (hchart : ∀ φ z, W (sourceUnitDirection (φ+Real.arctan z),
      sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4) :
    Integrable (fun p : (ℝ × Plane) × (Fin 4 → Plane) =>
      graphTransport (graphFourKernel b W p.2) Ψ R axis p.1) (volume.prod μ) := by
  have hB' := mul_nonneg (mul_nonneg (hB 0) (hB 1)) (mul_nonneg (hB 2) (hB 3))
  apply compact_finite_spatial_integrable volume μ graphTransportBox_compact.measurableSet
    graphTransportBox_compact.measure_lt_top
    (graphTransport_family_measurable _ (graphFourKernel_measurable b W hb hW) hΨ R axis)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hC hB'))
  · intro p
    exact graphTransport_norm_le hsupp hB' hC
      (graphFourKernel_norm_le b W B hB hbound hw p.2) hc R axis p.1
  · intro p hp
    exact graphTransport_support hsupp R axis
      (fun r φ z hn => hchart φ z (graphFourKernel_weight_ne_zero b W p.2 r _ _ hn)) hp
theorem graphFourKernel_spatial_chart
    (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ]
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2))
    (hbcont : ∀ i x, Continuous (b i x)) (hW : Continuous W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) {R : ℝ} (hR : 0 < R) (axis : ℝ)
    (hchart : ∀ φ z, W (sourceUnitDirection (φ+Real.arctan z),
      sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4) :
    R⁻¹ • (∫ x, ∫ r : ℝ, ∫ u, ∫ v, Ψ (r/R) • graphFourKernel b W x r u v
      ∂sourceArcLength ∂sourceArcLength ∂volume ∂μ) =
      ∫ p : ℝ × Plane, ∫ x, graphTransport (graphFourKernel b W x) Ψ R axis p ∂μ := by
  rw [← integral_smul]
  simp_rw [graphFourKernel_chart_product b W hbcont hW B hB hbound hw hΨ hsupp hC hc hR axis hchart]
  exact integral_integral_swap
    (graphFourKernel_spatial_integrable μ b W hb hW.measurable B hB hbound hw hΨ.measurable
      hsupp hC hc R axis hchart).swap
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem graphOriginalKernel_measurable
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2)) (hW : Measurable W)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (R : ℝ) :
    Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
      graphOriginalKernel b W Ψ R p.1 p.2) := by
  unfold graphOriginalKernel
  simp only [Complex.real_smul]
  apply Measurable.mul
  · fun_prop
  · exact graphFourKernel_measurable b W hb hW
theorem graphOriginalKernel_norm_le
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) (R : ℝ)
    (p : ℝ × (UnitCircle × UnitCircle)) (x : Fin 4 → Plane) :
    ‖graphOriginalKernel b W Ψ R p x‖ ≤ C*((B 0*B 1)*(B 2*B 3)) := by
  simp only [graphOriginalKernel, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hc _) (graphFourKernel_norm_le b W B hB hbound hw x _ _ _)
    (norm_nonneg _) hC
theorem graphOriginalKernel_integrable
    (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ]
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2)) (hW : Measurable W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) {R : ℝ} (hR : 0 < R) :
    Integrable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
      graphOriginalKernel b W Ψ R p.1 p.2)
      ((volume.prod (sourceArcLength.prod sourceArcLength)).prod μ) := by
  have hK : IsCompact (Icc (R/4) (4*R) ×ˢ (univ : Set (UnitCircle × UnitCircle))) :=
    isCompact_Icc.prod isCompact_univ
  apply compact_finite_spatial_integrable _ μ hK.measurableSet hK.measure_lt_top
    (graphOriginalKernel_measurable b W hb hW hΨ R)
    (mul_nonneg hC (mul_nonneg (mul_nonneg (hB 0) (hB 1)) (mul_nonneg (hB 2) (hB 3))))
  · intro p
    exact graphOriginalKernel_norm_le b W B hB hbound hw hC hc R p.1 p.2
  · intro p hp
    have hn : Ψ (p.1.1/R) ≠ 0 := by
      intro hz; exact hp (by simp [graphOriginalKernel, hz])
    have hh := hsupp _ hn
    refine ⟨⟨?_,?_⟩,mem_univ _⟩
    · have := (lt_div_iff₀ hR).mp hh.1; linarith
    · have := (div_lt_iff₀ hR).mp hh.2; linarith
theorem circle_pair_integral (F : UnitCircle × UnitCircle → ℂ)
    (hF : Measurable F) {C : ℝ} (hb : ∀ p, ‖F p‖ ≤ C) :
    (∫ p, F p ∂sourceArcLength.prod sourceArcLength) =
      ∫ u, ∫ v, F (u,v) ∂sourceArcLength ∂sourceArcLength :=
  integral_prod _ (Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hb))
theorem graphOriginalKernel_spatial_swap
    (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ]
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2)) (hW : Measurable W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) {R : ℝ} (hR : 0 < R) :
    (∫ r : ℝ, ∫ u, ∫ v, ∫ x, graphOriginalKernel b W Ψ R (r,(u,v)) x ∂μ
      ∂sourceArcLength ∂sourceArcLength) =
      ∫ x, ∫ r : ℝ, ∫ u, ∫ v, graphOriginalKernel b W Ψ R (r,(u,v)) x
        ∂sourceArcLength ∂sourceArcLength ∂volume ∂μ := by
  let G := graphOriginalKernel b W Ψ R
  have hg := graphOriginalKernel_measurable b W hb hW hΨ R
  have hd := graphOriginalKernel_norm_le b W B hB hbound hw hC hc R
  have hi := graphOriginalKernel_integrable μ b W hb hW B hB hbound hw hΨ hsupp hC hc hR
  have hslice (x : Fin 4 → Plane) : Integrable (fun p => G p x)
      (volume.prod (sourceArcLength.prod sourceArcLength)) := by
    have hh := graphOriginalKernel_integrable (Measure.dirac x) b W hb hW B hB hbound hw
      hΨ hsupp hC hc hR
    have he := hh.integral_prod_left
    simpa only [integral_dirac] using he
  have hcircle (r : ℝ) :
      (∫ p, ∫ x, G (r,p) x ∂μ ∂sourceArcLength.prod sourceArcLength) =
        ∫ u, ∫ v, ∫ x, G (r,(u,v)) x ∂μ ∂sourceArcLength ∂sourceArcLength := by
    have hm : Measurable (fun p : (UnitCircle × UnitCircle) × (Fin 4 → Plane) => G (r,p.1) p.2) :=
      hg.comp (show Measurable (fun p : (UnitCircle × UnitCircle) × (Fin 4 → Plane) =>
        ((r,p.1),p.2)) from by fun_prop)
    exact circle_pair_integral _ hm.stronglyMeasurable.integral_prod_right'.measurable
      (fun p => norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (hd (r,p))))
  calc
    _ = ∫ r : ℝ, ∫ p, ∫ x, G (r,p) x ∂μ ∂sourceArcLength.prod sourceArcLength := by
      simp_rw [hcircle]
      rfl
    _ = ∫ p, ∫ x, G p x ∂μ ∂volume.prod (sourceArcLength.prod sourceArcLength) :=
      (integral_prod _ hi.integral_prod_left).symm
    _ = ∫ x, ∫ p, G p x ∂volume.prod (sourceArcLength.prod sourceArcLength) ∂μ :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [integral_prod _ (hslice x)]
      apply integral_congr_ae
      filter_upwards with r
      exact circle_pair_integral _
        (hg.comp (show Measurable (fun p : UnitCircle × UnitCircle => ((r,p),x)) from by fun_prop))
        (fun p => hd (r,p) x)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem finite_complex_norm_square {ι : Type} (S : Finset ι) (f : ι → ℂ) :
    ((‖∑ i ∈ S, f i‖^2 : ℝ) : ℂ) = ∑ i ∈ S, ∑ j ∈ S, f i * conj (f j) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm
theorem angular_integral_cross (f g : UnitCircle → ℂ) (c : ℝ) :
    (∫ u, ∫ w, c • (f u * conj (g w)) ∂sourceArcLength ∂sourceArcLength) =
      c • ((∫ u, f u ∂sourceArcLength) * conj (∫ w, g w ∂sourceArcLength)) := by
  simp_rw [integral_smul, integral_const_mul, integral_conj, integral_mul_const]
theorem bounded_shell_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, |Ψ t| ≤ W)
    {R : ℝ} (hR : 0 < R) (f : ℝ → E) (hf : AEStronglyMeasurable f volume)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ r, ‖f r‖ ≤ C) :
    Integrable (fun r => Ψ (r/R) • f r) := by
  have hb : Integrable (Set.indicator (Icc (R/4) (4*R)) (fun _ : ℝ => W*C)) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  apply hb.mono ((hΨ.comp (measurable_id.div_const R)).aestronglyMeasurable.smul hf)
  filter_upwards with r
  by_cases hn : Ψ (r/R) = 0
  · simp [hn]
  · have hh := hs _ hn
    have hr : r ∈ Icc (R/4) (4*R) := by
      constructor
      · have := (lt_div_iff₀ hR).mp hh.1; linarith
      · have := (div_lt_iff₀ hR).mp hh.2; linarith
    change ‖Ψ (r/R) • f r‖ ≤ ‖Set.indicator (Icc (R/4) (4*R)) (fun _ : ℝ => W*C) r‖
    rw [Set.indicator_of_mem hr, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW hC),
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hw _) (hc r) (norm_nonneg _) hW
theorem finite_angular_square_radial {ι : Type} (S : Finset ι)
    (f : ι → ℝ × UnitCircle → ℂ) (hf : ∀ i ∈ S, Measurable (f i))
    (C : ι → ℝ) (hC : ∀ i ∈ S, 0 ≤ C i) (hb : ∀ i ∈ S, ∀ p, ‖f i p‖ ≤ C i)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, |Ψ t| ≤ W) {R : ℝ} (hR : 0 < R) :
    (∫ r : ℝ, Ψ (r/R) • ((‖∑ i ∈ S, ∫ u, f i (r,u) ∂sourceArcLength‖^2 : ℝ) : ℂ)) =
      ∑ i ∈ S, ∑ j ∈ S, ∫ r : ℝ, ∫ u, ∫ w,
        Ψ (r/R) • (f i (r,u) * conj (f j (r,w))) ∂sourceArcLength ∂sourceArcLength := by
  let F := fun i r => ∫ u, f i (r,u) ∂sourceArcLength
  have hFm : ∀ i ∈ S, Measurable (F i) := fun i hi =>
    (hf i hi).stronglyMeasurable.integral_prod_right'.measurable
  have hFb (i : ι) (hi : i ∈ S) (r : ℝ) : ‖F i r‖ ≤ sourceArcLength.real univ * C i :=
    (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun u => hb i hi (r,u)))).trans_eq (mul_comm _ _)
  have hcross (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      Integrable (fun r : ℝ => Ψ (r/R) • (F i r * conj (F j r))) := by
    apply bounded_shell_integrable hΨ hs hW hw hR _
      ((hFm i hi).mul (Complex.continuous_conj.measurable.comp (hFm j hj))).aestronglyMeasurable
      (mul_nonneg (mul_nonneg (measureReal_nonneg (μ := sourceArcLength) (s := univ)) (hC i hi))
        (mul_nonneg (measureReal_nonneg (μ := sourceArcLength) (s := univ)) (hC j hj)))
    intro r
    change ‖F i r * conj (F j r)‖ ≤ (sourceArcLength.real univ * C i) * (sourceArcLength.real univ * C j)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hFb i hi r) (hFb j hj r) (norm_nonneg _)
      (mul_nonneg measureReal_nonneg (hC i hi))
  simp_rw [finite_complex_norm_square, Finset.smul_sum, angular_integral_cross]
  rw [integral_finsetSum S (fun i hi => integrable_finsetSum S (fun j hj => hcross i hi j hj))]
  apply Finset.sum_congr rfl
  intro i hi
  exact integral_finsetSum S (fun j hj => hcross i hi j hj)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem dyadic_shell_smooth_domination (v : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hb : ∀ x, Ψ x ≤ W)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x)
    (F : ℝ → ℂ) (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hCbound : ∀ r, ‖F r‖ ≤ C) :
    (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖F r‖^2) ≤
      (2:ℝ)^v * ∫ r, ‖F r‖^2 ∂sourceAngularShellMeasure v Ψ := by
  have hR : 0 < (2:ℝ)^v := by positivity
  have hzero : ∀ x ≤ 0, Ψ x = 0 := by
    intro x hx
    by_contra hn
    have := (hs x hn).1
    linarith
  rw [sourceAngularShellMeasure_integral v hΨ hpos hzero,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
  have hi : Integrable (fun r => Ψ (r/(2:ℝ)^v)*‖F r‖^2) := by
    exact bounded_shell_integrable hΨ hs hW
      (fun x => by rw [abs_of_nonneg (hpos x)]; exact hb x) hR _
      (hF.norm.pow_const 2).aestronglyMeasurable (sq_nonneg C) (fun r => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hCbound r) 2)
  have hfi : IntegrableOn (fun r => ‖F r‖^2)
      (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))) :=
    integrable_norm_square_bounded _ F hF hC (Filter.Eventually.of_forall hCbound)
  rw [← integral_indicator measurableSet_Icc]
  apply integral_mono (hfi.integrable_indicator measurableSet_Icc) hi
  intro r
  by_cases hr : r ∈ Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))
  · rw [indicator_of_mem hr]
    have he₁ : (2:ℝ)^(v-1) = (2:ℝ)^v/2 := by
      rw [Real.rpow_sub (by norm_num)]; norm_num
    have he₂ : (2:ℝ)^(v+1) = 2*(2:ℝ)^v := by
      rw [Real.rpow_add (by norm_num)]; norm_num; ring
    have hh : r/(2:ℝ)^v ∈ Icc (1/2:ℝ) 2 := by
      constructor
      · apply (le_div_iff₀ hR).mpr
        rw [he₁] at hr
        linarith [hr.1]
      · apply (div_le_iff₀ hR).mpr
        simpa only [he₂] using hr.2
    exact le_mul_of_one_le_left (sq_nonneg _) (hone _ hh)
  · rw [indicator_of_notMem hr]
    exact mul_nonneg (hpos _) (sq_nonneg _)
theorem dyadic_shell_le_radial_energy (a v : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hb : ∀ x, Ψ x ≤ W)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x)
    (F : ℝ → ℂ) (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hCbound : ∀ r, ‖F r‖ ≤ C) {H : ℝ}
    (hH : sourceRadialSquareEnergy a v Ψ F ≤ H) :
    (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖F r‖^2) ≤
      ((2:ℝ)^v/(2:ℝ)^(2*(v-a)))*H := by
  apply (dyadic_shell_smooth_domination v Ψ hΨ hpos hs hW hb hone F hF hC hCbound).trans
  have hh := (le_div_iff₀ (show 0 < (2:ℝ)^(2*(v-a)) by positivity)).mpr
    (show (∫ r, ‖F r‖^2 ∂sourceAngularShellMeasure v Ψ)*(2:ℝ)^(2*(v-a)) ≤ H by
      simpa only [sourceRadialSquareEnergy,mul_comm] using hH)
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem sourceParentHF_finite_eq (a v : ℝ) (Ψ : ℝ → ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {B₁ B₂ W : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hW : 0 ≤ W)
    (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂)
    (hΨW : ∀ t, Ψ t ≤ W) (hs : ∀ t, 4 < t → Ψ t = 0) :
    sourceParentHF a v Ψ X Y ρ ν M₁ M₂ b₁ b₂ ≠ ⊤ ∧
      (sourceParentHF a v Ψ X Y ρ ν M₁ M₂ b₁ b₂).toReal =
        sourceRadialSquareEnergy a v Ψ (sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂) := by
  let := sourceAngularShellMeasure_finite v Ψ hW hΨW hs
  have hh := sourceDistanceHF_eq_ofReal a v Ψ (sourceConeCircle (sourceParentAxis X Y)) _ _
    (sourceParentDistanceF_measurable X Y ρ ν M₁ M₂ b₁ b₂ h₁ h₂)
    (show 0 ≤ (1*B₁*B₂*sourceArcLength.real univ)*((ρ X.carrier).toReal/M₁)*((ν Y.carrier).toReal/M₂) by positivity)
    (Filter.Eventually.of_forall (sourceDistanceF_norm_le ρ ν X.carrier Y.carrier hM₁ hM₂
      _ b₁ b₂ (by norm_num) hB₁ hB₂ (sourceConeCircle_norm_le _) (fun x _ => hb₁ x) (fun y _ => hb₂ y)))
  change sourceParentHF a v Ψ X Y ρ ν M₁ M₂ b₁ b₂ =
    ENNReal.ofReal (sourceRadialSquareEnergy a v Ψ (sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂)) at hh
  rw [hh]
  refine ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ?_⟩
  unfold sourceRadialSquareEnergy
  exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (integral_nonneg (fun _ => sq_nonneg _))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace RootShellData
theorem inversePhasedHF_finite_eq (d : RootShellData) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (j : ℕ) {b : ℂ × (RootMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (d.indices))
    (v : ℝ) (Ψ : ℝ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hΨW : ∀ x, Ψ x ≤ W) (hs : ∀ x, 4 < x → Ψ x = 0) (ξ : Plane) :
    d.inversePhasedHF v Ψ b.2 ξ ≠ ⊤ ∧
      (d.inversePhasedHF v Ψ b.2 ξ).toReal =
        sourceRadialSquareEnergy (0:ℝ) v Ψ (d.inversePhasedForm b.2 ξ) := by
  have hC : 0 ≤ symbolDerivativeConstant (2*j)^(2*j) :=
    pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  apply sourceParentHF_finite_eq _ _ _ _ _ d.left.ρ d.right.ρ
    (show (0:ℝ) < 1 by norm_num)
    (show (0:ℝ) < 1 by norm_num) _ _
    (spatialPhasedSymbol_measurable _ _ _ (d.endpointLeft_measurable b.2))
    (spatialPhasedSymbol_measurable _ _ _ (d.endpointRight_measurable b.2)) hC hC hW
    _ _ hΨW hs
  · intro x dir
    rw [spatialPhasedSymbol_norm]
    exact d.endpointLeft_norm hd j hb x dir
  · intro x dir
    rw [spatialPhasedSymbol_norm]
    exact d.endpointRight_norm he j hb x dir
theorem mainF_parent_energy (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (hsig : 0 ≤ d.sig)
    (hL₁ : ∀ b ∈ d.left.S, descriptorLength b ≤ d.N/2)
    (hL₂ : ∀ b ∈ d.right.S, descriptorLength b ≤ d.N/2)
    (hcarry₁ : ∀ᵐ x ∂d.left.ρ, x ∈ d.U.carrier) (hcarry₂ : ∀ᵐ y ∂d.right.ρ, y ∈ d.V.carrier)
    (hsep : ∀ x ∈ d.U.carrier, ∀ y ∈ d.V.carrier, δ ≤ dist x y ∧ dist x y ≤ L) (n : ℕ)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ x, Ψ x ≤ W)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ j ∈ Finset.range (n+1), ∀ b ∈ inverseLeibnizTerms j d.indices, ∀ ξ,
      (d.inversePhasedHF d.N Ψ b.2 ξ).toReal ≤ H) :
    (∫ r in Icc ((2:ℝ)^((d.N:ℝ)-1)) ((2:ℝ)^((d.N:ℝ)+1)), ‖d.mainF n r‖^2) ≤
      2*(∑ j ∈ Finset.range (n+1), d.cost δ L hδ hL j)^2*H := by
  have hsupport : ∀ x, 4 < x → Ψ x = 0 := by
    intro x hx
    by_contra hn
    exact (not_lt_of_ge hx.le) (hs x hn).2
  have hE := d.mainF_shell δ L hδ hL hd he hsig hL₁ hL₂ hcarry₁ hcarry₂ hsep n
    (B := ((2:ℝ)^(d.N:ℝ)/(2:ℝ)^(2*(d.N:ℝ)))*H) (by positivity) (by
      intro j hj b hb ξ
      have hdata := d.inversePhasedForm_data hd he j hb
      have hm : Measurable (d.inversePhasedForm b.2 ξ) :=
        hdata.1.comp (f := fun r : ℝ => (ξ,r)) (measurable_const.prodMk measurable_id)
      have hrad : sourceRadialSquareEnergy 0 d.N Ψ (d.inversePhasedForm b.2 ξ) ≤ H := by
        rw [← (d.inversePhasedHF_finite_eq hd he j hb d.N Ψ hW hΨW hsupport ξ).2]
        exact hH j hj b hb ξ
      simpa only [sub_zero] using dyadic_shell_le_radial_energy 0 d.N Ψ hΨ hpos hs hW hΨW hone _ hm
        (d.inversePhasedBound_nonneg j) (fun r => hdata.2 (ξ,r)) hrad)
  apply hE.trans_eq
  let S := ∑ j ∈ Finset.range (n+1), d.cost δ L hδ hL j
  change 2*(2:ℝ)^(d.N:ℝ)*S^2*(((2:ℝ)^(d.N:ℝ)/(2:ℝ)^(2*(d.N:ℝ)))*H) = 2*S^2*H
  have hp : (2:ℝ)^(d.N:ℝ)*(2:ℝ)^(d.N:ℝ) = (2:ℝ)^(2*(d.N:ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  calc
    _ = 2*S^2*H*((2:ℝ)^(d.N:ℝ)*(2:ℝ)^(d.N:ℝ)/(2:ℝ)^(2*(d.N:ℝ))) := by ring
    _ = _ := by rw [hp,div_self (by positivity),mul_one]
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
theorem uniform_root_fourier_error {sig δ T : ℝ}
    (hsig : 0 < sig) (hsmall : sig ≤ 1/4) (hδ : 0 < δ) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀, ∀ d e : RootEndpointData,
    ∀ [IsProbabilityMeasure d.ρ] [IsProbabilityMeasure e.ρ],
    0 < d.Q.side → 0 < e.Q.side →
    d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    (∀ b ∈ d.S, descriptorLength b ≤ N/2) →
    (∀ b ∈ e.S, descriptorLength b ≤ N/2) →
    ∀ U V : DyadicSquare, 0 < U.side → 0 < V.side →
    (∀ᵐ x ∂d.ρ, x ∈ U.carrier) → (∀ᵐ y ∂e.ρ, y ∈ V.carrier) →
    (∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ dist x y) →
    ∀ s : ℝ, U.side ≤ s → V.side ≤ s → 100*s ≤ dist U.center V.center →
    ∀ r : ℝ, (2:ℝ)^((N:ℝ)-1) ≤ r →
    Integrable (rootNormalizedKernel d e N sig n r (sourceConeCircle (sourceParentAxis U V)))
      (d.ρ.prod e.ρ) ∧
    ‖charFun (rootWeightedDistance d e N sig) r - rootNormalizedF d e N sig n U V r‖ ≤
      ((2:ℝ)^N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_root_normalized_error (T := T) hsig hsmall hδ
  refine ⟨n,N₀,?_⟩
  intro N hN d e instd inste hd he hc₁ hc₂ hL₁ hL₂ U V hU hV hcarry₁ hcarry₂ hdist s hUs hVs hsep r hr
  have hmem := root_pair_ae_patches d e U V hcarry₁ hcarry₂
  have hdist' : ∀ᵐ z ∂d.ρ.prod e.ρ, δ ≤ dist z.1 z.2 := by
    filter_upwards [hmem] with z hz
    exact hdist z.1 hz.1 z.2 hz.2
  have herr : ∀ᵐ z ∂d.ρ.prod e.ρ,
      ‖(rootSpatialWeight d e N sig z:ℂ)*Complex.exp (Complex.I*((r*dist z.1 z.2:ℝ):ℂ)) -
        rootNormalizedKernel d e N sig n r (sourceConeCircle (sourceParentAxis U V)) z‖ ≤ ((2:ℝ)^N)^(-T) := by
    filter_upwards [hmem] with z hz
    exact h₀ N hN d e hd he hc₁ hc₂ hL₁ hL₂ U V hU hV s hUs hVs hsep r hr
      z.1 hz.1 z.2 hz.2 (hdist z.1 hz.1 z.2 hz.2)
  have hh := rootNormalizedF_error_of_pointwise d e hd he N sig n U V r _ hδ hdist' herr
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_mul] using hh
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem high_shell_error_power (N a : ℕ) (hN : 1 ≤ N) {v : ℝ} (hv : v ≤ N) (T : ℝ) :
    (2:ℝ)^(-(a:ℝ)) * (2*(((2:ℝ)^N)^(-((T+3)/2)))^2 *
      (volume.restrict (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)))).real univ) ≤
        ((2:ℝ)^N)^(-T) := by
  let R : ℝ := (2:ℝ)^N
  have hR : 0 < R := by dsimp [R]; positivity
  have hR2 : 2 ≤ R := by
    dsimp [R]
    exact_mod_cast (show 2^1 ≤ 2^N from Nat.pow_le_pow_right (by omega) hN)
  have houter : (2:ℝ)^(-(a:ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show -(a:ℝ) ≤ 0 from neg_nonpos.mpr (Nat.cast_nonneg a))
  have hlength : (volume.restrict (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)))).real univ ≤ 2*R := by
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)))]
    have hp : (2:ℝ)^(v+1) ≤ 2*R := by
      rw [Real.rpow_add (by norm_num),Real.rpow_one,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hv
    linarith [Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (v-1)]
  have he : (R^(-((T+3)/2)))^2 = R^(-(T+3)) := by
    rw [← Real.rpow_mul_natCast hR.le]
    congr 1
    norm_num
  change (2:ℝ)^(-(a:ℝ))*(2*(R^(-((T+3)/2)))^2*_) ≤ R^(-T)
  rw [he]
  calc
    _ ≤ 1*(2*R^(-(T+3))*(2*R)) :=
      mul_le_mul houter (mul_le_mul_of_nonneg_left hlength (by positivity))
        (by positivity) (by norm_num)
    _ = 4*R*R^(-(T+3)) := by ring
    _ ≤ R^3*R^(-(T+3)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (R-2)]
    _ = R^(-T) := by
      rw [← Real.rpow_natCast R 3,← Real.rpow_add hR]
      congr 1
      norm_num
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Filter
theorem norm_square_of_error {z w : ℂ} {e : ℝ} (he : 0 ≤ e) (h : ‖z-w‖ ≤ e) :
    ‖z‖^2 ≤ 2*‖w‖^2+2*e^2 := by
  have hn : ‖z‖ ≤ ‖w‖+e := by
    calc
      _ = ‖(z-w)+w‖ := by rw [sub_add_cancel]
      _ ≤ ‖z-w‖+‖w‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  nlinarith [sq_nonneg (‖w‖-e),
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) he)).2 hn]
theorem shell_square_approximation (μ : Measure ℝ) [IsFiniteMeasure μ]
    (F G : ℝ → ℂ) (hG : Measurable G)
    (hiF : Integrable (fun r => ‖F r‖^2) μ) {e : ℝ} (he : 0 ≤ e)
    (herr : ∀ᵐ r ∂μ, ‖F r-G r‖ ≤ e) :
    Integrable (fun r => ‖G r‖^2) μ ∧
      (∫ r, ‖F r‖^2 ∂μ) ≤ 2*(∫ r, ‖G r‖^2 ∂μ)+2*e^2*μ.real Set.univ := by
  have hGi : Integrable (fun r => ‖G r‖^2) μ := by
    apply ((hiF.const_mul 2).add (integrable_const (2*e^2))).mono'
      (hG.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [herr] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact norm_square_of_error he (by simpa only [norm_sub_rev] using hr)
  refine ⟨hGi,?_⟩
  calc
    _ ≤ ∫ r, 2*‖G r‖^2+2*e^2 ∂μ :=
      integral_mono_ae hiF ((hGi.const_mul 2).add (integrable_const (2*e^2)))
        (herr.mono (fun r hr => norm_square_of_error he hr))
    _ = _ := by
      rw [integral_add (hGi.const_mul 2) (integrable_const (2*e^2)),integral_const_mul,integral_const]
      simp only [smul_eq_mul]
      ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace RootShellData
theorem uniform_parent_bound {sig δ L eps T : ℝ}
    (hsig : 0 < sig) (hsmall : sig ≤ 1/4) (hδ : 0 < δ) (hL : 0 < L) (heps : 0 < eps) :
    ∃ n N₀ : ℕ, ∀ d : RootShellData,
    ∀ [IsProbabilityMeasure d.left.ρ] [IsProbabilityMeasure d.right.ρ],
    N₀ ≤ d.N → d.sig = sig → 0 < d.left.Q.side → 0 < d.right.Q.side →
    d.left.S.card ≤ (d.N+1)^3+1 → d.right.S.card ≤ (d.N+1)^3+1 →
    (∀ b ∈ d.left.S, descriptorLength b ≤ d.N/2) →
    (∀ b ∈ d.right.S, descriptorLength b ≤ d.N/2) →
    0 < d.U.side → 0 < d.V.side →
    (∀ᵐ x ∂d.left.ρ, x ∈ d.U.carrier) → (∀ᵐ y ∂d.right.ρ, y ∈ d.V.carrier) →
    (∀ x ∈ d.U.carrier, ∀ y ∈ d.V.carrier, δ ≤ dist x y ∧ dist x y ≤ L) →
    ∀ s : ℝ, d.U.side ≤ s → d.V.side ≤ s → 100*s ≤ dist d.U.center d.V.center →
    ∀ Ψ : ℝ → ℝ, Measurable Ψ → (∀ x, 0 ≤ Ψ x) →
    (∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) →
    ∀ W : ℝ, 0 ≤ W → (∀ x, Ψ x ≤ W) → (∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) →
    ∀ H : ℝ, 0 ≤ H →
    (∀ j ∈ Finset.range (n+1), ∀ b ∈ inverseLeibnizTerms j d.indices, ∀ ξ,
      (d.inversePhasedHF d.N Ψ b.2 ξ).toReal ≤ H) →
    (∫ r in Icc ((2:ℝ)^((d.N:ℝ)-1)) ((2:ℝ)^((d.N:ℝ)+1)), ‖charFun d.measure r‖^2) ≤
      ((2:ℝ)^d.N)^eps*H+((2:ℝ)^d.N)^(-T) := by
  obtain ⟨n,N₁,h₁⟩ := uniform_root_fourier_error (T := (T+3)/2) hsig hsmall hδ
  obtain ⟨N₂,h₂⟩ := uniform_root_spatialLeibniz_sum_subpower δ L hδ hL
    (show 0 < eps/4 by linarith) n
  obtain ⟨N₃,h₃⟩ := fixed_constant_absorbed (half_pos heps) 4
  refine ⟨n,max 1 (max N₁ (max N₂ N₃)),?_⟩
  intro d inst₁ inst₂ hN hsig' hd he hc₁ hc₂ hl₁ hl₂ hU hV hcarry₁ hcarry₂ hsep s hUs hVs hstrong Ψ hΨ hpos hs W hW hΨW hone H hH0 hH
  subst sig
  have hN1 : N₁ ≤ d.N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2 : N₂ ≤ d.N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN3 : N₃ ≤ d.N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hdist : ∀ᵐ z ∂d.left.ρ.prod d.right.ρ, δ ≤ dist z.1 z.2 := by
    filter_upwards [root_pair_ae_patches d.left d.right d.U d.V hcarry₁ hcarry₂] with z hz
    exact (hsep z.1 hz.1 z.2 hz.2).1
  let : IsFiniteMeasure d.measure := rootWeightedDistance_isFinite d.left d.right d.N d.sig hd he hδ hdist
  let R : ℝ := (2:ℝ)^d.N
  let μ := volume.restrict (Icc ((2:ℝ)^((d.N:ℝ)-1)) ((2:ℝ)^((d.N:ℝ)+1)))
  let err := R^(-((T+3)/2))
  have herr : ∀ᵐ r ∂μ, ‖charFun d.measure r-d.mainF n r‖ ≤ err := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact (h₁ d.N hN1 d.left d.right hd he hc₁ hc₂ hl₁ hl₂ d.U d.V hU hV hcarry₁ hcarry₂
      (fun x hx y hy => (hsep x hx y hy).1) s hUs hVs hstrong r hr.1).2
  have hi : Integrable (fun r => ‖charFun d.measure r‖^2) μ :=
    integrable_norm_square_bounded μ _ measurable_charFun measureReal_nonneg
      (Eventually.of_forall (fun r => norm_charFun_le r))
  have hsq := (shell_square_approximation μ _ _
    (rootNormalizedF_measurable d.left d.right d.N d.sig n d.U d.V)
    hi (show 0 ≤ err by dsimp [err]; positivity) herr).2
  have hmain := d.mainF_parent_energy δ L hδ hL hd he hsig.le hl₁ hl₂ hcarry₁ hcarry₂ hsep n
    Ψ hΨ hpos hs hW hΨW hone hH0 hH
  let S := ∑ j ∈ Finset.range (n+1), d.cost δ L hδ hL j
  have hS : S ≤ R^(eps/4) := h₂ d.N hN2 d.left d.right hc₁ hc₂
  have hS0 : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro j hj
    apply mul_nonneg (spatialFourierCost_nonneg ..)
    apply mul_nonneg _ (by positivity)
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    positivity
  have hcost : 4*S^2 ≤ R^eps := by
    calc
      _ ≤ R^(eps/2)*(R^(eps/4))^2 :=
        mul_le_mul (h₃ d.N hN3) (pow_le_pow_left₀ hS0 hS 2) (sq_nonneg _) (by positivity)
      _ = _ := by
        rw [← Real.rpow_mul_natCast (show 0 ≤ R by dsimp [R]; positivity),
          ← Real.rpow_add (show 0 < R by dsimp [R]; positivity)]
        congr 1
        norm_num
        ring
  have herror : 2*err^2*μ.real univ ≤ R^(-T) := by
    simpa only [Nat.cast_zero,neg_zero,Real.rpow_zero,one_mul] using
      high_shell_error_power d.N 0 ((le_max_left _ _).trans hN) (v := (d.N:ℝ)) le_rfl T
  calc
    _ ≤ 2*(∫ r, ‖d.mainF n r‖^2 ∂μ)+2*err^2*μ.real univ := hsq
    _ ≤ 2*(2*S^2*H)+R^(-T) :=
      add_le_add (mul_le_mul_of_nonneg_left hmain (by norm_num)) herror
    _ ≤ R^eps*H+R^(-T) := by nlinarith [mul_le_mul_of_nonneg_right hcost hH0]
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace RootShellData
theorem inverseShellEnergies_bddAbove (d : RootShellData) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (n : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ x, Ψ x ≤ W)
    (hs : ∀ x, 4 < x → Ψ x = 0) : BddAbove (d.inverseShellEnergies n v Ψ) := by
  let μ := sourceAngularShellMeasure v Ψ
  let : IsFiniteMeasure μ := sourceAngularShellMeasure_finite v Ψ hW hΨW hs
  let E : ℝ := (2:ℝ)^(2*(v-(0:ℝ)))
  let C := ∑ j ∈ Finset.range (n+1), (d.inversePhasedBound j)^2
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨E*μ.real univ*C,?_⟩
  intro x hx
  rcases hx with rfl | ⟨j,hj,b,hb,ξ,rfl⟩
  · exact mul_nonneg (mul_nonneg (by dsimp [E]; positivity) measureReal_nonneg) hC
  · rw [(d.inversePhasedHF_finite_eq hd he j hb v Ψ hW hΨW hs ξ).2]
    have hdata := d.inversePhasedForm_data hd he j hb
    have hm : Measurable (d.inversePhasedForm b.2 ξ) :=
      hdata.1.comp (f := fun r : ℝ => (ξ,r)) (measurable_const.prodMk measurable_id)
    have hi := integrable_norm_square_bounded μ _ hm (d.inversePhasedBound_nonneg j)
      (Filter.Eventually.of_forall (fun r => hdata.2 (ξ,r)))
    have hbnd := integral_mono hi (integrable_const ((d.inversePhasedBound j)^2))
      (fun r => pow_le_pow_left₀ (norm_nonneg _) (hdata.2 (ξ,r)) 2)
    rw [integral_const,smul_eq_mul] at hbnd
    have hjC : (d.inversePhasedBound j)^2 ≤ C :=
      Finset.single_le_sum (fun i _ => sq_nonneg (d.inversePhasedBound i)) hj
    change E*(∫ r, ‖d.inversePhasedForm b.2 ξ r‖^2 ∂μ) ≤ _
    calc
      _ ≤ E*(μ.real univ*(d.inversePhasedBound j)^2) :=
        mul_le_mul_of_nonneg_left hbnd (by dsimp [E]; positivity)
      _ ≤ E*(μ.real univ*C) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hjC measureReal_nonneg) (by dsimp [E]; positivity)
      _ = _ := by ring
theorem inverseShellSupremum_majorizes (d : RootShellData) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (n : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ x, Ψ x ≤ W)
    (hs : ∀ x, 4 < x → Ψ x = 0) :
    0 ≤ d.inverseShellSupremum n v Ψ ∧
    ∀ j ∈ Finset.range (n+1),
      ∀ b ∈ inverseLeibnizTerms j (d.indices), ∀ ξ,
        (d.inversePhasedHF v Ψ b.2 ξ).toReal ≤ d.inverseShellSupremum n v Ψ := by
  have hb := d.inverseShellEnergies_bddAbove hd he n v Ψ hW hΨW hs
  refine ⟨le_csSup hb (by exact Or.inl rfl),?_⟩
  intro j hj b hb' ξ
  exact le_csSup hb (Or.inr ⟨j,hj,b,hb',ξ,rfl⟩)
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace RootShellData
theorem uniform_equation21 {sig δ L eps T : ℝ}
    (hsig : 0 < sig) (hsmall : sig ≤ 1/4) (hδ : 0 < δ) (hL : 0 < L) (heps : 0 < eps) :
    ∃ n N₀ : ℕ, ∀ d : RootShellData,
    ∀ [IsProbabilityMeasure d.left.ρ] [IsProbabilityMeasure d.right.ρ],
    N₀ ≤ d.N → d.sig = sig → 0 < d.left.Q.side → 0 < d.right.Q.side →
    d.left.S.card ≤ (d.N+1)^3+1 → d.right.S.card ≤ (d.N+1)^3+1 →
    (∀ b ∈ d.left.S, descriptorLength b ≤ d.N/2) →
    (∀ b ∈ d.right.S, descriptorLength b ≤ d.N/2) →
    0 < d.U.side → 0 < d.V.side →
    (∀ᵐ x ∂d.left.ρ, x ∈ d.U.carrier) → (∀ᵐ y ∂d.right.ρ, y ∈ d.V.carrier) →
    (∀ x ∈ d.U.carrier, ∀ y ∈ d.V.carrier, δ ≤ dist x y ∧ dist x y ≤ L) →
    ∀ s : ℝ, d.U.side ≤ s → d.V.side ≤ s → 100*s ≤ dist d.U.center d.V.center →
    ∀ Ψ : ℝ → ℝ, Measurable Ψ → (∀ x, 0 ≤ Ψ x) →
    (∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) →
    ∀ W : ℝ, 0 ≤ W → (∀ x, Ψ x ≤ W) → (∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) →
    (∫ r in Icc ((2:ℝ)^((d.N:ℝ)-1)) ((2:ℝ)^((d.N:ℝ)+1)), ‖charFun d.measure r‖^2) ≤
      ((2:ℝ)^d.N)^eps*d.inverseShellSupremum n d.N Ψ+((2:ℝ)^d.N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_parent_bound (T := T) hsig hsmall hδ hL heps
  refine ⟨n,N₀,?_⟩
  intro d inst₁ inst₂ hN hsigd hd he hc₁ hc₂ hl₁ hl₂ hU hV hcarry₁ hcarry₂ hsep s hUs hVs hstrong Ψ hΨ hpos hs W hW hΨW hone
  have hsupport : ∀ x, 4 < x → Ψ x = 0 := by
    intro x hx
    by_contra hn
    exact (not_lt_of_ge hx.le) (hs x hn).2
  have hsup := d.inverseShellSupremum_majorizes hd he n d.N Ψ hW hΨW hsupport
  exact h₀ d hN hsigd hd he hc₁ hc₂ hl₁ hl₂ hU hV hcarry₁ hcarry₂ hsep s hUs hVs hstrong
    Ψ hΨ hpos hs W hW hΨW hone _ hsup.1 hsup.2
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
theorem source_root_sigma_small {δ β kap sig : ℝ} (hδ : δ < 1)
    (hβ : β = δ/10) (hkap : 1000000*kap < β) (hsig : sig < kap/1000) : sig ≤ 1/4 := by
  linarith
namespace RootShellData
theorem ofOuter_measure (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (m₁ m₂ : ℝ → ℝ) (N : ℕ) (lam₁ lam₂ sig kap : ℝ) (c : ℕ) (U V : DyadicSquare) :
    (ofOuter Q₁ Q₂ ρ ν m₁ m₂ N lam₁ lam₂ sig kap c U V).measure =
      Measure.map (fun z : Plane × Plane => dist z.1 z.2)
        ((ρ.prod ν).withDensity (fun z => ENNReal.ofReal
          ((dist z.1 z.2)^(-(1/2:ℝ)) *
            (outerEndpointMask Q₁ ρ m₁ N lam₁ sig kap c z.1 (sourceRadialUnit z.2 z.1) *
             outerEndpointMask Q₂ ν m₂ N lam₂ sig kap c z.2 (sourceRadialUnit z.2 z.1))))) := rfl
theorem uniform_outer_equation21 {sig kap δ L eps T : ℝ}
    (hsig : 0 < sig) (hsmall : sig ≤ 1/4) (hkap : 0 < kap)
    (hδ : 0 < δ) (hL : 0 < L) (heps : 0 < eps) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀,
    ∀ Q₁ Q₂ : DyadicSquare, 0 < Q₁.side → 0 < Q₂.side →
    ∀ ρ ν : Measure Plane, ∀ [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν],
    ∀ (m₁ m₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ) (c : ℕ), 2*c ≤ N →
    ∀ U V : DyadicSquare, 0 < U.side → 0 < V.side →
    (∀ᵐ x ∂ρ, x ∈ U.carrier) → (∀ᵐ y ∂ν, y ∈ V.carrier) →
    (∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ dist x y ∧ dist x y ≤ L) →
    ∀ s : ℝ, U.side ≤ s → V.side ≤ s → 100*s ≤ dist U.center V.center →
    ∀ Ψ : ℝ → ℝ, Measurable Ψ → (∀ x, 0 ≤ Ψ x) →
    (∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) →
    ∀ W : ℝ, 0 ≤ W → (∀ x, Ψ x ≤ W) → (∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) →
    let d := ofOuter Q₁ Q₂ ρ ν m₁ m₂ N lam₁ lam₂ sig kap c U V
    (∫ r in Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1)), ‖charFun d.measure r‖^2) ≤
      ((2:ℝ)^N)^eps*d.inverseShellSupremum n N Ψ+((2:ℝ)^N)^(-T) := by
  obtain ⟨n,N₁,h₁⟩ := uniform_equation21 (T := T) hsig hsmall hδ hL heps
  refine ⟨n,max 1 N₁,?_⟩
  intro N hN Q₁ Q₂ hQ₁ hQ₂ ρ ν instρ instν m₁ m₂ lam₁ lam₂ c hc U V hU hV hcarry₁ hcarry₂ hsep s hUs hVs hstrong Ψ hΨ hpos hs W hW hΨW hone
  let d := ofOuter Q₁ Q₂ ρ ν m₁ m₂ N lam₁ lam₂ sig kap c U V
  let : IsProbabilityMeasure d.left.ρ := by change IsProbabilityMeasure ρ; infer_instance
  let : IsProbabilityMeasure d.right.ρ := by change IsProbabilityMeasure ν; infer_instance
  have hNpos : 0 < N := by have := (le_max_left 1 N₁).trans hN; omega
  have hq := sourcePolicyBlock_pos hNpos hkap
  exact h₁ d ((le_max_right _ _).trans hN) rfl hQ₁ hQ₂
    (outerDescriptorList_card m₁ hq) (outerDescriptorList_card m₂ hq)
    (fun b hb => outerDescriptorList_half m₁ hq hc hb)
    (fun b hb => outerDescriptorList_half m₂ hq hc hb)
    hU hV hcarry₁ hcarry₂ hsep s hUs hVs hstrong Ψ hΨ hpos hs W hW hΨW hone
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem twoRootClassMeasure_mask (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ)
    (a : List ℕ × List ℕ) :
    twoRootClassMeasure Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a =
      (((actualClassMeasure Q₀ μ N B₀ a.1).prod (actualClassMeasure Q₁ ν N B₁ a.2)).withDensity
        (fun z => distanceWeight z * twoRootPairMask Q₀ Q₁ (actualClassMeasure Q₀ μ N B₀ a.1)
          (actualClassMeasure Q₁ ν N B₁ a.2) (m₀ a.1) (m₁ a.2) N lam sig kap β z)).map
            (fun z => dist z.1 z.2) := by
  unfold twoRootClassMeasure
  rw [RootShellData.ofOuter_measure]
  congr 2
  funext z
  simp only [twoRootPairMask,distanceWeight,outerEndpointMask_radial_swap]
  simp only [neg_div]
  exact ENNReal.ofReal_mul (Real.rpow_nonneg (dist_nonneg : 0 ≤ dist z.1 z.2) _)
theorem twoRootClassCoefficient_sum_le_one (Q₀ Q₁ : DyadicSquare)
    (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side) (μ ν : Measure Plane)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (N B₀ B₁ : ℕ) (lam : ℝ) :
    (∑ a ∈ retainedRootPairs Q₀ Q₁ μ ν N B₀ B₁ lam,
      (twoRootClassCoefficient Q₀ Q₁ μ ν N B₀ B₁ a : ℝ)) ≤ 1 := by
  have h₀ := actualClassMass_sum_le_one Q₀ hQ₀ μ N B₀ (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
  have h₁ := actualClassMass_sum_le_one Q₁ hQ₁ ν N B₁ (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
  simp only [retainedRootPairs,twoRootClassCoefficient,NNReal.coe_mul]
  rw [Finset.product_eq_sprod,Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  exact (mul_le_mul h₀ h₁ (Finset.sum_nonneg (fun _ _ => NNReal.coe_nonneg _)) zero_le_one).trans_eq (mul_one 1)
theorem twoRootClassCoefficient_prod (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (N B₀ B₁ : ℕ) (a : List ℕ × List ℕ) :
    twoRootClassCoefficient Q₀ Q₁ μ ν N B₀ B₁ a •
      (actualClassMeasure Q₀ μ N B₀ a.1).prod (actualClassMeasure Q₁ ν N B₁ a.2) =
        (μ.prod ν).restrict (actualClassDomain Q₀ μ N B₀ a.1 ×ˢ actualClassDomain Q₁ ν N B₁ a.2) := by
  rw [← Measure.prod_restrict,← actualClassMass_smul_measure Q₀ μ N B₀ a.1,
    ← actualClassMass_smul_measure Q₁ ν N B₁ a.2,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  rfl
theorem twoRootClassCoefficient_measure (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (m₀ m₁ : List ℕ → ℝ → ℝ)
    (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) (a : List ℕ × List ℕ) :
    twoRootClassCoefficient Q₀ Q₁ μ ν N B₀ B₁ a •
      twoRootClassMeasure Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a =
        ((μ.prod ν).withDensity (fun z => distanceWeight z *
          twoRootRetainedMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a z)).map
            (fun z => dist z.1 z.2) := by
  rw [twoRootClassMeasure_mask,
    ← Measure.map_smul]
  congr 1
  rw [ENNReal.smul_def,← withDensity_smul_measure,← ENNReal.smul_def,twoRootClassCoefficient_prod]
  rw [← withDensity_indicator ((measurableSet_actualClassDomain ..).prod (measurableSet_actualClassDomain ..))]
  congr 1
  funext z
  classical
  unfold twoRootRetainedMask
  by_cases h : z ∈ actualClassDomain Q₀ μ N B₀ a.1 ×ˢ actualClassDomain Q₁ ν N B₁ a.2
  · simp only [Set.indicator_of_mem h]
  · simp only [Set.indicator_of_notMem h,mul_zero]
theorem restoredTwoRootCandidate_eq_sum (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (m₀ m₁ : List ℕ → ℝ → ℝ)
    (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) :
    restoredTwoRootCandidate Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β =
      ∑ a ∈ retainedRootPairs Q₀ Q₁ μ ν N B₀ B₁ lam,
        twoRootClassCoefficient Q₀ Q₁ μ ν N B₀ B₁ a •
          twoRootClassMeasure Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a := by
  simp_rw [twoRootClassCoefficient_measure]
  unfold restoredTwoRootCandidate restoredTwoRootMask
  simp_rw [Finset.mul_sum]
  rw [← Measure.map_finset_sum (by fun_prop)]
  congr 1
  ext S hS
  simp only [withDensity_apply _ hS,Measure.finsetSum_apply]
  exact lintegral_finsetSum _ (fun a _ =>
    (show Measurable distanceWeight by unfold distanceWeight; fun_prop).mul
      (measurable_twoRootRetainedMask ..))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem twoRootClassMeasure_isFinite (Q₀ Q₁ : DyadicSquare)
    (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side) (μ ν : Measure Plane)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (m₀ m₁ : List ℕ → ℝ → ℝ)
    (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x ∈ Q₀.carrier, ∀ y ∈ Q₁.carrier, r ≤ dist x y)
    (a : List ℕ × List ℕ) :
    IsFiniteMeasure (twoRootClassMeasure Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a) := by
  have hx : ∀ᵐ x ∂actualClassMeasure Q₀ μ N B₀ a.1, x ∈ Q₀.carrier :=
    actualClassMeasure_carry Q₀ hQ₀ μ N B₀ a.1
  have hy : ∀ᵐ y ∂actualClassMeasure Q₁ ν N B₁ a.2, y ∈ Q₁.carrier :=
    actualClassMeasure_carry Q₁ hQ₁ ν N B₁ a.2
  dsimp only [twoRootClassMeasure,RootShellData.ofOuter,RootShellData.measure,RootEndpointData.ofOuter]
  apply rootWeightedDistance_isFinite _ _ N sig hQ₀ hQ₁ hr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
    Measure.quasiMeasurePreserving_snd.ae hy] with z hz₀ hz₁
  exact hsep z.1 hz₀ z.2 hz₁
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set ComplexConjugate
open scoped ENNReal
theorem fourier_energy_even (μ : Measure ℝ) (r : ℝ) :
    ‖charFun μ (-r)‖^2 = ‖charFun μ r‖^2 := by
  rw [charFun_neg]
  simp
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem norm_weighted_sum_sq_le {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) (z : ι → ℂ)
    (hc : (∑ i ∈ s, (c i : ℝ)) ≤ 1) :
    ‖∑ i ∈ s, (c i : ℝ) • z i‖^2 ≤ ∑ i ∈ s, (c i : ℝ) * ‖z i‖^2 := by
  have hn : ‖∑ i ∈ s, (c i : ℝ) • z i‖ ≤ ∑ i ∈ s, (c i : ℝ)*‖z i‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] using
      norm_sum_le s (fun i => (c i : ℝ) • z i)
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := fun i => (c i : ℝ)) (g := fun i => (c i : ℝ)*‖z i‖^2)
    (r := fun i => (c i : ℝ)*‖z i‖)
    (fun _ _ => NNReal.coe_nonneg _) (fun _ _ => by positivity)
    (fun _ _ => by nlinarith)
  have hg : 0 ≤ ∑ i ∈ s, (c i : ℝ)*‖z i‖^2 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hsq : ‖∑ i ∈ s, (c i : ℝ) • z i‖^2 ≤ (∑ i ∈ s, (c i : ℝ)*‖z i‖)^2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  exact hsq.trans (hs.trans (by nlinarith))
theorem charFun_weighted_sum {ι : Type} (s : Finset ι) (c : ι → ℝ≥0)
    (τ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (τ i)] (r : ℝ) :
    charFun (∑ i ∈ s, c i • τ i) r = ∑ i ∈ s, (c i : ℝ) • charFun (τ i) r := by
  simp only [charFun_eq_integral_innerProbChar]
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i hi
    exact integral_smul_nnreal_measure _ _
  · intro i hi
    exact (BoundedContinuousFunction.innerProbChar r).integrable _
theorem shellEnergy_weighted_sum_le {ι : Type} (s : Finset ι) (c : ι → ℝ≥0)
    (τ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (τ i)] (N : ℕ)
    (hc : (∑ i ∈ s, (c i : ℝ)) ≤ 1) :
    shellEnergy (∑ i ∈ s, c i • τ i) N ≤ ∑ i ∈ s, (c i : ℝ)*shellEnergy (τ i) N := by
  have hi : IntegrableOn (fun r => ∑ i ∈ s, (c i : ℝ)*‖charFun (τ i) r‖^2) (dyadicShell N) volume :=
    integrable_finsetSum s (fun i _ => (shell_energy_integrable (τ i) N).const_mul _)
  have hpoint (r : ℝ) : ‖charFun (∑ i ∈ s, c i • τ i) r‖^2 ≤
      ∑ i ∈ s, (c i : ℝ)*‖charFun (τ i) r‖^2 := by
    rw [charFun_weighted_sum]
    exact norm_weighted_sum_sq_le s c _ hc
  unfold shellEnergy
  calc
    _ ≤ ∫ r in dyadicShell N, ∑ i ∈ s, (c i : ℝ)*‖charFun (τ i) r‖^2 :=
      integral_mono (shell_energy_integrable _ N) hi hpoint
    _ = _ := by
      rw [integral_finsetSum s (fun i _ => (shell_energy_integrable (τ i) N).const_mul _)]
      simp_rw [integral_const_mul]
theorem shellEnergy_weighted_sum_uniform {ι : Type} (s : Finset ι) (c : ι → ℝ≥0)
    (τ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (τ i)] (N : ℕ)
    (hc : (∑ i ∈ s, (c i : ℝ)) ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hτ : ∀ i ∈ s, shellEnergy (τ i) N ≤ C) :
    shellEnergy (∑ i ∈ s, c i • τ i) N ≤ C := by
  apply (shellEnergy_weighted_sum_le s c τ N hc).trans
  calc
    _ ≤ ∑ i ∈ s, (c i : ℝ)*C := Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (hτ i hi) (NNReal.coe_nonneg _))
    _ = (∑ i ∈ s, (c i : ℝ))*C := (Finset.sum_mul ..).symm
    _ ≤ C := by nlinarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem shellEnergy_eq_twice_positive (μ : Measure ℝ) [IsFiniteMeasure μ] (N : ℕ) :
    shellEnergy μ N = 2 *
      ∫ r in Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1)), ‖charFun μ r‖^2 := by
  let a := (2:ℝ)^((N:ℝ)-1)
  let b := (2:ℝ)^((N:ℝ)+1)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hsets : dyadicShell N = Icc a b ∪ Icc (-b) (-a) := by
    ext r
    change (a ≤ |r| ∧ |r| ≤ b) ↔ (a ≤ r ∧ r ≤ b) ∨ (-b ≤ r ∧ r ≤ -a)
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · exfalso; linarith
    · rw [abs_of_nonpos h]
      constructor
      · intro h; right; constructor <;> linarith
      · rintro (h | h)
        · exfalso; linarith
        · constructor <;> linarith
  have hdis : Disjoint (Icc a b) (Icc (-b) (-a)) := by
    apply Set.disjoint_left.mpr
    intro r h₀ h₁
    have := h₀.1
    have := h₁.2
    linarith
  have hi (c d : ℝ) : IntegrableOn (fun r => ‖charFun μ r‖^2) (Icc c d) :=
    (continuous_charFun.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hneg : (∫ r in Icc (-b) (-a), ‖charFun μ r‖^2) =
      ∫ r in Icc a b, ‖charFun μ r‖^2 := by
    have hemb : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    have h := hemb.setIntegral_map
      (μ := (volume : Measure ℝ)) (fun r => ‖charFun μ r‖^2) (Icc (-b) (-a))
    rw [Measure.map_neg_eq_self] at h
    have hp : (fun x : ℝ => -x) ⁻¹' Icc (-b) (-a) = Icc a b := by
      ext x
      simp only [mem_preimage,mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    simpa only [hp,fourier_energy_even] using h
  rw [shellEnergy,hsets,setIntegral_union hdis measurableSet_Icc (hi a b) (hi (-b) (-a)),hneg]
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem graphRotatedDistanceWeight_continuous (axis : ℝ) (n j k : ℕ) :
    Continuous (graphRotatedDistanceWeight axis n j k) :=
  (graphDistanceWeight_continuous 0 n j k).comp
    (((sourceCircleRotate_isometry (-axis)).continuous.comp continuous_fst).prodMk
      ((sourceCircleRotate_isometry (-axis)).continuous.comp continuous_snd))
theorem graphRotatedDistanceWeight_norm_le (axis : ℝ) (n j k : ℕ) (p : UnitCircle × UnitCircle) :
    ‖graphRotatedDistanceWeight axis n j k p‖ ≤ 1 := graphDistanceWeight_norm_le 0 n j k _
theorem graphRotatedDistanceWeight_parameter (axis : ℝ) (n j k : ℕ) (φ z : ℝ)
    (h : graphRotatedDistanceWeight axis n j k
      (sourceUnitDirection (φ+Real.arctan z), sourceUnitDirection (φ-Real.arctan z)) ≠ 0) :
    |z| ≤ 4 := by
  rw [graphRotatedDistanceWeight_eq] at h
  have hu : sourceConeCircle axis (sourceUnitDirection (φ+Real.arctan z)) ≠ 0 := by
    intro hz; exact h (by simp [hz])
  have hv : sourceConeCircle axis (sourceUnitDirection (φ-Real.arctan z)) ≠ 0 := by
    intro hz; exact h (by simp [hz])
  have hb := sourceConeCircle_plus_nondegenerate axis _ _ (subset_closure hu) (subset_closure hv)
  exact (graph_parameter_bound φ z ((by norm_num : (1/2:ℝ) ≤ 6/5).trans hb)).2
theorem graphSourceWeight_continuous (distance plus : Bool) (axis : ℝ) (n j k : ℕ) :
    Continuous (graphSourceWeight distance plus axis n j k) := by
  cases distance
  · exact graphProductWeight_continuous plus n j k
  · exact graphRotatedDistanceWeight_continuous axis n j k
theorem graphSourceWeight_norm_le (distance plus : Bool) (axis : ℝ) (n j k : ℕ)
    (p : UnitCircle × UnitCircle) : ‖graphSourceWeight distance plus axis n j k p‖ ≤ 1 := by
  cases distance
  · exact graphProductWeight_norm_le plus n j k p
  · exact graphRotatedDistanceWeight_norm_le axis n j k p
theorem graphSourceWeight_parameter (distance plus : Bool) (axis : ℝ) (n j k : ℕ)
    (φ z : ℝ)
    (h : graphSourceWeight distance plus axis n j k
      (sourceUnitDirection (φ+Real.arctan z),
        sourceUnitDirection (φ-Real.arctan z+graphSourceChartAxis distance plus)) ≠ 0) :
    |z| ≤ 4 := by
  cases distance
  · exact graphProductWeight_parameter plus n j k φ z h
  · apply graphRotatedDistanceWeight_parameter axis n j k φ z
    simpa only [graphSourceWeight, graphSourceChartAxis, ↓reduceIte, add_zero] using h
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff
theorem graphNormalizedAxis_contDiffAt (η : Plane) (hη : η ≠ 0) :
    ContDiffAt ℝ ∞ graphNormalizedAxis η :=
  ((contDiffAt_id.norm ℝ hη).inv (norm_ne_zero_iff.mpr hη)).smul contDiffAt_id
theorem quarterTurn_contDiff : ContDiff ℝ ∞ quarterTurn := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun x : Plane => -x 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : Plane => x 0)
    fun_prop
theorem graphAlgebraicDirection_contDiffAt (plus : Bool) (p : Plane × ℝ) (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (graphAlgebraicDirection plus) p := by
  have ha : ContDiffAt ℝ ∞ (fun q : Plane × ℝ => graphNormalizedAxis q.1) p :=
    (graphNormalizedAxis_contDiffAt p.1 hp).comp p contDiffAt_fst
  have hs : ContDiffAt ℝ ∞ (fun q : Plane × ℝ => (Real.sqrt (1+q.2^2))⁻¹) p :=
    ((contDiffAt_const.add (contDiffAt_snd.pow 2)).sqrt (by positivity)).inv (by positivity)
  have hz : ContDiffAt ℝ ∞ (fun q : Plane × ℝ => if plus then q.2 else -q.2) p := by
    cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  exact hs.smul (ha.add (hz.smul (quarterTurn_contDiff.contDiffAt.comp p ha)))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem frechetCompositionCost_continuousAt {g : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ ∞ g x) (n : ℕ) :
    ContinuousAt (frechetCompositionCost g n) x := by
  apply tendsto_finsetSum
  intro c _
  apply tendsto_finsetProd
  intro j _
  exact (hg.continuousAt_iteratedFDeriv
    (by exact_mod_cast (le_top : (c.partSize j : ℕ∞) ≤ ⊤))).norm
theorem frechet_composition_scale {f : ℝ → ℂ} {g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f (g x)) (hg : ContDiffAt ℝ ∞ g x)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (n : ℕ)
    (hb : ∀ k ≤ n, ‖iteratedDeriv k f (g x)‖ ≤ C*D^k) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ frechetCompositionCost g n x * (C*D^n) := by
  rw [iteratedFDeriv_comp hf hg
    (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))]
  simp only [FormalMultilinearSeries.taylorComp, frechetCompositionCost, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  apply (c.norm_compAlongOrderedFinpartition_le _ _).trans
  change ‖iteratedFDeriv ℝ c.length f (g x)‖ *
    (∏ j, ‖iteratedFDeriv ℝ (c.partSize j) g x‖) ≤ _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  exact (hb c.length c.length_le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD c.length_le) hC)
theorem compact_frechet_composition_scale {g : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f →
      ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ k ≤ n, ∀ y, ‖iteratedDeriv k f y‖ ≤ C*D^k) →
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ A*C*D^n := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (fun x hx => (frechetCompositionCost_continuousAt (hg x hx) n).continuousWithinAt)
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro f hf C D hC hD hb x hx
  have hA : frechetCompositionCost g n x ≤ max 0 B :=
    (le_abs_self _).trans ((hB x hx).trans (le_max_right _ _))
  calc
    _ ≤ frechetCompositionCost g n x * (C*D^n) :=
      frechet_composition_scale hf.contDiffAt (hg x hx) hC hD n (fun k hk => hb k hk _)
    _ ≤ max 0 B * (C*D^n) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric Filter
open scoped ContDiff Topology
theorem graphComplexCoordinate_contDiff : ContDiff ℝ ∞ graphComplexCoordinate :=
  Complex.orthonormalBasisOneI.repr.symm.contDiff
theorem graphComplexCoordinate_norm (η : Plane) : ‖graphComplexCoordinate η‖ = ‖η‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map η
theorem graphPlaneAngle_eq_arg (η : Plane) :
    graphPlaneAngle η = Complex.arg (graphComplexCoordinate η) := by
  change Complex.arg (Complex.equivRealProd.symm (graphPlaneEquiv.symm η)) = _
  congr 1
  apply Complex.orthonormalBasisOneI.repr.injective
  ext i
  fin_cases i <;> simp [graphPlaneEquiv, graphComplexCoordinate,
    Complex.orthonormalBasisOneI_repr_apply]
theorem periodic_eq_of_angle_eq {f : ℝ → ℂ} (hp : Function.Periodic f (2*Real.pi))
    {a b : ℝ} (he : (a : Real.Angle) = (b : Real.Angle)) : f a = f b := by
  exact congrArg hp.lift he
theorem periodic_arg_neg {f : ℝ → ℂ} (hp : Function.Periodic f (2*Real.pi))
    {w : ℂ} (hw : w ≠ 0) (c : ℝ) :
    f (Complex.arg (-w)+Real.pi+c) = f (Complex.arg w+c) := by
  apply periodic_eq_of_angle_eq hp
  simp only [Real.Angle.coe_add, Complex.arg_neg_coe_angle hw]
  congr 1
  rw [add_assoc, ← Real.Angle.coe_add, ← two_mul, Real.Angle.coe_two_pi, add_zero]
theorem complex_arg_contDiffAt {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg w := by
  have hl : ContDiffAt ℝ ∞ Complex.log w :=
    (show ContDiffAt ℂ ∞ Complex.log w from Complex.contDiffAt_log hw).restrict_scalars ℝ
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using Complex.imCLM.contDiff.contDiffAt.comp w hl
theorem graphAngularPullback_chart {f : ℝ → ℂ} (hp : Function.Periodic f (2*Real.pi))
    (positive plus : Bool) (c : ℝ) {p : Plane × ℝ} (hη : p.1 ≠ 0) :
    graphAngularPullback f plus c p =
      f (graphAngleCoordinate positive plus p + (if positive then 0 else Real.pi)+c) := by
  have hw : graphComplexCoordinate p.1 ≠ 0 := by
    intro he
    have := graphComplexCoordinate_norm p.1
    rw [he, norm_zero] at this
    exact hη (norm_eq_zero.mp this.symm)
  cases positive
  · simp only [graphAngularPullback, graphAngleCoordinate, Bool.false_eq_true, ↓reduceIte,
      graphPlaneAngle_eq_arg]
    convert (periodic_arg_neg hp hw ((if plus then Real.arctan p.2 else -Real.arctan p.2)+c)).symm using 1 <;>
      congr 1 <;> ring
  · simp [graphAngularPullback, graphAngleCoordinate, graphPlaneAngle_eq_arg]
theorem graphAngleCoordinate_contDiffAt (positive plus : Bool) {p : Plane × ℝ}
    (hp : (if positive then graphComplexCoordinate p.1 else -graphComplexCoordinate p.1)
      ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ (graphAngleCoordinate positive plus) p := by
  have hw : ContDiff ℝ ∞ (fun q : Plane × ℝ =>
      if positive then graphComplexCoordinate q.1 else -graphComplexCoordinate q.1) := by
    cases positive
    · exact (graphComplexCoordinate_contDiff.comp contDiff_fst).neg
    · exact graphComplexCoordinate_contDiff.comp contDiff_fst
  have hz : ContDiff ℝ ∞ (fun q : Plane × ℝ =>
      if plus then Real.arctan q.2 else -Real.arctan q.2) := by
    cases plus
    · exact (Real.contDiff_arctan.comp contDiff_snd).neg
    · exact Real.contDiff_arctan.comp contDiff_snd
  exact ((complex_arg_contDiffAt hp).comp p hw.contDiffAt).add hz.contDiffAt
theorem graphAngleCompact_isCompact (positive : Bool) : IsCompact (graphAngleCompact positive) := by
  have hc : Continuous (fun p : Plane × ℝ =>
      (if positive then graphComplexCoordinate p.1 else -graphComplexCoordinate p.1).re) := by
    cases positive <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop [graphComplexCoordinate]
  exact ((isCompact_closedBall (0:Plane × ℝ) 8).inter_right
    (isClosed_le continuous_const continuous_fst.norm)).inter_right
      (isClosed_le continuous_const hc)
theorem graphAngleCompact_slit (positive : Bool) {p : Plane × ℝ}
    (hp : p ∈ graphAngleCompact positive) :
    (if positive then graphComplexCoordinate p.1 else -graphComplexCoordinate p.1)
      ∈ Complex.slitPlane := by
  let w := if positive then graphComplexCoordinate p.1 else -graphComplexCoordinate p.1
  have hn : ‖w‖ = ‖p.1‖ := by
    cases positive <;> simp [w, graphComplexCoordinate_norm]
  have hlo : (1:ℝ)/8 ≤ ‖p.1‖ := hp.1.2
  have hw : w ≠ 0 := norm_pos_iff.mp (by rw [hn]; linarith)
  have hr : 0 ≤ w.re := hp.2
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hi : w.im = 0
  · left
    apply lt_of_le_of_ne hr
    intro he
    apply hw
    apply Complex.ext <;> simp [he.symm, hi]
  · exact Or.inr hi
theorem graphAngleCompact_cover {η : Plane} {z : ℝ}
    (hhi : ‖η‖ ≤ 8) (hz : |z| ≤ 4) (hlo : 1/8 ≤ ‖η‖) :
    ∃ positive : Bool, (η,z) ∈ graphAngleCompact positive := by
  have hmem : (η,z) ∈ closedBall (0:Plane × ℝ) 8 ∩ {p | 1/8 ≤ ‖p.1‖} := by
    refine ⟨?_,hlo⟩
    simp only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    exact ⟨hhi,hz.trans (by norm_num)⟩
  by_cases hr : 0 ≤ (graphComplexCoordinate η).re
  · exact ⟨true,hmem,hr⟩
  · exact ⟨false,hmem,by simpa using (neg_nonneg.mpr (le_of_not_ge hr))⟩
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Filter
open scoped ContDiff Topology
theorem graphAngularPullback_eventually_chart {f : ℝ → ℂ}
    (hp : Function.Periodic f (2*Real.pi)) (positive plus : Bool) (c : ℝ)
    {p : Plane × ℝ} (hη : p.1 ≠ 0) :
    graphAngularPullback f plus c =ᶠ[𝓝 p]
      fun q => f (graphAngleCoordinate positive plus q + (if positive then 0 else Real.pi)+c) := by
  have he : ∀ᶠ q : Plane × ℝ in 𝓝 p, q.1 ≠ 0 :=
    continuousAt_fst.eventually_ne hη
  filter_upwards [he] with q hq
  exact graphAngularPullback_chart hp positive plus c hq
theorem graphAngularPullback_contDiffAt {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2*Real.pi))
    (plus : Bool) (c : ℝ) {p : Plane × ℝ} (hη : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (graphAngularPullback f plus c) p := by
  have hw : graphComplexCoordinate p.1 ≠ 0 := by
    intro he
    apply hη
    apply norm_eq_zero.mp
    rw [← graphComplexCoordinate_norm, he, norm_zero]
  have hs : ∃ positive : Bool,
      (if positive then graphComplexCoordinate p.1 else -graphComplexCoordinate p.1)
        ∈ Complex.slitPlane := by
    by_cases hi : (graphComplexCoordinate p.1).im = 0
    · have hr : (graphComplexCoordinate p.1).re ≠ 0 := by
        intro hr
        exact hw (Complex.ext (by simpa using hr) (by simpa using hi))
      rcases lt_or_gt_of_ne hr with hr | hr
      · exact ⟨false, Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using neg_pos.mpr hr))⟩
      · exact ⟨true, Complex.mem_slitPlane_iff.mpr (Or.inl hr)⟩
    · exact ⟨true, Complex.mem_slitPlane_iff.mpr (Or.inr hi)⟩
  obtain ⟨positive,hs⟩ := hs
  have hg : ContDiffAt ℝ ∞ (fun q => graphAngleCoordinate positive plus q +
      (if positive then 0 else Real.pi)+c) p :=
    ((graphAngleCoordinate_contDiffAt positive plus hs).add contDiffAt_const).add contDiffAt_const
  exact (hf.contDiffAt.comp p hg).congr_of_eventuallyEq
    (graphAngularPullback_eventually_chart hp positive plus c hη)
theorem graph_mixed_composition_scale (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f →
      Function.Periodic f (2*Real.pi) → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ k ≤ n, ∀ θ, ‖iteratedDeriv k f θ‖ ≤ C*D^k) →
      ∀ (plus : Bool) (c : ℝ) (η : Plane) (z : ℝ),
      ‖η‖ ≤ 8 → |z| ≤ 4 → 1/8 ≤ ‖η‖ →
      ‖iteratedFDeriv ℝ n (graphAngularPullback f plus c) (η,z)‖ ≤ A*C*D^n := by
  choose A hA hb using fun positive plus => compact_frechet_composition_scale
    (graphAngleCompact_isCompact positive)
    (fun p hp => graphAngleCoordinate_contDiffAt positive plus (graphAngleCompact_slit positive hp)) n
  let B := max (max (A true true) (A true false)) (max (A false true) (A false false))
  have hAB (positive plus : Bool) : A positive plus ≤ B := by
    cases positive <;> cases plus <;> dsimp [B] <;> order
  refine ⟨B, (hA true true).trans (hAB true true), ?_⟩
  intro f hf hp C D hC hD hbound plus c η z hhi hz hlo
  obtain ⟨positive,hmem⟩ := graphAngleCompact_cover hhi hz hlo
  let shift : ℝ := (if positive then 0 else Real.pi)+c
  let fshift : ℝ → ℂ := fun t => f (t+shift)
  have hfshift : ContDiff ℝ ∞ fshift := hf.comp (contDiff_id.add contDiff_const)
  have hshift : ∀ k ≤ n, ∀ θ, ‖iteratedDeriv k fshift θ‖ ≤ C*D^k := by
    intro k hk θ
    dsimp [fshift]
    rw [iteratedDeriv_comp_add_const]
    exact hbound k hk _
  have he : graphAngularPullback f plus c =ᶠ[𝓝 (η,z)]
      fshift ∘ graphAngleCoordinate positive plus := by
    have hη : η ≠ 0 := norm_pos_iff.mp (by linarith)
    simpa only [fshift,shift,Function.comp_def,add_assoc] using
      graphAngularPullback_eventually_chart hp positive plus c (p := (η,z)) hη
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  exact (hb positive plus fshift hfshift C D hC hD hshift (η,z) hmem).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hAB positive plus) hC)
      (pow_nonneg (zero_le_one.trans hD) _))
end PlanarFalconer
end OAI
end

theorem _falc_cut_2_proved : FalcCut2 := {
  t0 := OAI.Falconer.CapAvailable.mono
  t1 := OAI.Falconer.CapAvailable.pullback
  t2 := OAI.Falconer.CapAvailable.restrict
  t3 := OAI.Falconer.capAvailable_half_integer
  t4 := OAI.Falconer.centeredUnitCube_norm_bound
  t5 := OAI.Falconer.choose_projected_frostman
  t6 := OAI.Falconer.compact_projected_support
  t7 := OAI.Falconer.compact_projection_into_unitCube
  t8 := OAI.Falconer.coordinate_norm_le_card_mul
  t9 := OAI.Falconer.dilated_projected_frostman
  t10 := OAI.Falconer.euclideanColumnEquiv_symm_apply
  t11 := OAI.Falconer.euclideanColumnMatrix_gram
  t12 := OAI.Falconer.euclideanColumnMatrix_gram_sqrt
  t13 := OAI.Falconer.euclidean_riesz_potential_uniform_bound
  t14 := OAI.Falconer.eventually_radius_factor_absorbed
  t15 := OAI.Falconer.exists_contractive_dilation
  t16 := OAI.Falconer.exists_incidence_absorption_parameters
  t17 := OAI.Falconer.gaussianDirectionBand_measurable
  t18 := OAI.Falconer.gaussianDirectionMass_measurable
  t19 := OAI.Falconer.gaussianDirectionSliceMeasure_finite
  t20 := OAI.Falconer.gaussianDirectionSlice_close_identity
  t21 := OAI.Falconer.gaussianPointBand_integrated_mass
  t22 := OAI.Falconer.gaussianPointBand_measurable
  t23 := OAI.Falconer.gaussianPointBand_pair_difference
  t24 := OAI.Falconer.gaussianPointBand_parameter_measure
  t25 := OAI.Falconer.gaussianRowMap_adjoint_basis
  t26 := OAI.Falconer.gaussianRowMap_apply
  t27 := OAI.Falconer.gaussianRowMap_norm_le_of_bands
  t28 := OAI.Falconer.gaussianRows_pair_band_chart
  t29 := OAI.Falconer.gaussianRows_probability
  t30 := OAI.Falconer.gaussianRows_vector_band
  t31 := OAI.Falconer.gaussianVectorBandConstant_pos
  t32 := OAI.Falconer.gaussian_band_normalization
  t33 := OAI.Falconer.gaussian_direction_close_average
  t34 := OAI.Falconer.gaussian_direction_mass_second_moment
  t35 := OAI.Falconer.gaussian_pair_kernel_factor
  t36 := OAI.Falconer.gaussian_projected_energy_finite_ae
  t37 := OAI.Falconer.gaussian_squared_band_normalization
  t38 := OAI.Falconer.gramSchmidt_measurable
  t39 := OAI.Falconer.gram_volume_eq_residual_product
  t40 := OAI.Falconer.incidence_block_scale_choice
  t41 := OAI.Falconer.incidence_marginal_lower_bounds
  t42 := OAI.Falconer.map_smul_linear
  t43 := OAI.Falconer.measurable_normalized_vector
  t44 := OAI.Falconer.mem_zoomPairSet
  t45 := OAI.Falconer.noAtoms_of_frostman
  t46 := OAI.Falconer.normalizedSliceLaw_ae
  t47 := OAI.Falconer.normalizedSliceLaw_apply
  t48 := OAI.Falconer.normalizedSliceLaw_bound
  t49 := OAI.Falconer.normalizedSliceLaw_incidence_lower
  t50 := OAI.Falconer.normalized_direction_slab
  t51 := OAI.Falconer.normalized_projected_frostman
  t52 := OAI.Falconer.originalRadialSphereLaw_apply
  t53 := OAI.Falconer.originalRadialSphereLaw_finite
  t54 := OAI.Falconer.originalRadialSphereLaw_mass_le
  t55 := OAI.Falconer.original_block_incidence
  t56 := OAI.Falconer.original_weak_costs
  t57 := OAI.Falconer.pi_measure_le_of_coordinate_sections
  t58 := OAI.Falconer.positive_incidence_marginals
  t59 := OAI.Falconer.projected_compact_pieces
  t60 := OAI.Falconer.projected_direction_lower_of_dist
  t61 := OAI.Falconer.projected_supports_disjoint
  t62 := OAI.Falconer.pullback_affine_slab
  t63 := OAI.Falconer.radialCollisionMass_measurable
  t64 := OAI.Falconer.radialTupleBad_measurable
  t65 := OAI.Falconer.radialZoom_ball_apply
  t66 := OAI.Falconer.radialZoom_frostman_bound
  t67 := OAI.Falconer.radialZoom_full_frostman
  t68 := OAI.Falconer.radialZoom_norm
  t69 := OAI.Falconer.radialZoom_sub
  t70 := OAI.Falconer.radialZoom_zero_slab
  t71 := OAI.Falconer.radial_bad_tuple_mass
  t72 := OAI.Falconer.radial_collision_original_pin_fubini
  t73 := OAI.Falconer.radial_collision_zoom
  t74 := OAI.Falconer.radial_good_tuple_gram
  t75 := OAI.Falconer.regularized_pair_potential
  t76 := OAI.Falconer.rieszEnergyOn_lt_top_of_frostman
  t77 := OAI.Falconer.small_residual_fixed_slab
  t78 := OAI.Falconer.troublesomePair_measurable
  t79 := OAI.Falconer.zoomPairSet_measurable
  t80 := OAI.PlanarFalconer.ActualClassFamily.discarded
  t81 := OAI.PlanarFalconer.ActualClassFamily.profiles
  t82 := OAI.PlanarFalconer.AngularDifferentialExpr.apply_tsupport
  t83 := OAI.PlanarFalconer.AngularDifferentialExpr.cost_nonneg
  t84 := OAI.PlanarFalconer.AngularDifferentialExpr.derivative_bound_of_order_le
  t85 := OAI.PlanarFalconer.AngularDifferentialExpr.smooth_iteratedDeriv
  t86 := OAI.PlanarFalconer.DyadicSquare.biUnion_descendants
  t87 := OAI.PlanarFalconer.DyadicSquare.descendant_side_at_depth
  t88 := OAI.PlanarFalconer.DyadicSquare.dist_center_le_three_quarters
  t89 := OAI.PlanarFalconer.DyadicSquare.normalized_mass_split
  t90 := OAI.PlanarFalconer.PositiveDistanceData.absorbedInverseCoefficient_norm
  t91 := OAI.PlanarFalconer.PositiveDistanceData.ae_cellPair_mem
  t92 := OAI.PlanarFalconer.PositiveDistanceData.cellPair_finite
  t93 := OAI.PlanarFalconer.PositiveDistanceData.coincidence_four_point
  t94 := OAI.PlanarFalconer.PositiveDistanceData.distance_apply
  t95 := OAI.PlanarFalconer.PositiveDistanceData.distance_collision
  t96 := OAI.PlanarFalconer.PositiveDistanceData.distance_finite
  t97 := OAI.PlanarFalconer.PositiveDistanceData.inverseEndpointSymbol_measurable
  t98 := OAI.PlanarFalconer.PositiveDistanceData.inverseEndpointSymbol_norm
  t99 := OAI.PlanarFalconer.PositiveDistanceData.lintegral_drop_extra_restriction
  t100 := OAI.PlanarFalconer.PositiveDistanceData.measurable_good
  t101 := OAI.PlanarFalconer.PositiveDistanceData.measurable_spatialWeight
  t102 := OAI.PlanarFalconer.PositiveDistanceData.normalizedHighShellKernel_measurable
  t103 := OAI.PlanarFalconer.PositiveDistanceData.pair_finite
  t104 := OAI.PlanarFalconer.PositiveDistanceData.separated_distance_ratio
  t105 := OAI.PlanarFalconer.PositiveDistanceData.spatialWeight_le_one
  t106 := OAI.PlanarFalconer.PositiveDistanceData.spatialWeight_nonneg
  t107 := OAI.PlanarFalconer.PositiveDistanceData.stronglySeparated_of_unit
  t108 := OAI.PlanarFalconer.PositiveDistanceData.uniform_normalized_high_shell_error
  t109 := OAI.PlanarFalconer.PositiveDistanceData.weightedDistance_fourier
  t110 := OAI.PlanarFalconer.PositiveDistanceData.weightedDistance_isFinite
  t111 := OAI.PlanarFalconer.PositiveDistanceData.weightedDistance_lower
  t112 := OAI.PlanarFalconer.PositiveDistanceData.weightedPair_le
  t113 := OAI.PlanarFalconer.RootShellData.uniform_outer_equation21
  t114 := OAI.PlanarFalconer.actualClassMeasure_carry
  t115 := OAI.PlanarFalconer.actual_class_family
  t116 := OAI.PlanarFalconer.actual_far_stationary_slack
  t117 := OAI.PlanarFalconer.ae_retainedAngularFailure_bound
  t118 := OAI.PlanarFalconer.angularTransportIterate_contDiff
  t119 := OAI.PlanarFalconer.angularTransportIterate_scaled_bound
  t120 := OAI.PlanarFalconer.angularTransportIterate_support
  t121 := OAI.PlanarFalconer.angular_nonstationary_scale_uniform
  t122 := OAI.PlanarFalconer.bounded_shell_integrable
  t123 := OAI.PlanarFalconer.charFun_weighted_sum
  t124 := OAI.PlanarFalconer.circleAngularBin_bounds
  t125 := OAI.PlanarFalconer.circleAngularBin_comp
  t126 := OAI.PlanarFalconer.circleAngularBin_partition
  t127 := OAI.PlanarFalconer.circle_pair_integral
  t128 := OAI.PlanarFalconer.compact_finite_spatial_integrable
  t129 := OAI.PlanarFalconer.compact_multiplier_uniform_derivatives
  t130 := OAI.PlanarFalconer.complex_iteratedDeriv_conj
  t131 := OAI.PlanarFalconer.complex_mul_derivative_scale
  t132 := OAI.PlanarFalconer.complex_product_derivative_bound
  t133 := OAI.PlanarFalconer.continuous_coefficient_shell_square
  t134 := OAI.PlanarFalconer.continuous_shell_mixture_bound
  t135 := OAI.PlanarFalconer.directStationaryExpr_apply
  t136 := OAI.PlanarFalconer.directStationaryExpr_order
  t137 := OAI.PlanarFalconer.dyadic_power_real
  t138 := OAI.PlanarFalconer.dyadic_shell_le_radial_energy
  t139 := OAI.PlanarFalconer.endpoint_direction_dist_le
  t140 := OAI.PlanarFalconer.extendedStationaryInverse_contDiff
  t141 := OAI.PlanarFalconer.far_bump_frequency
  t142 := OAI.PlanarFalconer.finite_angular_square_radial
  t143 := OAI.PlanarFalconer.finite_sum_square_integrable
  t144 := OAI.PlanarFalconer.finite_weighted_shell_square
  t145 := OAI.PlanarFalconer.fourier_energy_even
  t146 := OAI.PlanarFalconer.fullCircleStationaryExpansion_operators
  t147 := OAI.PlanarFalconer.graphAlgebraicDirection_contDiffAt
  t148 := OAI.PlanarFalconer.graphAngularPullback_contDiffAt
  t149 := OAI.PlanarFalconer.graphAngularScale_cap_inactive
  t150 := OAI.PlanarFalconer.graphAngularScale_pos
  t151 := OAI.PlanarFalconer.graphConeCutoff_contDiff
  t152 := OAI.PlanarFalconer.graphConeCutoff_forward
  t153 := OAI.PlanarFalconer.graphFourKernel_measurable
  t154 := OAI.PlanarFalconer.graphFourKernel_phase_minus
  t155 := OAI.PlanarFalconer.graphFourKernel_phase_plus
  t156 := OAI.PlanarFalconer.graphFourKernel_spatial_chart
  t157 := OAI.PlanarFalconer.graphFourKernel_spatial_integrable
  t158 := OAI.PlanarFalconer.graphFourKernel_transport_integrable
  t159 := OAI.PlanarFalconer.graphFourKernel_weight_ne_zero
  t160 := OAI.PlanarFalconer.graphOriginalKernel_integrable
  t161 := OAI.PlanarFalconer.graphOriginalKernel_measurable
  t162 := OAI.PlanarFalconer.graphOriginalKernel_norm_le
  t163 := OAI.PlanarFalconer.graphOriginalKernel_spatial_swap
  t164 := OAI.PlanarFalconer.graphPlaneAngle_eq_arg
  t165 := OAI.PlanarFalconer.graphPlaneSlit_ae_eq_univ
  t166 := OAI.PlanarFalconer.graphProductWeight_continuous
  t167 := OAI.PlanarFalconer.graphProductWeight_norm_le
  t168 := OAI.PlanarFalconer.graphProductWeight_partition
  t169 := OAI.PlanarFalconer.graphRotatedDistanceWeight_continuous
  t170 := OAI.PlanarFalconer.graphRotatedDistanceWeight_norm_le
  t171 := OAI.PlanarFalconer.graphSignMinus_contDiff
  t172 := OAI.PlanarFalconer.graphSignPartition_bounds
  t173 := OAI.PlanarFalconer.graphSignPlus_contDiff
  t174 := OAI.PlanarFalconer.graphSourceWeight_continuous
  t175 := OAI.PlanarFalconer.graphSourceWeight_norm_le
  t176 := OAI.PlanarFalconer.graphSourceWeight_parameter
  t177 := OAI.PlanarFalconer.graphUncappedAngularScale_pos
  t178 := OAI.PlanarFalconer.graph_chart_endpoints
  t179 := OAI.PlanarFalconer.graph_directions_sum
  t180 := OAI.PlanarFalconer.graph_directions_sum_norm
  t181 := OAI.PlanarFalconer.graph_mixed_composition_scale
  t182 := OAI.PlanarFalconer.graph_parameter_bound
  t183 := OAI.PlanarFalconer.graph_phase_affine
  t184 := OAI.PlanarFalconer.high_shell_energy_prefactor
  t185 := OAI.PlanarFalconer.high_shell_error_power
  t186 := OAI.PlanarFalconer.high_shell_radial_inverse
  t187 := OAI.PlanarFalconer.high_shell_radial_sqrt
  t188 := OAI.PlanarFalconer.inactive_bin_scale_slack
  t189 := OAI.PlanarFalconer.inactive_bin_sine_separation
  t190 := OAI.PlanarFalconer.inactive_rotated_complement
  t191 := OAI.PlanarFalconer.inheritedCircleSymbol_continuous
  t192 := OAI.PlanarFalconer.inheritedCircleSymbol_norm_le
  t193 := OAI.PlanarFalconer.integrable_list_sum
  t194 := OAI.PlanarFalconer.integrable_norm_square_bounded
  t195 := OAI.PlanarFalconer.integral_list_sum
  t196 := OAI.PlanarFalconer.inverseLeibnizTerms_budget
  t197 := OAI.PlanarFalconer.list_sum_measurable_bounded
  t198 := OAI.PlanarFalconer.list_weighted_shell_square
  t199 := OAI.PlanarFalconer.masked_totalVariation_bound
  t200 := OAI.PlanarFalconer.measurableSet_radialFailure
  t201 := OAI.PlanarFalconer.measurableSet_retainedAngularFailure
  t202 := OAI.PlanarFalconer.measurable_inheritedCircleSymbol
  t203 := OAI.PlanarFalconer.measurable_positiveDistanceGoodSet
  t204 := OAI.PlanarFalconer.measurable_rotatedBinSelection
  t205 := OAI.PlanarFalconer.measurable_sourceConeCircle
  t206 := OAI.PlanarFalconer.measurable_sourceDistanceKernel
  t207 := OAI.PlanarFalconer.measurable_sourceRadialUnit_joint
  t208 := OAI.PlanarFalconer.outerDescriptorList_card
  t209 := OAI.PlanarFalconer.outerDescriptorList_half
  t210 := OAI.PlanarFalconer.outerEndpointMask_radial_swap
  t211 := OAI.PlanarFalconer.outerEntry_le
  t212 := OAI.PlanarFalconer.outerEntry_spec
  t213 := OAI.PlanarFalconer.pair_assignment_endpoint_budget
  t214 := OAI.PlanarFalconer.parent_retained_energy_error_le
  t215 := OAI.PlanarFalconer.periodicAngularBin_contDiff
  t216 := OAI.PlanarFalconer.periodicAngularBin_periodic
  t217 := OAI.PlanarFalconer.positive_distance_volume_of_weighted_ac
  t218 := OAI.PlanarFalconer.quarterTurn_smul
  t219 := OAI.PlanarFalconer.radial_failure_mass_le
  t220 := OAI.PlanarFalconer.removed_pushforward_mass_le
  t221 := OAI.PlanarFalconer.restoredTwoRootCandidate_eq_sum
  t222 := OAI.PlanarFalconer.restoredTwoRootCandidate_finite
  t223 := fun Q₀ Q₁ hQ₀ hQ₁ μ ν _ m₁ m₂ N B₁ B₂ lam sig kap β _ _ => by convert OAI.PlanarFalconer.restoredTwoRootCandidate_totalVariation Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β
  t224 := OAI.PlanarFalconer.restoredTwoRootMask_on_pair
  t225 := OAI.PlanarFalconer.root_assignment_budgets
  t226 := OAI.PlanarFalconer.rotatedBinSelection_norm_le
  t227 := OAI.PlanarFalconer.scaledAngularTransportCost_nonneg
  t228 := OAI.PlanarFalconer.selectedAngularBins_scale_derivatives
  t229 := OAI.PlanarFalconer.selectedBinAmplitude_contDiff
  t230 := OAI.PlanarFalconer.selectedBinAmplitude_derivatives
  t231 := OAI.PlanarFalconer.separatedSpatialDistanceForm
  t232 := OAI.PlanarFalconer.shellEnergy_eq_twice_positive
  t233 := OAI.PlanarFalconer.shellEnergy_weighted_sum_uniform
  t234 := OAI.PlanarFalconer.shell_multiplier_square
  t235 := OAI.PlanarFalconer.shell_square_approximation
  t236 := OAI.PlanarFalconer.sourceAngularShellMeasure_ae_nonzero
  t237 := OAI.PlanarFalconer.sourceAngularShellMeasure_integral
  t238 := OAI.PlanarFalconer.sourceAngularTransform_norm_le
  t239 := OAI.PlanarFalconer.sourceAngularTransform_split
  t240 := OAI.PlanarFalconer.sourceArcLength_integral_period
  t241 := OAI.PlanarFalconer.sourceCellwiseDistanceF_kernel_bound
  t242 := OAI.PlanarFalconer.sourceConeCircle_angular_contDiff
  t243 := OAI.PlanarFalconer.sourceConeCircle_norm_le
  t244 := OAI.PlanarFalconer.sourceDirection_add_arctan
  t245 := OAI.PlanarFalconer.sourceDirection_sub_arctan
  t246 := OAI.PlanarFalconer.sourceDistanceF_norm_le
  t247 := OAI.PlanarFalconer.sourceDistanceKernel_norm_le
  t248 := OAI.PlanarFalconer.sourceDistanceKernel_rotated_bins
  t249 := OAI.PlanarFalconer.sourceParentHF_finite_eq
  t250 := OAI.PlanarFalconer.sourceParentInactiveSelection_measurable
  t251 := OAI.PlanarFalconer.sourceParentInactiveSelection_norm_le
  t252 := OAI.PlanarFalconer.sourcePlaneWave_continuous
  t253 := OAI.PlanarFalconer.sourcePlaneWave_norm
  t254 := OAI.PlanarFalconer.sourcePlaneWave_sub
  t255 := OAI.PlanarFalconer.sourceRadialSquareEnergy_complex
  t256 := OAI.PlanarFalconer.sourceSmoothingLevels_pos
  t257 := OAI.PlanarFalconer.sourceSymbolScale_one_le
  t258 := OAI.PlanarFalconer.source_root_sigma_small
  t259 := OAI.PlanarFalconer.spatialPhasedDistanceF_joint_measurable
  t260 := OAI.PlanarFalconer.spatialPhasedSymbol_measurable
  t261 := OAI.PlanarFalconer.spatialPhasedSymbol_norm
  t262 := OAI.PlanarFalconer.spatialPhased_inherited
  t263 := OAI.PlanarFalconer.stationaryAmplitude_contDiff
  t264 := OAI.PlanarFalconer.stationaryWeight_contDiff
  t265 := OAI.PlanarFalconer.twoRootClassCoefficient_sum_le_one
  t266 := OAI.PlanarFalconer.twoRootClassMeasure_isFinite
  t267 := OAI.PlanarFalconer.uniform_actual_pair_derivatives
  t268 := OAI.PlanarFalconer.uniform_actual_symbol_derivatives
  t269 := OAI.PlanarFalconer.uniform_actual_symbol_derivatives_upto
  t270 := OAI.PlanarFalconer.uniform_actual_two_point_stationary
  t271 := OAI.PlanarFalconer.uniform_descriptorAngleMask_support
  t272 := OAI.PlanarFalconer.uniform_inheritedMaskProduct_support
  t273 := OAI.PlanarFalconer.uniform_minimal_inverseLeibniz_subpower
  t274 := OAI.PlanarFalconer.uniform_parent_cell_geometry_frequency
  t275 := OAI.PlanarFalconer.weightedDistance_finite
  t276 := OAI.PlanarFalconer.weightedProductInput_finite
}
end

theorem OMA.solution : OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro _c0 _c1; exact @_falc_cut_2_proved _c0 _c1
