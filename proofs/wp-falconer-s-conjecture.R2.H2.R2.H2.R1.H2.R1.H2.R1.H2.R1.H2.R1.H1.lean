import OMAReductions.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/MeasureTheory/Falconer (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 proof block B05 H1: F07)
-/
section
open scoped Classical BigOperators
variable [_c0 : FalcCut0] [_c1 : FalcCut1] [_c2 : FalcCut2] [_c3 : FalcCut3] [_c4 : FalcCut4]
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
namespace OAI.Falconer.DyadicCube
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem card_occupiedPaths_le : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (n : ℕ), (Q.occupiedPaths μ n).card ≤ (2 : ℕ) ^ (d * n) := _c0.t0
end OAI.Falconer.DyadicCube
namespace OAI.Falconer.DyadicCube
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem measurable : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), MeasurableSet Q.carrier := _c0.t3
end OAI.Falconer.DyadicCube
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem independentAngularEnergy_nonneg : ∀ {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ) (U V : ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), (0 : ℝ) ≤ OAI.Falconer.independentAngularEnergy a v Ψ U V := _c0.t85
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem perpendicularPart_direction_error : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w z : E}, ‖w‖ = (1 : ℝ) → ‖z‖ = (1 : ℝ) → ∀ (v : E), ‖OAI.Falconer.perpendicularPart w v - OAI.Falconer.perpendicularPart z v‖ ≤ (2 : ℝ) * ‖w - z‖ * ‖v‖ := _c0.t102
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem perpendicularPart_sub : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (w u v : E), OAI.Falconer.perpendicularPart w (u - v) = OAI.Falconer.perpendicularPart w u - OAI.Falconer.perpendicularPart w v := _c0.t104
end OAI.Falconer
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
theorem dyadic_rpow_change_base : ∀ {N : ℕ}, (0 : ℕ) < N → ∀ (x : ℝ), ((2 : ℝ) ^ N) ^ (x / (↑N : ℝ)) = (2 : ℝ) ^ x := _c1.t13
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem exists_assembly_entry : ∀ (A : Fin (2 : ℕ) → ℕ → ℝ) (N Q : ℕ) {d χ β ε : ℝ}, (0 : ℝ) < d → (0 : ℝ) < χ → (0 : ℝ) < β → (0 : ℝ) ≤ ε → β + ε < χ / (4 : ℝ) → (0 : ℕ) < N → (2 : ℝ) * d ≤ β * (↑N : ℝ) → (0 : ℕ) < Q → (4 : ℕ) * Q ≤ N → (∀ (i : Fin (2 : ℕ)), A i (0 : ℕ) = (0 : ℝ)) → (∀ (i : Fin (2 : ℕ)), ∀ n ≤ N, χ * (↑n : ℝ) / (↑N : ℝ) - ε ≤ A i n) → (∀ (i : Fin (2 : ℕ)) (m n : ℕ), m ≤ N → n ≤ N → |A i n - A i m| ≤ d * |(↑n : ℝ) - (↑m : ℝ)| / (↑N : ℝ)) → ∃ c < N, β * (↑N : ℝ) / ((2 : ℝ) * d) ≤ (↑c : ℝ) ∧ (↑c : ℝ) < (↑N : ℝ) / (4 : ℝ) ∧ c + Q ≤ N ∧ (∀ (i : Fin (2 : ℕ)) (n : ℕ), c ≤ n → n ≤ N → β - d / (↑N : ℝ) ≤ A i n) ∧ Min.min (OAI.PlanarFalconer.height (A (0 : Fin (2 : ℕ))) (0 : ℕ) c) (OAI.PlanarFalconer.height (A (1 : Fin (2 : ℕ))) (0 : ℕ) c) ≤ β + ε ∧ (∀ (i : Fin (2 : ℕ)), (2 : ℝ) * β - (2 : ℝ) * d / (↑N : ℝ) ≤ OAI.PlanarFalconer.potential (A i) c N Q) ∧ -A (0 : Fin (2 : ℕ)) c - A (1 : Fin (2 : ℕ)) c + Min.min (OAI.PlanarFalconer.height (A (0 : Fin (2 : ℕ))) (0 : ℕ) c) (OAI.PlanarFalconer.height (A (1 : Fin (2 : ℕ))) (0 : ℕ) c) + ((2 : ℝ) * A (0 : Fin (2 : ℕ)) c - OAI.PlanarFalconer.potential (A (0 : Fin (2 : ℕ))) c N Q + ((2 : ℝ) * A (1 : Fin (2 : ℕ)) c - OAI.PlanarFalconer.potential (A (1 : Fin (2 : ℕ))) c N Q)) / (2 : ℝ) ≤ -β + ε + (2 : ℝ) * d / (↑N : ℝ) := _c1.t14
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalizedGaussianLebesgue_eq_standard : ∀ {d : ℕ}, OAI.Falconer.normalizedGaussianLebesgue d = ProbabilityTheory.stdGaussian (OAI.Falconer.Space d) := _c1.t41
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem perpendicularPart_smul : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (w v : E) (a : ℝ), OAI.Falconer.perpendicularPart w (a • v) = a • OAI.Falconer.perpendicularPart w v := _c1.t46
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sphere_integral_rotation : ∀ {d : ℕ} (e : OAI.Falconer.Space d ≃ₗᵢ[ℝ] OAI.Falconer.Space d) (f : (↑(OAI.Falconer.Sphere d) : Type) → ℂ), ∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), f (OAI.Falconer.sphereMap e w) ∂OAI.Falconer.sphereMeasure d = ∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), f w ∂OAI.Falconer.sphereMeasure d := _c1.t53
end OAI.Falconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem fixed_linear_subpower : ∀ (C : ℝ), (0 : ℝ) ≤ C → ∀ {e : ℝ}, (0 : ℝ) < e → ∃ (N₀ : ℕ), ∀ N ≥ N₀, C * ((1 : ℝ) + (2 : ℝ) * (↑N : ℝ)) ≤ ((2 : ℝ) ^ N) ^ e := _c1.t110
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem intervalMin_attained : ∀ (A : ℕ → ℝ) {a t : ℕ}, a ≤ t → ∃ (i : ℕ), a ≤ i ∧ i ≤ t ∧ OAI.PlanarFalconer.intervalMin A a t = A i := _c1.t125
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem potential_near_final : ∀ (A : ℕ → ℝ) {a t f Q : ℕ} {e : ℝ}, (0 : ℕ) < Q → a + Q ≤ t → a ≤ f → f ≤ t → (∀ (i : ℕ), a ≤ i → i ≤ t → i ≤ f + Q → f ≤ i + Q → A i ≤ A f + e) → OAI.PlanarFalconer.potential A a t Q ≤ (2 : ℝ) * A f + (2 : ℝ) * e := _c1.t159
end OAI.PlanarFalconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem coordinate_norm_le_card_mul : ∀ {h : ℕ} (x : OAI.Falconer.Space h) {r : ℝ}, (∀ (i : Fin h), |x.ofLp i| ≤ r) → ‖x‖ ≤ (↑h : ℝ) * r := _c2.t8
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gaussianDirectionBand_measurable : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (r : ℝ), MeasurableSet (OAI.Falconer.gaussianDirectionBand A r) := _c2.t17
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gaussianPointBand_integrated_mass : ∀ {d h : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.SFinite μ] (A : Fin h → OAI.Falconer.Space d) {r : ℝ}, (0 : ℝ) ≤ r → ∫⁻ (z : OAI.Falconer.Space h), (μ : Set (OAI.Falconer.Space d) → ENNReal) (OAI.Falconer.gaussianPointBand A z r) = ENNReal.ofReal (((2 : ℝ) * r) ^ h) * (μ : Set (OAI.Falconer.Space d) → ENNReal) Set.univ := _c2.t21
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gaussianPointBand_measurable : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (z : OAI.Falconer.Space h) (r : ℝ), MeasurableSet (OAI.Falconer.gaussianPointBand A z r) := _c2.t22
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gaussianPointBand_pair_difference : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (z : OAI.Falconer.Space h) {r : ℝ} {x y : OAI.Falconer.Space d}, x ∈ OAI.Falconer.gaussianPointBand A z r → y ∈ OAI.Falconer.gaussianPointBand A z r → ∀ (i : Fin h), |Inner.inner ℝ (x - y) (A i)| ≤ (2 : ℝ) * r := _c2.t23
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gaussianPointBand_parameter_measure : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (x : OAI.Falconer.Space d) {r : ℝ}, (0 : ℝ) ≤ r → (MeasureTheory.MeasureSpace.volume : Set (OAI.Falconer.Space h) → ENNReal) {z : OAI.Falconer.Space h | x ∈ OAI.Falconer.gaussianPointBand A z r} = ENNReal.ofReal (((2 : ℝ) * r) ^ h) := _c2.t24
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gaussianRowMap_adjoint_basis : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (i : Fin h), ((ContinuousLinearMap.adjoint : (OAI.Falconer.Space d →L[ℝ] OAI.Falconer.Space h) → OAI.Falconer.Space h →L[ℝ] OAI.Falconer.Space d) (OAI.Falconer.gaussianRowMap A) : OAI.Falconer.Space h → OAI.Falconer.Space d) ((EuclideanSpace.basisFun (Fin h) ℝ : Fin h → EuclideanSpace ℝ (Fin h)) i) = A i := _c2.t25
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gaussianRowMap_norm_le_of_bands : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (x : OAI.Falconer.Space d) {r : ℝ}, (∀ (i : Fin h), |Inner.inner ℝ x (A i)| ≤ r) → ‖(OAI.Falconer.gaussianRowMap A : OAI.Falconer.Space d → OAI.Falconer.Space h) x‖ ≤ (↑h : ℝ) * r := _c2.t27
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gaussianRows_vector_band : ∀ {d h : ℕ} (z : OAI.Falconer.Space d) {r : ℝ}, (0 : ℝ) < r → (OAI.Falconer.gaussianRows d h : Set (Fin h → OAI.Falconer.Space d) → ENNReal) {A : Fin h → OAI.Falconer.Space d | ∀ (i : Fin h), |Inner.inner ℝ z (A i)| ≤ r} ≤ ENNReal.ofReal ((OAI.Falconer.gaussianVectorBandConstant * r / (‖z‖ + r)) ^ h) := _c2.t30
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gaussianVectorBandConstant_pos : (0 : ℝ) < OAI.Falconer.gaussianVectorBandConstant := _c2.t31
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gaussian_band_normalization : ∀ {h : ℕ} {r C : ℝ}, (0 : ℝ) < r → (0 : ℝ) ≤ C → ENNReal.ofReal (r ^ (-(↑h : ℝ))) * ENNReal.ofReal ((C * r) ^ h) = ENNReal.ofReal (C ^ h) := _c2.t32
end OAI.Falconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceAngularShellMeasure_integral : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (v : ℝ) {Ψ : ℝ → ℝ}, Measurable Ψ → (∀ (t : ℝ), (0 : ℝ) ≤ Ψ t) → (∀ t ≤ (0 : ℝ), Ψ t = (0 : ℝ)) → ∀ (f : ℝ → E), ∫ (r : ℝ), f r ∂OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ = ((2 : ℝ) ^ v)⁻¹ • ∫ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) • f r := _c2.t237
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceSmoothingLevels_pos : ∀ {sig kap : ℝ}, (0 : ℝ) < sig → (0 : ℝ) < kap → (0 : ℕ) < OAI.PlanarFalconer.sourceSmoothingLevels sig kap := _c2.t256
end OAI.PlanarFalconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem ambient_mask_product_derivatives : ∀ {E : Type 0} {A : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedCommRing A] [inst_3 : NormedAlgebra ℝ A] [NormOneClass A] [DecidableEq ι] (S : Finset ι) (f : ι → E → A) {D : ℝ}, (0 : ℝ) ≤ D → ∀ (K : ℕ) (x : E), (∀ i ∈ S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i)) → (∀ i ∈ S, ∀ k ≤ K, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ D ^ k) → ∀ k ≤ K, ‖iteratedFDeriv ℝ k (fun (z : E) => ∏ i ∈ S, f i z) x‖ ≤ ((↑S.card : ℝ) * D) ^ k := _c3.t10
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem ambient_symbol_rotated_chart_budget : ∀ (n K : ℕ), ∃ (H : ℝ), (0 : ℝ) ≤ H ∧ ∀ (B : OAI.Falconer.Space (n + (2 : ℕ)) → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B → ∀ (C D : ℝ), (0 : ℝ) ≤ C → (1 : ℝ) ≤ D → (∀ j ≤ K, ∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), ‖iteratedFDeriv ℝ j B (↑w : OAI.Falconer.Space (n + (2 : ℕ)))‖ ≤ C * D ^ j) → ∀ (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (y : OAI.Falconer.Space n), ‖y‖ ≤ (1 : ℝ) → ∀ u ∈ Set.Icc (-1 : ℝ) (1 : ℝ), ∀ k ≤ K, ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => B (↑w : OAI.Falconer.Space (n + (2 : ℕ)))) y) u‖ ≤ H * C * D ^ k := _c3.t12
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorAmbientProduct_contDiff : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (x : OAI.Falconer.Space d), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.descriptorAmbientProduct Q ρ m N σ J i B S x) := _c3.t30
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorAmbientProduct_measurable : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), Measurable (Function.uncurry (OAI.Falconer.descriptorAmbientProduct Q ρ m N σ J i B S)) := _c3.t31
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorAmbientProduct_sphere : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.descriptorAmbientProduct Q ρ m N σ J i B S x (↑w : OAI.Falconer.Space d) = OAI.Falconer.descriptorProduct Q ρ m N σ J i B S x w := _c3.t32
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorJetProduct_support : ∀ {d : ℕ} {ι : Type 0} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (k : ι → ℕ) (v : (j : ι) → (↑(OAI.Falconer.Sphere d) : Type) → Fin (k j) → OAI.Falconer.Space d) (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.descriptorJetProduct Q ρ m N σ J i F b S k v x w ≠ (0 : ℂ) → ∀ j ∈ F, (x, w) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J (i + (1 : ℕ)) (b j) := _c3.t38
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorProduct_bounds : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ B, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → ∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), (0 : ℝ) ≤ OAI.Falconer.descriptorProduct Q ρ m N σ J i B S x w ∧ OAI.Falconer.descriptorProduct Q ρ m N σ J i B S x w ≤ (1 : ℝ) := _c3.t41
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem endpointTransform_norm_le : ∀ {d : ℕ} (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] {M C : ℝ}, (0 : ℝ) < M → ∀ (b : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b x w‖ ≤ C) → ∀ (r : ℝ) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖OAI.Falconer.endpointTransform ρ M b r w‖ ≤ C * ρ.real Set.univ / M := _c3.t51
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem independentAngularIntegrand_integrable : ∀ {d : ℕ} (v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (U V : ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable U → Measurable V → ∀ {C D : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ D → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖U z‖ ≤ C) → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖V z‖ ≤ D) → MeasureTheory.Integrable (fun (r : ℝ) => OAI.Falconer.sphereMoment U r * OAI.Falconer.sphereMoment V r) (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ) := _c3.t58
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem iteratedDirectionalLaplacian_vertical : ∀ {P : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace ℝ P] {n : ℕ} {F : P × OAI.Falconer.Space n → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F → ∀ (j : ℕ) (p : P) (x : OAI.Falconer.Space n), (OAI.Falconer.directionalLaplacian (OAI.Falconer.verticalDirections n))^[j] F (p, x) = Laplacian.laplacian^[j] (fun (y : OAI.Falconer.Space n) => F (p, y)) x := _c3.t60
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem measurable_endpointTransform : ∀ {d : ℕ} (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (M : ℝ) (b : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b) → Measurable fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.endpointTransform ρ M b z.1 z.2 := _c3.t61
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem policy_descriptor_valid : ∀ (A : ℕ → ℝ) {N q a t : ℕ}, (0 : ℕ) < q → t ≤ N → ∀ {b : OAI.PlanarFalconer.PolicyDescriptor}, b ∈ OAI.PlanarFalconer.policyDescriptorList A N q a t → OAI.Falconer.descriptorValid N b := _c3.t67
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem real_integral_product_sq_le : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) (f g : X → ℝ), MeasureTheory.Integrable (fun (x : X) => f x ^ (2 : ℕ)) μ → MeasureTheory.Integrable (fun (x : X) => g x ^ (2 : ℕ)) μ → MeasureTheory.Integrable (fun (x : X) => f x * g x) μ → (∫ (x : X), f x * g x ∂μ) ^ (2 : ℕ) ≤ (∫ (x : X), f x ^ (2 : ℕ) ∂μ) * ∫ (x : X), g x ^ (2 : ℕ) ∂μ := _c3.t72
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem rotatedChartCurve_contDiff : ∀ {n : ℕ} (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (y : OAI.Falconer.Space n), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartCurve e y) := _c3.t73
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_descriptorProduct_core : ∀ {d : ℕ} {σ : ℝ}, (0 : ℝ) < σ → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor), (∀ b ∈ B, OAI.Falconer.descriptorValid N b) → ∀ (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ B, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → ∀ (i : ℕ), ∀ x ∈ Q.carrier, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ B, (x, w) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J i b) → OAI.Falconer.descriptorProduct Q ρ m N σ J i B S x w = (1 : ℝ) := _c3.t81
end OAI.Falconer
namespace OAI.PlanarFalconer.BranchState
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem valid_depths : ∀ {N : ℕ} {sig : ℝ} {s : OAI.PlanarFalconer.BranchState}, OAI.PlanarFalconer.BranchState.Valid N sig s → s.start ≤ s.finish ∧ s.finish ≤ N := _c3.t84
end OAI.PlanarFalconer.BranchState
namespace OAI.PlanarFalconer.BranchStep
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem nested : ∀ {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ} {s u : OAI.PlanarFalconer.BranchState} {label : OAI.PlanarFalconer.BranchLabel}, OAI.PlanarFalconer.BranchStep A N q sig s label u → (0 : ℕ) < q → OAI.PlanarFalconer.BranchState.Valid N sig s → s.start ≤ u.start ∧ u.finish ≤ s.finish := _c3.t85
end OAI.PlanarFalconer.BranchStep
namespace OAI.PlanarFalconer.BranchStep
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem nonterminal : ∀ {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ} {s u : OAI.PlanarFalconer.BranchState} {label : OAI.PlanarFalconer.BranchLabel}, OAI.PlanarFalconer.BranchStep A N q sig s label u → s.start + (100 : ℕ) * q < s.finish := _c3.t86
end OAI.PlanarFalconer.BranchStep
namespace OAI.PlanarFalconer.BranchStep
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem short_cost_zero : ∀ {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ} {s u : OAI.PlanarFalconer.BranchState} {label : OAI.PlanarFalconer.BranchLabel}, OAI.PlanarFalconer.BranchStep A N q sig s label u → (0 : ℕ) < q → OAI.PlanarFalconer.BranchState.Valid N sig s → sig * (↑N : ℝ) ≤ (↑q : ℝ) → u.finish < u.start + (10 : ℕ) * q → OAI.PlanarFalconer.branchCost A s label u = (0 : ℝ) := _c3.t87
end OAI.PlanarFalconer.BranchStep
namespace OAI.PlanarFalconer.PolicyBranch
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem costs_le_potential : ∀ {A : ℕ → ℝ} {N q n : ℕ} {sig : ℝ} (b : OAI.PlanarFalconer.PolicyBranch A N q sig n), (0 : ℕ) < q → sig * (↑N : ℝ) ≤ (↑q : ℝ) → (b.state n).start + (10 : ℕ) * q ≤ (b.state n).finish → ∑ j ∈ Finset.range n, OAI.PlanarFalconer.branchCost A (b.state j) (b.label j) (b.state (j + (1 : ℕ))) ≤ OAI.PlanarFalconer.potential A (b.state n).start (b.state n).finish ((10 : ℕ) * q) - OAI.PlanarFalconer.potential A (b.state (0 : ℕ)).start (b.state (0 : ℕ)).finish ((10 : ℕ) * q) := _c3.t88
end OAI.PlanarFalconer.PolicyBranch
namespace OAI.PlanarFalconer.PolicyBranch
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem weight_pos : ∀ {A : ℕ → ℝ} {N q n : ℕ} {sig : ℝ} (b : OAI.PlanarFalconer.PolicyBranch A N q sig n) (lam eps : ℝ), (0 : ℝ) < b.weight lam eps := _c3.t89
end OAI.PlanarFalconer.PolicyBranch
namespace OAI.PlanarFalconer.PolicyBranch
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem weight_zero : ∀ {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ} (b : OAI.PlanarFalconer.PolicyBranch A N q sig (0 : ℕ)) (lam eps : ℝ), b.weight lam eps = (1 : ℝ) := _c3.t90
end OAI.PlanarFalconer.PolicyBranch
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem actual_direct_policy_witness : ∀ (A : ℕ → ℝ) {N q a₀ t₀ a v : ℕ} {sig : ℝ}, (0 : ℝ) ≤ sig → (0 : ℕ) < q → ⌈(10 : ℝ) * sig * (↑N : ℝ)⌉₊ < q → sig * (↑N : ℝ) ≤ (↑q : ℝ) → (10 : ℝ) * sig * (↑N : ℝ) ≤ (↑q : ℝ) → (↑t₀ : ℝ) ≤ (↑v : ℝ) + sig * (↑N : ℝ) → a + (100 : ℕ) * q < v → v - (2 : ℕ) * OAI.PlanarFalconer.sourceFarBuffer N ((OAI.PlanarFalconer.remainingPolicyDescriptors A N q a₀ t₀ a).sup OAI.PlanarFalconer.descriptorLength) sig ≤ a → ∃ (d : OAI.PlanarFalconer.PolicyDescriptor), OAI.PlanarFalconer.DirectPolicyWitness A N q a₀ t₀ a v sig d := _c3.t92
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem binKernelConstant_ne_top : OAI.PlanarFalconer.binKernelConstant ≠ ⊤ := _c3.t95
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem branch_exponent_sum : ∀ (A : ℕ → ℝ) (lam sig eps : ℝ) (state : ℕ → OAI.PlanarFalconer.BranchState) (label : ℕ → OAI.PlanarFalconer.BranchLabel) (n : ℕ), ∑ j ∈ Finset.range n, OAI.PlanarFalconer.branchExponent A lam sig eps (state j) (label j) (state (j + (1 : ℕ))) = (2 : ℝ) * A (state (0 : ℕ)).start - (2 : ℝ) * A (state n).start + ∑ j ∈ Finset.range n, OAI.PlanarFalconer.branchCost A (state j) (label j) (state (j + (1 : ℕ))) + (↑(OAI.PlanarFalconer.branchNonlowCount label n) : ℝ) * ((4000 : ℝ) * (lam + sig)) + (↑n : ℝ) * eps := _c3.t97
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem finite_fourier_band_bound : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] {a t N : ℕ}, a ≤ t → t ≤ N → ∀ {B : ℝ}, (0 : ℝ) ≤ B → (2 : ℝ) ^ (-(↑a : ℝ)) * ∫ (r : ℝ) in Set.Icc (-(2 : ℝ) ^ a) ((2 : ℝ) ^ a), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ) ≤ B → (∀ v ∈ Finset.Ioc a t, (2 : ℝ) ^ (-(↑a : ℝ)) * ∫ (r : ℝ) in Set.Icc ((2 : ℝ) ^ ((↑v : ℝ) - (1 : ℝ))) ((2 : ℝ) ^ v), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ) ≤ B) → (2 : ℝ) ^ (-(↑a : ℝ)) * ∫ (r : ℝ) in Set.Icc (-(2 : ℝ) ^ t) ((2 : ℝ) ^ t), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ) ≤ ((1 : ℝ) + (2 : ℝ) * (↑N : ℝ)) * B := _c3.t103
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem fourier_shell_le_band : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] (v : ℕ), ∫ (r : ℝ) in Set.Icc ((2 : ℝ) ^ ((↑v : ℝ) - (1 : ℝ))) ((2 : ℝ) ^ v), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ) ≤ ∫ (r : ℝ) in Set.Icc (-(2 : ℝ) ^ v) ((2 : ℝ) ^ v), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ) := _c3.t108
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem fourier_shell_le_expanded : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] (v : ℕ), ∫ (r : ℝ) in Set.Icc ((2 : ℝ) ^ ((↑v : ℝ) - (1 : ℝ))) ((2 : ℝ) ^ v), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ) ≤ ∫ (r : ℝ) in Set.Icc ((2 : ℝ) ^ ((↑v : ℝ) - (1 : ℝ))) ((2 : ℝ) ^ ((↑v : ℝ) + (1 : ℝ))), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ) := _c3.t109
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem remainingPolicyDescriptors_drop : ∀ (A : ℕ → ℝ) (N q a₀ t₀ : ℕ) {a p : ℕ}, a ≤ p → {d ∈ OAI.PlanarFalconer.remainingPolicyDescriptors A N q a₀ t₀ a | p < OAI.PlanarFalconer.descriptorAnchor d} = OAI.PlanarFalconer.remainingPolicyDescriptors A N q a₀ t₀ p := _c3.t123
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem source_branch_count_bounds : ∀ {A : ℕ → ℝ} {N n : ℕ} {sig kap : ℝ}, (0 : ℕ) < N → (0 : ℝ) < sig → (0 : ℝ) < kap → kap ≤ (1 : ℝ) → ⌈(10 : ℝ) * sig * (↑N : ℝ)⌉₊ < OAI.PlanarFalconer.sourcePolicyBlock N kap → ∀ (b : OAI.PlanarFalconer.PolicyBranch A N (OAI.PlanarFalconer.sourcePolicyBlock N kap) sig n), (↑(OAI.PlanarFalconer.branchNonlowCount b.label n) : ℝ) ≤ (20 : ℝ) / kap ∧ (↑(OAI.PlanarFalconer.branchCount b.label n OAI.PlanarFalconer.BranchLabel.low) : ℝ) ≤ (1 : ℝ) / sig ∧ (↑n : ℝ) ≤ (20 : ℝ) / kap + (1 : ℝ) / sig := _c3.t134
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem source_smoothing_reserve : ∀ {sig kap : ℝ}, (0 : ℝ) < sig → (0 : ℝ) < kap → (1 : ℝ) + (20 : ℝ) / kap + (1 : ℝ) / sig < (↑(OAI.PlanarFalconer.sourceSmoothingLevels sig kap) : ℝ) := _c3.t136
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_branch_successor_validity : ∀ {sig kap : ℝ}, (0 : ℝ) < sig → (0 : ℝ) < kap → sig < kap / (1000 : ℝ) → ∃ (N₀ : ℕ), (0 : ℕ) < N₀ ∧ ∀ N ≥ N₀, ∀ (A : ℕ → ℝ) (s u : OAI.PlanarFalconer.BranchState) (label : OAI.PlanarFalconer.BranchLabel), OAI.PlanarFalconer.BranchState.Valid N sig s → OAI.PlanarFalconer.BranchStep A N (OAI.PlanarFalconer.sourcePolicyBlock N kap) sig s label u → OAI.PlanarFalconer.BranchState.Valid N sig u ∧ s.start ≤ u.start ∧ u.finish ≤ s.finish := _c3.t138
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_source_branch_depth : ∀ {sig kap : ℝ}, (0 : ℝ) < sig → (0 : ℝ) < kap → kap ≤ (1 : ℝ) → sig < kap / (1000 : ℝ) → ∃ (N₀ : ℕ), (0 : ℕ) < N₀ ∧ ∀ N ≥ N₀, ∀ (A : ℕ → ℝ) (n : ℕ) (b : OAI.PlanarFalconer.PolicyBranch A N (OAI.PlanarFalconer.sourcePolicyBlock N kap) sig n), (b.state (0 : ℕ)).index = (0 : ℕ) → (↑(OAI.PlanarFalconer.branchNonlowCount b.label n) : ℝ) ≤ (20 : ℝ) / kap ∧ (↑(OAI.PlanarFalconer.branchCount b.label n OAI.PlanarFalconer.BranchLabel.low) : ℝ) ≤ (1 : ℝ) / sig ∧ (↑n : ℝ) ≤ (20 : ℝ) / kap + (1 : ℝ) / sig ∧ ∀ j ≤ n, (↑(b.state j).index : ℝ) + (1 : ℝ) ≤ (1 : ℝ) + (20 : ℝ) / kap + (1 : ℝ) / sig ∧ (b.state j).index + (1 : ℕ) < OAI.PlanarFalconer.sourceSmoothingLevels sig kap := _c3.t139
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_source_ceiling_slack : ∀ {sig kap : ℝ}, (0 : ℝ) < sig → sig < kap / (1000 : ℝ) → ∃ (N₀ : ℕ), (0 : ℕ) < N₀ ∧ ∀ N ≥ N₀, ⌈(10 : ℝ) * sig * (↑N : ℝ)⌉₊ < OAI.PlanarFalconer.sourcePolicyBlock N kap ∧ (10 : ℝ) * sig * (↑N : ℝ) ≤ (↑(OAI.PlanarFalconer.sourcePolicyBlock N kap) : ℝ) ∧ sig * (↑N : ℝ) ≤ (↑(OAI.PlanarFalconer.sourcePolicyBlock N kap) : ℝ) := _c3.t140
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem weighted_branch_energy_induction : ∀ (A : ℕ → ℝ) (N q D : ℕ) (sig lam eps C terminal floor error L E : ℝ) (root : OAI.PlanarFalconer.BranchState) (energies : OAI.PlanarFalconer.BranchState → ℝ → Prop), (0 : ℕ) < N → (0 : ℕ) < q → (0 : ℝ) < sig → (1 : ℝ) ≤ C → (0 : ℝ) ≤ L → (0 : ℝ) ≤ E → (∀ (s u : OAI.PlanarFalconer.BranchState) (l : OAI.PlanarFalconer.BranchLabel), OAI.PlanarFalconer.BranchState.Valid N sig s → OAI.PlanarFalconer.BranchStep A N q sig s l u → OAI.PlanarFalconer.BranchState.Valid N sig u) → (∀ (n : ℕ) (b : OAI.PlanarFalconer.PolicyBranch A N q sig n), b.state (0 : ℕ) = root → n ≤ D) → (∀ (s : OAI.PlanarFalconer.BranchState), OAI.PlanarFalconer.BranchState.Valid N sig s → s.finish ≤ s.start + (100 : ℕ) * q → ∀ (x : ℝ), energies s x → x ≤ terminal) → (∀ (s : OAI.PlanarFalconer.BranchState), OAI.PlanarFalconer.BranchState.Valid N sig s → (∃ (n : ℕ) (b : OAI.PlanarFalconer.PolicyBranch A N q sig n), b.state (0 : ℕ) = root ∧ b.state n = s) → s.start + (100 : ℕ) * q < s.finish → ∀ (M : ℝ), (0 : ℝ) ≤ M → floor ≤ M → (∀ (u : OAI.PlanarFalconer.BranchState) (l : OAI.PlanarFalconer.BranchLabel), OAI.PlanarFalconer.BranchStep A N q sig s l u → ∀ (x : ℝ), energies u x → ((2 : ℝ) ^ N) ^ OAI.PlanarFalconer.branchExponent A lam sig eps s l u * x ≤ M) → ∀ (x : ℝ), energies s x → x ≤ C * M + error) → (∀ (n : ℕ) (b : OAI.PlanarFalconer.PolicyBranch A N q sig n), b.state (0 : ℕ) = root → b.weight lam eps * terminal ≤ L) → (∀ (n : ℕ) (b : OAI.PlanarFalconer.PolicyBranch A N q sig n), b.state (0 : ℕ) = root → b.weight lam eps * floor ≤ L) → (∀ (n : ℕ) (b : OAI.PlanarFalconer.PolicyBranch A N q sig n), b.state (0 : ℕ) = root → b.weight lam eps * error ≤ E) → ∀ (n : ℕ) (b : OAI.PlanarFalconer.PolicyBranch A N q sig n), b.state (0 : ℕ) = root → ∀ (x : ℝ), energies (b.state n) x → b.weight lam eps * x ≤ (C + (1 : ℝ)) ^ (D - n + (1 : ℕ)) * (L + E) := _c3.t141
end OAI.PlanarFalconer
namespace OAI.Falconer.AngularAdmissible
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem mono : ∀ {n k : ℕ} {D E : ℝ} {Good Good' : Set (OAI.Falconer.Space (n + (2 : ℕ)) × (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type))} {b : OAI.Falconer.Space (n + (2 : ℕ)) → (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℂ}, OAI.Falconer.AngularAdmissible k D Good b → (0 : ℝ) ≤ D → D ≤ E → Good ⊆ Good' → OAI.Falconer.AngularAdmissible k E Good' b := _c4.t0
end OAI.Falconer.AngularAdmissible
namespace OAI.Falconer.ChartSymbolControl
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalized : ∀ {n K : ℕ} {b : OAI.Falconer.Space (n + (2 : ℕ)) → (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℂ} {B D a : ℝ}, OAI.Falconer.ChartSymbolControl K b B D → (0 : ℝ) < a → B ≤ a → (0 : ℝ) ≤ D → OAI.Falconer.ChartSymbolControl K (OAI.Falconer.normalizedEndpoint a b) (1 : ℝ) D := _c4.t1
end OAI.Falconer.ChartSymbolControl
namespace OAI.Falconer.DescriptorJetSymbol
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem conj_value : ∀ {n K L : ℕ} {F : Finset OAI.PlanarFalconer.PolicyDescriptor} {D : ℝ} (f : OAI.Falconer.DescriptorJetSymbol n K L F D) (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (A : ℝ) (x : OAI.Falconer.Space (n + (2 : ℕ))) (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), f.conj.value Q ρ m N σ J i S A x w = Star.star (f.value Q ρ m N σ J i S A x w) := _c4.t2
end OAI.Falconer.DescriptorJetSymbol
namespace OAI.Falconer.DescriptorJetSymbol
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem spatialMultiplier_value : ∀ {n K L : ℕ} {F : Finset OAI.PlanarFalconer.PolicyDescriptor} {D : ℝ} (f : OAI.Falconer.DescriptorJetSymbol n K L F D) (c : OAI.Falconer.Space (n + (2 : ℕ)) → ℂ) (hc : Measurable c) (hcb : ∀ (x : OAI.Falconer.Space (n + (2 : ℕ))), ‖c x‖ ≤ (1 : ℝ)) (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (A : ℝ) (x : OAI.Falconer.Space (n + (2 : ℕ))) (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (f.spatialMultiplier c hc hcb).value Q ρ m N σ J i S A x w = c x * f.value Q ρ m N σ J i S A x w := _c4.t3
end OAI.Falconer.DescriptorJetSymbol
namespace OAI.Falconer.DescriptorJetSymbol
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem value_admissible : ∀ {n K L : ℕ} {F : Finset OAI.PlanarFalconer.PolicyDescriptor} {D : ℝ} (f : OAI.Falconer.DescriptorJetSymbol n K L F D) (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) {A E : ℝ}, (0 : ℝ) < A → (0 : ℝ) ≤ D → (0 : ℝ) ≤ E → OAI.Falconer.ChartSymbolControl L (OAI.Falconer.descriptorJetProduct Q ρ m N σ J i F id S (fun (b : OAI.PlanarFalconer.PolicyDescriptor) => (f.jet b).order) fun (b : OAI.PlanarFalconer.PolicyDescriptor) (x : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => (f.jet b).vectors) A E → OAI.Falconer.AngularAdmissible L (D + E) {z : OAI.Falconer.Space (n + (2 : ℕ)) × (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) | ∀ b ∈ F, z ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J (i + (1 : ℕ)) b} (f.value Q ρ m N σ J i S A) := _c4.t4
end OAI.Falconer.DescriptorJetSymbol
namespace OAI.Falconer.DescriptorJetSymbol
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem value_measurable : ∀ {n K L : ℕ} {F : Finset OAI.PlanarFalconer.PolicyDescriptor} {D : ℝ} (f : OAI.Falconer.DescriptorJetSymbol n K L F D) (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (A : ℝ), Measurable (Function.uncurry (f.value Q ρ m N σ J i S A)) := _c4.t5
end OAI.Falconer.DescriptorJetSymbol
namespace OAI.Falconer.DescriptorJetSymbol
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem value_norm_le : ∀ {n K L : ℕ} {F : Finset OAI.PlanarFalconer.PolicyDescriptor} {D : ℝ} (f : OAI.Falconer.DescriptorJetSymbol n K L F D) (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ {A : ℝ}, (0 : ℝ) < A → ∀ (x : OAI.Falconer.Space (n + (2 : ℕ))) (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), ‖f.value Q ρ m N σ J i S A x w‖ ≤ OAI.Falconer.descriptorJetBound (n + (2 : ℕ)) K ^ K * A⁻¹ := _c4.t6
end OAI.Falconer.DescriptorJetSymbol
namespace OAI.Falconer.DyadicCube
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem separated_pairs_lower : ∀ {d : ℕ} (P Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < P.side → Q.side = P.side → (125 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * P.side ≤ ‖P.center - Q.center‖ → ∀ {x y : OAI.Falconer.Space d}, x ∈ P.carrier → y ∈ Q.carrier → (100 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * P.side ≤ ‖x - y‖ := _c4.t7
end OAI.Falconer.DyadicCube
namespace OAI.Falconer.JetStateFarData
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem base_one : ∀ {m : ℕ} {B : ℝ} (D : OAI.Falconer.JetStateFarData m B), (1 : ℝ) ≤ (2 : ℝ) ^ D.N := _c4.t17
end OAI.Falconer.JetStateFarData
namespace OAI.Falconer.JetStateFarData
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem collisionTerm_mono : ∀ {m : ℕ} {B : ℝ} (D : OAI.Falconer.JetStateFarData m B) (w₀ : (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)) {C C' : ℝ}, C ≤ C' → ∀ (b : ℕ), D.collisionTerm w₀ C b ≤ D.collisionTerm w₀ C' b := _c4.t19
end OAI.Falconer.JetStateFarData
namespace OAI.Falconer.JetStateFarData
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem list_scale_mono : ∀ {m : ℕ} {B : ℝ} (D : OAI.Falconer.JetStateFarData m B) {C : ℝ}, C ≤ B → (↑D.F.card : ℝ) * C * D.Dmask ≤ D.E := _c4.t23
end OAI.Falconer.JetStateFarData
namespace OAI.Falconer.JetStateFarData
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem minimumLength_pos : ∀ {m : ℕ} {B : ℝ} (D : OAI.Falconer.JetStateFarData m B), (0 : ℝ) < OAI.Falconer.farMinimumLength (m + (3 : ℕ)) D.h := _c4.t26
end OAI.Falconer.JetStateFarData
namespace OAI.Falconer.MaskJetTerm
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem derivativeTerm_order : ∀ {ι : Type 0} {E : Type 0} {d : ℕ} [inst : Fintype ι] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℝ E] [inst_3 : DecidableEq ι] (T : OAI.Falconer.MaskJetTerm ι d E) (v : E) (a : Unit ⊕ ι × Fin d), (T.derivativeTerm v a).order ≤ T.order + (1 : ℕ) := _c4.t36
end OAI.Falconer.MaskJetTerm
namespace OAI.Falconer.MaskJetTerm
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem derivative_value : ∀ {ι : Type 0} {X : Type 0} {E : Type 0} {d : ℕ} [inst : Fintype ι] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℝ E] [inst_3 : DecidableEq ι] (T : OAI.Falconer.MaskJetTerm ι d E) (B : ι → X → OAI.Falconer.Space d → ℂ), (∀ (i : ι) (x : X), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B i x)) → ∀ (v : E) (x : X) (z : E), ∑ a : Unit ⊕ ι × Fin d, (T.derivativeTerm v a).value B x z = (fderiv ℝ (T.value B x) z : E → ℂ) v := _c4.t37
end OAI.Falconer.MaskJetTerm
namespace OAI.Falconer.MaskJetTerm
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem value_contDiff : ∀ {ι : Type 0} {X : Type 0} {E : Type 0} {d : ℕ} [inst : Fintype ι] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℝ E] (T : OAI.Falconer.MaskJetTerm ι d E) (B : ι → X → OAI.Falconer.Space d → ℂ), (∀ (i : ι) (x : X), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B i x)) → ∀ (x : X), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (T.value B x) := _c4.t39
end OAI.Falconer.MaskJetTerm
namespace OAI.Falconer.Regularization.RegularizedProfileData
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem cell_mass_upper : ∀ {d : ℕ} {Q : OAI.Falconer.DyadicCube d} {ρ : MeasureTheory.Measure (OAI.Falconer.Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → ∀ {a : ℕ}, a ≤ N → ∀ (X : OAI.Falconer.Regularization.CellPath d), List.length X = a → ((ρ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant X).carrier).toReal ≤ ((2 : ℝ) ^ N) ^ (((↑d : ℝ) + (1 : ℝ)) * lam - m ((↑a : ℝ) / (↑N : ℝ))) := _c4.t40
end OAI.Falconer.Regularization.RegularizedProfileData
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem childJetStateEnergy_le : ∀ {n K L : ℕ} {D : ℝ} {F : Finset OAI.PlanarFalconer.PolicyDescriptor} (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ {A : ℝ}, (0 : ℝ) < A → ∀ {a p : ℕ}, a ≤ p → ∀ (X Y : List (Fin (n + (2 : ℕ)) → Bool)), X.length = a → Y.length = a → ∀ row ∈ (Q.descendant X).occupiedPaths ρ (p - a) ×ˢ (Q.descendant Y).occupiedPaths ρ (p - a), ∀ {M : ℝ}, (0 : ℝ) < M → ∀ (v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (f g : OAI.Falconer.DescriptorJetSymbol n K L F D), OAI.Falconer.jetStateEnergy Q ρ m N σ J i S A (ρ.restrict ((Q.descendant X).descendant row.1).carrier) (ρ.restrict ((Q.descendant Y).descendant row.2).carrier) M M (↑p : ℝ) v Ψ f g ≤ (OAI.Falconer.descriptorJetBound (n + (2 : ℕ)) K ^ K) ^ (2 : ℕ) * (OAI.Falconer.descriptorJetBound (n + (2 : ℕ)) K ^ K) ^ (2 : ℕ) * OAI.Falconer.childJetStateMaximum n K L D ({b ∈ F | p < OAI.PlanarFalconer.descriptorAnchor b}) Q ρ m N σ J i S A X Y (p - a) M (↑p : ℝ) v Ψ := _c4.t49
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem childJetStateMaximum_nonneg : ∀ (n K L : ℕ) (D : ℝ) (F : Finset OAI.PlanarFalconer.PolicyDescriptor) (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (A : ℝ) (X Y : List (Fin (n + (2 : ℕ)) → Bool)) (j : ℕ) (M a v : ℝ) (Ψ : ℝ → ℝ), (0 : ℝ) ≤ OAI.Falconer.childJetStateMaximum n K L D F Q ρ m N σ J i S A X Y j M a v Ψ := _c4.t50
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem comparableFarRegion_lower : ∀ {d a h : ℕ} {z : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d}, z ∈ OAI.Falconer.comparableFarRegion d a h → (4 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (2 : ℝ) ^ (-(↑h : ℝ)) ≤ Dist.dist z.1.1 z.1.2 ∧ (4 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (2 : ℝ) ^ (-(↑h : ℝ)) ≤ Dist.dist z.2.1 z.2.2 := _c4.t51
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem comparableFarRegion_measurable : ∀ (d a h : ℕ), MeasurableSet (OAI.Falconer.comparableFarRegion d a h) := _c4.t52
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem comparableLengthBand_measurable : ∀ (d b : ℕ), MeasurableSet (OAI.Falconer.comparableLengthBand d b) := _c4.t53
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorDerivativeScale_ge_one : ∀ (N : ℕ) {σ : ℝ}, (0 : ℝ) ≤ σ → ∀ (L : ℕ), (1 : ℝ) ≤ OAI.Falconer.descriptorDerivativeScale N σ L := _c4.t54
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorEndpointGood_graph_test : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) {a g p : ℕ}, a ≤ g → g ≤ p → ∀ (X P : List (Fin d → Bool)), X.length = a → P.length = p - a → ∀ {x : OAI.Falconer.Space d}, x ∈ ((Q.descendant X).descendant P).carrier → ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), (x, w) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J i (OAI.PlanarFalconer.PolicyDescriptor.parallel g p) → OAI.Falconer.DyadicParallelTest (Q.descendant X) ((Q.descendant X).occupiedPaths ρ (p - a)) (g - a) P (↑w : OAI.Falconer.Space d) (OAI.Falconer.angularTestWidth N σ J i p) ⌈((2 : ℝ) ^ N) ^ (OAI.PlanarFalconer.height (fun (n : ℕ) => m (↑n : ℝ) - (↑d : ℝ) / (2 : ℝ) * (↑n : ℝ) / (↑N : ℝ)) g p + (1000 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * σ)⌉₊ := _c4.t55
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorJetBound_one_le : ∀ (d K : ℕ), (1 : ℝ) ≤ OAI.Falconer.descriptorJetBound d K := _c4.t56
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorJetProduct_chartControl : ∀ (n K L : ℕ), ∃ (A : ℝ) (C : ℝ), (1 : ℝ) ≤ A ∧ (1 : ℝ) ≤ C ∧ ∀ {ι : Type 0} (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (k : ι → ℕ) (v : (j : ι) → Fin (k j) → OAI.Falconer.Space (n + (2 : ℕ))), (∀ j ∈ F, ∀ w ∈ S (b j), ∀ z ∈ S (b j), w ≠ z → OAI.Falconer.descriptorMaskRadius N σ (b j) / (2 : ℝ) ≤ Dist.dist w z) → ∑ j ∈ F, k j ≤ K → (∀ j ∈ F, ∀ (t : Fin (k j)), ‖v j t‖ ≤ (1 : ℝ)) → ∀ (D E : ℝ), (1 : ℝ) ≤ D → (1 : ℝ) ≤ E → (∀ j ∈ F, (OAI.Falconer.descriptorMaskRadius N σ (b j))⁻¹ ≤ D) → (↑F.card : ℝ) * A * D ≤ E → OAI.Falconer.ChartSymbolControl L (OAI.Falconer.descriptorJetProduct Q ρ m N σ J i F b S k fun (j : ι) (x : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => v j) (C * A ^ K) E := _c4.t57
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorPairWeight_measurable : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), Measurable (OAI.Falconer.descriptorPairWeight w₀ Q ρ m N σ J i a B S) := _c4.t58
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem displacement_inverse_expansion : OAI.Falconer.PublishedGnomonicSurface → OAI.Falconer.PublishedQuadraticStationary → ∀ (m J : ℕ), ∃ (A : ℝ), (0 : ℝ) ≤ A ∧ ∀ (z : OAI.Falconer.Space (m + (3 : ℕ))), z ≠ (0 : OAI.Falconer.Space (m + (3 : ℕ))) → ‖NormedSpace.normalize z - (↑(OAI.Falconer.gnomonicChart (0 : OAI.Falconer.Space (m + (2 : ℕ)))) : OAI.Falconer.Space (m + (2 : ℕ) + (1 : ℕ)))‖ ≤ (1 / 8 : ℝ) → ∀ (B : OAI.Falconer.Space (m + (3 : ℕ)) → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B → ∀ (C D : ℝ), (0 : ℝ) ≤ C → (1 : ℝ) ≤ D → (∀ j ≤ (2 : ℕ) * (J + (1 : ℕ)) + (m + (2 : ℕ)) + (1 : ℕ), ∀ (w : (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)), ‖iteratedFDeriv ℝ j B (↑w : OAI.Falconer.Space (m + (3 : ℕ)))‖ ≤ C * D ^ j) → ∀ (r : ℝ), (1 : ℝ) ≤ r * ‖z‖ → ‖(↑((r * ‖z‖) ^ ((↑(m + (2 : ℕ)) : ℝ) / (2 : ℝ))) : ℂ) * OAI.Falconer.inverseDisplacementSum m J r z B - Complex.exp (Complex.I * (↑(r * ‖z‖) : ℂ)) * B (NormedSpace.normalize z)‖ ≤ A * (r * ‖z‖) ^ (-(↑(J + (1 : ℕ)) : ℝ)) * C * D ^ ((2 : ℕ) * (J + (1 : ℕ)) + (m + (2 : ℕ)) + (1 : ℕ)) := _c4.t59
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem dyadic_profile_graph_energy_step : ∀ (hpublished : PublishedGnomonicSurface) (n k : ℕ) (hn : 1 ≤ n)
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {α : ℝ} (hα : 0 < α) (T : ℝ),
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧
      ∀ (Q₁ Q₂ : DyadicCube (n+2)), Q₁.side = 1 → Q₂.side = 1 →
      ∀ (ρ₁ ρ₂ : Measure (Space (n+2))) (N : ℕ) (s₁ s₂ lam : ℝ)
        (m₁ m₂ : ℝ → ℝ),
      Regularization.RegularizedProfileData Q₁ ρ₁ N s₁ lam m₁ →
      Regularization.RegularizedProfileData Q₂ ρ₂ N s₂ lam m₂ → 0 < N →
      ∀ (a p g₁ g₂ : ℕ) (σ : ℝ), a ≤ p → p ≤ N → 0 ≤ σ →
      a ≤ g₁ → g₁ ≤ p → (g₁:ℝ)-a ≤ 2*σ*N →
      a ≤ g₂ → g₂ ≤ p → (g₂:ℝ)-a ≤ 2*σ*N →
      ∀ (X Y : List (Fin (n+2) → Bool)), X.length = a → Y.length = a →
      ∀ (v τ δ H B D : ℝ), 0 < τ → 0 < δ → δ ≤ 1/2 →
      0 ≤ H → 0 ≤ B → 1 ≤ D → δ⁻¹ ≤ D →
      Real.sqrt (n+2 : ℕ)*(Q₁.descendant X).side ≤ (τ/4)*D →
      2*Real.sqrt (n+2 : ℕ)*((Q₁.descendant X).side/(2:ℝ)^(p-a))+
        8*δ*(Real.sqrt (n+2 : ℕ)*(Q₁.descendant X).side) ≤ τ/4 →
      4*Real.pi*((2:ℝ)^N)^α ≤ (2:ℝ)^v*τ →
      4*τ*((2:ℝ)^(p-a)/(Q₁.descendant X).side) ≤
        (⌈4*((2:ℝ)^N)^(30*σ)⌉₊:ℝ) →
      ∀ {ι : Type 0} (K : Finset ι) (w : ι → Sphere (n+2))
        (η : ι → Sphere (n+2) → ℝ),
      (∀ j ∈ K, ChartCapControl k (η j) (w j : Space (n+2)) δ H) →
      (∀ j ∈ K, ∀ z, 0 ≤ η j z) → (∀ z, ∑ j ∈ K, η j z = 1) →
      ∀ (b c : Space (n+2) → Sphere (n+2) → ℂ),
      ChartSymbolControl k b B D → ChartSymbolControl k c B D →
      ∀ (W₁ W₂ : ℝ),
      2*τ+2*δ*(Real.sqrt (n+2 : ℕ)*((Q₁.descendant X).side/(2:ℝ)^(g₁-a))) ≤ W₁ →
      2*τ+2*δ*(Real.sqrt (n+2 : ℕ)*((Q₂.descendant Y).side/(2:ℝ)^(g₂-a))) ≤ W₂ →
      (∀ q ∈ (Q₁.descendant X).occupiedPaths ρ₁ (p-a),
        ∀ᵐ x ∂ρ₁.restrict ((Q₁.descendant X).descendant q).carrier,
        ∀ z : Sphere (n+2), b x z ≠ 0 →
          DyadicParallelTest (Q₁.descendant X) ((Q₁.descendant X).occupiedPaths ρ₁ (p-a))
            (g₁-a) q z W₁
            ⌈((2:ℝ)^N)^(OAI.PlanarFalconer.height
              (fun j => m₁ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) g₁ p+
                1000*(((n+2:ℕ):ℝ)+1)*σ)⌉₊) →
      (∀ q ∈ (Q₂.descendant Y).occupiedPaths ρ₂ (p-a),
        ∀ᵐ x ∂ρ₂.restrict ((Q₂.descendant Y).descendant q).carrier,
        ∀ z : Sphere (n+2), c x z ≠ 0 →
          DyadicParallelTest (Q₂.descendant Y) ((Q₂.descendant Y).occupiedPaths ρ₂ (p-a))
            (g₂-a) q z W₂
            ⌈((2:ℝ)^N)^(OAI.PlanarFalconer.height
              (fun j => m₂ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) g₂ p+
                1000*(((n+2:ℕ):ℝ)+1)*σ)⌉₊) →
      ∀ [IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)],
      ∀ E : ℝ, 0 ≤ E →
      (∀ row ∈ (Q₁.descendant X).occupiedPaths ρ₁ (p-a) ×ˢ
          (Q₂.descendant Y).occupiedPaths ρ₂ (p-a),
        independentAngularEnergy p v Ψ
          (fun z => endpointTransform
            (ρ₁.restrict ((Q₁.descendant X).descendant row.1).carrier)
            (profileModelMass m₁ N p) b z.1 z.2)
          (fun z => endpointTransform
            (ρ₂.restrict ((Q₂.descendant Y).descendant row.2).carrier)
            (profileModelMass m₂ N p) c z.1 z.2) ≤ E) →
      independentAngularEnergy a v Ψ
        (fun z => endpointTransform (ρ₁.restrict (Q₁.descendant X).carrier)
          (profileModelMass m₁ N a) b z.1 z.2)
        (fun z => endpointTransform (ρ₂.restrict (Q₂.descendant Y).carrier)
          (profileModelMass m₂ N a) c z.1 z.2) ≤
      2*11^(n+2)*((2:ℝ)^N)^(
        -((m₁ ((p:ℝ)/N)-((n+2:ℕ):ℝ)/2*p/N)-
          (m₁ ((a:ℝ)/N)-((n+2:ℕ):ℝ)/2*a/N))-
        ((m₂ ((p:ℝ)/N)-((n+2:ℕ):ℝ)/2*p/N)-
          (m₂ ((a:ℝ)/N)-((n+2:ℕ):ℝ)/2*a/N))+
        (min (OAI.PlanarFalconer.height (fun j => m₁ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) a p)
          (OAI.PlanarFalconer.height (fun j => m₂ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) a p)+
        (1000*(((n+2:ℕ):ℝ)+1)+32*(n+2:ℕ))*σ)+4*(((n+2:ℕ):ℝ)+1)*lam)*E +
      (2:ℝ)^(((n+2:ℕ):ℝ)*(v-a)) *
        ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
          (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        capGraphError (n+2) k A C W ((2:ℝ)^N) T
          (profileModelMass m₁ N p) (profileModelMass m₂ N p) H B D v τ K.card
          ((Q₁.descendant X).occupiedPaths ρ₁ (p-a) ×ˢ
            (Q₂.descendant Y).occupiedPaths ρ₂ (p-a)).card := _c4.t60
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem exists_controlled_cap_partition : ∀ (n m : ℕ), ∃ (H : ℝ), (0 : ℝ) ≤ H ∧ ∀ (δ : ℝ), (0 : ℝ) < δ → δ ≤ (1 : ℝ) → ∃ (S : Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (η : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℝ), (↑S.card : ℝ) ≤ ((4 : ℝ) / δ + (1 : ℝ)) ^ (n + (2 : ℕ)) ∧ (∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), ∑ c ∈ S, η c w = (1 : ℝ)) ∧ (∀ c ∈ S, ∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (0 : ℝ) ≤ η c w) ∧ ∀ c ∈ S, OAI.Falconer.ChartCapControl m (η c) (↑c : OAI.Falconer.Space (n + (2 : ℕ))) δ H := _c4.t61
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate ContDiff in
theorem exists_jetState_far_band : ∀ (m K L M : ℕ) (hML : 2*M ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4),
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧
      ∀ (F : Finset PolicyDescriptor) (w₀ : Sphere (m+3))
        (Q : DyadicCube (m+3)), Q.side = 1 →
      ∀ (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ) (N : ℕ) (s lam : ℝ),
      Regularization.RegularizedProfileData Q ρ N s lam profile → 0 < N →
      ∀ (A : ℕ → ℝ) (σ : ℝ) (J i q a b t : ℕ), a ≤ b → b ≤ N → b ≤ t →
      ∀ (S : PolicyDescriptor → Finset (Sphere (m+3))),
      OAI.PlanarFalconer.policyDescriptorList A N q b t ⊆ F →
      (∀ c ∈ F, ∀ w ∈ S c, ∀ z ∈ S c, w ≠ z → descriptorMaskRadius N σ c/2 ≤ dist w z) →
      ∀ Dq Dmask E Z : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < Z →
      1 ≤ 2*(E+Dq) → (∀ c ∈ F, (descriptorMaskRadius N σ c)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E → (2*(E+Dq))^2 ≤ (2:ℝ)^((t:ℝ)-b) →
      ∀ (f g : DescriptorJetSymbol (m+1) K L F Dq)
        (X Y : List (Fin (m+3) → Bool)), X.length = a → Y.length = a →
      ∀ U : Set ((Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))),
      MeasurableSet U → U ⊆ comparableLengthBand (m+3) b →
      ENNReal.ofReal ((2:ℝ)^(((m+3:ℕ):ℝ)*((t:ℝ)-a))*(profileModelMass profile N a)⁻¹^4)*
        (∫⁻ z in U, ENNReal.ofReal ‖jetStateStationaryKernel f g w₀ Q ρ
          (fun s => profile (s/N)) N σ J i S Z M ((2:ℝ)^t) Ψ z‖
          ∂originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ) ≤
      ENNReal.ofReal (C*(B^K*Z⁻¹)^4*((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)*
        ((2:ℝ)^N)^(-2*((profile ((b:ℝ)/N)-((m+3:ℕ):ℝ)/2*(b:ℝ)/N)-
          (profile ((a:ℝ)/N)-((m+3:ℕ):ℝ)/2*(a:ℝ)/N))+4*(((m+3:ℕ):ℝ)+1)*lam)) *
        (OAI.PlanarFalconer.binKernelConstant *
          farCollisionMaximum w₀ Q ρ (fun s => profile (s/N)) A N σ J (i+1) q b t X Y (b-a)) := _c4.t62
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate ContDiff in
theorem exists_jetState_noncomparable_original_pointwise : ∀ (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L J q : ℕ) (hJ : 1 ≤ J) (hJL : 2*J+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W),
    ∃ B H S : ℝ, 1 ≤ B ∧ 0 ≤ H ∧ 0 ≤ S ∧
      ∀ (F G : Finset PolicyDescriptor) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
        (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ)
        (T : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ G, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E Af Ag : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < Af → 0 < Ag →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
        (w₀ : Sphere (m+3)) (v base κ loss : ℝ),
      1 ≤ base → 0 ≤ loss → loss ≤ κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)) →
      -κ*(J:ℝ)+2*(m+3) ≤ -loss → 2*(E+Dq) ≤ base^2 →
      ∀ z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)),
      0 < dist z.1.1 z.1.2 → 2*dist z.2.1 z.2.2 ≤ dist z.1.1 z.1.2 →
      (2*(E+Dq))^2 ≤ (2:ℝ)^v*dist z.1.1 z.1.2 →
      base^κ ≤ (2:ℝ)^v*dist z.1.1 z.1.2 →
      (∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 →
        1 ≤ r*dist z.1.1 z.1.2 ∧ (2*(E+Dq))^2/(r*dist z.1.1 z.1.2) ≤ base^(-κ)) →
      let C₁ := (B^K*Af⁻¹)^2
      let C₂ := ((descriptorJetBound (m+3) K)^K*Ag⁻¹)^2
      let M := (sphereMeasure (m+3)).real univ
      ‖jetStateOriginalKernel f g w₀ Q ρ profile N σ J₀ i T Af Ag v Ψ z‖ ≤
        (H*C₁*C₂*M*(2:ℝ)^q + 4*W*S*C₁*(2*(max C₁ C₂*M)+S*C₁))*base^(-loss) := _c4.t63
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem exists_jetState_original_stationary_power : OAI.Falconer.PublishedGnomonicSurface → OAI.Falconer.PublishedQuadraticStationary → ∀ (m K L J : ℕ), (1 : ℕ) ≤ J → (2 : ℕ) * J + (m + (2 : ℕ)) + (1 : ℕ) ≤ L → ∀ {Ψ : ℝ → ℝ}, Measurable Ψ → (∀ (s : ℝ), (0 : ℝ) ≤ Ψ s) → (∀ (s : ℝ), Ψ s ≠ (0 : ℝ) → s ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ {W : ℝ}, (0 : ℝ) ≤ W → (∀ (s : ℝ), Ψ s ≤ W) → ∃ (B : ℝ) (C : ℝ), (1 : ℝ) ≤ B ∧ (0 : ℝ) ≤ C ∧ ∀ (F : Finset OAI.PlanarFalconer.PolicyDescriptor) (Q : OAI.Falconer.DyadicCube (m + (3 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (m + (3 : ℕ)))) (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ) (T : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ (Dq Dmask E A : ℝ), (0 : ℝ) ≤ Dq → (1 : ℝ) ≤ Dmask → (0 : ℝ) < A → (1 : ℝ) ≤ (2 : ℝ) * (E + Dq) → (∀ b ∈ F, (OAI.Falconer.descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) → (↑F.card : ℝ) * B * Dmask ≤ E → ∀ (f g : OAI.Falconer.DescriptorJetSymbol (m + (1 : ℕ)) K L F Dq) (w₀ : (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)) (v base κ loss : ℝ), (1 : ℝ) ≤ base → (0 : ℝ) ≤ loss → -κ * (↑J : ℝ) + (2 : ℝ) * ((↑m : ℝ) + (3 : ℝ)) ≤ -loss → (2 : ℝ) * (E + Dq) ≤ base ^ (2 : ℕ) → ∀ (z : (OAI.Falconer.Space (m + (3 : ℕ)) × OAI.Falconer.Space (m + (3 : ℕ))) × OAI.Falconer.Space (m + (3 : ℕ)) × OAI.Falconer.Space (m + (3 : ℕ))), (∀ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) ≠ (0 : ℝ) → ((1 : ℝ) ≤ r * Dist.dist z.1.1 z.1.2 ∧ ((2 : ℝ) * (E + Dq)) ^ (2 : ℕ) / (r * Dist.dist z.1.1 z.1.2) ≤ base ^ (-κ)) ∧ (1 : ℝ) ≤ r * Dist.dist z.2.1 z.2.2 ∧ ((2 : ℝ) * (E + Dq)) ^ (2 : ℕ) / (r * Dist.dist z.2.1 z.2.2) ≤ base ^ (-κ)) → ‖OAI.Falconer.jetStateOriginalKernel f g w₀ Q ρ profile N σ J₀ i T A A v Ψ z - OAI.Falconer.jetStateStationaryKernel f g w₀ Q ρ profile N σ J₀ i T A J ((2 : ℝ) ^ v) Ψ z‖ ≤ C * (B ^ K * A⁻¹) ^ (4 : ℕ) * base ^ (-loss) := _c4.t64
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem exists_stationary_remainder_order : ∀ (d : ℕ) {κ T : ℝ}, (0 : ℝ) < κ → ∃ (J : ℕ), (1 : ℕ) ≤ J ∧ ∀ (R A Λ : ℝ), (1 : ℝ) ≤ R → (0 : ℝ) ≤ A → (0 : ℝ) < Λ → A ≤ R ^ (2 : ℕ) → A ^ (2 : ℕ) / Λ ≤ R ^ (-κ) → Λ⁻¹ ^ J * A ^ ((2 : ℕ) * J + d + (2 : ℕ)) ≤ R ^ (-T) := _c4.t65
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem far_band_frequency_mono : ∀ {b h t : ℕ}, b ≤ h + (6 : ℕ) → ∀ {D : ℝ}, D ^ (2 : ℕ) ≤ (2 : ℝ) ^ ((↑t : ℝ) - (↑(h + (6 : ℕ)) : ℝ)) → D ^ (2 : ℕ) ≤ (2 : ℝ) ^ ((↑t : ℝ) - (↑b : ℝ)) := _c4.t66
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem finiteEnvelopeMaximum_le : ∀ {ι : Type 0} (S : Finset ι) (F : ι → ℝ) {H : ℝ}, (0 : ℝ) ≤ H → (∀ i ∈ S, F i ≤ H) → OAI.Falconer.finiteEnvelopeMaximum S F ≤ H := _c4.t72
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem finiteEnvelopeMaximum_nonneg : ∀ {ι : Type 0} (S : Finset ι) (F : ι → ℝ), (0 : ℝ) ≤ OAI.Falconer.finiteEnvelopeMaximum S F := _c4.t73
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem finite_product_restriction : ∀ {d : ℕ} {ι : Type 0} [inst : Fintype ι] (μ ν : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] (A B : ι → Set (OAI.Falconer.Space d)), (∀ (i : ι), MeasurableSet (A i) ∧ MeasurableSet (B i)) → (Pairwise fun (i j : ι) => Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) → (μ.prod ν).restrict (⋃ (i : ι), A i ×ˢ B i) = ∑ i : ι, (μ.restrict (A i)).prod (ν.restrict (B i)) := _c4.t74
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem finite_withDensity_of_bounded : ∀ {X : Type 0} [inst : MeasurableSpace X] (π_ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure π_] (w : X → ENNReal) {C : ENNReal}, C < ⊤ → (∀ᵐ (x : X) ∂π_, w x ≤ C) → MeasureTheory.IsFiniteMeasure (π_.withDensity w) := _c4.t75
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem independentAngularEnergy_endpoint_remove_factors : ∀ {d : ℕ} (μ ν : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] {M P : ℝ}, (0 : ℝ) < M → (0 : ℝ) < P → ∀ (f g : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry f) → Measurable (Function.uncurry g) → ∀ {C D : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ D → (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖f x w‖ ≤ C) → (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖g x w‖ ≤ D) → ∀ (p q : (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable p → Measurable q → ∀ {A B : ℝ}, (0 : ℝ) ≤ A → (0 : ℝ) ≤ B → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖p w‖ ≤ A) → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖q w‖ ≤ B) → ∀ (a t : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure t Ψ)], (OAI.Falconer.independentAngularEnergy a t Ψ (fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => p z.2 * OAI.Falconer.endpointTransform μ M f z.1 z.2) fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => q z.2 * OAI.Falconer.endpointTransform ν P g z.1 z.2) ≤ A ^ (2 : ℕ) * B ^ (2 : ℕ) * OAI.Falconer.independentAngularEnergy a t Ψ (fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.endpointTransform μ M f z.1 z.2) fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.endpointTransform ν P g z.1 z.2 := _c4.t76
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem jetStateEnergy_le_envelope : ∀ {n K L : ℕ} {D : ℝ} {F G : Finset OAI.PlanarFalconer.PolicyDescriptor} (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → (∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ {A : ℝ}, (0 : ℝ) < A → ∀ (μ ν : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] {M P : ℝ}, (0 : ℝ) < M → (0 : ℝ) < P → ∀ (a v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (f : OAI.Falconer.DescriptorJetSymbol n K L F D) (g : OAI.Falconer.DescriptorJetSymbol n K L G D), OAI.Falconer.jetStateEnergy Q ρ m N σ J i S A μ ν M P a v Ψ f g ≤ OAI.Falconer.jetStateEnvelope n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ := _c4.t77
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem jetStateOriginalKernel_swap : ∀ {m K L : ℕ} {F G : Finset OAI.PlanarFalconer.PolicyDescriptor} {Dq : ℝ} (f : OAI.Falconer.DescriptorJetSymbol (m + (1 : ℕ)) K L F Dq) (g : OAI.Falconer.DescriptorJetSymbol (m + (1 : ℕ)) K L G Dq) (w₀ : (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)) (Q : OAI.Falconer.DyadicCube (m + (3 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (m + (3 : ℕ)))) (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (T : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)) (Af Ag v : ℝ) (Ψ : ℝ → ℝ) (z : (OAI.Falconer.Space (m + (3 : ℕ)) × OAI.Falconer.Space (m + (3 : ℕ))) × OAI.Falconer.Space (m + (3 : ℕ)) × OAI.Falconer.Space (m + (3 : ℕ))), OAI.Falconer.jetStateOriginalKernel g f w₀ Q ρ profile N σ J i T Ag Af v Ψ (z.2, z.1) = OAI.Falconer.jetStateOriginalKernel f g w₀ Q ρ profile N σ J i T Af Ag v Ψ z := _c4.t78
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem jetStateValues_bddAbove : ∀ {n K L : ℕ} {D : ℝ} {F G : Finset OAI.PlanarFalconer.PolicyDescriptor} (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → (∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ {A : ℝ}, (0 : ℝ) < A → ∀ (μ ν : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] {M P : ℝ}, (0 : ℝ) < M → (0 : ℝ) < P → ∀ (a v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)], BddAbove (OAI.Falconer.jetStateValues n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ) := _c4.t79
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem jetState_energy_near_original_far : ∀ {m K L a h : ℕ} {Dq : ℝ} {F G : Finset OAI.PlanarFalconer.PolicyDescriptor} (f : OAI.Falconer.DescriptorJetSymbol (m + (1 : ℕ)) K L F Dq) (g : OAI.Falconer.DescriptorJetSymbol (m + (1 : ℕ)) K L G Dq) (w₀ : (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)) (Q : OAI.Falconer.DyadicCube (m + (3 : ℕ))), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space (m + (3 : ℕ)))) [MeasureTheory.IsFiniteMeasure ρ] (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → (∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ {A : ℝ}, (0 : ℝ) < A → a ≤ h → ∀ (X Y : List (Fin (m + (3 : ℕ)) → Bool)), X.length = a → Y.length = a → ∀ (v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)], ENNReal.ofReal (OAI.Falconer.jetStateEnergy Q ρ (fun (s : ℝ) => profile (s / (↑N : ℝ))) N σ J i S A (ρ.restrict (Q.descendant X).carrier) (ρ.restrict (Q.descendant Y).carrier) (OAI.Falconer.profileModelMass profile N a) (OAI.Falconer.profileModelMass profile N a) (↑a : ℝ) v Ψ f g) ≤ ENNReal.ofReal (OAI.Falconer.profileNearEnergy (Q.descendant X) (Q.descendant Y) ρ profile N a h v Ψ (f.value Q ρ (fun (s : ℝ) => profile (s / (↑N : ℝ))) N σ J i S A) (g.value Q ρ (fun (s : ℝ) => profile (s / (↑N : ℝ))) N σ J i S A)) + ENNReal.ofReal ((2 : ℝ) ^ ((↑(m + (3 : ℕ)) : ℝ) * (v - (↑a : ℝ))) * (OAI.Falconer.profileModelMass profile N a)⁻¹ ^ (4 : ℕ)) * ∫⁻ (z : (OAI.Falconer.Space (m + (3 : ℕ)) × OAI.Falconer.Space (m + (3 : ℕ))) × OAI.Falconer.Space (m + (3 : ℕ)) × OAI.Falconer.Space (m + (3 : ℕ))) in OAI.Falconer.farDisplacementRegion (m + (3 : ℕ)) a h, ENNReal.ofReal ‖OAI.Falconer.jetStateOriginalKernel f g w₀ Q ρ (fun (s : ℝ) => profile (s / (↑N : ℝ))) N σ J i S A A v Ψ z‖ ∂OAI.Falconer.originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ := _c4.t80
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem leftNoncomparableFar_lower : ∀ {d a h : ℕ} {z : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d}, z ∈ OAI.Falconer.leftNoncomparableFar d a h → (4 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (2 : ℝ) ^ (-(↑h : ℝ)) ≤ Dist.dist z.1.1 z.1.2 := _c4.t81
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem leftNoncomparableFar_measurable : ∀ (d a h : ℕ), MeasurableSet (OAI.Falconer.leftNoncomparableFar d a h) := _c4.t82
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem lintegral_far_split_bands : ∀ (d a h : ℕ) (μ : MeasureTheory.Measure ((OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d)) (F : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d → ENNReal), ∫⁻ (z : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) in OAI.Falconer.farDisplacementRegion d a h, F z ∂μ ≤ ∫⁻ (z : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) in OAI.Falconer.leftNoncomparableFar d a h, F z ∂μ + ∫⁻ (z : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) in OAI.Falconer.rightNoncomparableFar d a h, F z ∂μ + ∑ b ∈ Finset.Icc (a + (9 : ℕ)) (h + (6 : ℕ)), ∫⁻ (z : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) in OAI.Falconer.comparableFarRegion d a h ∩ OAI.Falconer.comparableLengthBand d b, F z ∂μ := _c4.t83
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem lintegral_norm_replacement : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) {U : Set X}, MeasurableSet U → ∀ (f g : X → ℂ) {ε : ℝ}, (0 : ℝ) ≤ ε → (∀ x ∈ U, ‖f x - g x‖ ≤ ε) → ∫⁻ (x : X) in U, ENNReal.ofReal ‖f x‖ ∂μ ≤ ∫⁻ (x : X) in U, ENNReal.ofReal ‖g x‖ ∂μ + ENNReal.ofReal ε * (μ : Set X → ENNReal) U := _c4.t84
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem lintegral_norm_restrict_le_of_bound : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) {U : Set X}, MeasurableSet U → ∀ (f : X → ℂ) {C : ℝ}, (∀ x ∈ U, ‖f x‖ ≤ C) → ∫⁻ (x : X) in U, ENNReal.ofReal ‖f x‖ ∂μ ≤ ENNReal.ofReal C * (μ : Set X → ENNReal) U := _c4.t85
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem maskedCellDistance_finite : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ B, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → (1 : ℕ) ≤ d → ∀ {L : ℝ}, (0 : ℝ) < L → ∀ (X Y : OAI.Falconer.DyadicCube d), (∀ᵐ (z : OAI.Falconer.Space d × OAI.Falconer.Space d) ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier), L ≤ Dist.dist z.1 z.2 * (2 : ℝ) ^ a) → MeasureTheory.IsFiniteMeasure (OAI.Falconer.maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) := _c4.t86
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem maskedStationaryCoefficient_safe : ∀ (m j : ℕ) (B : OAI.Falconer.Space (m + (3 : ℕ)) → ℂ) (e : OAI.Falconer.Space (m + (3 : ℕ))), OAI.Falconer.maskedStationaryCoefficient m j B e = (↑(OAI.Falconer.stationaryPatchMask m e) : ℂ) * OAI.Falconer.quadraticJetCoefficient j fun (u : OAI.Falconer.Space (m + (2 : ℕ))) => OAI.Falconer.safeStationaryDensity m u * B (OAI.Falconer.safeStationaryChart m (e, u)) := _c4.t87
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem mem_validDescriptors : ∀ (N : ℕ) (b : OAI.PlanarFalconer.PolicyDescriptor), b ∈ OAI.Falconer.validDescriptors N ↔ OAI.Falconer.descriptorValid N b := _c4.t88
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem mixed_product_uniform_bound_at : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {f g : E → ℂ} {x : E}, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f x → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g x → ∀ {A B : ℝ}, (0 : ℝ) ≤ A → (0 : ℝ) ≤ B → ∀ (k : ℕ), (∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ A) → (∀ j ≤ k, ‖iteratedFDeriv ℝ j g x‖ ≤ B) → ‖iteratedFDeriv ℝ k (fun (y : E) => f y * g y) x‖ ≤ (2 : ℝ) ^ k * A * B := _c4.t89
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem noncomparable_coefficient_common : ∀ {H W S M c₁ c₂ u v : ℝ}, (0 : ℝ) ≤ H → (0 : ℝ) ≤ W → (0 : ℝ) ≤ S → (0 : ℝ) ≤ M → (0 : ℝ) ≤ c₁ → (0 : ℝ) ≤ c₂ → (0 : ℝ) ≤ u → (0 : ℝ) ≤ v → c₁ ≤ u → c₂ ≤ u → H * c₁ * c₂ * M * v + (4 : ℝ) * W * S * c₁ * ((2 : ℝ) * (Max.max c₁ c₂ * M) + S * c₁) ≤ (H * M * v + (4 : ℝ) * W * S * ((2 : ℝ) * M + S)) * u ^ (2 : ℕ) := _c4.t90
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalized_jet_bound_mono : ∀ {B C A : ℝ}, (0 : ℝ) ≤ B → B ≤ C → (0 : ℝ) < A → ∀ (K p : ℕ), (B ^ K * A⁻¹) ^ p ≤ (C ^ K * A⁻¹) ^ p := _c4.t91
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem poleCutoff_support : ∀ {d : ℕ} (e : (↑(OAI.Falconer.Sphere d) : Type)) (x : OAI.Falconer.Space d), OAI.Falconer.poleCutoff e x ≠ (0 : ℝ) → ‖x - (↑e : OAI.Falconer.Space d)‖ < (1 / 4 : ℝ) := _c4.t92
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem policy_masked_distance_low_band : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ) (J i q a t v : ℕ), a ≤ v → v ≤ t → ∀ (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ OAI.PlanarFalconer.policyDescriptorList A N q a t, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → (1 : ℕ) ≤ d → ∀ (X Y : List (Fin d → Bool)), (∀ᵐ (z : OAI.Falconer.Space d × OAI.Falconer.Space d) ∂(ρ.restrict (Q.descendant X).carrier).prod (ρ.restrict (Q.descendant Y).carrier), (1 : ℝ) ≤ Dist.dist z.1 z.2 * (2 : ℝ) ^ a) → ∀ [MeasureTheory.IsFiniteMeasure (OAI.Falconer.policyMaskedDistance w₀ Q ρ m A N σ J i q a t S (Q.descendant X) (Q.descendant Y))], (1 : ℝ) / (2 : ℝ) ^ a * ∫ (r : ℝ) in Set.Icc (-(2 : ℝ) ^ v) ((2 : ℝ) ^ v), ‖MeasureTheory.charFun (OAI.Falconer.policyMaskedDistance w₀ Q ρ m A N σ J i q a t S (Q.descendant X) (Q.descendant Y)) r‖ ^ (2 : ℕ) ≤ (32 : ℝ) * OAI.PlanarFalconer.binKernelConstant.toReal * (OAI.Falconer.positiveCollisionCount w₀ Q ρ (fun (u : ℝ) => m (u / (↑N : ℝ))) A N σ J (i + (1 : ℕ)) q a v X Y).toReal := _c4.t93
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem policy_masked_distance_low_frequency : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → ∀ (A : ℕ → ℝ) (σ : ℝ) (J i q a t : ℕ), a ≤ N → a ≤ t → ∀ (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ OAI.PlanarFalconer.policyDescriptorList A N q a t, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → (1 : ℕ) ≤ d → ∀ (X Y : List (Fin d → Bool)), X.length = a → Y.length = a → (∀ᵐ (z : OAI.Falconer.Space d × OAI.Falconer.Space d) ∂(ρ.restrict (Q.descendant X).carrier).prod (ρ.restrict (Q.descendant Y).carrier), (1 : ℝ) ≤ Dist.dist z.1 z.2 * (2 : ℝ) ^ a) → ∀ [MeasureTheory.IsFiniteMeasure (OAI.Falconer.policyMaskedDistance w₀ Q ρ m A N σ J i q a t S (Q.descendant X) (Q.descendant Y))], (1 : ℝ) / (2 : ℝ) ^ a * ∫ (r : ℝ) in Set.Icc (-(2 : ℝ) ^ a) ((2 : ℝ) ^ a), ‖MeasureTheory.charFun (OAI.Falconer.policyMaskedDistance w₀ Q ρ m A N σ J i q a t S (Q.descendant X) (Q.descendant Y)) r‖ ^ (2 : ℕ) ≤ (32 : ℝ) * OAI.PlanarFalconer.binKernelConstant.toReal * ((2 : ℝ) ^ N) ^ ((4 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * lam) := _c4.t94
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem positiveCollisionCount_ne_top : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ) (J i q a t : ℕ) (X Y : List (Fin d → Bool)), OAI.Falconer.positiveCollisionCount w₀ Q ρ m A N σ J i q a t X Y ≠ ⊤ := _c4.t95
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem positiveCollisionCount_terminal : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → (0 : ℕ) < N → ∀ (A : ℕ → ℝ) (σ : ℝ) (J i q : ℕ) {a t : ℕ}, a ≤ N → a ≤ t → t ≤ a + (100 : ℕ) * q → ∀ (X Y : List (Fin d → Bool)), X.length = a → Y.length = a → OAI.Falconer.positiveCollisionCount w₀ Q ρ (fun (u : ℝ) => m (u / (↑N : ℝ))) A N σ J i q a t X Y ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ ((100 : ℝ) * (↑q : ℝ) / (↑N : ℝ) + (4 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * lam)) := _c4.t96
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem profileExcess_envelope : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → (0 : ℕ) < N → ∀ {j : ℕ}, j ≤ N → (s - (↑d : ℝ) / (2 : ℝ)) * (↑j : ℝ) / (↑N : ℝ) - ((↑d : ℝ) + (4 : ℝ)) * lam ≤ OAI.Falconer.profileExcess (d := d) m N j := _c4.t97
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem profileExcess_lipschitz : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → (0 : ℕ) < N → ∀ (i j : ℕ), i ≤ N → j ≤ N → |OAI.Falconer.profileExcess (d := d) m N i - OAI.Falconer.profileExcess (d := d) m N j| ≤ (↑d : ℝ) * |(↑i : ℝ) - (↑j : ℝ)| / (↑N : ℝ) := _c4.t98
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem profileExcess_zero : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → OAI.Falconer.profileExcess (d := d) m N (0 : ℕ) = (0 : ℝ) := _c4.t99
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem profile_jetState_terminal : ∀ {n K L : ℕ} {D : ℝ} (F : Finset OAI.PlanarFalconer.PolicyDescriptor) (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → (0 : ℕ) < N → ∀ (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ {A : ℝ}, (0 : ℝ) < A → ∀ {a q : ℕ}, a ≤ N → ∀ (X Y : List (Fin (n + (2 : ℕ)) → Bool)), X.length = a → Y.length = a → ∀ v ≤ (↑a : ℝ) + (100 : ℝ) * (↑q : ℝ), ∀ (Ψ : ℝ → ℝ) {W : ℝ}, (0 : ℝ) ≤ W → (∀ (t : ℝ), Ψ t ≤ W) → (∀ (t : ℝ), (4 : ℝ) < t → Ψ t = (0 : ℝ)) → OAI.Falconer.jetStateEnvelope n K L D F F Q ρ (fun (t : ℝ) => m (t / (↑N : ℝ))) N σ J i S A (ρ.restrict (Q.descendant X).carrier) (ρ.restrict (Q.descendant Y).carrier) (OAI.Falconer.profileModelMass m N a) (OAI.Falconer.profileModelMass m N a) (↑a : ℝ) v Ψ ≤ (4 : ℝ) * W * (OAI.Falconer.descriptorJetBound (n + (2 : ℕ)) K ^ K * A⁻¹) ^ (4 : ℕ) * (OAI.Falconer.sphereMeasure (n + (2 : ℕ))).real Set.univ ^ (2 : ℕ) * ((2 : ℝ) ^ N) ^ ((100 : ℝ) * (↑(n + (2 : ℕ)) : ℝ) * (↑q : ℝ) / (↑N : ℝ) + (4 : ℝ) * ((↑(n + (2 : ℕ)) : ℝ) + (1 : ℝ)) * lam) := _c4.t100
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem profile_near_jetState : ∀ {n K L : ℕ} {D : ℝ} {F : Finset OAI.PlanarFalconer.PolicyDescriptor} (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → (0 : ℕ) < N → ∀ (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ {A : ℝ}, (0 : ℝ) < A → ∀ {a p : ℕ}, a ≤ p → p ≤ N → ∀ (X Y : List (Fin (n + (2 : ℕ)) → Bool)), X.length = a → Y.length = a → ∀ (v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (f g : OAI.Falconer.DescriptorJetSymbol n K L F D), OAI.Falconer.profileNearEnergy (Q.descendant X) (Q.descendant Y) ρ m N a p v Ψ (f.value Q ρ (fun (t : ℝ) => m (t / (↑N : ℝ))) N σ J i S A) (g.value Q ρ (fun (t : ℝ) => m (t / (↑N : ℝ))) N σ J i S A) ≤ (↑(((2 : ℕ) * ((10 : ℕ) * (n + (2 : ℕ) + (1 : ℕ))) + (1 : ℕ)) ^ ((2 : ℕ) * (n + (2 : ℕ)))) : ℝ) * ((2 : ℝ) ^ N) ^ ((-2 : ℝ) * (OAI.Falconer.profileExcess (d := n + 2) m N p - OAI.Falconer.profileExcess (d := n + 2) m N a) + (4 : ℝ) * ((↑(n + (2 : ℕ)) : ℝ) + (1 : ℝ)) * lam) * ((OAI.Falconer.descriptorJetBound (n + (2 : ℕ)) K ^ K) ^ (2 : ℕ) * (OAI.Falconer.descriptorJetBound (n + (2 : ℕ)) K ^ K) ^ (2 : ℕ) * OAI.Falconer.childJetStateMaximum n K L D ({b ∈ F | p < OAI.PlanarFalconer.descriptorAnchor b}) Q ρ (fun (t : ℝ) => m (t / (↑N : ℝ))) N σ J i S A X Y (p - a) (OAI.Falconer.profileModelMass m N p) (↑p : ℝ) v Ψ) := _c4.t101
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem rightNoncomparableFar_lower : ∀ {d a h : ℕ} {z : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d}, z ∈ OAI.Falconer.rightNoncomparableFar d a h → (4 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (2 : ℝ) ^ (-(↑h : ℝ)) ≤ Dist.dist z.2.1 z.2.2 := _c4.t102
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem rightNoncomparableFar_measurable : ∀ (d a h : ℕ), MeasurableSet (OAI.Falconer.rightNoncomparableFar d a h) := _c4.t103
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem safeStationaryChart_zero : ∀ (m : ℕ) (e : (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)), ‖(↑e : OAI.Falconer.Space (m + (3 : ℕ))) - (↑(OAI.Falconer.gnomonicChart (0 : OAI.Falconer.Space (m + (2 : ℕ)))) : OAI.Falconer.Space (m + (2 : ℕ) + (1 : ℕ)))‖ ≤ (1 / 2 : ℝ) → OAI.Falconer.safeStationaryChart m ((↑e : OAI.Falconer.Space (m + (3 : ℕ))), (0 : OAI.Falconer.Space (m + (2 : ℕ)))) = (↑e : OAI.Falconer.Space (m + (3 : ℕ))) := _c4.t104
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem separated_cell_distance_bounds : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (a : ℕ) (X Y : List (Fin d → Bool)), X.length = a → Y.length = a → (125 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (Q.descendant X).side ≤ ‖(Q.descendant X).center - (Q.descendant Y).center‖ → ‖(Q.descendant X).center - (Q.descendant Y).center‖ ≤ (2000 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (Q.descendant X).side → ∀ {x y : OAI.Falconer.Space d}, x ∈ (Q.descendant X).carrier → y ∈ (Q.descendant Y).carrier → (100 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) ≤ Dist.dist x y * (2 : ℝ) ^ a ∧ Dist.dist x y * (2 : ℝ) ^ a ≤ (2002 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) := _c4.t105
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem shell_regime_of_lower_distance : ∀ {Ψ : ℝ → ℝ}, (∀ (s : ℝ), Ψ s ≠ (0 : ℝ) → s ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ (v D base κ ℓ d : ℝ), (0 : ℝ) < ℓ → ℓ ≤ d → (1 : ℝ) ≤ (2 : ℝ) ^ v / (4 : ℝ) * ℓ → D ^ (2 : ℕ) / ((2 : ℝ) ^ v / (4 : ℝ) * ℓ) ≤ base ^ (-κ) → ∀ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) ≠ (0 : ℝ) → (1 : ℝ) ≤ r * d ∧ D ^ (2 : ℕ) / (r * d) ≤ base ^ (-κ) := _c4.t106
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem spatialEndpointFamily_measurable : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] (M s : ℝ) (b : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b) → Measurable (OAI.Falconer.spatialEndpointFamily μ M s b) := _c4.t107
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem spatialEndpointFamily_norm_le : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] {M : ℝ}, (0 : ℝ) < M → ∀ (s : ℝ) (b : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ) {B : ℝ}, (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b x w‖ ≤ B) → ∀ (p : OAI.Falconer.Space d × ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖OAI.Falconer.spatialEndpointFamily μ M s b p‖ ≤ B * μ.real Set.univ / M := _c4.t108
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem spatialFourierCoeff_integrable : ∀ {d : ℕ} (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ), MeasureTheory.Integrable (⇑(OAI.Falconer.spatialFourierCoeff δ L hδ hL j) : OAI.Falconer.Space d → ℂ) MeasureTheory.MeasureSpace.volume := _c4.t109
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem spatialSharedAmplitude_measurable : ∀ {d : ℕ} (c : OAI.Falconer.Space d → ℂ), Measurable c → ∀ (U V : OAI.Falconer.Space d × ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable U → Measurable V → Measurable (OAI.Falconer.spatialSharedAmplitude c U V) := _c4.t110
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem spatial_fourier_shared_shell_le : ∀ {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ) (U V : OAI.Falconer.Space d × ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable U → Measurable V → ∀ {B C : ℝ}, (0 : ℝ) ≤ B → (0 : ℝ) ≤ C → (∀ (z : OAI.Falconer.Space d × ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖U z‖ ≤ B) → (∀ (z : OAI.Falconer.Space d × ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖V z‖ ≤ C) → ∀ (E : ℝ), (∀ (ξ : OAI.Falconer.Space d), (OAI.Falconer.independentAngularEnergy a v Ψ (fun (p : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => U (ξ, p)) fun (p : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => V (ξ, p)) ≤ E) → (2 : ℝ) ^ ((↑d : ℝ) * (v - a)) * ∫ (r : ℝ), ‖OAI.Falconer.spatialSharedAmplitude (⇑(OAI.Falconer.spatialFourierCoeff δ L hδ hL j) : OAI.Falconer.Space d → ℂ) U V r‖ ^ (2 : ℕ) ∂OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ ≤ OAI.Falconer.spatialFourierCost (d := d) δ L hδ hL j ^ (2 : ℕ) * E := _c4.t111
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem spatial_inverse_endpoint_separation : ∀ {d : ℕ} (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ) {s : ℝ}, (0 : ℝ) < s → ∀ (μ ν : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν], (∀ᵐ (z : OAI.Falconer.Space d × OAI.Falconer.Space d) ∂μ.prod ν, δ ≤ Dist.dist z.1 z.2 / s ∧ Dist.dist z.1 z.2 / s ≤ L) → ∀ (M P : ℝ) (b c : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b) → Measurable (Function.uncurry c) → ∀ {B C : ℝ}, (0 : ℝ) ≤ B → (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b x w‖ ≤ B) → (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖c x w‖ ≤ C) → ∀ (r : ℝ) (w : (↑(OAI.Falconer.Sphere d) : Type)), (M⁻¹ * P⁻¹) • ∫ (z : OAI.Falconer.Space d × OAI.Falconer.Space d), (↑((Dist.dist z.1 z.2 / s) ^ j)⁻¹ : ℂ) * (Complex.exp (Complex.I * (↑(r * Inner.inner ℝ (↑w : OAI.Falconer.Space d) (z.1 - z.2)) : ℂ)) * (b z.1 w * Star.star (c z.2 w))) ∂μ.prod ν = ∫ (ξ : OAI.Falconer.Space d), (OAI.Falconer.spatialFourierCoeff δ L hδ hL j : OAI.Falconer.Space d → ℂ) ξ * (OAI.Falconer.endpointTransform μ M (fun (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.spatialFourierPhase s ξ x * b x w) r w * Star.star (OAI.Falconer.endpointTransform ν P (fun (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.spatialFourierPhase s ξ x * c x w) r w)) := _c4.t112
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sqrt_dimension_le : ∀ (d : ℕ), √(↑d : ℝ) ≤ (↑d : ℝ) + (1 : ℝ) := _c4.t113
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem stationary_normalized_coefficient_le : ∀ {p q j : ℕ}, p + q ≤ (2 : ℕ) * j → ∀ {Λ D : ℝ}, (0 : ℝ) < Λ → (1 : ℝ) ≤ D → ∀ (h : ℝ), Λ ^ h * (Λ ^ j)⁻¹ * D ^ (p + q) ≤ Λ ^ h * (D ^ (2 : ℕ) / Λ) ^ j := _c4.t114
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_all_tests_restoration : ∀ {d : ℕ} {σ : ℝ}, (0 : ℝ) < σ → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (profile : ℝ → ℝ), ∀ F ⊆ OAI.Falconer.validDescriptors N, ∀ (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ F, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → ∀ (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (G : Set (OAI.Falconer.Space d × OAI.Falconer.Space d)) (x y : OAI.Falconer.Space d), x ∈ Q.carrier → x ≠ y → (x, y) ∈ G → (x, y) ∉ OAI.Falconer.allDescriptorTestBad w₀ Q ρ profile N σ J G → OAI.Falconer.descriptorAmbientProduct Q ρ profile N σ J (0 : ℕ) F S x (NormedSpace.normalize (x - y)) = (1 : ℝ) := _c4.t115
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_descriptor_global_scale : ∀ (d K P : ℕ) {σ : ℝ}, (0 : ℝ) < σ → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (f : ℝ → ℝ) (J i L : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), B.card ≤ (N + (1 : ℕ)) ^ P → (∀ b ∈ B, OAI.PlanarFalconer.descriptorLength b ≤ L) → (∀ b ∈ B, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ (x z : OAI.Falconer.Space d), ∀ k ≤ K, ‖iteratedFDeriv ℝ k (fun (w : OAI.Falconer.Space d) => (↑(OAI.Falconer.descriptorAmbientProduct Q ρ f N σ J i B S x w) : ℂ)) z‖ ≤ OAI.Falconer.descriptorDerivativeScale N σ L ^ k := _c4.t116
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_policy_prefix_lowpass : ∀ (d : ℕ), (1 : ℕ) ≤ d → ∀ {σ : ℝ}, (0 : ℝ) < σ → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (C : ℝ), (0 : ℝ) < C ∧ ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ) (q i a t : ℕ), (0 : ℕ) < q → t ≤ N → a ≤ t → ∀ (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ OAI.PlanarFalconer.policyDescriptorList A N q a t, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → ∀ (X Y : List (Fin d → Bool)), X.length = a → Y.length = a → (125 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (Q.descendant X).side ≤ ‖(Q.descendant X).center - (Q.descendant Y).center‖ → ‖(Q.descendant X).center - (Q.descendant Y).center‖ ≤ (2000 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (Q.descendant X).side → (OAI.Falconer.positiveCollisionCount w₀ Q ρ (fun (u : ℝ) => m (u / (↑N : ℝ))) A N σ J i q a t X Y).toReal ≤ C / (2 : ℝ) ^ a * ∫ (r : ℝ) in Set.Icc (-(2 : ℝ) ^ t) ((2 : ℝ) ^ t), ‖MeasureTheory.charFun (OAI.Falconer.policyMaskedDistance w₀ Q ρ m A N σ J i q a t S (Q.descendant X) (Q.descendant Y)) r‖ ^ (2 : ℕ) := _c4.t117
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_policy_suffix_count : ∀ {d : ℕ} {σ : ℝ}, (0 : ℝ) < σ → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ) (q a p t i : ℕ), (0 : ℕ) < q → t ≤ N → a + (100 : ℕ) * q < t → p = OAI.PlanarFalconer.policyDepth A N q a t → a + t < (2 : ℕ) * p → i ≤ J → ∀ (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (X Y : List (Fin d → Bool)), X.length = a → Y.length = a → (125 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (Q.descendant X).side ≤ ‖(Q.descendant X).center - (Q.descendant Y).center‖ → OAI.Falconer.positiveCollisionCount w₀ Q ρ m A N σ J i q a t X Y ≤ (↑(OAI.PlanarFalconer.bandOffsets ((100 : ℝ) * ((↑d : ℝ) + (1 : ℝ)))).card : ENNReal) * (↑(OAI.PlanarFalconer.bandOffsets (3 : ℝ)).card : ENNReal) * ENNReal.ofReal (((2 : ℝ) ^ N) ^ (OAI.Falconer.Regularization.profileDrop m N ((↑d : ℝ) / (2 : ℝ)) p t + (1000 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * σ)) * OAI.Falconer.positiveCollisionCount w₀ Q ρ m A N σ J (i + (1 : ℕ)) q a p X Y := _c4.t118
end OAI.Falconer
end
section
namespace OAI
namespace Falconer
theorem descriptorDerivativeScale_inverse_regime (N L : ℕ) {σ q : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hLN : L ≤ N)
    (hq : 20*σ*(N : ℝ) ≤ q) (hL : (L : ℝ) ≤ q/2+σ*(N : ℝ)) :
    1 ≤ descriptorDerivativeScale N σ L ∧
      descriptorDerivativeScale N σ L ≤ ((2 : ℝ)^N)^2 ∧
      (descriptorDerivativeScale N σ L)^2/(2 : ℝ)^q ≤ ((2 : ℝ)^N)^(-18*σ) :=
  ⟨descriptorDerivativeScale_ge_one N hσ.le L,
    descriptorDerivativeScale_le_square N L hσ.le hσ1 hLN,
    descriptorDerivativeScale_inverse_ratio N L hσ.le hq hL⟩
theorem eventual_descriptor_inverse_frequency {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (L : ℕ) (q Λ : ℝ), L ≤ N →
      20*σ*(N : ℝ) ≤ q → (L : ℝ) ≤ q/2+σ*(N : ℝ) →
      (2 : ℝ)^q/4 ≤ Λ →
      1 ≤ descriptorDerivativeScale N σ L ∧
      descriptorDerivativeScale N σ L ≤ ((2 : ℝ)^N)^2 ∧
      1 ≤ Λ ∧ (descriptorDerivativeScale N σ L)^2/Λ ≤ ((2 : ℝ)^N)^(-17*σ) := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hσ 4
  refine ⟨N₀,?_⟩
  intro N hN L q Λ hLN hq hL hΛ
  obtain ⟨hD,hDupper,hratio⟩ := descriptorDerivativeScale_inverse_regime N L hσ hσ1 hLN hq hL
  have hσN : 0 ≤ σ*(N : ℝ) := mul_nonneg hσ.le (Nat.cast_nonneg _)
  have hRq : ((2 : ℝ)^N)^σ ≤ (2 : ℝ)^q := by
    rw [(Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) N σ).symm]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith
  have hfour : 4 ≤ (2 : ℝ)^q := (hN₀ N hN).trans hRq
  have hΛ1 : 1 ≤ Λ := (by linarith : (1 : ℝ) ≤ (2 : ℝ)^q/4).trans hΛ
  refine ⟨hD,hDupper,hΛ1,?_⟩
  calc
    _ ≤ (descriptorDerivativeScale N σ L)^2/((2 : ℝ)^q/4) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hΛ
    _ = 4*((descriptorDerivativeScale N σ L)^2/(2 : ℝ)^q) := by ring
    _ ≤ 4*((2 : ℝ)^N)^(-18*σ) := mul_le_mul_of_nonneg_left hratio (by norm_num)
    _ ≤ ((2 : ℝ)^N)^σ*((2 : ℝ)^N)^(-18*σ) :=
      mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
    _ = ((2 : ℝ)^N)^(-17*σ) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring
theorem dyadic_shell_frequency_lower {a v r : ℝ} (hr : (2 : ℝ)^v/4 ≤ r) :
    (2 : ℝ)^(v-a)/4 ≤ r*(2 : ℝ)^(-a) := by
  calc
    _ = ((2 : ℝ)^v/4)*(2 : ℝ)^(-a) := by
      rw [div_mul_eq_mul_div,← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace PolicyJetData
variable {m : ℕ}
theorem root_list (P : PolicyJetData m) (hleft : P.a₀ = P.a) (hright : P.t₀ = P.t) :
    P.list = PlanarFalconer.policyDescriptorList P.policy P.N P.q P.a P.t := by
  unfold list PlanarFalconer.remainingPolicyDescriptors
  rw [hleft,hright]
  apply Finset.filter_eq_self.mpr
  intro b hb
  exact PlanarFalconer.policyDescriptor_anchor_gt_left P.policy P.q_pos hb
end PolicyJetData
theorem exists_policy_positive_band_bound (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ P : PolicyJetData m, P.σ = σ → P.J = J → N₀ ≤ P.N →
      P.a₀ = P.a → P.t₀ = P.t → P.a ≤ P.t →
      (∀ b ∈ P.list, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
      ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ ≤
        2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side →
      ∀ (w₀ : Sphere (m+3)) (D H : ℝ), 0 ≤ D → 0 ≤ H →
      (∀ v ∈ Finset.Ioc P.a P.t, σ*P.N ≤ (P.t:ℝ)-v →
        (positiveCollisionCount w₀ P.Q P.ρ (fun u => P.profile (u/P.N)) P.policy
          P.N P.σ P.J (P.i+1) P.q P.a v P.X P.Y).toReal ≤ D) →
      (∀ v ∈ Finset.Ioc P.a P.t, (P.t:ℝ)-v < σ*P.N →
        (2:ℝ)^(-(P.a:ℝ))*(∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^((v:ℝ)+1)),
          ‖charFun (P.maskedLaw w₀) r‖^2) ≤ H) →
      P.positiveCount w₀ ≤ C*(1+2*(P.N:ℝ))*
        (((2:ℝ)^P.N)^(4*(((m+3:ℕ):ℝ)+1)*P.lam)+D+H) := by
  obtain ⟨C₀,hC₀,N₀,hfourier⟩ := uniform_policy_prefix_lowpass (m+3) (by omega) hσ hJ
  let c : ℝ := 32*PlanarFalconer.binKernelConstant.toReal
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨C₀*(1+c),by positivity,N₀,?_⟩
  intro P hσP hJP hN hleft hright hat hcover hlo hhi w₀ D H hD hH hlow hhigh
  let := P.regular.probability
  have htN : P.t ≤ P.N := by rw [← hright]; exact P.base_N
  have hlist := P.root_list hleft hright
  have hcover' : ∀ b ∈ PlanarFalconer.policyDescriptorList P.policy P.N P.q P.a P.t,
      ∀ w : Sphere (m+3), ∃ c ∈ P.masks b, dist w c ≤ descriptorMaskRadius P.N P.σ b/2 := by
    simpa only [← hlist] using hcover
  have hsep : ∀ᵐ z ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
      (P.ρ.restrict (P.Q.descendant P.Y).carrier), 1 ≤ dist z.1 z.2*(2:ℝ)^P.a := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (P.Q.descendant P.X).measurable),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (P.Q.descendant P.Y).measurable)] with z hx hy
    have hb := separated_cell_distance_bounds P.Q P.unit P.a P.X P.Y
      P.X_length P.Y_length hlo hhi hx hy
    exact (by have := Nat.cast_nonneg (α := ℝ) (m+3); nlinarith :
      (1:ℝ) ≤ 100*(((m+3:ℕ):ℝ)+1)).trans hb.1
  let := maskedCellDistance_finite w₀ P.Q P.ρ P.profile P.N P.σ P.J P.i P.a
    P.list P.masks hcover (by omega) (by norm_num : (0:ℝ) < 1)
    (P.Q.descendant P.X) (P.Q.descendant P.Y) hsep
  have hlaw : P.maskedLaw w₀ = policyMaskedDistance w₀ P.Q P.ρ P.profile P.policy
      P.N P.σ P.J P.i P.q P.a P.t P.masks (P.Q.descendant P.X) (P.Q.descendant P.Y) := by
    unfold PolicyJetData.maskedLaw policyMaskedDistance
    rw [hlist]
  let : IsFiniteMeasure (P.maskedLaw w₀) := by unfold PolicyJetData.maskedLaw; infer_instance
  let : IsFiniteMeasure (policyMaskedDistance w₀ P.Q P.ρ P.profile P.policy
      P.N P.σ P.J P.i P.q P.a P.t P.masks (P.Q.descendant P.X) (P.Q.descendant P.Y)) := by
    rw [← hlaw]; infer_instance
  let F : ℝ := ((2:ℝ)^P.N)^(4*(((m+3:ℕ):ℝ)+1)*P.lam)
  let B : ℝ := F+D+H
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hFB : F ≤ B := by dsimp [B]; linarith
  have hDB : D ≤ B := by dsimp [B]; linarith
  have hHB : H ≤ B := by dsimp [B]; linarith
  have hbase := policy_masked_distance_low_frequency w₀ P.Q P.ρ P.regular P.policy
    P.σ P.J P.i P.q P.a P.t (hat.trans htN) hat P.masks hcover' (by omega)
    P.X P.Y P.X_length P.Y_length hsep
  have hbase' : (2:ℝ)^(-(P.a:ℝ))*(∫ r in Icc (-((2:ℝ)^P.a)) ((2:ℝ)^P.a),
      ‖charFun (P.maskedLaw w₀) r‖^2) ≤ (1+c)*B := by
    rw [hlaw]
    have hp : (2:ℝ)^(-(P.a:ℝ)) = 1/(2:ℝ)^P.a := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
    rw [hp]
    exact hbase.trans (by change c*F ≤ _; nlinarith [mul_nonneg hc (sub_nonneg.mpr hFB)])
  have hshell : ∀ v ∈ Finset.Ioc P.a P.t,
      (2:ℝ)^(-(P.a:ℝ))*(∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^v),
        ‖charFun (P.maskedLaw w₀) r‖^2) ≤ (1+c)*B := by
    intro v hv
    by_cases hgap : σ*P.N ≤ (P.t:ℝ)-v
    · have hb := policy_masked_distance_low_band w₀ P.Q P.ρ P.profile P.policy P.N P.σ
        P.J P.i P.q P.a P.t v (Finset.mem_Ioc.mp hv).1.le (Finset.mem_Ioc.mp hv).2
        P.masks hcover' (by omega) P.X P.Y hsep
      have hsmall := mul_le_mul_of_nonneg_left (PlanarFalconer.fourier_shell_le_band (P.maskedLaw w₀) v)
        (show 0 ≤ (2:ℝ)^(-(P.a:ℝ)) by positivity)
      have hp : (2:ℝ)^(-(P.a:ℝ)) = 1/(2:ℝ)^P.a := by
        rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
      rw [hlaw,hp] at hsmall
      have hb' : _ ≤ (1+c)*B := (hsmall.trans hb).trans (by
        have hh := hlow v hv hgap
        change c*_ ≤ (1+c)*B
        nlinarith [mul_nonneg hc (sub_nonneg.mpr (hh.trans hDB))])
      simpa only [hlaw,hp] using hb'
    · exact (mul_le_mul_of_nonneg_left (PlanarFalconer.fourier_shell_le_expanded (P.maskedLaw w₀) v)
        (show 0 ≤ (2:ℝ)^(-(P.a:ℝ)) by positivity)).trans
        ((hhigh v hv (lt_of_not_ge hgap)).trans (by nlinarith [mul_nonneg hc hB]))
  have hband := PlanarFalconer.finite_fourier_band_bound (P.maskedLaw w₀) hat htN
    (mul_nonneg (by positivity) hB) hbase' hshell
  have hf := hfourier P.N hN w₀ P.Q P.unit P.ρ P.profile P.policy P.q P.i P.a P.t
    P.q_pos htN hat P.masks (by simpa only [hσP] using hcover') P.X P.Y
    P.X_length P.Y_length hlo hhi
  rw [← hσP,← hJP,← hlaw] at hf
  have hp : C₀/(2:ℝ)^P.a = C₀*(2:ℝ)^(-(P.a:ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,div_eq_mul_inv]
  rw [hp,mul_assoc] at hf
  apply hf.trans
  convert mul_le_mul_of_nonneg_left hband hC₀.le using 1
  dsimp [B,F]
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped ContDiff
namespace MaskJetExpansion
variable {ι : Type} {X E H : Type} {d : ℕ}
  [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
theorem value_contDiff (S : MaskJetExpansion ι d E) (B : ι → X → Space d → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) :
    ContDiff ℝ ∞ (S.value B x) :=
  ContDiff.sum (fun a _ => (S.term a).value_contDiff B hB x)
theorem product_hasOrder : (product : MaskJetExpansion ι d (Space d)).HasOrder 0 := by
  intro a
  simp [product,MaskJetTerm.order,MaskJetIndex.zero]
theorem derivative_value [DecidableEq ι] (S : MaskJetExpansion ι d E)
    (B : ι → X → Space d → ℂ) (hB : ∀ i x, ContDiff ℝ ∞ (B i x))
    (v : E) (x : X) (z : E) :
    (S.derivative v).value B x z = fderiv ℝ (S.value B x) z v := by
  change (∑ a : S.index × (Unit ⊕ (ι × Fin d)),
    ((S.term a.1).derivativeTerm v a.2).value B x z) = _
  rw [Fintype.sum_prod_type]
  simp_rw [MaskJetTerm.derivative_value _ _ hB]
  change _ = fderiv ℝ (fun z => ∑ a : S.index, (S.term a).value B x z) z v
  rw [fderiv_fun_sum (fun a _ =>
    ((S.term a).value_contDiff B hB x).differentiable (by simp) |>.differentiableAt)]
  simp only [sum_apply]
theorem HasOrder.mulFixed {S : MaskJetExpansion ι d E} {K : ℕ}
    (h : S.HasOrder K) (c : E → ℂ) (hc : ContDiff ℝ ∞ c) :
    (S.mulFixed c hc).HasOrder K := h
theorem HasOrder.pullback {S : MaskJetExpansion ι d E} {K : ℕ}
    (h : S.HasOrder K) (g : H → E) (hg : ContDiff ℝ ∞ g) :
    (S.pullback g hg).HasOrder K := h
theorem sum_hasOrder {J : Type} [Fintype J] (S : J → MaskJetExpansion ι d E)
    {K : ℕ} (h : ∀ j, (S j).HasOrder K) : (sum S).HasOrder K :=
  fun a => h a.1 a.2
theorem HasOrder.derivative [DecidableEq ι] {S : MaskJetExpansion ι d E} {K : ℕ}
    (h : S.HasOrder K) (v : E) : (S.derivative v).HasOrder (K+1) :=
  fun a => ((S.term a.1).derivativeTerm_order v a.2).trans (Nat.add_le_add_right (h a.1) 1)
theorem laplacian_value [DecidableEq ι] {n : ℕ} (S : MaskJetExpansion ι d E)
    (v : Fin n → E) (B : ι → X → Space d → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (z : E) :
    (S.laplacian v).value B x z = directionalLaplacian v (S.value B x) z := by
  rw [laplacian,sum_value,directionalLaplacian,directionalLaplacianTrace_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [derivative_value _ _ hB]
  have he : (S.derivative (v j)).value B x = fun z => fderiv ℝ (S.value B x) z (v j) :=
    funext (derivative_value S B hB (v j) x)
  rw [he]
  have hdf : Differentiable ℝ (fderiv ℝ (S.value B x)) :=
    ((S.value_contDiff B hB x).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hc := ((ContinuousLinearMap.apply ℝ ℂ (v j)).hasFDerivAt.comp z
    hdf.differentiableAt.hasFDerivAt).fderiv
  have hv := congrArg (fun T : E →L[ℝ] ℂ => T (v j)) hc
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply] using hv
theorem HasOrder.laplacian [DecidableEq ι] {n : ℕ} {S : MaskJetExpansion ι d E}
    {K : ℕ} (h : S.HasOrder K) (v : Fin n → E) : (S.laplacian v).HasOrder (K+2) :=
  sum_hasOrder _ (fun j => (h.derivative (v j)).derivative (v j))
theorem iteratedLaplacian_value [DecidableEq ι] {n : ℕ} (S : MaskJetExpansion ι d E)
    (v : Fin n → E) (j : ℕ) (B : ι → X → Space d → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) :
    (S.iteratedLaplacian v j).value B x = (directionalLaplacian v)^[j] (S.value B x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [MaskJetExpansion.iteratedLaplacian,Function.iterate_succ_apply']
    funext z
    rw [laplacian_value _ _ _ hB]
    change directionalLaplacian v ((S.iteratedLaplacian v j).value B x) z = _
    rw [ih]
theorem HasOrder.iteratedLaplacian [DecidableEq ι] {n : ℕ} {S : MaskJetExpansion ι d E}
    {K : ℕ} (h : S.HasOrder K) (v : Fin n → E) (j : ℕ) :
    (S.iteratedLaplacian v j).HasOrder (K+2*j) := by
  induction j with
  | zero => simpa only [MaskJetExpansion.iteratedLaplacian,Function.iterate_zero_apply,mul_zero,Nat.add_zero] using h
  | succ j ih =>
    have hh := ih.laplacian v
    rw [show K+2*j+2 = K+2*(j+1) by omega] at hh
    simpa only [MaskJetExpansion.iteratedLaplacian,Function.iterate_succ_apply'] using hh
theorem stationaryJet_value [DecidableEq ι] (m j : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) (B : ι → X → Space d → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (e : Space (m+3)) :
    (S.stationaryJet m j).value B x e = maskedStationaryCoefficient m j (S.value B x) e := by
  rw [maskedStationaryCoefficient_safe]
  rw [stationaryJet,mulFixed_value,pullback_value,iteratedLaplacian_value _ _ _ _ hB]
  rw [iteratedDirectionalLaplacian_vertical]
  · simp only [mulFixed_value,pullback_value,quadraticJetCoefficient,
      SmoothSeparation.stationaryJetMultiplier,SmoothSeparation.stationaryJointDensity]
    ring
  · exact value_contDiff _ B hB x
theorem HasOrder.stationaryJet [DecidableEq ι] {m j K : ℕ}
    {S : MaskJetExpansion ι d (Space (m+3))} (h : S.HasOrder K) :
    (S.stationaryJet m j).HasOrder (K+2*j) := by
  unfold MaskJetExpansion.stationaryJet
  exact (((h.pullback _ (safeStationaryChart_contDiff m)).mulFixed _
    (SmoothSeparation.stationaryJointDensity_contDiff m)).iteratedLaplacian _ j).pullback _
      (contDiff_id.prodMk contDiff_const) |>.mulFixed _
        (SmoothSeparation.stationaryJetMultiplier_contDiff m j)
theorem inverse_value [DecidableEq ι] (m j : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) (B : ι → X → Space d → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (e : Space (m+3)) :
    (S.inverse m j).value B x e = localInverseAmplitude m (S.value B x) j e := by
  induction j using Nat.strong_induction_on generalizing e with
  | h j ih =>
    cases j with
    | zero => rw [inverse,mulFixed_value,localInverseAmplitude]
    | succ j =>
      rw [inverse,mulFixed_value,sum_value,localInverseAmplitude]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro h _
      rw [stationaryJet_value _ _ _ _ hB]
      have he : (S.inverse m (j-h)).value B x = localInverseAmplitude m (S.value B x) (j-h) := by
        funext z
        exact ih (j-h) (by have hh := h.isLt; omega) z
      rw [he]
theorem HasOrder.inverse [DecidableEq ι] {m K : ℕ}
    {S : MaskJetExpansion ι d (Space (m+3))} (h : S.HasOrder K) (j : ℕ) :
    (S.inverse m j).HasOrder (K+2*j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [MaskJetExpansion.inverse]
      exact h.mulFixed _ _
    | succ j =>
      rw [MaskJetExpansion.inverse]
      apply HasOrder.mulFixed
      apply sum_hasOrder
      intro k
      have hk := (ih (j-k) (by have hi := k.isLt; omega)).stationaryJet (j := (k:ℕ)+1)
      rwa [show K+2*(j-k)+2*((k:ℕ)+1) = K+2*(j+1) by have hi := k.isLt; omega] at hk
omit [Fintype ι] in
theorem product_hasPointAt (z : Space d) :
    (product : MaskJetExpansion ι d (Space d)).HasPointAt z z := fun _ => rfl
omit [Fintype ι] in
theorem HasPointAt.mulFixed {S : MaskJetExpansion ι d E} {z : E} {p : Space d}
    (h : S.HasPointAt z p) (c : E → ℂ) (hc : ContDiff ℝ ∞ c) :
    (S.mulFixed c hc).HasPointAt z p := h
omit [Fintype ι] in
theorem HasPointAt.pullback {S : MaskJetExpansion ι d E} {g : H → E}
    {z : H} {p : Space d} (h : S.HasPointAt (g z) p) (hg : ContDiff ℝ ∞ g) :
    (S.pullback g hg).HasPointAt z p := h
omit [Fintype ι] in
theorem sum_hasPointAt {J : Type} [Fintype J] (S : J → MaskJetExpansion ι d E)
    {z : E} {p : Space d} (h : ∀ j, (S j).HasPointAt z p) :
    (sum S).HasPointAt z p := fun a => h a.1 a.2
theorem HasPointAt.derivative [DecidableEq ι] {S : MaskJetExpansion ι d E}
    {z : E} {p : Space d} (h : S.HasPointAt z p) (v : E) :
    (S.derivative v).HasPointAt z p := by
  intro a
  rcases a with ⟨a,b⟩
  rcases b with b | ⟨i,j⟩ <;> exact h a
theorem HasPointAt.laplacian [DecidableEq ι] {n : ℕ}
    {S : MaskJetExpansion ι d E} {z : E} {p : Space d}
    (h : S.HasPointAt z p) (v : Fin n → E) : (S.laplacian v).HasPointAt z p :=
  sum_hasPointAt _ (fun j => (h.derivative (v j)).derivative (v j))
theorem HasPointAt.iteratedLaplacian [DecidableEq ι] {n : ℕ}
    {S : MaskJetExpansion ι d E} {z : E} {p : Space d}
    (h : S.HasPointAt z p) (v : Fin n → E) (j : ℕ) :
    (S.iteratedLaplacian v j).HasPointAt z p := by
  induction j with
  | zero => exact h
  | succ j ih =>
    simpa only [MaskJetExpansion.iteratedLaplacian,Function.iterate_succ_apply'] using
      ih.laplacian v
theorem HasPointAt.stationaryJet [DecidableEq ι] {m j : ℕ}
    {S : MaskJetExpansion ι d (Space (m+3))} {p : Space d}
    {e : Sphere (m+3)} (h : S.HasPointAt e p)
    (he : ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/2) :
    (S.stationaryJet m j).HasPointAt e p := by
  have hchart : S.HasPointAt (safeStationaryChart m (e,0)) p := by
    simpa only [safeStationaryChart_zero m e he] using h
  unfold MaskJetExpansion.stationaryJet
  have hT := (hchart.pullback (g := safeStationaryChart m) (z := (e,0))
    (safeStationaryChart_contDiff m)).mulFixed
      (SmoothSeparation.stationaryJointDensity m)
      (SmoothSeparation.stationaryJointDensity_contDiff m)
  have hU := (hT.iteratedLaplacian (verticalDirections (m+2)) j).pullback
    (g := fun z : Space (m+3) => (z,(0 : Space (m+2)))) (z := (e : Space (m+3)))
    (contDiff_id.prodMk contDiff_const)
  exact hU.mulFixed (SmoothSeparation.stationaryJetMultiplier m j)
    (SmoothSeparation.stationaryJetMultiplier_contDiff m j)
theorem HasPointAt.inverse [DecidableEq ι] {m : ℕ}
    {S : MaskJetExpansion ι d (Space (m+3))} {p : Space d} {e : Sphere (m+3)}
    (h : S.HasPointAt e p)
    (he : ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/2)
    (j : ℕ) : (S.inverse m j).HasPointAt e p := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [MaskJetExpansion.inverse]
      exact h.mulFixed _ _
    | succ j =>
      rw [MaskJetExpansion.inverse]
      apply HasPointAt.mulFixed
      apply sum_hasPointAt
      intro k
      exact (ih (j-k) (by have hk := k.isLt; omega)).stationaryJet he
end MaskJetExpansion
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
namespace MaskJetIndex
variable {d : ℕ}
theorem value_ofReal (j : MaskJetIndex d) (f : Space d → ℝ)
    (hf : ContDiff ℝ ∞ f) (z : Space d) :
    j.value (fun w => (f w : ℂ)) z =
      ((iteratedFDeriv ℝ j.order f z) j.vectors : ℝ) := by
  change (iteratedFDeriv ℝ j.order (Complex.ofRealCLM ∘ f) z) j.vectors = _
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hf.contDiffAt (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)]
  rfl
theorem value_eq_inv_radius_normalized (j : MaskJetIndex d) (r : ℝ) (hr : r ≠ 0)
    (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f) (z : Space d) :
    j.value (fun w => (f w : ℂ)) z =
      (((r⁻¹)^j.order : ℝ) : ℂ) * j.normalizedValue r f z := by
  rw [value_ofReal j f hf z,normalizedValue,Complex.ofReal_mul,← mul_assoc,
    ← Complex.ofReal_mul,← mul_pow,inv_mul_cancel₀ hr,one_pow,Complex.ofReal_one,one_mul]
end MaskJetIndex
namespace MaskJetTerm
variable {ι X E : Type} {d : ℕ} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem value_radius_normalized (T : MaskJetTerm ι d E)
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (B : ι → X → Space d → ℝ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (z : E) (p : Space d)
    (hp : T.point z = p) :
    T.value (fun i x w => (B i x w : ℂ)) x z =
      T.radiusCoefficient r z * ∏ i, (T.jet i).normalizedValue (r i) (B i x) p := by
  unfold value
  rw [hp]
  have hi (i : ι) := (T.jet i).value_eq_inv_radius_normalized
    (r i) (hr i) (B i x) (hB i x) p
  simp_rw [hi]
  rw [Finset.prod_mul_distrib,← Complex.ofReal_prod]
  exact (mul_assoc _ _ _).symm
end MaskJetTerm
namespace MaskJetExpansion
variable {ι : Type} {X E : Type} {d : ℕ} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
end MaskJetExpansion
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
namespace MaskJetExpansion
variable {ι : Type} {X : Type} {d : ℕ} [Fintype ι] [DecidableEq ι]
theorem stationaryJet_coefficient_eq_zero (m j : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) (a : (S.stationaryJet m j).index)
    (e : Space (m+3)) (he : stationaryPatchMask m e = 0) :
    ((S.stationaryJet m j).term a).coefficient e = 0 := by
  change SmoothSeparation.stationaryJetMultiplier m j e * _ = 0
  rw [show SmoothSeparation.stationaryJetMultiplier m j e = 0 by
    simp only [SmoothSeparation.stationaryJetMultiplier,he,Complex.ofReal_zero,zero_mul],zero_mul]
theorem inverse_coefficient_eq_zero (m j : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) (a : (S.inverse m j).index)
    (e : Space (m+3)) (he : stationaryPatchMask m e = 0) :
    ((S.inverse m j).term a).coefficient e = 0 := by
  revert a
  cases j with
  | zero =>
    rw [MaskJetExpansion.inverse]
    intro a
    change ((sphereStationaryConstant (m+2))⁻¹*(stationaryPatchMask m e : ℂ))*_ = 0
    simp only [he,Complex.ofReal_zero,mul_zero,zero_mul]
  | succ j =>
    rw [MaskJetExpansion.inverse]
    intro a
    change -(sphereStationaryConstant (m+2))⁻¹ *
      (((S.inverse m (j-a.1)).stationaryJet m ((a.1:ℕ)+1)).term a.2).coefficient e = 0
    rw [stationaryJet_coefficient_eq_zero _ _ _ _ e he,mul_zero]
theorem inverse_product_term_radius_normalized (m j : ℕ)
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (B : ι → X → Space (m+3) → ℝ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (e : Sphere (m+3)) :
    let T := (product : MaskJetExpansion ι (m+3) (Space (m+3))).inverse m j
    ∀ a : T.index,
      (T.term a).value (fun i x z => (B i x z : ℂ)) x e =
        (T.term a).radiusCoefficient r e *
          ∏ i, ((T.term a).jet i).normalizedValue (r i) (B i x) e := by
  intro T a
  by_cases he : stationaryPatchMask m e = 0
  · have hc : (T.term a).coefficient e = 0 := inverse_coefficient_eq_zero m j product a e he
    simp only [MaskJetTerm.value,MaskJetTerm.radiusCoefficient,hc,zero_mul]
  · have hnear : ‖(e : Space (m+3))-
        (gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/2 :=
      (poleCutoff_support _ _ he).le.trans (by norm_num)
    exact (T.term a).value_radius_normalized r hr B hB x e e
      ((product_hasPointAt (ι := ι) (e : Space (m+3))).inverse hnear j a)
theorem localInverseAmplitude_product_radius_jets_global (m j : ℕ)
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (B : ι → X → Space (m+3) → ℝ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (e : Sphere (m+3)) :
    let T := (product : MaskJetExpansion ι (m+3) (Space (m+3))).inverse m j
    localInverseAmplitude m (fun z => ∏ i, (B i x z : ℂ)) j e =
      ∑ a : T.index, (T.term a).radiusCoefficient r e *
        ∏ i, ((T.term a).jet i).normalizedValue (r i) (B i x) e := by
  intro T
  have hcomplex (i : ι) (x : X) : ContDiff ℝ ∞ (fun z => (B i x z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hB i x)
  have hvalue := inverse_value m j product (fun i x z => (B i x z : ℂ)) hcomplex x e
  have hproduct : (product : MaskJetExpansion ι (m+3) (Space (m+3))).value
      (fun i x z => (B i x z : ℂ)) x = fun z => ∏ i, (B i x z : ℂ) :=
    funext (product_value _ x)
  rw [hproduct] at hvalue
  rw [← hvalue]
  apply Finset.sum_congr rfl
  intro a _
  exact inverse_product_term_radius_normalized m j r hr B hB x e a
end MaskJetExpansion
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
theorem linearIsometryEquiv_normalize {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (x : Space d) : normalize (e x) = e (normalize x) := by
  simp only [NormedSpace.normalize,e.norm_map,map_smul]
theorem linearIsometryEquiv_normalize_sub {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (x y : Space d) : normalize (e x-e y) = e (normalize (x-y)) := by
  rw [← map_sub,linearIsometryEquiv_normalize]
theorem linearIsometryEquiv_cap_norm {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (x y u : Space d) :
    ‖normalize (e x-e y)-e u‖ = ‖normalize (x-y)-u‖ := by
  rw [linearIsometryEquiv_normalize_sub,← map_sub,e.norm_map]
theorem northRotation_cap_norm {n : ℕ} (u : Sphere (n+1)) (x y : Space (n+1)) :
    ‖normalize (northRotation u x-northRotation u y)-
      (gnomonicChart (0 : Space n) : Space (n+1))‖ =
      ‖normalize (x-y)-(u : Space (n+1))‖ := by
  rw [← northRotation_apply u]
  exact linearIsometryEquiv_cap_norm (northRotation u) x y u
theorem reverseNorthRotation_cap_norm {n : ℕ} (u : Sphere (n+1)) (x y : Space (n+1)) :
    ‖normalize (reverseNorthRotation u x-reverseNorthRotation u y)-
      (gnomonicChart (0 : Space n) : Space (n+1))‖ =
      ‖normalize (y-x)-(u : Space (n+1))‖ := by
  change ‖normalize (northRotation u (-x)-northRotation u (-y))-
    (gnomonicChart (0 : Space n) : Space (n+1))‖ = _
  rw [northRotation_cap_norm,show -x- -y = y-x by abel]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
namespace MaskJetIndex
variable {d : ℕ}
theorem normalizedValue_comp_isometry (j : MaskJetIndex d) (T : Space d ≃ₗᵢ[ℝ] Space d)
    (r : ℝ) {B : Space d → ℝ} (hB : ContDiff ℝ ∞ B) (z : Space d) :
    j.normalizedValue r (B ∘ T) z = (j.mapIsometry T).normalizedValue r B (T z) := by
  unfold normalizedValue
  change ((r^j.order*(iteratedFDeriv ℝ j.order
    (B ∘ (T.toContinuousLinearEquiv.toContinuousLinearMap : Space d → Space d)) z) j.vectors:ℝ):ℂ) = _
  rw [T.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hB z (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)]
  rfl
end MaskJetIndex
namespace MaskJetExpansion
variable {ι : Type} {X : Type} [Fintype ι] [DecidableEq ι]
theorem rotatedInverseAmplitude_product_radius_jets (m j : ℕ)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3))
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (B : ι → X → Space (m+3) → ℝ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (e : Sphere (m+3)) :
    let S := (product : MaskJetExpansion ι (m+3) (Space (m+3))).inverse m j
    rotatedInverseAmplitude m T (fun z => ∏ i, (B i x z:ℂ)) j e =
      ∑ a : S.index, (S.term a).radiusCoefficient r (T e) *
        ∏ i, (((S.term a).jet i).mapIsometry T.symm).normalizedValue (r i) (B i x) e := by
  intro S
  have hh := localInverseAmplitude_product_radius_jets_global m j r hr
    (fun i x => B i x ∘ T.symm) (fun i x => (hB i x).comp T.symm.contDiff) x (sphereMap T e)
  change localInverseAmplitude m (fun z => ∏ i, (B i x (T.symm z):ℂ)) j (T e) = _ at hh
  change localInverseAmplitude m (fun z => ∏ i, (B i x (T.symm z):ℂ)) j (T e) = _
  rw [hh]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [MaskJetIndex.normalizedValue_comp_isometry _ _ _ (hB i x)]
  simp only [sphereMap,T.symm_apply_apply]
  rfl
end MaskJetExpansion
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.MaskJetExpansion
open scoped ContDiff
variable {ι τ : Type} {d : ℕ} {E H : Type}
  [Fintype ι] [Fintype τ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
omit [Fintype ι] [Fintype τ] in
theorem GeometryCoveredBy.mulFixed {S : MaskJetExpansion ι d E}
    {T : MaskJetExpansion τ d E} (h : S.GeometryCoveredBy T)
    (c : E → ℂ) (hc : ContDiff ℝ ∞ c) :
    (S.mulFixed c hc).GeometryCoveredBy (T.mulFixed c hc) := by
  intro a
  obtain ⟨b,hc',hp⟩ := h a
  refine ⟨b,?_,hp⟩
  change (fun z => c z*(S.term a).coefficient z) = _
  rw [hc']
  rfl
omit [Fintype ι] [Fintype τ] in
theorem GeometryCoveredBy.pullback {S : MaskJetExpansion ι d E}
    {T : MaskJetExpansion τ d E} (h : S.GeometryCoveredBy T)
    (g : H → E) (hg : ContDiff ℝ ∞ g) :
    (S.pullback g hg).GeometryCoveredBy (T.pullback g hg) := by
  intro a
  obtain ⟨b,hc,hp⟩ := h a
  refine ⟨b,?_,?_⟩
  · change (S.term a).coefficient ∘ g = _
    rw [hc]
    rfl
  · change (S.term a).point ∘ g = _
    rw [hp]
    rfl
omit [Fintype ι] [Fintype τ] in
theorem sum_geometryCoveredBy {J : Type} [Fintype J]
    (S : J → MaskJetExpansion ι d E) (T : J → MaskJetExpansion τ d E)
    (h : ∀ j, (S j).GeometryCoveredBy (T j)) : (sum S).GeometryCoveredBy (sum T) := by
  rintro ⟨j,a⟩
  obtain ⟨b,hc,hp⟩ := h j a
  exact ⟨⟨j,b⟩,hc,hp⟩
theorem GeometryCoveredBy.derivative [DecidableEq ι] [DecidableEq τ] [Nonempty τ]
    {S : MaskJetExpansion ι d E} {T : MaskJetExpansion τ d E}
    (h : S.GeometryCoveredBy T) (v : E) :
    (S.derivative v).GeometryCoveredBy (T.derivative v) := by
  classical
  rintro ⟨a,c⟩
  obtain ⟨b,hc,hp⟩ := h a
  cases c with
  | inl c =>
    refine ⟨(b,.inl c),?_,?_⟩
    · change (fun z => fderiv ℝ (S.term a).coefficient z v) = _
      rw [hc]
      rfl
    · exact hp
  | inr c =>
    rcases c with ⟨i,j⟩
    refine ⟨(b,.inr (Classical.choice inferInstance,j)),?_,?_⟩
    · change (fun z => (S.term a).coefficient z *
        ((fderiv ℝ (S.term a).point z v) j : ℂ)) = _
      rw [hc,hp]
      rfl
    · exact hp
theorem GeometryCoveredBy.laplacian [DecidableEq ι] [DecidableEq τ] [Nonempty τ]
    {n : ℕ} {S : MaskJetExpansion ι d E} {T : MaskJetExpansion τ d E}
    (h : S.GeometryCoveredBy T) (v : Fin n → E) :
    (S.laplacian v).GeometryCoveredBy (T.laplacian v) :=
  sum_geometryCoveredBy _ _ (fun j => (h.derivative (v j)).derivative (v j))
theorem GeometryCoveredBy.iteratedLaplacian [DecidableEq ι] [DecidableEq τ] [Nonempty τ]
    {n : ℕ} {S : MaskJetExpansion ι d E} {T : MaskJetExpansion τ d E}
    (h : S.GeometryCoveredBy T) (v : Fin n → E) (j : ℕ) :
    (S.iteratedLaplacian v j).GeometryCoveredBy (T.iteratedLaplacian v j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    simpa only [MaskJetExpansion.iteratedLaplacian,Function.iterate_succ_apply'] using
      ih.laplacian v
theorem GeometryCoveredBy.stationaryJet [DecidableEq ι] [DecidableEq τ] [Nonempty τ]
    {m : ℕ} {S : MaskJetExpansion ι d (Space (m+3))}
    {T : MaskJetExpansion τ d (Space (m+3))} (h : S.GeometryCoveredBy T) (j : ℕ) :
    (S.stationaryJet m j).GeometryCoveredBy (T.stationaryJet m j) := by
  unfold MaskJetExpansion.stationaryJet
  exact (((h.pullback _ (safeStationaryChart_contDiff m)).mulFixed _
    (SmoothSeparation.stationaryJointDensity_contDiff m)).iteratedLaplacian _ j).pullback _
      (contDiff_id.prodMk contDiff_const) |>.mulFixed _
        (SmoothSeparation.stationaryJetMultiplier_contDiff m j)
theorem GeometryCoveredBy.inverse [DecidableEq ι] [DecidableEq τ] [Nonempty τ]
    {m : ℕ} {S : MaskJetExpansion ι d (Space (m+3))}
    {T : MaskJetExpansion τ d (Space (m+3))} (h : S.GeometryCoveredBy T) (j : ℕ) :
    (S.inverse m j).GeometryCoveredBy (T.inverse m j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [MaskJetExpansion.inverse,MaskJetExpansion.inverse]
      exact h.mulFixed _ _
    | succ j =>
      rw [MaskJetExpansion.inverse,MaskJetExpansion.inverse]
      apply GeometryCoveredBy.mulFixed
      apply sum_geometryCoveredBy
      intro k
      exact (ih (j-k) (by have hk := k.isLt; omega)).stationaryJet _
omit [Fintype ι] [Fintype τ] in
theorem coefficient_derivatives_bounded_on (T : MaskJetExpansion τ d E)
    (k : ℕ) {s : Set E} (hs : IsCompact s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a z, z ∈ s →
      ‖iteratedFDeriv ℝ k (T.term a).coefficient z‖ ≤ C := by
  classical
  have hbound (a : T.index) := hs.exists_bound_of_continuousOn
    (((T.term a).coefficient_smooth.iteratedFDeriv_right (m := ∞) (i := k)
      (show (∞ : ℕ∞ω) + k ≤ ∞ by exact_mod_cast (le_top : (⊤ : ℕ∞) + k ≤ ⊤))).continuous.continuousOn)
  choose c hc using hbound
  refine ⟨∑ a : T.index, |c a|,Finset.sum_nonneg (fun a _ => abs_nonneg _),?_⟩
  intro a z hz
  exact (hc a z hz).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun b _ => abs_nonneg (c b)) (Finset.mem_univ a)))
end Falconer.MaskJetExpansion
end OAI
end
section
namespace OAI
namespace Falconer.MaskJetExpansion
open scoped ContDiff
variable {ι : Type} {d : ℕ} {E H X : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
omit [DecidableEq ι] in
theorem seed_value (k : ι → MaskJetIndex d) (B : ι → X → Space d → ℂ)
    (x : X) (z : Space d) :
    (seed k).value B x z = ∏ i, (k i).value (B i x) z := by
  change (∑ _a : Unit, (1 : ℂ)*∏ i, (k i).value (B i x) z) = _
  simp
omit [DecidableEq ι] in
theorem seed_hasOrder (k : ι → MaskJetIndex d) :
    (seed k).HasOrder (∑ i, (k i).order) := fun _ => le_rfl
omit [Fintype ι] [DecidableEq ι] in
theorem seed_hasPointAt (k : ι → MaskJetIndex d) (z : Space d) :
    (seed k).HasPointAt z z := fun _ => rfl
omit [Fintype ι] [DecidableEq ι] in
theorem seed_geometryCoveredBy_unit (k : ι → MaskJetIndex d) :
    (seed k).GeometryCoveredBy (product : MaskJetExpansion Unit d (Space d)) :=
  fun _ => ⟨(),rfl,rfl⟩
omit [Fintype ι] [DecidableEq ι] in
theorem seed_ordersExtend (k : ι → MaskJetIndex d) : (seed k).OrdersExtend k :=
  fun _ _ => le_rfl
omit [Fintype ι] [DecidableEq ι] in
theorem OrdersExtend.mulFixed {S : MaskJetExpansion ι d E} {k : ι → MaskJetIndex d}
    (h : S.OrdersExtend k) (c : E → ℂ) (hc : ContDiff ℝ ∞ c) :
    (S.mulFixed c hc).OrdersExtend k := h
omit [Fintype ι] [DecidableEq ι] in
theorem OrdersExtend.pullback {S : MaskJetExpansion ι d E} {k : ι → MaskJetIndex d}
    (h : S.OrdersExtend k) (g : H → E) (hg : ContDiff ℝ ∞ g) :
    (S.pullback g hg).OrdersExtend k := h
omit [Fintype ι] [DecidableEq ι] in
theorem sum_ordersExtend {J : Type} [Fintype J] (S : J → MaskJetExpansion ι d E)
    (k : ι → MaskJetIndex d) (h : ∀ j, (S j).OrdersExtend k) :
    (sum S).OrdersExtend k := fun a => h a.1 a.2
theorem OrdersExtend.derivative {S : MaskJetExpansion ι d E} {k : ι → MaskJetIndex d}
    (h : S.OrdersExtend k) (v : E) : (S.derivative v).OrdersExtend k := by
  rintro ⟨a,b⟩ i
  cases b with
  | inl b => exact h a i
  | inr b =>
    rcases b with ⟨l,t⟩
    change (k i).order ≤ (Function.update (S.term a).jet l _ i).order
    by_cases hi : i = l
    · subst i
      rw [Function.update_self]
      exact (h a l).trans (Nat.le_succ _)
    · rw [Function.update_of_ne hi]
      exact h a i
theorem OrdersExtend.laplacian {n : ℕ} {S : MaskJetExpansion ι d E}
    {k : ι → MaskJetIndex d} (h : S.OrdersExtend k) (v : Fin n → E) :
    (S.laplacian v).OrdersExtend k :=
  sum_ordersExtend _ _ (fun j => (h.derivative (v j)).derivative (v j))
theorem OrdersExtend.iteratedLaplacian {n : ℕ} {S : MaskJetExpansion ι d E}
    {k : ι → MaskJetIndex d} (h : S.OrdersExtend k) (v : Fin n → E) (j : ℕ) :
    (S.iteratedLaplacian v j).OrdersExtend k := by
  induction j with
  | zero => exact h
  | succ j ih =>
    simpa only [MaskJetExpansion.iteratedLaplacian,Function.iterate_succ_apply'] using
      ih.laplacian v
theorem OrdersExtend.stationaryJet {m : ℕ} {S : MaskJetExpansion ι d (Space (m+3))}
    {k : ι → MaskJetIndex d} (h : S.OrdersExtend k) (j : ℕ) :
    (S.stationaryJet m j).OrdersExtend k := by
  unfold MaskJetExpansion.stationaryJet
  exact (((h.pullback _ (safeStationaryChart_contDiff m)).mulFixed _
    (SmoothSeparation.stationaryJointDensity_contDiff m)).iteratedLaplacian _ j).pullback _
      (contDiff_id.prodMk contDiff_const) |>.mulFixed _
        (SmoothSeparation.stationaryJetMultiplier_contDiff m j)
theorem OrdersExtend.inverse {m : ℕ} {S : MaskJetExpansion ι d (Space (m+3))}
    {k : ι → MaskJetIndex d} (h : S.OrdersExtend k) (j : ℕ) :
    (S.inverse m j).OrdersExtend k := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [MaskJetExpansion.inverse]
      exact h.mulFixed _ _
    | succ j =>
      rw [MaskJetExpansion.inverse]
      apply OrdersExtend.mulFixed
      apply sum_ordersExtend
      intro l
      exact (ih (j-l) (by have hl := l.isLt; omega)).stationaryJet _
theorem seed_inverse_added_order (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (a : ((seed k).inverse m j).index) :
    (∑ i, (((((seed k).inverse m j).term a).jet i).order-(k i).order)) ≤ 2*j := by
  have hbase := (seed_ordersExtend k).inverse j a
  have htotal := (seed_hasOrder k).inverse j a
  have heq :
      (∑ i, (((((seed k).inverse m j).term a).jet i).order-(k i).order)) +
        (∑ i, (k i).order) = (((seed k).inverse m j).term a).order := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel (hbase i)
  omega
omit [Fintype ι] [DecidableEq ι] in
theorem radius_power_cancel {r : ℝ} (hr : r ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    r^a * (r⁻¹)^b = (r⁻¹)^(b-a) := by
  calc
    _ = r^a * ((r⁻¹)^a * (r⁻¹)^(b-a)) := by
      rw [← pow_add,Nat.add_sub_of_le hab]
    _ = (r*r⁻¹)^a * (r⁻¹)^(b-a) := by rw [mul_pow]; ring
    _ = _ := by rw [mul_inv_cancel₀ hr,one_pow,one_mul]
theorem seed_inverse_radius_cancel (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (a : ((seed k).inverse m j).index) :
    (∏ i, (r i)^(k i).order) *
      (∏ i, (r i)⁻¹^((((seed k).inverse m j).term a).jet i).order) =
    ∏ i, (r i)⁻¹^(((((seed k).inverse m j).term a).jet i).order-(k i).order) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact radius_power_cancel (hr i) ((seed_ordersExtend k).inverse j a i)
theorem seed_inverse_radius_le (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) {D : ℝ} (hD : 1 ≤ D)
    (hscale : ∀ i, (r i)⁻¹ ≤ D) (a : ((seed k).inverse m j).index) :
    (∏ i, (r i)^(k i).order) *
      (∏ i, (r i)⁻¹^((((seed k).inverse m j).term a).jet i).order) ≤ D^(2*j) := by
  rw [seed_inverse_radius_cancel m j k r (fun i => (hr i).ne') a]
  calc
    _ ≤ ∏ i, D^(((((seed k).inverse m j).term a).jet i).order-(k i).order) := by
      apply Finset.prod_le_prod (fun i _ => pow_nonneg (inv_nonneg.mpr (hr i).le) _)
      intro i _
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hr i).le) (hscale i) _
    _ = D^(∑ i, (((((seed k).inverse m j).term a).jet i).order-(k i).order)) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ D^(2*j) := pow_le_pow_right₀ hD (seed_inverse_added_order m j k a)
end Falconer.MaskJetExpansion
end OAI
end
section
namespace OAI
namespace Falconer.MaskJetIndex
open Set
open scoped ContDiff
variable {d : ℕ}
theorem value_const_mul (j : MaskJetIndex d) (c : ℂ) (f : Space d → ℂ)
    (hf : ContDiff ℝ ∞ f) (z : Space d) :
    j.value (fun w => c*f w) z = c*j.value f z := by
  change (iteratedFDeriv ℝ j.order (fun w => c • f w) z) j.vectors = _
  rw [iteratedFDeriv_const_smul_apply' (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)).contDiffAt]
  rfl
theorem value_real_smul (j : MaskJetIndex d) (c : ℝ) (f : Space d → ℂ)
    (hf : ContDiff ℝ ∞ f) (z : Space d) :
    j.value (fun w => c • f w) z = c • j.value f z := by
  simp only [Complex.real_smul]
  exact j.value_const_mul c f hf z
theorem scaledValue_ofReal (j : MaskJetIndex d) (r : ℝ)
    (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f) (z : Space d) :
    j.scaledValue r (fun w => (f w : ℂ)) z = j.normalizedValue r f z := by
  rw [scaledValue,value_ofReal j f hf z]
  simp only [normalizedValue,Complex.real_smul,Complex.ofReal_mul]
theorem value_eq_inv_radius_scaled (j : MaskJetIndex d) (r : ℝ) (hr : r ≠ 0)
    (f : Space d → ℂ) (z : Space d) :
    j.value f z = (((r⁻¹)^j.order : ℝ) : ℂ) * j.scaledValue r f z := by
  simp only [scaledValue,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,← mul_pow,
    inv_mul_cancel₀ hr,one_pow,Complex.ofReal_one,one_mul]
private theorem norm_iteratedFDeriv_nested_m1671 (f : Space d → ℂ)
    (k t : ℕ) (z : Space d) :
    ‖iteratedFDeriv ℝ t (iteratedFDeriv ℝ k f) z‖ =
      ‖iteratedFDeriv ℝ (k+t) f z‖ := by
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
    rw [← norm_iteratedFDeriv_fderiv,fderiv_iteratedFDeriv,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,ih]
    rw [show k+1+t = k+(t+1) by omega]
private theorem jetEvaluation_norm_le_m1671 (j : MaskJetIndex d) : ‖jetEvaluation j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro L
  change ‖L j.vectors‖ ≤ 1*‖L‖
  have hp : (∏ i, ‖j.vectors i‖) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => j.norm_vectors i)
  simpa only [one_mul] using (L.le_opNorm j.vectors).trans
    (mul_le_of_le_one_right (norm_nonneg L) hp)
theorem norm_iteratedFDeriv_value_le (j : MaskJetIndex d) (f : Space d → ℂ)
    (hf : ContDiff ℝ ∞ f) (t : ℕ) (z : Space d) :
    ‖iteratedFDeriv ℝ t (j.value f) z‖ ≤ ‖iteratedFDeriv ℝ (j.order+t) f z‖ := by
  have hfd : ContDiff ℝ ∞ (iteratedFDeriv ℝ j.order f) :=
    hf.iteratedFDeriv_right (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)
  change ‖iteratedFDeriv ℝ t (jetEvaluation j ∘ iteratedFDeriv ℝ j.order f) z‖ ≤ _
  rw [(jetEvaluation j).iteratedFDeriv_comp_left hfd.contDiffAt (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)]
  calc
    _ ≤ ‖jetEvaluation j‖ * ‖iteratedFDeriv ℝ t (iteratedFDeriv ℝ j.order f) z‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ t (iteratedFDeriv ℝ j.order f) z‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (jetEvaluation_norm_le_m1671 j)
    _ = _ := norm_iteratedFDeriv_nested_m1671 f j.order t z
theorem norm_iteratedFDeriv_scaledValue_le (j : MaskJetIndex d) {r : ℝ} (hr : 0 ≤ r)
    (f : Space d → ℂ) (hf : ContDiff ℝ ∞ f) (t : ℕ) (z : Space d) :
    ‖iteratedFDeriv ℝ t (j.scaledValue r f) z‖ ≤
      r^j.order * ‖iteratedFDeriv ℝ (j.order+t) f z‖ := by
  change ‖iteratedFDeriv ℝ t (fun z => r^j.order • j.value f z) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' ((j.value_contDiff hf).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)).contDiffAt,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr _)]
  exact mul_le_mul_of_nonneg_left (j.norm_iteratedFDeriv_value_le f hf t z) (pow_nonneg hr _)
theorem angular_budget_shift (j : MaskJetIndex d) (f : Space d → ℂ)
    (hf : ContDiff ℝ ∞ f) {D : ℝ} (hD : 1 ≤ D) {L : ℕ} (hj : j.order ≤ L)
    (hbudget : ∀ k ≤ L, ∀ w : Sphere d, ‖iteratedFDeriv ℝ k f w‖ ≤ D^k) :
    ∀ t ≤ L-j.order, ∀ w : Sphere d,
      ‖iteratedFDeriv ℝ t (j.scaledValue D⁻¹ f) w‖ ≤ D^t := by
  intro t ht w
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  calc
    _ ≤ (D⁻¹)^j.order * ‖iteratedFDeriv ℝ (j.order+t) f w‖ :=
      j.norm_iteratedFDeriv_scaledValue_le (inv_nonneg.mpr hD0.le) f hf t w
    _ ≤ (D⁻¹)^j.order * D^(j.order+t) :=
      mul_le_mul_of_nonneg_left (hbudget _ (by omega) w) (pow_nonneg (inv_nonneg.mpr hD0.le) _)
    _ = D^t := by
      rw [pow_add,← mul_assoc,← mul_pow,inv_mul_cancel₀ hD0.ne',one_pow,one_mul]
end Falconer.MaskJetIndex
end OAI
end
section
namespace OAI
namespace Falconer.MaskJetExpansion
open scoped ContDiff
variable {ι : Type} {d : ℕ} {E H : Type}
  [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
omit [Fintype ι] in
theorem card_sum {J : Type} [Fintype J] (S : J → MaskJetExpansion ι d E) :
    Fintype.card (sum S).index = ∑ j, Fintype.card (S j).index :=
  Fintype.card_sigma
theorem card_derivative [DecidableEq ι] (S : MaskJetExpansion ι d E) (v : E) :
    Fintype.card (S.derivative v).index =
      Fintype.card S.index * (1+Fintype.card ι*d) := by
  change Fintype.card (S.index × (Unit ⊕ (ι × Fin d))) = _
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_unique (α := Unit),Fintype.card_prod,
    Fintype.card_fin]
theorem card_laplacian [DecidableEq ι] {n : ℕ}
    (S : MaskJetExpansion ι d E) (v : Fin n → E) :
    Fintype.card (S.laplacian v).index =
      Fintype.card S.index * n * (1+Fintype.card ι*d)^2 := by
  rw [laplacian,card_sum]
  simp_rw [card_derivative]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring
theorem card_iteratedLaplacian [DecidableEq ι] {n : ℕ}
    (S : MaskJetExpansion ι d E) (v : Fin n → E) (j : ℕ) :
    Fintype.card (S.iteratedLaplacian v j).index =
      Fintype.card S.index * n^j * (1+Fintype.card ι*d)^(2*j) := by
  induction j with
  | zero =>
    change Fintype.card S.index = _
    simp only [Nat.mul_zero,pow_zero,Nat.mul_one]
  | succ j ih =>
    change Fintype.card (((fun T : MaskJetExpansion ι d E => T.laplacian v)^[j+1]) S).index = _
    rw [Function.iterate_succ_apply',card_laplacian]
    change Fintype.card (S.iteratedLaplacian v j).index * _ * _ = _
    rw [ih,show 2*(j+1)=2*j+2 by omega,pow_add,pow_succ]
    ring
theorem card_stationaryJet [DecidableEq ι] (m j : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) :
    Fintype.card (S.stationaryJet m j).index =
      Fintype.card S.index * (m+2)^j * (1+Fintype.card ι*d)^(2*j) := by
  change Fintype.card
    ((((S.pullback (safeStationaryChart m) (safeStationaryChart_contDiff m)).mulFixed
      (SmoothSeparation.stationaryJointDensity m)
      (SmoothSeparation.stationaryJointDensity_contDiff m)).iteratedLaplacian
        (verticalDirections (m+2)) j)).index = _
  rw [card_iteratedLaplacian]
  rfl
theorem card_inverse [DecidableEq ι] (m j : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) :
    Fintype.card (S.inverse m j).index =
      Fintype.card S.index * inverseMultiplicity (m+2) j *
        (1+Fintype.card ι*d)^(2*j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [MaskJetExpansion.inverse,inverseMultiplicity,MaskJetExpansion.mulFixed]
    | succ j =>
      rw [MaskJetExpansion.inverse]; dsimp only [MaskJetExpansion.mulFixed,MaskJetExpansion.sum]; trans (∑ h : Fin (j + 1), Fintype.card (stationaryJet m (↑h + 1) (inverse m S (j - ↑h))).index)
      · exact (by convert Fintype.card_sigma <;> (first | rfl | exact Subsingleton.elim _ _ | ext; rfl))
      simp only [inverseMultiplicity]
      simp_rw [card_stationaryJet]
      have hterm (h : Fin (j+1)) :
          Fintype.card (S.inverse m (j-h)).index * (m+2)^((h:ℕ)+1) *
            (1+Fintype.card ι*d)^(2*((h:ℕ)+1)) =
          Fintype.card S.index * (1+Fintype.card ι*d)^(2*(j+1)) *
            (inverseMultiplicity (m+2) (j-h) * (m+2)^((h:ℕ)+1)) := by
        rw [ih (j-h) (by have hh := h.isLt; omega)]
        have hp : 2*(j-h)+2*((h:ℕ)+1) = 2*(j+1) := by have hh := h.isLt; omega
        rw [← hp,pow_add]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      ring
theorem card_inverse_product [DecidableEq ι] (m j : ℕ) :
    Fintype.card ((product : MaskJetExpansion ι (m+3) (Space (m+3))).inverse m j).index =
      inverseMultiplicity (m+2) j * (1+Fintype.card ι*(m+3))^(2*j) := by
  rw [card_inverse]
  change 1 * _ * _ = _
  rw [one_mul]
end Falconer.MaskJetExpansion
end OAI
end
section
namespace OAI
namespace Falconer
open scoped ContDiff
namespace MaskJetIndex
theorem value_scaled_input {d : ℕ} (j : MaskJetIndex d) (k : ℕ)
    (hkj : k ≤ j.order) (r : ℝ) (hr : r ≠ 0) (f : Space d → ℂ)
    (hf : ContDiff ℝ ∞ f) (z : Space d) :
    j.value (fun w => r^k • f w) z =
      (((r⁻¹)^(j.order-k) : ℝ) : ℂ) * j.scaledValue r f z := by
  rw [j.value_real_smul (r^k) f hf z,j.value_eq_inv_radius_scaled r hr f z,
    Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,
    MaskJetExpansion.radius_power_cancel hr hkj]
end MaskJetIndex
namespace MaskJetExpansion
variable {ι : Type} {X : Type} [Fintype ι] [DecidableEq ι]
theorem seededRadiusWeight_nonneg (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (a : ((seed k).inverse m j).index) :
    0 ≤ seededRadiusWeight m j k r a :=
  Finset.prod_nonneg (fun i _ => pow_nonneg (inv_nonneg.mpr (hr i).le) _)
theorem seededRadiusWeight_le (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) {D : ℝ} (hD : 1 ≤ D)
    (hscale : ∀ i, (r i)⁻¹ ≤ D) (a : ((seed k).inverse m j).index) :
    seededRadiusWeight m j k r a ≤ D^(2*j) := by
  rw [seededRadiusWeight,← seed_inverse_radius_cancel m j k r (fun i => (hr i).ne') a]
  exact seed_inverse_radius_le m j k r hr hD hscale a
theorem inverse_seed_term_normalized (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (B : ι → X → Space (m+3) → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (e : Sphere (m+3)) :
    let T := (seed k).inverse m j
    ∀ a : T.index,
      (T.term a).value (fun i x z => (r i)^(k i).order • B i x z) x e =
        (T.term a).coefficient e * (seededRadiusWeight m j k r a : ℂ) *
          ∏ i, ((T.term a).jet i).scaledValue (r i) (B i x) e := by
  intro T a
  by_cases he : stationaryPatchMask m e = 0
  · have hc : (T.term a).coefficient e = 0 := inverse_coefficient_eq_zero m j (seed k) a e he
    simp only [MaskJetTerm.value,hc,zero_mul]
  · have hnear : ‖(e : Space (m+3))-
        (gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/2 :=
      (poleCutoff_support _ _ he).le.trans (by norm_num)
    have hp : (T.term a).point e = (e : Space (m+3)) :=
      ((seed_hasPointAt k (e : Space (m+3))).inverse hnear j a)
    have hi (i : ι) :
        ((T.term a).jet i).value (fun z => (r i)^(k i).order • B i x z) e =
          (((r i)⁻¹^(((T.term a).jet i).order-(k i).order) : ℝ) : ℂ) *
            ((T.term a).jet i).scaledValue (r i) (B i x) e :=
      MaskJetIndex.value_scaled_input _ _ ((seed_ordersExtend k).inverse j a i)
        (r i) (hr i) (B i x) (hB i x) e
    unfold MaskJetTerm.value
    rw [hp]
    simp_rw [hi]
    have hw : (∏ i, (((r i)⁻¹^(((T.term a).jet i).order-(k i).order) : ℝ) : ℂ)) =
        (seededRadiusWeight m j k r a : ℂ) := by
      exact_mod_cast (rfl :
      (∏ i, (r i)⁻¹^(((T.term a).jet i).order-(k i).order)) =
        seededRadiusWeight m j k r a)
    rw [Finset.prod_mul_distrib,hw,mul_assoc]
theorem localInverseAmplitude_seeded_jets (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (B : ι → X → Space (m+3) → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (e : Sphere (m+3)) :
    let T := (seed k).inverse m j
    localInverseAmplitude m (fun z => ∏ i, (k i).scaledValue (r i) (B i x) z) j e =
      ∑ a : T.index, (T.term a).coefficient e * (seededRadiusWeight m j k r a : ℂ) *
        ∏ i, ((T.term a).jet i).scaledValue (r i) (B i x) e := by
  intro T
  let C : ι → X → Space (m+3) → ℂ := fun i x z => (r i)^(k i).order • B i x z
  have hC (i : ι) (x : X) : ContDiff ℝ ∞ (C i x) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Space (m+3) => (r i)^(k i).order)).smul (hB i x)
  have hseed : (seed k).value C x = fun z => ∏ i, (k i).scaledValue (r i) (B i x) z := by
    funext z
    rw [seed_value]
    apply Finset.prod_congr rfl
    intro i _
    exact (k i).value_real_smul _ _ (hB i x) z
  have hv := inverse_value m j (seed k) C hC x e
  rw [hseed] at hv
  rw [← hv]
  apply Finset.sum_congr rfl
  intro a _
  exact inverse_seed_term_normalized m j k r hr B hB x e a
theorem card_inverse_seed (m j : ℕ) (k : ι → MaskJetIndex (m+3)) :
    Fintype.card ((seed k).inverse m j).index =
      inverseMultiplicity (m+2) j * (1+Fintype.card ι*(m+3))^(2*j) := by
  rw [card_inverse]
  change Fintype.card Unit * _ * _ = _
  rw [Fintype.card_unique,one_mul]
theorem inverse_seed_geometryCoveredBy_unit (m j : ℕ) (k : ι → MaskJetIndex (m+3)) :
    ((seed k).inverse m j).GeometryCoveredBy
      ((product : MaskJetExpansion Unit (m+3) (Space (m+3))).inverse m j) :=
  (seed_geometryCoveredBy_unit k).inverse j
omit [Fintype ι] [DecidableEq ι] in
theorem inverse_seed_coefficient_derivatives (m j t : ℕ)
    {s : Set (Space (m+3))} (hs : IsCompact s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      ∀ (k : ι → MaskJetIndex (m+3)) (a : ((seed k).inverse m j).index),
        ∀ z ∈ s, ‖iteratedFDeriv ℝ t (((seed k).inverse m j).term a).coefficient z‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := coefficient_derivatives_bounded_on
    ((product : MaskJetExpansion Unit (m+3) (Space (m+3))).inverse m j) t hs
  refine ⟨C,hC,?_⟩
  intro ι _ _ k a z hz
  obtain ⟨b,hcoeff,_⟩ := inverse_seed_geometryCoveredBy_unit m j k a
  rw [hcoeff]
  exact hbound b z hz
end MaskJetExpansion
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem normalizedAngular_restore {d : ℕ} {A : ℝ} (hA : 0 < A)
    (B : Space d → ℂ) (z : Space d) :
    (A : ℂ)*normalizedAngular A B z = B z := by
  simp only [normalizedAngular,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,
    mul_inv_cancel₀ hA.ne',Complex.ofReal_one,one_mul]
theorem ambient_angular_normalization (n K : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ B : Space (n+2) → ℂ, ContDiff ℝ ∞ B →
      ∀ C D : ℝ, 0 < C → 1 ≤ D →
      (∀ t ≤ K, ∀ w : Sphere (n+2), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      ContDiff ℝ ∞ (normalizedAngular (H*C) B) ∧
      (∀ t ≤ K, ∀ w : Sphere (n+2),
        ‖iteratedFDeriv ℝ t (normalizedAngular (H*C) B) w‖ ≤ D^t) ∧
      ChartSymbolControl K
        (fun (_ : Space (n+2)) (w : Sphere (n+2)) => normalizedAngular (H*C) B w) 1 D := by
  obtain ⟨H₀,hH₀,hchart⟩ := ambient_symbol_rotated_chart_budget n K
  let H := H₀+1
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hH₀H : H₀ ≤ H := by dsimp [H]; linarith
  refine ⟨H,hH,?_⟩
  intro B hB C D hC hD hb
  have hHC : 0 < H*C := mul_pos (zero_lt_one.trans_le hH) hC
  have hCHC : C ≤ H*C := le_mul_of_one_le_left hC.le hH
  have hfactor : (H*C)⁻¹*C ≤ 1 := by
    calc
      _ ≤ (H*C)⁻¹*(H*C) :=
        mul_le_mul_of_nonneg_left hCHC (inv_nonneg.mpr hHC.le)
      _ = 1 := inv_mul_cancel₀ hHC.ne'
  have hnormalized : ContDiff ℝ ∞ (normalizedAngular (H*C) B) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Space (n+2) => (H*C)⁻¹)).smul hB
  refine ⟨hnormalized,?_,?_⟩
  · intro t ht w
    change ‖iteratedFDeriv ℝ t (fun z => (H*C)⁻¹ • B z) w‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hB.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)).contDiffAt,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hHC.le)]
    calc
      _ ≤ (H*C)⁻¹*(C*D^t) :=
        mul_le_mul_of_nonneg_left (hb t ht w) (inv_nonneg.mpr hHC.le)
      _ = ((H*C)⁻¹*C)*D^t := by ring
      _ ≤ 1*D^t := mul_le_mul_of_nonneg_right hfactor
        (pow_nonneg (zero_le_one.trans hD) t)
      _ = _ := one_mul _
  · have hraw : ChartSymbolControl K
        (fun (_ : Space (n+2)) (w : Sphere (n+2)) => B w) (H*C) D := by
      refine ⟨hB.continuous.measurable.comp (continuous_subtype_val.comp continuous_snd).measurable,
        ?_,?_,?_⟩
      · intro x w
        have h := hb 0 (Nat.zero_le K) w
        simp only [norm_iteratedFDeriv_zero,pow_zero,mul_one] at h
        exact h.trans hCHC
      · intro x e y
        exact hB.comp (rotatedChartCurve_contDiff e y)
      · intro e t ht x y hy u hu
        exact (hchart B hB C D hC.le hD hb e y hy u hu t ht).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH₀H hC.le)
            (pow_nonneg (zero_le_one.trans hD) t))
    have hn := hraw.normalized hHC le_rfl (zero_le_one.trans hD)
    have he : (fun (_ : Space (n+2)) (w : Sphere (n+2)) =>
        normalizedAngular (H*C) B w) =
        normalizedEndpoint (H*C) (fun (_ : Space (n+2)) (w : Sphere (n+2)) => B w) := by
      funext x w
      simp only [normalizedEndpoint,normalizedAngular,Complex.real_smul]
    rw [he]
    exact hn
theorem angular_jet_symbol (n K : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (L : ℕ) (j : MaskJetIndex (n+2))
      (f : Space (n+2) → ℂ), ContDiff ℝ ∞ f → ∀ D : ℝ, 1 ≤ D →
      j.order+K ≤ L →
      (∀ t ≤ L, ∀ w : Sphere (n+2), ‖iteratedFDeriv ℝ t f w‖ ≤ D^t) →
      ContDiff ℝ ∞ (normalizedAngular H (j.scaledValue D⁻¹ f)) ∧
      (∀ t ≤ K, ∀ w : Sphere (n+2),
        ‖iteratedFDeriv ℝ t (normalizedAngular H (j.scaledValue D⁻¹ f)) w‖ ≤ D^t) ∧
      ChartSymbolControl K
        (fun (_ : Space (n+2)) (w : Sphere (n+2)) =>
          normalizedAngular H (j.scaledValue D⁻¹ f) w) 1 D := by
  obtain ⟨H,hH,hbound⟩ := ambient_angular_normalization n K
  refine ⟨H,hH,?_⟩
  intro L j f hf D hD hLK hb
  have hjet : ∀ t ≤ K, ∀ w : Sphere (n+2),
      ‖iteratedFDeriv ℝ t (j.scaledValue D⁻¹ f) w‖ ≤ 1*D^t := by
    intro t ht w
    simpa only [one_mul] using j.angular_budget_shift f hf hD (by omega) hb
      t (by omega) w
  simpa only [mul_one] using hbound (j.scaledValue D⁻¹ f)
    (j.scaledValue_contDiff D⁻¹ f hf) 1 D zero_lt_one hD hjet
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff
theorem inverse_seed_coefficient_budget (m j K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      ∀ (k : ι → MaskJetIndex (m+3))
        (a : ((MaskJetExpansion.seed k).inverse m j).index),
      ∀ t ≤ K, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ t (((MaskJetExpansion.seed k).inverse m j).term a).coefficient w‖ ≤ C := by
  classical
  have hs : IsCompact (Sphere (m+3)) := isCompact_sphere (0 : Space (m+3)) 1
  choose c hc hb using fun t : Fin (K+1) =>
    MaskJetExpansion.inverse_seed_coefficient_derivatives m j t.val hs
  let C := 1+∑ t : Fin (K+1), c t
  have hsum : 0 ≤ ∑ t : Fin (K+1), c t := Finset.sum_nonneg (fun t _ => hc t)
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro ι _ _ k a t ht w
  let q : Fin (K+1) := ⟨t,Nat.lt_succ_of_le ht⟩
  have hsingle : c q ≤ ∑ t : Fin (K+1), c t :=
    Finset.single_le_sum (fun t _ => hc t) (Finset.mem_univ q)
  exact (hb q ι k a w w.property).trans (by dsimp [C]; linarith)
theorem inverse_angular_symbol (m j K : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      ∀ (k : ι → MaskJetIndex (m+3))
        (a : ((MaskJetExpansion.seed k).inverse m j).index)
        (p : MaskJetIndex (m+3)) (L : ℕ) (f : Space (m+3) → ℂ),
      ContDiff ℝ ∞ f → ∀ D : ℝ, 1 ≤ D → p.order+K ≤ L →
      (∀ t ≤ L, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t f w‖ ≤ D^t) →
      let g := fun z => (((MaskJetExpansion.seed k).inverse m j).term a).coefficient z *
        p.scaledValue D⁻¹ f z
      ContDiff ℝ ∞ (normalizedAngular A g) ∧
      (∀ t ≤ K, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ t (normalizedAngular A g) w‖ ≤ D^t) ∧
      ChartSymbolControl K
        (fun (_ : Space (m+3)) (w : Sphere (m+3)) => normalizedAngular A g w) 1 D := by
  obtain ⟨C,hC,hcoeff⟩ := inverse_seed_coefficient_budget m j K
  obtain ⟨H,hH,hnormalize⟩ := ambient_angular_normalization (m+1) K
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hpow : 1 ≤ (2 : ℝ)^K := one_le_pow₀ (by norm_num)
  have hP : 1 ≤ (2 : ℝ)^K*C :=
    (show 1 = (1:ℝ)*1 by ring).le.trans (mul_le_mul hpow hC (by norm_num) (by positivity))
  have hA : 1 ≤ H*((2 : ℝ)^K*C) :=
    (show 1 = (1:ℝ)*1 by ring).le.trans (mul_le_mul hH hP (by norm_num) (by positivity))
  refine ⟨H*((2 : ℝ)^K*C),hA,?_⟩
  intro ι _ _ k a p L f hf D hD hLK hb g
  have hg : ContDiff ℝ ∞ g :=
    (((MaskJetExpansion.seed k).inverse m j).term a).coefficient_smooth.mul
      (p.scaledValue_contDiff D⁻¹ f hf)
  have hp := p.angular_budget_shift f hf hD (by omega) hb
  have hbudget : ∀ t ≤ K, ∀ w : Sphere (m+3),
      ‖iteratedFDeriv ℝ t g w‖ ≤ ((2 : ℝ)^K*C)*D^t := by
    intro t ht w
    have hprod := mixed_product_uniform_bound_at
      ((((MaskJetExpansion.seed k).inverse m j).term a).coefficient_smooth.contDiffAt)
      ((p.scaledValue_contDiff D⁻¹ f hf).contDiffAt) hC0.le
      (pow_nonneg (zero_le_one.trans hD) t) t
      (fun l hl => hcoeff ι k a l (hl.trans ht) w)
      (fun l hl => (hp l (by omega) w).trans (pow_le_pow_right₀ hD hl))
    exact hprod.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) hC0.le)
      (pow_nonneg (zero_le_one.trans hD) t))
  exact hnormalize g hg ((2 : ℝ)^K*C) D (zero_lt_one.trans_le hP) hD hbudget
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem descriptorPairWeight_nonneg (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (z : Space d × Space d) :
    0 ≤ descriptorPairWeight w₀ Q ρ m N σ J i a B S z := by
  exact mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (mul_nonneg dist_nonneg (by positivity)) _)
    (descriptorProduct_bounds Q ρ (fun u => m (u/N)) N σ J i B S hcover _ _).1)
    (descriptorProduct_bounds Q ρ (fun u => m (u/N)) N σ J i B S hcover _ _).1
theorem integral_maskedCellDistance (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (X Y : DyadicCube d) (F : ℝ → ℂ)
    (hF : AEStronglyMeasurable F (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y)) :
    (∫ s, F s ∂maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) =
      ∫ z, ((profileModelMass m N a)⁻¹^2 *
        descriptorPairWeight w₀ Q ρ m N σ J i a B S z) • F (dist z.1 z.2)
        ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier) := by
  rw [maskedCellDistance,integral_map (by fun_prop) hF]
  have hw : Measurable (fun z : Space d × Space d => ENNReal.ofReal
      ((profileModelMass m N a)⁻¹^2 * descriptorPairWeight w₀ Q ρ m N σ J i a B S z)) :=
    (measurable_const.mul (descriptorPairWeight_measurable w₀ Q ρ m N σ J i a B S)).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hw
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _)
    (descriptorPairWeight_nonneg w₀ Q ρ m N σ J i a B S hcover z))]
theorem maskedCellDistance_fourier (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (X Y : DyadicCube d) (r : ℝ) :
    charFun (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) r =
      ∫ z, (((profileModelMass m N a)⁻¹^2 *
        descriptorPairWeight w₀ Q ρ m N σ J i a B S z : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((r * dist z.1 z.2 : ℝ) : ℂ))
        ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier) := by
  rw [charFun_apply_real,integral_maskedCellDistance w₀ Q ρ m N σ J i a B S hcover]
  · apply integral_congr_ae
    filter_upwards with z
    simp only [Complex.real_smul,Complex.ofReal_mul]
    ring_nf
  · fun_prop
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open NormedSpace
open scoped ContDiff
theorem exists_displacement_inverse_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {κ T : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ R D : ℝ, 1 ≤ R → 1 ≤ D → D ≤ R^2 →
      ∀ (z : Space (m+3)), z ≠ 0 →
      ‖normalize z-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 →
      ∀ B : Space (m+3) → ℂ, ContDiff ℝ ∞ B →
      ∀ C : ℝ, 0 ≤ C →
      (∀ j ≤ 2*(J+1)+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ r : ℝ, 1 ≤ r*‖z‖ → D^2/(r*‖z‖) ≤ R^(-κ) →
      ‖(((r*‖z‖)^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*inverseDisplacementSum m J r z B -
        Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z)‖ ≤ A*C*R^(-T) := by
  obtain ⟨L,hL,hscale⟩ := exists_stationary_remainder_order (m+1) (κ := κ) (T := T) hκ
  let J := L-1
  have hJL : J+1 = L := by dsimp [J]; omega
  obtain ⟨A,hA,hAb⟩ := displacement_inverse_expansion hgnomonic hquadratic m J
  refine ⟨J,A,hA,?_⟩
  intro R D hR hD hDu z hz he B hB C hC hb r hr hratio
  have hh := hAb z hz he B hB C D hC hD hb r hr
  have ht := hscale R D (r*‖z‖) hR (zero_le_one.trans hD)
    (zero_lt_one.trans_le hr) hDu hratio
  have hs : (r*‖z‖)^(-((J+1 : ℕ) : ℝ))*D^(2*(J+1)+(m+2)+1) ≤ R^(-T) := by
    simpa only [hJL,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,inv_pow,
      Nat.add_assoc] using ht
  apply hh.trans
  calc
    _ = A*C*((r*‖z‖)^(-((J+1 : ℕ) : ℝ))*D^(2*(J+1)+(m+2)+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg hA hC)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem stationary_weighted_inverse_power (n j : ℕ) {r q : ℝ}
    (hr : 0 < r) (hq : 0 < q) :
    q^(-((n : ℝ)/2))*(r*q)^((n : ℝ)/2)*(r*q)^(-(j : ℝ)) =
      r^((n : ℝ)/2)*(r^j)⁻¹*(q^j)⁻¹ := by
  rw [Real.mul_rpow hr.le hq.le,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,
    mul_pow,mul_inv_rev]
  have hbase : q^(-((n : ℝ)/2))*q^((n : ℝ)/2) = 1 := by
    rw [← Real.rpow_add hq,neg_add_cancel,Real.rpow_zero]
  calc
    _ = (q^(-((n : ℝ)/2))*q^((n : ℝ)/2))*r^((n : ℝ)/2)*(r^j)⁻¹*(q^j)⁻¹ := by ring
    _ = _ := by rw [hbase,one_mul]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open NormedSpace
open scoped ContDiff
theorem weightedInverseDisplacementSum_eq (m J : ℕ) {r : ℝ}
    (hr : 0 < r) (z : Space (m+3)) (hz : z ≠ 0) (B : Space (m+3) → ℂ) :
    weightedInverseDisplacementSum m J r z B =
      ((‖z‖^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ) *
        (((r*‖z‖)^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ) *
          inverseDisplacementSum m J r z B := by
  unfold weightedInverseDisplacementSum inverseDisplacementSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,
    stationary_weighted_inverse_power (m+2) j hr (norm_pos_iff.mpr hz)]
theorem exists_weighted_displacement_inverse_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {κ T : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ R D : ℝ, 1 ≤ R → 1 ≤ D → D ≤ R^2 →
      ∀ (z : Space (m+3)), z ≠ 0 →
      ‖normalize z-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 →
      ∀ B : Space (m+3) → ℂ, ContDiff ℝ ∞ B →
      ∀ C : ℝ, 0 ≤ C →
      (∀ j ≤ 2*(J+1)+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ r : ℝ, 1 ≤ r*‖z‖ → D^2/(r*‖z‖) ≤ R^(-κ) →
      ‖weightedInverseDisplacementSum m J r z B -
          ((‖z‖^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
            Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z)‖ ≤
        ‖z‖^(-(((m+2 : ℕ) : ℝ)/2))*A*C*R^(-T) := by
  obtain ⟨J,A,hA,hb⟩ := exists_displacement_inverse_order hgnomonic hquadratic m hκ
  refine ⟨J,A,hA,?_⟩
  intro R D hR hD hDR z hz he B hB C hC hBD r hr hratio
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hrp : 0 < r := (mul_pos_iff_of_pos_right hzp).mp (zero_lt_one.trans_le hr)
  rw [weightedInverseDisplacementSum_eq m J hrp z hz B]
  have heq :
      ((‖z‖^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
          (((r*‖z‖)^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*inverseDisplacementSum m J r z B -
        ((‖z‖^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
          Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z) =
      ((‖z‖^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
        ((((r*‖z‖)^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*inverseDisplacementSum m J r z B -
          Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z)) := by ring
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hzp _)]
  exact (mul_le_mul_of_nonneg_left
    (hb R D hR hD hDR z hz he B hB C hC hBD r hr hratio)
    (Real.rpow_pos_of_pos hzp _).le).trans_eq (by ring)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open NormedSpace
open scoped ContDiff
theorem scaled_weighted_inverse_coefficient (h : ℝ) (j : ℕ)
    {s r t : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (r*s)^h*((r*s)^j)⁻¹*((t/s)^j)⁻¹ =
      s^h*(r^h*(r^j)⁻¹*(t^j)⁻¹) := by
  rw [Real.mul_rpow hr.le hs.le,mul_pow,div_pow,mul_inv_rev,inv_div]
  have hsj : s^j ≠ 0 := pow_ne_zero _ hs.ne'
  calc
    _ = (s^j)⁻¹*s^j*(s^h*(r^h*(r^j)⁻¹*(t^j)⁻¹)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hsj,one_mul]
theorem scaledWeightedInverseSum_eq (m J : ℕ) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (z : Space (m+3)) (B : Space (m+3) → ℂ) :
    scaledWeightedInverseSum m J s r z B =
      ((s^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*weightedInverseDisplacementSum m J r z B := by
  unfold scaledWeightedInverseSum weightedInverseDisplacementSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [scaled_weighted_inverse_coefficient _ j hs hr,Complex.ofReal_mul]
  ring
theorem scaled_weighted_inverse_distance {h s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s^h*t^(-h) = (t/s)^(-h) := by
  rw [Real.div_rpow ht.le hs.le,Real.rpow_neg hs.le,div_inv_eq_mul]
  ring
theorem exists_scaled_weighted_inverse_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {κ T : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ R D : ℝ, 1 ≤ R → 1 ≤ D → D ≤ R^2 →
      ∀ (z : Space (m+3)), z ≠ 0 →
      ‖normalize z-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 →
      ∀ B : Space (m+3) → ℂ, ContDiff ℝ ∞ B →
      ∀ C : ℝ, 0 ≤ C →
      (∀ j ≤ 2*(J+1)+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ s r : ℝ, 0 < s → 1 ≤ r*‖z‖ → D^2/(r*‖z‖) ≤ R^(-κ) →
      ‖scaledWeightedInverseSum m J s r z B -
          (((‖z‖/s)^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
            Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z)‖ ≤
        (‖z‖/s)^(-(((m+2 : ℕ) : ℝ)/2))*A*C*R^(-T) := by
  obtain ⟨J,A,hA,hbound⟩ := exists_weighted_displacement_inverse_order
    hgnomonic hquadratic m hκ
  refine ⟨J,A,hA,?_⟩
  intro R D hR hD hDR z hz hnear B hB C hC hBD s r hs hfreq hratio
  have hzpos := norm_pos_iff.mpr hz
  have hr : 0 < r := (mul_pos_iff_of_pos_right hzpos).mp (zero_lt_one.trans_le hfreq)
  have he := hbound R D hR hD hDR z hz hnear B hB C hC hBD r hfreq hratio
  have hp : 0 ≤ s^(((m+2 : ℕ) : ℝ)/2) := Real.rpow_nonneg hs.le _
  have heq : scaledWeightedInverseSum m J s r z B -
      (((‖z‖/s)^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
        Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z) =
      ((s^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*
        (weightedInverseDisplacementSum m J r z B -
          ((‖z‖^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
            Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z)) := by
    rw [scaledWeightedInverseSum_eq m J hs hr,
      ← scaled_weighted_inverse_distance hs hzpos,Complex.ofReal_mul]
    ring
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left he hp).trans_eq (by
    rw [← mul_assoc,← mul_assoc,← mul_assoc,scaled_weighted_inverse_distance hs hzpos])
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ContDiff
theorem scaledDistanceKernel_measurable (m : ℕ) (s r : ℝ)
    (B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ)
    (hB : Measurable (fun p : (Space (m+3) × Space (m+3)) × Space (m+3) =>
      B p.1.1 p.1.2 p.2)) : Measurable (scaledDistanceKernel m s r B) := by
  have hn : Measurable (fun z : Space (m+3) × Space (m+3) => NormedSpace.normalize (z.1-z.2)) := by
    unfold NormedSpace.normalize
    fun_prop
  unfold scaledDistanceKernel
  apply Measurable.mul
  · fun_prop
  · exact hB.comp (measurable_id.prodMk hn)
theorem scaledDistanceKernel_integrable (m : ℕ) (s r δ : ℝ) (hδ : 0 < δ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s)
    (B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ)
    (hB : Measurable (fun p : (Space (m+3) × Space (m+3)) × Space (m+3) =>
      B p.1.1 p.1.2 p.2))
    {C : ℝ} (hbound : ∀ x y w, ‖B x y w‖ ≤ C) :
    Integrable (scaledDistanceKernel m s r B) (μ.prod ν) := by
  apply Integrable.of_bound (scaledDistanceKernel_measurable m s r B hB).aestronglyMeasurable
    (δ^(-(((m+2 : ℕ) : ℝ)/2))*C)
  filter_upwards [hsep] with z hz
  have hp : 0 ≤ (dist z.1 z.2/s)^(-(((m+2 : ℕ) : ℝ)/2)) :=
    Real.rpow_nonneg (hδ.trans_le hz).le _
  have he : ‖Complex.exp (Complex.I*((r*dist z.1 z.2 : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  simp only [scaledDistanceKernel,norm_mul,he,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hp]
  exact mul_le_mul
    (Real.rpow_le_rpow_of_nonpos hδ hz (neg_nonpos.mpr (by positivity)))
    (hbound _ _ _) (norm_nonneg _) (Real.rpow_nonneg hδ.le _)
theorem exists_integrated_scaled_inverse_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {κ T : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ R D s r δ : ℝ, 1 ≤ R → 1 ≤ D → D ≤ R^2 → 0 < s → 0 < δ →
      ∀ (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) →
      (∀ᵐ z : Space (m+3) × Space (m+3) ∂μ.prod ν,
        ‖NormedSpace.normalize (z.1-z.2)-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) →
      (∀ᵐ z ∂μ.prod ν, 1 ≤ r*dist z.1 z.2 ∧ D^2/(r*dist z.1 z.2) ≤ R^(-κ)) →
      ∀ B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ,
      Measurable (fun p : (Space (m+3) × Space (m+3)) × Space (m+3) => B p.1.1 p.1.2 p.2) →
      (∀ x y, ContDiff ℝ ∞ (B x y)) →
      ∀ C : ℝ, 0 ≤ C → (∀ x y w, ‖B x y w‖ ≤ C) →
      (∀ x y k, k ≤ 2*(J+1)+(m+2)+1 → ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ k (B x y) w‖ ≤ C*D^k) →
      Integrable (fun z : Space (m+3) × Space (m+3) =>
        scaledWeightedInverseSum m J s r (z.1-z.2) (B z.1 z.2)) (μ.prod ν) →
      ∀ M P : ℝ,
      ‖(M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
          scaledWeightedInverseSum m J s r (z.1-z.2) (B z.1 z.2) ∂μ.prod ν) -
        (M⁻¹*P⁻¹) • (∫ z, scaledDistanceKernel m s r B z ∂μ.prod ν)‖ ≤
      |M⁻¹*P⁻¹| *((δ^(-(((m+2 : ℕ) : ℝ)/2))*A*C*R^(-T))*(μ.prod ν).real univ) := by
  obtain ⟨J,A,hA,hi⟩ := exists_scaled_weighted_inverse_order hgnomonic hquadratic m (T := T) hκ
  refine ⟨J,A,hA,?_⟩
  intro R D s r δ hR hD hDR hs hδ μ ν _ _ hsep hnear hfreq B hBm hBs C hC hbound hderiv hInt M P
  have ht := scaledDistanceKernel_integrable m s r δ hδ μ ν hsep B hBm hbound
  have he : ∀ᵐ z ∂μ.prod ν,
      ‖scaledWeightedInverseSum m J s r (z.1-z.2) (B z.1 z.2) -
        scaledDistanceKernel m s r B z‖ ≤ δ^(-(((m+2 : ℕ) : ℝ)/2))*A*C*R^(-T) := by
    filter_upwards [hsep,hnear,hfreq] with z hz hn hf
    have hdist : 0 < dist z.1 z.2 := (div_pos_iff_of_pos_right hs).mp (hδ.trans_le hz)
    have hzne : z.1-z.2 ≠ 0 := by
      intro h
      exact (ne_of_gt hdist) (by rw [sub_eq_zero.mp h,dist_self])
    have hnorm : ‖z.1-z.2‖ = dist z.1 z.2 := rfl
    have hh := hi R D hR hD hDR (z.1-z.2) hzne hn (B z.1 z.2) (hBs _ _)
      C hC (hderiv _ _) s r hs (by simpa only [hnorm] using hf.1)
      (by simpa only [hnorm] using hf.2)
    simp only [hnorm] at hh
    change ‖scaledWeightedInverseSum m J s r (z.1-z.2) (B z.1 z.2) -
      scaledDistanceKernel m s r B z‖ ≤ _ at hh
    apply hh.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hδ hz (neg_nonpos.mpr (by positivity))) hA) hC)
      (Real.rpow_nonneg (zero_le_one.trans hR) _)
  rw [← smul_sub,← integral_sub hInt ht,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const he) (abs_nonneg _)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem descriptorPairAmplitude_measurable {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (f : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) :
    Measurable (fun p : (Space d × Space d) × Space d =>
      descriptorPairAmplitude Q ρ f N σ J i B S p.1.1 p.1.2 p.2) := by
  have hm := descriptorAmbientProduct_measurable Q ρ f N σ J i B S
  exact (Complex.measurable_ofReal.comp (hm.comp (measurable_fst.fst.prodMk measurable_snd))).mul
    (Complex.measurable_ofReal.comp (hm.comp (measurable_fst.snd.prodMk measurable_snd)))
theorem maskedCellDistance_fourier_scaled_kernel (n : ℕ) (w₀ : Sphere (n+3))
    (Q : DyadicCube (n+3)) (ρ : Measure (Space (n+3))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i a : ℕ) (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere (n+3)))
    (hcover : ∀ b ∈ B, ∀ w : Sphere (n+3),
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (X Y : DyadicCube (n+3))
    (hne : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier), z.1-z.2 ≠ 0)
    (r : ℝ) :
    charFun (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) r =
      ((profileModelMass m N a)⁻¹*(profileModelMass m N a)⁻¹) •
        ∫ z, scaledDistanceKernel n ((2:ℝ)^a)⁻¹ r
          (descriptorPairAmplitude Q ρ (fun u => m (u/N)) N σ J i B S) z
          ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier) := by
  rw [maskedCellDistance_fourier w₀ Q ρ m N σ J i a B S hcover X Y r,← integral_smul]
  apply integral_congr_ae
  filter_upwards [hne] with z hz
  have hw : NormedSpace.normalize (z.1-z.2) =
      (normalizeToSphere w₀ (z.1-z.2) : Space (n+3)) :=
    (normalizeToSphere_coe_of_ne w₀ hz).symm
  have hexp : -((((n+3:ℕ):ℝ)-1)/2) = -(((n+2:ℕ):ℝ)/2) := by
    push_cast
    ring
  simp only [scaledDistanceKernel,descriptorPairAmplitude,descriptorPairWeight,hw,
    descriptorAmbientProduct_sphere,div_inv_eq_mul,hexp,Complex.real_smul,
    Complex.ofReal_mul]
  push_cast
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
variable {d : ℕ}
theorem descriptorAmbientProduct_global_bounds (Q : DyadicCube d)
    (ρ : Measure (Space d)) (f : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) (x w : Space d) :
    0 ≤ descriptorAmbientProduct Q ρ f N σ J i B S x w ∧
      descriptorAmbientProduct Q ρ f N σ J i B S x w ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun b _ => (descriptorAmbientMask_global_bounds Q ρ f N σ J i b (S b) x w).1)
  · exact Finset.prod_le_one
      (fun b _ => (descriptorAmbientMask_global_bounds Q ρ f N σ J i b (S b) x w).1)
      (fun b _ => (descriptorAmbientMask_global_bounds Q ρ f N σ J i b (S b) x w).2)
theorem descriptorPairAmplitude_norm_le (Q : DyadicCube d)
    (ρ : Measure (Space d)) (f : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) (x y w : Space d) :
    ‖descriptorPairAmplitude Q ρ f N σ J i B S x y w‖ ≤ 1 := by
  have hx := descriptorAmbientProduct_global_bounds Q ρ f N σ J i B S x w
  have hy := descriptorAmbientProduct_global_bounds Q ρ f N σ J i B S y w
  simp only [descriptorPairAmplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hx.1,abs_of_nonneg hy.1]
  exact (mul_le_mul hx.2 hy.2 hy.1 (by norm_num)).trans_eq (one_mul 1)
theorem descriptorPairAmplitude_contDiff (Q : DyadicCube d)
    (ρ : Measure (Space d)) (f : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) (x y : Space d) :
    ContDiff ℝ ∞ (descriptorPairAmplitude Q ρ f N σ J i B S x y) :=
  (Complex.ofRealCLM.contDiff.comp (descriptorAmbientProduct_contDiff Q ρ f N σ J i B S x)).mul
    (Complex.ofRealCLM.contDiff.comp (descriptorAmbientProduct_contDiff Q ρ f N σ J i B S y))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
theorem base_ambient {n : ℕ} (F : Finset PolicyDescriptor) (K L : ℕ)
    (D : ℝ) (hD : 0 ≤ D) (c : Space (n+2) → ℂ)
    (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x z : Space (n+2)) :
    (base F K L D hD c hc hcb).ambient Q ρ profile N σ J i S A x z =
      (descriptorAmbientProduct Q ρ profile N σ J i F S x z : ℂ)*(c x*(A⁻¹ : ℝ)) := by
  have hzero (b : PolicyDescriptor) :
      normalizedAmbientDescriptorJet Q ρ profile N σ J i b (S b)
        (MaskJetIndex.zero (n+2)).order (MaskJetIndex.zero (n+2)).vectors x z =
      descriptorAmbientMask Q ρ profile N σ J i b (S b) x z := by
    simp only [normalizedAmbientDescriptorJet,MaskJetIndex.zero,pow_zero,one_mul]
    rfl
  simp only [ambient,base,hzero,mul_one,descriptorAmbientProduct]
  ring
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
theorem rotated_inverse_coefficient_symbol (m j L : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (F : Finset PolicyDescriptor)
      (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (a : RootInverseIndex m j F),
      let g := normalizedAngular A ((rootInverseTerm m j F a).coefficient ∘ T)
      ContDiff ℝ ∞ g ∧
      (∀ t ≤ L, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t g w‖ ≤ (1:ℝ)^t) ∧
      ChartSymbolControl L (fun (_ : Space (m+3)) (w : Sphere (m+3)) => g w) 1 1 := by
  obtain ⟨C,hC,hcoeff⟩ := inverse_seed_coefficient_budget m j L
  obtain ⟨H,hH,hnormalize⟩ := ambient_angular_normalization (m+1) L
  refine ⟨H*C,one_le_mul_of_one_le_of_one_le hH hC,?_⟩
  intro F T a
  let B := (rootInverseTerm m j F a).coefficient
  have hB : ContDiff ℝ ∞ (B ∘ T) := (rootInverseTerm m j F a).coefficient_smooth.comp T.contDiff
  have hb : ∀ t ≤ L, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t (B ∘ T) w‖ ≤ C*(1:ℝ)^t := by
    intro t ht w
    rw [T.norm_iteratedFDeriv_comp_right,one_pow,mul_one]
    exact hcoeff ({b // b ∈ F} ⊕ {b // b ∈ F}) (fun _ => MaskJetIndex.zero (m+3)) a t ht (sphereMap T w)
  exact hnormalize (B ∘ T) hB C 1 (zero_lt_one.trans_le hC) le_rfl hb
theorem rootInverseLeftJets_order (m j : ℕ) (F : Finset PolicyDescriptor)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (a : RootInverseIndex m j F) :
    (∑ b ∈ F, (rootInverseLeftJets m j F T a b).order) ≤ 2*j := by
  have h := (MaskJetExpansion.product_hasOrder (ι := {b // b ∈ F} ⊕ {b // b ∈ F})).inverse j a
  change (∑ b, ((rootInverseTerm m j F a).jet b).order) ≤ 0+2*j at h
  rw [Fintype.sum_sum_type] at h
  have he : (∑ b ∈ F, (rootInverseLeftJets m j F T a b).order) =
      ∑ b : {b // b ∈ F}, ((rootInverseTerm m j F a).jet (.inl b)).order := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro b _
    simp only [rootInverseLeftJets,dif_pos b.property,MaskJetIndex.mapIsometry]
  rw [he]
  omega
theorem rootInverseRightJets_order (m j : ℕ) (F : Finset PolicyDescriptor)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (a : RootInverseIndex m j F) :
    (∑ b ∈ F, (rootInverseRightJets m j F T a b).order) ≤ 2*j := by
  have h := (MaskJetExpansion.product_hasOrder (ι := {b // b ∈ F} ⊕ {b // b ∈ F})).inverse j a
  change (∑ b, ((rootInverseTerm m j F a).jet b).order) ≤ 0+2*j at h
  rw [Fintype.sum_sum_type] at h
  have he : (∑ b ∈ F, (rootInverseRightJets m j F T a b).order) =
      ∑ b : {b // b ∈ F}, ((rootInverseTerm m j F a).jet (.inr b)).order := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro b _
    simp only [rootInverseRightJets,dif_pos b.property,MaskJetIndex.mapIsometry]
  rw [he]
  omega
theorem exists_rotatedRootSymbols (m j L : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (F : Finset PolicyDescriptor)
      (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)), Nonempty (RotatedRootSymbols m j L F T A) := by
  obtain ⟨A,hA,hcoeff⟩ := rotated_inverse_coefficient_symbol m j L
  refine ⟨A,hA,?_⟩
  intro F T
  let base := DescriptorJetSymbol.base (n := m+1) F (2*j) L 1 (by norm_num)
    (fun _ => 1) measurable_const (by simp)
  let left (a : RootInverseIndex m j F) : DescriptorJetSymbol (m+1) (2*j) L F 1 :=
    { base with
      jet := rootInverseLeftJets m j F T a
      order_le := rootInverseLeftJets_order m j F T a
      angular := normalizedAngular A ((rootInverseTerm m j F a).coefficient ∘ T)
      angular_smooth := (hcoeff F T a).1
      angular_derivative := (hcoeff F T a).2.1
      angular_control := (hcoeff F T a).2.2 }
  let right (a : RootInverseIndex m j F) : DescriptorJetSymbol (m+1) (2*j) L F 1 :=
    { base with jet := rootInverseRightJets m j F T a, order_le := rootInverseRightJets_order m j F T a }
  exact ⟨⟨left,right,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
namespace RotatedRootSymbols
variable {m j L : ℕ} {F : Finset PolicyDescriptor}
  {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} {A : ℝ}
theorem left_value (H : RotatedRootSymbols m j L F T A)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (U : ℝ) (a : RootInverseIndex m j F) (x : Space (m+3)) (w : Sphere (m+3)) :
    (H.left a).value Q ρ profile N σ J i S U x w =
      (∏ b : {b // b ∈ F}, (((rootInverseTerm m j F a).jet (.inl b)).mapIsometry T.symm).normalizedValue
        (descriptorMaskRadius N σ b) (descriptorAmbientMask Q ρ profile N σ J i b (S b) x) w) *
      ((U⁻¹:ℝ):ℂ)*normalizedAngular A ((rootInverseTerm m j F a).coefficient ∘ T) w := by
  simp only [DescriptorJetSymbol.value,DescriptorJetSymbol.multiplier,descriptorJetProduct,H.left_spatial,
    H.left_angular,one_mul,id_eq]
  rw [H.left_jet a]
  rw [← Finset.prod_coe_sort]
  have hp : (∏ b : {b // b ∈ F},
      normalizedDescriptorJet Q ρ profile N σ J i b (S b)
        (rootInverseLeftJets m j F T a b).order (rootInverseLeftJets m j F T a b).vectors x w) =
      ∏ b : {b // b ∈ F}, (((rootInverseTerm m j F a).jet (.inl b)).mapIsometry T.symm).normalizedValue
        (descriptorMaskRadius N σ b) (descriptorAmbientMask Q ρ profile N σ J i b (S b) x) w := by
    apply Finset.prod_congr rfl
    intro b _
    have hj : rootInverseLeftJets m j F T a b =
        ((rootInverseTerm m j F a).jet (.inl b)).mapIsometry T.symm := by
      unfold rootInverseLeftJets
      exact dif_pos b.property
    rw [hj]
    rfl
  change (∏ b : {b // b ∈ F}, _) * _ = _
  rw [hp]
  ring
theorem right_value (H : RotatedRootSymbols m j L F T A)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (U : ℝ) (a : RootInverseIndex m j F) (y : Space (m+3)) (w : Sphere (m+3)) :
    (H.right a).value Q ρ profile N σ J i S U y w =
      (∏ b : {b // b ∈ F}, (((rootInverseTerm m j F a).jet (.inr b)).mapIsometry T.symm).normalizedValue
        (descriptorMaskRadius N σ b) (descriptorAmbientMask Q ρ profile N σ J i b (S b) y) w) *
      ((U⁻¹:ℝ):ℂ) := by
  simp only [DescriptorJetSymbol.value,DescriptorJetSymbol.multiplier,descriptorJetProduct,H.right_spatial,
    H.right_angular,one_mul,mul_one,id_eq]
  rw [H.right_jet a]
  rw [← Finset.prod_coe_sort]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  have hj : rootInverseRightJets m j F T a b =
      ((rootInverseTerm m j F a).jet (.inr b)).mapIsometry T.symm := by
    unfold rootInverseRightJets
    exact dif_pos b.property
  rw [hj]
  rfl
theorem expansion (H : RotatedRootSymbols m j L F T A) (hA : 0 < A)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    {U : ℝ} (hU : 0 < U) (x y : Space (m+3)) (w : Sphere (m+3)) :
    rotatedInverseAmplitude m T (descriptorPairAmplitude Q ρ profile N σ J i F S x y) j w =
      ∑ a : RootInverseIndex m j F, ((rootInverseWeight m j F N σ a*(U*A)*U:ℝ):ℂ) *
        ((H.left a).value Q ρ profile N σ J i S U x w *
          (H.right a).value Q ρ profile N σ J i S U y w) := by
  let B : ({b // b ∈ F} ⊕ {b // b ∈ F}) → (Space (m+3) × Space (m+3)) → Space (m+3) → ℝ :=
    fun b xy => Sum.elim (fun c : {b // b ∈ F} => descriptorAmbientMask Q ρ profile N σ J i c (S c) xy.1)
      (fun c : {b // b ∈ F} => descriptorAmbientMask Q ρ profile N σ J i c (S c) xy.2) b
  have hB (b) (xy : Space (m+3) × Space (m+3)) : ContDiff ℝ ∞ (B b xy) := by
    cases b with
    | inl b => exact descriptorAmbientMask_contDiff Q ρ profile N σ J i b (S b) xy.1
    | inr b => exact descriptorAmbientMask_contDiff Q ρ profile N σ J i b (S b) xy.2
  have hp : descriptorPairAmplitude Q ρ profile N σ J i F S x y =
      fun z => ∏ b, (B b (x,y) z:ℂ) := by
    funext z
    simp only [B,descriptorPairAmplitude,descriptorAmbientProduct,Fintype.prod_sum_type,
      Sum.elim_inl,Sum.elim_inr,Complex.ofReal_prod]
    rw [← Finset.prod_coe_sort F,← Finset.prod_coe_sort F]
  rw [hp]
  have hr : ∀ b, rootInverseRadii F N σ b ≠ 0 := by
    intro b
    cases b with
    | inl b => exact (descriptorMaskRadius_pos N σ b).ne'
    | inr b => exact (descriptorMaskRadius_pos N σ b).ne'
  rw [MaskJetExpansion.rotatedInverseAmplitude_product_radius_jets m j T _ hr B hB (x,y) w]
  apply Finset.sum_congr rfl
  intro a _
  change (rootInverseTerm m j F a).radiusCoefficient (rootInverseRadii F N σ) (T w) *
      (∏ b, (((rootInverseTerm m j F a).jet b).mapIsometry T.symm).normalizedValue
        (rootInverseRadii F N σ b) (B b (x,y)) w) = _
  rw [MaskJetTerm.radiusCoefficient]
  change (rootInverseTerm m j F a).coefficient (T w) * (rootInverseWeight m j F N σ a : ℂ) *
      (∏ b, (((rootInverseTerm m j F a).jet b).mapIsometry T.symm).normalizedValue
        (rootInverseRadii F N σ b) (B b (x,y)) w) = _
  rw [Fintype.prod_sum_type,H.left_value,H.right_value]
  simp only [rootInverseRadii,B,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_mul]
  have hn := normalizedAngular_restore hA ((rootInverseTerm m j F a).coefficient ∘ T) (w:Space (m+3))
  simp only [Function.comp_apply] at hn
  have hu : (U:ℂ)*(U⁻¹:ℝ) = 1 := by
    rw [← Complex.ofReal_mul,mul_inv_cancel₀ hU.ne',Complex.ofReal_one]
  rw [← hn]
  symm
  calc
    _ = ((A:ℂ)*normalizedAngular A ((rootInverseTerm m j F a).coefficient ∘ T) w) *
        (rootInverseWeight m j F N σ a : ℂ) *
        ((∏ b : {b // b ∈ F}, (((rootInverseTerm m j F a).jet (.inl b)).mapIsometry T.symm).normalizedValue
          (descriptorMaskRadius N σ b) (descriptorAmbientMask Q ρ profile N σ J i b (S b) x) w) *
        (∏ b : {b // b ∈ F}, (((rootInverseTerm m j F a).jet (.inr b)).mapIsometry T.symm).normalizedValue
          (descriptorMaskRadius N σ b) (descriptorAmbientMask Q ρ profile N σ J i b (S b) y) w)) *
        ((U:ℂ)*(U⁻¹:ℝ))*((U:ℂ)*(U⁻¹:ℝ)) := by ring
    _ = _ := by rw [hu]; ring
end RotatedRootSymbols
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem normalized_stationary_coefficient_le {p q j : ℕ}
    (hpq : p+q ≤ 2*j) {Λ D s h : ℝ} (hΛ : 0 < Λ) (hD : 1 ≤ D)
    (hs : 0 < s) (hh : 0 ≤ h) (hDΛ : D^2 ≤ Λ) (hΛs : Λ ≤ 4*s) :
    |Λ^h*(Λ^j)⁻¹*D^(p+q)/(s^h)| ≤ 4^h := by
  have hc : 0 ≤ Λ^h*(Λ^j)⁻¹*D^(p+q) := by positivity
  rw [abs_of_nonneg (div_nonneg hc (Real.rpow_nonneg hs.le _))]
  have hratio : D^2/Λ ≤ 1 := (div_le_one hΛ).mpr hDΛ
  have hpow : (D^2/Λ)^j ≤ 1 := pow_le_one₀ (by positivity) hratio
  have hnum : Λ^h*(Λ^j)⁻¹*D^(p+q) ≤ Λ^h :=
    (stationary_normalized_coefficient_le hpq hΛ hD h).trans
      ((mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hΛ.le _)).trans_eq (mul_one _))
  calc
    _ ≤ Λ^h/s^h := div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hs.le _)
    _ = (Λ/s)^h := (Real.div_rpow hΛ.le hs.le h).symm
    _ ≤ 4^h := Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hs).mpr hΛs) hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem rootInverseTerm_order (m j : ℕ) (F : Finset PolicyDescriptor)
    (a : RootInverseIndex m j F) :
    (∑ b, ((rootInverseTerm m j F a).jet b).order) ≤ 2*j := by
  simpa only [MaskJetTerm.order,Nat.zero_add,rootInverseTerm] using
    (MaskJetExpansion.product_hasOrder (ι := {b // b ∈ F} ⊕ {b // b ∈ F})).inverse (m := m) j a
theorem card_rootInverseIndex (m j : ℕ) (F : Finset PolicyDescriptor) :
    Fintype.card (RootInverseIndex m j F) =
      MaskJetExpansion.inverseMultiplicity (m+2) j*(1+2*F.card*(m+3))^(2*j) := by
  rw [MaskJetExpansion.card_inverse_product,Fintype.card_sum]
  simp only [Fintype.card_coe]
  congr 3
  ring
theorem rootInverseWeight_nonneg (m j : ℕ) (F : Finset PolicyDescriptor) (N : ℕ) (σ : ℝ)
    (a : RootInverseIndex m j F) : 0 ≤ rootInverseWeight m j F N σ a := by
  apply Finset.prod_nonneg
  intro b _
  apply pow_nonneg
  apply inv_nonneg.mpr
  cases b with
  | inl b => exact (descriptorMaskRadius_pos N σ b).le
  | inr b => exact (descriptorMaskRadius_pos N σ b).le
theorem rootInverseWeight_le (m j : ℕ) (F : Finset PolicyDescriptor) (N : ℕ) (σ : ℝ)
    {E : ℝ} (hE : 1 ≤ E)
    (hF : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (a : RootInverseIndex m j F) : rootInverseWeight m j F N σ a ≤ E^(2*j) := by
  have hr (b) : 0 ≤ (rootInverseRadii F N σ b)⁻¹ := by
    cases b with
    | inl b => exact inv_nonneg.mpr (descriptorMaskRadius_pos N σ b).le
    | inr b => exact inv_nonneg.mpr (descriptorMaskRadius_pos N σ b).le
  have hbound (b) : (rootInverseRadii F N σ b)⁻¹ ≤ E := by
    cases b with
    | inl b => exact hF b b.property
    | inr b => exact hF b b.property
  calc
    _ ≤ ∏ b : {b // b ∈ F} ⊕ {b // b ∈ F}, E^((rootInverseTerm m j F a).jet b).order :=
      Finset.prod_le_prod (fun b _ => pow_nonneg (hr b) _)
        (fun b _ => pow_le_pow_left₀ (hr b) (hbound b) _)
    _ = E^(∑ b, ((rootInverseTerm m j F a).jet b).order) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ E^(2*j) := pow_le_pow_right₀ hE (rootInverseTerm_order m j F a)
theorem rotated_root_normalized_coefficient_le (m j : ℕ) (F : Finset PolicyDescriptor)
    (N : ℕ) (σ U A : ℝ) {E Λ V h : ℝ} (hE : 1 ≤ E)
    (hF : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hΛ : 0 < Λ) (hV : 0 < V) (hh : 0 ≤ h)
    (hEΛ : E^2 ≤ Λ) (hΛV : Λ ≤ 4*V) (a : RootInverseIndex m j F) :
    ‖((Λ^h*(Λ^j)⁻¹/(V^h) : ℝ) : ℂ)*
      (rootInverseWeight m j F N σ a*(U*A)*U : ℝ)‖ ≤ (|U*A| * |U|)*4^h := by
  have hγ : 0 ≤ Λ^h*(Λ^j)⁻¹/(V^h) := by positivity
  have hr := normalized_stationary_coefficient_le
    (p := 2*j) (q := 0) (j := j) (by omega) hΛ hE hV hh hEΛ hΛV
  simp only [add_zero] at hr
  have hr' : Λ^h*(Λ^j)⁻¹*E^(2*j)/(V^h) ≤ (4:ℝ)^h := (le_abs_self _).trans hr
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hγ,abs_mul,abs_mul,abs_of_nonneg (rootInverseWeight_nonneg m j F N σ a)]
  calc
    _ ≤ (Λ^h*(Λ^j)⁻¹/(V^h))*(E^(2*j)*|U*A| * |U|) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (rootInverseWeight_le m j F N σ hE hF a) (abs_nonneg _))
          (abs_nonneg _)) hγ
    _ = (|U*A| * |U|)*(Λ^h*(Λ^j)⁻¹*E^(2*j)/(V^h)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr' (by positivity)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
variable {d : ℕ}
theorem spatial_inverse_sphere_joint_integrable
    (δ : ℝ) (hδ : 0 < δ) (j : ℕ) (s : ℝ)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) :
    Integrable (fun p : Sphere d × (Space d × Space d) =>
      (↑((dist p.2.1 p.2.2/s)^j)⁻¹ : ℂ) *
        (Complex.exp (Complex.I*((r*inner ℝ (p.1 : Space d) (p.2.1-p.2.2) : ℝ) : ℂ))*
          (b p.2.1 p.1*star (c p.2.2 p.1)))) ((sphereMeasure d).prod (μ.prod ν)) := by
  let K : Sphere d × (Space d × Space d) → ℂ := fun p =>
    (↑((dist p.2.1 p.2.2/s)^j)⁻¹ : ℂ) *
      (Complex.exp (Complex.I*((r*inner ℝ (p.1 : Space d) (p.2.1-p.2.2) : ℝ) : ℂ))*
        (b p.2.1 p.1*star (c p.2.2 p.1)))
  have hK : Measurable K := by
    apply Measurable.mul
    · exact Complex.measurable_ofReal.comp
        (((measurable_snd.fst.dist measurable_snd.snd).div_const s).pow_const j).inv
    · apply Measurable.mul
      · fun_prop
      · exact (hb.comp (measurable_snd.fst.prodMk measurable_fst)).mul
          (continuous_star.measurable.comp (hc.comp (measurable_snd.snd.prodMk measurable_fst)))
  have hbound : ∀ᵐ p ∂(sphereMeasure d).prod (μ.prod ν), ‖K p‖ ≤ (δ^j)⁻¹*(B*C) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hsep] with p hp
    have hp0 : 0 ≤ dist p.2.1 p.2.2/s := (hδ.trans_le hp).le
    have hpower : ((dist p.2.1 p.2.2/s)^j)⁻¹ ≤ (δ^j)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hδ j)
        (pow_le_pow_left₀ hδ.le hp j)
    have hphase : ‖Complex.exp
        (Complex.I*((r*inner ℝ (p.1 : Space d) (p.2.1-p.2.2) : ℝ) : ℂ))‖ = 1 := by
      simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
    simp only [K,norm_mul,hphase,one_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hp0 j))]
    exact mul_le_mul hpower (mul_le_mul (hbB _ _) (hcC _ _) (norm_nonneg _) hB)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr (pow_nonneg hδ.le j))
  exact Integrable.of_bound hK.aestronglyMeasurable ((δ^j)⁻¹*(B*C)) hbound
theorem spatial_inverse_sphere_term_integrable
    (δ : ℝ) (hδ : 0 < δ) (j : ℕ) (s : ℝ)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) :
    Integrable (fun z : Space d × Space d =>
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        ∫ w : Sphere d,
          Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
            (b z.1 w*star (c z.2 w)) ∂sphereMeasure d) (μ.prod ν) := by
  simpa only [integral_const_mul] using
    (spatial_inverse_sphere_joint_integrable δ hδ j s μ ν hsep b c hb hc hB hbB hcC r).integral_prod_right
theorem spatial_inverse_sphere_separation
    (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ℕ) {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ L)
    (M P : ℝ) (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) :
    (M⁻¹*P⁻¹) • ∫ z : Space d × Space d,
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        ∫ w : Sphere d,
          Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
            (b z.1 w*star (c z.2 w)) ∂sphereMeasure d ∂μ.prod ν =
    ∫ w : Sphere d, (∫ ξ : Space d, spatialFourierCoeff (d := d) δ L hδ hL j ξ *
      (endpointTransform μ M (fun x w => spatialFourierPhase s ξ x*b x w) r w *
        star (endpointTransform ν P (fun x w => spatialFourierPhase s ξ x*c x w) r w)))
      ∂sphereMeasure d := by
  let K : Sphere d × (Space d × Space d) → ℂ := fun p =>
    (↑((dist p.2.1 p.2.2/s)^j)⁻¹ : ℂ) *
      (Complex.exp (Complex.I*((r*inner ℝ (p.1 : Space d) (p.2.1-p.2.2) : ℝ) : ℂ))*
        (b p.2.1 p.1*star (c p.2.2 p.1)))
  have hi : Integrable K ((sphereMeasure d).prod (μ.prod ν)) :=
    spatial_inverse_sphere_joint_integrable δ hδ j s μ ν
      (hsep.mono fun _ hz => hz.1) b c hb hc hB hbB hcC r
  have hswap := (integral_integral_swap (f := fun w z => K (w,z)) hi).symm
  have he : (∫ z : Space d × Space d,
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        ∫ w : Sphere d,
          Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
            (b z.1 w*star (c z.2 w)) ∂sphereMeasure d ∂μ.prod ν) =
        ∫ w : Sphere d, ∫ z : Space d × Space d, K (w,z) ∂μ.prod ν ∂sphereMeasure d := by
    simpa only [K,integral_const_mul] using hswap
  rw [he,← integral_smul]
  apply integral_congr_ae
  filter_upwards with w
  exact spatial_inverse_endpoint_separation δ L hδ hL j hs μ ν hsep M P b c hb hc hB hbB hcC r w
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
variable {d : ℕ}
private theorem separated_factor_measurable
    {F : Space d → Space d → ℂ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : Space d × Sphere d => F p.1 p.2) :=
  hF.comp (measurable_fst.prodMk (continuous_subtype_val.measurable.comp measurable_snd))
private theorem separated_sphere_integrable
    (S : SmoothSeparation (Space d) (Space d) (Space d))
    (hmeas : ∀ i : S.index, Measurable (Function.uncurry (S.left i)) ∧
      Measurable (Function.uncurry (S.right i)))
    (B C : S.index → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hbB : ∀ i x (w : Sphere d), ‖S.left i x w‖ ≤ B i)
    (hcC : ∀ i x (w : Sphere d), ‖S.right i x w‖ ≤ C i)
    (r : ℝ) (i : S.index) (z : Space d × Space d) :
    Integrable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (S.left i z.1 w*S.right i z.2 w)) (sphereMeasure d) := by
  have hm : Measurable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (S.left i z.1 w*S.right i z.2 w)) := by
    apply Measurable.mul
    · fun_prop
    · exact ((separated_factor_measurable (hmeas i).1).comp
        (measurable_const.prodMk measurable_id)).mul
        ((separated_factor_measurable (hmeas i).2).comp
          (measurable_const.prodMk measurable_id))
  apply Integrable.of_bound hm.aestronglyMeasurable (B i*C i)
  filter_upwards with w
  have he : ‖Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  simp only [norm_mul,he,one_mul]
  exact mul_le_mul (hbB i z.1 w) (hcC i z.2 w) (norm_nonneg _) (hB i)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem scaledWeightedInverseSum_eq_terms (m J : ℕ) (s r : ℝ)
    (B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ)
    (z : Space (m+3) × Space (m+3)) :
    scaledWeightedInverseSum m J s r (z.1-z.2) (B z.1 z.2) =
      ∑ j ∈ Finset.range (J+1),
        (((r*s)^(((m+2 : ℕ) : ℝ)/2)*((r*s)^j)⁻¹ : ℝ) : ℂ)*
          scaledInverseTerm m j s r B z := by
  unfold scaledWeightedInverseSum scaledInverseTerm
  apply Finset.sum_congr rfl
  intro j _
  simp only [dist_eq_norm,Complex.ofReal_mul,mul_assoc]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ContDiff
theorem rotatedScaledWeightedInverseSum_eq_terms (m J : ℕ)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (s r : ℝ)
    (B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ)
    (z : Space (m+3) × Space (m+3)) :
    rotatedScaledWeightedInverseSum m J T s r (z.1-z.2) (B z.1 z.2) =
      ∑ j ∈ Finset.range (J+1),
        (((r*s)^(((m+2 : ℕ) : ℝ)/2)*((r*s)^j)⁻¹ : ℝ) : ℂ)*
          rotatedScaledInverseTerm m j T s r B z := by
  unfold rotatedScaledWeightedInverseSum scaledWeightedInverseSum rotatedScaledInverseTerm
  apply Finset.sum_congr rfl
  intro j _
  rw [← sphere_integral_rotation T]
  simp only [T.norm_map,dist_eq_norm,Complex.ofReal_mul,mul_assoc]
  congr 3
  apply integral_congr_ae
  filter_upwards with w
  simp only [sphereMap,T.inner_map_map,rotatedInverseAmplitude]
 theorem exists_rotated_scaled_weighted_inverse_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {κ E : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ R D : ℝ, 1 ≤ R → 1 ≤ D → D ≤ R^2 →
      ∀ (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (z : Space (m+3)), z ≠ 0 →
      ‖T (normalize z)-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 →
      ∀ B : Space (m+3) → ℂ, ContDiff ℝ ∞ B →
      ∀ C : ℝ, 0 ≤ C →
      (∀ j ≤ 2*(J+1)+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ s r : ℝ, 0 < s → 1 ≤ r*‖z‖ → D^2/(r*‖z‖) ≤ R^(-κ) →
      ‖rotatedScaledWeightedInverseSum m J T s r z B -
          (((‖z‖/s)^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
            Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z)‖ ≤
        (‖z‖/s)^(-(((m+2 : ℕ) : ℝ)/2))*A*C*R^(-E) := by
  obtain ⟨J,A,hA,hi⟩ := exists_scaled_weighted_inverse_order hgnomonic hquadratic m (T := E) hκ
  refine ⟨J,A,hA,?_⟩
  intro R D hR hD hDR T z hz hnear B hB C hC hderiv s r hs hfreq hratio
  have hTz : T z ≠ 0 := by
    intro h
    exact hz (T.injective (h.trans T.map_zero.symm))
  have hb : ∀ j ≤ 2*(J+1)+(m+2)+1, ∀ w : Sphere (m+3),
      ‖iteratedFDeriv ℝ j (B ∘ T.symm) w‖ ≤ C*D^j := by
    intro j hj w
    rw [T.symm.norm_iteratedFDeriv_comp_right]
    exact hderiv j hj (sphereMap T.symm w)
  have he := hi R D hR hD hDR (T z) hTz
    (by simpa only [linearIsometryEquiv_normalize] using hnear)
    (B ∘ T.symm) (hB.comp T.symm.contDiff) C hC hb s r hs
    (by simpa only [T.norm_map] using hfreq) (by simpa only [T.norm_map] using hratio)
  simpa only [rotatedScaledWeightedInverseSum,T.norm_map,linearIsometryEquiv_normalize,
    Function.comp_apply,T.symm_apply_apply] using he
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
namespace MaskJetIndex
end MaskJetIndex
namespace SmoothSeparation
variable {X Y E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem scaleTerms_value (S : SmoothSeparation X Y E) (c : S.index → ℂ)
    (x : X) (y : Y) (z : E) :
    (S.scaleTerms c).value x y z = letI := S.finite; ∑ i : S.index, c i*(S.left i x z*S.right i y z) := by
  letI := S.finite
  apply Finset.sum_congr rfl
  intro i _
  exact mul_assoc _ _ _
end SmoothSeparation
variable {ι τ : Type} {X Y : Type} [Fintype ι] [Fintype τ]
  [DecidableEq ι] [DecidableEq τ]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped ContDiff
variable {ι τ : Type} {X Y : Type} [Fintype ι] [Fintype τ]
  [DecidableEq ι] [DecidableEq τ]
theorem seededJetSeparation_left (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3))
    (r : ι ⊕ τ → ℝ) (B : ι → X → Space (m+3) → ℂ)
    (C : τ → Y → Space (m+3) → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (hC : ∀ i y, ContDiff ℝ ∞ (C i y))
    (a : (seededPairJets m j k).index) (x : X) (z : Space (m+3)) :
    (seededJetSeparation m j k r B C hB hC).left a x z =
      ((seededPairJets m j k).term a).coefficient z *
        ∏ i, (((seededPairJets m j k).term a).jet (.inl i)).scaledValue
          (r (.inl i)) (B i x) z := rfl
theorem seededJetSeparation_right (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3))
    (r : ι ⊕ τ → ℝ) (B : ι → X → Space (m+3) → ℂ)
    (C : τ → Y → Space (m+3) → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (hC : ∀ i y, ContDiff ℝ ∞ (C i y))
    (a : (seededPairJets m j k).index) (y : Y) (z : Space (m+3)) :
    (seededJetSeparation m j k r B C hB hC).right a y z =
      ∏ i, (((seededPairJets m j k).term a).jet (.inr i)).scaledValue
        (r (.inr i)) (C i y) z := rfl
theorem seededJetSeparation_exact (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3))
    (r : ι ⊕ τ → ℝ) (hr : ∀ i, r i ≠ 0)
    (B : ι → X → Space (m+3) → ℂ) (C : τ → Y → Space (m+3) → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (hC : ∀ i y, ContDiff ℝ ∞ (C i y))
    (x : X) (y : Y) (e : Sphere (m+3)) :
    localInverseAmplitude m
      (fun z => (∏ i, (k (.inl i)).scaledValue (r (.inl i)) (B i x) z) *
        (∏ i, (k (.inr i)).scaledValue (r (.inr i)) (C i y) z)) j e =
      ((seededJetSeparation m j k r B C hB hC).scaleTerms
        (fun a => (MaskJetExpansion.seededRadiusWeight m j k r a : ℂ))).value x y e := by
  let F : ι ⊕ τ → X × Y → Space (m+3) → ℂ :=
    fun i xy z => Sum.elim (fun a => B a xy.1 z) (fun b => C b xy.2 z) i
  have hF (i : ι ⊕ τ) (xy : X × Y) : ContDiff ℝ ∞ (F i xy) := by
    cases i with
    | inl i => exact hB i xy.1
    | inr i => exact hC i xy.2
  have heq :
      (fun z => (∏ i, (k (.inl i)).scaledValue (r (.inl i)) (B i x) z) *
        (∏ i, (k (.inr i)).scaledValue (r (.inr i)) (C i y) z)) =
      fun z => ∏ i, (k i).scaledValue (r i) (F i (x,y)) z := by
    funext z
    rw [Fintype.prod_sum_type]
    rfl
  rw [heq,MaskJetExpansion.localInverseAmplitude_seeded_jets m j k r hr F hF (x,y) e,
    SmoothSeparation.scaleTerms_value]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.prod_sum_type,seededJetSeparation_left,seededJetSeparation_right]
  dsimp only [F,Sum.elim_inl,Sum.elim_inr]
  change (((seededPairJets m j k).term a).coefficient e *
      (MaskJetExpansion.seededRadiusWeight m j k r a : ℂ)) * (_ * _) =
    (MaskJetExpansion.seededRadiusWeight m j k r a : ℂ) *
      ((((seededPairJets m j k).term a).coefficient e * _) * _)
  ring
theorem seededJetSeparation_added_order (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3))
    (a : (seededPairJets m j k).index) :
    (∑ i, ((((seededPairJets m j k).term a).jet (.inl i)).order-(k (.inl i)).order)) +
      (∑ i, ((((seededPairJets m j k).term a).jet (.inr i)).order-(k (.inr i)).order)) ≤ 2*j := by
  have h := MaskJetExpansion.seed_inverse_added_order m j k a
  rw [Fintype.sum_sum_type] at h
  exact h
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
namespace MaskJetExpansion
variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
theorem seed_inverse_single_order (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (a : ((seed k).inverse m j).index) (i : ι) :
    ((((seed k).inverse m j).term a).jet i).order ≤ (k i).order+2*j := by
  have hbase := (seed_ordersExtend k).inverse j a i
  have hsingle : ((((seed k).inverse m j).term a).jet i).order-(k i).order ≤
      ∑ t, (((((seed k).inverse m j).term a).jet t).order-(k t).order) :=
    Finset.single_le_sum
      (f := fun t => ((((seed k).inverse m j).term a).jet t).order-(k t).order)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have htotal := seed_inverse_added_order m j k a
  omega
theorem seed_inverse_left_order (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3))
    (a : ((seed k).inverse m j).index) :
    (∑ i, ((((seed k).inverse m j).term a).jet (.inl i)).order) ≤
      (∑ i, (k (.inl i)).order)+2*j := by
  have htotal := seededJetSeparation_added_order m j k a
  change
    (∑ i, (((((seed k).inverse m j).term a).jet (.inl i)).order-(k (.inl i)).order)) +
      (∑ i, (((((seed k).inverse m j).term a).jet (.inr i)).order-(k (.inr i)).order)) ≤ 2*j
    at htotal
  have hsum :
      (∑ i, (((((seed k).inverse m j).term a).jet (.inl i)).order-(k (.inl i)).order)) +
        (∑ i, (k (.inl i)).order) =
        ∑ i, ((((seed k).inverse m j).term a).jet (.inl i)).order := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel ((seed_ordersExtend k).inverse j a (.inl i))
  omega
end MaskJetExpansion
namespace DescriptorJetSymbol
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
theorem inverseLeftJets_order (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (j : ℕ)
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index) :
    (∑ b ∈ F, (f.inverseLeftJets g j a b).order) ≤ KL+2*j := by
  let k := descriptorInverseSeed f g
  let T := (MaskJetExpansion.seed k).inverse m j
  have hleft := MaskJetExpansion.seed_inverse_left_order m j k a
  have hinitial : (∑ i : DescriptorInverseLabel F, (k (.inl i)).order) =
      ∑ b ∈ F, (f.jet b).order := by
    rw [Fintype.sum_sum_type]
    simp only [k,descriptorInverseSeed,Sum.elim_inl,Sum.elim_inr,MaskJetIndex.zero,
      Fintype.sum_unique,zero_add]
    exact Finset.sum_coe_sort F (fun b => (f.jet b).order)
  have hout : (∑ b ∈ F, (f.inverseLeftJets g j a b).order) =
      ∑ b : {b // b ∈ F}, ((T.term a).jet (.inl (.inr b))).order := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro b _
    simp only [inverseLeftJets,dif_pos b.property]
    rfl
  rw [hinitial] at hleft
  rw [hout]
  have hpartial : (∑ b : {b // b ∈ F}, ((T.term a).jet (.inl (.inr b))).order) ≤
      ∑ i : DescriptorInverseLabel F, ((T.term a).jet (.inl i)).order := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    omega
  exact hpartial.trans (hleft.trans (Nat.add_le_add_right f.order_le (2*j)))
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
namespace MaskJetExpansion
variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
theorem seed_inverse_right_order (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3))
    (a : ((seed k).inverse m j).index) :
    (∑ i, ((((seed k).inverse m j).term a).jet (.inr i)).order) ≤
      (∑ i, (k (.inr i)).order)+2*j := by
  have htotal := seededJetSeparation_added_order m j k a
  change
    (∑ i, (((((seed k).inverse m j).term a).jet (.inl i)).order-(k (.inl i)).order)) +
      (∑ i, (((((seed k).inverse m j).term a).jet (.inr i)).order-(k (.inr i)).order)) ≤ 2*j
    at htotal
  have hsum :
      (∑ i, (((((seed k).inverse m j).term a).jet (.inr i)).order-(k (.inr i)).order)) +
        (∑ i, (k (.inr i)).order) =
        ∑ i, ((((seed k).inverse m j).term a).jet (.inr i)).order := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel ((seed_ordersExtend k).inverse j a (.inr i))
  omega
end MaskJetExpansion
namespace DescriptorJetSymbol
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
theorem inverseRightJets_order (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (j : ℕ)
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index) :
    (∑ b ∈ G, (f.inverseRightJets g j a b).order) ≤ KR+2*j := by
  let k := descriptorInverseSeed f g
  let T := (MaskJetExpansion.seed k).inverse m j
  have hright := MaskJetExpansion.seed_inverse_right_order m j k a
  have hinitial : (∑ i : DescriptorInverseLabel G, (k (.inr i)).order) =
      ∑ b ∈ G, (g.jet b).order := by
    rw [Fintype.sum_sum_type]
    simp only [k,descriptorInverseSeed,Sum.elim_inl,Sum.elim_inr,MaskJetIndex.zero,
      Fintype.sum_unique,zero_add]
    exact Finset.sum_coe_sort G (fun b => (g.jet b).order)
  have hout : (∑ b ∈ G, (f.inverseRightJets g j a b).order) =
      ∑ b : {b // b ∈ G}, ((T.term a).jet (.inr (.inr b))).order := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro b _
    simp only [inverseRightJets,dif_pos b.property]
    rfl
  rw [hinitial] at hright
  rw [hout]
  have hpartial : (∑ b : {b // b ∈ G}, ((T.term a).jet (.inr (.inr b))).order) ≤
      ∑ i : DescriptorInverseLabel G, ((T.term a).jet (.inr i)).order := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    omega
  exact hpartial.trans (hright.trans (Nat.add_le_add_right g.order_le (2*j)))
end DescriptorJetSymbol
theorem exists_inverse_left_symbol (m j R : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (KL KR L : ℕ) (F G : Finset PolicyDescriptor) (D : ℝ)
      (f : DescriptorJetSymbol (m+1) KL L F D)
      (g : DescriptorJetSymbol (m+1) KR L G D),
      1 ≤ D → R+2*j ≤ L →
      ∀ a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index,
      ∃ u : DescriptorJetSymbol (m+1) (KL+2*j) R F D,
        u.jet = f.inverseLeftJets g j a ∧ u.spatial = f.spatial ∧
        u.angular = normalizedAngular A
          (fun z => (((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).coefficient z *
            ((((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
              (.inl (.inl ()))).scaledValue D⁻¹ f.angular z) := by
  obtain ⟨A,hA,hnormalize⟩ := inverse_angular_symbol m j R
  refine ⟨A,hA,?_⟩
  intro KL KR L F G D f g hD hL a
  let k := descriptorInverseSeed f g
  let p := (((MaskJetExpansion.seed k).inverse m j).term a).jet (.inl (.inl ()))
  have hp : p.order ≤ 2*j := by
    have h := MaskJetExpansion.seed_inverse_single_order m j k a (.inl (.inl ()))
    simpa only [p,k,descriptorInverseSeed,Sum.elim_inl,MaskJetIndex.zero,Nat.zero_add] using h
  have hbudget := hnormalize (DescriptorInverseLabel F ⊕ DescriptorInverseLabel G)
    k a p L f.angular f.angular_smooth D hD (by omega) f.angular_derivative
  rcases hbudget with ⟨hsmooth,hderivative,hcontrol⟩
  refine ⟨{
    jet := f.inverseLeftJets g j a
    order_le := f.inverseLeftJets_order g j a
    angular := normalizedAngular A (fun z =>
      (((MaskJetExpansion.seed k).inverse m j).term a).coefficient z *
        p.scaledValue D⁻¹ f.angular z)
    angular_smooth := hsmooth
    angular_derivative := hderivative
    angular_control := hcontrol
    spatial := f.spatial
    spatial_measurable := f.spatial_measurable
    spatial_bound := f.spatial_bound },rfl,rfl,rfl⟩
theorem exists_inverse_right_symbol (m j R : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (KL KR L : ℕ) (F G : Finset PolicyDescriptor) (D : ℝ)
      (f : DescriptorJetSymbol (m+1) KL L F D)
      (g : DescriptorJetSymbol (m+1) KR L G D),
      1 ≤ D → R+2*j ≤ L →
      ∀ a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index,
      ∃ u : DescriptorJetSymbol (m+1) (KR+2*j) R G D,
        u.jet = f.inverseRightJets g j a ∧ u.spatial = g.spatial ∧
        u.angular = normalizedAngular A
          (((((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
              (.inr (.inl ()))).scaledValue D⁻¹ g.angular) := by
  obtain ⟨A,hA,hnormalize⟩ := angular_jet_symbol (m+1) R
  refine ⟨A,hA,?_⟩
  intro KL KR L F G D f g hD hL a
  let k := descriptorInverseSeed f g
  let p := (((MaskJetExpansion.seed k).inverse m j).term a).jet (.inr (.inl ()))
  have hp : p.order ≤ 2*j := by
    have h := MaskJetExpansion.seed_inverse_single_order m j k a (.inr (.inl ()))
    simpa only [p,k,descriptorInverseSeed,Sum.elim_inl,Sum.elim_inr,MaskJetIndex.zero,
      Nat.zero_add] using h
  have hbudget := hnormalize L p g.angular g.angular_smooth D hD (by omega)
    g.angular_derivative
  rcases hbudget with ⟨hsmooth,hderivative,hcontrol⟩
  refine ⟨{
    jet := f.inverseRightJets g j a
    order_le := f.inverseRightJets_order g j a
    angular := normalizedAngular A (p.scaledValue D⁻¹ g.angular)
    angular_smooth := hsmooth
    angular_derivative := hderivative
    angular_control := hcontrol
    spatial := g.spatial
    spatial_measurable := g.spatial_measurable
    spatial_bound := g.spatial_bound },rfl,rfl,rfl⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped ContDiff
private theorem localInverseAmplitude_single_jet (m j : ℕ)
    (f : Space (m+3) → ℂ) (hf : ContDiff ℝ ∞ f) (e : Space (m+3)) :
    let T := (MaskJetExpansion.product :
      MaskJetExpansion Unit (m+3) (Space (m+3))).inverse m j
    localInverseAmplitude m f j e =
      ∑ a : T.index, (T.term a).coefficient e *
        ((T.term a).jet ()).value f ((T.term a).point e) := by
  intro T
  let B : Unit → Unit → Space (m+3) → ℂ := fun _ _ => f
  have hv := MaskJetExpansion.inverse_value m j MaskJetExpansion.product B
    (fun _ _ => hf) () e
  have hp : (MaskJetExpansion.product : MaskJetExpansion Unit (m+3) (Space (m+3))).value
      B () = f := by
    funext z
    simp only [MaskJetExpansion.product_value,Fintype.prod_unique]
    rfl
  rw [hp] at hv
  simpa only [MaskJetExpansion.value,MaskJetTerm.value,Fintype.prod_unique] using hv.symm
theorem localInverseAmplitude_const_mul (m j : ℕ) (c : ℂ)
    (f : Space (m+3) → ℂ) (hf : ContDiff ℝ ∞ f) (e : Space (m+3)) :
    localInverseAmplitude m (fun z => c*f z) j e = c*localInverseAmplitude m f j e := by
  rw [localInverseAmplitude_single_jet m j _ (contDiff_const.mul hf) e,
    localInverseAmplitude_single_jet m j f hf e,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [MaskJetIndex.value_const_mul _ c f hf]
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
variable {m K L : ℕ} {F : Finset PolicyDescriptor} {D : ℝ}
 theorem seedRadius_pos (f : DescriptorJetSymbol (m+1) K L F D) (hD : 0 < D)
    (N : ℕ) (σ : ℝ) (a : DescriptorInverseLabel F) : 0 < f.seedRadius N σ a := by
  cases a with
  | inl a => exact inv_pos.mpr hD
  | inr b => exact descriptorMaskRadius_pos N σ b
 theorem seedProduct (f : DescriptorJetSymbol (m+1) K L F D)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (x z : Space (m+3)) :
    (∏ a : DescriptorInverseLabel F, (f.seedJet a).scaledValue (f.seedRadius N σ a)
      (f.seedMask Q ρ profile N σ J i S a x) z) =
      (∏ b ∈ F, normalizedAmbientDescriptorJet Q ρ profile N σ J i b (S b)
        (f.jet b).order (f.jet b).vectors x z : ℝ)*f.angular z := by
  have hzero : (f.seedJet (.inl ())).scaledValue (f.seedRadius N σ (.inl ()))
      (f.seedMask Q ρ profile N σ J i S (.inl ()) x) z = f.angular z := by
    change (MaskJetIndex.zero (m+3)).scaledValue D⁻¹ f.angular z = _
    rw [MaskJetIndex.scaledValue,MaskJetIndex.zero_value]
    change (1 : ℝ) • f.angular z = _
    exact one_smul ℝ _
  have hmask (b : {b // b ∈ F}) :
      (f.seedJet (.inr b)).scaledValue (f.seedRadius N σ (.inr b))
        (f.seedMask Q ρ profile N σ J i S (.inr b) x) z =
      (normalizedAmbientDescriptorJet Q ρ profile N σ J i b (S b)
        (f.jet b).order (f.jet b).vectors x z : ℂ) := by
    change (f.jet b).scaledValue (descriptorMaskRadius N σ b)
      (fun z => (descriptorAmbientMask Q ρ profile N σ J i b (S b) x z : ℂ)) z = _
    rw [MaskJetIndex.scaledValue_ofReal _ _ _
      (descriptorAmbientMask_contDiff Q ρ profile N σ J i b (S b) x)]
    rfl
  rw [Fintype.prod_sum_type]
  simp only [Fintype.prod_unique]
  rw [hzero]
  simp_rw [hmask]
  rw [Finset.prod_coe_sort F (fun b =>
    (normalizedAmbientDescriptorJet Q ρ profile N σ J i b (S b)
      (f.jet b).order (f.jet b).vectors x z : ℂ)),← Complex.ofReal_prod]
  ring
 theorem ambient_eq_seedProduct (f : DescriptorJetSymbol (m+1) K L F D)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (A : ℝ) (x z : Space (m+3)) :
    f.ambient Q ρ profile N σ J i S A x z = f.spatial x*(A⁻¹ : ℝ)*
      (∏ a : DescriptorInverseLabel F, (f.seedJet a).scaledValue (f.seedRadius N σ a)
        (f.seedMask Q ρ profile N σ J i S a x) z) := by
  rw [f.seedProduct]
  rfl
end DescriptorJetSymbol
theorem descriptorInverseSeparation_left {m KL KR L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (j : ℕ) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index)
    (x : Space (m+3)) (w : Sphere (m+3)) :
    (descriptorInverseSeparation f g j Q ρ profile N σ J i S).left a x w =
      (((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).coefficient w *
        (((((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
          (.inl (.inl ()))).scaledValue D⁻¹ f.angular w) *
        descriptorJetProduct Q ρ profile N σ J i F id S
          (fun b => (f.inverseLeftJets g j a b).order)
          (fun b _ => (f.inverseLeftJets g j a b).vectors) x w := by
  let T := (MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j
  have hmask (b : {b // b ∈ F}) :
      ((T.term a).jet (.inl (.inr b))).scaledValue
        (f.seedRadius N σ (.inr b))
        (f.seedMask Q ρ profile N σ J i S (.inr b) x) w =
      normalizedDescriptorJet Q ρ profile N σ J i b (S b)
        (f.inverseLeftJets g j a b).order (f.inverseLeftJets g j a b).vectors x w := by
    change ((T.term a).jet (.inl (.inr b))).scaledValue (descriptorMaskRadius N σ b)
      (fun z => (descriptorAmbientMask Q ρ profile N σ J i b (S b) x z : ℂ)) w = _
    rw [MaskJetIndex.scaledValue_ofReal _ _ _
      (descriptorAmbientMask_contDiff Q ρ profile N σ J i b (S b) x)]
    have hj : f.inverseLeftJets g j a b = (T.term a).jet (.inl (.inr b)) := by
      simp only [DescriptorJetSymbol.inverseLeftJets,dif_pos b.property]
      rfl
    rw [← hj]
    rfl
  change (T.term a).coefficient w *
    (∏ l : DescriptorInverseLabel F, ((T.term a).jet (.inl l)).scaledValue
      (f.seedRadius N σ l) (f.seedMask Q ρ profile N σ J i S l x) w) = _
  rw [Fintype.prod_sum_type]
  simp only [Fintype.prod_unique]
  change (T.term a).coefficient w *
      (((T.term a).jet (.inl (.inl ()))).scaledValue D⁻¹ f.angular w *
        ∏ b : {b // b ∈ F}, ((T.term a).jet (.inl (.inr b))).scaledValue
          (f.seedRadius N σ (.inr b)) (f.seedMask Q ρ profile N σ J i S (.inr b) x) w) = _
  simp_rw [hmask]
  rw [Finset.prod_coe_sort F (fun b =>
    normalizedDescriptorJet Q ρ profile N σ J i b (S b)
      (f.inverseLeftJets g j a b).order (f.inverseLeftJets g j a b).vectors x w)]
  change _ = (T.term a).coefficient w *
    (((T.term a).jet (.inl (.inl ()))).scaledValue D⁻¹ f.angular w) * _
  exact (mul_assoc _ _ _).symm
theorem descriptorInverseSeparation_right {m KL KR L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (j : ℕ) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index)
    (x : Space (m+3)) (w : Sphere (m+3)) :
    (descriptorInverseSeparation f g j Q ρ profile N σ J i S).right a x w =
      (((((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
          (.inr (.inl ()))).scaledValue D⁻¹ g.angular w) *
        descriptorJetProduct Q ρ profile N σ J i G id S
          (fun b => (f.inverseRightJets g j a b).order)
          (fun b _ => (f.inverseRightJets g j a b).vectors) x w := by
  let T := (MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j
  have hmask (b : {b // b ∈ G}) :
      ((T.term a).jet (.inr (.inr b))).scaledValue
        (g.seedRadius N σ (.inr b))
        (g.seedMask Q ρ profile N σ J i S (.inr b) x) w =
      normalizedDescriptorJet Q ρ profile N σ J i b (S b)
        (f.inverseRightJets g j a b).order (f.inverseRightJets g j a b).vectors x w := by
    change ((T.term a).jet (.inr (.inr b))).scaledValue (descriptorMaskRadius N σ b)
      (fun z => (descriptorAmbientMask Q ρ profile N σ J i b (S b) x z : ℂ)) w = _
    rw [MaskJetIndex.scaledValue_ofReal _ _ _
      (descriptorAmbientMask_contDiff Q ρ profile N σ J i b (S b) x)]
    have hj : f.inverseRightJets g j a b = (T.term a).jet (.inr (.inr b)) := by
      simp only [DescriptorJetSymbol.inverseRightJets,dif_pos b.property]
      rfl
    rw [← hj]
    rfl
  change (∏ l : DescriptorInverseLabel G, ((T.term a).jet (.inr l)).scaledValue
    (g.seedRadius N σ l) (g.seedMask Q ρ profile N σ J i S l x) w) = _
  rw [Fintype.prod_sum_type]
  simp only [Fintype.prod_unique]
  change ((T.term a).jet (.inr (.inl ()))).scaledValue D⁻¹ g.angular w *
      (∏ b : {b // b ∈ G}, ((T.term a).jet (.inr (.inr b))).scaledValue
          (g.seedRadius N σ (.inr b)) (g.seedMask Q ρ profile N σ J i S (.inr b) x) w) = _
  simp_rw [hmask]
  rw [Finset.prod_coe_sort G (fun b =>
    normalizedDescriptorJet Q ρ profile N σ J i b (S b)
      (f.inverseRightJets g j a b).order (f.inverseRightJets g j a b).vectors x w)]
  rfl
namespace DescriptorJetSymbol
theorem value_normalized_angular_restore {n K L : ℕ} {F : Finset PolicyDescriptor}
    {D : ℝ} (u : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (q : Space (n+2) → ℂ)
    (hq : u.angular = normalizedAngular B q) (x : Space (n+2)) (w : Sphere (n+2)) :
    ((A*B : ℝ) : ℂ)*u.value Q ρ profile N σ J i S A x w =
      u.spatial x*q w*descriptorJetProduct Q ρ profile N σ J i F id S
        (fun b => (u.jet b).order) (fun b _ => (u.jet b).vectors) x w := by
  let P := descriptorJetProduct Q ρ profile N σ J i F id S
    (fun b => (u.jet b).order) (fun b _ => (u.jet b).vectors) x w
  have ha : (A : ℂ)*((A⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,mul_inv_cancel₀ hA.ne',Complex.ofReal_one]
  have hb : (B : ℂ)*((B⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,mul_inv_cancel₀ hB.ne',Complex.ofReal_one]
  change ((A*B : ℝ) : ℂ)*(P*(u.spatial x*((A⁻¹ : ℝ) : ℂ)*u.angular w)) =
    u.spatial x*q w*P
  rw [hq]
  simp only [normalizedAngular,Complex.real_smul,Complex.ofReal_mul]
  calc
    _ = ((A : ℂ)*((A⁻¹ : ℝ) : ℂ))*((B : ℂ)*((B⁻¹ : ℝ) : ℂ))*
        (u.spatial x*q w*P) := by ring
    _ = _ := by rw [ha,hb,one_mul,one_mul]
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
theorem descriptorInverseRadius_pos
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (hD : 0 < D) (N : ℕ) (σ : ℝ)
    (a : DescriptorInverseLabel F ⊕ DescriptorInverseLabel G) :
    0 < descriptorInverseRadius f g N σ a := by
  cases a with
  | inl a => exact f.seedRadius_pos hD N σ a
  | inr a => exact g.seedRadius_pos hD N σ a
theorem descriptorInverseWeight_le
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (hD : 0 < D) (j N : ℕ) (σ : ℝ) {E : ℝ} (hE : 1 ≤ E) (hDE : D ≤ E)
    (hF : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hG : ∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index) :
    descriptorInverseWeight f g j N σ a ≤ E^(2*j) := by
  apply MaskJetExpansion.seededRadiusWeight_le m j (descriptorInverseSeed f g)
    (descriptorInverseRadius f g N σ) (descriptorInverseRadius_pos f g hD N σ) hE
  intro l
  rcases l with l | l <;> rcases l with l | b
  · simpa only [descriptorInverseRadius,Sum.elim_inl,DescriptorJetSymbol.seedRadius,inv_inv]
      using hDE
  · exact hF b b.property
  · simpa only [descriptorInverseRadius,Sum.elim_inr,DescriptorJetSymbol.seedRadius,
      Sum.elim_inl,inv_inv] using hDE
  · exact hG b b.property
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
open PlanarFalconer (PolicyDescriptor)
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
theorem card_descriptorInverseIndex
    (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (j : ℕ) :
    Fintype.card (DescriptorInverseIndex f g j) =
      MaskJetExpansion.inverseMultiplicity (m+2) j *
        (1+(2+F.card+G.card)*(m+3))^(2*j) := by
  rw [MaskJetExpansion.card_inverse_seed]
  simp only [DescriptorInverseLabel,Fintype.card_sum,Fintype.card_unique,
    Fintype.card_coe]
  congr 2
  ring
theorem descriptorInverseWeight_nonneg
    (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (hD : 0 < D)
    (j N : ℕ) (σ : ℝ) (a : DescriptorInverseIndex f g j) :
    0 ≤ descriptorInverseWeight f g j N σ a :=
  MaskJetExpansion.seededRadiusWeight_nonneg m j (descriptorInverseSeed f g)
    (descriptorInverseRadius f g N σ) (descriptorInverseRadius_pos f g hD N σ) a
theorem exists_descriptorInverseSymbols (m j R : ℕ) :
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
      ∀ (KL KR L : ℕ) (F G : Finset PolicyDescriptor) (D : ℝ)
        (f : DescriptorJetSymbol (m+1) KL L F D)
        (g : DescriptorJetSymbol (m+1) KR L G D),
        1 ≤ D → R+2*j ≤ L → Nonempty (DescriptorInverseSymbols f g j R A B) := by
  obtain ⟨A,hA,hleft⟩ := exists_inverse_left_symbol m j R
  obtain ⟨B,hB,hright⟩ := exists_inverse_right_symbol m j R
  refine ⟨A,B,hA,hB,?_⟩
  intro KL KR L F G D f g hD hL
  classical
  choose u hujet huspatial huangular using hleft KL KR L F G D f g hD hL
  choose v hvjet hvspatial hvangular using hright KL KR L F G D f g hD hL
  exact ⟨⟨u,v,hujet,hvjet,huspatial,hvspatial,huangular,hvangular⟩⟩
namespace DescriptorInverseSymbols
variable {f : DescriptorJetSymbol (m+1) KL L F D}
  {g : DescriptorJetSymbol (m+1) KR L G D} {j R : ℕ} {A B : ℝ}
theorem left_restore (T : DescriptorInverseSymbols f g j R A B)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    {U : ℝ} (hU : 0 < U) (hA : 0 < A)
    (a : DescriptorInverseIndex f g j) (x : Space (m+3)) (e : Sphere (m+3)) :
    ((U*A : ℝ) : ℂ)*(T.left a).value Q ρ profile N σ J i S U x e =
      f.spatial x*(descriptorInverseSeparation f g j Q ρ profile N σ J i S).left a x e := by
  have h := (T.left a).value_normalized_angular_restore Q ρ profile N σ J i S
    hU hA _ (T.left_angular a) x e
  rw [T.left_spatial a,T.left_jet a] at h
  rw [descriptorInverseSeparation_left]
  exact h.trans (by ring)
theorem right_restore (T : DescriptorInverseSymbols f g j R A B)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    {V : ℝ} (hV : 0 < V) (hB : 0 < B)
    (a : DescriptorInverseIndex f g j) (y : Space (m+3)) (e : Sphere (m+3)) :
    ((V*B : ℝ) : ℂ)*(T.right a).value Q ρ profile N σ J i S V y e =
      g.spatial y*(descriptorInverseSeparation f g j Q ρ profile N σ J i S).right a y e := by
  have h := (T.right a).value_normalized_angular_restore Q ρ profile N σ J i S
    hV hB _ (T.right_angular a) y e
  rw [T.right_spatial a,T.right_jet a] at h
  rw [descriptorInverseSeparation_right]
  exact h.trans (by ring)
end DescriptorInverseSymbols
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
private theorem bounded_sphere_phase_integrable_m1704 {d : ℕ}
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) (z : Space d × Space d) :
    Integrable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) (sphereMeasure d) := by
  have hm : Measurable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) := by
    apply Measurable.mul
    · fun_prop
    · exact (hb.comp (measurable_const.prodMk measurable_id)).mul
        (hc.comp (measurable_const.prodMk measurable_id))
  apply Integrable.of_bound hm.aestronglyMeasurable (B*C)
  filter_upwards with w
  have he : ‖Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [norm_mul,he,one_mul,norm_mul]
  exact mul_le_mul (hbB z.1 w) (hcC z.2 w) (norm_nonneg _) hB
namespace DescriptorInverseSymbols
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) KL L F D}
  {g : DescriptorJetSymbol (m+1) KR L G D} {j R : ℕ} {A B : ℝ}
theorem coefficient_abs_le (T : DescriptorInverseSymbols f g j R A B)
    (hD : 0 < D) (N : ℕ) (σ Af Ag U V : ℝ) {E : ℝ}
    (hE : 1 ≤ E) (hDE : D ≤ E)
    (hF : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hG : ∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (a : DescriptorInverseIndex f g j) :
    |T.coefficient N σ Af Ag U V a| ≤
      E^(2*j) * |U*A| * |V*B| * |Af⁻¹| * |Ag⁻¹| := by
  calc
    _ = descriptorInverseWeight f g j N σ a * |U*A| * |V*B| * |Af⁻¹| * |Ag⁻¹| := by
      simp only [coefficient,abs_mul,
        abs_of_nonneg (descriptorInverseWeight_nonneg f g hD j N σ a)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (descriptorInverseWeight_le f g hD j N σ hE hDE hF hG a) (abs_nonneg (U*A)))
          (abs_nonneg (V*B))) (abs_nonneg (Af⁻¹))) (abs_nonneg (Ag⁻¹))
end DescriptorInverseSymbols
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
private theorem bounded_sphere_phase_integrable_m1705 {d : ℕ}
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) (z : Space d × Space d) :
    Integrable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) (sphereMeasure d) := by
  have hm : Measurable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) := by
    apply Measurable.mul
    · fun_prop
    · exact (hb.comp (measurable_const.prodMk measurable_id)).mul
        (hc.comp (measurable_const.prodMk measurable_id))
  apply Integrable.of_bound hm.aestronglyMeasurable (B*C)
  filter_upwards with w
  have he : ‖Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [norm_mul,he,one_mul,norm_mul]
  exact mul_le_mul (hbB z.1 w) (hcC z.2 w) (norm_nonneg _) hB
namespace RotatedRootSymbols
variable {m j L : ℕ} {F : Finset PolicyDescriptor}
  {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} {A : ℝ}
theorem integration (H : RotatedRootSymbols m j L F T A) (hA : 0 < A)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U : ℝ} (hU : 0 < U)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W)
    (M P r : ℝ) :
    (M⁻¹*P⁻¹) • ∫ z : Space (m+3) × Space (m+3),
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        ∫ w : Sphere (m+3),
          Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            rotatedInverseAmplitude m T
              (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2) j w
          ∂sphereMeasure (m+3) ∂μ.prod ν =
      ∑ a : RootInverseIndex m j F, ((rootInverseWeight m j F N σ a*(U*A)*U : ℝ) : ℂ) *
        spatialSharedAmplitude (spatialFourierCoeff δ W hδ hW j)
          (spatialEndpointFamily μ M s ((H.left a).value Q ρ profile N σ J i S U))
          (spatialEndpointFamily ν P s
            (fun x w => star ((H.right a).value Q ρ profile N σ J i S U x w))) r := by
  let b := fun a : RootInverseIndex m j F => (H.left a).value Q ρ profile N σ J i S U
  let c := fun a : RootInverseIndex m j F => (H.right a).value Q ρ profile N σ J i S U
  let α := fun a : RootInverseIndex m j F => ((rootInverseWeight m j F N σ a*(U*A)*U : ℝ) : ℂ)
  let Z := fun (a : RootInverseIndex m j F) (z : Space (m+3) × Space (m+3)) =>
    (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w) ∂sphereMeasure (m+3)
  let C₁ := (descriptorJetBound (m+3) (2*j))^(2*j)*U⁻¹
  let C₂ := (descriptorJetBound (m+3) (2*j))^(2*j)*U⁻¹
  have hC₁ : 0 ≤ C₁ := mul_nonneg
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _) (inv_nonneg.mpr hU.le)
  have hb (a : RootInverseIndex m j F) : Measurable (Function.uncurry (b a)) :=
    (H.left a).value_measurable Q ρ profile N σ J i S U
  have hc (a : RootInverseIndex m j F) : Measurable (Function.uncurry (c a)) :=
    (H.right a).value_measurable Q ρ profile N σ J i S U
  have hbB (a : RootInverseIndex m j F) (x) (w) : ‖b a x w‖ ≤ C₁ :=
    (H.left a).value_norm_le Q ρ profile N σ J i S hF hU x w
  have hcC (a : RootInverseIndex m j F) (x) (w) : ‖c a x w‖ ≤ C₂ :=
    (H.right a).value_norm_le Q ρ profile N σ J i S hF hU x w
  have hi (a : RootInverseIndex m j F) : Integrable (Z a) (μ.prod ν) := by
    simpa only [Z,star_star] using spatial_inverse_sphere_term_integrable δ hδ j s μ ν
      (hsep.mono fun _ hz => hz.1) (b a) (fun x w => star (c a x w))
      (hb a) (continuous_star.measurable.comp (hc a)) hC₁ (hbB a)
      (fun x w => (norm_star _).le.trans (hcC a x w)) r
  have hsphere (a : RootInverseIndex m j F) (z : Space (m+3) × Space (m+3)) :
      Integrable (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w)) (sphereMeasure (m+3)) :=
    bounded_sphere_phase_integrable_m1705 (b a) (c a) (hb a) (hc a) hC₁ (hbB a) (hcC a) r z
  have he (z : Space (m+3) × Space (m+3)) :
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        (∫ w : Sphere (m+3),
          Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            rotatedInverseAmplitude m T
              (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2) j w
          ∂sphereMeasure (m+3)) = ∑ a : RootInverseIndex m j F, α a*Z a z := by
    have hf : (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          rotatedInverseAmplitude m T
            (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2) j w) =
        fun w : Sphere (m+3) => ∑ a : RootInverseIndex m j F, α a*
          (Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            (b a z.1 w*c a z.2 w)) := by
      funext w
      rw [H.expansion hA Q ρ profile N σ J i S hU]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change _*(α a*(b a z.1 w*c a z.2 w)) = _
      ring
    rw [hf,integral_finsetSum Finset.univ (fun a _ => (hsphere a z).const_mul (α a))]
    simp only [integral_const_mul,Finset.mul_sum,Z]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun a _ => (hi a).const_mul (α a)),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul]
  have hsep' := spatial_inverse_sphere_separation δ W hδ hW j hs μ ν hsep M P
    (b a) (fun x w => star (c a x w)) (hb a) (continuous_star.measurable.comp (hc a))
    hC₁ (hbB a) (fun x w => (norm_star _).le.trans (hcC a x w)) r
  simp only [star_star] at hsep'
  calc
    _ = α a*((M⁻¹*P⁻¹) • ∫ z, Z a z ∂μ.prod ν) := by
      simp only [Complex.real_smul]; ring
    _ = _ := by rw [hsep']; rfl
theorem original_term_integrable (H : RotatedRootSymbols m j L F T A) (hA : 0 < A)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U : ℝ} (hU : 0 < U)
    (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) (r : ℝ) :
    Integrable (rotatedScaledInverseTerm m j T s r
      (descriptorPairAmplitude Q ρ profile N σ J i F S)) (μ.prod ν) := by
  let b := fun a : RootInverseIndex m j F => (H.left a).value Q ρ profile N σ J i S U
  let c := fun a : RootInverseIndex m j F => (H.right a).value Q ρ profile N σ J i S U
  let α := fun a : RootInverseIndex m j F => ((rootInverseWeight m j F N σ a*(U*A)*U : ℝ) : ℂ)
  let Z := fun (a : RootInverseIndex m j F) (z : Space (m+3) × Space (m+3)) =>
    (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w) ∂sphereMeasure (m+3)
  let C₀ := (descriptorJetBound (m+3) (2*j))^(2*j)*U⁻¹
  have hC₀ : 0 ≤ C₀ := mul_nonneg
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _) (inv_nonneg.mpr hU.le)
  have hb (a : RootInverseIndex m j F) : Measurable (Function.uncurry (b a)) :=
    (H.left a).value_measurable Q ρ profile N σ J i S U
  have hc (a : RootInverseIndex m j F) : Measurable (Function.uncurry (c a)) :=
    (H.right a).value_measurable Q ρ profile N σ J i S U
  have hbB (a : RootInverseIndex m j F) (x) (w) : ‖b a x w‖ ≤ C₀ :=
    (H.left a).value_norm_le Q ρ profile N σ J i S hF hU x w
  have hcC (a : RootInverseIndex m j F) (x) (w) : ‖c a x w‖ ≤ C₀ :=
    (H.right a).value_norm_le Q ρ profile N σ J i S hF hU x w
  have hi (a : RootInverseIndex m j F) : Integrable (Z a) (μ.prod ν) := by
    simpa only [Z,star_star] using spatial_inverse_sphere_term_integrable δ hδ j s μ ν
      hsep (b a) (fun x w => star (c a x w))
      (hb a) (continuous_star.measurable.comp (hc a)) hC₀ (hbB a)
      (fun x w => (norm_star _).le.trans (hcC a x w)) r
  have hsphere (a : RootInverseIndex m j F) (z : Space (m+3) × Space (m+3)) :
      Integrable (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w)) (sphereMeasure (m+3)) :=
    bounded_sphere_phase_integrable_m1705 (b a) (c a) (hb a) (hc a) hC₀ (hbB a) (hcC a) r z
  have he : rotatedScaledInverseTerm m j T s r
      (descriptorPairAmplitude Q ρ profile N σ J i F S) =
      fun z => ∑ a : RootInverseIndex m j F, α a*Z a z := by
    funext z
    unfold rotatedScaledInverseTerm
    have hf : (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          rotatedInverseAmplitude m T
            (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2) j w) =
        fun w : Sphere (m+3) => ∑ a : RootInverseIndex m j F, α a*
          (Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            (b a z.1 w*c a z.2 w)) := by
      funext w
      rw [H.expansion hA Q ρ profile N σ J i S hU]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change _*(α a*(b a z.1 w*c a z.2 w)) = _
      ring
    rw [hf,integral_finsetSum Finset.univ (fun a _ => (hsphere a z).const_mul (α a))]
    simp only [integral_const_mul,Finset.mul_sum,Z]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he]
  exact integrable_finsetSum _ (fun a _ => (hi a).const_mul (α a))
end RotatedRootSymbols
theorem rotated_inverse_jet_integrable {m L : ℕ} {F : Finset PolicyDescriptor}
    {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} (k : ℕ)
    (A : Fin (k+1) → ℝ)
    (H : (j : Fin (k+1)) → RotatedRootSymbols m j.val L F T (A j))
    (hA : ∀ j, 0 < A j)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U : ℝ} (hU : 0 < U)
    (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) (r : ℝ) :
    Integrable (fun z : Space (m+3) × Space (m+3) =>
      rotatedScaledWeightedInverseSum m k T s r (z.1-z.2)
        (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2)) (μ.prod ν) := by
  let V := descriptorPairAmplitude Q ρ profile N σ J i F S
  have hi (j : Fin (k+1)) : Integrable (rotatedScaledInverseTerm m j.val T s r V) (μ.prod ν) :=
    (H j).original_term_integrable (hA j) Q ρ profile N σ J i S hF hU δ hδ s μ ν hsep r
  have hs : Integrable (fun z => ∑ j ∈ Finset.range (k+1),
      (((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^j)⁻¹ : ℝ) : ℂ)*
        rotatedScaledInverseTerm m j T s r V z) (μ.prod ν) := by
    apply integrable_finsetSum
    intro j hj
    exact (hi ⟨j,Finset.mem_range.mp hj⟩).const_mul _
  apply hs.congr
  filter_upwards with z
  exact (rotatedScaledWeightedInverseSum_eq_terms m k T s r V z).symm
theorem rotated_inverse_jet_integration {m L : ℕ} {F : Finset PolicyDescriptor}
    {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} (k : ℕ)
    (A : Fin (k+1) → ℝ)
    (H : (j : Fin (k+1)) → RotatedRootSymbols m j.val L F T (A j))
    (hA : ∀ j, 0 < A j)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U : ℝ} (hU : 0 < U)
    (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) (M P r : ℝ) :
    (M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
      rotatedScaledWeightedInverseSum m k T s r (z.1-z.2)
        (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2) ∂μ.prod ν) =
      ∑ j : Fin (k+1), (((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^j.val)⁻¹ : ℝ) : ℂ)*
        ((M⁻¹*P⁻¹) • ∫ z : Space (m+3) × Space (m+3),
          rotatedScaledInverseTerm m j.val T s r
            (descriptorPairAmplitude Q ρ profile N σ J i F S) z ∂μ.prod ν) := by
  let V := descriptorPairAmplitude Q ρ profile N σ J i F S
  have hi (j : Fin (k+1)) : Integrable (rotatedScaledInverseTerm m j.val T s r V) (μ.prod ν) :=
    (H j).original_term_integrable (hA j) Q ρ profile N σ J i S hF hU δ hδ s μ ν hsep r
  change (M⁻¹*P⁻¹) • (∫ z, rotatedScaledWeightedInverseSum m k T s r (z.1-z.2) (V z.1 z.2) ∂μ.prod ν) = _
  simp_rw [rotatedScaledWeightedInverseSum_eq_terms,← Fin.sum_univ_eq_sum_range]
  rw [integral_finsetSum Finset.univ (fun j _ => (hi j).const_mul _),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,← mul_smul_comm]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorInverseSymbols
variable {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) K L F D}
  {g : DescriptorJetSymbol (m+1) K L G D} {j R : ℕ} {A B : ℝ}
theorem normalized_coefficient_le (T : DescriptorInverseSymbols f g j R A B)
    (hD : 0 < D) (N : ℕ) (σ Af Ag U : ℝ) {E Λ V h : ℝ}
    (hE : 1 ≤ E) (hDE : D ≤ E)
    (hF : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hG : ∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hΛ : 0 < Λ) (hV : 0 < V) (hh : 0 ≤ h)
    (hEΛ : E^2 ≤ Λ) (hΛV : Λ ≤ 4*V) (a : DescriptorInverseIndex f g j) :
    ‖((Λ^h*(Λ^j)⁻¹/(V^h) : ℝ) : ℂ)*
      (T.coefficient N σ Af Ag U U a : ℂ)‖ ≤
      (|U*A| *|U*B| *|Af⁻¹| *|Ag⁻¹|)*4^h := by
  have hγ : 0 ≤ Λ^h*(Λ^j)⁻¹/(V^h) := by positivity
  have hc := T.coefficient_abs_le hD N σ Af Ag U U hE hDE hF hG a
  have hr := normalized_stationary_coefficient_le
    (p := 2*j) (q := 0) (j := j) (by omega) hΛ hE hV hh hEΛ hΛV
  simp only [add_zero] at hr
  have hr' : Λ^h*(Λ^j)⁻¹*E^(2*j)/(V^h) ≤ (4:ℝ)^h :=
    (le_abs_self _).trans hr
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hγ]
  calc
    _ ≤ (Λ^h*(Λ^j)⁻¹/(V^h))*(E^(2*j)*|U*A| *|U*B| *|Af⁻¹| *|Ag⁻¹|) :=
      mul_le_mul_of_nonneg_left hc hγ
    _ = (|U*A| *|U*B| *|Af⁻¹| *|Ag⁻¹|)*(Λ^h*(Λ^j)⁻¹*E^(2*j)/(V^h)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr' (by positivity)
end DescriptorInverseSymbols
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
private theorem norm_sum_sq_le_card {ι : Type} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖^2 ≤ (S.card:ℝ)*∑ i ∈ S, ‖f i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2).trans
  simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one]
    using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖f i‖)
theorem finite_shell_sum_sq_integrable {α ι : Type} [MeasurableSpace α]
    (μ : Measure α) (S : Finset ι) (c F : ι → α → ℂ) (C : ι → ℝ)
    (hc : ∀ i ∈ S, Measurable (c i)) (hF : ∀ i ∈ S, Measurable (F i))
    (hFi : ∀ i ∈ S, Integrable (fun r => ‖F i r‖^2) μ)
    (hC : ∀ i ∈ S, 0 ≤ C i)
    (hbound : ∀ᵐ r ∂μ, ∀ i ∈ S, ‖c i r‖ ≤ C i) :
    Integrable (fun r => ‖∑ i ∈ S, c i r*F i r‖^2) μ := by
  have hr : Integrable (fun r => (S.card:ℝ)*∑ i ∈ S, (C i)^2*‖F i r‖^2) μ :=
    (integrable_finsetSum S (fun i hi => (hFi i hi).const_mul ((C i)^2))).const_mul _
  have hm : Measurable (fun r => ‖∑ i ∈ S, c i r*F i r‖^2) :=
    (Finset.measurable_sum S (fun i hi => (hc i hi).mul (hF i hi))).norm.pow_const 2
  apply hr.mono' hm.aestronglyMeasurable
  filter_upwards [hbound] with r h
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply (norm_sum_sq_le_card S (fun i => c i r*F i r)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (norm_nonneg _) (hC i hi)).mpr (h i hi)) (sq_nonneg _)
theorem finite_shell_sum_le {ι : Type} (S : Finset ι) (v : ℝ) (Ψ : ℝ → ℝ)
    (c F : ι → ℝ → ℂ) (C E : ι → ℝ)
    (hc : ∀ i ∈ S, Measurable (c i)) (hF : ∀ i ∈ S, Measurable (F i))
    (hFi : ∀ i ∈ S, Integrable (fun r => ‖F i r‖^2)
      (PlanarFalconer.sourceAngularShellMeasure v Ψ))
    (hC : ∀ i ∈ S, 0 ≤ C i)
    (hbound : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ∀ i ∈ S, ‖c i r‖ ≤ C i)
    {P : ℝ} (hP : 0 ≤ P)
    (hE : ∀ i ∈ S, P*(∫ r, ‖F i r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤ E i) :
    P*(∫ r, ‖∑ i ∈ S, c i r*F i r‖^2
      ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      (S.card:ℝ)*∑ i ∈ S, (C i)^2*E i := by
  let μ := PlanarFalconer.sourceAngularShellMeasure v Ψ
  have hr : Integrable (fun r => (S.card:ℝ)*∑ i ∈ S, (C i)^2*‖F i r‖^2) μ :=
    (integrable_finsetSum S (fun i hi => (hFi i hi).const_mul ((C i)^2))).const_mul _
  have hm : Measurable (fun r => ‖∑ i ∈ S, c i r*F i r‖^2) :=
    (Finset.measurable_sum S (fun i hi => (hc i hi).mul (hF i hi))).norm.pow_const 2
  have hb : ∀ᵐ r ∂μ, ‖∑ i ∈ S, c i r*F i r‖^2 ≤
      (S.card:ℝ)*∑ i ∈ S, (C i)^2*‖F i r‖^2 := by
    filter_upwards [hbound] with r hr
    apply (norm_sum_sq_le_card S (fun i => c i r*F i r)).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) (hC i hi)).mpr (hr i hi)) (sq_nonneg _)
  have hi : Integrable (fun r => ‖∑ i ∈ S, c i r*F i r‖^2) μ := by
    apply hr.mono' hm.aestronglyMeasurable
    filter_upwards [hb] with r h
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ P*(∫ r, (S.card:ℝ)*∑ i ∈ S, (C i)^2*‖F i r‖^2 ∂μ) :=
      mul_le_mul_of_nonneg_left (integral_mono_ae hi hr hb) hP
    _ = (S.card:ℝ)*∑ i ∈ S,
        (C i)^2*(P*(∫ r, ‖F i r‖^2 ∂μ)) := by
      rw [integral_const_mul,integral_finsetSum S (fun i hi => (hFi i hi).const_mul _)]
      simp only [integral_const_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hE i hi) (sq_nonneg _)))
      (Nat.cast_nonneg _)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
theorem spatialSharedAmplitude_norm_le
    (c : Space d → ℂ) (hc : Integrable c)
    (U V : Space d × (ℝ × Sphere d) → ℂ)
    {B C : ℝ} (hB : 0 ≤ B)
    (hbU : ∀ z, ‖U z‖ ≤ B) (hbV : ∀ z, ‖V z‖ ≤ C) (r : ℝ) :
    ‖spatialSharedAmplitude c U V r‖ ≤
      ((∫ ξ : Space d, ‖c ξ‖)*(B*C))*(sphereMeasure d).real univ := by
  apply norm_integral_le_of_norm_le_const
  apply Filter.Eventually.of_forall
  intro w
  calc
    _ ≤ ∫ ξ : Space d, ‖c ξ‖*(B*C) := by
      apply norm_integral_le_of_norm_le (hc.norm.mul_const (B*C))
      apply Filter.Eventually.of_forall
      intro ξ
      rw [norm_mul,norm_mul,norm_star]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hbU (ξ,(r,w))) (hbV (ξ,(r,w))) (norm_nonneg _) hB)
        (norm_nonneg _)
    _ = _ := integral_mul_const _ _
theorem spatialSharedAmplitude_sq_integrable
    (c : Space d → ℂ) (hcm : Measurable c) (hc : Integrable c)
    (U V : Space d × (ℝ × Sphere d) → ℂ)
    (hU : Measurable U) (hV : Measurable V)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbU : ∀ z, ‖U z‖ ≤ B) (hbV : ∀ z, ‖V z‖ ≤ C)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun r => ‖spatialSharedAmplitude c U V r‖^2) μ := by
  let K := ((∫ ξ : Space d, ‖c ξ‖)*(B*C))*(sphereMeasure d).real univ
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg hB hC))
    measureReal_nonneg
  apply (integrable_const (K^2)).mono'
    ((spatialSharedAmplitude_measurable c hcm U V hU hV).norm.pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro r
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) hK).mpr
    (spatialSharedAmplitude_norm_le c hc U V hB hbU hbV r)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
theorem finite_spatial_shell_sum_integrable {ι : Type} (S : Finset ι)
    (_a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ι → ℕ)
    (U V : ι → Space d × (ℝ × Sphere d) → ℂ)
    (hU : ∀ i ∈ S, Measurable (U i)) (hV : ∀ i ∈ S, Measurable (V i))
    (B C : ι → ℝ) (hB : ∀ i ∈ S, 0 ≤ B i) (hC : ∀ i ∈ S, 0 ≤ C i)
    (hbU : ∀ i ∈ S, ∀ z, ‖U i z‖ ≤ B i)
    (hbV : ∀ i ∈ S, ∀ z, ‖V i z‖ ≤ C i)
    (c : ι → ℝ → ℂ) (A : ι → ℝ)
    (hc : ∀ i ∈ S, Measurable (c i)) (hA : ∀ i ∈ S, 0 ≤ A i)
    (hbound : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ∀ i ∈ S, ‖c i r‖ ≤ A i) :
    Integrable (fun r => ‖∑ i ∈ S, c i r *
      spatialSharedAmplitude (spatialFourierCoeff δ L hδ hL (j i)) (U i) (V i) r‖^2)
      (PlanarFalconer.sourceAngularShellMeasure v Ψ) := by
  apply finite_shell_sum_sq_integrable (PlanarFalconer.sourceAngularShellMeasure v Ψ) S c
    (fun i => spatialSharedAmplitude (spatialFourierCoeff δ L hδ hL (j i)) (U i) (V i)) A hc
  · intro i hi
    exact spatialSharedAmplitude_measurable _
      (spatialFourierCoeff (d := d) δ L hδ hL (j i)).continuous.measurable
      (U i) (V i) (hU i hi) (hV i hi)
  · intro i hi
    exact spatialSharedAmplitude_sq_integrable _
      (spatialFourierCoeff (d := d) δ L hδ hL (j i)).continuous.measurable
      (spatialFourierCoeff_integrable δ L hδ hL (j i))
      (U i) (V i) (hU i hi) (hV i hi) (hB i hi) (hC i hi)
      (hbU i hi) (hbV i hi) _
  · exact hA
  · exact hbound
theorem finite_spatial_shell_le {ι : Type} (S : Finset ι)
    (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ι → ℕ)
    (U V : ι → Space d × (ℝ × Sphere d) → ℂ)
    (hU : ∀ i ∈ S, Measurable (U i)) (hV : ∀ i ∈ S, Measurable (V i))
    (B C : ι → ℝ) (hB : ∀ i ∈ S, 0 ≤ B i) (hC : ∀ i ∈ S, 0 ≤ C i)
    (hbU : ∀ i ∈ S, ∀ z, ‖U i z‖ ≤ B i)
    (hbV : ∀ i ∈ S, ∀ z, ‖V i z‖ ≤ C i)
    (c : ι → ℝ → ℂ) (A H : ι → ℝ)
    (hc : ∀ i ∈ S, Measurable (c i)) (hA : ∀ i ∈ S, 0 ≤ A i)
    (hbound : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ∀ i ∈ S, ‖c i r‖ ≤ A i)
    (hH : ∀ i ∈ S, ∀ ξ : Space d, independentAngularEnergy a v Ψ
      (fun p => U i (ξ,p)) (fun p => V i (ξ,p)) ≤ H i) :
    (2:ℝ)^((d:ℝ)*(v-a)) *
      (∫ r, ‖∑ i ∈ S, c i r *
        spatialSharedAmplitude (spatialFourierCoeff δ L hδ hL (j i)) (U i) (V i) r‖^2
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      (S.card:ℝ)*∑ i ∈ S, (A i)^2*
        ((spatialFourierCost (d := d) δ L hδ hL (j i))^2*H i) := by
  apply finite_shell_sum_le S v Ψ c
    (fun i => spatialSharedAmplitude (spatialFourierCoeff δ L hδ hL (j i)) (U i) (V i))
    A (fun i => (spatialFourierCost (d := d) δ L hδ hL (j i))^2*H i) hc
  · intro i hi
    exact spatialSharedAmplitude_measurable _
      (spatialFourierCoeff (d := d) δ L hδ hL (j i)).continuous.measurable
      (U i) (V i) (hU i hi) (hV i hi)
  · intro i hi
    exact spatialSharedAmplitude_sq_integrable _
      (spatialFourierCoeff (d := d) δ L hδ hL (j i)).continuous.measurable
      (spatialFourierCoeff_integrable δ L hδ hL (j i))
      (U i) (V i) (hU i hi) (hV i hi) (hB i hi) (hC i hi)
      (hbU i hi) (hbV i hi) _
  · exact hA
  · exact hbound
  · positivity
  · intro i hi
    exact spatial_fourier_shared_shell_le a v Ψ δ L hδ hL (j i)
      (U i) (V i) (hU i hi) (hV i hi) (hB i hi) (hC i hi)
      (hbU i hi) (hbV i hi) (H i) (hH i hi)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {D : ℝ}
theorem spatialFourier_value (f : DescriptorJetSymbol n K L F D)
    (s : ℝ) (ξ : Space (n+2))
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x : Space (n+2)) (w : Sphere (n+2)) :
    (f.spatialFourier s ξ).value Q ρ profile N σ J i S A x w =
      spatialFourierPhase s ξ x*f.value Q ρ profile N σ J i S A x w :=
  f.spatialMultiplier_value _ _ _ Q ρ profile N σ J i S A x w
end DescriptorJetSymbol
theorem spatial_endpoint_energy_le_jetStateEnvelope
    {n K L : ℕ} {D : ℝ} {F G : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (μ ν : Measure (Space (n+2)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {M P : ℝ} (hM : 0 < M) (hP : 0 < P)
    (s a v : ℝ) (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (f : DescriptorJetSymbol n K L F D) (g : DescriptorJetSymbol n K L G D)
    (ξ : Space (n+2)) :
    independentAngularEnergy a v Ψ
      (fun p => spatialEndpointFamily μ M s (f.value Q ρ profile N σ J i S A) (ξ,p))
      (fun p => spatialEndpointFamily ν P s
        (fun x w => star (g.value Q ρ profile N σ J i S A x w)) (ξ,p)) ≤
      jetStateEnvelope n K L D F G Q ρ profile N σ J i S A μ ν M P a v Ψ := by
  have h := jetStateEnergy_le_envelope Q ρ profile N σ J i S hF hG hA μ ν hM hP
    a v Ψ (f.spatialFourier s ξ) (g.conj.spatialFourier s ξ)
  have hf : (f.spatialFourier s ξ).value Q ρ profile N σ J i S A =
      fun x w => spatialFourierPhase s ξ x*f.value Q ρ profile N σ J i S A x w := by
    funext x w
    exact f.spatialFourier_value s ξ Q ρ profile N σ J i S A x w
  have hg : (g.conj.spatialFourier s ξ).value Q ρ profile N σ J i S A =
      fun x w => spatialFourierPhase s ξ x*star (g.value Q ρ profile N σ J i S A x w) := by
    funext x w
    rw [DescriptorJetSymbol.spatialFourier_value,DescriptorJetSymbol.conj_value]
  simpa only [jetStateEnergy,hf,hg,spatialEndpointFamily] using h
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
private theorem bounded_sphere_phase_integrable_m1713 {d : ℕ}
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) (z : Space d × Space d) :
    Integrable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) (sphereMeasure d) := by
  have hm : Measurable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) := by
    apply Measurable.mul
    · fun_prop
    · exact (hb.comp (measurable_const.prodMk measurable_id)).mul
        (hc.comp (measurable_const.prodMk measurable_id))
  apply Integrable.of_bound hm.aestronglyMeasurable (B*C)
  filter_upwards with w
  have he : ‖Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [norm_mul,he,one_mul,norm_mul]
  exact mul_le_mul (hbB z.1 w) (hcC z.2 w) (norm_nonneg _) hB
namespace DescriptorInverseSymbols
variable {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) K L F D}
  {g : DescriptorJetSymbol (m+1) K L G D} {j R : ℕ} {A B : ℝ}
end DescriptorInverseSymbols
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
end DescriptorJetSymbol
theorem jetStateValues_budget_subset {n K K' L L' : ℕ} {D D' : ℝ}
    {F G : Finset PolicyDescriptor} (hK : K ≤ K') (hL : L' ≤ L)
    (hD : 0 ≤ D) (hDD' : D ≤ D')
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (μ ν : Measure (Space (n+2))) (M P a v : ℝ) (Ψ : ℝ → ℝ) :
    jetStateValues n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ ⊆
      jetStateValues n K' L' D' F G Q ρ m N σ J i S A μ ν M P a v Ψ := by
  intro h hh
  rcases hh with rfl | ⟨f,g,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨f.relax hK hL hD hDD',g.relax hK hL hD hDD',rfl⟩
theorem jetStateEnvelope_budget_mono {n K K' L L' : ℕ} {D D' : ℝ}
    {F G : Finset PolicyDescriptor} (hK : K ≤ K') (hL : L' ≤ L)
    (hD : 0 ≤ D) (hDD' : D ≤ D')
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (μ ν : Measure (Space (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    jetStateEnvelope n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ ≤
      jetStateEnvelope n K' L' D' F G Q ρ m N σ J i S A μ ν M P a v Ψ := by
  apply csSup_le (show (jetStateValues n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ).Nonempty
    from ⟨0,Or.inl rfl⟩)
  intro h hh
  exact le_csSup (jetStateValues_bddAbove (K := K') (L := L') (D := D') Q ρ m N σ J i S
    hF hG hA μ ν hM hP a v Ψ)
    (jetStateValues_budget_subset hK hL hD hDD' Q ρ m N σ J i S A μ ν M P a v Ψ hh)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem rotated_inverse_family_shell_integrable {m L : ℕ} {F : Finset PolicyDescriptor}
    {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} (k : ℕ)
    (A : Fin (k+1) → ℝ)
    (H : (j : Fin (k+1)) → RotatedRootSymbols m j.val L F T (A j))
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U E : ℝ} (hU : 0 < U) (hE : 1 ≤ E)
    (hFE : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (s : ℝ) (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hregime : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a)) :
    Integrable (fun r => ‖rotatedInverseNormalizedSum k A H Q ρ profile N σ J i S
      U δ W hδ hW s μ ν M P a v r‖^2)
      (PlanarFalconer.sourceAngularShellMeasure v Ψ) := by
  unfold rotatedInverseNormalizedSum
  let C₀ (z : RootInverseFamilyIndex m k F) :=
    (descriptorJetBound (m+3) (2*z.1.val))^(2*z.1.val)*U⁻¹
  have hC₀ (z : RootInverseFamilyIndex m k F) : 0 ≤ C₀ z :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _)
      (inv_nonneg.mpr hU.le)
  apply finite_spatial_shell_sum_integrable (ι := RootInverseFamilyIndex m k F) Finset.univ a v Ψ δ W hδ hW (fun (z : RootInverseFamilyIndex m k F) => z.1.val)
    (fun (z : RootInverseFamilyIndex m k F) => spatialEndpointFamily μ M s (((H z.1).left z.2).value Q ρ profile N σ J i S U))
    (fun (z : RootInverseFamilyIndex m k F) => spatialEndpointFamily ν P s
      (fun x w => star (((H z.1).right z.2).value Q ρ profile N σ J i S U x w)))
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_measurable μ M s _
      (((H z.1).left z.2).value_measurable Q ρ profile N σ J i S U))
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_measurable ν P s _
      (continuous_star.measurable.comp
        (((H z.1).right z.2).value_measurable Q ρ profile N σ J i S U)))
    (fun (z : RootInverseFamilyIndex m k F) => C₀ z*μ.real univ/M) (fun (z : RootInverseFamilyIndex m k F) => C₀ z*ν.real univ/P)
    (fun (z : RootInverseFamilyIndex m k F) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hM.le)
    (fun (z : RootInverseFamilyIndex m k F) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hP.le)
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_norm_le μ hM s _
      (((H z.1).left z.2).value_norm_le Q ρ profile N σ J i S hF hU))
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_norm_le ν hP s _
      (fun x w => (norm_star _).le.trans
        (((H z.1).right z.2).value_norm_le Q ρ profile N σ J i S hF hU x w)))
    (fun z r =>
      ((((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^z.1.val)⁻¹ /
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2))) : ℝ) : ℂ)*
        ((rootInverseWeight m z.1.val F N σ z.2*(U*A z.1)*U : ℝ) : ℂ))
    (fun z => (|U*A z.1| *|U|)*4^(((m+2:ℕ):ℝ)/2))
  · intro z _
    fun_prop
  · intro z _
    positivity
  · filter_upwards [hregime] with r hr
    intro z _
    have hp : ((2:ℝ)^(v-a))^(((m+2:ℕ):ℝ)/2) =
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) :=
      (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) _ _).symm
    rw [← hp]
    exact rotated_root_normalized_coefficient_le m z.1.val F N σ U (A z.1) hE hFE
      hr.1 (by positivity) (by positivity) hr.2.1 hr.2.2 z.2
theorem rotated_inverse_family_shell_le {m L : ℕ} {F : Finset PolicyDescriptor}
    {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} (k : ℕ)
    (A : Fin (k+1) → ℝ)
    (H : (j : Fin (k+1)) → RotatedRootSymbols m j.val L F T (A j))
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U E : ℝ} (hU : 0 < U) (hE : 1 ≤ E)
    (hFE : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (s : ℝ) (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hregime : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a)) :
    (2:ℝ)^(((m+3:ℕ):ℝ)*(v-a)) *
      (∫ r, ‖rotatedInverseNormalizedSum k A H Q ρ profile N σ J i S
        U δ W hδ hW s μ ν M P a v r‖^2
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      (Fintype.card (RootInverseFamilyIndex m k F) : ℝ)*
        ∑ z : RootInverseFamilyIndex m k F,
          ((|U*A z.1| *|U|)*4^(((m+2:ℕ):ℝ)/2))^2*
            ((spatialFourierCost (d := m+3) δ W hδ hW z.1.val)^2*
              jetStateEnvelope (m+1) (2*k) L 1 F F Q ρ profile N σ J i S U μ ν M P a v Ψ) := by
  unfold rotatedInverseNormalizedSum
  let C₀ (z : RootInverseFamilyIndex m k F) :=
    (descriptorJetBound (m+3) (2*z.1.val))^(2*z.1.val)*U⁻¹
  have hC₀ (z : RootInverseFamilyIndex m k F) : 0 ≤ C₀ z :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _)
      (inv_nonneg.mpr hU.le)
  apply finite_spatial_shell_le (ι := RootInverseFamilyIndex m k F) Finset.univ a v Ψ δ W hδ hW (fun (z : RootInverseFamilyIndex m k F) => z.1.val)
    (fun (z : RootInverseFamilyIndex m k F) => spatialEndpointFamily μ M s (((H z.1).left z.2).value Q ρ profile N σ J i S U))
    (fun (z : RootInverseFamilyIndex m k F) => spatialEndpointFamily ν P s
      (fun x w => star (((H z.1).right z.2).value Q ρ profile N σ J i S U x w)))
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_measurable μ M s _
      (((H z.1).left z.2).value_measurable Q ρ profile N σ J i S U))
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_measurable ν P s _
      (continuous_star.measurable.comp
        (((H z.1).right z.2).value_measurable Q ρ profile N σ J i S U)))
    (fun (z : RootInverseFamilyIndex m k F) => C₀ z*μ.real univ/M) (fun (z : RootInverseFamilyIndex m k F) => C₀ z*ν.real univ/P)
    (fun (z : RootInverseFamilyIndex m k F) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hM.le)
    (fun (z : RootInverseFamilyIndex m k F) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hP.le)
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_norm_le μ hM s _
      (((H z.1).left z.2).value_norm_le Q ρ profile N σ J i S hF hU))
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_norm_le ν hP s _
      (fun x w => (norm_star _).le.trans
        (((H z.1).right z.2).value_norm_le Q ρ profile N σ J i S hF hU x w)))
    (fun z r =>
      ((((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^z.1.val)⁻¹ /
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2))) : ℝ) : ℂ)*
        ((rootInverseWeight m z.1.val F N σ z.2*(U*A z.1)*U : ℝ) : ℂ))
    (fun z => (|U*A z.1| *|U|)*4^(((m+2:ℕ):ℝ)/2))
    (fun _ => jetStateEnvelope (m+1) (2*k) L 1 F F Q ρ profile N σ J i S U μ ν M P a v Ψ)
  · intro z _
    fun_prop
  · intro z _
    positivity
  · filter_upwards [hregime] with r hr
    intro z _
    have hp : ((2:ℝ)^(v-a))^(((m+2:ℕ):ℝ)/2) =
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) :=
      (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) _ _).symm
    rw [← hp]
    exact rotated_root_normalized_coefficient_le m z.1.val F N σ U (A z.1) hE hFE
      hr.1 (by positivity) (by positivity) hr.2.1 hr.2.2 z.2
  · intro z _ ξ
    have hK : 2*z.1.val ≤ 2*k := by have := z.1.isLt; omega
    exact (spatial_endpoint_energy_le_jetStateEnvelope Q ρ profile N σ J i S hF hF hU
      μ ν hM hP s a v Ψ ((H z.1).left z.2) ((H z.1).right z.2) ξ).trans
      (jetStateEnvelope_budget_mono hK le_rfl (by norm_num) le_rfl Q ρ profile N σ J i S
        hF hF hU μ ν hM hP a v Ψ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem scalar_angular_shell_normalization (d : ℕ) (a v : ℝ) :
    (2:ℝ)^(-a)*(2:ℝ)^v*((2:ℝ)^((v-a)*((d:ℝ)-1)/2))^2 =
      (2:ℝ)^((d:ℝ)*(v-a)) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
  congr 1
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
private theorem source_shell_weighted_integrable (v : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x) (hzero : ∀ x ≤ 0, Ψ x = 0)
    (g : ℝ → ℝ) (hg : Integrable g (PlanarFalconer.sourceAngularShellMeasure v Ψ)) :
    Integrable (fun r => Ψ (r/(2:ℝ)^v)*g r) := by
  have hR : 0 < (2:ℝ)^v := by positivity
  have hd : Measurable (fun r : ℝ => ENNReal.ofReal (Ψ (r/(2:ℝ)^v)/(2:ℝ)^v)) := by
    fun_prop
  have hi := (integrable_withDensity_iff_integrable_smul' hd
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hg
  have he (r : ℝ) : (ENNReal.ofReal (Ψ (r/(2:ℝ)^v)/(2:ℝ)^v)).toReal =
      Ψ (r/(2:ℝ)^v)/(2:ℝ)^v := ENNReal.toReal_ofReal (div_nonneg (hpos _) hR.le)
  simp only [he,smul_eq_mul] at hi
  have hm := hi.const_mul ((2:ℝ)^v)
  have hm' : IntegrableOn (fun r => Ψ (r/(2:ℝ)^v)*g r) (Ioi (0:ℝ)) := by
    have heq : (fun r => (2:ℝ)^v*((Ψ (r/(2:ℝ)^v)/(2:ℝ)^v)*g r)) =
        fun r => Ψ (r/(2:ℝ)^v)*g r := by
      funext r
      field_simp [hR.ne']
    rw [heq] at hm
    exact hm
  apply (hm'.integrable_indicator measurableSet_Ioi).congr
  filter_upwards with r
  by_cases hr : r ∈ Ioi (0:ℝ)
  · exact indicator_of_mem hr _
  · rw [indicator_of_notMem hr]
    have hz := hzero (r/(2:ℝ)^v)
      (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr) hR.le)
    simp only [hz,zero_mul]
theorem localized_dyadic_shell_domination (v : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x) (hzero : ∀ x ≤ 0, Ψ x = 0)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x)
    (F : ℝ → ℂ) (hF : Measurable F)
    (hi : Integrable (fun r => ‖F r‖^2) (PlanarFalconer.sourceAngularShellMeasure v Ψ)) :
    IntegrableOn (fun r => ‖F r‖^2) (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))) ∧
      (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖F r‖^2) ≤
        (2:ℝ)^v*(∫ r, ‖F r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) := by
  have hR : 0 < (2:ℝ)^v := by positivity
  have hwi := source_shell_weighted_integrable v Ψ hΨ hpos hzero
    (fun r => ‖F r‖^2) hi
  let T := Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))
  have hb (r : ℝ) : T.indicator (fun r => ‖F r‖^2) r ≤
      Ψ (r/(2:ℝ)^v)*‖F r‖^2 := by
    by_cases hr : r ∈ T
    · rw [indicator_of_mem hr]
      have he₁ : (2:ℝ)^(v-1) = (2:ℝ)^v/2 := by
        rw [Real.rpow_sub (by norm_num)]; norm_num
      have he₂ : (2:ℝ)^(v+1) = 2*(2:ℝ)^v := by
        rw [Real.rpow_add (by norm_num)]; norm_num; ring
      have hh : r/(2:ℝ)^v ∈ Icc (1/2:ℝ) 2 := by
        constructor
        · apply (le_div_iff₀ hR).mpr
          change (2:ℝ)^(v-1) ≤ r ∧ r ≤ (2:ℝ)^(v+1) at hr
          rw [he₁] at hr
          linarith [hr.1]
        · apply (div_le_iff₀ hR).mpr
          exact hr.2.trans_eq he₂
      exact le_mul_of_one_le_left (sq_nonneg _) (hone _ hh)
    · rw [indicator_of_notMem hr]
      exact mul_nonneg (hpos _) (sq_nonneg _)
  have hfi : Integrable (T.indicator (fun r => ‖F r‖^2)) := by
    apply hwi.mono' ((hF.norm.pow_const 2).indicator measurableSet_Icc).aestronglyMeasurable
    filter_upwards with r
    rw [Real.norm_eq_abs,abs_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) r)]
    exact hb r
  refine ⟨(integrable_indicator_iff measurableSet_Icc).mp hfi,?_⟩
  rw [PlanarFalconer.sourceAngularShellMeasure_integral v hΨ hpos hzero,
    smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul,
    ← integral_indicator measurableSet_Icc]
  exact integral_mono hfi hwi hb
theorem localized_scalar_shell_from_angular_energy (d : ℕ) (a v : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x) (hzero : ∀ x ≤ 0, Ψ x = 0)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x)
    (F : ℝ → ℂ) (hF : Measurable F)
    (hi : Integrable (fun r => ‖F r‖^2) (PlanarFalconer.sourceAngularShellMeasure v Ψ))
    {H : ℝ} (hH : (2:ℝ)^((d:ℝ)*(v-a))*
      (∫ r, ‖F r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤ H) :
    IntegrableOn (fun r => ‖(((2:ℝ)^((v-a)*((d:ℝ)-1)/2) : ℝ) : ℂ)*F r‖^2)
      (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))) ∧
      (2:ℝ)^(-a)*(∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)),
        ‖(((2:ℝ)^((v-a)*((d:ℝ)-1)/2) : ℝ) : ℂ)*F r‖^2) ≤ H := by
  have hdom := localized_dyadic_shell_domination v Ψ hΨ hpos hzero hone F hF hi
  have hp : 0 ≤ (2:ℝ)^((v-a)*((d:ℝ)-1)/2) := by positivity
  have he : (fun r => ‖(((2:ℝ)^((v-a)*((d:ℝ)-1)/2) : ℝ) : ℂ)*F r‖^2) =
      fun r => ((2:ℝ)^((v-a)*((d:ℝ)-1)/2))^2*‖F r‖^2 := by
    funext r
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,mul_pow]
  rw [he]
  refine ⟨hdom.1.const_mul _,?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ (2:ℝ)^(-a)*(((2:ℝ)^((v-a)*((d:ℝ)-1)/2))^2*
        ((2:ℝ)^v*(∫ r, ‖F r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdom.2 (sq_nonneg _)) (by positivity)
    _ = (2:ℝ)^((d:ℝ)*(v-a))*
        (∫ r, ‖F r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) := by
      rw [show (2:ℝ)^(-a)*(((2:ℝ)^((v-a)*((d:ℝ)-1)/2))^2*
          ((2:ℝ)^v*(∫ r, ‖F r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ))) =
          ((2:ℝ)^(-a)*(2:ℝ)^v*((2:ℝ)^((v-a)*((d:ℝ)-1)/2))^2)*
            (∫ r, ‖F r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) by ring,
        scalar_angular_shell_normalization]
    _ ≤ H := hH
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem norm_sq_le_of_norm_sub_le {z w : ℂ} {ε : ℝ}
    (h : ‖z-w‖ ≤ ε) : ‖z‖^2 ≤ 2*‖w‖^2+2*ε^2 := by
  have hzw : ‖z‖ ≤ ‖w‖+ε := by
    calc
      ‖z‖ = ‖(z-w)+w‖ := by congr 1; ring
      _ ≤ ‖z-w‖+‖w‖ := norm_add_le _ _
      _ ≤ ‖w‖+ε := by linarith
  have hs := pow_le_pow_left₀ (norm_nonneg z) hzw 2
  nlinarith [sq_nonneg (‖w‖-ε)]
theorem scalar_shell_error_transfer {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (F G : α → ℂ)
    (hF : Measurable F) (hG : Integrable (fun x => ‖G x‖^2) μ)
    {ε P H : ℝ} (hP : 0 ≤ P)
    (herr : ∀ᵐ x ∂μ, ‖F x-G x‖ ≤ ε)
    (hH : P*(∫ x, ‖G x‖^2 ∂μ) ≤ H) :
    Integrable (fun x => ‖F x‖^2) μ ∧
      P*(∫ x, ‖F x‖^2 ∂μ) ≤ 2*H+2*P*ε^2*μ.real univ := by
  have hb : ∀ᵐ x ∂μ, ‖F x‖^2 ≤ 2*‖G x‖^2+2*ε^2 :=
    herr.mono fun x hx => norm_sq_le_of_norm_sub_le hx
  have hupper : Integrable (fun x => 2*‖G x‖^2+2*ε^2) μ :=
    (hG.const_mul 2).add (integrable_const _)
  have hFi : Integrable (fun x => ‖F x‖^2) μ := by
    apply hupper.mono' (hF.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [hb] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨hFi,?_⟩
  calc
    _ ≤ P*(∫ x, 2*‖G x‖^2+2*ε^2 ∂μ) :=
      mul_le_mul_of_nonneg_left (integral_mono_ae hFi hupper hb) hP
    _ = 2*(P*(∫ x, ‖G x‖^2 ∂μ))+2*P*ε^2*μ.real univ := by
      rw [integral_add (hG.const_mul 2) (integrable_const _),integral_const_mul,
        integral_const]
      simp only [smul_eq_mul]
      ring
    _ ≤ _ := by linarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem scalar_shell_of_stationary_approximation (d : ℕ) (a v : ℝ)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hzero : ∀ x ≤ 0, Ψ x = 0)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (F G : ℝ → ℂ) (hF : Measurable F)
    (hG : Integrable (fun r => ‖G r‖^2) (PlanarFalconer.sourceAngularShellMeasure v Ψ))
    {ε H : ℝ}
    (herr : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ‖F r-(((2:ℝ)^((v-a)*((d:ℝ)-1)/2):ℝ):ℂ)*G r‖ ≤ ε)
    (hH : (2:ℝ)^((d:ℝ)*(v-a)) *
      (∫ r, ‖G r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤ H) :
    IntegrableOn (fun r => ‖F r‖^2) (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))) ∧
      (2:ℝ)^(-a)*(∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖F r‖^2) ≤
        2*H+2*(2:ℝ)^(v-a)*ε^2*
          (PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ := by
  let C : ℝ := (2:ℝ)^((v-a)*((d:ℝ)-1)/2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCc : (C:ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  let F₀ : ℝ → ℂ := fun r => F r/(C:ℂ)
  have hF₀ : Measurable F₀ := hF.div_const _
  have herr₀ : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ‖F₀ r-G r‖ ≤ ε/C := by
    filter_upwards [herr] with r hr
    have he : F₀ r-G r = (F r-(C:ℂ)*G r)/(C:ℂ) := by
      dsimp [F₀]
      field_simp [hCc]
    rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
    exact div_le_div_of_nonneg_right hr hC.le
  obtain ⟨hF₀i,hF₀bound⟩ := scalar_shell_error_transfer
    (PlanarFalconer.sourceAngularShellMeasure v Ψ) F₀ G hF₀ hG
    (show 0 ≤ (2:ℝ)^((d:ℝ)*(v-a)) by positivity) herr₀ hH
  obtain ⟨hFi,hbound⟩ := localized_scalar_shell_from_angular_energy d a v Ψ
    hΨ hpos hzero hone F₀ hF₀ hF₀i hF₀bound
  have hrestore (r : ℝ) : (((2:ℝ)^((v-a)*((d:ℝ)-1)/2):ℝ):ℂ)*F₀ r = F r := by
    change (C:ℂ)*(F r/(C:ℂ)) = F r
    exact mul_div_cancel₀ (F r) hCc
  simp_rw [hrestore] at hFi hbound
  refine ⟨hFi,hbound.trans_eq ?_⟩
  have htwo : (2:ℝ)^(-a)*(2:ℝ)^v = (2:ℝ)^(v-a) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  have hscale : (2:ℝ)^((d:ℝ)*(v-a)) = (2:ℝ)^(v-a)*C^2 := by
    rw [← scalar_angular_shell_normalization d a v,htwo]
  rw [hscale,div_pow]
  field_simp [hC.ne']
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem rotated_inverse_normalized_sum_eq {m L : ℕ} {F : Finset PolicyDescriptor}
    {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} (k : ℕ)
    (A : Fin (k+1) → ℝ)
    (H : (j : Fin (k+1)) → RotatedRootSymbols m j.val L F T (A j))
    (hA : ∀ j, 0 < A j)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U : ℝ} (hU : 0 < U)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W)
    (M P a v r : ℝ) :
    ((M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
      rotatedScaledWeightedInverseSum m k T s r (z.1-z.2)
        (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2) ∂μ.prod ν)) /
      (((2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) : ℝ) : ℂ) =
      rotatedInverseNormalizedSum k A H Q ρ profile N σ J i S
        U δ W hδ hW s μ ν M P a v r := by
  rw [rotated_inverse_jet_integration k A H hA Q ρ profile N σ J i S hF hU δ hδ s μ ν (hsep.mono fun _ hz => hz.1) M P r,Finset.sum_div]
  unfold rotatedInverseNormalizedSum
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  simp only [rotatedScaledInverseTerm]
  rw [(H j).integration (hA j) Q ρ profile N σ J i S hF hU
      δ W hδ hW hs μ ν hsep M P r,
    Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Complex.ofReal_div,Complex.ofReal_mul]
  ring
theorem scalar_shell_of_rotated_inverse {m L : ℕ} {F : Finset PolicyDescriptor}
    {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} (k : ℕ)
    (A : Fin (k+1) → ℝ)
    (H : (j : Fin (k+1)) → RotatedRootSymbols m j.val L F T (A j))
    (hA : ∀ j, 0 < A j)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U E : ℝ} (hU : 0 < U) (hE : 1 ≤ E)
    (hFE : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    {s : ℝ} (hs : 0 < s) (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W)
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hzero : ∀ x ≤ 0, Ψ x = 0) (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hregime : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a))
    (Qhat : ℝ → ℂ) (hQhat : Measurable Qhat) {ε : ℝ}
    (herr : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ‖Qhat r-(M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
        rotatedScaledWeightedInverseSum m k T s r (z.1-z.2)
          (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2) ∂μ.prod ν)‖ ≤ ε) :
    IntegrableOn (fun r => ‖Qhat r‖^2) (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))) ∧
      (2:ℝ)^(-a)*(∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖Qhat r‖^2) ≤
        2*(rotatedInverseShellCost m k F A U δ W hδ hW *
          jetStateEnvelope (m+1) (2*k) L 1 F F Q ρ profile N σ J i S U μ ν M P a v Ψ) +
        2*(2:ℝ)^(v-a)*ε^2*(PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ := by
  have hi := rotated_inverse_family_shell_integrable k A H Q ρ profile N σ J i S
    hF hU hE hFE δ W hδ hW s μ ν hM hP a v Ψ hregime
  have hb := rotated_inverse_family_shell_le k A H Q ρ profile N σ J i S
    hF hU hE hFE δ W hδ hW s μ ν hM hP a v Ψ hregime
  have hb' : (2:ℝ)^(((m+3:ℕ):ℝ)*(v-a)) *
      (∫ r, ‖rotatedInverseNormalizedSum k A H Q ρ profile N σ J i S
        U δ W hδ hW s μ ν M P a v r‖^2
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      rotatedInverseShellCost m k F A U δ W hδ hW *
        jetStateEnvelope (m+1) (2*k) L 1 F F Q ρ profile N σ J i S U μ ν M P a v Ψ := by
    apply hb.trans_eq
    unfold rotatedInverseShellCost
    rw [mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    ring
  apply scalar_shell_of_stationary_approximation (m+3) a v Ψ hΨ hpos hzero hone Qhat
    (rotatedInverseNormalizedSum k A H Q ρ profile N σ J i S
      U δ W hδ hW s μ ν M P a v) hQhat hi _ hb'
  filter_upwards [herr] with r hr
  rw [← rotated_inverse_normalized_sum_eq k A H hA Q ρ profile N σ J i S
    hF hU δ W hδ hW hs μ ν hsep M P a v r]
  have he : (v-a)*(((m+3:ℕ):ℝ)-1)/2 = (v-a)*(((m+2:ℕ):ℝ)/2) := by
    push_cast
    ring
  rw [he,mul_div_cancel₀ _ (by exact_mod_cast
    (ne_of_gt (show 0 < (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) by positivity)))]
  exact hr
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ContDiff
theorem exists_integrated_rotated_inverse_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {κ E : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)), ∀ R D s r δ : ℝ, 1 ≤ R → 1 ≤ D → D ≤ R^2 → 0 < s → 0 < δ →
      ∀ (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) →
      (∀ᵐ z : Space (m+3) × Space (m+3) ∂μ.prod ν,
        ‖T (NormedSpace.normalize (z.1-z.2))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) →
      (∀ᵐ z ∂μ.prod ν, 1 ≤ r*dist z.1 z.2 ∧ D^2/(r*dist z.1 z.2) ≤ R^(-κ)) →
      ∀ B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ,
      Measurable (fun p : (Space (m+3) × Space (m+3)) × Space (m+3) => B p.1.1 p.1.2 p.2) →
      (∀ x y, ContDiff ℝ ∞ (B x y)) →
      ∀ C : ℝ, 0 ≤ C → (∀ x y w, ‖B x y w‖ ≤ C) →
      (∀ x y k, k ≤ 2*(J+1)+(m+2)+1 → ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ k (B x y) w‖ ≤ C*D^k) →
      Integrable (fun z : Space (m+3) × Space (m+3) =>
        rotatedScaledWeightedInverseSum m J T s r (z.1-z.2) (B z.1 z.2)) (μ.prod ν) →
      ∀ M P : ℝ,
      ‖(M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
          rotatedScaledWeightedInverseSum m J T s r (z.1-z.2) (B z.1 z.2) ∂μ.prod ν) -
        (M⁻¹*P⁻¹) • (∫ z, scaledDistanceKernel m s r B z ∂μ.prod ν)‖ ≤
      |M⁻¹*P⁻¹| *((δ^(-(((m+2 : ℕ) : ℝ)/2))*A*C*R^(-E))*(μ.prod ν).real univ) := by
  obtain ⟨J,A,hA,hi⟩ := exists_rotated_scaled_weighted_inverse_order hgnomonic hquadratic m (E := E) hκ
  refine ⟨J,A,hA,?_⟩
  intro T R D s r δ hR hD hDR hs hδ μ ν _ _ hsep hnear hfreq B hBm hBs C hC hbound hderiv hInt M P
  have ht := scaledDistanceKernel_integrable m s r δ hδ μ ν hsep B hBm hbound
  have he : ∀ᵐ z ∂μ.prod ν,
      ‖rotatedScaledWeightedInverseSum m J T s r (z.1-z.2) (B z.1 z.2) -
        scaledDistanceKernel m s r B z‖ ≤ δ^(-(((m+2 : ℕ) : ℝ)/2))*A*C*R^(-E) := by
    filter_upwards [hsep,hnear,hfreq] with z hz hn hf
    have hdist : 0 < dist z.1 z.2 := (div_pos_iff_of_pos_right hs).mp (hδ.trans_le hz)
    have hzne : z.1-z.2 ≠ 0 := by
      intro h
      exact (ne_of_gt hdist) (by rw [sub_eq_zero.mp h,dist_self])
    have hnorm : ‖z.1-z.2‖ = dist z.1 z.2 := rfl
    have hh := hi R D hR hD hDR T (z.1-z.2) hzne hn (B z.1 z.2) (hBs _ _)
      C hC (hderiv _ _) s r hs (by simpa only [hnorm] using hf.1)
      (by simpa only [hnorm] using hf.2)
    simp only [hnorm] at hh
    change ‖rotatedScaledWeightedInverseSum m J T s r (z.1-z.2) (B z.1 z.2) -
      scaledDistanceKernel m s r B z‖ ≤ _ at hh
    apply hh.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hδ hz (neg_nonpos.mpr (by positivity))) hA) hC)
      (Real.rpow_nonneg (zero_le_one.trans hR) _)
  rw [← smul_sub,← integral_sub hInt ht,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const he) (abs_nonneg _)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem exists_rotated_masked_fourier_inverse_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (n : ℕ) {κ Z : ℝ} (hκ : 0 < κ) :
    ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ (T : Space (n+3) ≃ₗᵢ[ℝ] Space (n+3)), ∀ R D r δ : ℝ, 1 ≤ R → 1 ≤ D → D ≤ R^2 → 0 < δ →
      ∀ (w₀ : Sphere (n+3)) (Q : DyadicCube (n+3)) (ρ : Measure (Space (n+3)))
        [IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
        (B : Finset PlanarFalconer.PolicyDescriptor)
        (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere (n+3)))
        (X Y : DyadicCube (n+3)),
      (∀ b ∈ B, ∀ w : Sphere (n+3), ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2) →
      (∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
        δ ≤ dist z.1 z.2*(2:ℝ)^a) →
      (∀ᵐ z : Space (n+3) × Space (n+3) ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
        ‖T (NormedSpace.normalize (z.1-z.2))-(gnomonicChart (0 : Space (n+2)) : Space (n+3))‖ ≤ 1/8) →
      (∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
        1 ≤ r*dist z.1 z.2 ∧ D^2/(r*dist z.1 z.2) ≤ R^(-κ)) →
      ∀ C : ℝ, 1 ≤ C →
      (∀ x y k, k ≤ 2*(K+1)+(n+2)+1 → ∀ w : Sphere (n+3),
        ‖iteratedFDeriv ℝ k (descriptorPairAmplitude Q ρ (fun u => m (u/N)) N σ J i B S x y) w‖ ≤ C*D^k) →
      Integrable (fun z : Space (n+3) × Space (n+3) =>
        rotatedScaledWeightedInverseSum n K T ((2:ℝ)^a)⁻¹ r (z.1-z.2)
          (descriptorPairAmplitude Q ρ (fun u => m (u/N)) N σ J i B S z.1 z.2))
        ((ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)) →
      ‖((profileModelMass m N a)⁻¹*(profileModelMass m N a)⁻¹) •
          (∫ z : Space (n+3) × Space (n+3),
            rotatedScaledWeightedInverseSum n K T ((2:ℝ)^a)⁻¹ r (z.1-z.2)
              (descriptorPairAmplitude Q ρ (fun u => m (u/N)) N σ J i B S z.1 z.2)
            ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)) -
        charFun (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) r‖ ≤
      |(profileModelMass m N a)⁻¹*(profileModelMass m N a)⁻¹| *
        ((δ^(-(((n+2:ℕ):ℝ)/2))*A*C*R^(-Z))*
          ((ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)).real univ) := by
  obtain ⟨K,A,hA,hbound⟩ := exists_integrated_rotated_inverse_order hgnomonic hquadratic n (E := Z) hκ
  refine ⟨K,A,hA,?_⟩
  intro T R D r δ hR hD hDR hδ w₀ Q ρ _ m N σ J i a B S X Y hcover hsep hnear hfreq C hC hderiv hInt
  have hs : 0 < ((2:ℝ)^a)⁻¹ := by positivity
  have hsep' : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
      δ ≤ dist z.1 z.2/((2:ℝ)^a)⁻¹ := by
    simpa only [div_inv_eq_mul] using hsep
  have hne : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier), z.1-z.2 ≠ 0 := by
    filter_upwards [hsep] with z hz
    have hd : 0 < dist z.1 z.2 :=
      (mul_pos_iff_of_pos_right (show 0 < (2:ℝ)^a by positivity)).mp (hδ.trans_le hz)
    exact sub_ne_zero.mpr (dist_pos.mp hd)
  rw [maskedCellDistance_fourier_scaled_kernel n w₀ Q ρ m N σ J i a B S hcover X Y hne]
  exact hbound T R D ((2:ℝ)^a)⁻¹ r δ hR hD hDR hs hδ
    (ρ.restrict X.carrier) (ρ.restrict Y.carrier) hsep' hnear hfreq
    (descriptorPairAmplitude Q ρ (fun u => m (u/N)) N σ J i B S)
    (descriptorPairAmplitude_measurable Q ρ (fun u => m (u/N)) N σ J i B S)
    (descriptorPairAmplitude_contDiff Q ρ (fun u => m (u/N)) N σ J i B S)
    C (zero_le_one.trans hC)
    (fun x y w => (descriptorPairAmplitude_norm_le Q ρ (fun u => m (u/N)) N σ J i B S x y w).trans hC)
    hderiv hInt (profileModelMass m N a) (profileModelMass m N a)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem exists_rotated_masked_jet_shell_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (n : ℕ) {κ Z : ℝ} (hκ : 0 < κ) :
    ∃ k : ℕ, ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ L : ℕ,
      ∃ A : Fin (k+1) → ℝ, (∀ j, 1 ≤ A j) ∧
      ∀ R E δ W C : ℝ, 1 ≤ R → 1 ≤ E → E ≤ R^2 → ∀ (hδ : 0 < δ) (hW : 0 < W), 1 ≤ C →
      ∀ (T : Space (n+3) ≃ₗᵢ[ℝ] Space (n+3)) (w₀ : Sphere (n+3)) (Q : DyadicCube (n+3)) (ρ : Measure (Space (n+3)))
        [IsFiniteMeasure ρ] (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
        (F : Finset PolicyDescriptor) (S : PolicyDescriptor → Finset (Sphere (n+3)))
        (X Y : DyadicCube (n+3)),
      (∀ b ∈ F, ∀ w : Sphere (n+3), ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2) →
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E) →
      (∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
        δ ≤ dist z.1 z.2*(2:ℝ)^a ∧ dist z.1 z.2*(2:ℝ)^a ≤ W) →
      (∀ᵐ z : Space (n+3) × Space (n+3) ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
        ‖T (NormedSpace.normalize (z.1-z.2))-(gnomonicChart (0 : Space (n+2)) : Space (n+3))‖ ≤ 1/8) →
      (∀ x y l, l ≤ 2*(k+1)+(n+2)+1 → ∀ w : Sphere (n+3),
        ‖iteratedFDeriv ℝ l (descriptorPairAmplitude Q ρ (fun u => profile (u/N)) N σ J i F S x y) w‖ ≤ C*E^l) →
      ∀ U : ℝ, 0 < U → ∀ (v : ℝ) (Ψ : ℝ → ℝ),
      Measurable Ψ → (∀ x, 0 ≤ Ψ x) → (∀ x ≤ 0, Ψ x = 0) →
      (∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) →
      ∀ [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)],
      (∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
        0 < r*((2:ℝ)^a)⁻¹ ∧ E^2 ≤ r*((2:ℝ)^a)⁻¹ ∧
          r*((2:ℝ)^a)⁻¹ ≤ 4*(2:ℝ)^(v-a)) →
      (∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
        ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
          1 ≤ r*dist z.1 z.2 ∧ E^2/(r*dist z.1 z.2) ≤ R^(-κ)) →
      (2:ℝ)^(-(a:ℝ)) *
          (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)),
            ‖charFun (maskedCellDistance w₀ Q ρ profile N σ J i a F S X Y) r‖^2) ≤
        2*(rotatedInverseShellCost n k F A U δ W hδ hW *
          jetStateEnvelope (n+1) (2*k) L 1 F F Q ρ (fun u => profile (u/N)) N σ J i S U
            (ρ.restrict X.carrier) (ρ.restrict Y.carrier)
            (profileModelMass profile N a) (profileModelMass profile N a) a v Ψ) +
        2*(2:ℝ)^(v-a)*
          (|(profileModelMass profile N a)⁻¹*(profileModelMass profile N a)⁻¹| *
            ((δ^(-(((n+2:ℕ):ℝ)/2))*A₀*C*R^(-Z))*
              ((ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)).real univ))^2*
          (PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ := by
  obtain ⟨k,A₀,hA₀,hrem⟩ := exists_rotated_masked_fourier_inverse_order hgnomonic hquadratic n (Z := Z) hκ
  refine ⟨k,A₀,hA₀,?_⟩
  intro L
  choose A hA hfamily using fun j : Fin (k+1) => exists_rotatedRootSymbols n j.val L
  refine ⟨A,hA,?_⟩
  intro R E δ W C hR hE hER hδ hW hC T w₀ Q ρ _ profile N σ J i a F S X Y
    hcover hseparated hradius hsep hnear hderiv U hU v Ψ hΨ hpos hzero hone _ hregime hfreq
  let family (j : Fin (k+1)) : RotatedRootSymbols n j.val L F T (A j) :=
    Classical.choice (hfamily j F T)
  have hM : 0 < profileModelMass profile N a := by unfold profileModelMass; positivity
  have hsep' : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
      δ ≤ dist z.1 z.2/((2:ℝ)^a)⁻¹ ∧ dist z.1 z.2/((2:ℝ)^a)⁻¹ ≤ W := by
    simpa only [div_inv_eq_mul] using hsep
  have hInt (r : ℝ) : Integrable (fun z : Space (n+3) × Space (n+3) =>
      rotatedScaledWeightedInverseSum n k T ((2:ℝ)^a)⁻¹ r (z.1-z.2)
        (descriptorPairAmplitude Q ρ (fun u => profile (u/N)) N σ J i F S z.1 z.2))
      ((ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)) := by
    exact rotated_inverse_jet_integrable k A family (fun j => zero_lt_one.trans_le (hA j))
      Q ρ (fun u => profile (u/N)) N σ J i S hseparated hU δ hδ
      ((2:ℝ)^a)⁻¹ (ρ.restrict X.carrier) (ρ.restrict Y.carrier) (hsep'.mono fun _ hz => hz.1) r
  let := maskedCellDistance_finite w₀ Q ρ profile N σ J i a F S hcover (by omega)
    hδ X Y (hsep.mono fun _ hz => hz.1)
  have hscalar := scalar_shell_of_rotated_inverse k A family
    (fun j => zero_lt_one.trans_le (hA j))
    Q ρ (fun u => profile (u/N)) N σ J i S hseparated hU hE
    hradius δ W hδ hW (by positivity) (ρ.restrict X.carrier) (ρ.restrict Y.carrier)
    hsep' hM hM a v Ψ hΨ hpos hzero hone hregime
    (charFun (maskedCellDistance w₀ Q ρ profile N σ J i a F S X Y)) measurable_charFun
    (ε := |(profileModelMass profile N a)⁻¹*(profileModelMass profile N a)⁻¹| *
      (δ^(-(((n+2:ℕ):ℝ)/2))*A₀*C*R^(-Z)*
        ((ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)).real univ))
  have hb := hscalar (by
    filter_upwards [hfreq] with r hr
    rw [norm_sub_rev]
    exact hrem T R E r δ hR hE hER hδ w₀ Q ρ profile N σ J i a F S X Y hcover
      (hsep.mono fun _ hz => hz.1) hnear hr C hC hderiv (hInt r))
  exact hb.2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem exists_rotated_root_shell_cost (m k : ℕ) (A : Fin (k+1) → ℝ)
    (U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Finset PolicyDescriptor),
      rotatedInverseShellCost m k F A U δ W hδ hW ≤
        C*((1+2*F.card*(m+3):ℕ):ℝ)^(4*k) := by
  let c : Fin (k+1) → ℝ := fun j => MaskJetExpansion.inverseMultiplicity (m+2) j.val
  let b : Fin (k+1) → ℝ := fun j =>
    ((|U*A j| *|U|)*4^(((m+2:ℕ):ℝ)/2))^2*
      (spatialFourierCost (d := m+3) δ W hδ hW j.val)^2
  let C₁ : ℝ := ∑ j, c j
  let C₂ : ℝ := ∑ j, b j
  have hc (j) : 0 ≤ c j := Nat.cast_nonneg _
  have hb (j) : 0 ≤ b j := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg (fun j _ => hc j)
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg (fun j _ => hb j)
  refine ⟨C₁^2*C₂,mul_nonneg (sq_nonneg _) hC₂,?_⟩
  intro F
  let I := RootInverseFamilyIndex m k F
  let Q : ℝ := ((1+2*F.card*(m+3):ℕ):ℝ)
  have hQ : 1 ≤ Q := by dsimp [Q]; exact_mod_cast Nat.le_add_right 1 _
  have hcard : (Fintype.card I : ℝ) ≤ C₁*Q^(2*k) := by
    have he : (Fintype.card I : ℝ) = ∑ j : Fin (k+1), c j*Q^(2*j.val) := by
      simp only [I,RootInverseFamilyIndex,Fintype.card_sigma,card_rootInverseIndex,
        Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,c,Q]
    rw [he]
    dsimp only [C₁]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hc j)
    exact pow_le_pow_right₀ hQ (by have := j.isLt; omega)
  have hsum : (∑ z : I, b z.1) ≤ (Fintype.card I:ℝ)*C₂ := by
    calc
      _ ≤ ∑ _z : I, C₂ := Finset.sum_le_sum (fun z _ =>
        Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ z.1))
      _ = _ := by simp
  have hcost : rotatedInverseShellCost m k F A U δ W hδ hW ≤
      (Fintype.card I:ℝ)^2*C₂ := by
    change (Fintype.card I:ℝ)*(∑ z : I, b z.1) ≤ _
    exact (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans_eq (by ring)
  apply hcost.trans
  calc
    _ ≤ (C₁*Q^(2*k))^2*C₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hC₂
    _ = (C₁^2*C₂)*Q^(4*k) := by
      rw [mul_pow,← pow_mul]
      have he : 2*k*2 = 4*k := by omega
      rw [he]
      ring
theorem eventual_rotated_root_shell_cost (m k : ℕ) (A : Fin (k+1) → ℝ)
    (U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (F : Finset PolicyDescriptor),
      F.card ≤ (N+1)^3 →
      rotatedInverseShellCost m k F A U δ W hδ hW ≤ ((2:ℝ)^N)^ε := by
  obtain ⟨C,hC,hbound⟩ := exists_rotated_root_shell_cost m k A U δ W hδ hW
  let H : ℝ := 1+4*(m+3:ℕ)
  obtain ⟨N₁,hN₁⟩ := PlanarFalconer.fixed_polynomial_subpower (12*k) (half_pos hε)
  obtain ⟨N₂,hN₂⟩ := Regularization.fixed_constant_absorbed (half_pos hε) (C*H^(4*k))
  refine ⟨max N₁ N₂,?_⟩
  intro N hN F hF
  have hx : (1:ℝ) ≤ (N:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hX : (1:ℝ) ≤ ((N:ℝ)+1)^3 := one_le_pow₀ hx
  have hFc : (F.card:ℝ) ≤ ((N:ℝ)+1)^3 := by exact_mod_cast hF
  have hM : (0:ℝ) ≤ (m+3:ℕ) := Nat.cast_nonneg _
  have hQ : ((1+2*F.card*(m+3):ℕ):ℝ) ≤ H*((N:ℝ)+1)^3 := by
    dsimp [H]
    push_cast at hM ⊢
    calc
      _ ≤ 1+2*((N:ℝ)+1)^3*((m:ℝ)+3) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hM (sub_nonneg.mpr hX)]
  have hp : ((1+2*F.card*(m+3):ℕ):ℝ)^(4*k) ≤
      H^(4*k)*((N:ℝ)+1)^(12*k) := by
    calc
      _ ≤ (H*((N:ℝ)+1)^3)^(4*k) := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _
      _ = _ := by rw [mul_pow,← pow_mul]; congr 2; omega
  calc
    _ ≤ C*((1+2*F.card*(m+3):ℕ):ℝ)^(4*k) := hbound F
    _ ≤ (C*H^(4*k))*((N:ℝ)+1)^(12*k) := by
      convert mul_le_mul_of_nonneg_left hp hC using 1 <;> (first | rfl | ring)
    _ ≤ (C*H^(4*k))*(4*(N:ℝ)+1)^(12*k) := by
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) N]
    _ ≤ ((2:ℝ)^N)^(ε/2)*((2:ℝ)^N)^(ε/2) :=
      mul_le_mul (hN₂ N ((le_max_right _ _).trans hN))
        (hN₁ N ((le_max_left _ _).trans hN)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem regularized_pair_model_mass {d : ℕ} (Q : DyadicCube d) (ρ : Measure (Space d))
    {profile : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam profile)
    {a : ℕ} (ha : a ≤ N) (X Y : List (Fin d → Bool))
    (hX : X.length = a) (hY : Y.length = a) :
    |(profileModelMass profile N a)⁻¹*(profileModelMass profile N a)⁻¹| *
      ((ρ.restrict (Q.descendant X).carrier).prod
        (ρ.restrict (Q.descendant Y).carrier)).real univ ≤
      ((2:ℝ)^N)^(2*((d:ℝ)+1)*lam) := by
  let := hreg.probability
  have hR : 0 < (2:ℝ)^N := by positivity
  have hM : 0 < profileModelMass profile N a := by unfold profileModelMass; positivity
  have hm (Z : List (Fin d → Bool)) (hZ : Z.length = a) :
      (ρ.restrict (Q.descendant Z).carrier).real univ/profileModelMass profile N a ≤
        ((2:ℝ)^N)^(((d:ℝ)+1)*lam) := by
    rw [measureReal_def,Measure.restrict_apply_univ]
    apply (div_le_iff₀ hM).mpr
    exact (hreg.cell_mass_upper ha Z hZ).trans_eq
      (by rw [profileModelMass,← Real.rpow_add hR]; rfl)
  have hp : ((ρ.restrict (Q.descendant X).carrier).prod
      (ρ.restrict (Q.descendant Y).carrier)).real univ =
      (ρ.restrict (Q.descendant X).carrier).real univ *
        (ρ.restrict (Q.descendant Y).carrier).real univ := by
    simp only [measureReal_def,← univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul]
  rw [hp,abs_of_pos (mul_pos (inv_pos.mpr hM) (inv_pos.mpr hM))]
  calc
    _ = ((ρ.restrict (Q.descendant X).carrier).real univ/profileModelMass profile N a)*
        ((ρ.restrict (Q.descendant Y).carrier).real univ/profileModelMass profile N a) := by ring
    _ ≤ ((2:ℝ)^N)^(((d:ℝ)+1)*lam)*((2:ℝ)^N)^(((d:ℝ)+1)*lam) :=
      mul_le_mul (hm X hX) (hm Y hY) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem equal_scale_product_derivatives {d K : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (B C : Space d → ℂ) (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C)
    (hb : ∀ k ≤ K, ∀ x, ‖iteratedFDeriv ℝ k B x‖ ≤ D^k)
    (hc : ∀ k ≤ K, ∀ x, ‖iteratedFDeriv ℝ k C x‖ ≤ D^k) :
    ∀ k ≤ K, ∀ x, ‖iteratedFDeriv ℝ k (fun z => B z*C z) x‖ ≤ (2 : ℝ)^K*D^k := by
  classical
  let f : Fin 2 → Space d → ℂ := fun i => if i = 0 then B else C
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ContDiff ℝ ∞ (f i) := by
    intro i _
    fin_cases i
    · simpa [f] using hB
    · simpa [f] using hC
  intro k hk x
  have hfb : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ l ≤ K,
      ‖iteratedFDeriv ℝ l (f i) x‖ ≤ D^l := by
    intro i _ l hl
    fin_cases i
    · simpa [f] using hb l hl x
    · simpa [f] using hc l hl x
  have h := ambient_mask_product_derivatives Finset.univ f hD K x hf hfb k hk
  have hprod : (fun z => ∏ i : Fin 2, f i z) = fun z => B z*C z := by
    funext z
    simp [Fin.prod_univ_two,f]
  rw [hprod] at h
  have htwo : ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2 := by simp
  rw [htwo,mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk) (pow_nonneg hD _))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_descriptor_pair_derivatives (d K P : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (Q : DyadicCube d) (ρ : Measure (Space d)) (f : ℝ → ℝ) (J i L : ℕ)
        (B : Finset PlanarFalconer.PolicyDescriptor)
        (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)),
      B.card ≤ (N+1)^P →
      (∀ b ∈ B, PlanarFalconer.descriptorLength b ≤ L) →
      (∀ b ∈ B, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z →
        descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ x y k, k ≤ K → ∀ w : Space d,
        ‖iteratedFDeriv ℝ k (descriptorPairAmplitude Q ρ f N σ J i B S x y) w‖ ≤
          (2:ℝ)^K*(descriptorDerivativeScale N σ L)^k := by
  obtain ⟨N₀,hN₀⟩ := uniform_descriptor_global_scale d K P hσ
  refine ⟨N₀,?_⟩
  intro N hN Q ρ f J i L B S hB hL hsep x y k hk w
  have hs (z : Space d) : ContDiff ℝ ∞ (fun v =>
      (descriptorAmbientProduct Q ρ f N σ J i B S z v : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (descriptorAmbientProduct_contDiff Q ρ f N σ J i B S z)
  have hb (z : Space d) : ∀ l ≤ K, ∀ v,
      ‖iteratedFDeriv ℝ l (fun u => (descriptorAmbientProduct Q ρ f N σ J i B S z u : ℂ)) v‖ ≤
        (descriptorDerivativeScale N σ L)^l := by
    intro l hl v
    exact hN₀ N hN Q ρ f J i L B S hB hL hsep z v l hl
  exact equal_scale_product_derivatives
    (zero_le_one.trans (descriptorDerivativeScale_ge_one N hσ.le L))
    _ _ (hs x) (hs y) (hb x) (hb y) k hk w
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem source_shell_frequency_bounds (v : ℝ) (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) :
    ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      (2:ℝ)^v/4 < r ∧ r < 4*(2:ℝ)^v := by
  have hn : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      Ψ (r/(2:ℝ)^v) ≠ 0 := by
    unfold PlanarFalconer.sourceAngularShellMeasure
    apply (ae_withDensity_iff (by fun_prop)).mpr
    filter_upwards with r hr
    intro hz
    apply hr
    simp only [hz,zero_div,ENNReal.ofReal_zero]
  filter_upwards [hn] with r hr
  have h := hsupp _ hr
  constructor
  · have hl := (lt_div_iff₀ (show 0 < (2:ℝ)^v by positivity)).mp h.1
    linarith
  · exact (div_lt_iff₀ (show 0 < (2:ℝ)^v by positivity)).mp h.2
theorem eventual_descriptor_source_shell_regime {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (L : ℕ) (a v : ℝ), L ≤ N →
      20*σ*(N:ℝ) ≤ v-a → (L:ℝ) ≤ (v-a)/2+σ*(N:ℝ) →
      ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
        1 ≤ descriptorDerivativeScale N σ L ∧
        descriptorDerivativeScale N σ L ≤ ((2:ℝ)^N)^2 ∧
        1 ≤ r*(2:ℝ)^(-a) ∧
        (descriptorDerivativeScale N σ L)^2 ≤ r*(2:ℝ)^(-a) ∧
        r*(2:ℝ)^(-a) ≤ 4*(2:ℝ)^(v-a) ∧
        (descriptorDerivativeScale N σ L)^2/(r*(2:ℝ)^(-a)) ≤ ((2:ℝ)^N)^(-17*σ) := by
  obtain ⟨N₀,hN₀⟩ := eventual_descriptor_inverse_frequency hσ hσ1
  refine ⟨N₀,?_⟩
  intro N hN L a v hLN hq hL
  filter_upwards [source_shell_frequency_bounds v Ψ hΨ hsupp] with r hr
  obtain ⟨hD,hDu,hΛ,hR⟩ := hN₀ N hN L (v-a) (r*(2:ℝ)^(-a)) hLN hq hL
    (dyadic_shell_frequency_lower hr.1.le)
  have hΛpos : 0 < r*(2:ℝ)^(-a) := zero_lt_one.trans_le hΛ
  have hsmall : ((2:ℝ)^N)^(-17*σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by linarith)
  refine ⟨hD,hDu,hΛ,(div_le_one hΛpos).mp (hR.trans hsmall),?_,hR⟩
  calc
    _ ≤ (4*(2:ℝ)^v)*(2:ℝ)^(-a) :=
      mul_le_mul_of_nonneg_right hr.2.le (by positivity)
    _ = 4*(2:ℝ)^(v-a) := by
      rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 2
theorem eventually_separated_inverse_frequency {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ D r s t : ℝ, 1 ≤ D → 0 < s → δ ≤ t/s →
      0 < r*s → D^2/(r*s) ≤ ((2:ℝ)^N)^(-17*σ) →
      1 ≤ r*t ∧ D^2/(r*t) ≤ ((2:ℝ)^N)^(-16*σ) := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hσ δ⁻¹
  refine ⟨N₀,?_⟩
  intro N hN D r s t hD hs ht hΛ hratio
  have hr : 0 < r := (mul_pos_iff_of_pos_right hs).mp hΛ
  have hst : δ*s ≤ t := (le_div_iff₀ hs).mp ht
  have hδΛ : 0 < (r*s)*δ := mul_pos hΛ hδ
  have hlower : (r*s)*δ ≤ r*t := by nlinarith [mul_le_mul_of_nonneg_left hst hr.le]
  have hrt : 0 < r*t := hδΛ.trans_le hlower
  have hbound : D^2/(r*t) ≤ ((2:ℝ)^N)^(-16*σ) := by
    calc
      _ ≤ D^2/((r*s)*δ) := div_le_div_of_nonneg_left (sq_nonneg _) hδΛ hlower
      _ = δ⁻¹*(D^2/(r*s)) := by ring
      _ ≤ δ⁻¹*((2:ℝ)^N)^(-17*σ) :=
        mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hδ.le)
      _ ≤ ((2:ℝ)^N)^σ*((2:ℝ)^N)^(-17*σ) :=
        mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
      _ = ((2:ℝ)^N)^(-16*σ) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1
        ring
  have hsmall : ((2:ℝ)^N)^(-16*σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by linarith)
  exact ⟨(one_le_pow₀ hD).trans ((div_le_one hrt).mp (hbound.trans hsmall)),hbound⟩
theorem eventual_descriptor_pair_shell_regime {d : ℕ} {σ δ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hδ : 0 < δ)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (L : ℕ) (a v : ℝ), L ≤ N →
      20*σ*(N:ℝ) ≤ v-a → (L:ℝ) ≤ (v-a)/2+σ*(N:ℝ) →
      ∀ (μ ν : Measure (Space d)),
      (∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/(2:ℝ)^(-a)) →
      ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
        1 ≤ descriptorDerivativeScale N σ L ∧
        descriptorDerivativeScale N σ L ≤ ((2:ℝ)^N)^2 ∧
        (0 < r*(2:ℝ)^(-a) ∧
          (descriptorDerivativeScale N σ L)^2 ≤ r*(2:ℝ)^(-a) ∧
          r*(2:ℝ)^(-a) ≤ 4*(2:ℝ)^(v-a)) ∧
        ∀ᵐ z ∂μ.prod ν, 1 ≤ r*dist z.1 z.2 ∧
          (descriptorDerivativeScale N σ L)^2/(r*dist z.1 z.2) ≤ ((2:ℝ)^N)^(-16*σ) := by
  obtain ⟨N₁,hN₁⟩ := eventual_descriptor_source_shell_regime hσ hσ1 Ψ hΨ hsupp
  obtain ⟨N₂,hN₂⟩ := eventually_separated_inverse_frequency hσ hδ
  refine ⟨max N₁ N₂,?_⟩
  intro N hN L a v hLN hq hL μ ν hsep
  filter_upwards [hN₁ N ((le_max_left _ _).trans hN) L a v hLN hq hL] with r hr
  obtain ⟨hD,hDu,hΛ,hDΛ,hΛu,hratio⟩ := hr
  have hΛpos : 0 < r*(2:ℝ)^(-a) := zero_lt_one.trans_le hΛ
  refine ⟨hD,hDu,⟨hΛpos,hDΛ,hΛu⟩,?_⟩
  filter_upwards [hsep] with z hz
  exact hN₂ N ((le_max_right _ _).trans hN) _ r ((2:ℝ)^(-a)) (dist z.1 z.2)
    hD (by positivity) hz hΛpos hratio
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem eventual_scalar_shell_error_budget (T : ℝ) {C W : ℝ}
    (_hC : 0 ≤ C) (hW : 0 ≤ W) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q ε : ℝ, q ≤ N → 0 ≤ ε →
      ε ≤ C*((2:ℝ)^N)^(-((T+2)/2)) →
      2*(2:ℝ)^q*ε^2*W ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed
    (by norm_num : (0:ℝ) < 1) (2*C^2*W)
  refine ⟨N₀,?_⟩
  intro N hN q ε hq hε hbound
  let R : ℝ := (2:ℝ)^N
  have hR : 0 < R := by dsimp [R]; positivity
  have hqR : (2:ℝ)^q ≤ R := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hq
  have hconst : 2*C^2*W ≤ R := by simpa only [Real.rpow_one] using hN₀ N hN
  have he : ε^2 ≤ C^2*R^(-(T+2)) := by
    have hpow := pow_le_pow_left₀ hε hbound 2
    convert hpow using 1
    · rfl
    · rw [mul_pow,← Real.rpow_mul_natCast hR.le]; congr 2; ring
  calc
    _ ≤ 2*R*(C^2*R^(-(T+2)))*W := by gcongr
    _ = (2*C^2*W)*R*R^(-(T+2)) := by ring
    _ ≤ R*R*R^(-(T+2)) := by gcongr
    _ = R^(-T) := by
      rw [← sq,← Real.rpow_two,← Real.rpow_add hR]
      congr 1
      ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open PlanarFalconer (PolicyDescriptor)
 theorem exists_far_data_stationary_band (m K L M : ℕ) (hML : 2*M ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ ∀ B' : ℝ, B ≤ B' →
      ∀ (D : JetStateFarData m B') (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq)
        (w₀ : Sphere (m+3)) (b : ℕ), b ∈ Finset.Icc (D.a+9) (D.h+6) →
      ENNReal.ofReal D.prefactor *
        (∫⁻ z in comparableFarRegion (m+3) D.a D.h ∩ comparableLengthBand (m+3) b,
          ENNReal.ofReal ‖D.stationaryKernel f g w₀ M Ψ z‖ ∂D.originalMeasure) ≤
        D.collisionTerm w₀ (C*(B^K*D.Z⁻¹)^4) b := by
  obtain ⟨B,C,hB,hC,hbound⟩ := exists_jetState_far_band m K L M hML hΨ hs
  refine ⟨B,C,hB,hC,?_⟩
  intro B' hBB D f g w₀ b hb
  have hbr := Finset.mem_Icc.mp hb
  have hfreq := far_band_frequency_mono hbr.2 D.band_scale
  have hh := hbound D.F w₀ D.Q D.unit D.ρ D.profile D.N D.s D.lam D.regular D.N_pos
    D.policy D.σ D.J D.i D.q D.a b D.t (by omega) (by have := D.ht; have := D.tN; omega)
    (by have := D.ht; omega) D.masks (D.child_list b hb) D.separated
    D.Dq D.Dmask D.E D.Z D.Dq_nonneg D.Dmask_one D.Z_pos D.scale_one D.mask_scale
    (D.list_scale_mono hBB) hfreq f g D.X D.Y D.X_length D.Y_length
    (comparableFarRegion (m+3) D.a D.h ∩ comparableLengthBand (m+3) b)
    ((comparableFarRegion_measurable _ _ _).inter (comparableLengthBand_measurable _ _))
    inter_subset_right
  exact hh
 theorem exists_far_data_replacement
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L M : ℕ) (hM : 1 ≤ M) (hML : 2*M+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ ∀ B' : ℝ, B ≤ B' →
      ∀ (D : JetStateFarData m B'), -D.κ*(M:ℝ)+2*(m+3) ≤ -D.loss →
      ∀ (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq) (w₀ : Sphere (m+3))
        (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))),
      z ∈ comparableFarRegion (m+3) D.a D.h →
      ‖D.kernel f g w₀ Ψ z-D.stationaryKernel f g w₀ M Ψ z‖ ≤
        C*(B^K*D.Z⁻¹)^4*((2:ℝ)^D.N)^(-D.loss) := by
  obtain ⟨B,C,hB,hC,hbound⟩ := exists_jetState_original_stationary_power hgnomonic hquadratic
    m K L M hM hML hΨ hpos hs hW hΨW
  refine ⟨B,C,hB,hC,?_⟩
  intro B' hBB D horder f g w₀ z hz
  obtain ⟨hd₁,hd₂⟩ := comparableFarRegion_lower hz
  have hregime (d : ℝ) (hd : farMinimumLength (m+3) D.h ≤ d) :=
    shell_regime_of_lower_distance hs (D.t:ℝ) (2*(D.E+D.Dq)) ((2:ℝ)^D.N) D.κ
      (farMinimumLength (m+3) D.h) d D.minimumLength_pos hd
      (by simpa only [Real.rpow_natCast] using D.shell_one)
      (by simpa only [Real.rpow_natCast] using D.shell_scale)
  simpa only [JetStateFarData.kernel,JetStateFarData.stationaryKernel,Real.rpow_natCast] using
    hbound D.F D.Q D.ρ (fun t => D.profile (t/D.N)) D.N D.σ D.J D.i D.masks D.separated
    D.Dq D.Dmask D.E D.Z D.Dq_nonneg D.Dmask_one D.Z_pos D.scale_one D.mask_scale
    (D.list_scale_mono hBB) f g w₀ D.t ((2:ℝ)^D.N) D.κ D.loss D.base_one D.loss_nonneg horder
    D.scale_upper z (fun r hr => ⟨hregime _ hd₁ r hr,hregime _ hd₂ r hr⟩)
 theorem exists_far_data_noncomparable
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L M q : ℕ) (hM : 1 ≤ M) (hML : 2*M+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B H S : ℝ, 1 ≤ B ∧ 0 ≤ H ∧ 0 ≤ S ∧ ∀ B' : ℝ, B ≤ B' →
      ∀ (D : JetStateFarData m B'), D.loss ≤ D.κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)) →
      -D.κ*(M:ℝ)+2*(m+3) ≤ -D.loss →
      ∀ (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq) (w₀ : Sphere (m+3))
        (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))),
      z ∈ leftNoncomparableFar (m+3) D.a D.h ∪ rightNoncomparableFar (m+3) D.a D.h →
      let C₁ := (B^K*D.Z⁻¹)^2
      let C₂ := ((descriptorJetBound (m+3) K)^K*D.Z⁻¹)^2
      let V := (sphereMeasure (m+3)).real univ
      ‖D.kernel f g w₀ Ψ z‖ ≤
        (H*C₁*C₂*V*(2:ℝ)^q+4*W*S*C₁*(2*(max C₁ C₂*V)+S*C₁))*((2:ℝ)^D.N)^(-D.loss) := by
  obtain ⟨B,H,S,hB,hH,hS,hbound⟩ := exists_jetState_noncomparable_original_pointwise
    hgnomonic hquadratic m K L M q hM hML hΨ hpos hs hW hΨW
  refine ⟨B,H,S,hB,hH,hS,?_⟩
  intro B' hBB D hloss horder f g w₀ z hz
  have apply_bound (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq)
      (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)))
      (hd : farMinimumLength (m+3) D.h ≤ dist z.1.1 z.1.2)
      (hsep : 2*dist z.2.1 z.2.2 ≤ dist z.1.1 z.1.2) :=
    hbound D.F D.F D.Q D.ρ (fun t => D.profile (t/D.N)) D.N D.σ D.J D.i D.masks
      D.separated D.separated D.Dq D.Dmask D.E D.Z D.Z D.Dq_nonneg D.Dmask_one
      D.Z_pos D.Z_pos D.scale_one D.mask_scale (D.list_scale_mono hBB) f g w₀
      D.t ((2:ℝ)^D.N) D.κ D.loss D.base_one D.loss_nonneg hloss horder D.scale_upper z
      (D.minimumLength_pos.trans_le hd) hsep
      (by simpa only [Real.rpow_natCast] using (D.large_scale.trans
        (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2:ℝ)^D.t))))
      (by simpa only [Real.rpow_natCast] using (D.large_frequency.trans
        (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2:ℝ)^D.t))))
      (shell_regime_of_lower_distance hs D.t (2*(D.E+D.Dq)) ((2:ℝ)^D.N) D.κ
        (farMinimumLength (m+3) D.h) _ D.minimumLength_pos hd
        (by simpa only [Real.rpow_natCast] using D.shell_one)
        (by simpa only [Real.rpow_natCast] using D.shell_scale))
  rcases hz with hz | hz
  · exact apply_bound f g z (leftNoncomparableFar_lower hz) hz.2.le
  · have hh := apply_bound g f (z.2,z.1) (rightNoncomparableFar_lower hz) hz.2.le
    simpa only [JetStateFarData.kernel,jetStateOriginalKernel_swap] using hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
 theorem far_integral_assembly (d a h : ℕ)
    (μ : Measure ((Space d × Space d) × (Space d × Space d)))
    (f g : ((Space d × Space d) × (Space d × Space d)) → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hnc : ∀ z ∈ leftNoncomparableFar d a h ∪ rightNoncomparableFar d a h, ‖f z‖ ≤ ε)
    (herr : ∀ z ∈ comparableFarRegion d a h, ‖f z-g z‖ ≤ ε) :
    (∫⁻ z in farDisplacementRegion d a h, ENNReal.ofReal ‖f z‖ ∂μ) ≤
      (∑ b ∈ Finset.Icc (a+9) (h+6),
        ∫⁻ z in comparableFarRegion d a h ∩ comparableLengthBand d b,
          ENNReal.ofReal ‖g z‖ ∂μ) +
      (2+((Finset.Icc (a+9) (h+6)).card:ℝ≥0∞))*ENNReal.ofReal ε*μ univ := by
  have hl : (∫⁻ z in leftNoncomparableFar d a h, ENNReal.ofReal ‖f z‖ ∂μ) ≤
      ENNReal.ofReal ε*μ univ :=
    (lintegral_norm_restrict_le_of_bound μ (leftNoncomparableFar_measurable d a h)
      f (fun z hz => hnc z (Or.inl hz))).trans
      (mul_le_mul' le_rfl (measure_mono (subset_univ _)))
  have hr : (∫⁻ z in rightNoncomparableFar d a h, ENNReal.ofReal ‖f z‖ ∂μ) ≤
      ENNReal.ofReal ε*μ univ :=
    (lintegral_norm_restrict_le_of_bound μ (rightNoncomparableFar_measurable d a h)
      f (fun z hz => hnc z (Or.inr hz))).trans
      (mul_le_mul' le_rfl (measure_mono (subset_univ _)))
  have hb (b : ℕ) :
      (∫⁻ z in comparableFarRegion d a h ∩ comparableLengthBand d b,
        ENNReal.ofReal ‖f z‖ ∂μ) ≤
      (∫⁻ z in comparableFarRegion d a h ∩ comparableLengthBand d b,
        ENNReal.ofReal ‖g z‖ ∂μ) + ENNReal.ofReal ε*μ univ :=
    (lintegral_norm_replacement μ
      ((comparableFarRegion_measurable d a h).inter (comparableLengthBand_measurable d b))
      f g hε (fun z hz => herr z hz.1)).trans
      (add_le_add le_rfl (mul_le_mul' le_rfl (measure_mono (subset_univ _))))
  apply (lintegral_far_split_bands d a h μ (fun z => ENNReal.ofReal ‖f z‖)).trans
  calc
    _ ≤ ENNReal.ofReal ε*μ univ+ENNReal.ofReal ε*μ univ+
        ∑ b ∈ Finset.Icc (a+9) (h+6),
          ((∫⁻ z in comparableFarRegion d a h ∩ comparableLengthBand d b,
            ENNReal.ofReal ‖g z‖ ∂μ)+ENNReal.ofReal ε*μ univ) :=
      add_le_add (add_le_add hl hr) (Finset.sum_le_sum (fun b _ => hb b))
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const,nsmul_eq_mul]
      ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
 theorem exists_far_data_bound
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L M q : ℕ) (hM : 1 ≤ M) (hML : 2*M+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B C Cerr : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ 0 ≤ Cerr ∧
      ∀ (D : JetStateFarData m B), D.loss ≤ D.κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)) →
      -D.κ*(M:ℝ)+2*(m+3) ≤ -D.loss →
      ∀ (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq) (w₀ : Sphere (m+3)),
      ENNReal.ofReal D.prefactor *
        (∫⁻ z in farDisplacementRegion (m+3) D.a D.h,
          ENNReal.ofReal ‖D.kernel f g w₀ Ψ z‖ ∂D.originalMeasure) ≤
        (∑ b ∈ Finset.Icc (D.a+9) (D.h+6), D.collisionTerm w₀ (C*(B^K*D.Z⁻¹)^4) b) +
        ENNReal.ofReal D.prefactor *
          (2+((Finset.Icc (D.a+9) (D.h+6)).card:ℝ≥0∞)) *
          ENNReal.ofReal (Cerr*(B^K*D.Z⁻¹)^4*((2:ℝ)^D.N)^(-D.loss))*D.originalMeasure univ := by
  obtain ⟨B₁,C₁,hB₁,hC₁,hstationary⟩ := exists_far_data_stationary_band m K L M (by omega) hΨ hs
  obtain ⟨B₂,C₂,hB₂,hC₂,hreplace⟩ := exists_far_data_replacement hgnomonic hquadratic
    m K L M hM hML hΨ.continuous.measurable hpos hs hW hΨW
  obtain ⟨B₃,H,S,hB₃,hH,hS,hnoncomp⟩ := exists_far_data_noncomparable hgnomonic hquadratic
    m K L M q hM hML hΨ hpos hs hW hΨW
  let B := max (max B₁ B₂) (max B₃ (descriptorJetBound (m+3) K))
  let V := (sphereMeasure (m+3)).real univ
  let Cnc := H*V*(2:ℝ)^q+4*W*S*(2*V+S)
  let Cerr := max Cnc C₂
  have hB₁B : B₁ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB₂B : B₂ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB₃B : B₃ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBB : descriptorJetBound (m+3) K ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hCnc : 0 ≤ Cnc := by dsimp [Cnc,V]; positivity
  have hCerr : 0 ≤ Cerr := hCnc.trans (le_max_left _ _)
  refine ⟨B,C₁,Cerr,hB₁.trans hB₁B,hC₁,hCerr,?_⟩
  intro D hloss horder f g w₀
  let ε := Cerr*(B^K*D.Z⁻¹)^4*((2:ℝ)^D.N)^(-D.loss)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hnc : ∀ z ∈ leftNoncomparableFar (m+3) D.a D.h ∪
      rightNoncomparableFar (m+3) D.a D.h, ‖D.kernel f g w₀ Ψ z‖ ≤ ε := by
    intro z hz
    have ht := hnoncomp B hB₃B D hloss horder f g w₀ z hz
    have hc := noncomparable_coefficient_common hH hW hS
      (show 0 ≤ V from measureReal_nonneg)
      (sq_nonneg (B₃^K*D.Z⁻¹)) (sq_nonneg ((descriptorJetBound (m+3) K)^K*D.Z⁻¹))
      (sq_nonneg (B^K*D.Z⁻¹)) (show 0 ≤ (2:ℝ)^q by positivity)
      (normalized_jet_bound_mono (zero_le_one.trans hB₃) hB₃B D.Z_pos K 2)
      (normalized_jet_bound_mono (zero_le_one.trans (descriptorJetBound_one_le _ _)) hBB D.Z_pos K 2)
    have hc' := hc.trans_eq (show
        (H*V*(2:ℝ)^q+4*W*S*(2*V+S))*((B^K*D.Z⁻¹)^2)^2 =
          Cnc*(B^K*D.Z⁻¹)^4 by dsimp [Cnc]; ring)
    exact ht.trans ((mul_le_mul_of_nonneg_right hc' (by positivity)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left Cnc C₂) (by positivity)) (by positivity)))
  have herr : ∀ z ∈ comparableFarRegion (m+3) D.a D.h,
      ‖D.kernel f g w₀ Ψ z-D.stationaryKernel f g w₀ M Ψ z‖ ≤ ε := by
    intro z hz
    apply (hreplace B hB₂B D horder f g w₀ z hz).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (le_max_right Cnc C₂)
      (normalized_jet_bound_mono (zero_le_one.trans hB₂) hB₂B D.Z_pos K 4)
      (by positivity) hCerr
  have hsband (b : ℕ) (hb : b ∈ Finset.Icc (D.a+9) (D.h+6)) :
      ENNReal.ofReal D.prefactor *
        (∫⁻ z in comparableFarRegion (m+3) D.a D.h ∩ comparableLengthBand (m+3) b,
          ENNReal.ofReal ‖D.stationaryKernel f g w₀ M Ψ z‖ ∂D.originalMeasure) ≤
        D.collisionTerm w₀ (C₁*(B^K*D.Z⁻¹)^4) b :=
    (hstationary B hB₁B D f g w₀ b hb).trans
      (D.collisionTerm_mono w₀
        (mul_le_mul_of_nonneg_left (normalized_jet_bound_mono (zero_le_one.trans hB₁)
          hB₁B D.Z_pos K 4) hC₁) b)
  have hf := far_integral_assembly (m+3) D.a D.h D.originalMeasure
    (D.kernel f g w₀ Ψ) (D.stationaryKernel f g w₀ M Ψ) hε hnc herr
  apply (mul_le_mul' (le_refl (ENNReal.ofReal D.prefactor)) hf).trans
  rw [mul_add,Finset.mul_sum]
  apply add_le_add
  · exact Finset.sum_le_sum hsband
  · exact le_of_eq (by dsimp [ε]; ring)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace JetStateFarData
variable {m : ℕ} {B : ℝ}
end JetStateFarData
 theorem exists_far_angular_step
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L M q : ℕ) (hM : 1 ≤ M) (hML : 2*M+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B C Cerr : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ 0 ≤ Cerr ∧
      ∀ (D : JetStateFarData m B), D.loss ≤ D.κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)) →
      -D.κ*(M:ℝ)+2*(m+3) ≤ -D.loss →
      ∀ (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq) (w₀ : Sphere (m+3)),
      ENNReal.ofReal (D.energy f g Ψ) ≤ ENNReal.ofReal (D.nearBound K L Ψ) +
        (∑ b ∈ Finset.Icc (D.a+9) (D.h+6), D.collisionTerm w₀ (C*(B^K*D.Z⁻¹)^4) b) +
        ENNReal.ofReal D.prefactor *
          (2+((Finset.Icc (D.a+9) (D.h+6)).card:ℝ≥0∞)) *
          ENNReal.ofReal (Cerr*(B^K*D.Z⁻¹)^4*((2:ℝ)^D.N)^(-D.loss))*D.originalMeasure univ := by
  obtain ⟨B,C,Cerr,hB,hC,hCerr,hfar⟩ := exists_far_data_bound hgnomonic hquadratic
    m K L M q hM hML hΨ hpos hs hW hΨW
  refine ⟨B,C,Cerr,hB,hC,hCerr,?_⟩
  intro D hloss horder f g w₀
  let := D.regular.probability
  have htail (s : ℝ) (hs4 : 4 < s) : Ψ s = 0 := by
    by_contra hn
    have hh := (hs s hn).2
    linarith
  let := PlanarFalconer.sourceAngularShellMeasure_finite (D.t:ℝ) Ψ hW hΨW htail
  have hnear := profile_near_jetState D.Q D.unit D.ρ D.regular D.N_pos D.σ D.J D.i
    D.masks D.separated D.Z_pos D.ah (show D.h ≤ D.N by have := D.ht; have := D.tN; omega)
    D.X D.Y D.X_length D.Y_length D.t Ψ f g
  have hfull := jetState_energy_near_original_far f g w₀ D.Q D.unit D.ρ D.profile D.N D.σ
    D.J D.i D.masks D.separated D.separated D.Z_pos D.ah D.X D.Y D.X_length D.Y_length D.t Ψ
  have he := hfull.trans (add_le_add (ENNReal.ofReal_le_ofReal hnear)
    (hfar D hloss horder f g w₀))
  simpa only [JetStateFarData.energy,JetStateFarData.nearBound,JetStateFarData.prefactor,
    JetStateFarData.originalMeasure,JetStateFarData.kernel,add_assoc,Nat.reduceAdd] using he
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace JetStateFarData
variable {m : ℕ} {B : ℝ}
theorem envelope_le_of_energy_le (D : JetStateFarData m B) (K L : ℕ) (Ψ : ℝ → ℝ)
    {H : ℝ≥0∞} (h : ∀ f g : DescriptorJetSymbol (m+1) K L D.F D.Dq,
      ENNReal.ofReal (D.energy f g Ψ) ≤ H) : ENNReal.ofReal (D.envelope K L Ψ) ≤ H := by
  by_cases htop : H = ⊤
  · simp only [htop,le_top]
  apply ENNReal.ofReal_le_of_le_toReal
  apply csSup_le (show (jetStateValues (m+1) K L D.Dq D.F D.F D.Q D.ρ
      (fun t => D.profile (t/D.N)) D.N D.σ D.J D.i D.masks D.Z
      (D.ρ.restrict (D.Q.descendant D.X).carrier) (D.ρ.restrict (D.Q.descendant D.Y).carrier)
      (profileModelMass D.profile D.N D.a) (profileModelMass D.profile D.N D.a)
      D.a D.t Ψ).Nonempty from ⟨0,Or.inl rfl⟩)
  intro r hr
  rcases hr with rfl | ⟨f,g,rfl⟩
  · exact ENNReal.toReal_nonneg
  · exact (ENNReal.ofReal_le_iff_le_toReal htop).mp (h f g)
end JetStateFarData
theorem exists_far_envelope_step
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L M q : ℕ) (hM : 1 ≤ M) (hML : 2*M+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B C Cerr : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ 0 ≤ Cerr ∧
      ∀ (D : JetStateFarData m B), D.loss ≤ D.κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)) →
      -D.κ*(M:ℝ)+2*(m+3) ≤ -D.loss → ∀ w₀ : Sphere (m+3),
      ENNReal.ofReal (D.envelope K L Ψ) ≤ ENNReal.ofReal (D.nearBound K L Ψ) +
        (∑ b ∈ Finset.Icc (D.a+9) (D.h+6), D.collisionTerm w₀ (C*(B^K*D.Z⁻¹)^4) b) +
        D.farError K Cerr := by
  obtain ⟨B,C,Cerr,hB,hC,hCerr,hstep⟩ := exists_far_angular_step hgnomonic hquadratic
    m K L M q hM hML hΨ hpos hs hW hΨW
  refine ⟨B,C,Cerr,hB,hC,hCerr,?_⟩
  intro D hloss horder w₀
  apply D.envelope_le_of_energy_le
  intro f g
  exact hstep D hloss horder f g w₀
namespace PolicyJetData
variable {m : ℕ}
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open NormedSpace
variable {d m : ℕ}
theorem slicePointCoordinates_continuous (V : Submodule ℝ (Space d))
    (hm : Module.finrank ℝ V = m) : Continuous (slicePointCoordinates V hm) :=
  (sliceCoordinates V hm).continuous.comp V.orthogonalProjectionOnto.continuous
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n : ℕ}
theorem gaussian_lower_volume_bounded (S : Set (Space n)) (hS : MeasurableSet S)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x ∈ S, ‖x‖ ≤ B) :
    ENNReal.ofReal (gaussianVolumeNormalization n*Real.exp (-(1/2:ℝ)*B^2))*volume S ≤
      stdGaussian (Space n) S := by
  rw [← normalizedGaussianLebesgue_eq_standard,normalizedGaussianLebesgue,
    Measure.smul_apply,smul_eq_mul,gaussianLebesgue,withDensity_apply _ hS,
    ENNReal.ofReal_mul (by unfold gaussianVolumeNormalization; positivity)]
  rw [mul_assoc]
  apply mul_le_mul_right
  rw [← setLIntegral_const]
  apply setLIntegral_mono' hS
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hh := hbound x hx
  nlinarith [norm_nonneg x]
theorem coordinateSlabBox_measurable (c : Space (n+1)) (r ρ : ℝ) :
    MeasurableSet (coordinateSlabBox c r ρ) := by
  simp only [coordinateSlabBox,ofPred_and,ofPred_forall]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const))
theorem coordinateSlabBox_volume (c : Space (n+1)) {r ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    volume (coordinateSlabBox c r ρ) = ENNReal.ofReal ((2*r)*(2*ρ)^n) := by
  rw [← (PiLp.volume_preserving_toLp (Fin (n+1))).measure_preimage
    (coordinateSlabBox_measurable c r ρ).nullMeasurableSet]
  have he : (@WithLp.toLp 2 (Fin (n+1) → ℝ)) ⁻¹' coordinateSlabBox c r ρ =
      Set.pi univ (Fin.cases (Icc (-r) r)
        (fun i : Fin n => Icc (c i.succ-ρ) (c i.succ+ρ))) := by
    ext x
    simp only [mem_preimage,coordinateSlabBox,mem_ofPred_eq,mem_pi,mem_univ,true_implies,
      Fin.forall_fin_succ,Fin.cases_zero,Fin.cases_succ,mem_Icc,abs_le]
    constructor
    · rintro ⟨hx,ht⟩
      exact ⟨hx,fun i => by have hh := ht i; constructor <;> linarith [hh.1,hh.2]⟩
    · rintro ⟨hx,ht⟩
      exact ⟨hx,fun i => by have hh := ht i; constructor <;> linarith [hh.1,hh.2]⟩
  rw [he,volume_pi_pi,Fin.prod_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,Real.volume_Icc,sub_neg_eq_add,
    ← two_mul,show ∀ a : ℝ, a+ρ-(a-ρ) = 2*ρ by intro a; ring,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*ρ),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r)]
theorem coordinateSlabBox_distance (c : Space (n+1)) {r ρ : ℝ}
    (hrρ : r ≤ ρ) (hc : |c 0| ≤ ρ) {x : Space (n+1)}
    (hx : x ∈ coordinateSlabBox c r ρ) : ‖x-c‖ ≤ (n+1:ℝ)*(2*ρ) := by
  rw [show (n+1:ℝ) = ((n+1:ℕ):ℝ) by norm_cast]
  apply coordinate_norm_le_card_mul
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change |x 0-c 0| ≤ 2*ρ
    calc
      _ ≤ |x 0|+|c 0| := abs_sub _ _
      _ ≤ 2*ρ := by linarith [hx.1]
  · change |x j.succ-c j.succ| ≤ 2*ρ
    have hnonneg : 0 ≤ ρ := (abs_nonneg _).trans hc
    exact (hx.2 j).trans (by linarith)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n : ℕ}
theorem gaussianLocalBandConstant_pos {ρ : ℝ} (hρ : 0 < ρ) :
    0 < gaussianLocalBandConstant n ρ := by
  unfold gaussianLocalBandConstant gaussianVolumeNormalization
  positivity
theorem gaussian_local_band_lower {w b : Space (n+1)}
    (hw : ‖w‖ = 1) (hb : ‖b‖ ≤ 1) {r ρ : ℝ}
    (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hρ : 0 ≤ ρ)
    (hwb : |inner ℝ w b| ≤ ρ) :
    ENNReal.ofReal (gaussianLocalBandConstant n ρ*r) ≤
      stdGaussian (Space (n+1))
        {x | ‖x-b‖ ≤ (n+1:ℝ)*(2*ρ) ∧ |inner ℝ w x| ≤ r} := by
  let u : Space (n+1) := EuclideanSpace.basisFun (Fin (n+1)) ℝ 0
  let e : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1) := (ℝ ∙ (u-w))ᗮ.reflection
  have he : e u = w := Submodule.reflection_sub
    (((EuclideanSpace.basisFun (Fin (n+1)) ℝ).norm_eq_one 0).trans hw.symm)
  let c := e.symm b
  have hc : |c 0| ≤ ρ := by
    have hi : c 0 = inner ℝ w b := by
      rw [← he,← e.apply_symm_apply b,e.inner_map_map]
      exact (EuclideanSpace.basisFun_inner (Fin (n+1)) ℝ _ 0).symm
    rwa [hi]
  have hn (x : Space (n+1)) (hx : x ∈ coordinateSlabBox c r ρ) :
      ‖x‖ ≤ 1+(n+1:ℝ)*(2*ρ) := by
    calc
      _ ≤ ‖x-c‖+‖c‖ := by simpa only [sub_add_cancel] using norm_add_le (x-c) c
      _ ≤ (n+1:ℝ)*(2*ρ)+1 := add_le_add (coordinateSlabBox_distance c hrρ hc hx)
        (by simpa only [c,e.symm.norm_map] using hb)
      _ = _ := by ring
  have hl := gaussian_lower_volume_bounded (coordinateSlabBox c r ρ)
    (coordinateSlabBox_measurable c r ρ) (by positivity) hn
  rw [coordinateSlabBox_volume c hr hρ,← ENNReal.ofReal_mul
    (by unfold gaussianVolumeNormalization; positivity)] at hl
  have hl' : ENNReal.ofReal (gaussianLocalBandConstant n ρ*r) ≤
      stdGaussian (Space (n+1)) (coordinateSlabBox c r ρ) := by
    convert hl using 1
    unfold gaussianLocalBandConstant
    congr 1
    ring
  let T : Set (Space (n+1)) :=
    {x | ‖x-b‖ ≤ (n+1:ℝ)*(2*ρ) ∧ |inner ℝ w x| ≤ r}
  have hT : MeasurableSet T := by
    simp only [T,ofPred_and]
    apply MeasurableSet.inter
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact measurableSet_le (by fun_prop) measurable_const
  have hs : coordinateSlabBox c r ρ ⊆ e ⁻¹' T := by
    intro x hx
    constructor
    · rw [← e.apply_symm_apply b,← e.map_sub,e.norm_map]
      exact coordinateSlabBox_distance c hrρ hc hx
    · rw [← he,e.inner_map_map]
      simpa only [u,EuclideanSpace.basisFun_inner] using hx.1
  calc
    _ ≤ stdGaussian (Space (n+1)) (coordinateSlabBox c r ρ) := hl'
    _ ≤ stdGaussian (Space (n+1)) (e ⁻¹' T) := measure_mono hs
    _ = stdGaussian (Space (n+1)) T := by
      rw [← Measure.map_apply e.continuous.measurable hT,stdGaussian_map]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d h : ℕ}
theorem linearMap_orthogonal_kernel_projection (L : Space d →L[ℝ] Space h) (x : Space d) :
    L (L.kerᗮ.starProjection x) = L x := by
  rw [Submodule.starProjection_orthogonal_val,map_sub]
  have hz : L (L.ker.starProjection x) = 0 := (L.ker.orthogonalProjectionOnto x).property
  rw [hz,sub_zero]
theorem gaussian_direction_band_kernel_distance (A : Fin h → Space d)
    {K r : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    {w : Sphere d} (hw : w ∈ gaussianDirectionBand A r) :
    ‖(gaussianRowMap A).kerᗮ.starProjection (w:Space d)‖ ≤ K*((h:ℝ)*r) := by
  exact (hbound w).trans (mul_le_mul_of_nonneg_left (gaussianRowMap_norm_le_of_bands A w hw) hK)
theorem gaussian_point_band_kernel_difference (A : Fin h → Space d) (z : Space h)
    {K r : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    {x y : Space d} (hx : x ∈ gaussianPointBand A z r) (hy : y ∈ gaussianPointBand A z r) :
    ‖(gaussianRowMap A).kerᗮ.starProjection (x-y)‖ ≤ K*((h:ℝ)*(2*r)) :=
  (hbound (x-y)).trans (mul_le_mul_of_nonneg_left
    (gaussianRowMap_norm_le_of_bands A (x-y) (gaussianPointBand_pair_difference A z hx hy)) hK)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d h : ℕ}
theorem gaussianRowMap_adjoint_apply (A : Fin h → Space d) (a : Space h) :
    (gaussianRowMap A).adjoint a = ∑ i, a i • A i := by
  calc
    _ = (gaussianRowMap A).adjoint
        (∑ i, a i • EuclideanSpace.basisFun (Fin h) ℝ i) := by
      congr 1
      exact (EuclideanSpace.basisFun (Fin h) ℝ).sum_repr a |>.symm
    _ = _ := by simp only [map_sum,map_smul,gaussianRowMap_adjoint_basis]
theorem row_adjoint_near_isometry (A : Fin h → Space d)
    (e : Space h →ₗᵢ[ℝ] Space d) {ε : ℝ}
    (hA : ∀ i, ‖A i-e (EuclideanSpace.basisFun (Fin h) ℝ i)‖ ≤ ε)
    (a : Space h) :
    ‖(gaussianRowMap A).adjoint a-e a‖ ≤ (h:ℝ)*ε*‖a‖ := by
  have he : e a = ∑ i, a i • e (EuclideanSpace.basisFun (Fin h) ℝ i) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin h) ℝ).sum_repr a]
    simp only [map_sum,map_smul]
    rfl
  rw [gaussianRowMap_adjoint_apply,he,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin h, ‖a i • A i-a i • e (EuclideanSpace.basisFun (Fin h) ℝ i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin h, ‖a‖*ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [← smul_sub,norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le a i) (hA i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring
theorem row_adjoint_lower_near_isometry (A : Fin h → Space d)
    (e : Space h →ₗᵢ[ℝ] Space d) {ε : ℝ}
    (hA : ∀ i, ‖A i-e (EuclideanSpace.basisFun (Fin h) ℝ i)‖ ≤ ε)
    (hε : (h:ℝ)*ε ≤ 1/2) (a : Space h) :
    ‖a‖ ≤ 2*‖(gaussianRowMap A).adjoint a‖ := by
  have h1 := row_adjoint_near_isometry A e hA a
  have h2 := norm_sub_norm_le (e a) ((gaussianRowMap A).adjoint a)
  rw [e.norm_map,norm_sub_rev] at h2
  have h3 := mul_le_mul_of_nonneg_right hε (norm_nonneg a)
  nlinarith
theorem kernel_projection_bound_of_adjoint_lower (L : Space d →L[ℝ] Space h)
    {K : ℝ} (hK : 0 ≤ K) (hL : ∀ a : Space h, ‖a‖ ≤ K*‖L.adjoint a‖)
    (x : Space d) : ‖L.kerᗮ.starProjection x‖ ≤ K*‖L x‖ := by
  let y := L.kerᗮ.starProjection x
  have hy : y ∈ L.kerᗮ := L.kerᗮ.starProjection_apply_mem x
  have hr : y ∈ L.adjoint.range := by
    rw [← ContinuousLinearMap.adjoint_toLinearMap,← LinearMap.orthogonal_ker]
    exact hy
  obtain ⟨a,ha⟩ := hr
  change L.adjoint a = y at ha
  have hnorm : ‖y‖^2 ≤ ‖a‖*‖L x‖ := by
    calc
      _ = inner ℝ y y := (real_inner_self_eq_norm_sq y).symm
      _ = inner ℝ (L.adjoint a) y := by rw [ha]
      _ = inner ℝ a (L y) := ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = inner ℝ a (L x) := congrArg (inner ℝ a)
        (linearMap_orthogonal_kernel_projection L x)
      _ ≤ _ := real_inner_le_norm _ _
  have hla := hL a
  rw [ha] at hla
  have hh := mul_le_mul_of_nonneg_right hla (norm_nonneg (L x))
  by_cases hz : ‖y‖ = 0
  · change ‖y‖ ≤ _
    rw [hz]
    exact mul_nonneg hK (norm_nonneg _)
  · have hp : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    change ‖y‖ ≤ _
    nlinarith
theorem row_kernel_projection_bound (A : Fin h → Space d)
    (e : Space h →ₗᵢ[ℝ] Space d) {ε : ℝ}
    (hA : ∀ i, ‖A i-e (EuclideanSpace.basisFun (Fin h) ℝ i)‖ ≤ ε)
    (hε : (h:ℝ)*ε ≤ 1/2) (x : Space d) :
    ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ 2*‖gaussianRowMap A x‖ :=
  kernel_projection_bound_of_adjoint_lower _ (by norm_num)
    (row_adjoint_lower_near_isometry A e hA hε) x
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
variable {d h : ℕ}
theorem adjoint_injective_of_lower (L : Space d →L[ℝ] Space h)
    {K : ℝ} (hL : ∀ a : Space h, ‖a‖ ≤ K*‖L.adjoint a‖) :
    Function.Injective L.adjoint := by
  apply LinearMap.ker_eq_bot.mp
  apply (LinearMap.ker_eq_bot').mpr
  intro a ha
  change L.adjoint a = 0 at ha
  have hn := hL a
  rw [ha,norm_zero,mul_zero] at hn
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
theorem kernel_finrank_of_adjoint_lower (L : Space d →L[ℝ] Space h)
    {K : ℝ} (hL : ∀ a : Space h, ‖a‖ ≤ K*‖L.adjoint a‖) :
    Module.finrank ℝ L.ker = d-h := by
  have hr := LinearMap.finrank_range_of_inj (adjoint_injective_of_lower L hL)
  have ha := LinearMap.finrank_range_adjoint L.toLinearMap
  rw [ContinuousLinearMap.adjoint_toLinearMap] at ha
  have hn := L.toLinearMap.finrank_range_add_finrank_ker
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hr hn
  omega
theorem row_kernel_finrank (A : Fin h → Space d)
    (e : Space h →ₗᵢ[ℝ] Space d) {ε : ℝ}
    (hA : ∀ i, ‖A i-e (EuclideanSpace.basisFun (Fin h) ℝ i)‖ ≤ ε)
    (hε : (h:ℝ)*ε ≤ 1/2) :
    Module.finrank ℝ (gaussianRowMap A).ker = d-h :=
  kernel_finrank_of_adjoint_lower _ (row_adjoint_lower_near_isometry A e hA hε)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
theorem gaussianRowNeighborhood_measurable (B : Fin h → Space (n+1)) (ε : ℝ) :
    MeasurableSet (gaussianRowNeighborhood B ε) := by
  simp only [gaussianRowNeighborhood,ofPred_forall]
  exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
theorem gaussianRows_controlled_band_lower (B : Fin h → Space (n+1))
    (hB : ∀ i, ‖B i‖ ≤ 1) {w : Space (n+1)} (hw : ‖w‖ = 1)
    {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hρ : 0 ≤ ρ)
    (hwB : ∀ i, |inner ℝ w (B i)| ≤ ρ) :
    ENNReal.ofReal ((gaussianLocalBandConstant n ρ*r)^h) ≤
      gaussianRows (n+1) h ({A | ∀ i, |inner ℝ w (A i)| ≤ r} ∩
        gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))) := by
  have he : {A : Fin h → Space (n+1) | ∀ i, |inner ℝ w (A i)| ≤ r} ∩
      gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ)) =
      Set.pi univ (fun i => {x | ‖x-B i‖ ≤ (n+1:ℝ)*(2*ρ) ∧ |inner ℝ w x| ≤ r}) := by
    ext A
    simp only [mem_inter_iff,mem_ofPred_eq,gaussianRowNeighborhood,mem_pi,mem_univ,true_implies]
    constructor
    · rintro ⟨ha,hb⟩ i
      exact ⟨hb i,ha i⟩
    · intro ha
      exact ⟨fun i => (ha i).2,fun i => (ha i).1⟩
  rw [he,gaussianRows,Measure.pi_pi]
  calc
    _ = ∏ _ : Fin h, ENNReal.ofReal (gaussianLocalBandConstant n ρ*r) := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← ENNReal.ofReal_pow]
      unfold gaussianLocalBandConstant gaussianVolumeNormalization
      positivity
    _ ≤ _ := Finset.prod_le_prod' (fun i _ => gaussian_local_band_lower hw (hB i) hr hrρ hρ (hwB i))
theorem direction_band_first_moment {d : ℕ}
    (γ : Measure (Fin h → Space d)) [SFinite γ]
    (ν : Measure (Sphere d)) [SFinite ν] (r : ℝ) :
    (∫⁻ A : Fin h → Space d, ν (gaussianDirectionBand A r) ∂γ) =
      ∫⁻ w : Sphere d, γ {A | ∀ i, |inner ℝ (w:Space d) (A i)| ≤ r} ∂ν := by
  let S : Set ((Fin h → Space d) × Sphere d) :=
    {p | ∀ i, |inner ℝ (p.2:Space d) (p.1 i)| ≤ r}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall]
    exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
  exact (Measure.prod_apply hS).symm.trans (Measure.prod_apply_symm hS)
theorem gaussian_controlled_direction_mean_lower (B : Fin h → Space (n+1))
    (hB : ∀ i, ‖B i‖ ≤ 1) (ν : Measure (Sphere (n+1))) [SFinite ν]
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (hρ : 0 ≤ ρ)
    (hwB : ∀ᵐ (w : Sphere (n+1)) ∂ν, ∀ i, |inner ℝ (w:Space (n+1)) (B i)| ≤ ρ) :
    ENNReal.ofReal (gaussianLocalBandConstant n ρ^h)*ν univ ≤
      ∫⁻ A : Fin h → Space (n+1), gaussianDirectionMass ν r A
        ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))) := by
  simp only [gaussianDirectionMass]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,direction_band_first_moment]
  have hl : ENNReal.ofReal ((gaussianLocalBandConstant n ρ*r)^h)*ν univ ≤
      ∫⁻ w : Sphere (n+1), ((gaussianRows (n+1) h).restrict
        (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))))
        {A | ∀ i, |inner ℝ (w:Space (n+1)) (A i)| ≤ r} ∂ν := by
    rw [← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hwB] with w hw
    rw [Measure.restrict_apply]
    · exact gaussianRows_controlled_band_lower B hB (sphere_norm w) hr.le hrρ hρ hw
    · simp only [ofPred_forall]
      exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
  calc
    _ = ENNReal.ofReal (r^(-(h:ℝ)))*
        (ENNReal.ofReal ((gaussianLocalBandConstant n ρ*r)^h)*ν univ) := by
      rw [← mul_assoc,gaussian_band_normalization hr]
      unfold gaussianLocalBandConstant gaussianVolumeNormalization
      positivity
    _ ≤ _ := mul_le_mul_right hl _
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussianPointBand_pair_parameter_bound (A : Fin h → Space d) (x y : Space d)
    {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Space h)) {z | x ∈ gaussianPointBand A z r ∧ y ∈ gaussianPointBand A z r} ≤
      if ∀ i, |inner ℝ (x-y) (A i)| ≤ 2*r then ENNReal.ofReal ((2*r)^h) else 0 := by
  split_ifs with hh
  · exact (measure_mono (fun _ hz => hz.1)).trans_eq (gaussianPointBand_parameter_measure A x hr)
  · have he : {z : Space h | x ∈ gaussianPointBand A z r ∧ y ∈ gaussianPointBand A z r} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hh (gaussianPointBand_pair_difference A z hz.1 hz.2)
    rw [he,measure_empty]
theorem gaussianPointBand_pair_average (x y : Space d) {r : ℝ} (hr : 0 ≤ r) :
    ((gaussianRows d h).prod (volume : Measure (Space h)))
      {p | x ∈ gaussianPointBand p.1 p.2 r ∧ y ∈ gaussianPointBand p.1 p.2 r} ≤
      ENNReal.ofReal ((2*r)^h)*gaussianRows d h {A | ∀ i, |inner ℝ (x-y) (A i)| ≤ 2*r} := by
  let D : Set (Fin h → Space d) := {A | ∀ i, |inner ℝ (x-y) (A i)| ≤ 2*r}
  have hD : MeasurableSet D := by
    simp only [D,ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  have hS : MeasurableSet {p : (Fin h → Space d) × Space h |
      x ∈ gaussianPointBand p.1 p.2 r ∧ y ∈ gaussianPointBand p.1 p.2 r} := by
    change MeasurableSet {p : (Fin h → Space d) × Space h |
      (∀ i, |inner ℝ x (p.1 i)-p.2 i| ≤ r) ∧ (∀ i, |inner ℝ y (p.1 i)-p.2 i| ≤ r)}
    simp only [ofPred_and,ofPred_forall]
    apply MeasurableSet.inter <;> apply MeasurableSet.iInter <;> intro i <;>
      exact measurableSet_le (by fun_prop) measurable_const
  rw [Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ A, D.indicator (fun _ => ENNReal.ofReal ((2*r)^h)) A ∂gaussianRows d h := by
      apply lintegral_mono
      intro A
      change (volume : Measure (Space h))
        {z | x ∈ gaussianPointBand A z r ∧ y ∈ gaussianPointBand A z r} ≤ _
      simpa only [D,indicator_apply,mem_ofPred_eq] using gaussianPointBand_pair_parameter_bound A x y hr
    _ = _ := lintegral_indicator_const hD _
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_point_pair_kernel (x y : Space d) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((2*r)^h)*gaussianRows d h
      {A | ∀ i, |inner ℝ (x-y) (A i)| ≤ 2*r} ≤
      ENNReal.ofReal ((4*gaussianVectorBandConstant*r^2/(dist x y+r))^h) := by
  have hC := gaussianVectorBandConstant_pos
  calc
    _ ≤ ENNReal.ofReal ((2*r)^h)*
        ENNReal.ofReal ((gaussianVectorBandConstant*(2*r)/(‖x-y‖+2*r))^h) :=
      mul_le_mul_right (gaussianRows_vector_band (x-y) (by positivity)) _
    _ = ENNReal.ofReal ((4*gaussianVectorBandConstant*r^2/(dist x y+2*r))^h) := by
      rw [← ENNReal.ofReal_mul (by positivity),← mul_pow]
      congr 2
      rw [dist_eq_norm]
      field_simp
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussianPointSliceMeasure_univ (μ : Measure (Space d))
    (A : Fin h → Space d) (z : Space h) (r : ℝ) :
    gaussianPointSliceMeasure μ A z r univ = gaussianPointMass μ r (A,z) := by
  simp [gaussianPointSliceMeasure,gaussianPointMass,Measure.smul_apply]
theorem gaussianPointMass_measurable (μ : Measure (Space d)) [SFinite μ] (r : ℝ) :
    Measurable (gaussianPointMass (h := h) μ r) := by
  apply Measurable.const_mul
  let S : Set (((Fin h → Space d) × Space h) × Space d) :=
    {p | p.2 ∈ gaussianPointBand p.1.1 p.1.2 r}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : ((Fin h → Space d) × Space h) × Space d |
      ∀ i, |inner ℝ p.2 (p.1.1 i)-p.1.2 i| ≤ r}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  exact measurable_measure_prodMk_left hS
theorem gaussianPointMass_integrated (μ : Measure (Space d)) [SFinite μ]
    (A : Fin h → Space d) {r : ℝ} (hr : 0 < r) :
    (∫⁻ z : Space h, gaussianPointMass μ r (A,z)) = ENNReal.ofReal ((2:ℝ)^h)*μ univ := by
  simp only [gaussianPointMass]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,gaussianPointBand_integrated_mass μ A hr.le,
    ← mul_assoc,gaussian_band_normalization hr (by norm_num : (0:ℝ) ≤ 2)]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussianPointSlice_close_identity (μ : Measure (Space d)) [SFinite μ]
    (p : (Fin h → Space d) × Space h) (r ρ : ℝ) :
    ((gaussianPointSliceMeasure μ p.1 p.2 r).prod (gaussianPointSliceMeasure μ p.1 p.2 r))
        {z | dist z.1 z.2 < ρ} =
      (ENNReal.ofReal (r^(-(h:ℝ))))^2*gaussianPointCloseMass μ p r ρ := by
  have hD : MeasurableSet {z : Space d × Space d | dist z.1 z.2 < ρ} :=
    measurableSet_lt (by fun_prop) measurable_const
  simp only [gaussianPointSliceMeasure,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.smul_apply,smul_eq_mul,Measure.prod_restrict,Measure.restrict_apply hD,
    gaussianPointCloseMass,pow_two,mul_assoc]
theorem gaussian_point_close_average (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {r : ℝ} (hr : 0 ≤ r) (ρ : ℝ) :
    (∫⁻ p : (Fin h → Space d) × Space h, gaussianPointCloseMass μ p r ρ
      ∂(gaussianRows d h).prod volume) ≤
      ∫⁻ z in {z : Space d × Space d | dist z.1 z.2 < ρ}, ENNReal.ofReal ((2*r)^h)*
        gaussianRows d h {A | ∀ i, |inner ℝ (z.1-z.2) (A i)| ≤ 2*r} ∂μ.prod μ := by
  let D : Set (Space d × Space d) := {z | dist z.1 z.2 < ρ}
  let S : Set (((Fin h → Space d) × Space h) × (Space d × Space d)) :=
    {p | p.2.1 ∈ gaussianPointBand p.1.1 p.1.2 r ∧ p.2.2 ∈ gaussianPointBand p.1.1 p.1.2 r}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : ((Fin h → Space d) × Space h) × (Space d × Space d) |
      (∀ i, |inner ℝ p.2.1 (p.1.1 i)-p.1.2 i| ≤ r) ∧
      (∀ i, |inner ℝ p.2.2 (p.1.1 i)-p.1.2 i| ≤ r)}
    simp only [ofPred_and,ofPred_forall]
    apply MeasurableSet.inter <;> apply MeasurableSet.iInter <;> intro i <;>
      exact measurableSet_le (by fun_prop) measurable_const
  have hsection (p : (Fin h → Space d) × Space h) : Prod.mk p ⁻¹' S =
      (gaussianPointBand p.1 p.2 r) ×ˢ (gaussianPointBand p.1 p.2 r) := rfl
  calc
    _ = ∫⁻ p : (Fin h → Space d) × Space h, ((μ.prod μ).restrict D) (Prod.mk p ⁻¹' S)
        ∂(gaussianRows d h).prod volume := by
      apply lintegral_congr
      intro p
      rw [hsection,Measure.restrict_apply
        ((gaussianPointBand_measurable p.1 p.2 r).prod (gaussianPointBand_measurable p.1 p.2 r))]
      simp only [gaussianPointCloseMass,D,inter_comm]
    _ = (((gaussianRows d h).prod volume).prod ((μ.prod μ).restrict D)) S :=
      (Measure.prod_apply hS).symm
    _ = ∫⁻ z in D, ((gaussianRows d h).prod (volume : Measure (Space h)))
        {p | z.1 ∈ gaussianPointBand p.1 p.2 r ∧ z.2 ∈ gaussianPointBand p.1 p.2 r} ∂μ.prod μ :=
      Measure.prod_apply_symm hS
    _ ≤ _ := lintegral_mono (fun z => gaussianPointBand_pair_average z.1 z.2 hr)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_point_band_label_average
    (ξ : Measure (Space d × Sphere d)) [SFinite ξ]
    (A : Fin h → Space d) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ z : Space h, ξ {t | t.1 ∈ gaussianPointBand A z r}) =
      ENNReal.ofReal ((2*r)^h)*ξ univ := by
  let S : Set (Space h × (Space d × Sphere d)) := {p | p.2.1 ∈ gaussianPointBand A p.1 r}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : Space h × (Space d × Sphere d) |
      ∀ i, |inner ℝ p.2.1 (A i)-p.1 i| ≤ r}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  calc
    _ = ((volume : Measure (Space h)).prod ξ) S := (Measure.prod_apply hS).symm
    _ = ∫⁻ t : Space d × Sphere d, (volume : Measure (Space h))
        {z | t.1 ∈ gaussianPointBand A z r} ∂ξ := Measure.prod_apply_symm hS
    _ = ∫⁻ _ : Space d × Sphere d, ENNReal.ofReal ((2*r)^h) ∂ξ := by
      apply lintegral_congr
      intro t
      exact gaussianPointBand_parameter_measure A t.1 hr
    _ = _ := lintegral_const _
theorem gaussian_incidence_raw_point_average
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set (Space d × Sphere d)) (_hE : MeasurableSet E)
    (A : Fin h → Space d) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ z : Space h, (μ.prod ν) (E ∩ ((gaussianPointBand A z r) ×ˢ (gaussianDirectionBand A r)))) =
      ENNReal.ofReal ((2*r)^h)*(μ.prod ν) (E ∩ (univ ×ˢ (gaussianDirectionBand A r))) := by
  let F := E ∩ (univ ×ˢ (gaussianDirectionBand A r))
  have hh := gaussian_point_band_label_average ((μ.prod ν).restrict F) A hr
  have he (z : Space h) : ((μ.prod ν).restrict F) {t | t.1 ∈ gaussianPointBand A z r} =
      (μ.prod ν) (E ∩ ((gaussianPointBand A z r) ×ˢ (gaussianDirectionBand A r))) := by
    rw [Measure.restrict_apply (show MeasurableSet {t : Space d × Sphere d |
      t.1 ∈ gaussianPointBand A z r} from
        (gaussianPointBand_measurable A z r).preimage measurable_fst)]
    congr 1
    ext t
    simp only [F,mem_inter_iff,mem_prod,mem_univ,mem_ofPred_eq,true_and]
    tauto
  simpa only [he,Measure.restrict_apply_univ,F] using hh
theorem gaussian_slice_incidence_point_average
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set (Space d × Sphere d)) (hE : MeasurableSet E)
    (A : Fin h → Space d) {r : ℝ} (hr : 0 < r) :
    (∫⁻ z : Space h, (gaussianPointSliceMeasure μ A z r).prod
      (gaussianDirectionSliceMeasure ν A r) E) =
      ENNReal.ofReal ((2:ℝ)^h)*
        gaussianDirectionMass (((μ.prod ν).restrict E).map Prod.snd) r A := by
  have he (z : Space h) : (gaussianPointSliceMeasure μ A z r).prod
      (gaussianDirectionSliceMeasure ν A r) E =
      (ENNReal.ofReal (r^(-(h:ℝ))))^2*
        (μ.prod ν) (E ∩ ((gaussianPointBand A z r) ×ˢ (gaussianDirectionBand A r))) := by
    simp only [gaussianPointSliceMeasure,gaussianDirectionSliceMeasure,Measure.prod_smul_left,
      Measure.prod_smul_right,Measure.smul_apply,smul_eq_mul,Measure.prod_restrict,
      Measure.restrict_apply hE,pow_two,mul_assoc]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (by
    rw [pow_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    gaussian_incidence_raw_point_average μ ν E hE A hr.le]
  have hmap : (((μ.prod ν).restrict E).map Prod.snd) (gaussianDirectionBand A r) =
      (μ.prod ν) (E ∩ (univ ×ˢ (gaussianDirectionBand A r))) := by
    rw [Measure.map_apply measurable_snd (gaussianDirectionBand_measurable A r),
      Measure.restrict_apply ((gaussianDirectionBand_measurable A r).preimage measurable_snd)]
    congr 1
    ext t
    simp only [mem_inter_iff,mem_preimage,mem_prod,mem_univ,true_and]
    tauto
  rw [gaussianDirectionMass,hmap,pow_two]
  calc
    _ = (ENNReal.ofReal (r^(-(h:ℝ)))*ENNReal.ofReal ((2*r)^h))*
        (ENNReal.ofReal (r^(-(h:ℝ)))*(μ.prod ν) (E ∩ (univ ×ˢ gaussianDirectionBand A r))) := by ac_rfl
    _ = _ := by rw [gaussian_band_normalization hr (by norm_num : (0:ℝ) ≤ 2)]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
theorem incidence_direction_ae (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set (Space (n+1) × Sphere (n+1))) {P : Sphere (n+1) → Prop}
    (hP : ∀ᵐ w ∂ν, P w) :
    ∀ᵐ w ∂(((μ.prod ν).restrict E).map Prod.snd), P w := by
  have hd : ((μ.prod ν).restrict E).map Prod.snd ≤ (μ univ) • ν := by
    calc
      _ ≤ (μ.prod ν).map Prod.snd := Measure.map_mono Measure.restrict_le_self measurable_snd
      _ = _ := Measure.map_snd_prod
  exact (Measure.absolutelyContinuous_of_le hd).ae_le (Measure.ae_smul_measure hP _)
theorem gaussian_controlled_incidence_mean_lower (B : Fin h → Space (n+1))
    (hB : ∀ i, ‖B i‖ ≤ 1)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E)
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (hρ : 0 ≤ ρ)
    (hwB : ∀ᵐ (w : Sphere (n+1)) ∂ν, ∀ i, |inner ℝ (w:Space (n+1)) (B i)| ≤ ρ) :
    ENNReal.ofReal ((2:ℝ)^h)*ENNReal.ofReal (gaussianLocalBandConstant n ρ^h)*(μ.prod ν) E ≤
      ∫⁻ A : Fin h → Space (n+1), (∫⁻ z : Space h,
        (gaussianPointSliceMeasure μ A z r).prod (gaussianDirectionSliceMeasure ν A r) E)
        ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))) := by
  simp_rw [gaussian_slice_incidence_point_average μ ν E hE _ hr]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hh := gaussian_controlled_direction_mean_lower B hB
    (((μ.prod ν).restrict E).map Prod.snd) hr hrρ hρ (incidence_direction_ae μ ν E hwB)
  rw [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ] at hh
  simpa only [mul_assoc] using mul_le_mul_right hh (ENNReal.ofReal ((2:ℝ)^h))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
variable {d h : ℕ}
theorem frameLinearMap_orthonormal {v : Fin h → Space d} (hv : Orthonormal ℝ v) :
    Orthonormal ℝ (frameLinearMap v ∘ (EuclideanSpace.basisFun (Fin h) ℝ).toBasis) := by
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  change inner ℝ (frameLinearMap v (EuclideanSpace.basisFun (Fin h) ℝ i))
    (frameLinearMap v (EuclideanSpace.basisFun (Fin h) ℝ j)) = _
  simpa only [frameLinearMap_basis] using hv i j
theorem orthonormal_frame_embedding {v : Fin h → Space d} (hv : Orthonormal ℝ v) :
    ∃ e : Space h →ₗᵢ[ℝ] Space d,
      ∀ i, e (EuclideanSpace.basisFun (Fin h) ℝ i) = v i := by
  let e : Space h →ₗᵢ[ℝ] Space d := (frameLinearMap v).isometryOfOrthonormal
    (v := (EuclideanSpace.basisFun (Fin h) ℝ).toBasis)
    (EuclideanSpace.basisFun (Fin h) ℝ).orthonormal (frameLinearMap_orthonormal hv)
  refine ⟨e,?_⟩
  intro i
  change frameLinearMap v (EuclideanSpace.basisFun (Fin h) ℝ i) = v i
  exact frameLinearMap_basis v i
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
variable {n h : ℕ}
theorem exists_transverse_row_frame (hhn : h ≤ n) {w : Space (n+1)} (hw : ‖w‖ = 1) :
    ∃ e : Space h →ₗᵢ[ℝ] Space (n+1),
      ∀ i, inner ℝ w (e (EuclideanSpace.basisFun (Fin h) ℝ i)) = 0 := by
  let u := EuclideanSpace.basisFun (Fin (n+1)) ℝ 0
  let R : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1) := (ℝ ∙ (u-w))ᗮ.reflection
  have hR : R u = w := Submodule.reflection_sub
    (((EuclideanSpace.basisFun (Fin (n+1)) ℝ).norm_eq_one 0).trans hw.symm)
  let f : Fin h → Fin (n+1) := fun i => ⟨i.val+1,by omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have he := congrArg Fin.val hij
    dsimp [f] at he
    omega
  let v : Fin h → Space (n+1) := fun i => R (EuclideanSpace.basisFun (Fin (n+1)) ℝ (f i))
  have hv : Orthonormal ℝ v := by
    exact ((EuclideanSpace.basisFun (Fin (n+1)) ℝ).orthonormal.comp f hf).comp_linearIsometryEquiv R
  obtain ⟨e,he⟩ := orthonormal_frame_embedding hv
  refine ⟨e,fun i => ?_⟩
  rw [he,← hR]
  change inner ℝ (R u) (R (EuclideanSpace.basisFun (Fin (n+1)) ℝ (f i))) = 0
  rw [R.inner_map_map]
  exact (EuclideanSpace.basisFun (Fin (n+1)) ℝ).orthonormal.2 (by
    intro heq
    have hz := congrArg Fin.val heq
    dsimp [f] at hz
    omega)
theorem transverse_frame_chart_bound (e : Space h →ₗᵢ[ℝ] Space (n+1))
    (w₀ : Space (n+1))
    (he : ∀ i, inner ℝ w₀ (e (EuclideanSpace.basisFun (Fin h) ℝ i)) = 0)
    {w : Space (n+1)} {ρ : ℝ} (hw : dist w w₀ ≤ ρ) (i : Fin h) :
    |inner ℝ w (e (EuclideanSpace.basisFun (Fin h) ℝ i))| ≤ ρ := by
  let b := e (EuclideanSpace.basisFun (Fin h) ℝ i)
  have hi : inner ℝ w b = inner ℝ (w-w₀) b := by rw [inner_sub_left,he i,sub_zero]
  rw [hi]
  calc
    _ ≤ ‖w-w₀‖*‖b‖ := abs_real_inner_le_norm _ _
    _ = dist w w₀ := by
      rw [show ‖b‖ = 1 from (e.norm_map _).trans
        ((EuclideanSpace.basisFun (Fin h) ℝ).norm_eq_one i),mul_one,dist_eq_norm]
    _ ≤ _ := hw
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open NormedSpace
theorem exists_unit_axis_isometry {m : ℕ} (hm : 0 < m)
    {v : Space m} (hv : ‖v‖ = 1) :
    ∃ R : Space m ≃ₗᵢ[ℝ] Space m,
      R v = EuclideanSpace.basisFun (Fin m) ℝ ⟨0,hm⟩ := by
  let u := EuclideanSpace.basisFun (Fin m) ℝ ⟨0,hm⟩
  let S : Space m ≃ₗᵢ[ℝ] Space m := (ℝ ∙ (u-v))ᗮ.reflection
  have he : S u = v := Submodule.reflection_sub
    (((EuclideanSpace.basisFun (Fin m) ℝ).norm_eq_one ⟨0,hm⟩).trans hv.symm)
  exact ⟨S.symm,by rw [← he,S.symm_apply_apply]⟩
theorem planarSlope_small_of_axis_close {w : Space 2}
    (hw : dist w (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4) :
    0 < w 0 ∧ |planarSlope w| ≤ 1/2 := by
  have hzero := (PiLp.dist_apply_le w (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0).trans hw
  have hone := (PiLp.dist_apply_le w (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1).trans hw
  have hz : |w 0-1| ≤ 1/4 := by simpa [Real.dist_eq] using hzero
  have ho : |w 1| ≤ 1/4 := by simpa [Real.dist_eq] using hone
  have hpos : 0 < w 0 := by have := (abs_le.mp hz).1; linarith
  refine ⟨hpos,?_⟩
  rw [planarSlope,abs_div,abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  have := (abs_le.mp hz).1
  linarith
theorem planarIntercept_sub (w x a : Space 2) :
    planarIntercept w (x-a) = planarIntercept w x-planarIntercept w a := by
  simp only [planarIntercept,PiLp.sub_apply]
  ring
theorem planarIntercept_perpendicular {w : Space 2} (hw : w 0 ≠ 0) (x : Space 2) :
    planarIntercept w (perpendicularPart w x) = planarIntercept w x := by
  simp only [planarIntercept,planarSlope,perpendicularPart,PiLp.sub_apply,PiLp.smul_apply,
    smul_eq_mul]
  field_simp
  ring
theorem planarIntercept_norm_bound (w x : Space 2) :
    |planarIntercept w x| ≤ (1+|planarSlope w|)*‖x‖ := by
  calc
    _ ≤ |x 1|+|planarSlope w*x 0| := abs_sub _ _
    _ = |x 1|+|planarSlope w| * |x 0| := by rw [abs_mul]
    _ ≤ ‖x‖+|planarSlope w| * ‖x‖ :=
      add_le_add (PiLp.norm_apply_le x 1)
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) (abs_nonneg _))
    _ = _ := by ring
theorem planar_tube_strip {w x a : Space 2} {ε : ℝ}
    (hw : w 0 ≠ 0) (hslope : |planarSlope w| ≤ 1/2)
    (htube : ‖perpendicularPart w (x-a)‖ ≤ ε) :
    |x 1-planarSlope w*x 0-planarIntercept w a| ≤ (3/2)*ε := by
  change |planarIntercept w x-planarIntercept w a| ≤ _
  rw [← planarIntercept_sub,← planarIntercept_perpendicular hw]
  exact (planarIntercept_norm_bound w _).trans
    (mul_le_mul (by linarith) htube (norm_nonneg _) (by norm_num))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
theorem normalize_dist_le_twice {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x y : E} (hx : 1 ≤ ‖x‖) (hy : y ≠ 0) :
    dist (normalize x) (normalize y) ≤ 2*dist x y := by
  have he : ‖x‖ • (normalize x-normalize y) =
      x-y+(‖y‖-‖x‖) • normalize y := by
    rw [smul_sub,norm_smul_normalize,sub_smul,norm_smul_normalize]
    abel
  have hb := norm_add_le (x-y) ((‖y‖-‖x‖) • normalize y)
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    norm_smul,Real.norm_eq_abs,norm_normalize hy,mul_one] at hb
  have hn := abs_norm_sub_norm_le y x
  rw [norm_sub_rev y x] at hn
  rw [dist_eq_norm,dist_eq_norm]
  nlinarith [norm_nonneg (normalize x-normalize y)]
theorem slopeVector_norm_lower (m : ℝ) : 1 ≤ ‖slopeVector m‖ := by
  simpa only [slopeVector_zero,Real.norm_eq_abs,abs_one] using
    PiLp.norm_apply_le (slopeVector m) 0
theorem slopeVector_dist (m t : ℝ) : dist (slopeVector m) (slopeVector t) = |m-t| := by
  have hh := EuclideanSpace.dist_sq_eq (slopeVector m) (slopeVector t)
  simp only [Fin.sum_univ_two,slopeVector_zero,slopeVector_one,Real.dist_eq,sq_abs,sub_self,
    zero_pow (by omega : 2 ≠ 0),zero_add] at hh
  nlinarith [dist_nonneg (x := slopeVector m) (y := slopeVector t),abs_nonneg (m-t),sq_abs (m-t)]
theorem slopeDirection_dist (m t : ℝ) :
    dist (normalize (slopeVector m)) (normalize (slopeVector t)) ≤ 2*|m-t| := by
  have ht : slopeVector t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (slopeVector_norm_lower t))
  simpa only [slopeVector_dist] using normalize_dist_le_twice (slopeVector_norm_lower m) ht
theorem planar_unit_eq_slopeDirection {w : Space 2} (hw : ‖w‖ = 1) (hpos : 0 < w 0) :
    w = normalize (slopeVector (planarSlope w)) := by
  have he : w = w 0 • slopeVector (planarSlope w) := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change w 0 = w 0 * 1
      ring
    · change w 1 = w 0 * (w 1 / w 0)
      field_simp
  have hn := normalize_eq_self_of_norm_eq_one hw
  rw [he,normalize_smul_of_pos hpos] at hn
  exact he.trans hn.symm
theorem planar_slope_ball_subset {W : Type} (q : W → Space 2)
    (hunit : ∀ w, ‖q w‖ = 1) (hpos : ∀ w, 0 < q w 0) (a r : ℝ) :
    {w | |planarSlope (q w)-a| ≤ r} ⊆
      {w | dist (q w) (normalize (slopeVector a)) ≤ 2*r} := by
  intro w hw
  change dist (q w) (normalize (slopeVector a)) ≤ 2*r
  rw [planar_unit_eq_slopeDirection (hunit w) (hpos w)]
  exact (slopeDirection_dist _ a).trans (mul_le_mul_of_nonneg_left hw (by norm_num))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open NormedSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem normalize_distance_scaled {u v : E} {r : ℝ}
    (hu : r ≤ ‖u‖) (hv : v ≠ 0) :
    r*dist (normalize u) (normalize v) ≤ 2*dist u v := by
  have he : ‖u‖ • (normalize u-normalize v) =
      u-v+(‖v‖-‖u‖) • normalize v := by
    rw [smul_sub,norm_smul_normalize,sub_smul,norm_smul_normalize]
    abel
  have hb := norm_add_le (u-v) ((‖v‖-‖u‖) • normalize v)
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    norm_smul,Real.norm_eq_abs,norm_normalize hv,mul_one] at hb
  have hn := abs_norm_sub_norm_le v u
  rw [norm_sub_rev v u] at hn
  rw [dist_eq_norm,dist_eq_norm]
  have hh := mul_le_mul_of_nonneg_right hu (norm_nonneg (normalize u-normalize v))
  linarith
theorem perpendicular_normalize_self (v : E) : perpendicularPart (normalize v) v = 0 := by
  by_cases hv : v = 0
  · simp [hv,perpendicularPart,NormedSpace.normalize]
  · have he : v = ‖v‖ • normalize v := (norm_smul_normalize v).symm
    calc
      _ = perpendicularPart (normalize v) (‖v‖ • normalize v) := congrArg _ he
      _ = ‖v‖ • perpendicularPart (normalize v) (normalize v) := perpendicularPart_smul _ _ _
      _ = 0 := by simp [perpendicularPart,norm_normalize hv]
theorem frozen_radial_tube_error (x c z y : E) {r D W : ℝ}
    (hr : 0 < r) (hcx : r ≤ ‖c-x‖) (hzx : z ≠ x)
    (hzc : ‖z-c‖ ≤ D) (hyc : ‖y-c‖ ≤ D)
    (htube : ‖perpendicularPart (normalize (z-x)) (y-x)‖ ≤ W) :
    ‖perpendicularPart (normalize (c-x)) (y-z)‖ ≤ W+8*D^2/r := by
  have hc0 : c-x ≠ 0 := norm_pos_iff.mp (hr.trans_le hcx)
  have hz0 : z-x ≠ 0 := sub_ne_zero.mpr hzx
  have hD : 0 ≤ D := (norm_nonneg _).trans hzc
  have hd : ‖normalize (c-x)-normalize (z-x)‖ ≤ 2*D/r := by
    apply (le_div_iff₀ hr).mpr
    have hh := normalize_distance_scaled hcx hz0
    have he : dist (c-x) (z-x) = ‖z-c‖ := by
      rw [dist_eq_norm,sub_sub_sub_cancel_right,norm_sub_rev]
    rw [he,dist_eq_norm] at hh
    nlinarith
  have hyz : ‖y-z‖ ≤ 2*D := by
    have hh := norm_sub_le_norm_sub_add_norm_sub y c z
    rw [norm_sub_rev c z] at hh
    linarith
  have hshift : perpendicularPart (normalize (z-x)) (y-z) =
      perpendicularPart (normalize (z-x)) (y-x) := by
    have he : y-z = (y-x)-(z-x) := by abel
    rw [he,perpendicularPart_sub,perpendicular_normalize_self,sub_zero]
  have herr := perpendicularPart_direction_error (norm_normalize hc0) (norm_normalize hz0) (y-z)
  have hu : ‖perpendicularPart (normalize (c-x)) (y-z) -
      perpendicularPart (normalize (z-x)) (y-z)‖ ≤ 8*D^2/r := by
    apply herr.trans
    calc
      _ ≤ 2*(2*D/r)*(2*D) := by gcongr
      _ = _ := by ring
  calc
    _ = ‖(perpendicularPart (normalize (c-x)) (y-z)-
        perpendicularPart (normalize (z-x)) (y-z))+
          perpendicularPart (normalize (z-x)) (y-z)‖ := by congr 1; abel
    _ ≤ ‖perpendicularPart (normalize (c-x)) (y-z)-
        perpendicularPart (normalize (z-x)) (y-z)‖+
          ‖perpendicularPart (normalize (z-x)) (y-z)‖ := norm_add_le _ _
    _ ≤ 8*D^2/r+W := add_le_add hu (by rw [hshift]; exact htube)
    _ = _ := add_comm _ _
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
theorem separated_cells_north_frame (m : ℕ) (P Q : DyadicCube (m+3))
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    (hsep : 125*(((m+3:ℕ):ℝ)+1)*P.side ≤ ‖P.center-Q.center‖) :
    ∃ T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3),
      ∀ x ∈ P.carrier, ∀ y ∈ Q.carrier,
        ‖T (normalize (x-y))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 := by
  have hs : 0 < 125*(((m+3:ℕ):ℝ)+1)*P.side := by positivity
  have hc : P.center-Q.center ≠ 0 := norm_pos_iff.mp (hs.trans_le hsep)
  let u : Sphere (m+3) := ⟨normalize (P.center-Q.center),by
    rw [Metric.mem_sphere,dist_zero_right,norm_normalize hc]⟩
  refine ⟨northRotation u,?_⟩
  intro x hx y hy
  have hpoints := P.separated_pairs_lower Q hP hQ hsep hx hy
  have hxy : x-y ≠ 0 := norm_pos_iff.mp
    ((show 0 < 100*(((m+3:ℕ):ℝ)+1)*P.side by positivity).trans_le hpoints)
  have hx' := P.dist_le hP.le (P.center_mem hP) hx
  have hy' := Q.dist_le (by rw [hQ]; exact hP.le) hy
    (Q.center_mem (by rw [hQ]; exact hP))
  rw [hQ] at hy'
  have hd : dist (P.center-Q.center) (x-y) ≤ 2*Real.sqrt (m+3:ℕ)*P.side := by
    rw [dist_eq_norm,show (P.center-Q.center)-(x-y) = (P.center-x)+(y-Q.center) by abel]
    exact (norm_add_le _ _).trans (by rw [← dist_eq_norm,← dist_eq_norm]; linarith)
  have hn := normalize_distance_scaled hsep hxy
  have hsmall : dist (normalize (x-y)) (normalize (P.center-Q.center)) ≤ 1/8 := by
    rw [dist_comm] at hn
    have hdim := mul_le_mul_of_nonneg_right (sqrt_dimension_le (m+3)) hP.le
    nlinarith
  rw [← linearIsometryEquiv_normalize_sub,northRotation_cap_norm]
  exact hsmall
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem exists_policy_scalar_conversion
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {σ ε : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hε : 0 < ε)
    (lam T δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) (hpos : ∀ r, 0 ≤ Ψ r)
    (hzero : ∀ r ≤ 0, Ψ r = 0) (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ := 0) :
    ∃ K : ℕ, minJet ≤ K ∧ ∀ L : ℕ, ∀ Z : ℝ, 0 < Z → ∃ N₀ : ℕ,
      ∀ P : PolicyJetData m, P.σ = σ → P.lam = lam → P.Z = Z → N₀ ≤ P.N →
      (∀ b ∈ P.list, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      (∀ᵐ z ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
        (P.ρ.restrict (P.Q.descendant P.Y).carrier),
        δ ≤ dist z.1 z.2*(2:ℝ)^P.a ∧ dist z.1 z.2*(2:ℝ)^P.a ≤ W) →
      125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
      20*P.σ*(P.N:ℝ) ≤ (P.t:ℝ)-P.a →
      (P.longest:ℝ) ≤ ((P.t:ℝ)-P.a)/2+P.σ*P.N →
      ∀ w₀ : Sphere (m+3),
      (2:ℝ)^(-(P.a:ℝ))*
        (∫ r in Icc ((2:ℝ)^((P.t:ℝ)-1)) ((2:ℝ)^((P.t:ℝ)+1)),
          ‖charFun (maskedCellDistance w₀ P.Q P.ρ P.profile P.N P.σ P.J P.i P.a P.list
            P.masks (P.Q.descendant P.X) (P.Q.descendant P.Y)) r‖^2) ≤
      ((2:ℝ)^P.N)^ε*P.envelope K L Ψ+((2:ℝ)^P.N)^(-T) := by
  let β : ℝ := 2*((m+3:ℕ)+1)*lam
  let accuracy : ℝ := β+(T+2)/2
  obtain ⟨k,A₀,hA₀,horder⟩ := exists_rotated_masked_jet_shell_order hgnomonic hquadratic m
    (κ := 16*σ) (Z := accuracy) (by positivity)
  let order := 2*(k+1)+(m+2)+1
  let C : ℝ := (2:ℝ)^order
  let Cerr : ℝ := δ^(-(((m+2:ℕ):ℝ)/2))*A₀*C
  have hCerr : 0 ≤ Cerr := by dsimp [Cerr,C]; positivity
  obtain ⟨Nder,hder⟩ := uniform_descriptor_pair_derivatives (m+3) order 3 hσ
  obtain ⟨Nfreq,hfreq⟩ := eventual_descriptor_pair_shell_regime (d := m+3) hσ hσ1 hδ Ψ hΨ hsupp
  obtain ⟨Nrad,hrad⟩ := Regularization.fixed_constant_absorbed hσ 8
  obtain ⟨Ntwo,htwo⟩ := Regularization.fixed_constant_absorbed (half_pos hε) 2
  obtain ⟨Nerr,herr⟩ := eventual_scalar_shell_error_budget T hCerr
    (show 0 ≤ 4*V from mul_nonneg (by norm_num) hV)
  refine ⟨max (2*k) minJet,le_max_right _ _,?_⟩
  intro L Z hZ
  obtain ⟨A,hA,hshell⟩ := horder L
  obtain ⟨Ncost,hcost⟩ := eventual_rotated_root_shell_cost m k A Z δ W hδ hW (half_pos hε)
  refine ⟨max (max Nder Nfreq) (max (max Nrad Ntwo) (max Nerr Ncost)),?_⟩
  intro P hσP hlam hZP hN hcover hsep hcenter hgap hlength w₀
  let := P.regular.probability
  obtain ⟨e,he⟩ := separated_cells_north_frame m (P.Q.descendant P.X) (P.Q.descendant P.Y)
    (P.Q.descendant_side_pos (by rw [P.unit]; norm_num) P.X)
    (by rw [P.Q.descendant_side,P.Q.descendant_side,P.X_length,P.Y_length]) hcenter
  have hnear : ∀ᵐ z : Space (m+3) × Space (m+3)
      ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod (P.ρ.restrict (P.Q.descendant P.Y).carrier),
      ‖e (NormedSpace.normalize (z.1-z.2))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (P.Q.descendant P.X).measurable),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (P.Q.descendant P.Y).measurable)] with z hx hy
    exact he z.1 hx z.2 hy
  have hNd : Nder ≤ P.N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNf : Nfreq ≤ P.N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNr : Nrad ≤ P.N := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hNt : Ntwo ≤ P.N := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hNe : Nerr ≤ P.N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNc : Ncost ≤ P.N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have htN : P.t ≤ P.N := P.base_right.trans P.base_N
  have haN : P.a ≤ P.N := by
    have hp : 0 ≤ 20*P.σ*(P.N:ℝ) := by rw [hσP]; positivity
    have hat : (P.a:ℝ) ≤ P.t := by linarith
    exact (Nat.cast_le.mp hat).trans htN
  have hsp : ∀ r, 4 < r → Ψ r = 0 := by
    intro r hr
    by_contra hn
    exact (not_lt_of_ge hr.le) (hsupp r hn).2
  let := PlanarFalconer.sourceAngularShellMeasure_finite (P.t:ℝ) Ψ hV hΨV hsp
  let E := descriptorDerivativeScale P.N P.σ P.longest
  have hE : 1 ≤ E := descriptorDerivativeScale_ge_one P.N (by simpa [hσP] using hσ.le) _
  have hEupper : E ≤ ((2:ℝ)^P.N)^2 := descriptorDerivativeScale_le_square P.N P.longest
    (by simpa [hσP] using hσ.le) (by simpa [hσP] using hσ1) P.longest_le_N
  have hradius : ∀ b ∈ P.list, (descriptorMaskRadius P.N P.σ b)⁻¹ ≤ E := by
    intro b hb
    apply (descriptorMaskRadius_inv_le P.N P.σ b (Finset.le_sup hb)).trans
    change 8*max 1 _ ≤ ((2:ℝ)^P.N)^P.σ*max 1 _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [hσP] using hrad P.N hNr
  have hsep' : ∀ᵐ z ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
      (P.ρ.restrict (P.Q.descendant P.Y).carrier), δ ≤ dist z.1 z.2/(2:ℝ)^(-(P.a:ℝ)) := by
    simpa only [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,div_inv_eq_mul]
      using hsep.mono (fun _ hz => hz.1)
  have hfreqP := hfreq P.N hNf P.longest P.a P.t P.longest_le_N
    (by simpa only [hσP] using hgap) (by simpa only [hσP] using hlength)
    (P.ρ.restrict (P.Q.descendant P.X).carrier) (P.ρ.restrict (P.Q.descendant P.Y).carrier) hsep'
  have hregime : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure (P.t:ℝ) Ψ,
      0 < r*((2:ℝ)^P.a)⁻¹ ∧ E^2 ≤ r*((2:ℝ)^P.a)⁻¹ ∧
        r*((2:ℝ)^P.a)⁻¹ ≤ 4*(2:ℝ)^((P.t:ℝ)-P.a) := by
    simpa only [E,hσP,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
      using hfreqP.mono (fun _ hr => hr.2.2.1)
  have hf : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure (P.t:ℝ) Ψ,
      ∀ᵐ z ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
        (P.ρ.restrict (P.Q.descendant P.Y).carrier),
        1 ≤ r*dist z.1 z.2 ∧ E^2/(r*dist z.1 z.2) ≤ ((2:ℝ)^P.N)^(-(16*σ)) := by
    simpa only [E,hσP,neg_mul] using hfreqP.mono (fun _ hr => hr.2.2.2)
  have hd := hder P.N hNd P.Q P.ρ (fun u => P.profile (u/P.N)) P.J P.i P.longest
    P.list P.masks P.list_card (fun b hb => Finset.le_sup hb)
    (by simpa only [PolicyJetData.list,hσP] using P.separated)
  have hd' : ∀ x y l, l ≤ 2*(k+1)+(m+2)+1 → ∀ w : Sphere (m+3),
      ‖iteratedFDeriv ℝ l (descriptorPairAmplitude P.Q P.ρ (fun u => P.profile (u/P.N))
        P.N P.σ P.J P.i P.list P.masks x y) w‖ ≤ C*E^l := by
    simpa only [order,C,E,hσP] using fun x y l hl (w : Sphere (m+3)) => hd x y l hl w
  have hb := hshell ((2:ℝ)^P.N) E δ W C (one_le_pow₀ (by norm_num)) hE hEupper hδ hW
    (one_le_pow₀ (by norm_num)) e w₀ P.Q P.ρ P.profile P.N P.σ P.J P.i P.a P.list P.masks
    (P.Q.descendant P.X) (P.Q.descendant P.Y) hcover P.separated hradius hsep hnear hd'
    Z hZ P.t Ψ hΨ hpos hzero hone hregime hf
  let η : ℝ := |(profileModelMass P.profile P.N P.a)⁻¹*(profileModelMass P.profile P.N P.a)⁻¹| *
    ((δ^(-(((m+2:ℕ):ℝ)/2))*A₀*C*((2:ℝ)^P.N)^(-accuracy))*
      ((P.ρ.restrict (P.Q.descendant P.X).carrier).prod
        (P.ρ.restrict (P.Q.descendant P.Y).carrier)).real univ)
  have hη : 0 ≤ η := by dsimp [η,C]; positivity
  have hm := regularized_pair_model_mass P.Q P.ρ P.regular haN P.X P.Y P.X_length P.Y_length
  have hηbound : η ≤ Cerr*((2:ℝ)^P.N)^(-((T+2)/2)) := by
    calc
      _ = Cerr*(|(profileModelMass P.profile P.N P.a)⁻¹*(profileModelMass P.profile P.N P.a)⁻¹| *
          ((P.ρ.restrict (P.Q.descendant P.X).carrier).prod
            (P.ρ.restrict (P.Q.descendant P.Y).carrier)).real univ)*((2:ℝ)^P.N)^(-accuracy) := by
        dsimp [η,Cerr]; ring
      _ ≤ Cerr*((2:ℝ)^P.N)^β*((2:ℝ)^P.N)^(-accuracy) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hCerr
        simpa only [hlam,β,Nat.cast_add,Nat.cast_ofNat] using hm
      _ = _ := by rw [mul_assoc,← Real.rpow_add (by positivity)]; dsimp [accuracy]; congr 2; ring
  have he : 2*(2:ℝ)^((P.t:ℝ)-P.a)*η^2*
      (PlanarFalconer.sourceAngularShellMeasure (P.t:ℝ) Ψ).real univ ≤ ((2:ℝ)^P.N)^(-T) := by
    apply (mul_le_mul_of_nonneg_left
      (PlanarFalconer.sourceAngularShellMeasure_real_mass_le (P.t:ℝ) Ψ hV hΨV hsp)
      (by positivity : 0 ≤ 2*(2:ℝ)^((P.t:ℝ)-P.a)*η^2)).trans
    exact herr P.N hNe _ η (by have hh : (P.t:ℝ) ≤ P.N := Nat.cast_le.mpr htN; linarith [Nat.cast_nonneg (α := ℝ) P.a]) hη hηbound
  have hcoeff : 2*rotatedInverseShellCost m k P.list A Z δ W hδ hW ≤ ((2:ℝ)^P.N)^ε := by
    calc
      _ ≤ ((2:ℝ)^P.N)^(ε/2)*((2:ℝ)^P.N)^(ε/2) :=
        mul_le_mul (htwo P.N hNt) (hcost P.N hNc P.list P.list_card)
          (by unfold rotatedInverseShellCost; positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hM : 0 < profileModelMass P.profile P.N P.a := by unfold profileModelMass; positivity
  have henv : 0 ≤ P.envelope (2*k) L Ψ :=
    le_csSup (jetStateValues_bddAbove P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i
      P.masks P.separated P.separated P.Z_pos _ _ hM hM P.a P.t Ψ) (Or.inl rfl)
  rw [← hZP] at hb
  change _ ≤ 2*(_*P.envelope (2*k) L Ψ)+2*(2:ℝ)^((P.t:ℝ)-P.a)*η^2*_ at hb
  rw [← hZP] at hcoeff
  have hmain : 2*(rotatedInverseShellCost m k P.list A P.Z δ W hδ hW *
      P.envelope (2*k) L Ψ) ≤ ((2:ℝ)^P.N)^ε*P.envelope (2*k) L Ψ := by
    nlinarith only [mul_le_mul_of_nonneg_right hcoeff henv]
  have hbase := hb.trans (add_le_add hmain he)
  have hmono : P.envelope (2*k) L Ψ ≤ P.envelope (max (2*k) minJet) L Ψ :=
    jetStateEnvelope_budget_mono (le_max_left _ _) le_rfl (by norm_num) le_rfl
      P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks
      P.separated P.separated P.Z_pos _ _ hM hM P.a P.t Ψ
  exact hbase.trans (add_le_add
    (mul_le_mul_of_nonneg_left hmono (show 0 ≤ ((2:ℝ)^P.N)^ε by positivity)) le_rfl)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem positive_power_gain_order {γ : ℝ} (hγ : 0 < γ) (outer T : ℝ) :
    ∃ m : ℕ, ∀ {R K q : ℝ}, 1 ≤ R → 0 ≤ K → 0 ≤ q →
      q ≤ K*R^(-γ) → R^outer*q^m ≤ K^m*R^(-T) := by
  obtain ⟨m,hm⟩ := exists_nat_ge ((T+outer)/γ)
  have horder : T+outer ≤ γ*(m : ℝ) := by
    have h := (div_le_iff₀ hγ).mp hm
    nlinarith
  refine ⟨m,?_⟩
  intro R K q hR hK hq hbound
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  calc
    R^outer*q^m ≤ R^outer*(K*R^(-γ))^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hbound m) (by positivity)
    _ = K^m*R^(outer-γ*(m : ℝ)) := by
      rw [mul_pow,← Real.rpow_mul_natCast hR0.le,← mul_assoc,mul_comm (R^outer),mul_assoc,
        ← Real.rpow_add hR0]
      congr 2
      ring
    _ ≤ K^m*R^(-T) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (pow_nonneg hK m)
theorem positive_power_gain_order_ge {γ : ℝ} (hγ : 0 < γ) (outer T : ℝ)
    (minOrder : ℕ) :
    ∃ m : ℕ, minOrder ≤ m ∧ ∀ {R K q : ℝ}, 1 ≤ R → 0 ≤ K → 0 ≤ q →
      q ≤ K*R^(-γ) → R^outer*q^m ≤ K^m*R^(-T) := by
  obtain ⟨m,hm⟩ := positive_power_gain_order hγ outer T
  refine ⟨m+minOrder,by omega,?_⟩
  intro R K q hR hK hq hbound
  have hdecay : R^(-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  have hqK : q ≤ K := hbound.trans (mul_le_of_le_one_right hK hdecay)
  calc
    _ = (R^outer*q^m)*q^minOrder := by rw [pow_add]; ring
    _ ≤ (K^m*R^(-T))*K^minOrder :=
      mul_le_mul (hm hR hK hq hbound) (pow_le_pow_left₀ hq hqK _)
        (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
 theorem exists_descriptorJetSymbol_admissible (n K L : ℕ) :
    ∃ B A : ℝ, 1 ≤ B ∧ 1 ≤ A ∧
      ∀ (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
        (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset PolicyDescriptor)
        (S : PolicyDescriptor → Finset (Sphere (n+2))),
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ D E H : ℝ, 0 ≤ D → 1 ≤ E → 1 ≤ H →
      (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E) → (F.card:ℝ)*B*E ≤ H →
      ∀ f : DescriptorJetSymbol n K L F D,
        AngularAdmissible L (D+H)
          {z | ∀ b ∈ F, z ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b}
          (f.value Q ρ m N σ J i S A) := by
  obtain ⟨B,C,hB,hC,hcontrol⟩ := descriptorJetProduct_chartControl n K L
  have hA : 1 ≤ C*B^K := by
    calc
      1 = (1:ℝ)*1 := by ring
      _ ≤ C*B^K := mul_le_mul hC (one_le_pow₀ hB) (by norm_num) (zero_le_one.trans hC)
  refine ⟨B,C*B^K,hB,hA,?_⟩
  intro Q ρ m N σ J i F S hsep D E H hD hE hH hscale hEH f
  apply f.value_admissible Q ρ m N σ J i S (zero_lt_one.trans_le hA) hD (zero_le_one.trans hH)
  exact hcontrol Q ρ m N σ J i F id S (fun b => (f.jet b).order)
    (fun b => (f.jet b).vectors) hsep f.order_le
    (fun b _ => (f.jet b).norm_vectors) E H hE hH hscale hEH
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor policyDescriptorList remainingPolicyDescriptors)
variable {d : ℕ}
theorem descriptorListGood_parallel_test (Q : DyadicCube d) (hQ : Q.side = 1)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PolicyDescriptor) {a g p : ℕ} (hag : a ≤ g) (hgp : g ≤ p)
    (hB : PolicyDescriptor.parallel g p ∈ B)
    (X P : List (Fin d → Bool)) (hX : X.length = a) (hP : P.length = p-a)
    {x : Space d} (hx : x ∈ ((Q.descendant X).descendant P).carrier)
    (w : Sphere d)
    (hw : (x,w) ∈ descriptorListGood Q ρ (fun t => m (t/N)) N σ J i B) :
    DyadicParallelTest (Q.descendant X) ((Q.descendant X).occupiedPaths ρ (p-a))
      (g-a) P w (angularTestWidth N σ J i p)
      ⌈((2:ℝ)^N)^(PlanarFalconer.height
        (fun j : ℕ => m ((j:ℝ)/N)-((d:ℝ)/2)*(j:ℝ)/N) g p+
          1000*((d:ℝ)+1)*σ)⌉₊ :=
  descriptorEndpointGood_graph_test Q hQ ρ (fun t => m (t/N)) N σ J i
    hag hgp X P hX hP hx w (hw _ hB)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
open scoped SchwartzMap
namespace JetStateGraphData
variable {n k : ℕ} {α B : ℝ}
 theorem symbol_parallel_test (G : JetStateGraphData n k α B) {K : ℕ}
    (f : DescriptorJetSymbol n K k G.F G.Dq) (A : ℝ)
    (X : List (Fin (n+2) → Bool)) (hX : X.length = G.a)
    (U : List (Fin (n+2) → Bool))
    (hU : U ∈ (G.Q.descendant X).occupiedPaths G.ρ (G.p-G.a)) :
    ∀ᵐ x ∂G.ρ.restrict ((G.Q.descendant X).descendant U).carrier,
    ∀ w : Sphere (n+2), G.symbol f A x w ≠ 0 →
      DyadicParallelTest (G.Q.descendant X) ((G.Q.descendant X).occupiedPaths G.ρ (G.p-G.a))
        (G.g-G.a) U w (angularTestWidth G.N G.σ G.J (G.i+1) G.p)
        ⌈((2:ℝ)^G.N)^(PlanarFalconer.height
          (profileExcess (d := n+2) G.profile G.N) G.g G.p+
            1000*(((n+2:ℕ):ℝ)+1)*G.σ)⌉₊ := by
  filter_upwards [ae_restrict_mem ((G.Q.descendant X).descendant U).measurable] with x hx
  intro w hw
  apply descriptorListGood_parallel_test G.Q G.unit G.ρ G.profile G.N G.σ G.J (G.i+1)
    G.F G.ag G.gp G.parallel X U hX ((mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hU).1) hx w
  intro b hb
  exact descriptorJetProduct_support G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i
    G.F id G.masks (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors) x w
    (mul_ne_zero_iff.mp hw).1 b hb
 theorem coefficient_nonneg (G : JetStateGraphData n k α B) : 0 ≤ G.coefficient := by
  unfold coefficient
  positivity
 theorem error_nonneg (G : JetStateGraphData n k α B) {H C W T : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hW : 0 ≤ W) : 0 ≤ G.error H C W T := by
  have hcap := G.capBound_nonneg
  have hD := G.Dgraph_one
  have hτ := G.τ_pos
  unfold error capGraphError
  positivity
end JetStateGraphData
 theorem exists_jetState_graph_step
    (hpublished : PublishedGnomonicSurface) (n K k : ℕ) (hn : 1 ≤ n)
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {α : ℝ} (hα : 0 < α) (T : ℝ)
    :
    ∃ B A H C : ℝ, 1 ≤ B ∧ 1 ≤ A ∧ 0 ≤ H ∧ 0 < C ∧
      ∀ G : JetStateGraphData n k α B,
      IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure G.v Ψ) →
      jetStateEnvelope n K k G.Dq G.F G.F G.Q G.ρ (fun t => G.profile (t/G.N))
        G.N G.σ G.J G.i G.masks A
        (G.ρ.restrict (G.Q.descendant G.X).carrier) (G.ρ.restrict (G.Q.descendant G.Y).carrier)
        (profileModelMass G.profile G.N G.a) (profileModelMass G.profile G.N G.a) G.a G.v Ψ ≤
      G.coefficient *
        (((descriptorJetBound (n+2) K)^K)^2 * ((descriptorJetBound (n+2) K)^K)^2 *
          G.childMaximum K A Ψ) + G.error H C W T := by
  obtain ⟨B,A,hB,hA,hadm⟩ := exists_descriptorJetSymbol_admissible n K k
  obtain ⟨H,C,hH,hC,hgraph⟩ := dyadic_profile_graph_energy_step hpublished n k hn
    φ Ψ hφ hΨ hpos hzero hW hΨW hsupp hα T
  refine ⟨B,A,H,C,hB,hA,hH,hC,?_⟩
  intro G hfinite
  let := hfinite
  let := G.regular.probability
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hQ : 0 < G.Q.side := by rw [G.unit]; norm_num
  have hMp : 0 < profileModelMass G.profile G.N G.p := by unfold profileModelMass; positivity
  have hsym (f : DescriptorJetSymbol n K k G.F G.Dq) :
      AngularAdmissible k G.Dgraph
        {z | ∀ b ∈ G.F, z ∈ descriptorEndpointGood G.Q G.ρ (fun t => G.profile (t/G.N))
          G.N G.σ G.J (G.i+1) b} (G.symbol f A) :=
    (hadm G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.F G.masks G.separated
      G.Dq G.Dmask G.Dsymbol G.Dq_nonneg G.Dmask_one G.Dsymbol_one G.mask_scale G.list_scale f).mono
      (add_nonneg G.Dq_nonneg (zero_le_one.trans G.Dsymbol_one)) G.symbol_scale (subset_refl _)
  have hchild0 : 0 ≤ ((descriptorJetBound (n+2) K)^K)^2 *
      ((descriptorJetBound (n+2) K)^K)^2 * G.childMaximum K A Ψ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (childJetStateMaximum_nonneg n K k G.Dq _ G.Q G.ρ _ G.N G.σ G.J G.i G.masks A
        G.X G.Y (G.p-G.a) _ G.p G.v Ψ)
  apply csSup_le (show (jetStateValues n K k G.Dq G.F G.F G.Q G.ρ
    (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.masks A
    (G.ρ.restrict (G.Q.descendant G.X).carrier) (G.ρ.restrict (G.Q.descendant G.Y).carrier)
    (profileModelMass G.profile G.N G.a) (profileModelMass G.profile G.N G.a)
    G.a G.v Ψ).Nonempty from ⟨0,Or.inl rfl⟩)
  intro h hh
  rcases hh with rfl | ⟨f,g,rfl⟩
  · exact add_nonneg (mul_nonneg G.coefficient_nonneg hchild0) (G.error_nonneg hH hC.le hW)
  · have hchild (row) (hr : row ∈ (G.Q.descendant G.X).occupiedPaths G.ρ (G.p-G.a) ×ˢ
        (G.Q.descendant G.Y).occupiedPaths G.ρ (G.p-G.a)) :
        independentAngularEnergy G.p G.v Ψ
          (fun z => endpointTransform (G.ρ.restrict ((G.Q.descendant G.X).descendant row.1).carrier)
            (profileModelMass G.profile G.N G.p) (G.symbol f A) z.1 z.2)
          (fun z => endpointTransform (G.ρ.restrict ((G.Q.descendant G.Y).descendant row.2).carrier)
            (profileModelMass G.profile G.N G.p) (G.symbol g A) z.1 z.2) ≤
        ((descriptorJetBound (n+2) K)^K)^2 * ((descriptorJetBound (n+2) K)^K)^2 *
          G.childMaximum K A Ψ :=
      childJetStateEnergy_le G.Q hQ G.ρ (fun t => G.profile (t/G.N))
        G.N G.σ G.J G.i G.masks G.separated hAp G.ap G.X G.Y G.X_length G.Y_length
        row hr hMp G.v Ψ f g
    have hresult := hgraph G.Q G.Q G.unit G.unit G.ρ G.ρ G.N G.s G.s G.lam
      G.profile G.profile G.regular G.regular G.N_pos
      G.a G.p G.g G.g G.σ G.ap G.pN G.σ_nonneg
      G.ag G.gp G.gap G.ag G.gp G.gap G.X G.Y G.X_length G.Y_length
      G.v G.τ G.δ G.capBound 1 G.Dgraph G.τ_pos G.δ_pos G.δ_small
      G.capBound_nonneg (by norm_num) G.Dgraph_one G.cap_scale G.endpoint_scale G.phase_error
      G.frequency G.test_scale G.caps id G.partition G.cap_control G.cap_nonneg G.partition_one
      (G.symbol f A) (G.symbol g A) (hsym f).1 (hsym g).1
      (angularTestWidth G.N G.σ G.J (G.i+1) G.p)
      (angularTestWidth G.N G.σ G.J (G.i+1) G.p) G.left_width G.right_width
      (G.symbol_parallel_test f A G.X G.X_length) (G.symbol_parallel_test g A G.Y G.Y_length)
      _ hchild0 hchild
    have hexcess : profileExcess (d := n+2) G.profile G.N =
        (fun j : ℕ => G.profile ((j:ℝ)/G.N)-((n+2:ℕ):ℝ)/2*(j:ℝ)/G.N) := rfl
    simpa only [jetStateEnergy,JetStateGraphData.symbol,JetStateGraphData.coefficient,
      JetStateGraphData.error,hexcess,min_self,add_assoc] using hresult
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem graph_two_errors_absorption (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ) (minOrder : ℕ := 0) :
    ∃ m : ℕ, minOrder ≤ m ∧ ∀ {R K S P I A B C₁ C₂ q : ℝ},
      1 ≤ R → 0 ≤ K → 0 ≤ S → 0 ≤ P → 0 ≤ I → 0 ≤ A → 0 ≤ B →
      0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ q →
      K ≤ A*R^d → S ≤ R^(2*d) → P*I ≤ R^(5*d) → q ≤ B*R^(-(26*σ)) →
      P*K^2*S^2*(I*(C₁*q^m+C₂*R^(-(T+(11*d : ℕ))))) ≤
        A^2*(C₁*B^m+C₂)*R^(-T) := by
  obtain ⟨m,hmin,hm⟩ := positive_power_gain_order_ge (by positivity : 0 < 26*σ) (↑(11*d : ℕ) : ℝ) T minOrder
  refine ⟨m,hmin,?_⟩
  intro R K S P I A B C₁ C₂ q hR hK hS hP hI hA hB hC₁ hC₂ hq hKbound hSbound hPI hqbound
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hcost : P*K^2*S^2*I ≤ A^2*R^(11*d) := by
    calc
      _ = (P*I)*K^2*S^2 := by ring
      _ ≤ R^(5*d)*(A*R^d)^2*(R^(2*d))^2 := by gcongr
      _ = A^2*(R^(5*d)*(R^d)^2*(R^(2*d))^2) := by ring
      _ = _ := by
        congr 1
        rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
        congr 1
        omega
  have hgain : R^(11*d)*q^m ≤ B^m*R^(-T) := by
    simpa only [Real.rpow_natCast] using hm hR hB hq hqbound
  have hrad : R^(11*d)*R^(-(T+(11*d : ℕ))) = R^(-T) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hR0]
    congr 1
    ring
  calc
    _ = (P*K^2*S^2*I) * (C₁*q^m + C₂*R^(-(T+(11*d : ℕ)))) := by ring
    _ ≤ (A^2*R^(11*d)) * (C₁*q^m + C₂*R^(-(T+(11*d : ℕ)))) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = A^2 * (C₁*(R^(11*d)*q^m) + C₂*(R^(11*d)*R^(-(T+(11*d : ℕ))))) := by ring
    _ ≤ A^2 * (C₁*(B^m*R^(-T)) + C₂*R^(-T)) := by rw [hrad]; gcongr
    _ = _ := by ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem graph_error_mass_cancellation {M₁ M₂ U₁ U₂ : ℝ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) :
    ((U₁/M₁)*(U₂/M₂))^2 * |(U₁⁻¹*U₁⁻¹)*(U₂⁻¹*U₂⁻¹)| =
      (M₁⁻¹)^2*(M₂⁻¹)^2 := by
  rw [abs_of_pos (by positivity)]
  field_simp
theorem profile_graph_error_weight_bound (d : ℕ) {N a p : ℕ}
    (hN : 0 < N) (m₁ m₂ : ℝ → ℝ) {v : ℝ} (hv : v ≤ N)
    (hm₁ : m₁ ((a:ℝ)/N) ≤ d) (hm₂ : m₂ ((a:ℝ)/N) ≤ d) :
    (2:ℝ)^((d:ℝ)*(v-a)) *
        ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
          (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        |((profileModelMass m₁ N p)⁻¹*(profileModelMass m₁ N p)⁻¹)*
          ((profileModelMass m₂ N p)⁻¹*(profileModelMass m₂ N p)⁻¹)| ≤
      ((2:ℝ)^N)^(5*(d:ℝ)) := by
  have hM (m : ℝ → ℝ) (j : ℕ) : 0 < profileModelMass m N j := by
    unfold profileModelMass
    positivity
  have hR : 0 < (2:ℝ)^N := by positivity
  have hRone : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hm (m : ℝ → ℝ) : ((profileModelMass m N a)⁻¹)^2 =
      ((2:ℝ)^N)^(2*m ((a:ℝ)/N)) := by
    unfold profileModelMass
    rw [← Real.rpow_neg hR.le,← Real.rpow_natCast,← Real.rpow_mul hR.le]
    congr 1
    ring
  rw [mul_assoc,graph_error_mass_cancellation (hM m₁ a) (hM m₂ a) (hM m₁ p) (hM m₂ p),
    hm m₁,hm m₂,← dyadic_rpow_change_base hN ((d:ℝ)*(v-a)),
    ← mul_assoc,← Real.rpow_add hR,← Real.rpow_add hR]
  apply Real.rpow_le_rpow_of_exponent_le hRone
  have hNR : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hfrac : (d:ℝ)*(v-a)/N ≤ d := by
    apply (div_le_iff₀ hNR).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) a]
  linarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem capGraphError_arbitrary_power (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ) (minOrder : ℕ := 0) :
    ∃ m : ℕ, minOrder ≤ m ∧ ∀ {A C W H B : ℝ},
      0 ≤ A → 0 ≤ C → 0 ≤ W → 0 ≤ H → 0 ≤ B →
      ∀ {R P M₁ M₂ D v τ Cap Q : ℝ} {K S : ℕ},
      1 ≤ R → 0 ≤ P → 0 ≤ D → 0 < τ → 0 ≤ Cap → 0 ≤ Q →
      (K : ℝ) ≤ Cap*R^d → (S : ℝ) ≤ R^(2*d) →
      P*|(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| ≤ R^(5*d) →
      16*D/((2 : ℝ)^v*τ) ≤ Q*R^(-(26*σ)) →
      P*capGraphError d m A C W R (T+(11*d : ℕ)) M₁ M₂ H B D v τ K S ≤
        Cap^2 *
          ((A*(4^m*H*B*B)*(B*B)*(sphereMeasure d).real univ*(4*W))*Q^m +
            (B*B)*(B*B)*C*((sphereMeasure d).real univ)^2) * R^(-T) := by
  obtain ⟨m,hmin,hm⟩ := graph_two_errors_absorption d hσ T minOrder
  refine ⟨m,hmin,?_⟩
  intro A C W H B hA hC hW hH hB R P M₁ M₂ D v τ Cap Q K S
    hR hP hD hτ hCap hQ hK hS hmass hratio
  have hmain := hm hR (Nat.cast_nonneg K) (Nat.cast_nonneg S) hP
    (abs_nonneg ((M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹))) hCap hQ
    (show 0 ≤ A*(4^m*H*B*B)*(B*B)*(sphereMeasure d).real univ*(4*W) by positivity)
    (show 0 ≤ (B*B)*(B*B)*C*((sphereMeasure d).real univ)^2 by positivity)
    (show 0 ≤ 16*D/((2 : ℝ)^v*τ) by positivity) hK hS hmass hratio
  convert hmain using 1
  dsimp [capGraphError]
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem dyadic_row_count_le {d j : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) {R : ℝ} (hR : 0 ≤ R) (hj : (2 : ℝ)^j ≤ R) :
    ((Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j).card : ℝ) ≤ R^(2*d) := by
  have hc (Q : DyadicCube d) (ρ : Measure (Space d)) :
      ((Q.occupiedPaths ρ j).card : ℝ) ≤ R^d := by
    calc
      _ ≤ (2 : ℝ)^(d*j) := by exact_mod_cast Q.card_occupiedPaths_le ρ j
      _ = ((2 : ℝ)^j)^d := by rw [← pow_mul,Nat.mul_comm]
      _ ≤ R^d := pow_le_pow_left₀ (by positivity) hj d
  rw [Finset.card_product,Nat.cast_mul]
  calc
    _ ≤ R^d*R^d := mul_le_mul (hc Q₁ μ) (hc Q₂ ν) (by positivity) (pow_nonneg hR d)
    _ = R^(2*d) := by rw [← pow_add]; congr 1; omega
theorem dyadic_row_count_at_terminal_depth {d j N : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) (hj : j ≤ N) :
    ((Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j).card : ℝ) ≤ ((2 : ℝ)^N)^(2*d) :=
  dyadic_row_count_le Q₁ Q₂ μ ν (by positivity) (pow_le_pow_right₀ (by norm_num) hj)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem profile_graph_error_arbitrary_power (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ) (minOrder : ℕ := 0) :
    ∃ k : ℕ, minOrder ≤ k ∧ ∀ {A C W H B : ℝ},
      0 ≤ A → 0 ≤ C → 0 ≤ W → 0 ≤ H → 0 ≤ B →
      ∀ (Q₁ Q₂ : DyadicCube d) (ρ₁ ρ₂ : Measure (Space d))
        (m₁ m₂ : ℝ → ℝ) (N a p : ℕ), 0 < N → a ≤ p → p ≤ N →
      m₁ ((a:ℝ)/N) ≤ d → m₂ ((a:ℝ)/N) ≤ d →
      ∀ {D v τ Cap Z : ℝ} {K : ℕ},
      0 ≤ D → v ≤ N → 0 < τ → 0 ≤ Cap → 0 ≤ Z →
      (K:ℝ) ≤ Cap*((2:ℝ)^N)^d →
      16*D/((2:ℝ)^v*τ) ≤ Z*((2:ℝ)^N)^(-(26*σ)) →
      (2:ℝ)^((d:ℝ)*(v-a)) *
        ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
          (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        capGraphError d k A C W ((2:ℝ)^N) (T+(11*d:ℕ))
          (profileModelMass m₁ N p) (profileModelMass m₂ N p) H B D v τ K
          (Q₁.occupiedPaths ρ₁ (p-a) ×ˢ Q₂.occupiedPaths ρ₂ (p-a)).card ≤
      Cap^2 *
        ((A*(4^k*H*B*B)*(B*B)*(sphereMeasure d).real Set.univ*(4*W))*Z^k +
          (B*B)*(B*B)*C*((sphereMeasure d).real Set.univ)^2) * ((2:ℝ)^N)^(-T) := by
  obtain ⟨k,hmin,hk⟩ := capGraphError_arbitrary_power d hσ T minOrder
  refine ⟨k,hmin,?_⟩
  intro A C W H B hA hC hW hH hB Q₁ Q₂ ρ₁ ρ₂ m₁ m₂ N a p hN hap hp
    hm₁ hm₂ D v τ Cap Z K hD hv hτ hCap hZ hK hratio
  have hmass := profile_graph_error_weight_bound d (p := p) hN m₁ m₂ hv hm₁ hm₂
  have hrows := dyadic_row_count_at_terminal_depth Q₁ Q₂ ρ₁ ρ₂
    (show p-a ≤ N by omega)
  have hmass' : (2:ℝ)^((d:ℝ)*(v-a)) *
      ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
        (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        |((profileModelMass m₁ N p)⁻¹*(profileModelMass m₁ N p)⁻¹)*
          ((profileModelMass m₂ N p)⁻¹*(profileModelMass m₂ N p)⁻¹)| ≤
        ((2:ℝ)^N)^(5*d) := by
    have he : (5:ℝ)*(d:ℝ) = ((5*d:ℕ):ℝ) := by simp only [Nat.cast_mul,Nat.cast_ofNat]
    rw [he,Real.rpow_natCast] at hmass
    exact hmass
  exact hk hA hC hW hH hB (one_le_pow₀ (by norm_num))
    (by positivity) hD hτ hCap hZ hK hrows hmass' hratio
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem policyGraphRadius_inv_bound {N a p : ℕ} {σ c₀ : ℝ}
    (hp : p ≤ N) (hσ : 0 ≤ σ) (hc₀ : 0 < c₀) :
    (policyGraphRadius N a p σ c₀)⁻¹ ≤ (c₀⁻¹+1)*(2:ℝ)^N := by
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hexp : -(N:ℝ) ≤ (a:ℝ)-p+10*σ*N := by
    have hp' : (p:ℝ) ≤ N := by exact_mod_cast hp
    have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
    have hh : 0 ≤ 10*σ*(N:ℝ) := by positivity
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hexp
  have hinv : ((2:ℝ)^((a:ℝ)-p+10*σ*N))⁻¹ ≤ (2:ℝ)^N := by
    have hh := (inv_le_inv₀ (by positivity : 0 < (2:ℝ)^((a:ℝ)-p+10*σ*N))
      (by positivity : 0 < (2:ℝ)^(-(N:ℝ)))).mpr hpow
    simpa only [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_inv,
      Real.rpow_natCast] using hh
  have hc : c₀⁻¹ ≤ (c₀⁻¹+1)*(2:ℝ)^N := by
    have hh := mul_le_mul_of_nonneg_left hR (show 0 ≤ c₀⁻¹+1 by positivity)
    nlinarith [inv_pos.mpr hc₀]
  have hr : (2:ℝ)^N ≤ (c₀⁻¹+1)*(2:ℝ)^N := by
    nlinarith [inv_pos.mpr hc₀,pow_pos (by norm_num : (0:ℝ) < 2) N]
  unfold policyGraphRadius
  by_cases h : c₀ ≤ (2:ℝ)^((a:ℝ)-p+10*σ*N)
  · simpa only [min_eq_left h] using hc
  · simpa only [min_eq_right (le_of_not_ge h)] using hinv.trans hr
theorem policyGraphCap_count {d N a p : ℕ} {σ c₀ : ℝ}
    (hp : p ≤ N) (hσ : 0 ≤ σ) (hc₀ : 0 < c₀) {K : ℕ}
    (hK : (K:ℝ) ≤ (4/policyGraphRadius N a p σ c₀+1)^d) :
    (K:ℝ) ≤ (4*c₀⁻¹+5)^d*((2:ℝ)^N)^d := by
  have hi := policyGraphRadius_inv_bound (a := a) hp hσ hc₀
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hδ : 0 < policyGraphRadius N a p σ c₀ :=
    lt_min hc₀ (by positivity)
  calc
    _ ≤ (4/policyGraphRadius N a p σ c₀+1)^d := hK
    _ ≤ ((4*c₀⁻¹+5)*(2:ℝ)^N)^d := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_eq_mul_inv]
      nlinarith
    _ = _ := mul_pow _ _ _
theorem exists_policy_graph_error_order (m : ℕ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ) (minOrder : ℕ := 0) :
    ∃ k : ℕ, minOrder ≤ k ∧ ∀ {α B H C W Cap V : ℝ},
      0 ≤ H → 0 ≤ C → 0 ≤ W → 0 ≤ Cap → 0 ≤ V →
      ∀ G : JetStateGraphData (m+1) k α B,
      G.v ≤ G.N →
      (G.caps.card:ℝ) ≤ Cap*((2:ℝ)^G.N)^(m+3) →
      16*G.Dgraph/((2:ℝ)^G.v*G.τ) ≤ V*((2:ℝ)^G.N)^(-(26*σ)) →
      G.error H C W (T+(11*(m+3):ℕ)) ≤
        Cap^2*((H*(4^k*G.capBound)*(sphereMeasure (m+3)).real univ*(4*W))*V^k+
          C*((sphereMeasure (m+3)).real univ)^2)*((2:ℝ)^G.N)^(-T) := by
  obtain ⟨k,hmin,hk⟩ := profile_graph_error_arbitrary_power (m+3) hσ T minOrder
  refine ⟨k,hmin,?_⟩
  intro α B H C W Cap V hH hC hW hCap hV G hv hcard hratio
  have hm : G.profile ((G.a:ℝ)/G.N) ≤ (m+3:ℕ) :=
    (G.regular.range _ ⟨by positivity,by
      apply (div_le_one (Nat.cast_pos.mpr G.N_pos)).mpr
      exact_mod_cast G.ap.trans G.pN⟩).2
  have hh := hk hH hC hW G.capBound_nonneg (by norm_num : (0:ℝ) ≤ 1)
    (G.Q.descendant G.X) (G.Q.descendant G.Y) G.ρ G.ρ G.profile G.profile
    G.N G.a G.p G.N_pos G.ap G.pN hm hm
    (zero_le_one.trans G.Dgraph_one) hv G.τ_pos hCap hV hcard hratio
  simpa only [JetStateGraphData.error,mul_one,one_mul,mul_assoc] using hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
namespace JetStateFarData
variable {m : ℕ} {B : ℝ}
 theorem originalMeasure_mass_le_one (D : JetStateFarData m B) : D.originalMeasure univ ≤ 1 := by
  let := D.regular.probability
  have hprod (Z : List (Fin (m+3) → Bool)) :
      ((D.ρ.restrict (D.Q.descendant Z).carrier).prod
        (D.ρ.restrict (D.Q.descendant Z).carrier)) univ =
      D.ρ (D.Q.descendant Z).carrier*D.ρ (D.Q.descendant Z).carrier := by
    rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ]
  unfold originalMeasure originalFourPointMeasure
  rw [← univ_prod_univ,Measure.prod_prod,hprod,hprod]
  have hx : D.ρ (D.Q.descendant D.X).carrier ≤ 1 :=
    (measure_mono (subset_univ _)).trans_eq (measure_univ : D.ρ univ = 1)
  have hy : D.ρ (D.Q.descendant D.Y).carrier ≤ 1 :=
    (measure_mono (subset_univ _)).trans_eq (measure_univ : D.ρ univ = 1)
  calc
    _ ≤ (1*1)*(1*1) := mul_le_mul' (mul_le_mul' hx hx) (mul_le_mul' hy hy)
    _ = 1 := by norm_num
 theorem prefactor_bound (D : JetStateFarData m B) :
    D.prefactor ≤ ((2:ℝ)^D.N)^(5*((m+3:ℕ):ℝ)) := by
  have ha : D.a ≤ D.N := by have := D.ah; have := D.ht; have := D.tN; omega
  have hprofile : D.profile ((D.a:ℝ)/D.N) ≤ (m+3:ℕ) :=
    (D.regular.range _ ⟨by positivity,(div_le_one (Nat.cast_pos.mpr D.N_pos)).mpr (Nat.cast_le.mpr ha)⟩).2
  have hp := profile_graph_error_weight_bound (m+3) (a := D.a) (p := D.a) D.N_pos
    D.profile D.profile (Nat.cast_le.mpr D.tN) hprofile hprofile
  have hm : profileModelMass D.profile D.N D.a ≠ 0 := by unfold profileModelMass; positivity
  have habs : |(profileModelMass D.profile D.N D.a)⁻¹*(profileModelMass D.profile D.N D.a)⁻¹*
      ((profileModelMass D.profile D.N D.a)⁻¹*(profileModelMass D.profile D.N D.a)⁻¹)| =
      (profileModelMass D.profile D.N D.a)⁻¹^4 := by
    rw [abs_of_nonneg (by unfold profileModelMass; positivity)]
    ring
  simpa only [prefactor,div_self hm,mul_one,one_mul,one_pow,habs] using hp
 theorem band_count_le (D : JetStateFarData m B) :
    2+(Finset.Icc (D.a+9) (D.h+6)).card ≤ D.N+3 := by
  rw [Nat.card_Icc]
  have := D.ht
  have := D.tN
  omega
 theorem farError_bound (D : JetStateFarData m B) (K : ℕ) {Cerr : ℝ} (hC : 0 ≤ Cerr) :
    D.farError K Cerr ≤ ENNReal.ofReal
      ((D.N+3:ℕ)*Cerr*(B^K*D.Z⁻¹)^4*
        ((2:ℝ)^D.N)^(5*((m+3:ℕ):ℝ)-D.loss)) := by
  have hcount : (2+(Finset.Icc (D.a+9) (D.h+6)).card:ℝ≥0∞) ≤ (D.N+3:ℕ) := by
    exact_mod_cast D.band_count_le
  have hpf := ENNReal.ofReal_le_ofReal D.prefactor_bound
  have hc : 0 ≤ Cerr*(B^K*D.Z⁻¹)^4*((2:ℝ)^D.N)^(-D.loss) := by positivity
  calc
    D.farError K Cerr ≤ ENNReal.ofReal (((2:ℝ)^D.N)^(5*((m+3:ℕ):ℝ))) *
        (D.N+3:ℕ)*ENNReal.ofReal (Cerr*(B^K*D.Z⁻¹)^4*((2:ℝ)^D.N)^(-D.loss))*1 :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' hpf hcount) le_rfl) D.originalMeasure_mass_le_one
    _ = _ := by
      rw [mul_one,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.rpow_sub (by positivity : 0 < (2:ℝ)^D.N),Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^D.N)]
      ring
end JetStateFarData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
 theorem exists_far_truncation_orders (m : ℕ) {σ loss : ℝ}
    (hσ : 0 < σ) : ∃ M q : ℕ, 1 ≤ M ∧
      loss ≤ (16*σ)*(((m+2:ℕ):ℝ)/2+(q:ℝ)) ∧
      -(16*σ)*(M:ℝ)+2*(m+3) ≤ -loss := by
  obtain ⟨j,hj⟩ := exists_nat_ge ((loss+2*(m+3))/(16*σ))
  obtain ⟨q,hq⟩ := exists_nat_ge (loss/(16*σ))
  have hj' := (div_le_iff₀ (by positivity : 0 < 16*σ)).mp hj
  have hq' := (div_le_iff₀ (by positivity : 0 < 16*σ)).mp hq
  refine ⟨j+1,q,by omega,?_,?_⟩
  · have hm : 0 ≤ (16*σ)*((m+2:ℕ):ℝ)/2 := by positivity
    nlinarith
  · push_cast
    nlinarith
 theorem eventual_far_error_absorbed (m K : ℕ) {B Cerr ε : ℝ}
    (hB : 1 ≤ B) (hC : 0 ≤ Cerr) (hε : 0 < ε) (T : ℝ) :
    ∃ N₀ : ℕ, ∀ (D : JetStateFarData m B), N₀ ≤ D.N → 1 ≤ D.Z →
      T+5*((m+3:ℕ):ℝ)+ε ≤ D.loss →
      D.farError K Cerr ≤ ENNReal.ofReal (((2:ℝ)^D.N)^(-T)) := by
  obtain ⟨N₁,hpoly⟩ := PlanarFalconer.fixed_polynomial_subpower 1 (half_pos hε)
  obtain ⟨N₂,hconst⟩ := Regularization.fixed_constant_absorbed (half_pos hε)
    (Cerr*(B^K)^4)
  refine ⟨max 1 (max N₁ N₂),?_⟩
  intro D hN hZ hloss
  have hNpos : 1 ≤ D.N := (le_max_left _ _).trans hN
  have hp := hpoly D.N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hc := hconst D.N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hR : 1 ≤ (2:ℝ)^D.N := D.base_one
  have hRp : 0 < (2:ℝ)^D.N := by positivity
  have hpoly' : ((D.N+3:ℕ):ℝ) ≤ ((2:ℝ)^D.N)^(ε/2) := by
    apply (show ((D.N+3:ℕ):ℝ) ≤ 4*(D.N:ℝ)+1 from ?_).trans
      (by simpa only [pow_one] using hp)
    push_cast
    have hn : (1:ℝ) ≤ D.N := by exact_mod_cast hNpos
    linarith
  have hcoeff : ((D.N+3:ℕ):ℝ)*Cerr*(B^K)^4 ≤ ((2:ℝ)^D.N)^ε := by
    calc
      _ = ((D.N+3:ℕ):ℝ)*(Cerr*(B^K)^4) := by ring
      _ ≤ ((2:ℝ)^D.N)^(ε/2)*((2:ℝ)^D.N)^(ε/2) :=
        mul_le_mul hpoly' hc (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hRp]; congr 1; ring
  have hz : D.Z⁻¹ ≤ 1 := (inv_le_one₀ D.Z_pos).mpr hZ
  have hb : (B^K*D.Z⁻¹)^4 ≤ (B^K)^4 := by
    apply pow_le_pow_left₀ (by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz
      (pow_nonneg (zero_le_one.trans hB) K)
  apply (D.farError_bound K hC).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((D.N+3:ℕ):ℝ)*Cerr*(B^K)^4 *
        ((2:ℝ)^D.N)^(5*((m+3:ℕ):ℝ)-D.loss) := by gcongr
    _ ≤ ((2:ℝ)^D.N)^ε*((2:ℝ)^D.N)^(5*((m+3:ℕ):ℝ)-D.loss) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = ((2:ℝ)^D.N)^(ε+5*((m+3:ℕ):ℝ)-D.loss) := by
      rw [← Real.rpow_add hRp]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace PolicyJetData
variable {m : ℕ}
end PolicyJetData
theorem exists_policy_far_step
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K : ℕ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    {T : ℝ} (hT : 0 ≤ T)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ (B C : ℝ) (N₀ : ℕ), 1 ≤ B ∧ 0 ≤ C ∧
      ∀ (P : PolicyJetData m), P.σ = σ → N₀ ≤ P.N →
      P.a < P.splitDepth → 1 ≤ P.Z → ∀ w₀ : Sphere (m+3),
      ENNReal.ofReal (P.envelope K L Ψ) ≤ ENNReal.ofReal (P.nearBound K L Ψ) +
        (∑ b ∈ Finset.Icc (P.a+9) (P.splitDepth+6),
          P.collisionTerm w₀ (C*(B^K*P.Z⁻¹)^4) b) +
        ENNReal.ofReal (((2:ℝ)^P.N)^(-T)) := by
  let loss := T+5*((m+3:ℕ):ℝ)+1
  have hloss : 0 ≤ loss := by dsimp [loss]; positivity
  obtain ⟨M,q,hM,hnc,horder⟩ := exists_far_truncation_orders m (loss := loss) hσ
  refine ⟨2*M+(m+2)+1,?_⟩
  intro L hML
  obtain ⟨B,C,Cerr,hB,hC,hCerr,hstep⟩ := exists_far_envelope_step hgnomonic hquadratic
    m K L M q hM hML hΨ hpos hs hW hΨW
  obtain ⟨Nerr,herr⟩ := eventual_far_error_absorbed m K hB hCerr (by norm_num : (0:ℝ) < 1) T
  let Nscale := PolicyJetData.farThreshold B σ hB hσ hσ1 m
  refine ⟨B,C,max Nerr Nscale,hB,hC,?_⟩
  intro P hσP hN hfar hZ w₀
  have hpσ : 0 < P.σ := by simpa only [hσP] using hσ
  have hpσ1 : P.σ ≤ 1 := by simpa only [hσP] using hσ1
  have hNscale : PolicyJetData.farThreshold B P.σ hB hpσ hpσ1 m ≤ P.N := by
    simpa only [hσP] using (le_max_right Nerr Nscale).trans hN
  let D := P.farData B hB hpσ hpσ1 hNscale hfar loss hloss
  have hncD : D.loss ≤ D.κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)) := by
    change loss ≤ (16*P.σ)*_
    simpa only [hσP] using hnc
  have horderD : -D.κ*(M:ℝ)+2*(m+3) ≤ -D.loss := by
    change -(16*P.σ)*(M:ℝ)+2*(m+3) ≤ -loss
    simpa only [hσP] using horder
  have he := herr D ((le_max_left Nerr Nscale).trans hN) hZ
    (show T+5*((m+3:ℕ):ℝ)+1 ≤ D.loss from le_refl _)
  have hresult := (hstep D hncD horderD w₀).trans (add_le_add le_rfl he)
  change ENNReal.ofReal (P.envelope K L Ψ) ≤ _ at hresult
  exact hresult
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem dimensionalBranchReserve_nonneg (d : ℕ) {lam σ : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) : 0 ≤ dimensionalBranchReserve d lam σ := by
  unfold dimensionalBranchReserve
  positivity
theorem graph_loss_le_branch_reserve (d : ℕ) {lam σ : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) :
    (1000*((d:ℝ)+1)+32*d)*σ+4*((d:ℝ)+1)*lam ≤
      4000*(dimensionalBranchReserve d lam σ+σ) := by
  unfold dimensionalBranchReserve
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hlam,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hσ]
theorem near_loss_le_branch_reserve (d : ℕ) {lam σ : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) :
    4*((d:ℝ)+1)*lam ≤ 4000*(dimensionalBranchReserve d lam σ+σ) :=
  (le_add_of_nonneg_left (by positivity : 0 ≤ (1000*((d:ℝ)+1)+32*d)*σ)).trans
    (graph_loss_le_branch_reserve d hlam hσ)
private theorem absorbed_power_coefficient {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x y z : ℝ, y ≤ z →
      C*((2:ℝ)^N)^(x+y) ≤ ((2:ℝ)^N)^(x+z+ε) := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hε C
  refine ⟨N₀,?_⟩
  intro N hN x y z hyz
  calc
    _ ≤ ((2:ℝ)^N)^ε*((2:ℝ)^N)^(x+y) :=
      mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
    _ = ((2:ℝ)^N)^(ε+(x+y)) := (Real.rpow_add (by positivity) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num)) (by linarith)
theorem eventual_policy_graph_coefficient (m K : ℕ) {lam σ ε : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ P : PolicyJetData m, P.lam = lam → P.σ = σ → N₀ ≤ P.N →
      ∀ p : ℕ,
      P.graphCoefficient p *
        (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2) ≤
      ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N p-
        profileExcess (d := m+3) P.profile P.N P.a)+
        PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) P.a p+
        4000*(dimensionalBranchReserve (m+3) lam σ+σ)+ε) := by
  let C : ℝ := 2*11^(m+3)*
    (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2)
  obtain ⟨N₀,hN₀⟩ := absorbed_power_coefficient hε C
  refine ⟨N₀,?_⟩
  intro P hLam hσP hN p
  have he := hN₀ P.N hN
    (-2*(profileExcess (d := m+3) P.profile P.N p-
      profileExcess (d := m+3) P.profile P.N P.a)+
      PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) P.a p)
    ((1000*(((m+3:ℕ):ℝ)+1)+32*(m+3:ℕ))*σ+4*(((m+3:ℕ):ℝ)+1)*lam)
    (4000*(dimensionalBranchReserve (m+3) lam σ+σ))
    (graph_loss_le_branch_reserve (m+3) hlam hσ)
  convert he using 1
  unfold PolicyJetData.graphCoefficient C
  rw [hLam,hσP]
  have hexp :
      -(profileExcess (d := m+3) P.profile P.N p-profileExcess (d := m+3) P.profile P.N P.a)-
        (profileExcess (d := m+3) P.profile P.N p-profileExcess (d := m+3) P.profile P.N P.a)+
        PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) P.a p+
        (1000*(((m+3:ℕ):ℝ)+1)+32*(m+3:ℕ))*σ+4*(((m+3:ℕ):ℝ)+1)*lam =
      -2*(profileExcess (d := m+3) P.profile P.N p-profileExcess (d := m+3) P.profile P.N P.a)+
        PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) P.a p+
        ((1000*(((m+3:ℕ):ℝ)+1)+32*(m+3:ℕ))*σ+4*(((m+3:ℕ):ℝ)+1)*lam) := by ring
  rw [hexp]
  ring
theorem eventual_policy_near_coefficient (m K : ℕ) {lam σ ε : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ P : PolicyJetData m, P.lam = lam → N₀ ≤ P.N →
      ((2*(10*((m+3)+1))+1)^(2*(m+3)):ℕ)*
        ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N P.splitDepth-
          profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*P.lam)*
        (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2) ≤
      ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N P.splitDepth-
        profileExcess (d := m+3) P.profile P.N P.a)+
        4000*(dimensionalBranchReserve (m+3) lam σ+σ)+ε) := by
  let C : ℝ := ((2*(10*((m+3)+1))+1)^(2*(m+3)):ℕ)*
    (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2)
  obtain ⟨N₀,hN₀⟩ := absorbed_power_coefficient hε C
  refine ⟨N₀,?_⟩
  intro P hLam hN
  have he := hN₀ P.N hN
    (-2*(profileExcess (d := m+3) P.profile P.N P.splitDepth-
      profileExcess (d := m+3) P.profile P.N P.a))
    (4*(((m+3:ℕ):ℝ)+1)*lam) (4000*(dimensionalBranchReserve (m+3) lam σ+σ))
    (near_loss_le_branch_reserve (m+3) hlam hσ)
  convert he using 1
  rw [hLam]
  dsimp [C]
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace PolicyJetData
variable {m : ℕ}
theorem child_envelope (P : PolicyJetData m) (K L p : ℕ) (hap : P.a ≤ p)
    (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hrow : row ∈ (P.Q.descendant P.X).occupiedPaths P.ρ (p-P.a) ×ˢ
      (P.Q.descendant P.Y).occupiedPaths P.ρ (p-P.a)) (Ψ : ℝ → ℝ) :
    (P.child p hap row hrow).envelope K L Ψ =
      jetStateEnvelope (m+1) K L 1
        (P.list.filter (fun b => p < PlanarFalconer.descriptorAnchor b))
        (P.list.filter (fun b => p < PlanarFalconer.descriptorAnchor b))
        P.Q P.ρ (fun t => P.profile (t/P.N)) P.N P.σ P.J P.i P.masks P.Z
        (P.ρ.restrict ((P.Q.descendant P.X).descendant row.1).carrier)
        (P.ρ.restrict ((P.Q.descendant P.Y).descendant row.2).carrier)
        (profileModelMass P.profile P.N p) (profileModelMass P.profile P.N p) p P.t Ψ := by
  simp only [envelope,child,list,DyadicCube.descendant_append,
    PlanarFalconer.remainingPolicyDescriptors_drop P.policy P.N P.q P.a₀ P.t₀ hap]
theorem graphChild_le (P : PolicyJetData m) (K L p : ℕ) (hap : P.a ≤ p)
    (Ψ : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hchild : ∀ row, ∀ hrow : row ∈
      (P.Q.descendant P.X).occupiedPaths P.ρ (p-P.a) ×ˢ
        (P.Q.descendant P.Y).occupiedPaths P.ρ (p-P.a),
      (P.child p hap row hrow).envelope K L Ψ ≤ M) :
    P.graphChild K L p Ψ ≤ M := by
  apply finiteEnvelopeMaximum_le _ _ hM
  intro row hrow
  simpa only [child_envelope] using hchild row hrow
theorem nearBound_eq (P : PolicyJetData m) (K L : ℕ) (Ψ : ℝ → ℝ) :
    P.nearBound K L Ψ =
      ((2*(10*((m+3)+1))+1)^(2*(m+3)):ℕ)*
        ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N P.splitDepth-
          profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*P.lam)*
        (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*
          P.graphChild K L P.splitDepth Ψ) := rfl
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor policyDepth)
theorem policy_prefix_inverse_scales {m : ℕ} (P : PolicyJetData m)
    (hσ : 0 < P.σ) (hleft : P.a₀ = P.a)
    (hwide : P.a+100*P.q < P.t₀) (hq : P.σ*(P.N:ℝ) ≤ P.q)
    (hhigh : (P.t₀:ℝ) ≤ P.t+P.σ*P.N) :
    20*P.σ*(P.N:ℝ) ≤ (P.t:ℝ)-P.a ∧
      (P.longest:ℝ) ≤ ((P.t:ℝ)-P.a)/2+P.σ*P.N := by
  have hwideR : (P.a:ℝ)+100*P.q < P.t₀ := by exact_mod_cast hwide
  have hσN : 0 ≤ P.σ*(P.N:ℝ) := mul_nonneg hσ.le (Nat.cast_nonneg _)
  have hlong : P.longest ≤ (P.t₀-P.a)/2 := by
    apply Finset.sup_le
    intro b hb
    have hb' := (Finset.mem_filter.mp hb).1
    rw [hleft] at hb'
    exact PlanarFalconer.policyDescriptor_length_le_half P.policy P.q_pos hb'
  have hlongR : 2*(P.longest:ℝ) ≤ (P.t₀:ℝ)-P.a := by
    have hh : P.a+2*P.longest ≤ P.t₀ := by omega
    have hhR : (P.a:ℝ)+2*P.longest ≤ P.t₀ := by exact_mod_cast hh
    linarith
  constructor <;> nlinarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem exists_policy_graph_step_at
    (hpublished : PublishedGnomonicSurface) (m K : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {J : ℕ} (hJ : 0 < J) (T : ℝ)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ u, Ψ u ≤ W)
    (hsupp : ∀ u, Ψ u ≠ 0 → u ∈ Ioo (1/4:ℝ) 4) (minOrder : ℕ := 0) :
    ∃ (L : ℕ) (Z : ℝ) (N₀ : ℕ), minOrder ≤ L ∧ 1 ≤ Z ∧
      ∀ (P : PolicyJetData m), P.σ = σ → P.J = J → P.Z = Z →
      N₀ ≤ P.N → P.i+1 ≤ P.J →
      ∀ geometry : P.GraphGeometry,
      P.envelope K L Ψ ≤ P.graphCoefficient geometry.p*
        (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*
          P.graphChild K L geometry.p Ψ)+((2:ℝ)^P.N)^(-T) := by
  obtain ⟨k,hmin,herr⟩ := exists_policy_graph_error_order m hσ (T+1) minOrder
  obtain ⟨B,Z,H,C,hB,hZ,hH,hC,hgraph⟩ := exists_jetState_graph_step hpublished
    (m+1) K k (by omega) φ Ψ hφ hΨ hpos hzero hW hΨW hsupp
    (by positivity : 0 < 20*σ) (T+1+(11*(m+3):ℕ))
  obtain ⟨Hcap,hHcap,hcaps⟩ := exists_controlled_cap_partition (m+1) k
  let c₀ : ℝ := 1/4
  let Cgeo : ℝ := 1+4*Real.sqrt (m+3:ℕ)
  let Cap : ℝ := (4*c₀⁻¹+5)^(m+3)
  let V : ℝ := 16*Cgeo*(4+c₀⁻¹)
  let E : ℝ := Cap^2*((H*(4^k*Hcap)*(sphereMeasure (m+3)).real univ*(4*W))*V^k+
    C*((sphereMeasure (m+3)).real univ)^2)
  obtain ⟨Nerr,hNerr⟩ := Regularization.fixed_constant_absorbed (by norm_num : (0:ℝ) < 1) E
  obtain ⟨Nlarge,hNlarge⟩ := Regularization.fixed_constant_absorbed
    (by positivity : 0 < 20*σ) (40*Real.sqrt (m+3:ℕ)+4*Real.pi)
  let Nlist := Classical.choose (eventual_descriptor_list_scale 3 hB hσ)
  let Nwidth := Classical.choose (uniform_graph_parallel_width (m+3) hσ hJ)
  refine ⟨k,Z,max (max Nerr Nlarge) (max Nlist Nwidth),hmin,hZ,?_⟩
  intro P hσP hJP hZP hN hi geometry
  have hNerrP : Nerr ≤ P.N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNlargeP : Nlarge ≤ P.N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNlistP : Nlist ≤ P.N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNwidthP : Nwidth ≤ P.N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hpσ : 0 < P.σ := by simpa only [hσP] using hσ
  have hpJ : 0 < P.J := by simpa only [hJP] using hJ
  have hnlist : Classical.choose (eventual_descriptor_list_scale 3 hB hpσ) ≤ P.N := by
    simpa only [hσP] using hNlistP
  have hnwidth : Classical.choose (uniform_graph_parallel_width (m+3) hpσ hpJ) ≤ P.N := by
    simpa only [hσP,hJP] using hNwidthP
  have hlarge := hNlarge P.N hNlargeP
  have hlarge₁ : 40*Real.sqrt (m+3:ℕ) ≤ ((2:ℝ)^P.N)^(20*P.σ) := by
    rw [hσP]
    linarith [Real.pi_pos]
  have hlarge₂ : 4*Real.pi ≤ ((2:ℝ)^P.N)^(20*P.σ) := by
    rw [hσP]
    linarith [Real.sqrt_nonneg (m+3:ℕ)]
  have hc₀ : 0 < c₀ := by norm_num [c₀]
  have hcsmall : c₀ ≤ 1/2 := by norm_num [c₀]
  have hCgeo : 1 ≤ Cgeo := by dsimp [Cgeo]; linarith [Real.sqrt_nonneg (m+3:ℕ)]
  have hCdim : 4*Real.sqrt (m+3:ℕ) ≤ Cgeo := by dsimp [Cgeo]; linarith
  have hpN : geometry.p ≤ P.N := geometry.pN
  have hscale := policy_graph_scale_data (m+3) P.N_pos hpσ hc₀ hcsmall hCgeo hCdim
    geometry.depth geometry.length geometry.frequency hlarge₁ hlarge₂
  obtain ⟨S,η,hcard,hone,hnonneg,hcontrol⟩ := hcaps
    (policyGraphRadius P.N P.a geometry.p P.σ c₀) hscale.1
    (hscale.2.1.trans (by norm_num))
  let G := P.graphDataAt k B hB hpσ hpJ hi hnlist hnwidth geometry c₀ Cgeo Hcap
    hc₀ hcsmall hCgeo hCdim hHcap hlarge₁ hlarge₂ S η hcontrol hnonneg hone
  have hGN : G.N = P.N := rfl
  have hcap : (G.caps.card:ℝ) ≤ Cap*((2:ℝ)^G.N)^(m+3) :=
    policyGraphCap_count hpN hpσ.le hc₀ hcard
  have hratio : 16*G.Dgraph/((2:ℝ)^G.v*G.τ) ≤ V*((2:ℝ)^G.N)^(-(26*σ)) := by
    change 16*policyGraphScale P.N P.a geometry.p P.longest P.σ c₀ Cgeo /
      ((2:ℝ)^(P.t:ℝ)*policyGraphWidth P.N geometry.p P.σ) ≤ _
    simpa only [V,hσP,Real.rpow_natCast,hGN,neg_mul] using hscale.2.2.2.2.2.2.2.2
  have htN : G.v ≤ G.N := Nat.cast_le.mpr (P.base_right.trans P.base_N)
  have he := herr hH hC.le hW (show 0 ≤ Cap by dsimp [Cap]; positivity)
    (show 0 ≤ V by dsimp [V]; positivity) G htN hcap hratio
  have he' : G.error H C W (T+1+(11*(m+3):ℕ)) ≤ ((2:ℝ)^P.N)^(-T) := by
    apply he.trans
    change E*((2:ℝ)^P.N)^(-(T+1)) ≤ _
    calc
      _ ≤ ((2:ℝ)^P.N)^1*((2:ℝ)^P.N)^(-(T+1)) :=
        mul_le_mul_of_nonneg_right (hNerr P.N hNerrP) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^P.N)]; congr 1; ring
  have hfinite := PlanarFalconer.sourceAngularShellMeasure_finite (P.t:ℝ) Ψ hW hΨW
    (fun u hu => by
      by_contra hn
      exact (not_lt_of_ge hu.le) (hsupp u hn).2)
  rw [← hσP] at hgraph
  have hg := hgraph G hfinite
  rw [← hZP] at hg
  change P.envelope K k Ψ ≤ P.graphCoefficient geometry.p*
    (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*
      P.graphChild K k geometry.p Ψ)+G.error H C W (T+1+(11*(m+3):ℕ)) at hg
  exact hg.trans (add_le_add le_rfl he')
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem exists_policy_graph_recurrence_at
    (hpublished : PublishedGnomonicSurface) (m K : ℕ)
    {lam σ ε : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ) (hε : 0 < ε)
    {J : ℕ} (hJ : 0 < J) (T : ℝ)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ u, Ψ u ≤ W)
    (hsupp : ∀ u, Ψ u ≠ 0 → u ∈ Ioo (1/4:ℝ) 4) (minOrder : ℕ) :
    ∃ (L : ℕ) (Z : ℝ) (N₀ : ℕ), minOrder ≤ L ∧ 1 ≤ Z ∧
      ∀ (P : PolicyJetData m), P.lam = lam → P.σ = σ → P.J = J → P.Z = Z →
      N₀ ≤ P.N → P.i+1 ≤ P.J → ∀ geometry : P.GraphGeometry,
      ∀ M : ℝ, 0 ≤ M →
      (∀ row, ∀ hrow : row ∈
        (P.Q.descendant P.X).occupiedPaths P.ρ (geometry.p-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (geometry.p-P.a),
        P.directWeight geometry.p lam σ ε *
          (P.child geometry.p geometry.ap row hrow).envelope K L Ψ ≤ M) →
      P.envelope K L Ψ ≤ M+((2:ℝ)^P.N)^(-T) := by
  obtain ⟨L,Z,Ngraph,hL,hZ,hgraph⟩ := exists_policy_graph_step_at hpublished m K hσ hJ T
    φ Ψ hφ hΨ hpos hzero hW hΨW hsupp minOrder
  obtain ⟨Ncoeff,hcoeff⟩ := eventual_policy_graph_coefficient m K hlam hσ.le hε
  refine ⟨L,Z,max Ngraph Ncoeff,hL,hZ,?_⟩
  intro P hLam hσP hJP hZP hN hi geometry M hM hchildren
  let w := P.directWeight geometry.p lam σ ε
  have hw : 0 < w := by dsimp [w,PolicyJetData.directWeight]; positivity
  have hchild : P.graphChild K L geometry.p Ψ ≤ M/w := by
    apply P.graphChild_le K L geometry.p geometry.ap Ψ (div_nonneg hM hw.le)
    intro row hrow
    apply (le_div_iff₀ hw).mpr
    simpa only [w,mul_comm] using hchildren row hrow
  have hweighted : w*P.graphChild K L geometry.p Ψ ≤ M := by
    simpa only [mul_comm] using (le_div_iff₀ hw).mp hchild
  have hcost := hcoeff P hLam hσP ((le_max_right _ _).trans hN) geometry.p
  have hchild0 : 0 ≤ P.graphChild K L geometry.p Ψ :=
    childJetStateMaximum_nonneg (m+1) K L 1 _ P.Q P.ρ _ P.N P.σ P.J P.i P.masks P.Z
      P.X P.Y (geometry.p-P.a) _ geometry.p P.t Ψ
  have hg := hgraph P hσP hJP hZP ((le_max_left _ _).trans hN) hi geometry
  calc
    _ ≤ P.graphCoefficient geometry.p*
        (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*
          P.graphChild K L geometry.p Ψ)+((2:ℝ)^P.N)^(-T) := hg
    _ = (P.graphCoefficient geometry.p*
        (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2))*
          P.graphChild K L geometry.p Ψ+((2:ℝ)^P.N)^(-T) := by ring
    _ ≤ w*P.graphChild K L geometry.p Ψ+((2:ℝ)^P.N)^(-T) :=
      add_le_add (mul_le_mul_of_nonneg_right hcost hchild0) le_rfl
    _ ≤ _ := add_le_add hweighted le_rfl
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
open PlanarFalconer (PolicyDescriptor policyDepth)
namespace PolicyJetData
variable {m : ℕ}
theorem directWeight_shift (P : PolicyJetData m) (p : ℕ) (lam σ ε δ : ℝ) :
    ((2:ℝ)^P.N)^δ*P.directWeight p lam σ ε = P.directWeight p lam σ (ε+δ) := by
  unfold directWeight
  rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^P.N)]
  congr 1
  ring
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (policyDepth)
namespace PolicyJetData
variable {m : ℕ}
theorem suffixWeight_eq_branchExponent (P : PolicyJetData m) (p : ℕ) (lam σ ε : ℝ)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N) :
    P.suffixWeight p lam σ ε = ((2:ℝ)^P.N)^(PlanarFalconer.branchExponent P.policy
      (dimensionalBranchReserve (m+3) lam σ) σ ε (.D P.a P.t P.i) (.suffix) (.D P.a p (P.i+1))) := by
  unfold suffixWeight PlanarFalconer.branchExponent PlanarFalconer.branchCost
  simp only [PlanarFalconer.BranchState.start,PlanarFalconer.BranchState.finish,
    sub_self,mul_zero,zero_add,reduceCtorEq,ite_false,hprofile]
  rfl
end PolicyJetData
theorem exists_policy_positive_suffix_recurrence (m : ℕ) {lam σ ε : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 < σ) (hε : 0 < ε) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ P : PolicyJetData m,
      P.lam = lam → P.σ = σ → P.J = J → N₀ ≤ P.N → P.i ≤ P.J →
      P.a+100*P.q < P.t → P.a+P.t < 2*policyDepth P.policy P.N P.q P.a P.t →
      125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
      ∀ (w₀ : Sphere (m+3)),
      P.positiveCount w₀ ≤ P.suffixWeight (policyDepth P.policy P.N P.q P.a P.t) lam σ ε *
        (positiveCollisionCount w₀ P.Q P.ρ (fun u => P.profile (u/P.N)) P.policy
          P.N P.σ P.J (P.i+1) P.q P.a (policyDepth P.policy P.N P.q P.a P.t) P.X P.Y).toReal := by
  obtain ⟨Ns,hs⟩ := uniform_policy_suffix_count (d := m+3) hσ hJ
  let C : ℝ := ((PlanarFalconer.bandOffsets (100*(((m+3:ℕ):ℝ)+1))).card:ℝ)*
    ((PlanarFalconer.bandOffsets 3).card:ℝ)
  obtain ⟨Nc,hc⟩ := Regularization.fixed_constant_absorbed hε C
  refine ⟨max Ns Nc,?_⟩
  intro P _hLam hσP hJP hN hi hwide hside hlo w₀
  let := P.regular.probability
  have hbound := hs P.N ((le_max_left _ _).trans hN) P.Q P.unit P.ρ
    (fun u => P.profile (u/P.N)) P.policy P.q P.a (policyDepth P.policy P.N P.q P.a P.t)
    P.t P.i P.q_pos (P.base_right.trans P.base_N) hwide rfl hside
    (by simpa only [hJP] using hi) w₀ P.X P.Y P.X_length P.Y_length hlo
  rw [← hσP,← hJP] at hbound
  have ht := ENNReal.toReal_mono (by
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) ENNReal.ofReal_ne_top
    · exact positiveCollisionCount_ne_top w₀ P.Q P.ρ (fun u => P.profile (u/P.N)) P.policy
        P.N P.σ P.J (P.i+1) P.q P.a (policyDepth P.policy P.N P.q P.a P.t) P.X P.Y) hbound
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2:ℝ)^P.N)^(
      Regularization.profileDrop (fun u => P.profile (u/P.N)) P.N (((m+3:ℕ):ℝ)/2)
        (policyDepth P.policy P.N P.q P.a P.t) P.t+1000*(((m+3:ℕ):ℝ)+1)*P.σ))] at ht
  have hcoeff : C*((2:ℝ)^P.N)^(
      Regularization.profileDrop (fun u => P.profile (u/P.N)) P.N (((m+3:ℕ):ℝ)/2)
        (policyDepth P.policy P.N P.q P.a P.t) P.t+1000*(((m+3:ℕ):ℝ)+1)*P.σ) ≤
      P.suffixWeight (policyDepth P.policy P.N P.q P.a P.t) lam σ ε := by
    unfold PolicyJetData.suffixWeight
    rw [hσP]
    calc
      _ ≤ ((2:ℝ)^P.N)^ε*((2:ℝ)^P.N)^(
          Regularization.profileDrop (fun u => P.profile (u/P.N)) P.N (((m+3:ℕ):ℝ)/2)
            (policyDepth P.policy P.N P.q P.a P.t) P.t+1000*(((m+3:ℕ):ℝ)+1)*σ) :=
        mul_le_mul_of_nonneg_right (hc P.N ((le_max_right _ _).trans hN)) (by positivity)
      _ = ((2:ℝ)^P.N)^(ε+(
          Regularization.profileDrop (fun u => P.profile (u/P.N)) P.N (((m+3:ℕ):ℝ)/2)
            (policyDepth P.policy P.N P.q P.a P.t) P.t+1000*(((m+3:ℕ):ℝ)+1)*σ)) :=
        (Real.rpow_add (by positivity) _ _).symm
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        have hr := graph_loss_le_branch_reserve (m+3) hlam hσ.le
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m+3)) hσ.le]
  change _ ≤ (C*_)*_ at ht
  exact ht.trans (mul_le_mul_of_nonneg_right hcoeff ENNReal.toReal_nonneg)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
namespace PolicyJetData
variable {m : ℕ}
theorem collisionTerm_eq (P : PolicyJetData m) (K : ℕ) (B : ℝ) {C : ℝ}
    (hC : 0 ≤ C) (w₀ : Sphere (m+3)) (b : ℕ) :
    P.collisionTerm w₀ (C*(B^K*P.Z⁻¹)^4) b =
      ENNReal.ofReal (P.collisionCoefficient K B C b)*
        farCollisionMaximum w₀ P.Q P.ρ (fun t => P.profile (t/P.N))
          P.policy P.N P.σ P.J (P.i+1) P.q b P.t P.X P.Y (b-P.a) := by
  unfold collisionTerm collisionCoefficient
  rw [← ENNReal.ofReal_toReal PlanarFalconer.binKernelConstant_ne_top,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 2
  ac_rfl
end PolicyJetData
theorem eventual_policy_far_coefficient (m K : ℕ) {B C lam σ ε : ℝ}
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (P : PolicyJetData m), P.lam = lam → 1 ≤ P.Z → N₀ ≤ P.N →
      ∀ b : ℕ, P.collisionCoefficient K B C b ≤ P.farWeight b lam σ ε := by
  let A : ℝ := C*(B^K)^4*((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)*
    PlanarFalconer.binKernelConstant.toReal
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hε A
  refine ⟨N₀,?_⟩
  intro P hLam hZ hN b
  have hz : P.Z⁻¹ ≤ 1 := (inv_le_one₀ P.Z_pos).mpr hZ
  have hb : 0 ≤ B^K := pow_nonneg (zero_le_one.trans hB) K
  have hpower : (B^K*P.Z⁻¹)^4 ≤ (B^K)^4 := by
    apply pow_le_pow_left₀ (by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hb
  have hA : C*(B^K*P.Z⁻¹)^4*((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)*
      PlanarFalconer.binKernelConstant.toReal ≤ A := by
    dsimp [A]
    gcongr
  have hloss := near_loss_le_branch_reserve (m+3) hlam hσ
  unfold PolicyJetData.collisionCoefficient PolicyJetData.farWeight
  rw [hLam]
  calc
    _ ≤ A*((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N b-
        profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*lam) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    _ ≤ ((2:ℝ)^P.N)^ε*((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N b-
        profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*lam) :=
      mul_le_mul_of_nonneg_right (hN₀ P.N hN) (by positivity)
    _ = ((2:ℝ)^P.N)^(ε+(-2*(profileExcess (d := m+3) P.profile P.N b-
        profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*lam)) :=
      (Real.rpow_add (by positivity) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
theorem eventual_policy_collisionTerm_payment (m K : ℕ) {B C lam σ ε : ℝ}
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (P : PolicyJetData m), P.lam = lam → 1 ≤ P.Z → N₀ ≤ P.N →
      ∀ (w₀ : Sphere (m+3)) (b : ℕ),
      P.collisionTerm w₀ (C*(B^K*P.Z⁻¹)^4) b ≤
        ENNReal.ofReal (((2:ℝ)^P.N)^(-ε/2)) *
          (ENNReal.ofReal (P.farWeight b lam σ ε)*
            farCollisionMaximum w₀ P.Q P.ρ (fun t => P.profile (t/P.N))
              P.policy P.N P.σ P.J (P.i+1) P.q b P.t P.X P.Y (b-P.a)) := by
  obtain ⟨N₀,hN₀⟩ := eventual_policy_far_coefficient m K hB hC hlam hσ (half_pos hε)
  refine ⟨N₀,?_⟩
  intro P hLam hZ hN w₀ b
  rw [P.collisionTerm_eq K B hC w₀ b,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply (hN₀ P hLam hZ hN b).trans_eq
  unfold PolicyJetData.farWeight
  rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^P.N)]
  congr 1
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (BranchState BranchStep BranchLabel branchExponent branchCost descriptorAnchor)
namespace PolicyJetData
variable {m : ℕ}
theorem branchState_valid (P : PolicyJetData m) (hat : P.a ≤ P.t)
    (hbase : (P.t₀:ℝ) ≤ P.t+P.σ*P.N) : P.branchState.Valid P.N P.σ :=
  ⟨P.base_left,hat,P.base_right,P.base_N,hbase⟩
theorem direct_branch (P : PolicyJetData m) (hwide : P.a+100*P.q < P.t)
    {d : PlanarFalconer.PolicyDescriptor}
    (hd : PlanarFalconer.DirectPolicyWitness P.policy P.N P.q P.a₀ P.t₀ P.a P.t P.σ d) :
    BranchStep P.policy P.N P.q P.σ P.branchState .direct
      (.H P.a₀ P.t₀ (descriptorAnchor d) P.t P.i) := BranchStep.direct hwide hd
theorem near_branch (P : PolicyJetData m) (hwide : P.a+100*P.q < P.t)
    (hnear : P.a < P.splitDepth) :
    BranchStep P.policy P.N P.q P.σ P.branchState .near
      (.H P.a₀ P.t₀ P.splitDepth P.t P.i) := BranchStep.near hwide hnear
theorem far_branch (P : PolicyJetData m) (hwide : P.a+100*P.q < P.t)
    (hnear : P.a < P.splitDepth) {b : ℕ}
    (hb : b ∈ Finset.Icc (P.a+9) (P.splitDepth+6)) :
    BranchStep P.policy P.N P.q P.σ P.branchState .far (.D b P.t (P.i+1)) :=
  BranchStep.far hwide hnear hb
theorem directWeight_eq_branchExponent (P : PolicyJetData m) (p : ℕ) (lam σ ε : ℝ)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N) :
    P.directWeight p lam σ ε = ((2:ℝ)^P.N)^(branchExponent P.policy
      (dimensionalBranchReserve (m+3) lam σ) σ ε P.branchState .direct
        (.H P.a₀ P.t₀ p P.t P.i)) := by
  simp only [directWeight,branchExponent,branchCost,branchState,BranchState.start,
    reduceCtorEq,ite_false,hprofile]
theorem nearWeight_eq_branchExponent (P : PolicyJetData m) (lam σ ε : ℝ)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N) :
    P.farWeight P.splitDepth lam σ ε = ((2:ℝ)^P.N)^(branchExponent P.policy
      (dimensionalBranchReserve (m+3) lam σ) σ ε P.branchState .near
        (.H P.a₀ P.t₀ P.splitDepth P.t P.i)) := by
  simp only [farWeight,branchExponent,branchCost,branchState,BranchState.start,
    reduceCtorEq,ite_false,hprofile,add_zero]
theorem farWeight_eq_branchExponent (P : PolicyJetData m) (b : ℕ) (lam σ ε : ℝ)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N) :
    P.farWeight b lam σ ε = ((2:ℝ)^P.N)^(branchExponent P.policy
      (dimensionalBranchReserve (m+3) lam σ) σ ε P.branchState .far (.D b P.t (P.i+1))) := by
  simp only [farWeight,branchExponent,branchCost,branchState,BranchState.start,
    reduceCtorEq,ite_false,hprofile,add_zero]
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (BranchState BranchStep BranchLabel branchExponent branchCost policyDepth)
namespace PolicyJetData
variable {m : ℕ}
theorem positiveBranchState_valid (P : PolicyJetData m) (hat : P.a ≤ P.t) :
    P.positiveBranchState.Valid P.N P.σ := ⟨hat,P.base_right.trans P.base_N⟩
theorem positive_low_branch (P : PolicyJetData m) (hwide : P.a+100*P.q < P.t)
    {v : ℕ} (hv : v ∈ Finset.Ioc P.a P.t) (hgap : P.σ*P.N ≤ (P.t:ℝ)-v) :
    BranchStep P.policy P.N P.q P.σ P.positiveBranchState .low
      (P.positiveSuccessor v ((Finset.mem_Ioc.mp hv).2.trans P.base_right) (P.i+1)).positiveBranchState :=
  BranchStep.low hwide hv hgap
theorem positive_suffix_branch (P : PolicyJetData m) (hwide : P.a+100*P.q < P.t)
    (hside : P.a+P.t < 2*policyDepth P.policy P.N P.q P.a P.t) :
    BranchStep P.policy P.N P.q P.σ P.positiveBranchState .suffix
      (.D P.a (policyDepth P.policy P.N P.q P.a P.t) (P.i+1)) :=
  BranchStep.suffix hwide hside
theorem positive_high_branch (P : PolicyJetData m) (hwide : P.a+100*P.q < P.t)
    (hside : 2*policyDepth P.policy P.N P.q P.a P.t ≤ P.a+P.t)
    (hleft : P.a₀ = P.a) (hright : P.t₀ = P.t)
    {v : ℕ} (hv : v ∈ Finset.Ioc P.a P.t) (hgap : (P.t:ℝ)-v < P.σ*P.N)
    (hap : P.a ≤ policyDepth P.policy P.N P.q P.a P.t)
    (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hrow : row ∈ (P.Q.descendant P.X).occupiedPaths P.ρ
      (policyDepth P.policy P.N P.q P.a P.t-P.a) ×ˢ
        (P.Q.descendant P.Y).occupiedPaths P.ρ (policyDepth P.policy P.N P.q P.a P.t-P.a)) :
    BranchStep P.policy P.N P.q P.σ P.positiveBranchState .high
      (((P.atFrequency v ((Finset.mem_Ioc.mp hv).2.trans P.base_right)).child
        (policyDepth P.policy P.N P.q P.a P.t) hap row hrow).branchState) := by
  change BranchStep P.policy P.N P.q P.σ (.D P.a P.t P.i) .high
    (.H P.a₀ P.t₀ (policyDepth P.policy P.N P.q P.a P.t) v P.i)
  rw [hleft,hright]
  exact BranchStep.high hwide hside hv hgap
theorem directWeight_eq_high_branchExponent (P : PolicyJetData m) (p v : ℕ) (lam σ ε : ℝ)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N) :
    P.directWeight p lam σ ε = ((2:ℝ)^P.N)^(branchExponent P.policy
      (dimensionalBranchReserve (m+3) lam σ) σ ε P.positiveBranchState .high
        (.H P.a P.t p v P.i)) := by
  simp only [directWeight,branchExponent,branchCost,positiveBranchState,BranchState.start,
    reduceCtorEq,ite_false,hprofile]
theorem low_branchExponent (P : PolicyJetData m) (v : ℕ) (lam σ ε : ℝ) :
    branchExponent P.policy lam σ ε P.positiveBranchState .low (.D P.a v (P.i+1)) = ε := by
  simp only [branchExponent,branchCost,positiveBranchState,BranchState.start,sub_self,
    mul_zero,zero_add,ite_true]
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace PolicyJetData
variable {m : ℕ}
theorem farPositiveSuccessor_geometry (P : PolicyJetData m) (a : ℕ) (ha : P.a ≤ a)
    (U : List (Fin (m+3) → Bool)) (hU : U.length = P.a)
    (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hr : row ∈ farCellPartners (P.Q.descendant U) P.ρ (a-P.a)) :
    let S := P.farPositiveSuccessor a ha U hU row hr
    125*(((m+3:ℕ):ℝ)+1)*(S.Q.descendant S.X).side ≤
        ‖(S.Q.descendant S.X).center-(S.Q.descendant S.Y).center‖ ∧
      ‖(S.Q.descendant S.X).center-(S.Q.descendant S.Y).center‖ ≤
        2000*(((m+3:ℕ):ℝ)+1)*(S.Q.descendant S.X).side := by
  intro S
  have hgeom := (Finset.mem_filter.mp hr).2
  have hlen := (by have hp := Finset.mem_product.mp (Finset.mem_filter.mp hr).1; exact ⟨(mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp.1).1, (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp.2).1⟩ : row.1.length = a-P.a ∧ row.2.length = a-P.a).1
  have hside : ((P.Q.descendant U).descendant row.1).side =
      (P.Q.descendant U).side/(2:ℝ)^(a-P.a) := by rw [DyadicCube.descendant_side,hlen]
  change 125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant (U++row.1)).side ≤
      ‖(P.Q.descendant (U++row.1)).center-(P.Q.descendant (U++row.2)).center‖ ∧
    ‖(P.Q.descendant (U++row.1)).center-(P.Q.descendant (U++row.2)).center‖ ≤
      2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant (U++row.1)).side
  simp only [DyadicCube.descendant_append,hside]
  rw [norm_sub_rev]
  constructor
  · convert hgeom.1 using 1 <;> (first | rfl | ring)
  · have hp : 0 < (P.Q.descendant U).side :=
      P.Q.descendant_side_pos (by rw [P.unit]; norm_num) U
    calc
      _ ≤ 1100*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant U).side/(2:ℝ)^(a-P.a) := hgeom.2
      _ = 1100*(((m+3:ℕ):ℝ)+1)*((P.Q.descendant U).side/(2:ℝ)^(a-P.a)) := by ring
      _ ≤ _ := by gcongr; norm_num
theorem farCollisionMaximum_le_positive_successors (P : PolicyJetData m) (a : ℕ) (ha : P.a ≤ a)
    (w₀ : Sphere (m+3)) (M : ℝ)
    (hX : ∀ row, ∀ hr : row ∈ farCellPartners (P.Q.descendant P.X) P.ρ (a-P.a),
      (P.farPositiveSuccessor a ha P.X P.X_length row hr).positiveCount w₀ ≤ M)
    (hY : ∀ row, ∀ hr : row ∈ farCellPartners (P.Q.descendant P.Y) P.ρ (a-P.a),
      (P.farPositiveSuccessor a ha P.Y P.Y_length row hr).positiveCount w₀ ≤ M) :
    farCollisionMaximum w₀ P.Q P.ρ (fun u => P.profile (u/P.N)) P.policy
      P.N P.σ P.J (P.i+1) P.q a P.t P.X P.Y (a-P.a) ≤ ENNReal.ofReal M := by
  let := P.regular.probability
  unfold farCollisionMaximum
  apply Finset.sup_le
  intro z hz
  have hz' := Finset.mem_product.mp hz
  apply max_le
  · rw [← ENNReal.ofReal_toReal (positiveCollisionCount_ne_top w₀ P.Q P.ρ
      (fun u => P.profile (u/P.N)) P.policy P.N P.σ P.J (P.i+1) P.q a P.t
      (P.X++z.1.1) (P.X++z.1.2))]
    exact ENNReal.ofReal_le_ofReal (hX z.1 hz'.1)
  · rw [← ENNReal.ofReal_toReal (positiveCollisionCount_ne_top w₀ P.Q P.ρ
      (fun u => P.profile (u/P.N)) P.policy P.N P.σ P.J (P.i+1) P.q a P.t
      (P.Y++z.2.1) (P.Y++z.2.2))]
    exact ENNReal.ofReal_le_ofReal (hY z.2 hz'.2)
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
open PlanarFalconer (policyDepth)
theorem PolicyJetData.envelope_nonneg {m : ℕ} (P : PolicyJetData m) (K L : ℕ) (Ψ : ℝ → ℝ) :
    0 ≤ P.envelope K L Ψ := by
  classical
  unfold envelope jetStateEnvelope
  by_cases hb : BddAbove (jetStateValues (m+1) K L 1 P.list P.list P.Q P.ρ
      (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks P.Z
      (P.ρ.restrict (P.Q.descendant P.X).carrier)
      (P.ρ.restrict (P.Q.descendant P.Y).carrier)
      (profileModelMass P.profile P.N P.a) (profileModelMass P.profile P.N P.a) P.a P.t Ψ)
  · exact le_csSup hb (Or.inl rfl)
  · rw [csSup_of_not_bddAbove hb,Real.sSup_empty]
theorem PolicyGraphBound.weaken {m K L J N₀ : ℕ} {lam σ ε ε' T T' Z : ℝ} {Ψ : ℝ → ℝ}
    (h : PolicyGraphBound m K L J lam σ ε T Z N₀ Ψ) (he : ε ≤ ε') (hT : T' ≤ T) :
    PolicyGraphBound m K L J lam σ ε' T' Z N₀ Ψ := by
  intro P hLam hσ hJ hZ hN hi geometry M hM hchildren
  have hR : 1 ≤ (2:ℝ)^P.N := one_le_pow₀ (by norm_num)
  have hchild : ∀ row, ∀ hrow : row ∈
      (P.Q.descendant P.X).occupiedPaths P.ρ (geometry.p-P.a) ×ˢ
        (P.Q.descendant P.Y).occupiedPaths P.ρ (geometry.p-P.a),
      P.directWeight geometry.p lam σ ε *
        (P.child geometry.p geometry.ap row hrow).envelope K L Ψ ≤ M := by
    intro row hrow
    apply (mul_le_mul_of_nonneg_right ?_
      ((P.child geometry.p geometry.ap row hrow).envelope_nonneg K L Ψ)).trans (hchildren row hrow)
    unfold PolicyJetData.directWeight
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have herr : ((2:ℝ)^P.N)^(-T) ≤ ((2:ℝ)^P.N)^(-T') :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  exact (h P hLam hσ hJ hZ hN hi geometry M hM hchild).trans (add_le_add_right herr M)
theorem exists_policy_prefix_common_budgets
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ ε : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hε : 0 < ε)
    {J : ℕ} (hJ : 0 < J) (T δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ := 0) :
    ∃ K : ℕ, minJet ≤ K ∧ ∀ minOrder : ℕ, ∃ (L : ℕ) (Z : ℝ) (N₀ : ℕ), minOrder ≤ L ∧ 1 ≤ Z ∧
      PolicyGraphBound m K L J lam σ (ε/2) (T+1+ε/2) Z N₀ Ψ ∧
      ∀ (P : PolicyJetData m) (hσP : P.σ = σ), P.lam = lam → P.J = J → P.Z = Z → N₀ ≤ P.N →
      P.i+1 ≤ P.J →
      (∀ b ∈ P.list, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      (∀ᵐ z ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
        (P.ρ.restrict (P.Q.descendant P.Y).carrier),
        δ ≤ dist z.1 z.2*(2:ℝ)^P.a ∧ dist z.1 z.2*(2:ℝ)^P.a ≤ W) →
      125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
      ∀ (hleft : P.a₀ = P.a) (hwide : P.a+100*P.q < P.t₀)
        (hq : P.σ*(P.N:ℝ) ≤ P.q) (hhigh : (P.t₀:ℝ) ≤ P.t+P.σ*P.N),
      ∀ hprefix : 2*policyDepth P.policy P.N P.q P.a P.t₀ ≤ P.a+P.t₀,
      let geometry := P.prefixGeometry (by simpa only [hσP] using hσ)
        hleft hwide hq hhigh hprefix
      ∀ M : ℝ, 0 ≤ M →
      (∀ row, ∀ hrow : row ∈
        (P.Q.descendant P.X).occupiedPaths P.ρ (geometry.p-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (geometry.p-P.a),
        P.directWeight geometry.p lam σ ε *
          (P.child geometry.p geometry.ap row hrow).envelope K L Ψ ≤ M) →
      ∀ w₀ : Sphere (m+3),
      (2:ℝ)^(-(P.a:ℝ))*
        (∫ r in Icc ((2:ℝ)^((P.t:ℝ)-1)) ((2:ℝ)^((P.t:ℝ)+1)),
          ‖charFun (maskedCellDistance w₀ P.Q P.ρ P.profile P.N P.σ P.J P.i P.a P.list
            P.masks (P.Q.descendant P.X) (P.Q.descendant P.Y)) r‖^2) ≤
      M+((2:ℝ)^P.N)^(-T) := by
  obtain ⟨K,hminJet,hconversion⟩ := exists_policy_scalar_conversion hgnomonic hquadratic m hσ hσ1
    (half_pos hε) lam (T+1) δ W hδ hW Ψ hΨ hpos hzero hone hV hΨV hsupp minJet
  refine ⟨K,hminJet,?_⟩
  intro minOrder
  obtain ⟨L,Z,Ng,hL,hZ,hgraph⟩ := exists_policy_graph_recurrence_at hgnomonic m K hlam hσ
    (half_pos hε) hJ (T+1+ε/2) φ Ψ hφ hΨ hpos hzero hV hΨV hsupp minOrder
  obtain ⟨Nc,hconvert⟩ := hconversion L Z (zero_lt_one.trans_le hZ)
  refine ⟨L,Z,max 1 (max Ng Nc),hL,hZ,?_,?_⟩
  · intro P hLam hσP hJP hZP hN
    exact hgraph P hLam hσP hJP hZP ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  · intro P hσP hLam hJP hZP hN hi hcover hsep hcenter hleft hwide hq hhigh hprefix
    let geometry := P.prefixGeometry (by simpa only [hσP] using hσ) hleft hwide hq hhigh hprefix
    dsimp only
    intro M hM hchildren w₀
    let c : ℝ := ((2:ℝ)^P.N)^(ε/2)
    have hc : 0 < c := by dsimp [c]; positivity
    have hinverse := policy_prefix_inverse_scales P (by simpa only [hσP] using hσ)
      hleft hwide hq hhigh
    have hs := hconvert P hσP hLam hZP
      ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
      hcover hsep hcenter hinverse.1 hinverse.2 w₀
    have hchild : ∀ row, ∀ hrow : row ∈
        (P.Q.descendant P.X).occupiedPaths P.ρ (geometry.p-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (geometry.p-P.a),
        P.directWeight geometry.p lam σ (ε/2)*
          (P.child geometry.p geometry.ap row hrow).envelope K L Ψ ≤ M/c := by
      intro row hrow
      apply (le_div_iff₀ hc).mpr
      have he : c*P.directWeight geometry.p lam σ (ε/2) = P.directWeight geometry.p lam σ ε := by
        dsimp [c]
        rw [P.directWeight_shift]
        congr 1
        ring
      calc
        _ = (c*P.directWeight geometry.p lam σ (ε/2))*
            (P.child geometry.p geometry.ap row hrow).envelope K L Ψ := by ring
        _ ≤ M := by rw [he]; exact hchildren row hrow
    have hg := hgraph P hLam hσP hJP hZP
      ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) hi geometry
      (M/c) (div_nonneg hM hc.le) hchild
    have hbase : 2 ≤ (2:ℝ)^P.N := le_self_pow₀ (by norm_num) (by
      have hh : 1 ≤ P.N := (le_max_left _ _).trans hN
      omega)
    have herr : c*((2:ℝ)^P.N)^(-(T+1+ε/2))+((2:ℝ)^P.N)^(-(T+1)) ≤
        ((2:ℝ)^P.N)^(-T) := by
      have hpower : c*((2:ℝ)^P.N)^(-(T+1+ε/2)) = ((2:ℝ)^P.N)^(-(T+1)) := by
        dsimp [c]
        rw [← Real.rpow_add (by positivity)]
        congr 1
        ring
      rw [hpower]
      have heq : ((2:ℝ)^P.N)^(-T) = (2:ℝ)^P.N*((2:ℝ)^P.N)^(-(T+1)) := by
        symm
        calc
          _ = (((2:ℝ)^P.N)^1)*((2:ℝ)^P.N)^(-(T+1)) := by rw [Real.rpow_one]
          _ = ((2:ℝ)^P.N)^(1+(-(T+1))) := (Real.rpow_add (by positivity) _ _).symm
          _ = _ := by congr 1; ring
      rw [heq]
      nlinarith [mul_le_mul_of_nonneg_right hbase
        (show 0 ≤ ((2:ℝ)^P.N)^(-(T+1)) by positivity)]
    calc
      _ ≤ c*P.envelope K L Ψ+((2:ℝ)^P.N)^(-(T+1)) := hs
      _ ≤ c*(M/c+((2:ℝ)^P.N)^(-(T+1+ε/2)))+((2:ℝ)^P.N)^(-(T+1)) := by gcongr
      _ = M+(c*((2:ℝ)^P.N)^(-(T+1+ε/2))+((2:ℝ)^P.N)^(-(T+1))) := by
        rw [mul_add,mul_div_cancel₀ _ hc.ne']
        ring
      _ ≤ _ := add_le_add le_rfl herr
theorem exists_policy_positive_common_budgets
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ ε : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hε : 0 < ε)
    {J : ℕ} (hJ : 0 < J) (T : ℝ)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ := 0) :
    ∃ K : ℕ, minJet ≤ K ∧ ∀ minOrder : ℕ, ∃ (L : ℕ) (Z : ℝ) (N₀ : ℕ), minOrder ≤ L ∧ 1 ≤ Z ∧
      PolicyGraphBound m K L J lam σ ((ε/2)/2) ((T+ε/2)+1+(ε/2)/2) Z N₀ Ψ ∧
      ∀ P : PolicyJetData m, P.σ = σ → P.lam = lam → P.J = J → P.Z = Z → N₀ ≤ P.N →
      P.i+1 ≤ P.J → P.a₀ = P.a → P.t₀ = P.t → P.a+100*P.q < P.t →
      P.σ*(P.N:ℝ) ≤ P.q →
      2*policyDepth P.policy P.N P.q P.a P.t ≤ P.a+P.t →
      (∀ b ∈ P.list, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
      ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ ≤
        2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side →
      ∀ (w₀ : Sphere (m+3)) (M : ℝ), 0 ≤ M →
      ((2:ℝ)^P.N)^(4*(((m+3:ℕ):ℝ)+1)*lam+ε) ≤ M →
      (∀ v ∈ Finset.Ioc P.a P.t, σ*P.N ≤ (P.t:ℝ)-v →
        ((2:ℝ)^P.N)^ε*(positiveCollisionCount w₀ P.Q P.ρ
          (fun u => P.profile (u/P.N)) P.policy P.N P.σ P.J (P.i+1) P.q P.a v P.X P.Y).toReal ≤ M) →
      (∀ v, ∀ hv : v ∈ Finset.Ioc P.a P.t, (P.t:ℝ)-v < σ*P.N →
        ∀ p, p = policyDepth P.policy P.N P.q P.a P.t → ∀ hap : P.a ≤ p,
        ∀ row, ∀ hrow : row ∈ (P.Q.descendant P.X).occupiedPaths P.ρ (p-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (p-P.a),
        P.directWeight p lam σ ε *
          ((P.atFrequency v ((Finset.mem_Ioc.mp hv).2.trans P.base_right)).child p hap row hrow).envelope K L Ψ ≤ M) →
      P.positiveCount w₀ ≤ 3*M+((2:ℝ)^P.N)^(-T) := by
  let δ : ℝ := 100*(((m+3:ℕ):ℝ)+1)
  let W : ℝ := 2002*(((m+3:ℕ):ℝ)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨K,hminJet,hcommon⟩ := exists_policy_prefix_common_budgets
    hgnomonic hquadratic m hlam hσ hσ1 (half_pos hε) hJ (T+ε/2) δ W hδ hW
    φ Ψ hφ hΨ hpos hzero hone hV hΨV hsupp minJet
  refine ⟨K,hminJet,?_⟩
  intro minOrder
  obtain ⟨L,Z,Nshell,hL,hZ,hgraph,hshell⟩ := hcommon minOrder
  obtain ⟨C,hC,Nband,hband⟩ := exists_policy_positive_band_bound m hσ hJ
  obtain ⟨Ncost,hcost⟩ := PlanarFalconer.fixed_linear_subpower C hC.le (half_pos hε)
  refine ⟨L,Z,max Nshell (max Nband Ncost),hL,hZ,?_,?_⟩
  · intro P hLam hσP hJP hZP hN
    exact hgraph P hLam hσP hJP hZP ((le_max_left _ _).trans hN)
  · intro P hσP hLam hJP hZP hN hi hleft hright hwide hq hprefix hcover hlo hhi w₀ M hM hfloor hlow hchildren
    let := P.regular.probability
    let R : ℝ := (2:ℝ)^P.N
    let c : ℝ := R^(ε/2)
    have hc : 0 < c := by dsimp [c,R]; positivity
    have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
    have hRpos : 0 < R := zero_lt_one.trans_le hR
    have hsep : ∀ᵐ z ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
        (P.ρ.restrict (P.Q.descendant P.Y).carrier),
        δ ≤ dist z.1 z.2*(2:ℝ)^P.a ∧ dist z.1 z.2*(2:ℝ)^P.a ≤ W := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (P.Q.descendant P.X).measurable),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (P.Q.descendant P.Y).measurable)] with z hx hy
      exact separated_cell_distance_bounds P.Q P.unit P.a P.X P.Y
        P.X_length P.Y_length hlo hhi hx hy
    have hD : 0 ≤ M/c := div_nonneg hM hc.le
    have hlow' : ∀ v ∈ Finset.Ioc P.a P.t, σ*P.N ≤ (P.t:ℝ)-v →
        (positiveCollisionCount w₀ P.Q P.ρ (fun u => P.profile (u/P.N)) P.policy
          P.N P.σ P.J (P.i+1) P.q P.a v P.X P.Y).toReal ≤ M/c := by
      intro v hv hg
      apply (le_div_iff₀ hc).mpr
      have hp : c ≤ R^ε := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
      exact (mul_le_mul_of_nonneg_left hp ENNReal.toReal_nonneg).trans
        (by simpa only [mul_comm] using hlow v hv hg)
    have hhigh' : ∀ v ∈ Finset.Ioc P.a P.t, (P.t:ℝ)-v < σ*P.N →
        (2:ℝ)^(-(P.a:ℝ))*(∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^((v:ℝ)+1)),
          ‖charFun (P.maskedLaw w₀) r‖^2) ≤ M/c+R^(-(T+ε/2)) := by
      intro v hv hg
      let P' := P.atFrequency v ((Finset.mem_Ioc.mp hv).2.trans P.base_right)
      have hhigh : (P'.t₀:ℝ) ≤ P'.t+P'.σ*P'.N := by
        change (P.t₀:ℝ) ≤ (v:ℝ)+P.σ*P.N
        rw [hright,hσP]
        linarith
      have hwide' : P'.a+100*P'.q < P'.t₀ := by change P.a+100*P.q < P.t₀; rwa [hright]
      have hprefix' : 2*policyDepth P'.policy P'.N P'.q P'.a P'.t₀ ≤ P'.a+P'.t₀ := by
        change 2*policyDepth P.policy P.N P.q P.a P.t₀ ≤ P.a+P.t₀
        rwa [hright]
      let geometry := P'.prefixGeometry (by change 0 < P.σ; rwa [hσP]) hleft hwide' hq hhigh hprefix'
      have hh : ∀ row, ∀ hrow : row ∈
          (P'.Q.descendant P'.X).occupiedPaths P'.ρ (geometry.p-P'.a) ×ˢ
            (P'.Q.descendant P'.Y).occupiedPaths P'.ρ (geometry.p-P'.a),
          P'.directWeight geometry.p lam σ (ε/2)*
            (P'.child geometry.p geometry.ap row hrow).envelope K L Ψ ≤ M/c := by
        intro row hrow
        apply (le_div_iff₀ hc).mpr
        have hp : geometry.p = policyDepth P.policy P.N P.q P.a P.t := by
          change policyDepth P.policy P.N P.q P.a P.t₀ = _
          rw [hright]
        have hw : c*P'.directWeight geometry.p lam σ (ε/2) = P.directWeight geometry.p lam σ ε := by
          change ((2:ℝ)^P'.N)^(ε/2)*P'.directWeight geometry.p lam σ (ε/2) = _
          rw [P'.directWeight_shift]
          have he : ε/2+ε/2 = ε := by ring
          rw [he]
          rfl
        calc
          _ = (c*P'.directWeight geometry.p lam σ (ε/2))*
              (P'.child geometry.p geometry.ap row hrow).envelope K L Ψ := by ring
          _ ≤ M := by rw [hw]; exact hchildren v hv hg geometry.p hp geometry.ap row hrow
      exact hshell P' hσP hLam hJP hZP ((le_max_left _ _).trans hN) hi hcover hsep hlo
        hleft hwide' hq hhigh hprefix' (M/c) hD hh w₀
    have hF : R^(4*(((m+3:ℕ):ℝ)+1)*P.lam) ≤ M/c := by
      apply (le_div_iff₀ hc).mpr
      calc
        _ = R^(4*(((m+3:ℕ):ℝ)+1)*lam+ε/2) := by
          rw [hLam,← Real.rpow_add hRpos]
        _ ≤ R^(4*(((m+3:ℕ):ℝ)+1)*lam+ε) :=
          Real.rpow_le_rpow_of_exponent_le hR (by linarith)
        _ ≤ M := hfloor
    have hb := hband P hσP hJP ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
      hleft hright (by omega) hcover hlo hhi w₀ (M/c) (M/c+R^(-(T+ε/2))) hD
      (by positivity) hlow' hhigh'
    have hcost' := hcost P.N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have herr : c*R^(-(T+ε/2)) = R^(-T) := by
      dsimp [c]
      rw [← Real.rpow_add hRpos]
      congr 1
      ring
    calc
      _ ≤ C*(1+2*(P.N:ℝ))*(3*(M/c)+R^(-(T+ε/2))) := by
        apply hb.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        change R^(4*(((m+3:ℕ):ℝ)+1)*P.lam)+M/c+(M/c+R^(-(T+ε/2))) ≤ _
        linarith
      _ ≤ c*(3*(M/c)+R^(-(T+ε/2))) :=
        mul_le_mul_of_nonneg_right hcost' (by positivity)
      _ = 3*M+R^(-T) := by
        rw [mul_add,herr]
        congr 1
        field_simp
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace PolicyJetData
variable {m : ℕ}
theorem energy_farPositiveSuccessor (P : PolicyJetData m) (K L : ℕ)
    (Ψ : ℝ → ℝ) (w₀ : Sphere (m+3)) (a : ℕ) (ha : P.a ≤ a)
    (U : List (Fin (m+3) → Bool)) (hU : U.length = P.a)
    (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hr : row ∈ farCellPartners (P.Q.descendant U) P.ρ (a-P.a)) :
    PolicyEnergy K L Ψ w₀ P.context (.D a P.t (P.i+1))
      ((P.farPositiveSuccessor a ha U hU row hr).positiveCount w₀) := by
  have hg := P.farPositiveSuccessor_geometry a ha U hU row hr
  exact .positive (P.farPositiveSuccessor a ha U hU row hr) rfl rfl hg.1 hg.2
theorem energy_child (P : PolicyJetData m) (K L : ℕ) (Ψ : ℝ → ℝ) (w₀ : Sphere (m+3))
    (p : ℕ) (hap : P.a ≤ p)
    (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hr : row ∈ (P.Q.descendant P.X).occupiedPaths P.ρ (p-P.a) ×ˢ
      (P.Q.descendant P.Y).occupiedPaths P.ρ (p-P.a)) :
    PolicyEnergy K L Ψ w₀ P.context (.H P.a₀ P.t₀ p P.t P.i)
      ((P.child p hap row hr).envelope K L Ψ) := .angular (P.child p hap row hr)
theorem energy_positiveSuccessor (P : PolicyJetData m) (K L : ℕ)
    (Ψ : ℝ → ℝ) (w₀ : Sphere (m+3)) (v : ℕ) (hv : v ≤ P.t₀) (i : ℕ)
    (lower : 125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
      ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖)
    (upper : ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ ≤
      2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side) :
    PolicyEnergy K L Ψ w₀ P.context (.D P.a v i)
      ((P.positiveSuccessor v hv i).positiveCount w₀) :=
  .positive (P.positiveSuccessor v hv i) rfl rfl lower upper
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
theorem exists_policy_far_recurrence
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K : ℕ) {lam σ ε T : ℝ} (hlam : 0 ≤ lam)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hε : 0 < ε) (hT : 0 ≤ T)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ u, 0 ≤ Ψ u)
    (hsupp : ∀ u, Ψ u ≠ 0 → u ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ u, Ψ u ≤ W) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ N₀ : ℕ,
      ∀ (P : PolicyJetData m), P.lam = lam → P.σ = σ →
      N₀ ≤ P.N → ∀ hsplit : P.a < P.splitDepth, 1 ≤ P.Z →
      ∀ (w₀ : Sphere (m+3)) (M : ℝ), 0 ≤ M →
      (∀ row, ∀ hrow : row ∈
        (P.Q.descendant P.X).occupiedPaths P.ρ (P.splitDepth-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (P.splitDepth-P.a),
        P.farWeight P.splitDepth lam σ ε *
          (P.child P.splitDepth hsplit.le row hrow).envelope K L Ψ ≤ M) →
      (∀ b ∈ Finset.Icc (P.a+9) (P.splitDepth+6),
        ENNReal.ofReal (P.farWeight b lam σ ε)*
          farCollisionMaximum w₀ P.Q P.ρ (fun t => P.profile (t/P.N))
            P.policy P.N P.σ P.J (P.i+1) P.q b P.t P.X P.Y (b-P.a) ≤ ENNReal.ofReal M) →
      P.envelope K L Ψ ≤ 2*M+((2:ℝ)^P.N)^(-T) := by
  obtain ⟨L₀,hfar⟩ := exists_policy_far_step hgnomonic hquadratic m K hσ hσ1 hT
    hΨ hpos hsupp hW hΨW
  obtain ⟨Nnear,hnear⟩ := eventual_policy_near_coefficient m K hlam hσ.le hε
  obtain ⟨Npoly,hpoly⟩ := PlanarFalconer.fixed_polynomial_subpower 1 (half_pos hε)
  refine ⟨L₀,?_⟩
  intro L hL
  obtain ⟨B,C,Nfar,hB,hC,hstep⟩ := hfar L hL
  obtain ⟨Ncoeff,hcoeff⟩ := eventual_policy_collisionTerm_payment m K hB hC hlam hσ.le hε
  refine ⟨max 1 (max (max Nnear Npoly) (max Nfar Ncoeff)),?_⟩
  intro P hLam hσP hN hsplit hZ w₀ M hM hchildren hcollisions
  have hN1 : 1 ≤ P.N := (le_max_left _ _).trans hN
  have hNall := (le_max_right _ _).trans hN
  have hNnear : Nnear ≤ P.N := (le_max_left _ _).trans ((le_max_left _ _).trans hNall)
  have hNpoly : Npoly ≤ P.N := (le_max_right _ _).trans ((le_max_left _ _).trans hNall)
  have hNfar : Nfar ≤ P.N := (le_max_left _ _).trans ((le_max_right _ _).trans hNall)
  have hNcoeff : Ncoeff ≤ P.N := (le_max_right _ _).trans ((le_max_right _ _).trans hNall)
  have hweight : 0 < P.farWeight P.splitDepth lam σ ε := by
    unfold PolicyJetData.farWeight
    positivity
  have hchild : P.graphChild K L P.splitDepth Ψ ≤ M/P.farWeight P.splitDepth lam σ ε := by
    apply P.graphChild_le K L P.splitDepth hsplit.le Ψ (div_nonneg hM hweight.le)
    intro row hrow
    apply (le_div_iff₀ hweight).mpr
    simpa only [mul_comm] using hchildren row hrow
  have hweighted : P.farWeight P.splitDepth lam σ ε*P.graphChild K L P.splitDepth Ψ ≤ M := by
    simpa only [mul_comm] using (le_div_iff₀ hweight).mp hchild
  have hchild0 : 0 ≤ P.graphChild K L P.splitDepth Ψ :=
    childJetStateMaximum_nonneg (m+1) K L 1 _ P.Q P.ρ _ P.N P.σ P.J P.i P.masks P.Z
      P.X P.Y (P.splitDepth-P.a) _ P.splitDepth P.t Ψ
  have hnearM : P.nearBound K L Ψ ≤ M := by
    rw [P.nearBound_eq]
    calc
      _ = (((2*(10*((m+3)+1))+1)^(2*(m+3)):ℕ)*
          ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N P.splitDepth-
            profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*P.lam)*
          (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2))*
            P.graphChild K L P.splitDepth Ψ := by ring
      _ ≤ P.farWeight P.splitDepth lam σ ε*P.graphChild K L P.splitDepth Ψ :=
        mul_le_mul_of_nonneg_right (hnear P hLam hNnear) hchild0
      _ ≤ M := hweighted
  let S := Finset.Icc (P.a+9) (P.splitDepth+6)
  have hcard : S.card ≤ P.N+3 := by
    dsimp [S]
    rw [Nat.card_Icc]
    have hh : P.splitDepth ≤ P.t := Nat.sub_le _ _
    have ht := P.base_right.trans P.base_N
    omega
  have hpoly' : ((P.N+3:ℕ):ℝ) ≤ ((2:ℝ)^P.N)^(ε/2) := by
    apply (show ((P.N+3:ℕ):ℝ) ≤ 4*(P.N:ℝ)+1 from ?_).trans
      (by simpa only [pow_one] using hpoly P.N hNpoly)
    push_cast
    have hh : (1:ℝ) ≤ P.N := by exact_mod_cast hN1
    linarith
  have hcardE : (S.card:ℝ≥0∞) ≤ ENNReal.ofReal (((2:ℝ)^P.N)^(ε/2)) := by
    have hh := ENNReal.ofReal_le_ofReal ((Nat.cast_le.mpr hcard).trans hpoly')
    simpa only [ENNReal.ofReal_natCast] using hh
  have hsum : (∑ b ∈ S, P.collisionTerm w₀ (C*(B^K*P.Z⁻¹)^4) b) ≤ ENNReal.ofReal M := by
    calc
      _ ≤ ∑ _b ∈ S, ENNReal.ofReal (((2:ℝ)^P.N)^(-ε/2))*ENNReal.ofReal M := by
        apply Finset.sum_le_sum
        intro b hb
        exact (hcoeff P hLam hZ hNcoeff w₀ b).trans
          (mul_le_mul' le_rfl (hcollisions b hb))
      _ = (S.card:ℝ≥0∞)*(ENNReal.ofReal (((2:ℝ)^P.N)^(-ε/2))*ENNReal.ofReal M) := by simp
      _ ≤ ENNReal.ofReal (((2:ℝ)^P.N)^(ε/2))*
          (ENNReal.ofReal (((2:ℝ)^P.N)^(-ε/2))*ENNReal.ofReal M) :=
        mul_le_mul' hcardE le_rfl
      _ = ENNReal.ofReal M := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
        have hc : ((2:ℝ)^P.N)^(ε/2)*((2:ℝ)^P.N)^(-ε/2) = 1 := by
          rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^P.N)]
          convert Real.rpow_zero ((2:ℝ)^P.N) using 2
          ring
        rw [hc,ENNReal.ofReal_one,one_mul]
  have hbound := (hstep P hσP hNfar hsplit hZ w₀).trans
    (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hnearM) hsum) le_rfl)
  have heq : ENNReal.ofReal M+ENNReal.ofReal M+
      ENNReal.ofReal (((2:ℝ)^P.N)^(-T)) = ENNReal.ofReal (2*M+((2:ℝ)^P.N)^(-T)) := by
    rw [← ENNReal.ofReal_add hM hM,
      ← ENNReal.ofReal_add (add_nonneg hM hM) (by positivity)]
    congr 1
    ring
  rw [heq] at hbound
  have hh := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hbound
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*M+((2:ℝ)^P.N)^(-T))] using hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (policyDepth)
theorem exists_policy_recursion_bounds
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ ε T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hε : 0 < ε) (hT : 0 ≤ T) {J : ℕ} (hJ : 0 < J)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ := 0) :
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧
      PolicyRecursionBounds m K L J lam σ ε T Z N₀ Ψ := by
  obtain ⟨K,hminJet,hpositive⟩ := exists_policy_positive_common_budgets hgnomonic hquadratic
    m hlam hσ hσ1 hε hJ T φ Ψ hφ hΨ hpos hzero hone hV hΨV hsupp minJet
  obtain ⟨L₀,hfar⟩ := exists_policy_far_recurrence hgnomonic hquadratic m K
    hlam hσ hσ1 hε hT hsmooth hpos hsupp hV hΨV
  obtain ⟨L,Z,Np,hL,hZ,hgraph,hposstep⟩ := hpositive L₀
  obtain ⟨Nf,hfarstep⟩ := hfar L hL
  obtain ⟨Ns,hsuffix⟩ := exists_policy_positive_suffix_recurrence m hlam hσ hε hJ
  let N₀ := max Np (max Nf Ns)
  refine ⟨K,L,Z,N₀,hminJet,hZ,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · have hg : PolicyGraphBound m K L J lam σ ε T Z Np Ψ :=
      hgraph.weaken (by linarith) (by linarith)
    intro P hLam hσP hJP hZP hN
    exact hg P hLam hσP hJP hZP ((le_max_left _ _).trans hN)
  · intro P hσP hLam hJP hZP hN
    exact hposstep P hσP hLam hJP hZP ((le_max_left _ _).trans hN)
  · intro P hLam hσP hN
    exact hfarstep P hLam hσP ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  · intro P hLam hσP hJP hN
    exact hsuffix P hLam hσP hJP ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (BranchState BranchStep BranchLabel branchExponent policyDepth)
namespace PolicyJetData
variable {m : ℕ}
theorem positive_energy_step (P : PolicyJetData m) {K L N₀ : ℕ} {ε T : ℝ}
    {Ψ : ℝ → ℝ} (w₀ : Sphere (m+3))
    (hrec : PolicyRecursionBounds m K L P.J P.lam P.σ ε T P.Z N₀ Ψ)
    (hN : N₀ ≤ P.N) (hi : P.i+1 ≤ P.J)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N)
    (hleft : P.a₀ = P.a) (hright : P.t₀ = P.t)
    (hwide : P.a+100*P.q < P.t) (hq : P.σ*(P.N:ℝ) ≤ P.q)
    (hcover : ∀ b ∈ P.list, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
      dist w c ≤ descriptorMaskRadius P.N P.σ b/2)
    (hlo : 125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
      ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖)
    (hhi : ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ ≤
      2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side)
    (M : ℝ) (hM : 0 ≤ M) (hfloor : ((2:ℝ)^P.N)^(4*(((m+3:ℕ):ℝ)+1)*P.lam+ε) ≤ M)
    (hchildren : P.ChildrenBound K L Ψ w₀ P.positiveBranchState ε M) :
    P.positiveCount w₀ ≤ 3*M+((2:ℝ)^P.N)^(-T) := by
  by_cases hside : 2*policyDepth P.policy P.N P.q P.a P.t ≤ P.a+P.t
  · apply hrec.positive P rfl rfl rfl rfl hN hi hleft hright hwide hq hside hcover
      hlo hhi w₀ M hM hfloor
    · intro v hv hgap
      have hb := hchildren _ _ (P.positive_low_branch hwide hv hgap) _
        (P.energy_positiveSuccessor K L Ψ w₀ v
          ((Finset.mem_Ioc.mp hv).2.trans P.base_right) (P.i+1) hlo hhi)
      change ((2:ℝ)^P.N)^(branchExponent P.policy
        (dimensionalBranchReserve (m+3) P.lam P.σ) P.σ ε P.positiveBranchState .low
        (.D P.a v (P.i+1)))*_ ≤ M at hb
      rw [P.low_branchExponent] at hb
      exact hb
    · intro v hv hgap p hp hap row hrow
      subst p
      have hb := hchildren _ _ (P.positive_high_branch hwide hside hleft hright hv hgap hap row hrow) _
        (PolicyEnergy.angular
          ((P.atFrequency v ((Finset.mem_Ioc.mp hv).2.trans P.base_right)).child
            (policyDepth P.policy P.N P.q P.a P.t) hap row hrow))
      change ((2:ℝ)^P.N)^(branchExponent P.policy
        (dimensionalBranchReserve (m+3) P.lam P.σ) P.σ ε P.positiveBranchState .high
        (.H P.a₀ P.t₀ (policyDepth P.policy P.N P.q P.a P.t) v P.i))*_ ≤ M at hb
      have he : branchExponent P.policy (dimensionalBranchReserve (m+3) P.lam P.σ) P.σ ε
          P.positiveBranchState .high (.H P.a₀ P.t₀ (policyDepth P.policy P.N P.q P.a P.t) v P.i) =
          branchExponent P.policy (dimensionalBranchReserve (m+3) P.lam P.σ) P.σ ε
          P.positiveBranchState .high (.H P.a P.t (policyDepth P.policy P.N P.q P.a P.t) v P.i) := by
        rw [hleft,hright]
      rw [he,← P.directWeight_eq_high_branchExponent _ _ _ _ _ hprofile] at hb
      exact hb
  · have hp := (PlanarFalconer.policyDepth_interior P.policy P.q_pos
      (PlanarFalconer.policyBlocks_nonempty P.q_pos (P.base_right.trans P.base_N) hwide)).2
    have hs := P.positive_suffix_branch hwide (by omega)
    have hb := hchildren _ _ hs _
      (P.energy_positiveSuccessor K L Ψ w₀ (policyDepth P.policy P.N P.q P.a P.t)
        ((hp.trans (Nat.sub_le _ _)).trans P.base_right) (P.i+1) hlo hhi)
    simp only [positiveBranchState] at hb
    rw [← P.suffixWeight_eq_branchExponent _ _ _ _ hprofile] at hb
    have he := hrec.suffix P rfl rfl rfl hN (by omega) hwide (by omega) hlo w₀
    have hstep : P.positiveCount w₀ ≤ M := he.trans hb
    have herr : 0 ≤ ((2:ℝ)^P.N)^(-T) := by positivity
    linarith
theorem angular_energy_step (P : PolicyJetData m) {K L N₀ : ℕ} {ε T : ℝ}
    {Ψ : ℝ → ℝ} (w₀ : Sphere (m+3))
    (hrec : PolicyRecursionBounds m K L P.J P.lam P.σ ε T P.Z N₀ Ψ)
    (hN : N₀ ≤ P.N) (hi : P.i+1 ≤ P.J) (hσ : 0 < P.σ) (hZ : 1 ≤ P.Z)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N)
    (hbase : (P.t₀:ℝ) ≤ P.t+P.σ*P.N)
    (hwide : P.a+100*P.q < P.t) (hq : P.σ*(P.N:ℝ) ≤ P.q)
    (hceil : ⌈10*P.σ*(P.N:ℝ)⌉₊ < P.q) (hq10 : 10*P.σ*(P.N:ℝ) ≤ P.q)
    (M : ℝ) (hM : 0 ≤ M)
    (hchildren : P.ChildrenBound K L Ψ w₀ P.branchState ε M) :
    P.envelope K L Ψ ≤ 3*M+((2:ℝ)^P.N)^(-T) := by
  by_cases hfar : P.a < P.splitDepth
  · have hnear : ∀ row, ∀ hrow : row ∈
        (P.Q.descendant P.X).occupiedPaths P.ρ (P.splitDepth-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (P.splitDepth-P.a),
        P.farWeight P.splitDepth P.lam P.σ ε *
          (P.child P.splitDepth hfar.le row hrow).envelope K L Ψ ≤ M := by
      intro row hrow
      rw [P.nearWeight_eq_branchExponent _ _ _ hprofile]
      exact hchildren _ _ (P.near_branch hwide hfar) _
        (P.energy_child K L Ψ w₀ P.splitDepth hfar.le row hrow)
    have hcollisions : ∀ b ∈ Finset.Icc (P.a+9) (P.splitDepth+6),
        ENNReal.ofReal (P.farWeight b P.lam P.σ ε)*
          farCollisionMaximum w₀ P.Q P.ρ (fun t => P.profile (t/P.N))
            P.policy P.N P.σ P.J (P.i+1) P.q b P.t P.X P.Y (b-P.a) ≤ ENNReal.ofReal M := by
      intro b hb
      have hab : P.a ≤ b := by have := (Finset.mem_Icc.mp hb).1; omega
      have hw : 0 < P.farWeight b P.lam P.σ ε := by unfold farWeight; positivity
      have hends (U : List (Fin (m+3) → Bool)) (hU : U.length = P.a)
          (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
          (hr : row ∈ farCellPartners (P.Q.descendant U) P.ρ (b-P.a)) :
          (P.farPositiveSuccessor b hab U hU row hr).positiveCount w₀ ≤
            M/P.farWeight b P.lam P.σ ε := by
        apply (le_div_iff₀ hw).mpr
        have he := hchildren _ _ (P.far_branch hwide hfar hb) _
          (P.energy_farPositiveSuccessor K L Ψ w₀ b hab U hU row hr)
        rw [← P.farWeight_eq_branchExponent _ _ _ _ hprofile] at he
        simpa only [mul_comm] using he
      have hmax := P.farCollisionMaximum_le_positive_successors b hab w₀
        (M/P.farWeight b P.lam P.σ ε) (hends P.X P.X_length) (hends P.Y P.Y_length)
      calc
        _ ≤ ENNReal.ofReal (P.farWeight b P.lam P.σ ε)*
            ENNReal.ofReal (M/P.farWeight b P.lam P.σ ε) := mul_le_mul' le_rfl hmax
        _ = ENNReal.ofReal M := by
          rw [← ENNReal.ofReal_mul hw.le,mul_div_cancel₀ _ hw.ne']
    have he := hrec.far P rfl rfl hN hfar hZ w₀ M hM hnear hcollisions
    linarith
  · obtain ⟨d,hd⟩ := PlanarFalconer.actual_direct_policy_witness P.policy hσ.le P.q_pos
      hceil hq hq10 hbase hwide (Nat.le_of_not_gt hfar)
    have hchild : ∀ row, ∀ hrow : row ∈
        (P.Q.descendant P.X).occupiedPaths P.ρ ((P.directGeometry d hd).p-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ ((P.directGeometry d hd).p-P.a),
        P.directWeight (P.directGeometry d hd).p P.lam P.σ ε *
          (P.child (P.directGeometry d hd).p (P.directGeometry d hd).ap row hrow).envelope K L Ψ ≤ M := by
      intro row hrow
      rw [P.directWeight_eq_branchExponent _ _ _ _ hprofile]
      exact hchildren _ _ (P.direct_branch hwide hd) _
        (P.energy_child K L Ψ w₀ (P.directGeometry d hd).p (P.directGeometry d hd).ap row hrow)
    have he := hrec.graph P rfl rfl rfl rfl hN hi (P.directGeometry d hd) M hM hchild
    linarith
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem eventual_policy_angular_terminal (m K : ℕ) {ε W : ℝ}
    (hε : 0 < ε) (hW : 0 ≤ W) (Ψ : ℝ → ℝ)
    (hΨW : ∀ u, Ψ u ≤ W) (hsupp : ∀ u, 4 < u → Ψ u = 0) :
    ∃ N₀ : ℕ, ∀ (P : PolicyJetData m) (L : ℕ), N₀ ≤ P.N →
      P.a ≤ P.N → P.t ≤ P.a+100*P.q → 1 ≤ P.Z →
      P.envelope K L Ψ ≤
        ((2:ℝ)^P.N)^(100*((m+3:ℕ):ℝ)*P.q/P.N+4*(((m+3:ℕ):ℝ)+1)*P.lam+ε) := by
  let C : ℝ := 4*W*((descriptorJetBound (m+3) K)^K)^4*
    (sphereMeasure (m+3)).real univ^2
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hε C
  refine ⟨N₀,?_⟩
  intro P L hN ha ht hZ
  have hz : P.Z⁻¹ ≤ 1 := (inv_le_one₀ P.Z_pos).mpr hZ
  have hJ : 0 ≤ (descriptorJetBound (m+3) K)^K :=
    pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) K
  have hpower : ((descriptorJetBound (m+3) K)^K*P.Z⁻¹)^4 ≤
      ((descriptorJetBound (m+3) K)^K)^4 := by
    apply pow_le_pow_left₀ (mul_nonneg hJ (inv_nonneg.mpr P.Z_pos.le))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hJ
  have hcost : 4*W*((descriptorJetBound (m+3) K)^K*P.Z⁻¹)^4*
      (sphereMeasure (m+3)).real univ^2 ≤ C := by
    dsimp [C]
    gcongr
  have htR : (P.t:ℝ) ≤ (P.a:ℝ)+100*P.q := by exact_mod_cast ht
  have hterm := profile_jetState_terminal (K := K) (L := L) (D := 1) P.list
    P.Q P.ρ P.regular P.N_pos P.σ P.J P.i P.masks P.separated P.Z_pos ha
    P.X P.Y P.X_length P.Y_length (P.t:ℝ) htR Ψ hW hΨW hsupp
  apply hterm.trans
  calc
    _ ≤ C*((2:ℝ)^P.N)^(100*((m+3:ℕ):ℝ)*P.q/P.N+4*(((m+3:ℕ):ℝ)+1)*P.lam) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ ≤ ((2:ℝ)^P.N)^ε*
        ((2:ℝ)^P.N)^(100*((m+3:ℕ):ℝ)*P.q/P.N+4*(((m+3:ℕ):ℝ)+1)*P.lam) :=
      mul_le_mul_of_nonneg_right (hN₀ P.N hN) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^P.N)]; congr 1; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open PlanarFalconer
theorem profileExcess_dimensional_lipschitz {d N : ℕ} {Q : DyadicCube d}
    {ρ : MeasureTheory.Measure (Space d)} {profile : ℝ → ℝ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam profile) (hN : 0 < N) :
    DimensionalProfileLipschitz d (profileExcess (d := d) profile N) N := by
  intro i hi j hj
  exact profileExcess_lipschitz Q ρ hreg hN i j hi hj
theorem dimensional_potential_le_final_start {A : ℕ → ℝ} {d N a t f Q : ℕ}
    (hN : 0 < N) (hA : DimensionalProfileLipschitz d A N)
    (hQ : 0 < Q) (hw : a+Q ≤ t) (ht : t ≤ N) (haf : a ≤ f) (hft : f ≤ t) :
    potential A a t Q ≤ 2*A f+2*d*(Q:ℝ)/N := by
  have hNR : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hb := potential_near_final A hQ hw haf hft (e := (d:ℝ)*(Q:ℝ)/N) ?_
  · simpa only [mul_div_assoc,mul_assoc] using hb
  intro j _ hjt hjf hfj
  have hd : |(j:ℝ)-f| ≤ (Q:ℝ) := by
    have hjR : (j:ℝ) ≤ (f:ℝ)+Q := by exact_mod_cast hjf
    have hfR : (f:ℝ) ≤ (j:ℝ)+Q := by exact_mod_cast hfj
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := (hA j (hjt.trans ht) f (hft.trans ht)).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg d)) hNR.le)
  have hh' := (le_abs_self (A j-A f)).trans hh
  linarith
theorem _root_.OAI.PlanarFalconer.PolicyBranch.dimensional_costs_le_final_start {d N q n : ℕ} {A : ℕ → ℝ} {sig : ℝ}
    (b : PolicyBranch A N q sig n) (hN : 0 < N) (hq : 0 < q)
    (hslack : sig*(N:ℝ) ≤ q) (hA : DimensionalProfileLipschitz d A N)
    (hinit : (b.state 0).start+10*q ≤ (b.state 0).finish) :
    ∑ j ∈ Finset.range n, branchCost A (b.state j) (b.label j) (b.state (j+1)) ≤
      2*A (b.state n).start+20*d*(q:ℝ)/N-potential A (b.state 0).start (b.state 0).finish (10*q) := by
  have hQ : 0 < 10*q := by omega
  have hfinal := BranchState.valid_depths (b.valid n le_rfl)
  by_cases hw : (b.state n).start+10*q ≤ (b.state n).finish
  · have hc := b.costs_le_potential hq hslack hw
    have hf := dimensional_potential_le_final_start hN hA hQ hw hfinal.2 (le_refl _) hfinal.1
    norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hf
    linear_combination hc+hf
  · cases n with
    | zero => exact (hw hinit).elim
    | succ n =>
      have hs := b.step n (by omega)
      have hn := hs.nested hq (b.valid n (by omega))
      have hp := hs.nonterminal
      have hpwide : (b.state n).start+10*q ≤ (b.state n).finish := by omega
      have hd := BranchState.valid_depths (b.valid n (by omega))
      have hc := (b.initialSegment n (by omega)).costs_le_potential hq hslack hpwide
      dsimp only [PlanarFalconer.PolicyBranch.initialSegment] at hc
      have hz := hs.short_cost_zero hq (b.valid n (by omega)) hslack (by omega)
      have hf := dimensional_potential_le_final_start hN hA hQ hpwide hd.2 hn.1 (hfinal.1.trans hn.2)
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hf
      rw [Finset.sum_range_succ,hz,add_zero]
      linear_combination hc+hf
theorem DimensionalProfileLipschitz.increment_le {d N i j : ℕ} {A : ℕ → ℝ}
    (hA : DimensionalProfileLipschitz d A N) (hN : 0 < N) (hi : i ≤ N) (hj : j ≤ N) :
    |A i-A j| ≤ d := by
  apply (hA i hi j hj).trans
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  apply abs_le.mpr
  have hi' : (i:ℝ) ≤ N := Nat.cast_le.mpr hi
  have hj' : (j:ℝ) ≤ N := Nat.cast_le.mpr hj
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
theorem DimensionalProfileLipschitz.minimum_cost_le {d N a t i : ℕ} {A : ℕ → ℝ}
    (hA : DimensionalProfileLipschitz d A N) (hN : 0 < N)
    (hat : a ≤ t) (ht : t ≤ N) (hi : i ≤ N) : A i-intervalMin A a t ≤ d := by
  obtain ⟨j,_,hjt,hmin⟩ := intervalMin_attained A hat
  rw [hmin]
  exact (le_abs_self _).trans (hA.increment_le hN hi (hjt.trans ht))
theorem _root_.OAI.PlanarFalconer.BranchStep.dimensional_cost_le {A : ℕ → ℝ} {d N q : ℕ} {sig : ℝ}
    (hA : DimensionalProfileLipschitz d A N) (hN : 0 < N) (hq : 0 < q)
    {s u : BranchState} {l : BranchLabel} (h : BranchStep A N q sig s l u)
    (hs : s.Valid N sig) (hu : u.Valid N sig) : branchCost A s l u ≤ d := by
  have hn := h.nested hq hs
  have hsd := BranchState.valid_depths hs
  have hud := BranchState.valid_depths hu
  cases h <;> simp only [branchCost]
  · exact hA.minimum_cost_le hN hn.2 hsd.2 (hud.2.trans (le_refl _))
  · norm_num
  · exact hA.minimum_cost_le hN hn.1 (hud.1.trans hud.2) (hud.1.trans hud.2)
  · norm_num
  · norm_num
  · exact hA.minimum_cost_le hN hn.1 (hud.1.trans hud.2) (hud.1.trans hud.2)
theorem _root_.OAI.PlanarFalconer.BranchStep.dimensional_exponent_le {A : ℕ → ℝ} {d N q : ℕ} {lam sig eps : ℝ}
    (hA : DimensionalProfileLipschitz d A N) (hN : 0 < N) (hq : 0 < q)
    (hloss : 4000*(lam+sig) ≤ 1)
    {s u : BranchState} {l : BranchLabel} (h : BranchStep A N q sig s l u)
    (hs : s.Valid N sig) (hu : u.Valid N sig) :
    branchExponent A lam sig eps s l u ≤ 3*(d:ℝ)+1+eps := by
  have hc := h.dimensional_cost_le hA hN hq hs hu
  have hsd := BranchState.valid_depths hs
  have hud := BranchState.valid_depths hu
  have hi := abs_le.mp (hA.increment_le hN (hud.1.trans hud.2) (hsd.1.trans hsd.2))
  unfold branchExponent
  split_ifs <;> linarith
theorem _root_.OAI.PlanarFalconer.PolicyBranch.dimensional_ancestor_exponent_bound {A : ℕ → ℝ} {d N q n : ℕ} {lam sig eps : ℝ}
    (b : PolicyBranch A N q sig n) (hA : DimensionalProfileLipschitz d A N)
    (hN : 0 < N) (hq : 0 < q) (hloss : 4000*(lam+sig) ≤ 1) :
    (∑ j ∈ Finset.range n, branchExponent A lam sig eps (b.state j) (b.label j) (b.state (j+1))) ≤
      (n:ℝ)*(3*(d:ℝ)+1+eps) := by
  calc
    _ ≤ ∑ _j ∈ Finset.range n, (3*(d:ℝ)+1+eps) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj := Finset.mem_range.mp hj
      exact (b.step j hj).dimensional_exponent_le hA hN hq hloss (b.valid j hj.le)
        (b.valid (j+1) (by omega))
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
theorem dimensional_source_branch_exponent {A : ℕ → ℝ} {d N n : ℕ} {lam sig kap eta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (heta : 0 < eta) (hceil : ⌈10*sig*(N:ℝ)⌉₊ < sourcePolicyBlock N kap)
    (hslack : sig*(N:ℝ) ≤ sourcePolicyBlock N kap)
    (hqratio : (sourcePolicyBlock N kap:ℝ)/(N:ℝ) ≤ 2*kap)
    (hA : DimensionalProfileLipschitz d A N)
    (b : PolicyBranch A N (sourcePolicyBlock N kap) sig n)
    (hinit : (b.state 0).start+10*sourcePolicyBlock N kap ≤ (b.state 0).finish) :
    let eps := eta/(2*(1+20/kap+1/sig))
    (∑ j ∈ Finset.range n, branchExponent A lam sig eps (b.state j) (b.label j) (b.state (j+1))) +
      (200*d*(sourcePolicyBlock N kap:ℝ)/N+12*lam+eta/2) ≤
      2*A (b.state 0).start-potential A (b.state 0).start (b.state 0).finish
        (10*sourcePolicyBlock N kap)+500*d*kap+10^6*(lam+sig)/kap+eta := by
  dsimp only
  have hq := sourcePolicyBlock_pos hN hkap
  have hc := b.dimensional_costs_le_final_start hN hq hslack hA hinit
  have hb := source_branch_count_bounds hN hsig hkap hkap1 hceil b
  let D : ℝ := 1+20/kap+1/sig
  have hD : 0 < D := by dsimp [D]; positivity
  have heps : 0 ≤ eta/(2*D) := by positivity
  have htime : (n:ℝ)*(eta/(2*D)) ≤ eta/2 := by
    have hn : (n:ℝ) ≤ D := by dsimp [D]; linarith [hb.2.2]
    calc
      _ ≤ D*(eta/(2*D)) := mul_le_mul_of_nonneg_right hn heps
      _ = eta/2 := by field_simp
  have hloss : (branchNonlowCount b.label n:ℝ)*(4000*(lam+sig)) ≤ 80000*(lam+sig)/kap := by
    calc
      _ ≤ (20/kap)*(4000*(lam+sig)) := mul_le_mul_of_nonneg_right hb.1 (by positivity)
      _ = _ := by ring
  have hlamK : lam ≤ (lam+sig)/kap := by
    apply (le_div_iff₀ hkap).mpr
    have hh := mul_le_mul_of_nonneg_left hkap1 hlam
    linarith
  have hbudget : 0 ≤ (lam+sig)/kap := by positivity
  have hqrd := mul_le_mul_of_nonneg_left hqratio (Nat.cast_nonneg (α := ℝ) d)
  rw [branch_exponent_sum]
  dsimp only [D] at htime
  simp only [mul_div_assoc] at hc hloss ⊢
  nlinarith
theorem uniform_dimensional_source_branch_exponent {d : ℕ} {lam sig kap eta : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hgap : sig < kap/1000) (heta : 0 < eta) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ A : ℕ → ℝ,
      DimensionalProfileLipschitz d A N → ∀ n : ℕ,
      ∀ b : PolicyBranch A N (sourcePolicyBlock N kap) sig n,
      (b.state 0).start+10*sourcePolicyBlock N kap ≤ (b.state 0).finish →
      (∑ j ∈ Finset.range n, branchExponent A lam sig (eta/(2*(1+20/kap+1/sig)))
        (b.state j) (b.label j) (b.state (j+1))) +
        (200*d*(sourcePolicyBlock N kap:ℝ)/N+12*lam+eta/2) ≤
      2*A (b.state 0).start-potential A (b.state 0).start (b.state 0).finish
        (10*sourcePolicyBlock N kap)+500*d*kap+10^6*(lam+sig)/kap+eta := by
  obtain ⟨N₁,hN₁,h₁⟩ := uniform_source_ceiling_slack hsig hgap
  obtain ⟨N₂,hN₂⟩ := exists_nat_gt (1/kap)
  refine ⟨max N₁ N₂,by omega,?_⟩
  intro N hN A hA n b hi
  have hNp : 0 < N := by omega
  have hNR : (0:ℝ) < N := Nat.cast_pos.mpr hNp
  have hkn : 1 < kap*(N:ℝ) := by
    have hh := (div_lt_iff₀ hkap).mp (hN₂.trans_le (Nat.cast_le.mpr (show N₂ ≤ N by omega)))
    linarith
  have hq : (sourcePolicyBlock N kap:ℝ) < kap*N+1 :=
    Nat.ceil_lt_add_one (mul_nonneg hkap.le hNR.le)
  have hqr : (sourcePolicyBlock N kap:ℝ)/(N:ℝ) ≤ 2*kap :=
    (div_le_iff₀ hNR).mpr (by linarith)
  exact dimensional_source_branch_exponent hNp hlam hsig hkap hkap1 heta
    (h₁ N (by omega)).1 (h₁ N (by omega)).2.2 hqr hA b hi
theorem dimensional_source_error_exponent {d : ℕ} {sig kap T eps n : ℝ}
    (hn : 0 ≤ n)
    (hdepth : n ≤ 20/kap+1/sig) (heps : eps ≤ 1)
    (hT : (20/kap+1/sig)*(3*(d:ℝ)+2)+10 < T) :
    -T+n*(3*(d:ℝ)+1+eps) < -10 := by
  have hstep : n*(3*(d:ℝ)+1+eps) ≤ n*(3*(d:ℝ)+2) := by nlinarith
  have hbound := mul_le_mul_of_nonneg_right hdepth
    (show 0 ≤ 3*(d:ℝ)+2 by positivity)
  linarith
theorem dimensional_uniform_source_error_branch {d : ℕ} {lam sig kap T eps : ℝ}
    (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1) (hgap : sig < kap/1000)
    (hloss : 4000*(lam+sig) ≤ 1) (heps : eps ≤ 1)
    (hT : (20/kap+1/sig)*(3*(d:ℝ)+2)+10 < T) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ A : ℕ → ℝ,
      DimensionalProfileLipschitz d A N → ∀ n : ℕ,
      ∀ b : PolicyBranch A N (sourcePolicyBlock N kap) sig n,
      (b.state 0).index = 0 →
      ((2:ℝ)^N)^(-T+(∑ j ∈ Finset.range n,
        branchExponent A lam sig eps (b.state j) (b.label j) (b.state (j+1)))) ≤
      ((2:ℝ)^N)^(-10:ℝ) := by
  obtain ⟨N₀,hN₀,h₀⟩ := uniform_source_branch_depth hsig hkap hkap1 hgap
  refine ⟨N₀,hN₀,?_⟩
  intro N hN A hA n b hi
  have hNp : 0 < N := hN₀.trans_le hN
  have hc := b.dimensional_ancestor_exponent_bound (eps := eps) hA hNp (sourcePolicyBlock_pos hNp hkap) hloss
  have hd := (h₀ N hN A n b hi).2.2.1
  have he := dimensional_source_error_exponent (Nat.cast_nonneg n) hd heps hT
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
  linarith
theorem dimensional_uniform_source_weighted_terminal {d : ℕ} {lam sig kap eta : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hgap : sig < kap/1000) (heta : 0 < eta) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ A : ℕ → ℝ,
      DimensionalProfileLipschitz d A N → ∀ n : ℕ,
      ∀ b : PolicyBranch A N (sourcePolicyBlock N kap) sig n,
      (b.state 0).start+10*sourcePolicyBlock N kap ≤ (b.state 0).finish →
      b.weight lam (eta/(2*(1+20/kap+1/sig))) *
        ((2:ℝ)^N)^(200*d*(sourcePolicyBlock N kap:ℝ)/N+12*lam+eta/2) ≤
      ((2:ℝ)^N)^(2*A (b.state 0).start-potential A (b.state 0).start (b.state 0).finish
        (10*sourcePolicyBlock N kap)+500*d*kap+10^6*(lam+sig)/kap+eta) := by
  obtain ⟨N₀,hN₀,h₀⟩ := uniform_dimensional_source_branch_exponent hlam hsig hkap hkap1 hgap heta
  refine ⟨N₀,hN₀,?_⟩
  intro N hN A hA n b hi
  rw [PolicyBranch.weight,← Real.rpow_add (by positivity : 0 < (2:ℝ)^N)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (h₀ N hN A hA n b hi)
theorem dimensional_uniform_source_weighted_error {d : ℕ} {lam sig kap T eps : ℝ}
    (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1) (hgap : sig < kap/1000)
    (hloss : 4000*(lam+sig) ≤ 1) (heps : eps ≤ 1)
    (hT : (20/kap+1/sig)*(3*(d:ℝ)+2)+10 < T) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ A : ℕ → ℝ,
      DimensionalProfileLipschitz d A N → ∀ n : ℕ,
      ∀ b : PolicyBranch A N (sourcePolicyBlock N kap) sig n,
      (b.state 0).index = 0 →
      b.weight lam eps*((2:ℝ)^N)^(-T) ≤ ((2:ℝ)^N)^(-10:ℝ) := by
  obtain ⟨N₀,hN₀,h₀⟩ := dimensional_uniform_source_error_branch hsig hkap hkap1 hgap hloss heps hT
  refine ⟨N₀,hN₀,?_⟩
  intro N hN A hA n b hi
  rw [PolicyBranch.weight,← Real.rpow_add (by positivity : 0 < (2:ℝ)^N),add_comm]
  exact h₀ N hN A hA n b hi
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (BranchState BranchStep branchExponent)
theorem PolicyEnergy.recursion_step {m K L N₀ : ℕ} {ε T : ℝ} {Ψ : ℝ → ℝ}
    (w₀ : Sphere (m+3)) (Γ : PolicyContext m)
    (hrec : PolicyRecursionBounds m K L Γ.J Γ.lam Γ.σ ε T Γ.Z N₀ Ψ)
    (hN : N₀ ≤ Γ.N) (hσ : 0 < Γ.σ) (hZ : 1 ≤ Γ.Z)
    (hprofile : Γ.policy = profileExcess (d := m+3) Γ.profile Γ.N)
    (hcover : ∀ b, ∀ w : Sphere (m+3), ∃ c ∈ Γ.masks b,
      dist w c ≤ descriptorMaskRadius Γ.N Γ.σ b/2)
    (hq : Γ.σ*(Γ.N:ℝ) ≤ Γ.q)
    (hceil : ⌈10*Γ.σ*(Γ.N:ℝ)⌉₊ < Γ.q) (hq10 : 10*Γ.σ*(Γ.N:ℝ) ≤ Γ.q)
    (s : BranchState) (hs : s.Valid Γ.N Γ.σ) (hi : s.index+1 ≤ Γ.J)
    (hwide : s.start+100*Γ.q < s.finish) (M : ℝ) (hM : 0 ≤ M)
    (hfloor : ((2:ℝ)^Γ.N)^(4*(((m+3:ℕ):ℝ)+1)*Γ.lam+ε) ≤ M)
    (hchildren : ∀ u l, BranchStep Γ.policy Γ.N Γ.q Γ.σ s l u →
      ∀ x, PolicyEnergy K L Ψ w₀ Γ u x →
        ((2:ℝ)^Γ.N)^(branchExponent Γ.policy
          (dimensionalBranchReserve (m+3) Γ.lam Γ.σ) Γ.σ ε s l u)*x ≤ M)
    (x : ℝ) (hx : PolicyEnergy K L Ψ w₀ Γ s x) :
    x ≤ 3*M+((2:ℝ)^Γ.N)^(-T) := by
  cases hx with
  | positive P hleft hright hlo hhi =>
    exact P.positive_energy_step w₀ hrec hN hi hprofile hleft hright hwide hq
      (fun b _ => hcover b) hlo hhi M hM hfloor hchildren
  | angular P =>
    exact P.angular_energy_step w₀ hrec hN hi hσ hZ hprofile hs.2.2.2.2
      hwide hq hceil hq10 M hM hchildren
theorem eventual_policyEnergy_terminal (m K : ℕ) {ε W : ℝ}
    (hε : 0 < ε) (hW : 0 ≤ W) (Ψ : ℝ → ℝ)
    (hΨW : ∀ u, Ψ u ≤ W) (hsupp : ∀ u, 4 < u → Ψ u = 0) :
    ∃ N₀ : ℕ, ∀ (Γ : PolicyContext m) (L : ℕ), N₀ ≤ Γ.N → 1 ≤ Γ.Z →
      ∀ (w₀ : Sphere (m+3)) (s : BranchState), s.Valid Γ.N Γ.σ →
      s.finish ≤ s.start+100*Γ.q → ∀ x, PolicyEnergy K L Ψ w₀ Γ s x →
      x ≤ ((2:ℝ)^Γ.N)^(100*((m+3:ℕ):ℝ)*Γ.q/Γ.N+4*(((m+3:ℕ):ℝ)+1)*Γ.lam+ε) := by
  obtain ⟨N₀,hterm⟩ := eventual_policy_angular_terminal m K hε hW Ψ hΨW hsupp
  refine ⟨N₀,?_⟩
  intro Γ L hN hZ w₀ s hs hw x hx
  cases hx with
  | positive P hleft hright hlo hhi =>
    let := P.regular.probability
    have hp := positiveCollisionCount_terminal w₀ P.Q P.ρ P.regular P.N_pos P.policy
      P.σ P.J P.i P.q (hs.1.trans hs.2) hs.1 hw P.X P.Y P.X_length P.Y_length
    have hpr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
    rw [ENNReal.toReal_ofReal (by positivity)] at hpr
    apply hpr.trans
    apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    change 100*(P.q:ℝ)/P.N+4*(((m+3:ℕ):ℝ)+1)*P.lam ≤
      100*((m+3:ℕ):ℝ)*P.q/P.N+4*(((m+3:ℕ):ℝ)+1)*P.lam+ε
    have hd : (1:ℝ) ≤ (m+3:ℕ) := by exact_mod_cast (show 1 ≤ m+3 by omega)
    have hm : (100:ℝ)*P.q/P.N ≤ 100*((m+3:ℕ):ℝ)*P.q/P.N := by
      calc
        _ = 100*1*(P.q:ℝ)/P.N := by ring
        _ ≤ _ := by gcongr
    linarith
  | angular P =>
    exact hterm P L hN ((hs.2.1.trans hs.2.2.1).trans hs.2.2.2.1) hw hZ
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (BranchState PolicyBranch sourcePolicyBlock sourceSmoothingLevels)
theorem PolicyEnergy.profile_lipschitz {m K L : ℕ} {Ψ : ℝ → ℝ}
    {w₀ : Sphere (m+3)} {Γ : PolicyContext m} {s : BranchState} {x : ℝ}
    (hx : PolicyEnergy K L Ψ w₀ Γ s x)
    (hprofile : Γ.policy = profileExcess (d := m+3) Γ.profile Γ.N) :
    DimensionalProfileLipschitz (m+3) Γ.policy Γ.N := by
  cases hx with
  | positive P _ _ _ _ =>
    change DimensionalProfileLipschitz (m+3) P.policy P.N
    change P.policy = profileExcess (d := m+3) P.profile P.N at hprofile
    rw [hprofile]
    exact profileExcess_dimensional_lipschitz P.regular P.N_pos
  | angular P =>
    change DimensionalProfileLipschitz (m+3) P.policy P.N
    change P.policy = profileExcess (d := m+3) P.profile P.N at hprofile
    rw [hprofile]
    exact profileExcess_dimensional_lipschitz P.regular P.N_pos
theorem exists_policy_weighted_recursion
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ κ η T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hgap : σ < κ/1000)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hloss : 4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1)
    (hT : (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ := 0) :
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧ 0 < N₀ ∧
      ∀ (Γ : PolicyContext m), Γ.lam = lam → Γ.σ = σ →
      Γ.J = sourceSmoothingLevels σ κ → Γ.q = sourcePolicyBlock Γ.N κ → Γ.Z = Z →
      N₀ ≤ Γ.N → Γ.policy = profileExcess (d := m+3) Γ.profile Γ.N →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ Γ.masks b,
        dist w c ≤ descriptorMaskRadius Γ.N Γ.σ b/2) →
      ∀ (w₀ : Sphere (m+3)) (root : BranchState), root.Valid Γ.N σ → root.index = 0 →
      root.start+100*sourcePolicyBlock Γ.N κ < root.finish →
      ∀ x, PolicyEnergy K L Ψ w₀ Γ root x →
      x ≤ 4^(sourceSmoothingLevels σ κ+1)*
        (((2:ℝ)^Γ.N)^(2*Γ.policy root.start-
          PlanarFalconer.potential Γ.policy root.start root.finish (10*sourcePolicyBlock Γ.N κ)+
          500*((m+3:ℕ):ℝ)*κ+10^6*(dimensionalBranchReserve (m+3) lam σ+σ)/κ+η)+
          ((2:ℝ)^Γ.N)^(-10:ℝ)) := by
  let ε := η/(2*(1+20/κ+1/σ))
  let reserve := dimensionalBranchReserve (m+3) lam σ
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεη : ε ≤ η/2 := by
    dsimp [ε]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)).mpr
    have hh : 0 ≤ 20/κ+1/σ := by positivity
    nlinarith
  have hε1 : ε ≤ 1 := by linarith
  have hreserve : 0 ≤ reserve := dimensionalBranchReserve_nonneg (m+3) hlam hσ.le
  have hσ1 : σ ≤ 1 := by linarith
  have hTp : 0 ≤ T := by
    have hh : 0 < (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2) := by positivity
    linarith
  have hJ : 0 < sourceSmoothingLevels σ κ := by
    have hh := PlanarFalconer.source_smoothing_reserve hσ hκ
    have hh' : 0 < 1+20/κ+1/σ := by positivity
    exact_mod_cast (lt_trans hh' hh)
  obtain ⟨K,L,Z,Nr,hminJet,hZ,hrec⟩ := exists_policy_recursion_bounds hgnomonic hquadratic m
    hlam hσ hσ1 hε hTp hJ φ Ψ hφ hΨ hsmooth hpos hzero hone hV hΨV hsupp minJet
  obtain ⟨Nt,hterm⟩ := eventual_policyEnergy_terminal m K (half_pos hη) hV Ψ hΨV
    (fun u hu => by by_contra hn; exact (not_lt_of_ge (hsupp u hn).2.le) hu)
  obtain ⟨Nw,_,hweight⟩ := dimensional_uniform_source_weighted_terminal
    (d := m+3) hreserve hσ hκ hκ1 hgap hη
  obtain ⟨Ne,_,herror⟩ := dimensional_uniform_source_weighted_error
    (d := m+3) hσ hκ hκ1 hgap hloss hε1 hT
  obtain ⟨Nv,_,hvalid⟩ := PlanarFalconer.uniform_branch_successor_validity hσ hκ hgap
  obtain ⟨Nd,_,hdepth⟩ := PlanarFalconer.uniform_source_branch_depth hσ hκ hκ1 hgap
  obtain ⟨Ns,_,hslack⟩ := PlanarFalconer.uniform_source_ceiling_slack hσ hgap
  let N₀ := Nr+Nt+Nw+Ne+Nv+Nd+Ns+1
  refine ⟨K,L,Z,N₀,hminJet,hZ,by dsimp [N₀]; omega,?_⟩
  intro Γ hLam hσΓ hJG hqΓ hZΓ hN hprofile hcover w₀ root hroot hindex hwide x hx
  have hNr : Nr ≤ Γ.N := by dsimp [N₀] at hN; omega
  have hNt : Nt ≤ Γ.N := by dsimp [N₀] at hN; omega
  have hNw : Nw ≤ Γ.N := by dsimp [N₀] at hN; omega
  have hNe : Ne ≤ Γ.N := by dsimp [N₀] at hN; omega
  have hNv : Nv ≤ Γ.N := by dsimp [N₀] at hN; omega
  have hNd : Nd ≤ Γ.N := by dsimp [N₀] at hN; omega
  have hNs : Ns ≤ Γ.N := by dsimp [N₀] at hN; omega
  have hNp : 0 < Γ.N := by dsimp [N₀] at hN; omega
  have hA := hx.profile_lipschitz hprofile
  let R : ℝ := (2:ℝ)^Γ.N
  let terminal : ℝ := R^(200*((m+3:ℕ):ℝ)*(sourcePolicyBlock Γ.N κ:ℝ)/Γ.N+12*reserve+η/2)
  let floor : ℝ := R^(4*(((m+3:ℕ):ℝ)+1)*lam+ε)
  let B : ℝ := R^(2*Γ.policy root.start-
    PlanarFalconer.potential Γ.policy root.start root.finish (10*sourcePolicyBlock Γ.N κ)+
    500*((m+3:ℕ):ℝ)*κ+10^6*(reserve+σ)/κ+η)
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hpaid : 4*(((m+3:ℕ):ℝ)+1)*lam ≤ 12*reserve := by
    dsimp [reserve,dimensionalBranchReserve]
    nlinarith [mul_nonneg (show 0 ≤ ((m+3:ℕ):ℝ)+1 by positivity) hlam,
      mul_nonneg (show 0 ≤ ((m+3:ℕ):ℝ)+1 by positivity) hσ.le]
  have hfloorTerminal : floor ≤ terminal := by
    apply Real.rpow_le_rpow_of_exponent_le hR
    have hh : 0 ≤ 200*((m+3:ℕ):ℝ)*(sourcePolicyBlock Γ.N κ:ℝ)/Γ.N := by positivity
    linarith
  have hrecΓ : PolicyRecursionBounds m K L Γ.J Γ.lam Γ.σ ε T Γ.Z Nr Ψ := by
    simpa only [hLam,hσΓ,hJG,hZΓ] using hrec
  have hind := PlanarFalconer.weighted_branch_energy_induction Γ.policy Γ.N
    (sourcePolicyBlock Γ.N κ) (sourceSmoothingLevels σ κ) σ reserve ε 3 terminal floor
    (R^(-T)) B (R^(-10:ℝ)) root (PolicyEnergy K L Ψ w₀ Γ)
    hNp (PlanarFalconer.sourcePolicyBlock_pos hNp hκ) hσ (by norm_num)
    (by dsimp [B]; positivity) (by positivity)
    (fun s u l hs hstep => (hvalid Γ.N hNv Γ.policy s u l hs hstep).1)
    (by
      intro n b hb
      have hi : (b.state 0).index = 0 := by rw [hb]; exact hindex
      have hn := (hdepth Γ.N hNd Γ.policy n b hi).2.2.1
      have hh := PlanarFalconer.source_smoothing_reserve hσ hκ
      have hn' : (n:ℝ) < sourceSmoothingLevels σ κ := by linarith
      exact (Nat.cast_lt.mp hn').le)
    (by
      intro s hs hstop y hy
      have hsΓ : s.Valid Γ.N Γ.σ := by simpa only [hσΓ] using hs
      have hstopΓ : s.finish ≤ s.start+100*Γ.q := by simpa only [hqΓ] using hstop
      have ht := hterm Γ L hNt (by simpa only [hZΓ] using hZ) w₀ s hsΓ hstopΓ y hy
      apply ht.trans
      apply Real.rpow_le_rpow_of_exponent_le hR
      rw [hLam,hqΓ]
      change 100*((m+3:ℕ):ℝ)*(sourcePolicyBlock Γ.N κ:ℝ)/Γ.N+
        4*(((m+3:ℕ):ℝ)+1)*lam+η/2 ≤ _
      have hw : 100*((m+3:ℕ):ℝ)*(sourcePolicyBlock Γ.N κ:ℝ)/Γ.N ≤
          200*((m+3:ℕ):ℝ)*(sourcePolicyBlock Γ.N κ:ℝ)/Γ.N := by
        gcongr
        norm_num
      exact add_le_add_left (add_le_add hw hpaid) (η/2))
    (by
      intro s hs hreached hw M hM hfloor hchildren y hy
      obtain ⟨n,b,hb,hsb⟩ := hreached
      have hi : (b.state 0).index = 0 := by rw [hb]; exact hindex
      have hsi := ((hdepth Γ.N hNd Γ.policy n b hi).2.2.2 n le_rfl).2
      rw [hsb] at hsi
      apply PolicyEnergy.recursion_step w₀ Γ hrecΓ hNr
        (by simpa only [hσΓ] using hσ) (by simpa only [hZΓ] using hZ) hprofile hcover
        (by simpa only [hσΓ,hqΓ] using (hslack Γ.N hNs).2.2)
        (by simpa only [hσΓ,hqΓ] using (hslack Γ.N hNs).1)
        (by simpa only [hσΓ,hqΓ] using (hslack Γ.N hNs).2.1)
        s (by simpa only [hσΓ] using hs) (by simpa only [hJG] using hsi.le)
        (by simpa only [hqΓ] using hw) M hM
        (by simpa only [floor,R,hLam] using hfloor) ?_ y hy
      intro u l hstep z hz
      have hstep' : PlanarFalconer.BranchStep Γ.policy Γ.N (sourcePolicyBlock Γ.N κ) σ s l u := by
        simpa only [hσΓ,hqΓ] using hstep
      simpa only [hσΓ,hLam,reserve,R] using hchildren u l hstep' z hz)
    (by
      intro n b hb
      have hw := hweight Γ.N hNw Γ.policy hA n b (by rw [hb]; omega)
      simpa only [hb,ε,terminal,B,R] using hw)
    (by
      intro n b hb
      apply (mul_le_mul_of_nonneg_left hfloorTerminal (b.weight_pos reserve ε).le).trans
      have hw := hweight Γ.N hNw Γ.policy hA n b (by rw [hb]; omega)
      simpa only [hb,ε,terminal,B,R] using hw)
    (by
      intro n b hb
      apply herror Γ.N hNe Γ.policy hA n b
      rw [hb]
      exact hindex)
  let b₀ : PolicyBranch Γ.policy Γ.N (sourcePolicyBlock Γ.N κ) σ 0 :=
    ⟨fun _ => root,fun _ => .low,fun _ _ => hroot,by omega⟩
  have hb := hind 0 b₀ rfl x hx
  simpa only [PolicyBranch.weight_zero,one_mul,Nat.sub_zero,B,R,reserve,
    show (3:ℝ)+1 = 4 by norm_num] using hb
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
theorem exists_policy_root_bounds
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ κ η T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hgap : σ < κ/1000)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hloss : 4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1)
    (hT : (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ := 0) :
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧ 0 < N₀ ∧
      ∀ P : PolicyJetData m, P.lam = lam → P.σ = σ →
      P.J = sourceSmoothingLevels σ κ → P.q = sourcePolicyBlock P.N κ → P.Z = Z →
      N₀ ≤ P.N → P.i = 0 → P.policy = profileExcess (d := m+3) P.profile P.N →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      P.a+100*P.q < P.t → ∀ w₀ : Sphere (m+3),
      (P.a₀ = P.a → P.t₀ = P.t →
        125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
          ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ ≤
          2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side →
        P.positiveCount w₀ ≤ P.rootBound σ κ η) ∧
      ((P.t₀:ℝ) ≤ P.t+P.σ*P.N → P.envelope K L Ψ ≤ P.rootBound σ κ η) := by
  obtain ⟨K,L,Z,N₀,hminJet,hZ,hN₀,hbound⟩ := exists_policy_weighted_recursion
    hgnomonic hquadratic m hlam hσ hκ hκ1 hgap hη hη1 hloss hT
    φ Ψ hφ hΨ hsmooth hpos hzero hone hV hΨV hsupp minJet
  refine ⟨K,L,Z,N₀,hminJet,hZ,hN₀,?_⟩
  intro P hLam hσP hJ hq hZP hN hi hprofile hcover hwide w₀
  have hwide' : P.a+100*sourcePolicyBlock P.N κ < P.t := by simpa only [hq] using hwide
  constructor
  · intro hleft hright hlo hhi
    have hs := P.positiveBranchState_valid (by omega : P.a ≤ P.t)
    have hb := hbound P.context hLam hσP hJ hq hZP hN hprofile hcover w₀
      P.positiveBranchState (by simpa only [PolicyJetData.context,hσP] using hs) hi hwide'
      (P.positiveCount w₀) (.positive P hleft hright hlo hhi)
    simpa only [PolicyJetData.rootBound,PolicyJetData.context,
      PolicyJetData.positiveBranchState,PlanarFalconer.BranchState.start,
      PlanarFalconer.BranchState.finish,hLam] using hb
  · intro hbase
    have hs := P.branchState_valid (by omega : P.a ≤ P.t) hbase
    have hb := hbound P.context hLam hσP hJ hq hZP hN hprofile hcover w₀
      P.branchState (by simpa only [PolicyJetData.context,hσP] using hs) hi hwide'
      (P.envelope K L Ψ) (.angular P)
    simpa only [PolicyJetData.rootBound,PolicyJetData.context,
      PolicyJetData.branchState,PlanarFalconer.BranchState.start,
      PlanarFalconer.BranchState.finish,hLam] using hb
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
variable {d : ℕ}
theorem endpointTransform_const_mul (μ : Measure (Space d)) (M : ℝ)
    (b : Space d → Sphere d → ℂ) (c : ℂ) (r : ℝ) (w : Sphere d) :
    endpointTransform μ M (fun x w => c*b x w) r w =
      c*endpointTransform μ M b r w := by
  unfold endpointTransform
  have he : (fun x => Complex.exp (Complex.I*(r : ℂ)*(inner ℝ (w : Space d) x : ℂ))*
      (c*b x w)) = fun x => c*(Complex.exp
        (Complex.I*(r : ℂ)*(inner ℝ (w : Space d) x : ℂ))*b x w) := by
    funext x
    ring
  rw [he,integral_const_mul,mul_smul_comm]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
theorem value_renormalize {n K L : ℕ} {F : Finset PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    {A B : ℝ} (hB : B ≠ 0) :
    f.value Q ρ m N σ J i S A =
      fun x w => ((B/A : ℝ) : ℂ)*f.value Q ρ m N σ J i S B x w := by
  funext x w
  unfold value multiplier
  simp only [Complex.ofReal_div,Complex.ofReal_inv]
  have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB
  field_simp
end DescriptorJetSymbol
theorem jetStateEnvelope_renormalize {n K L : ℕ} {D : ℝ} {F G : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (μ ν : Measure (Space (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    jetStateEnvelope n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ ≤
      (B/A)^4*jetStateEnvelope n K L D F G Q ρ m N σ J i S B μ ν M P a v Ψ := by
  have hratio : 0 ≤ B/A := div_nonneg hB.le hA.le
  have hbound : 0 ≤ (descriptorJetBound (n+2) K)^K*B⁻¹ := by
    have := descriptorJetBound_one_le (n+2) K
    positivity
  have henv : 0 ≤ jetStateEnvelope n K L D F G Q ρ m N σ J i S B μ ν M P a v Ψ :=
    le_csSup (jetStateValues_bddAbove Q ρ m N σ J i S hF hG hB μ ν hM hP a v Ψ) (Or.inl rfl)
  apply csSup_le (show (jetStateValues n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ).Nonempty
    from ⟨0,Or.inl rfl⟩)
  intro x hx
  rcases hx with rfl | ⟨f,g,rfl⟩
  · exact mul_nonneg (pow_nonneg hratio _) henv
  · have hf := f.value_renormalize Q ρ m N σ J i S (A := A) hB.ne'
    have hg := g.value_renormalize Q ρ m N σ J i S (A := A) hB.ne'
    have h := independentAngularEnergy_endpoint_remove_factors μ ν hM hP
      (f.value Q ρ m N σ J i S B) (g.value Q ρ m N σ J i S B)
      (f.value_measurable Q ρ m N σ J i S B) (g.value_measurable Q ρ m N σ J i S B)
      hbound hbound (f.value_norm_le Q ρ m N σ J i S hF hB)
      (g.value_norm_le Q ρ m N σ J i S hG hB)
      (fun _ => ((B/A : ℝ) : ℂ)) (fun _ => ((B/A : ℝ) : ℂ))
      measurable_const measurable_const hratio hratio
      (fun _ => by simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hratio,le_refl])
      (fun _ => by simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hratio,le_refl]) a v Ψ
    have hpow : (B/A)^2*(B/A)^2 = (B/A)^4 := by ring
    rw [hpow] at h
    have he : jetStateEnergy Q ρ m N σ J i S A μ ν M P a v Ψ f g ≤
        (B/A)^4*jetStateEnergy Q ρ m N σ J i S B μ ν M P a v Ψ f g := by
      unfold jetStateEnergy
      rw [hf,hg]
      simpa only [endpointTransform_const_mul] using h
    exact he.trans (mul_le_mul_of_nonneg_left
      (jetStateEnergy_le_envelope Q ρ m N σ J i S hF hG hB μ ν hM hP a v Ψ f g)
      (pow_nonneg hratio _))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
namespace PolicyJetData
variable {m : ℕ}
end PolicyJetData
theorem exists_flexible_angular_root
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ κ η T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hgap : σ < κ/1000)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hloss : 4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1)
    (hT : (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ) :
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧ 0 < N₀ ∧
      ∀ k l : ℕ, k ≤ K → L ≤ l →
      ∀ P : PolicyJetData m, P.lam = lam → P.σ = σ →
      P.J = sourceSmoothingLevels σ κ → P.q = sourcePolicyBlock P.N κ →
      N₀ ≤ P.N → P.i = 0 → P.policy = profileExcess (d := m+3) P.profile P.N →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      P.a+100*P.q < P.t → (P.t₀:ℝ) ≤ P.t+P.σ*P.N →
      P.envelope k l Ψ ≤ (Z/P.Z)^4*P.rootBound σ κ η := by
  obtain ⟨K,L,Z,N₀,hK,hZ,hN₀,hroot⟩ := exists_policy_root_bounds
    hgnomonic hquadratic m hlam hσ hκ hκ1 hgap hη hη1 hloss hT
    φ Ψ hφ hΨ hsmooth hpos hzero hone hV hΨV hsupp minJet
  refine ⟨K,L,Z,N₀,hK,hZ,hN₀,?_⟩
  intro k l hk hl P hLam hσP hJ hq hN hi hprofile hcover hwide hbase
  let P' := P.withNormalization Z (zero_lt_one.trans_le hZ)
  have hroot' : P'.envelope K L Ψ ≤ P.rootBound σ κ η :=
    (hroot P' hLam hσP hJ hq rfl hN hi hprofile hcover hwide
      (gnomonicChart (0 : Space (m+2)))).2 hbase
  let := P.regular.probability
  let := P'.regular.probability
  let := PlanarFalconer.sourceAngularShellMeasure_finite (P.t:ℝ) Ψ hV hΨV
    (fun u hu => by by_contra hn; exact (not_lt_of_ge hu.le) (hsupp u hn).2)
  have hmass : 0 < profileModelMass P.profile P.N P.a := by unfold profileModelMass; positivity
  have hnorm : P.envelope k l Ψ ≤ (Z/P.Z)^4*P'.envelope k l Ψ :=
    jetStateEnvelope_renormalize P.Q P.ρ (fun u => P.profile (u/P.N))
      P.N P.σ P.J P.i P.masks P.separated P.separated P.Z_pos P'.Z_pos
      _ _ hmass hmass P.a P.t Ψ
  have hbudget : P'.envelope k l Ψ ≤ P'.envelope K L Ψ :=
    jetStateEnvelope_budget_mono hk hl (by norm_num) le_rfl
      P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks
      P.separated P.separated P'.Z_pos _ _ hmass hmass P.a P.t Ψ
  exact hnorm.trans (mul_le_mul_of_nonneg_left (hbudget.trans hroot') (by positivity))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
 theorem independentAngularEnergy_sq_le_self {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (U V : ℝ × Sphere d → ℂ) (hU : Measurable U) (hV : Measurable V)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hUC : ∀ z, ‖U z‖ ≤ C) (hVD : ∀ z, ‖V z‖ ≤ D) :
    (independentAngularEnergy a v Ψ U V)^2 ≤
      independentAngularEnergy a v Ψ U U * independentAngularEnergy a v Ψ V V := by
  have hUU := independentAngularIntegrand_integrable v Ψ U U hU hU hC hC hUC hUC
  have hVV := independentAngularIntegrand_integrable v Ψ V V hV hV hD hD hVD hVD
  have hUV := independentAngularIntegrand_integrable v Ψ U V hU hV hC hD hUC hVD
  have h := real_integral_product_sq_le (PlanarFalconer.sourceAngularShellMeasure v Ψ)
    (sphereMoment U) (sphereMoment V) (by simpa only [pow_two] using hUU)
    (by simpa only [pow_two] using hVV) hUV
  unfold independentAngularEnergy
  calc
    _ = ((2:ℝ)^((d:ℝ)*(v-a)))^2 *
        (∫ r, sphereMoment U r * sphereMoment V r
          ∂PlanarFalconer.sourceAngularShellMeasure v Ψ)^2 := mul_pow _ _ _
    _ ≤ ((2:ℝ)^((d:ℝ)*(v-a)))^2 *
        ((∫ r, (sphereMoment U r)^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) *
          (∫ r, (sphereMoment V r)^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by simp only [pow_two]; ring
 theorem independentAngularEnergy_le_self_sqrt {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (U V : ℝ × Sphere d → ℂ) (hU : Measurable U) (hV : Measurable V)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hUC : ∀ z, ‖U z‖ ≤ C) (hVD : ∀ z, ‖V z‖ ≤ D) :
    independentAngularEnergy a v Ψ U V ≤
      Real.sqrt (independentAngularEnergy a v Ψ U U) *
        Real.sqrt (independentAngularEnergy a v Ψ V V) := by
  simpa only [Real.sqrt_mul (independentAngularEnergy_nonneg a v Ψ U U)] using
    Real.le_sqrt_of_sq_le (independentAngularEnergy_sq_le_self a v Ψ U V hU hV hC hD hUC hVD)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
namespace PolicyJetData
variable {m : ℕ}
end PolicyJetData
theorem exists_flexible_graph_child
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ κ η T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hgap : σ < κ/1000)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hloss : 4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1)
    (hT : (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ) :
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧ 0 < N₀ ∧
      ∀ k l : ℕ, k ≤ K → L ≤ l →
      ∀ P : PolicyJetData m, P.lam = lam → P.σ = σ →
      P.J = sourceSmoothingLevels σ κ → P.q = sourcePolicyBlock P.N κ →
      N₀ ≤ P.N → P.i = 0 → P.policy = profileExcess (d := m+3) P.profile P.N →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      (P.t₀:ℝ) ≤ P.t+P.σ*P.N →
      ∀ c : ℕ, P.a ≤ c → c+100*P.q < P.t →
      P.graphChild k l c Ψ ≤ (Z/P.Z)^4*P.rootBoundAt c σ κ η := by
  obtain ⟨K,L,Z,N₀,hK,hZ,hN₀,hroot⟩ := exists_flexible_angular_root
    hgnomonic hquadratic m hlam hσ hκ hκ1 hgap hη hη1 hloss hT
    φ Ψ hφ hΨ hsmooth hpos hzero hone hV hΨV hsupp minJet
  refine ⟨K,L,Z,N₀,hK,hZ,hN₀,?_⟩
  intro k l hk hl P hLam hσP hJ hq hN hi hprofile hcover hbase c hac hwide
  apply P.graphChild_le k l c hac Ψ (by unfold PolicyJetData.rootBoundAt; positivity)
  intro row hrow
  have hb := hroot k l hk hl (P.child c hac row hrow)
    hLam hσP hJ hq hN hi hprofile hcover hwide hbase
  exact hb
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
namespace PolicyJetData
variable {m : ℕ}
theorem outerList_drop (P : PolicyJetData m) {c : ℕ} (hc : P.a ≤ c) :
    (P.outerList c).filter (fun b => c < descriptorAnchor b) =
      PlanarFalconer.remainingPolicyDescriptors P.policy P.N P.q P.a₀ P.t₀ c := by
  rw [outerList,Finset.filter_insert]
  simp only [descriptorAnchor,lt_self_iff_false,ite_false]
  exact PlanarFalconer.remainingPolicyDescriptors_drop P.policy P.N P.q P.a₀ P.t₀ hc
end PolicyJetData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace JetStateGraphData
variable {n k : ℕ} {α B : ℝ}
theorem selfChildMaximum_nonneg (G : JetStateGraphData n k α B)
    (K : ℕ) (A : ℝ) (Ψ : ℝ → ℝ) : 0 ≤ G.selfChildMaximum K A Ψ :=
  finiteEnvelopeMaximum_nonneg _ _
 theorem child_self_energy_le (G : JetStateGraphData n k α B) {K : ℕ}
    {A : ℝ} (hA : 0 < A) (f : DescriptorJetSymbol n K k G.F G.Dq)
    (X : List (Fin (n+2) → Bool))
    (hX : X ∈ (G.Q.descendant G.X).occupiedPaths G.ρ (G.p-G.a))
    (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure G.v Ψ)] :
    independentAngularEnergy G.p G.v Ψ (G.childTransform A f X) (G.childTransform A f X) ≤
      ((descriptorJetBound (n+2) K)^K)^2*((descriptorJetBound (n+2) K)^K)^2*
        G.selfChildMaximum K A Ψ := by
  let := G.regular.probability
  exact childJetStateEnergy_le G.Q (by rw [G.unit]; norm_num) G.ρ
    (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.masks G.separated hA G.ap
    G.X G.X G.X_length G.X_length (X,X) (Finset.mem_product.mpr ⟨hX,hX⟩)
    (by unfold profileModelMass; positivity) G.v Ψ f f
end JetStateGraphData
theorem two_graph_child_energy_le {n K k : ℕ} {α B A : ℝ}
    (G H : JetStateGraphData n k α B) (hA : 0 < A) (hp : H.p = G.p) (hv : H.v = G.v)
    (f : DescriptorJetSymbol n K k G.F G.Dq) (g : DescriptorJetSymbol n K k H.F H.Dq)
    (X Y : List (Fin (n+2) → Bool))
    (hX : X ∈ (G.Q.descendant G.X).occupiedPaths G.ρ (G.p-G.a))
    (hY : Y ∈ (H.Q.descendant H.X).occupiedPaths H.ρ (H.p-H.a))
    (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure G.v Ψ)] :
    independentAngularEnergy G.p G.v Ψ (G.childTransform A f X) (H.childTransform A g Y) ≤
      ((descriptorJetBound (n+2) K)^K)^2*((descriptorJetBound (n+2) K)^K)^2*
        Real.sqrt (G.selfChildMaximum K A Ψ*H.selfChildMaximum K A Ψ) := by
  let := G.regular.probability
  let := H.regular.probability
  have hfinite : IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure H.v Ψ) := by
    rw [hv]
    infer_instance
  let := hfinite
  let μ := G.ρ.restrict ((G.Q.descendant G.X).descendant X).carrier
  let ν := H.ρ.restrict ((H.Q.descendant H.X).descendant Y).carrier
  have hM : 0 < profileModelMass G.profile G.N G.p := by unfold profileModelMass; positivity
  have hP : 0 < profileModelMass H.profile H.N H.p := by unfold profileModelMass; positivity
  have hU : Measurable (G.childTransform A f X) :=
    measurable_endpointTransform μ _ _
      (f.value_measurable G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.masks A)
  have hV : Measurable (H.childTransform A g Y) :=
    measurable_endpointTransform ν _ _
      (g.value_measurable H.Q H.ρ (fun t => H.profile (t/H.N)) H.N H.σ H.J H.i H.masks A)
  have hjet : 0 ≤ (descriptorJetBound (n+2) K)^K*A⁻¹ := by
    have := descriptorJetBound_one_le (n+2) K
    positivity
  have hUbound := fun z : ℝ × Sphere (n+2) => endpointTransform_norm_le μ hM _
    (f.value_norm_le G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.masks G.separated hA) z.1 z.2
  have hVbound := fun z : ℝ × Sphere (n+2) => endpointTransform_norm_le ν hP _
    (g.value_norm_le H.Q H.ρ (fun t => H.profile (t/H.N)) H.N H.σ H.J H.i H.masks H.separated hA) z.1 z.2
  have hleft := G.child_self_energy_le hA f X hX Ψ
  have hright := H.child_self_energy_le hA g Y hY Ψ
  rw [hp,hv] at hright
  let C : ℝ := ((descriptorJetBound (n+2) K)^K)^2*((descriptorJetBound (n+2) K)^K)^2
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hCS := independentAngularEnergy_le_self_sqrt G.p G.v Ψ _ _ hU hV
    (div_nonneg (mul_nonneg hjet measureReal_nonneg) hM.le)
    (div_nonneg (mul_nonneg hjet measureReal_nonneg) hP.le) hUbound hVbound
  apply (hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hleft) (Real.sqrt_le_sqrt hright)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq
  change Real.sqrt (C*G.selfChildMaximum K A Ψ)*Real.sqrt (C*H.selfChildMaximum K A Ψ) = _
  rw [Real.sqrt_mul hC,Real.sqrt_mul hC,
    Real.sqrt_mul (G.selfChildMaximum_nonneg K A Ψ)]
  calc
    _ = (Real.sqrt C)^2*(Real.sqrt (G.selfChildMaximum K A Ψ)*
        Real.sqrt (H.selfChildMaximum K A Ψ)) := by ring
    _ = _ := by rw [Real.sq_sqrt hC]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
namespace JetStateGraphData
variable {n k : ℕ} {α B : ℝ}
end JetStateGraphData
theorem exists_two_profile_graph_step
    (hpublished : PublishedGnomonicSurface) (n K k : ℕ) (hn : 1 ≤ n)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ u, Ψ u ≤ W)
    (hsupp : ∀ u, Ψ u ≠ 0 → u ∈ Ioo (1/4:ℝ) 4)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ B Z A C : ℝ, 1 ≤ B ∧ 1 ≤ Z ∧ 0 ≤ A ∧ 0 < C ∧
      ∀ G H : JetStateGraphData n k α B, JetGraphAlignment G H →
      IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure G.v Ψ) →
      ∀ (f : DescriptorJetSymbol n K k G.F G.Dq)
        (g : DescriptorJetSymbol n K k H.F H.Dq),
      independentAngularEnergy G.a G.v Ψ
        (fun z => endpointTransform (G.ρ.restrict (G.Q.descendant G.X).carrier)
          (profileModelMass G.profile G.N G.a) (G.symbol f Z) z.1 z.2)
        (fun z => endpointTransform (H.ρ.restrict (H.Q.descendant H.X).carrier)
          (profileModelMass H.profile H.N H.a) (H.symbol g Z) z.1 z.2) ≤
      G.twoProfileCoefficient H *
        (((descriptorJetBound (n+2) K)^K)^2*((descriptorJetBound (n+2) K)^K)^2*
          Real.sqrt (G.selfChildMaximum K Z Ψ*H.selfChildMaximum K Z Ψ)) +
        G.twoProfileError H A C W T := by
  obtain ⟨B,Z,hB,hZ,hadm⟩ := exists_descriptorJetSymbol_admissible n K k
  obtain ⟨A,C,hA,hC,hgraph⟩ := dyadic_profile_graph_energy_step hpublished n k hn
    φ Ψ hφ hΨ hpos hzero hW hΨW hsupp hα T
  refine ⟨B,Z,A,C,hB,hZ,hA,hC,?_⟩
  intro G H hsame hfinite f g
  let := hfinite
  let := G.regular.probability
  let := H.regular.probability
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hsymG : ChartSymbolControl k (G.symbol f Z) 1 G.Dgraph :=
    ((hadm G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.F G.masks G.separated
      G.Dq G.Dmask G.Dsymbol G.Dq_nonneg G.Dmask_one G.Dsymbol_one G.mask_scale G.list_scale f).mono
      (add_nonneg G.Dq_nonneg (zero_le_one.trans G.Dsymbol_one)) G.symbol_scale (subset_refl _)).1
  have hsymH : ChartSymbolControl k (H.symbol g Z) 1 G.Dgraph := by
    rw [← hsame.Dgraph]
    exact ((hadm H.Q H.ρ (fun t => H.profile (t/H.N)) H.N H.σ H.J H.i H.F H.masks H.separated
      H.Dq H.Dmask H.Dsymbol H.Dq_nonneg H.Dmask_one H.Dsymbol_one H.mask_scale H.list_scale g).mono
      (add_nonneg H.Dq_nonneg (zero_le_one.trans H.Dsymbol_one)) H.symbol_scale (subset_refl _)).1
  let E : ℝ := ((descriptorJetBound (n+2) K)^K)^2*((descriptorJetBound (n+2) K)^K)^2*
    Real.sqrt (G.selfChildMaximum K Z Ψ*H.selfChildMaximum K Z Ψ)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hchild (row) (hr : row ∈ (G.Q.descendant G.X).occupiedPaths G.ρ (G.p-G.a) ×ˢ
      (H.Q.descendant H.X).occupiedPaths H.ρ (G.p-G.a)) :
      independentAngularEnergy G.p G.v Ψ
        (fun z => endpointTransform (G.ρ.restrict ((G.Q.descendant G.X).descendant row.1).carrier)
          (profileModelMass G.profile G.N G.p) (G.symbol f Z) z.1 z.2)
        (fun z => endpointTransform (H.ρ.restrict ((H.Q.descendant H.X).descendant row.2).carrier)
          (profileModelMass H.profile G.N G.p) (H.symbol g Z) z.1 z.2) ≤ E := by
    have hh := Finset.mem_product.mp hr
    have hy : row.2 ∈ (H.Q.descendant H.X).occupiedPaths H.ρ (H.p-H.a) := by
      simpa only [hsame.p,hsame.a] using hh.2
    have he := two_graph_child_energy_le G H hZpos hsame.p hsame.v f g row.1 row.2 hh.1 hy Ψ
    unfold JetStateGraphData.childTransform at he
    simpa only [hsame.p,hsame.N] using he
  have hresult := hgraph G.Q H.Q G.unit H.unit G.ρ H.ρ G.N G.s H.s G.lam
    G.profile H.profile G.regular
    (by simpa only [hsame.N,hsame.lam] using H.regular) G.N_pos
    G.a G.p G.g H.g G.σ G.ap G.pN G.σ_nonneg G.ag G.gp G.gap
    (by simpa only [hsame.a] using H.ag) (by simpa only [hsame.p] using H.gp)
    (by simpa only [hsame.a,hsame.σ,hsame.N] using H.gap)
    G.X H.X G.X_length (H.X_length.trans hsame.a)
    G.v G.τ G.δ G.capBound 1 G.Dgraph G.τ_pos G.δ_pos G.δ_small
    G.capBound_nonneg (by norm_num) G.Dgraph_one G.cap_scale G.endpoint_scale G.phase_error
    G.frequency G.test_scale G.caps id G.partition G.cap_control G.cap_nonneg G.partition_one
    (G.symbol f Z) (H.symbol g Z) hsymG hsymH
    (angularTestWidth G.N G.σ G.J (G.i+1) G.p)
    (angularTestWidth H.N H.σ H.J (H.i+1) H.p) G.left_width
    (by simpa only [hsame.τ,hsame.δ,hsame.a] using H.left_width)
    (G.symbol_parallel_test f Z G.X G.X_length)
    (by
      have ht := H.symbol_parallel_test g Z H.X H.X_length
      unfold profileExcess at ht
      simpa only [hsame.p,hsame.a,hsame.N,hsame.σ] using ht) E hE hchild
  unfold JetStateGraphData.twoProfileCoefficient JetStateGraphData.twoProfileError
  unfold profileExcess
  simpa only [hsame.N,hsame.a,hsame.p,E,add_assoc] using hresult
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace JetStateGraphData
variable {n k : ℕ} {α B : ℝ}
end JetStateGraphData
theorem exists_two_graph_error_order (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (T : ℝ) (minOrder : ℕ := 0) :
    ∃ k : ℕ, minOrder ≤ k ∧ ∀ {α B A C W Cap V : ℝ},
      0 ≤ A → 0 ≤ C → 0 ≤ W → 0 ≤ Cap → 0 ≤ V →
      ∀ G H : JetStateGraphData (m+1) k α B, JetGraphAlignment G H →
      G.v ≤ G.N →
      (G.caps.card:ℝ) ≤ Cap*((2:ℝ)^G.N)^(m+3) →
      16*G.Dgraph/((2:ℝ)^G.v*G.τ) ≤ V*((2:ℝ)^G.N)^(-(26*σ)) →
      G.twoProfileError H A C W (T+(11*(m+3):ℕ)) ≤
        Cap^2*((A*(4^k*G.capBound)*(sphereMeasure (m+3)).real univ*(4*W))*V^k+
          C*((sphereMeasure (m+3)).real univ)^2)*((2:ℝ)^G.N)^(-T) := by
  obtain ⟨k,hmin,hk⟩ := profile_graph_error_arbitrary_power (m+3) hσ T minOrder
  refine ⟨k,hmin,?_⟩
  intro α B A C W Cap V hA hC hW hCap hV G H hsame hv hcard hratio
  have hG : G.profile ((G.a:ℝ)/G.N) ≤ (m+3:ℕ) :=
    (G.regular.range _ ⟨by positivity,by
      apply (div_le_one (Nat.cast_pos.mpr G.N_pos)).mpr
      exact_mod_cast G.ap.trans G.pN⟩).2
  have hH : H.profile ((G.a:ℝ)/G.N) ≤ (m+3:ℕ) := by
    have hh := (H.regular.range ((H.a:ℝ)/H.N) ⟨by positivity,by
      apply (div_le_one (Nat.cast_pos.mpr H.N_pos)).mpr
      exact_mod_cast H.ap.trans H.pN⟩).2
    simpa only [hsame.a,hsame.N] using hh
  have hh := hk hA hC hW G.capBound_nonneg (by norm_num : (0:ℝ) ≤ 1)
    (G.Q.descendant G.X) (H.Q.descendant H.X) G.ρ H.ρ G.profile H.profile
    G.N G.a G.p G.N_pos G.ap G.pN hG hH
    (zero_le_one.trans G.Dgraph_one) hv G.τ_pos hCap hV hcard hratio
  simpa only [JetStateGraphData.twoProfileError,hsame.N,hsame.a,hsame.p,
    mul_one,one_mul,mul_assoc] using hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
namespace PolicyJetData
variable {m : ℕ}
end PolicyJetData
theorem exists_outer_policy_graph_step
    (hpublished : PublishedGnomonicSurface) (m K : ℕ)
    {σ : ℝ} (hσ : 0 < σ) (hσsmall : σ ≤ 1/100)
    {J : ℕ} (hJ : 0 < J) (T : ℝ)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ u, Ψ u ≤ W)
    (hsupp : ∀ u, Ψ u ≠ 0 → u ∈ Ioo (1/4:ℝ) 4) (minOrder : ℕ := 0) :
    ∃ (L : ℕ) (Z : ℝ) (N₀ : ℕ), minOrder ≤ L ∧ 1 ≤ Z ∧
      ∀ P Q : PolicyJetData m, P.N = Q.N → P.lam = Q.lam →
      P.σ = σ → Q.σ = σ → P.J = J → Q.J = J → P.Z = Z → Q.Z = Z →
      P.a = 0 → Q.a = 0 → P.t = P.N → Q.t = Q.N →
      N₀ ≤ P.N → P.i+1 ≤ P.J → Q.i+1 ≤ Q.J →
      ∀ c : ℕ, 4*c ≤ P.N →
      (∀ b ∈ P.outerList c, ∀ w ∈ P.masks b, ∀ z ∈ P.masks b, w ≠ z →
        descriptorMaskRadius P.N P.σ b/2 ≤ dist w z) →
      (∀ b ∈ Q.outerList c, ∀ w ∈ Q.masks b, ∀ z ∈ Q.masks b, w ≠ z →
        descriptorMaskRadius Q.N Q.σ b/2 ≤ dist w z) →
      ∀ (f : DescriptorJetSymbol (m+1) K L (P.outerList c) 1)
        (g : DescriptorJetSymbol (m+1) K L (Q.outerList c) 1),
      independentAngularEnergy P.a P.t Ψ
        (fun z => endpointTransform (P.ρ.restrict (P.Q.descendant P.X).carrier)
          (profileModelMass P.profile P.N P.a)
          (f.value P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks P.Z) z.1 z.2)
        (fun z => endpointTransform (Q.ρ.restrict (Q.Q.descendant Q.X).carrier)
          (profileModelMass Q.profile Q.N Q.a)
          (g.value Q.Q Q.ρ (fun u => Q.profile (u/Q.N)) Q.N Q.σ Q.J Q.i Q.masks Q.Z) z.1 z.2) ≤
      P.outerCoefficient Q c*
        (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*
          Real.sqrt ((P.diagonal P.X P.X_length).graphChild K L c Ψ*
            (Q.diagonal Q.X Q.X_length).graphChild K L c Ψ)) + ((2:ℝ)^P.N)^(-T) := by
  obtain ⟨k,hmin,herr⟩ := exists_two_graph_error_order m hσ (T+1) minOrder
  obtain ⟨B,Z,A,C,hB,hZ,hA,hC,hgraph⟩ := exists_two_profile_graph_step hpublished
    (m+1) K k (by omega) φ Ψ hφ hΨ hpos hzero hW hΨW hsupp
    (by positivity : 0 < 20*σ) (T+1+(11*(m+3):ℕ))
  obtain ⟨Hcap,hHcap,hcaps⟩ := exists_controlled_cap_partition (m+1) k
  let c₀ : ℝ := 1/4
  let Cgeo : ℝ := 1+4*Real.sqrt (m+3:ℕ)
  let Cap : ℝ := (4*c₀⁻¹+5)^(m+3)
  let V : ℝ := 16*Cgeo*(4+c₀⁻¹)
  let E : ℝ := Cap^2*((A*(4^k*Hcap)*(sphereMeasure (m+3)).real univ*(4*W))*V^k+
    C*((sphereMeasure (m+3)).real univ)^2)
  obtain ⟨Nerr,hNerr⟩ := Regularization.fixed_constant_absorbed (by norm_num : (0:ℝ) < 1) E
  obtain ⟨Nlarge,hNlarge⟩ := Regularization.fixed_constant_absorbed
    (by positivity : 0 < 20*σ) (40*Real.sqrt (m+3:ℕ)+4*Real.pi)
  let Nlist := Classical.choose (eventual_descriptor_list_scale 4 hB hσ)
  let Nwidth := Classical.choose (uniform_graph_parallel_width (m+3) hσ hJ)
  refine ⟨k,Z,max (max Nerr Nlarge) (max Nlist Nwidth),hmin,hZ,?_⟩
  intro P Q hNsame hLsame hσP hσQ hJP hJQ hZP hZQ haP haQ htP htQ hN hiP hiQ c hc hsepP hsepQ f g
  have hlarge := hNlarge P.N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hlarge₁ : 40*Real.sqrt (m+3:ℕ) ≤ ((2:ℝ)^P.N)^(20*σ) := by linarith [Real.pi_pos]
  have hlarge₂ : 4*Real.pi ≤ ((2:ℝ)^P.N)^(20*σ) := by linarith [Real.sqrt_nonneg (m+3:ℕ)]
  have hpσ : 0 < P.σ := by simpa only [hσP] using hσ
  have hqσ : 0 < Q.σ := by simpa only [hσQ] using hσ
  have hpJ : 0 < P.J := by simpa only [hJP] using hJ
  have hqJ : 0 < Q.J := by simpa only [hJQ] using hJ
  have hlistP : Classical.choose (eventual_descriptor_list_scale 4 hB hpσ) ≤ P.N := by
    simpa only [hσP] using (le_max_left Nlist Nwidth).trans ((le_max_right _ _).trans hN)
  have hlistQ : Classical.choose (eventual_descriptor_list_scale 4 hB hqσ) ≤ Q.N := by
    simpa only [hσQ,← hNsame] using (le_max_left Nlist Nwidth).trans ((le_max_right _ _).trans hN)
  have hwidthP : Classical.choose (uniform_graph_parallel_width (m+3) hpσ hpJ) ≤ P.N := by
    simpa only [hσP,hJP] using (le_max_right Nlist Nwidth).trans ((le_max_right _ _).trans hN)
  have hwidthQ : Classical.choose (uniform_graph_parallel_width (m+3) hqσ hqJ) ≤ Q.N := by
    simpa only [hσQ,hJQ,← hNsame] using (le_max_right Nlist Nwidth).trans ((le_max_right _ _).trans hN)
  have hc₀ : 0 < c₀ := by norm_num [c₀]
  have hcsmall : c₀ ≤ 1/2 := by norm_num [c₀]
  have hCgeo : 1 ≤ Cgeo := by dsimp [Cgeo]; linarith [Real.sqrt_nonneg (m+3:ℕ)]
  have hCdim : 4*Real.sqrt (m+3:ℕ) ≤ Cgeo := by dsimp [Cgeo]; linarith
  have hscaleP := policy_graph_scale_data (m+3) P.N_pos hpσ hc₀ hcsmall hCgeo hCdim
    (P.outer_geometry haP htP hc hpσ.le (by simpa only [hσP] using hσsmall)).1
    (P.outer_geometry haP htP hc hpσ.le (by simpa only [hσP] using hσsmall)).2.1
    (P.outer_geometry haP htP hc hpσ.le (by simpa only [hσP] using hσsmall)).2.2
    (by simpa only [hσP] using hlarge₁) (by simpa only [hσP] using hlarge₂)
  have hcQ : 4*c ≤ Q.N := by simpa only [← hNsame] using hc
  have hscaleQ := policy_graph_scale_data (m+3) Q.N_pos hqσ hc₀ hcsmall hCgeo hCdim
    (Q.outer_geometry haQ htQ hcQ hqσ.le (by simpa only [hσQ] using hσsmall)).1
    (Q.outer_geometry haQ htQ hcQ hqσ.le (by simpa only [hσQ] using hσsmall)).2.1
    (Q.outer_geometry haQ htQ hcQ hqσ.le (by simpa only [hσQ] using hσsmall)).2.2
    (by simpa only [hσQ,← hNsame] using hlarge₁) (by simpa only [hσQ,← hNsame] using hlarge₂)
  obtain ⟨S,η,hcard,hone,hnonneg,hcontrol⟩ := hcaps
    (policyGraphRadius P.N P.a c P.σ c₀) hscaleP.1 (hscaleP.2.1.trans (by norm_num))
  have hcontrolQ : ∀ w ∈ S, ChartCapControl k (η w) (w : Space (m+3))
      (policyGraphRadius Q.N Q.a c Q.σ c₀) Hcap := by
    simpa only [← hNsame,haP,haQ,hσP,hσQ] using hcontrol
  let G₀ := P.outerGraphData σ hσP k B hB hpσ hpJ hiP hlistP hwidthP c haP htP hc
    (by simpa only [hσP] using hσsmall) hsepP c₀ Cgeo Hcap hc₀ hcsmall hCgeo hCdim hHcap
    (by simpa only [hσP] using hlarge₁) (by simpa only [hσP] using hlarge₂) S η hcontrol hnonneg hone
  let H₀ := Q.outerGraphData σ hσQ k B hB hqσ hqJ hiQ hlistQ hwidthQ c haQ htQ hcQ
    (by simpa only [hσQ] using hσsmall) hsepQ c₀ Cgeo Hcap hc₀ hcsmall hCgeo hCdim hHcap
    (by simpa only [hσQ,← hNsame] using hlarge₁) (by simpa only [hσQ,← hNsame] using hlarge₂)
    S η hcontrolQ hnonneg hone
  let D := max G₀.Dgraph H₀.Dgraph
  let G := G₀.withGraphScale D (le_max_left _ _)
  let H := H₀.withGraphScale D (le_max_right _ _)
  have hsame : JetGraphAlignment G H := {
    N := hNsame.symm, a := haQ.trans haP.symm, p := rfl, lam := hLsame.symm,
    σ := hσQ.trans hσP.symm, v := congrArg (fun n : ℕ => (n:ℝ)) (htQ.trans (hNsame.symm.trans htP.symm)),
    τ := by change policyGraphWidth Q.N c Q.σ = policyGraphWidth P.N c P.σ; rw [hNsame,hσP,hσQ]
    δ := by change policyGraphRadius Q.N Q.a c Q.σ c₀ = policyGraphRadius P.N P.a c P.σ c₀
            rw [hNsame,haP,haQ,hσP,hσQ]
    Dgraph := rfl }
  have hcap : (G.caps.card:ℝ) ≤ Cap*((2:ℝ)^G.N)^(m+3) :=
    policyGraphCap_count (by omega : c ≤ P.N) hpσ.le hc₀ hcard
  have hratioP : 16*G₀.Dgraph/((2:ℝ)^(P.t:ℝ)*policyGraphWidth P.N c P.σ) ≤
      V*((2:ℝ)^P.N)^(-(26*σ)) := by
    change 16*policyGraphScale P.N P.a c (P.outerLongest c) P.σ c₀ Cgeo /
      ((2:ℝ)^(P.t:ℝ)*policyGraphWidth P.N c P.σ) ≤ _
    simpa only [V,hσP,Real.rpow_natCast,neg_mul] using hscaleP.2.2.2.2.2.2.2.2
  have hratioQ : 16*H₀.Dgraph/((2:ℝ)^(P.t:ℝ)*policyGraphWidth P.N c P.σ) ≤
      V*((2:ℝ)^P.N)^(-(26*σ)) := by
    change 16*policyGraphScale Q.N Q.a c (Q.outerLongest c) Q.σ c₀ Cgeo /
      ((2:ℝ)^(P.t:ℝ)*policyGraphWidth P.N c P.σ) ≤ _
    simpa only [V,hσP,hσQ,htQ,htP,← hNsame,Real.rpow_natCast,neg_mul] using hscaleQ.2.2.2.2.2.2.2.2
  have hratio : 16*G.Dgraph/((2:ℝ)^G.v*G.τ) ≤ V*((2:ℝ)^G.N)^(-(26*σ)) := by
    change 16*max G₀.Dgraph H₀.Dgraph/((2:ℝ)^(P.t:ℝ)*policyGraphWidth P.N c P.σ) ≤ _
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16)]
    apply (div_le_iff₀ (by unfold policyGraphWidth; positivity)).mpr
    exact max_le ((div_le_iff₀ (by unfold policyGraphWidth; positivity)).mp hratioP)
      ((div_le_iff₀ (by unfold policyGraphWidth; positivity)).mp hratioQ)
  have he := herr hA hC.le hW (show 0 ≤ Cap by dsimp [Cap]; positivity)
    (show 0 ≤ V by dsimp [V]; positivity) G H hsame (by change (P.t:ℝ) ≤ P.N; rw [htP]) hcap hratio
  have he' : G.twoProfileError H A C W (T+1+(11*(m+3):ℕ)) ≤ ((2:ℝ)^P.N)^(-T) := by
    apply he.trans
    change E*((2:ℝ)^P.N)^(-(T+1)) ≤ _
    calc
      _ ≤ ((2:ℝ)^P.N)^1*((2:ℝ)^P.N)^(-(T+1)) :=
        mul_le_mul_of_nonneg_right (hNerr P.N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^P.N)]; congr 1; ring
  have hfinite := PlanarFalconer.sourceAngularShellMeasure_finite (P.t:ℝ) Ψ hW hΨW
    (fun u hu => by by_contra hn; exact (not_lt_of_ge hu.le) (hsupp u hn).2)
  have hg := hgraph G H hsame hfinite f g
  have hchildrenP : G.selfChildMaximum K Z Ψ = (P.diagonal P.X P.X_length).graphChild K k c Ψ := by
    change childJetStateMaximum (m+1) K k 1
      ((P.outerList c).filter (fun b => c < PlanarFalconer.descriptorAnchor b))
      P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks Z
      P.X P.X (c-P.a) (profileModelMass P.profile P.N c) c P.t Ψ = _
    change _ = childJetStateMaximum (m+1) K k 1
      (P.list.filter (fun b => c < PlanarFalconer.descriptorAnchor b))
      P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks P.Z
      P.X P.X (c-P.a) (profileModelMass P.profile P.N c) c P.t Ψ
    rw [P.outerList_drop (by omega)]
    rw [show P.list.filter (fun b => c < PlanarFalconer.descriptorAnchor b) =
      PlanarFalconer.remainingPolicyDescriptors P.policy P.N P.q P.a₀ P.t₀ c from
        PlanarFalconer.remainingPolicyDescriptors_drop P.policy P.N P.q P.a₀ P.t₀ (by omega),hZP]
  have hchildrenQ : H.selfChildMaximum K Z Ψ = (Q.diagonal Q.X Q.X_length).graphChild K k c Ψ := by
    change childJetStateMaximum (m+1) K k 1
      ((Q.outerList c).filter (fun b => c < PlanarFalconer.descriptorAnchor b))
      Q.Q Q.ρ (fun u => Q.profile (u/Q.N)) Q.N Q.σ Q.J Q.i Q.masks Z
      Q.X Q.X (c-Q.a) (profileModelMass Q.profile Q.N c) c Q.t Ψ = _
    change _ = childJetStateMaximum (m+1) K k 1
      (Q.list.filter (fun b => c < PlanarFalconer.descriptorAnchor b))
      Q.Q Q.ρ (fun u => Q.profile (u/Q.N)) Q.N Q.σ Q.J Q.i Q.masks Q.Z
      Q.X Q.X (c-Q.a) (profileModelMass Q.profile Q.N c) c Q.t Ψ
    rw [Q.outerList_drop (by omega)]
    rw [show Q.list.filter (fun b => c < PlanarFalconer.descriptorAnchor b) =
      PlanarFalconer.remainingPolicyDescriptors Q.policy Q.N Q.q Q.a₀ Q.t₀ c from
        PlanarFalconer.remainingPolicyDescriptors_drop Q.policy Q.N Q.q Q.a₀ Q.t₀ (by omega),hZQ]
  rw [hchildrenP,hchildrenQ] at hg
  apply (le_trans ?_ (add_le_add le_rfl he'))
  convert hg using 1 <;> first | rfl | simp only [hZP,hZQ,G,H,G₀,H₀,
    JetStateGraphData.withGraphScale,PolicyJetData.outerGraphData,JetStateGraphData.symbol]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem two_root_normalized_gain {R C x y : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (_hx : 0 ≤ x) (hy : 0 ≤ y) (A B P Q H loss : ℝ)
    (hxbound : x ≤ C*R^(2*A-P+loss))
    (hybound : y ≤ C*R^(2*B-Q+loss)) :
    R^(-A-B+H)*Real.sqrt (x*y) ≤ C*R^(H-(P+Q)/2+loss) := by
  have hsqrt : Real.sqrt (x*y) ≤ C*R^((2*A-P+loss+2*B-Q+loss)/2) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    apply (mul_le_mul hxbound hybound hy (by positivity)).trans_eq
    rw [mul_pow,← Real.rpow_natCast (R^((2*A-P+loss+2*B-Q+loss)/2)) 2,
      ← Real.rpow_mul hR.le]
    norm_num only [Nat.cast_ofNat]
    have he : ((2*A-P+loss+2*B-Q+loss)/2)*(2:ℝ) =
        (2*A-P+loss)+(2*B-Q+loss) := by ring
    rw [he]
    calc
      _ = C^2*(R^(2*A-P+loss)*R^(2*B-Q+loss)) := by ring
      _ = _ := by rw [← Real.rpow_add hR]
  calc
    _ ≤ R^(-A-B+H)*(C*R^((2*A-P+loss+2*B-Q+loss)/2)) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = C*R^((-A-B+H)+((2*A-P+loss+2*B-Q+loss)/2)) := by
      calc
        _ = C*(R^(-A-B+H)*R^((2*A-P+loss+2*B-Q+loss)/2)) := by ring
        _ = _ := by rw [← Real.rpow_add hR]
    _ = _ := by congr 2; ring
theorem two_root_gain_at_entry {R C x y : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (A B P Q H loss β error : ℝ)
    (hxbound : x ≤ C*R^(2*A-P+loss))
    (hybound : y ≤ C*R^(2*B-Q+loss))
    (hentry : H-(P+Q)/2 ≤ -β+error) :
    R^(-A-B+H)*Real.sqrt (x*y) ≤ C*R^(-β+error+loss) := by
  apply (two_root_normalized_gain (zero_lt_one.trans_le hR) hC hx hy
    A B P Q H loss hxbound hybound).trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
theorem PolicyJetData.rootExponentAt_nonneg {m : ℕ} (P : PolicyJetData m) (c : ℕ)
    {σ κ η : ℝ} (hσ : 0 ≤ σ) (hκ : 0 < κ) (hη : 0 ≤ η) (hlam : 0 ≤ P.lam)
    (hq : P.q = sourcePolicyBlock P.N κ)
    (hwide : c+100*P.q < P.t)
    (hratio : (sourcePolicyBlock P.N κ:ℝ)/P.N ≤ 2*κ)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N) :
    0 ≤ P.rootExponentAt c σ κ η := by
  have hA : DimensionalProfileLipschitz (m+3) P.policy P.N := by
    rw [hprofile]
    exact profileExcess_dimensional_lipschitz P.regular P.N_pos
  have hqpos := P.q_pos
  have hpot := dimensional_potential_le_final_start P.N_pos hA
    (show 0 < 10*sourcePolicyBlock P.N κ by rw [← hq]; omega)
    (show c+10*sourcePolicyBlock P.N κ ≤ P.t by rw [← hq]; omega)
    (P.base_right.trans P.base_N) (le_refl c) (show c ≤ P.t by omega)
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hpot
  have hcost : 20*((m+3:ℕ):ℝ)*(sourcePolicyBlock P.N κ:ℝ)/P.N ≤
      500*((m+3:ℕ):ℝ)*κ := by
    calc
      _ = (20*((m+3:ℕ):ℝ))*((sourcePolicyBlock P.N κ:ℝ)/P.N) := by ring
      _ ≤ (20*((m+3:ℕ):ℝ))*(2*κ) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m+3)) hκ.le]
  have hloss : 0 ≤ 10^6*(dimensionalBranchReserve (m+3) P.lam σ+σ)/κ := by
    have hh := dimensionalBranchReserve_nonneg (m+3) hlam hσ
    positivity
  have hpot' : PlanarFalconer.potential P.policy c P.t (10*sourcePolicyBlock P.N κ) ≤
      2*P.policy c+20*((m+3:ℕ):ℝ)*(sourcePolicyBlock P.N κ:ℝ)/P.N := by
    convert hpot using 1 <;> (first | rfl | ring)
  have hpaid := hpot'.trans (add_le_add_right hcost (2*P.policy c))
  unfold PolicyJetData.rootExponentAt
  linarith only [hpaid,hloss,hη]
theorem PolicyJetData.rootBoundAt_le_single_power {m : ℕ} (P : PolicyJetData m) (c : ℕ)
    (σ κ η : ℝ) (he : 0 ≤ P.rootExponentAt c σ κ η) :
    P.rootBoundAt c σ κ η ≤ (2*4^(sourceSmoothingLevels σ κ+1))*
      ((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η) := by
  have herr : ((2:ℝ)^P.N)^(-10:ℝ) ≤ ((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
  change 4^(sourceSmoothingLevels σ κ+1)*
    (((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η)+((2:ℝ)^P.N)^(-10:ℝ)) ≤ _
  calc
    _ ≤ 4^(sourceSmoothingLevels σ κ+1)*
        (((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η)+((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η)) := by gcongr
    _ = _ := by ring
theorem outer_coefficient_two_root_gain {m K : ℕ} (P Q : PolicyJetData m)
    (hN : P.N = Q.N) (hLam : P.lam = Q.lam)
    (haP : P.a = 0) (haQ : Q.a = 0)
    (hprofileP : P.policy = profileExcess (d := m+3) P.profile P.N)
    (hprofileQ : Q.policy = profileExcess (d := m+3) Q.profile Q.N)
    (c : ℕ) (σ κ η β error C x y : ℝ) (hσP : P.σ = σ)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxbound : x ≤ C*((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η))
    (hybound : y ≤ C*((2:ℝ)^Q.N)^(Q.rootExponentAt c σ κ η))
    (hentry : min (PlanarFalconer.height P.policy 0 c) (PlanarFalconer.height Q.policy 0 c)-
      (PlanarFalconer.potential P.policy c P.t (10*sourcePolicyBlock P.N κ)+
        PlanarFalconer.potential Q.policy c Q.t (10*sourcePolicyBlock Q.N κ))/2 ≤ -β+error) :
    P.outerCoefficient Q c*
      (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*Real.sqrt (x*y)) ≤
    (2*11^(m+3)*(((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2)*C)*
      ((2:ℝ)^P.N)^(-β+error+outerRootLoss m P.lam σ κ η+outerGraphLoss m P.lam σ) := by
  let R : ℝ := (2:ℝ)^P.N
  let H := min (PlanarFalconer.height P.policy 0 c) (PlanarFalconer.height Q.policy 0 c)
  let D : ℝ := ((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hx' : x ≤ C*R^(2*P.policy c-
      PlanarFalconer.potential P.policy c P.t (10*sourcePolicyBlock P.N κ)+outerRootLoss m P.lam σ κ η) := by
    simpa only [PolicyJetData.rootExponentAt,outerRootLoss,R,add_assoc] using hxbound
  have hy' : y ≤ C*R^(2*Q.policy c-
      PlanarFalconer.potential Q.policy c Q.t (10*sourcePolicyBlock Q.N κ)+outerRootLoss m P.lam σ κ η) := by
    simpa only [PolicyJetData.rootExponentAt,← hN,← hLam,outerRootLoss,R,add_assoc] using hybound
  have hg := two_root_gain_at_entry hR hC hx hy (P.policy c) (Q.policy c)
    (PlanarFalconer.potential P.policy c P.t (10*sourcePolicyBlock P.N κ))
    (PlanarFalconer.potential Q.policy c Q.t (10*sourcePolicyBlock Q.N κ))
    H (outerRootLoss m P.lam σ κ η) β error hx' hy' hentry
  have hp0 : P.policy 0 = 0 := by rw [hprofileP]; exact profileExcess_zero P.Q P.ρ P.regular
  have hq0 : Q.policy 0 = 0 := by rw [hprofileQ]; exact profileExcess_zero Q.Q Q.ρ Q.regular
  have hcoeff : P.outerCoefficient Q c =
      2*11^(m+3)*(R^(outerGraphLoss m P.lam σ)*R^(-P.policy c-Q.policy c+H)) := by
    unfold PolicyJetData.outerCoefficient outerGraphLoss
    rw [haP,haQ,← hprofileP,← hprofileQ,hp0,hq0,hσP]
    rw [← Real.rpow_add (zero_lt_one.trans_le hR)]
    congr 2
    dsimp [H]
    ring
  rw [hcoeff]
  change (2*11^(m+3)*(R^(outerGraphLoss m P.lam σ)*R^(-P.policy c-Q.policy c+H)))*
    (D*Real.sqrt (x*y)) ≤ _
  calc
    _ = (2*11^(m+3)*D)*R^(outerGraphLoss m P.lam σ)*
      (R^(-P.policy c-Q.policy c+H)*Real.sqrt (x*y)) := by ring
    _ ≤ (2*11^(m+3)*D)*R^(outerGraphLoss m P.lam σ)*
      (C*R^(-β+error+outerRootLoss m P.lam σ κ η)) := by
      apply mul_le_mul_of_nonneg_left hg
      dsimp [D]
      positivity
    _ = (2*11^(m+3)*D*C)*(R^(outerGraphLoss m P.lam σ)*
        R^(-β+error+outerRootLoss m P.lam σ κ η)) := by ring
    _ = _ := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hR)]
      congr 2
      ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
theorem exists_uniform_outer_angular_bound
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ κ η T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hgap : σ < κ/1000)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hloss : 4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1)
    (hT : (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧ 0 < N₀ ∧
      ∀ P Q : PolicyJetData m, P.N = Q.N → P.lam = lam → Q.lam = lam →
      P.σ = σ → Q.σ = σ → P.J = sourceSmoothingLevels σ κ → Q.J = sourceSmoothingLevels σ κ →
      P.q = sourcePolicyBlock P.N κ → Q.q = sourcePolicyBlock Q.N κ →
      P.Z = Z → Q.Z = Z → P.a = 0 → Q.a = 0 → P.t = P.N → Q.t = Q.N →
      N₀ ≤ P.N → P.i = 0 → Q.i = 0 →
      P.policy = profileExcess (d := m+3) P.profile P.N →
      Q.policy = profileExcess (d := m+3) Q.profile Q.N →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ Q.masks b,
        dist w c ≤ descriptorMaskRadius Q.N Q.σ b/2) →
      ∀ c : ℕ, 4*c ≤ P.N → c+100*P.q < P.N →
      (∀ b ∈ P.outerList c, ∀ w ∈ P.masks b, ∀ z ∈ P.masks b, w ≠ z →
        descriptorMaskRadius P.N P.σ b/2 ≤ dist w z) →
      (∀ b ∈ Q.outerList c, ∀ w ∈ Q.masks b, ∀ z ∈ Q.masks b, w ≠ z →
        descriptorMaskRadius Q.N Q.σ b/2 ≤ dist w z) →
      ∀ (f : DescriptorJetSymbol (m+1) K L (P.outerList c) 1)
        (g : DescriptorJetSymbol (m+1) K L (Q.outerList c) 1),
      independentAngularEnergy P.a P.t Ψ
        (fun z => endpointTransform (P.ρ.restrict (P.Q.descendant P.X).carrier)
          (profileModelMass P.profile P.N P.a)
          (f.value P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks P.Z) z.1 z.2)
        (fun z => endpointTransform (Q.ρ.restrict (Q.Q.descendant Q.X).carrier)
          (profileModelMass Q.profile Q.N Q.a)
          (g.value Q.Q Q.ρ (fun u => Q.profile (u/Q.N)) Q.N Q.σ Q.J Q.i Q.masks Q.Z) z.1 z.2) ≤
      ((2:ℝ)^P.N)^(outerEntryExponent P Q c κ+outerRootLoss m lam σ κ η+
        outerGraphLoss m lam σ+ε)+((2:ℝ)^P.N)^(-T) := by
  obtain ⟨K,Lr,Zr,Nr,hK,hZr,hNr,hroot⟩ := exists_flexible_graph_child
    hgnomonic hquadratic m hlam hσ hκ hκ1 hgap hη hη1 hloss hT
    φ Ψ hφ hΨ hsmooth hpos hzero hone hV hΨV hsupp minJet
  have hJ := PlanarFalconer.sourceSmoothingLevels_pos hσ hκ
  have hσsmall : σ ≤ 1/100 := by linarith
  obtain ⟨L,Z,Ng,hL,hZ,hgraph⟩ := exists_outer_policy_graph_step hgnomonic m K
    hσ hσsmall hJ T φ Ψ hφ hΨ hpos hzero hV hΨV hsupp Lr
  let C : ℝ := (Zr/Z)^4*(2*4^(sourceSmoothingLevels σ κ+1))
  let D : ℝ := 2*11^(m+3)*(((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2)*C
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨Nc,hNc⟩ := Regularization.fixed_constant_absorbed hε D
  obtain ⟨Nq,hNq⟩ := exists_nat_gt (1/κ)
  refine ⟨K,L,Z,max (max Nr Ng) (max Nc Nq),hK,hZ,by omega,?_⟩
  intro P Q hN hLamP hLamQ hσP hσQ hJP hJQ hqP hqQ hZP hZQ haP haQ htP htQ
    hlarge hiP hiQ hprofileP hprofileQ hcoverP hcoverQ c hc hwide hsepP hsepQ f g
  have hNrP : Nr ≤ P.N := by omega
  have hNrQ : Nr ≤ Q.N := by omega
  have hNgP : Ng ≤ P.N := by omega
  have hNcP : Nc ≤ P.N := by omega
  have hNqP : Nq ≤ P.N := by omega
  have hNP : (0:ℝ) < P.N := Nat.cast_pos.mpr P.N_pos
  have hkn : 1 < κ*(P.N:ℝ) := by
    have hh := (div_lt_iff₀ hκ).mp (hNq.trans_le (Nat.cast_le.mpr hNqP))
    linarith
  have hqratioP : (sourcePolicyBlock P.N κ:ℝ)/P.N ≤ 2*κ := by
    have hh : (sourcePolicyBlock P.N κ:ℝ) < κ*P.N+1 := Nat.ceil_lt_add_one (by positivity)
    exact (div_le_iff₀ hNP).mpr (by linarith)
  have hqratioQ : (sourcePolicyBlock Q.N κ:ℝ)/Q.N ≤ 2*κ := by simpa only [← hN] using hqratioP
  have hwP : c+100*P.q < P.t := by simpa only [htP] using hwide
  have hwQ : c+100*Q.q < Q.t := by simpa only [htQ,hqQ,← hN,← hqP] using hwide
  have hbaseP : (P.t₀:ℝ) ≤ P.t+P.σ*P.N := by
    rw [htP,hσP]
    exact (Nat.cast_le.mpr P.base_N).trans (le_add_of_nonneg_right (by positivity))
  have hbaseQ : (Q.t₀:ℝ) ≤ Q.t+Q.σ*Q.N := by
    rw [htQ,hσQ]
    exact (Nat.cast_le.mpr Q.base_N).trans (le_add_of_nonneg_right (by positivity))
  let Pd := P.diagonal P.X P.X_length
  let Qd := Q.diagonal Q.X Q.X_length
  have hbP := hroot K L le_rfl hL Pd hLamP hσP hJP hqP hNrP hiP hprofileP hcoverP hbaseP c
    (by change P.a ≤ c; omega) hwP
  have hbQ := hroot K L le_rfl hL Qd hLamQ hσQ hJQ hqQ hNrQ hiQ hprofileQ hcoverQ hbaseQ c
    (by change Q.a ≤ c; omega) hwQ
  have heP := P.rootExponentAt_nonneg c hσ.le hκ hη.le
    (by simpa only [hLamP] using hlam) hqP hwP hqratioP hprofileP
  have heQ := Q.rootExponentAt_nonneg c hσ.le hκ hη.le
    (by simpa only [hLamQ] using hlam) hqQ hwQ hqratioQ hprofileQ
  have hp : Pd.graphChild K L c Ψ ≤ C*((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η) := by
    change Pd.graphChild K L c Ψ ≤ (Zr/P.Z)^4*P.rootBoundAt c σ κ η at hbP
    rw [hZP] at hbP
    apply hbP.trans
    calc
      _ ≤ (Zr/Z)^4*((2*4^(sourceSmoothingLevels σ κ+1))*((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η)) :=
        mul_le_mul_of_nonneg_left (P.rootBoundAt_le_single_power c σ κ η heP) (by positivity)
      _ = _ := by dsimp [C]; ring
  have hq : Qd.graphChild K L c Ψ ≤ C*((2:ℝ)^Q.N)^(Q.rootExponentAt c σ κ η) := by
    change Qd.graphChild K L c Ψ ≤ (Zr/Q.Z)^4*Q.rootBoundAt c σ κ η at hbQ
    rw [hZQ] at hbQ
    apply hbQ.trans
    calc
      _ ≤ (Zr/Z)^4*((2*4^(sourceSmoothingLevels σ κ+1))*((2:ℝ)^Q.N)^(Q.rootExponentAt c σ κ η)) :=
        mul_le_mul_of_nonneg_left (Q.rootBoundAt_le_single_power c σ κ η heQ) (by positivity)
      _ = _ := by dsimp [C]; ring
  have hp0 : 0 ≤ Pd.graphChild K L c Ψ := childJetStateMaximum_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ψ
  have hq0 : 0 ≤ Qd.graphChild K L c Ψ := childJetStateMaximum_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ψ
  have hg := hgraph P Q hN (hLamP.trans hLamQ.symm) hσP hσQ hJP hJQ hZP hZQ
    haP haQ htP htQ hNgP (by rw [hiP,hJP]; exact hJ) (by rw [hiQ,hJQ]; exact hJ)
    c hc hsepP hsepQ f g
  have hgain := outer_coefficient_two_root_gain (K := K) P Q hN (hLamP.trans hLamQ.symm)
    haP haQ hprofileP hprofileQ c σ κ η 0 (outerEntryExponent P Q c κ) C
    (Pd.graphChild K L c Ψ) (Qd.graphChild K L c Ψ) hσP hC hp0 hq0 hp hq (by simp [outerEntryExponent])
  apply hg.trans
  apply add_le_add _ le_rfl
  apply hgain.trans
  simp only [neg_zero,zero_add,hLamP]
  change D*((2:ℝ)^P.N)^(outerEntryExponent P Q c κ+outerRootLoss m lam σ κ η+outerGraphLoss m lam σ) ≤ _
  calc
    _ ≤ ((2:ℝ)^P.N)^ε*((2:ℝ)^P.N)^(outerEntryExponent P Q c κ+outerRootLoss m lam σ κ η+outerGraphLoss m lam σ) :=
      mul_le_mul_of_nonneg_right (hNc P.N hNcP) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
 theorem regularized_profiles_entry {d : ℕ} (hd : 0 < d)
    (Q : Fin 2 → DyadicCube d) (ρ : Fin 2 → Measure (Space d))
    (m : Fin 2 → ℝ → ℝ) (N q : ℕ) {χ β lam : ℝ}
    (hreg : ∀ i, Regularization.RegularizedProfileData (Q i) (ρ i) N
      ((d:ℝ)/2+χ) lam (m i))
    (hχ : 0 < χ) (hβ : 0 < β) (hlam : 0 ≤ lam)
    (hsmall : β+((d:ℝ)+4)*lam < χ/4)
    (hN : 0 < N) (hlarge : 2*(d:ℝ) ≤ β*N) (hq : 0 < q) (hqsmall : 4*q ≤ N) :
    let A := fun i => profileExcess (d := d) (m i) N
    ∃ c : ℕ, c < N ∧ β*N/(2*(d:ℝ)) ≤ (c:ℝ) ∧ (c:ℝ) < N/4 ∧
      c+q ≤ N ∧
      (∀ i n, c ≤ n → n ≤ N → β-(d:ℝ)/N ≤ A i n) ∧
      min (PlanarFalconer.height (A 0) 0 c) (PlanarFalconer.height (A 1) 0 c) ≤
        β+((d:ℝ)+4)*lam ∧
      (∀ i, 2*β-2*(d:ℝ)/N ≤ PlanarFalconer.potential (A i) c N q) ∧
      -A 0 c-A 1 c+
        min (PlanarFalconer.height (A 0) 0 c) (PlanarFalconer.height (A 1) 0 c)+
        ((2*A 0 c-PlanarFalconer.potential (A 0) c N q)+
          (2*A 1 c-PlanarFalconer.potential (A 1) c N q))/2 ≤
        -β+((d:ℝ)+4)*lam+2*(d:ℝ)/N := by
  apply exists_assembly_entry (fun i => profileExcess (d := d) (m i) N) N q
    (Nat.cast_pos.mpr hd) hχ hβ (by positivity) hsmall hN hlarge hq hqsmall
  · intro i
    exact profileExcess_zero (Q i) (ρ i) (hreg i)
  · intro i n hn
    simpa only [add_sub_cancel_left] using
      profileExcess_envelope (Q i) (ρ i) (hreg i) hN hn
  · intro i a b ha hb
    exact profileExcess_lipschitz (Q i) (ρ i) (hreg i) hN b a hb ha
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (sourcePolicyBlock)
 theorem exists_policy_profile_entry {m : ℕ} (P Q : PolicyJetData m)
    {χ β lam κ : ℝ} (hχ : 0 < χ) (hβ : 0 < β) (hlam : 0 ≤ lam)
    (hsmall : β+((m+3:ℕ)+4)*lam < χ/4)
    (hN : P.N = Q.N) (hLamP : P.lam = lam) (hLamQ : Q.lam = lam)
    (hsP : P.s = (m+3:ℕ)/2+χ) (hsQ : Q.s = (m+3:ℕ)/2+χ)
    (htP : P.t = P.N) (htQ : Q.t = Q.N)
    (hprofileP : P.policy = profileExcess (d := m+3) P.profile P.N)
    (hprofileQ : Q.policy = profileExcess (d := m+3) Q.profile Q.N)
    (hqP : P.q = sourcePolicyBlock P.N κ)
    (hlarge : 2*(m+3:ℕ) ≤ β*P.N)
    (hqsmall : 400*P.q ≤ P.N) :
    ∃ c : ℕ, 4*c ≤ P.N ∧ c+100*P.q < P.N ∧
      β*P.N/(2*(m+3:ℕ)) ≤ (c:ℝ) ∧
      (∀ n, c ≤ n → n ≤ P.N → β-(m+3:ℕ)/P.N ≤ P.policy n) ∧
      (∀ n, c ≤ n → n ≤ Q.N → β-(m+3:ℕ)/Q.N ≤ Q.policy n) ∧
      outerEntryExponent P Q c κ ≤ -β+((m+3:ℕ)+4)*lam+2*(m+3:ℕ)/P.N := by
  let cubes : Fin 2 → DyadicCube (m+3) := ![P.Q,Q.Q]
  let laws : Fin 2 → Measure (Space (m+3)) := ![P.ρ,Q.ρ]
  let profiles : Fin 2 → ℝ → ℝ := ![P.profile,Q.profile]
  have hp := P.regular
  have hq := Q.regular
  rw [hsP,hLamP] at hp
  rw [hsQ,hLamQ,← hN] at hq
  have hreg : ∀ i, Regularization.RegularizedProfileData (cubes i) (laws i) P.N
      ((m+3:ℕ)/2+χ) lam (profiles i) := by
    intro i
    fin_cases i
    · exact hp
    · exact hq
  obtain ⟨c,hcN,hclo,hchi,hcq,htail,hheight,hpot,hentry⟩ :=
    regularized_profiles_entry (by omega : 0 < m+3) cubes laws profiles P.N (10*P.q)
      hreg hχ hβ hlam hsmall P.N_pos hlarge (by have := P.q_pos; omega) (by omega)
  have hc4 : 4*c < P.N := by exact_mod_cast (show 4*(c:ℝ) < P.N by linarith)
  refine ⟨c,by omega,by have := P.q_pos; omega,hclo,?_,?_,?_⟩
  · intro n hcn hn
    simpa only [profiles,Matrix.cons_val_zero,← hprofileP] using htail 0 n hcn hn
  · intro n hcn hn
    have hh := htail 1 n hcn (by omega : n ≤ P.N)
    rw [hprofileQ,← hN]
    simpa only [profiles,Matrix.cons_val_one,Matrix.cons_val_zero] using hh
  · change -profileExcess (d := m+3) P.profile P.N c-
      profileExcess (d := m+3) Q.profile P.N c+
      min (PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) 0 c)
        (PlanarFalconer.height (profileExcess (d := m+3) Q.profile P.N) 0 c)+
      ((2*profileExcess (d := m+3) P.profile P.N c-
        PlanarFalconer.potential (profileExcess (d := m+3) P.profile P.N) c P.N (10*P.q))+
        (2*profileExcess (d := m+3) Q.profile P.N c-
        PlanarFalconer.potential (profileExcess (d := m+3) Q.profile P.N) c P.N (10*P.q)))/2 ≤ _ at hentry
    unfold outerEntryExponent
    rw [hprofileP,hprofileQ,htP,htQ,← hN,← hqP]
    convert hentry using 1 <;> (first | rfl | ring)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
theorem exists_uniform_outer_angular_decay
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ κ η T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hgap : σ < κ/1000)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hloss : 4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1)
    (hT : (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T)
    {χ β : ℝ} (hχ : 0 < χ) (hβ : 0 < β)
    (hκsmall : κ ≤ 1/1000) (hTβ : β/2 ≤ T)
    (hentrySmall : β+((m+3:ℕ)+4)*lam < χ/4)
    (hdecay : ((m+3:ℕ)+4)*lam+outerRootLoss m lam σ κ η+outerGraphLoss m lam σ ≤ β/8)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ) :
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧ 0 < N₀ ∧
      ∀ P Q : PolicyJetData m, P.N = Q.N → P.lam = lam → Q.lam = lam →
      P.s = (m+3:ℕ)/2+χ → Q.s = (m+3:ℕ)/2+χ →
      P.σ = σ → Q.σ = σ → P.J = sourceSmoothingLevels σ κ → Q.J = sourceSmoothingLevels σ κ →
      P.q = sourcePolicyBlock P.N κ → Q.q = sourcePolicyBlock Q.N κ →
      P.Z = Z → Q.Z = Z → P.a = 0 → Q.a = 0 → P.t = P.N → Q.t = Q.N →
      N₀ ≤ P.N → P.i = 0 → Q.i = 0 →
      P.policy = profileExcess (d := m+3) P.profile P.N →
      Q.policy = profileExcess (d := m+3) Q.profile Q.N →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ Q.masks b,
        dist w c ≤ descriptorMaskRadius Q.N Q.σ b/2) →
      (∀ b, ∀ w ∈ P.masks b, ∀ z ∈ P.masks b, w ≠ z →
        descriptorMaskRadius P.N P.σ b/2 ≤ dist w z) →
      (∀ b, ∀ w ∈ Q.masks b, ∀ z ∈ Q.masks b, w ≠ z →
        descriptorMaskRadius Q.N Q.σ b/2 ≤ dist w z) →
      ∃ c : ℕ, 4*c ≤ P.N ∧ c+100*P.q < P.N ∧
        β*P.N/(2*(m+3:ℕ)) ≤ (c:ℝ) ∧
      ∀ (f : DescriptorJetSymbol (m+1) K L (P.outerList c) 1)
        (g : DescriptorJetSymbol (m+1) K L (Q.outerList c) 1),
      independentAngularEnergy P.a P.t Ψ
        (fun z => endpointTransform (P.ρ.restrict (P.Q.descendant P.X).carrier)
          (profileModelMass P.profile P.N P.a)
          (f.value P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks P.Z) z.1 z.2)
        (fun z => endpointTransform (Q.ρ.restrict (Q.Q.descendant Q.X).carrier)
          (profileModelMass Q.profile Q.N Q.a)
          (g.value Q.Q Q.ρ (fun u => Q.profile (u/Q.N)) Q.N Q.σ Q.J Q.i Q.masks Q.Z) z.1 z.2) ≤
      ((2:ℝ)^P.N)^(-β/4) := by
  obtain ⟨K,L,Z,Nb,hK,hZ,hNb,hbound⟩ := exists_uniform_outer_angular_bound
    hgnomonic hquadratic m hlam hσ hκ hκ1 hgap hη hη1 hloss hT
    φ Ψ hφ hΨ hsmooth hpos hzero hone hV hΨV hsupp minJet (by positivity : 0 < β/8)
  obtain ⟨Nmass,hNmass⟩ := exists_nat_gt (8*((m+3:ℕ):ℝ)/β)
  obtain ⟨Nq,hNq⟩ := exists_nat_gt (1/κ)
  obtain ⟨Nc,hNc⟩ := Regularization.fixed_constant_absorbed (by positivity : 0 < β/4) 2
  refine ⟨K,L,Z,max (max Nb Nmass) (max Nq Nc),hK,hZ,by omega,?_⟩
  intro P Q hN hLamP hLamQ hsP hsQ hσP hσQ hJP hJQ hqP hqQ hZP hZQ
    haP haQ htP htQ hlarge hiP hiQ hprofileP hprofileQ hcoverP hcoverQ hsepP hsepQ
  have hNbP : Nb ≤ P.N := by omega
  have hNmP : Nmass ≤ P.N := by omega
  have hNqP : Nq ≤ P.N := by omega
  have hNcP : Nc ≤ P.N := by omega
  have hNP : (0:ℝ) < P.N := Nat.cast_pos.mpr P.N_pos
  have hmass : 8*((m+3:ℕ):ℝ) < β*P.N := by
    simpa only [mul_comm] using (div_lt_iff₀ hβ).mp (hNmass.trans_le (Nat.cast_le.mpr hNmP))
  have hmass' : 2*((m+3:ℕ):ℝ)/P.N ≤ β/4 :=
    (div_le_iff₀ hNP).mpr (by linarith)
  have hkn : 1 < κ*(P.N:ℝ) := by
    have hh := (div_lt_iff₀ hκ).mp (hNq.trans_le (Nat.cast_le.mpr hNqP))
    linarith
  have hqr : (P.q:ℝ) ≤ 2*κ*P.N := by
    rw [hqP]
    have hh : (sourcePolicyBlock P.N κ:ℝ) < κ*P.N+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hsmallq : 400*P.q ≤ P.N := by
    have hh : 400*(P.q:ℝ) ≤ P.N := by
      have hk := mul_le_mul_of_nonneg_right hκsmall hNP.le
      linarith
    exact_mod_cast hh
  obtain ⟨c,hc,hwide,hclo,htailP,htailQ,hentry⟩ := exists_policy_profile_entry P Q
    hχ hβ hlam hentrySmall hN hLamP hLamQ hsP hsQ htP htQ hprofileP hprofileQ hqP
    (by linarith : 2*((m+3:ℕ):ℝ) ≤ β*P.N) hsmallq
  refine ⟨c,hc,hwide,hclo,?_⟩
  intro f g
  have hb := hbound P Q hN hLamP hLamQ hσP hσQ hJP hJQ hqP hqQ hZP hZQ
    haP haQ htP htQ hNbP hiP hiQ hprofileP hprofileQ hcoverP hcoverQ
    c hc hwide (fun b _ => hsepP b) (fun b _ => hsepQ b) f g
  have hexp : outerEntryExponent P Q c κ+outerRootLoss m lam σ κ η+
      outerGraphLoss m lam σ+β/8 ≤ -β/2 := by linarith
  have hR : 1 ≤ (2:ℝ)^P.N := one_le_pow₀ (by norm_num)
  calc
    _ ≤ ((2:ℝ)^P.N)^(outerEntryExponent P Q c κ+outerRootLoss m lam σ κ η+
        outerGraphLoss m lam σ+β/8)+((2:ℝ)^P.N)^(-T) := hb
    _ ≤ ((2:ℝ)^P.N)^(-β/2)+((2:ℝ)^P.N)^(-β/2) :=
      add_le_add (Real.rpow_le_rpow_of_exponent_le hR hexp)
        (Real.rpow_le_rpow_of_exponent_le hR (by linarith))
    _ = 2*((2:ℝ)^P.N)^(-β/2) := by ring
    _ ≤ ((2:ℝ)^P.N)^(β/4)*((2:ℝ)^P.N)^(-β/2) :=
      mul_le_mul_of_nonneg_right (hNc P.N hNcP) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorInverseSymbols
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) KL L F D}
  {g : DescriptorJetSymbol (m+1) KR L G D} {j R : ℕ} {A B : ℝ}
theorem two_profile_expansion (T : DescriptorInverseSymbols f g j R A B)
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3)))
    (profile₁ profile₂ : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (Af Ag : ℝ) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (x y : Space (m+3)) (e : Sphere (m+3)) :
    localInverseAmplitude m
      (fun z => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af x z *
        g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag y z) j e =
      ∑ a : DescriptorInverseIndex f g j,
        ((descriptorInverseWeight f g j N σ a*(U*A)*(V*B)*Af⁻¹*Ag⁻¹ : ℝ) : ℂ)*
          ((T.left a).value Q₁ ρ₁ profile₁ N σ J i S₁ U x e *
            (T.right a).value Q₂ ρ₂ profile₂ N σ J i S₂ V y e) := by
  let k := descriptorInverseSeed f g
  let r := descriptorInverseRadius f g N σ
  let F₁ := f.seedMask Q₁ ρ₁ profile₁ N σ J i S₁
  let F₂ := g.seedMask Q₂ ρ₂ profile₂ N σ J i S₂
  let H := fun z => (∏ l, (f.seedJet l).scaledValue (f.seedRadius N σ l) (F₁ l x) z)*
    (∏ l, (g.seedJet l).scaledValue (g.seedRadius N σ l) (F₂ l y) z)
  have hH : ContDiff ℝ ∞ H :=
    (contDiff_prod (fun l _ => MaskJetIndex.scaledValue_contDiff _ _ _
      (f.seedMask_smooth Q₁ ρ₁ profile₁ N σ J i S₁ l x))).mul
    (contDiff_prod (fun l _ => MaskJetIndex.scaledValue_contDiff _ _ _
      (g.seedMask_smooth Q₂ ρ₂ profile₂ N σ J i S₂ l y)))
  have heq : (fun z => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af x z *
      g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag y z) =
      fun z => ((f.spatial x*(Af⁻¹ : ℝ))*(g.spatial y*(Ag⁻¹ : ℝ)))*H z := by
    funext z
    rw [f.ambient_eq_seedProduct,g.ambient_eq_seedProduct]
    dsimp only [H,F₁,F₂]
    ring
  rw [heq,localInverseAmplitude_const_mul m j _ H hH]
  have hinv := seededJetSeparation_exact m j k r
    (fun l => (descriptorInverseRadius_pos f g hD N σ l).ne') F₁ F₂
    (f.seedMask_smooth Q₁ ρ₁ profile₁ N σ J i S₁)
    (g.seedMask_smooth Q₂ ρ₂ profile₂ N σ J i S₂) x y e
  change localInverseAmplitude m H j e = _ at hinv
  rw [hinv]
  change (f.spatial x*(Af⁻¹ : ℝ))*(g.spatial y*(Ag⁻¹ : ℝ))*
    (∑ a : DescriptorInverseIndex f g j,
      (descriptorInverseWeight f g j N σ a : ℂ)*
        (descriptorInverseSeparation f g j Q₁ ρ₁ profile₁ N σ J i S₁).left a x e *
        (descriptorInverseSeparation f g j Q₂ ρ₂ profile₂ N σ J i S₂).right a y e) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hl := T.left_restore Q₁ ρ₁ profile₁ N σ J i S₁ hU hA a x e
  have hr := T.right_restore Q₂ ρ₂ profile₂ N σ J i S₂ hV hB a y e
  simp only [Complex.ofReal_mul]
  calc
    _ = ((Af⁻¹ : ℝ) : ℂ)*((Ag⁻¹ : ℝ) : ℂ)*
        (descriptorInverseWeight f g j N σ a : ℂ)*
        (f.spatial x*(descriptorInverseSeparation f g j Q₁ ρ₁ profile₁ N σ J i S₁).left a x e)*
        (g.spatial y*(descriptorInverseSeparation f g j Q₂ ρ₂ profile₂ N σ J i S₂).right a y e) := by ring
    _ = _ := by rw [← hl,← hr]; simp only [Complex.ofReal_mul]; ring
end DescriptorInverseSymbols
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
private theorem bounded_sphere_phase_integrable_m1824 {d : ℕ}
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) (z : Space d × Space d) :
    Integrable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) (sphereMeasure d) := by
  have hm : Measurable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) := by
    apply Measurable.mul
    · fun_prop
    · exact (hb.comp (measurable_const.prodMk measurable_id)).mul
        (hc.comp (measurable_const.prodMk measurable_id))
  apply Integrable.of_bound hm.aestronglyMeasurable (B*C)
  filter_upwards with w
  have he : ‖Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [norm_mul,he,one_mul,norm_mul]
  exact mul_le_mul (hbB z.1 w) (hcC z.2 w) (norm_nonneg _) hB
namespace DescriptorInverseSymbols
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) KL L F D}
  {g : DescriptorJetSymbol (m+1) KR L G D} {j R : ℕ} {A B : ℝ}
theorem two_profile_integration (T : DescriptorInverseSymbols f g j R A B)
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3)))
    (profile₁ profile₂ : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W)
    (M P r : ℝ) :
    (M⁻¹*P⁻¹) • ∫ z : Space (m+3) × Space (m+3),
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        ∫ w : Sphere (m+3),
          Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            localInverseAmplitude m
              (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
                g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) j w
          ∂sphereMeasure (m+3) ∂μ.prod ν =
      ∑ a : DescriptorInverseIndex f g j, (T.coefficient N σ Af Ag U V a : ℂ) *
        spatialSharedAmplitude (spatialFourierCoeff δ W hδ hW j)
          (spatialEndpointFamily μ M s ((T.left a).value Q₁ ρ₁ profile₁ N σ J i S₁ U))
          (spatialEndpointFamily ν P s
            (fun x w => star ((T.right a).value Q₂ ρ₂ profile₂ N σ J i S₂ V x w))) r := by
  let b := fun a : DescriptorInverseIndex f g j => (T.left a).value Q₁ ρ₁ profile₁ N σ J i S₁ U
  let c := fun a : DescriptorInverseIndex f g j => (T.right a).value Q₂ ρ₂ profile₂ N σ J i S₂ V
  let α := fun a : DescriptorInverseIndex f g j => (T.coefficient N σ Af Ag U V a : ℂ)
  let Z := fun (a : DescriptorInverseIndex f g j) (z : Space (m+3) × Space (m+3)) =>
    (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w) ∂sphereMeasure (m+3)
  let C₁ := (descriptorJetBound (m+3) (KL+2*j))^(KL+2*j)*U⁻¹
  let C₂ := (descriptorJetBound (m+3) (KR+2*j))^(KR+2*j)*V⁻¹
  have hC₁ : 0 ≤ C₁ := mul_nonneg
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _) (inv_nonneg.mpr hU.le)
  have hb (a : DescriptorInverseIndex f g j) : Measurable (Function.uncurry (b a)) :=
    (T.left a).value_measurable Q₁ ρ₁ profile₁ N σ J i S₁ U
  have hc (a : DescriptorInverseIndex f g j) : Measurable (Function.uncurry (c a)) :=
    (T.right a).value_measurable Q₂ ρ₂ profile₂ N σ J i S₂ V
  have hbB (a : DescriptorInverseIndex f g j) (x) (w) : ‖b a x w‖ ≤ C₁ :=
    (T.left a).value_norm_le Q₁ ρ₁ profile₁ N σ J i S₁ hF hU x w
  have hcC (a : DescriptorInverseIndex f g j) (x) (w) : ‖c a x w‖ ≤ C₂ :=
    (T.right a).value_norm_le Q₂ ρ₂ profile₂ N σ J i S₂ hG hV x w
  have hi (a : DescriptorInverseIndex f g j) : Integrable (Z a) (μ.prod ν) := by
    simpa only [Z,star_star] using spatial_inverse_sphere_term_integrable δ hδ j s μ ν
      (hsep.mono fun _ hz => hz.1) (b a) (fun x w => star (c a x w))
      (hb a) (continuous_star.measurable.comp (hc a)) hC₁ (hbB a)
      (fun x w => (norm_star _).le.trans (hcC a x w)) r
  have hsphere (a : DescriptorInverseIndex f g j) (z : Space (m+3) × Space (m+3)) :
      Integrable (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w)) (sphereMeasure (m+3)) :=
    bounded_sphere_phase_integrable_m1824 (b a) (c a) (hb a) (hc a) hC₁ (hbB a) (hcC a) r z
  have he (z : Space (m+3) × Space (m+3)) :
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        (∫ w : Sphere (m+3),
          Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            localInverseAmplitude m
              (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
                g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) j w
          ∂sphereMeasure (m+3)) = ∑ a : DescriptorInverseIndex f g j, α a*Z a z := by
    have hf : (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          localInverseAmplitude m
            (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
              g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) j w) =
        fun w : Sphere (m+3) => ∑ a : DescriptorInverseIndex f g j, α a*
          (Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            (b a z.1 w*c a z.2 w)) := by
      funext w
      rw [T.two_profile_expansion hD hA hB Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ Af Ag hU hV]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change _*(α a*(b a z.1 w*c a z.2 w)) = _
      ring
    rw [hf,integral_finsetSum Finset.univ (fun a _ => (hsphere a z).const_mul (α a))]
    simp only [integral_const_mul,Finset.mul_sum,Z]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun a _ => (hi a).const_mul (α a)),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul]
  have hsep' := spatial_inverse_sphere_separation δ W hδ hW j hs μ ν hsep M P
    (b a) (fun x w => star (c a x w)) (hb a) (continuous_star.measurable.comp (hc a))
    hC₁ (hbB a) (fun x w => (norm_star _).le.trans (hcC a x w)) r
  simp only [star_star] at hsep'
  calc
    _ = α a*((M⁻¹*P⁻¹) • ∫ z, Z a z ∂μ.prod ν) := by
      simp only [Complex.real_smul]; ring
    _ = _ := by rw [hsep']; rfl
end DescriptorInverseSymbols
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
private theorem bounded_sphere_phase_integrable_m1825 {d : ℕ}
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) (z : Space d × Space d) :
    Integrable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) (sphereMeasure d) := by
  have hm : Measurable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) := by
    apply Measurable.mul
    · fun_prop
    · exact (hb.comp (measurable_const.prodMk measurable_id)).mul
        (hc.comp (measurable_const.prodMk measurable_id))
  apply Integrable.of_bound hm.aestronglyMeasurable (B*C)
  filter_upwards with w
  have he : ‖Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [norm_mul,he,one_mul,norm_mul]
  exact mul_le_mul (hbB z.1 w) (hcC z.2 w) (norm_nonneg _) hB
namespace DescriptorInverseSymbols
variable {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) K L F D}
  {g : DescriptorJetSymbol (m+1) K L G D} {j R : ℕ} {A B : ℝ}
theorem two_profile_original_term_integrable (T : DescriptorInverseSymbols f g j R A B)
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U : ℝ} (hU : 0 < U)
    (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) (r : ℝ) :
    Integrable (scaledInverseTerm m j s r
      (fun x y z => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af x z *
        g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag y z)) (μ.prod ν) := by
  let b := fun a : DescriptorInverseIndex f g j => (T.left a).value Q₁ ρ₁ profile₁ N σ J i S₁ U
  let c := fun a : DescriptorInverseIndex f g j => (T.right a).value Q₂ ρ₂ profile₂ N σ J i S₂ U
  let α := fun a : DescriptorInverseIndex f g j => (T.coefficient N σ Af Ag U U a : ℂ)
  let Z := fun (a : DescriptorInverseIndex f g j) (z : Space (m+3) × Space (m+3)) =>
    (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w) ∂sphereMeasure (m+3)
  let C₀ := (descriptorJetBound (m+3) (K+2*j))^(K+2*j)*U⁻¹
  have hC₀ : 0 ≤ C₀ := mul_nonneg
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _) (inv_nonneg.mpr hU.le)
  have hb (a : DescriptorInverseIndex f g j) : Measurable (Function.uncurry (b a)) :=
    (T.left a).value_measurable Q₁ ρ₁ profile₁ N σ J i S₁ U
  have hc (a : DescriptorInverseIndex f g j) : Measurable (Function.uncurry (c a)) :=
    (T.right a).value_measurable Q₂ ρ₂ profile₂ N σ J i S₂ U
  have hbB (a : DescriptorInverseIndex f g j) (x) (w) : ‖b a x w‖ ≤ C₀ :=
    (T.left a).value_norm_le Q₁ ρ₁ profile₁ N σ J i S₁ hF hU x w
  have hcC (a : DescriptorInverseIndex f g j) (x) (w) : ‖c a x w‖ ≤ C₀ :=
    (T.right a).value_norm_le Q₂ ρ₂ profile₂ N σ J i S₂ hG hU x w
  have hi (a : DescriptorInverseIndex f g j) : Integrable (Z a) (μ.prod ν) := by
    simpa only [Z,star_star] using spatial_inverse_sphere_term_integrable δ hδ j s μ ν
      hsep (b a) (fun x w => star (c a x w))
      (hb a) (continuous_star.measurable.comp (hc a)) hC₀ (hbB a)
      (fun x w => (norm_star _).le.trans (hcC a x w)) r
  have hsphere (a : DescriptorInverseIndex f g j) (z : Space (m+3) × Space (m+3)) :
      Integrable (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w)) (sphereMeasure (m+3)) :=
    bounded_sphere_phase_integrable_m1825 (b a) (c a) (hb a) (hc a) hC₀ (hbB a) (hcC a) r z
  have he : scaledInverseTerm m j s r
      (fun x y z => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af x z *
        g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag y z) =
      fun z => ∑ a : DescriptorInverseIndex f g j, α a*Z a z := by
    funext z
    unfold scaledInverseTerm
    have hf : (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          localInverseAmplitude m
            (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
              g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) j w) =
        fun w : Sphere (m+3) => ∑ a : DescriptorInverseIndex f g j, α a*
          (Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            (b a z.1 w*c a z.2 w)) := by
      funext w
      rw [T.two_profile_expansion hD hA hB Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ Af Ag hU hU]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change _*(α a*(b a z.1 w*c a z.2 w)) = _
      ring
    rw [hf,integral_finsetSum Finset.univ (fun a _ => (hsphere a z).const_mul (α a))]
    simp only [integral_const_mul,Finset.mul_sum,Z]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he]
  exact integrable_finsetSum _ (fun a _ => (hi a).const_mul (α a))
end DescriptorInverseSymbols
theorem two_profile_scaled_inverse_integrable {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D} (k R : ℕ)
    (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (hD : 0 < D) (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U : ℝ} (hU : 0 < U)
    (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) (r : ℝ) :
    Integrable (fun z : Space (m+3) × Space (m+3) =>
      scaledWeightedInverseSum m k s r (z.1-z.2)
        (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
          g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t)) (μ.prod ν) := by
  let V := fun x y z => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af x z *
    g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag y z
  have hi (j : Fin (k+1)) : Integrable (scaledInverseTerm m j.val s r V) (μ.prod ν) :=
    (T j).two_profile_original_term_integrable hD (hA j) (hB j) Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ hF hG
      Af Ag hU δ hδ s μ ν hsep r
  have hs : Integrable (fun z => ∑ j ∈ Finset.range (k+1),
      (((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^j)⁻¹ : ℝ) : ℂ)*
        scaledInverseTerm m j s r V z) (μ.prod ν) := by
    apply integrable_finsetSum
    intro j hj
    exact (hi ⟨j,Finset.mem_range.mp hj⟩).const_mul _
  apply hs.congr
  filter_upwards with z
  exact (scaledWeightedInverseSum_eq_terms m k s r V z).symm
theorem two_profile_scaled_inverse_integration {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D} (k R : ℕ)
    (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (hD : 0 < D) (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U : ℝ} (hU : 0 < U)
    (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) (M P r : ℝ) :
    (M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
      scaledWeightedInverseSum m k s r (z.1-z.2)
        (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
          g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) ∂μ.prod ν) =
      ∑ j : Fin (k+1), (((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^j.val)⁻¹ : ℝ) : ℂ)*
        (T j).twoProfilePairIntegral Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ Af Ag s μ ν M P r := by
  let V := fun x y z => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af x z *
    g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag y z
  have hi (j : Fin (k+1)) : Integrable (scaledInverseTerm m j.val s r V) (μ.prod ν) :=
    (T j).two_profile_original_term_integrable hD (hA j) (hB j) Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ hF hG
      Af Ag hU δ hδ s μ ν hsep r
  change (M⁻¹*P⁻¹) • (∫ z, scaledWeightedInverseSum m k s r (z.1-z.2) (V z.1 z.2) ∂μ.prod ν) = _
  simp_rw [scaledWeightedInverseSum_eq_terms,← Fin.sum_univ_eq_sum_range]
  rw [integral_finsetSum Finset.univ (fun j _ => (hi j).const_mul _),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,← mul_smul_comm]
  rfl
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem two_profile_inverse_family_shell_integrable {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D}
    (k R : ℕ) (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (hD : 0 < D)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U E : ℝ} (hU : 0 < U) (hE : 1 ≤ E) (hDE : D ≤ E)
    (hFE : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hGE : ∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (s : ℝ) (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hregime : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a)) :
    Integrable (fun r => ‖twoProfileInverseNormalizedSum k R A B T Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
      Af Ag U δ W hδ hW s μ ν M P a v r‖^2)
      (PlanarFalconer.sourceAngularShellMeasure v Ψ) := by
  unfold twoProfileInverseNormalizedSum
  let C₀ (z : DescriptorInverseFamilyIndex f g k) :=
    (descriptorJetBound (m+3) (K+2*z.1.val))^(K+2*z.1.val)*U⁻¹
  have hC₀ (z : DescriptorInverseFamilyIndex f g k) : 0 ≤ C₀ z :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _)
      (inv_nonneg.mpr hU.le)
  apply finite_spatial_shell_sum_integrable (ι := DescriptorInverseFamilyIndex f g k) Finset.univ a v Ψ δ W hδ hW (fun (z : DescriptorInverseFamilyIndex f g k) => z.1.val)
    (fun (z : DescriptorInverseFamilyIndex f g k) => spatialEndpointFamily μ M s (((T z.1).left z.2).value Q₁ ρ₁ profile₁ N σ J i S₁ U))
    (fun (z : DescriptorInverseFamilyIndex f g k) => spatialEndpointFamily ν P s
      (fun x w => star (((T z.1).right z.2).value Q₂ ρ₂ profile₂ N σ J i S₂ U x w)))
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_measurable μ M s _
      (((T z.1).left z.2).value_measurable Q₁ ρ₁ profile₁ N σ J i S₁ U))
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_measurable ν P s _
      (continuous_star.measurable.comp
        (((T z.1).right z.2).value_measurable Q₂ ρ₂ profile₂ N σ J i S₂ U)))
    (fun (z : DescriptorInverseFamilyIndex f g k) => C₀ z*μ.real univ/M) (fun (z : DescriptorInverseFamilyIndex f g k) => C₀ z*ν.real univ/P)
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hM.le)
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hP.le)
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_norm_le μ hM s _
      (((T z.1).left z.2).value_norm_le Q₁ ρ₁ profile₁ N σ J i S₁ hF hU))
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_norm_le ν hP s _
      (fun x w => (norm_star _).le.trans
        (((T z.1).right z.2).value_norm_le Q₂ ρ₂ profile₂ N σ J i S₂ hG hU x w)))
    (fun z r =>
      ((((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^z.1.val)⁻¹ /
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2))) : ℝ) : ℂ)*
        ((T z.1).coefficient N σ Af Ag U U z.2 : ℂ))
    (fun z => (|U*A z.1| *|U*B z.1| *|Af⁻¹| *|Ag⁻¹|)*4^(((m+2:ℕ):ℝ)/2))
  · intro z _
    fun_prop
  · intro z _
    positivity
  · filter_upwards [hregime] with r hr
    intro z _
    have hp : ((2:ℝ)^(v-a))^(((m+2:ℕ):ℝ)/2) =
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) :=
      (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) _ _).symm
    rw [← hp]
    exact (T z.1).normalized_coefficient_le (h := (((m+2:ℕ):ℝ)/2)) hD N σ Af Ag U hE hDE hFE hGE
      hr.1 (by positivity) (by positivity) hr.2.1 hr.2.2 z.2
theorem two_profile_inverse_family_shell_le {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D}
    (k R : ℕ) (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (hD : 0 < D)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U E : ℝ} (hU : 0 < U) (hE : 1 ≤ E) (hDE : D ≤ E)
    (hFE : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hGE : ∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (s : ℝ) (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hregime : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a))
    (energy : ℝ)
    (henergy : ∀ (u : DescriptorJetSymbol (m+1) (K+2*k) R F D)
      (w : DescriptorJetSymbol (m+1) (K+2*k) R G D),
      independentAngularEnergy a v Ψ
        (fun z => endpointTransform μ M (u.value Q₁ ρ₁ profile₁ N σ J i S₁ U) z.1 z.2)
        (fun z => endpointTransform ν P (w.value Q₂ ρ₂ profile₂ N σ J i S₂ U) z.1 z.2) ≤ energy) :
    (2:ℝ)^(((m+3:ℕ):ℝ)*(v-a)) *
      (∫ r, ‖twoProfileInverseNormalizedSum k R A B T Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
        Af Ag U δ W hδ hW s μ ν M P a v r‖^2
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      (Fintype.card (DescriptorInverseFamilyIndex f g k) : ℝ)*
        ∑ z : DescriptorInverseFamilyIndex f g k,
          ((|U*A z.1| *|U*B z.1| *|Af⁻¹| *|Ag⁻¹|)*4^(((m+2:ℕ):ℝ)/2))^2*
            ((spatialFourierCost (d := m+3) δ W hδ hW z.1.val)^2*
              energy) := by
  unfold twoProfileInverseNormalizedSum
  let C₀ (z : DescriptorInverseFamilyIndex f g k) :=
    (descriptorJetBound (m+3) (K+2*z.1.val))^(K+2*z.1.val)*U⁻¹
  have hC₀ (z : DescriptorInverseFamilyIndex f g k) : 0 ≤ C₀ z :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _)
      (inv_nonneg.mpr hU.le)
  apply finite_spatial_shell_le (ι := DescriptorInverseFamilyIndex f g k) Finset.univ a v Ψ δ W hδ hW (fun (z : DescriptorInverseFamilyIndex f g k) => z.1.val)
    (fun (z : DescriptorInverseFamilyIndex f g k) => spatialEndpointFamily μ M s (((T z.1).left z.2).value Q₁ ρ₁ profile₁ N σ J i S₁ U))
    (fun (z : DescriptorInverseFamilyIndex f g k) => spatialEndpointFamily ν P s
      (fun x w => star (((T z.1).right z.2).value Q₂ ρ₂ profile₂ N σ J i S₂ U x w)))
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_measurable μ M s _
      (((T z.1).left z.2).value_measurable Q₁ ρ₁ profile₁ N σ J i S₁ U))
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_measurable ν P s _
      (continuous_star.measurable.comp
        (((T z.1).right z.2).value_measurable Q₂ ρ₂ profile₂ N σ J i S₂ U)))
    (fun (z : DescriptorInverseFamilyIndex f g k) => C₀ z*μ.real univ/M) (fun (z : DescriptorInverseFamilyIndex f g k) => C₀ z*ν.real univ/P)
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hM.le)
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hP.le)
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_norm_le μ hM s _
      (((T z.1).left z.2).value_norm_le Q₁ ρ₁ profile₁ N σ J i S₁ hF hU))
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_norm_le ν hP s _
      (fun x w => (norm_star _).le.trans
        (((T z.1).right z.2).value_norm_le Q₂ ρ₂ profile₂ N σ J i S₂ hG hU x w)))
    (fun z r =>
      ((((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^z.1.val)⁻¹ /
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2))) : ℝ) : ℂ)*
        ((T z.1).coefficient N σ Af Ag U U z.2 : ℂ))
    (fun z => (|U*A z.1| *|U*B z.1| *|Af⁻¹| *|Ag⁻¹|)*4^(((m+2:ℕ):ℝ)/2))
    (fun _ => energy)
  · intro z _
    fun_prop
  · intro z _
    positivity
  · filter_upwards [hregime] with r hr
    intro z _
    have hp : ((2:ℝ)^(v-a))^(((m+2:ℕ):ℝ)/2) =
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) :=
      (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) _ _).symm
    rw [← hp]
    exact (T z.1).normalized_coefficient_le (h := (((m+2:ℕ):ℝ)/2)) hD N σ Af Ag U hE hDE hFE hGE
      hr.1 (by positivity) (by positivity) hr.2.1 hr.2.2 z.2
  · intro z _ ξ
    have hK : K+2*z.1.val ≤ K+2*k := by have := z.1.isLt; omega
    have hb := henergy
      ((((T z.1).left z.2).spatialFourier s ξ).relax hK le_rfl hD.le le_rfl)
      ((((T z.1).right z.2).conj.spatialFourier s ξ).relax hK le_rfl hD.le le_rfl)
    have hrel₁ : ∀ Q ρ p N σ J i S A, ((((T z.1).left z.2).spatialFourier s ξ).relax hK le_rfl hD.le le_rfl).value Q ρ p N σ J i S A = (((T z.1).left z.2).spatialFourier s ξ).value Q ρ p N σ J i S A := fun _ _ _ _ _ _ _ _ _ => rfl
    have hrel₂ : ∀ Q ρ p N σ J i S A, ((((T z.1).right z.2).conj.spatialFourier s ξ).relax hK le_rfl hD.le le_rfl).value Q ρ p N σ J i S A = (((T z.1).right z.2).conj.spatialFourier s ξ).value Q ρ p N σ J i S A := fun _ _ _ _ _ _ _ _ _ => rfl
    simp only [hrel₁, hrel₂] at hb
    have hf : (((T z.1).left z.2).spatialFourier s ξ).value Q₁ ρ₁ profile₁ N σ J i S₁ U =
        fun x w => spatialFourierPhase s ξ x*((T z.1).left z.2).value Q₁ ρ₁ profile₁ N σ J i S₁ U x w := by
      funext x w
      exact DescriptorJetSymbol.spatialFourier_value _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hg : (((T z.1).right z.2).conj.spatialFourier s ξ).value Q₂ ρ₂ profile₂ N σ J i S₂ U =
        fun x w => spatialFourierPhase s ξ x*star (((T z.1).right z.2).value Q₂ ρ₂ profile₂ N σ J i S₂ U x w) := by
      funext x w
      rw [DescriptorJetSymbol.spatialFourier_value,DescriptorJetSymbol.conj_value]
    rw [hf,hg] at hb
    exact hb
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem two_profile_inverse_normalized_sum_eq {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D} (k R : ℕ)
    (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (hD : 0 < D) (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U : ℝ} (hU : 0 < U)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W)
    (M P a v r : ℝ) :
    ((M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
      scaledWeightedInverseSum m k s r (z.1-z.2)
        (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
          g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) ∂μ.prod ν)) /
      (((2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) : ℝ) : ℂ) =
      twoProfileInverseNormalizedSum k R A B T Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
        Af Ag U δ W hδ hW s μ ν M P a v r := by
  rw [two_profile_scaled_inverse_integration k R A B T hD hA hB Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ hF hG
    Af Ag hU δ hδ s μ ν (hsep.mono fun _ hz => hz.1) M P r,Finset.sum_div]
  unfold twoProfileInverseNormalizedSum
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [DescriptorInverseSymbols.twoProfilePairIntegral,
    (T j).two_profile_integration hD (hA j) (hB j) Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ hF hG Af Ag hU hU
      δ W hδ hW hs μ ν hsep M P r,
    Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Complex.ofReal_div,Complex.ofReal_mul]
  ring
theorem scalar_shell_of_two_profile_inverse {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D}
    (k R : ℕ) (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (hD : 0 < D) (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U E : ℝ} (hU : 0 < U) (hE : 1 ≤ E) (hDE : D ≤ E)
    (hFE : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hGE : ∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    {s : ℝ} (hs : 0 < s) (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W)
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hzero : ∀ x ≤ 0, Ψ x = 0) (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hregime : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a))
    (energy : ℝ)
    (henergy : ∀ (u : DescriptorJetSymbol (m+1) (K+2*k) R F D)
      (w : DescriptorJetSymbol (m+1) (K+2*k) R G D),
      independentAngularEnergy a v Ψ
        (fun z => endpointTransform μ M (u.value Q₁ ρ₁ profile₁ N σ J i S₁ U) z.1 z.2)
        (fun z => endpointTransform ν P (w.value Q₂ ρ₂ profile₂ N σ J i S₂ U) z.1 z.2) ≤ energy)
    (H : ℝ → ℂ) (hH : Measurable H) {ε : ℝ}
    (herr : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ‖H r-(M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
        scaledWeightedInverseSum m k s r (z.1-z.2)
          (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
            g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) ∂μ.prod ν)‖ ≤ ε) :
    IntegrableOn (fun r => ‖H r‖^2) (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))) ∧
      (2:ℝ)^(-a)*(∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖H r‖^2) ≤
        2*(descriptorInverseShellCost f g k A B Af Ag U δ W hδ hW *
          energy) +
        2*(2:ℝ)^(v-a)*ε^2*(PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ := by
  have hi := two_profile_inverse_family_shell_integrable k R A B T hD Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
    hF hG Af Ag hU hE hDE hFE hGE δ W hδ hW s μ ν hM hP a v Ψ hregime
  have hb := two_profile_inverse_family_shell_le k R A B T hD Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
    hF hG Af Ag hU hE hDE hFE hGE δ W hδ hW s μ ν hM hP a v Ψ hregime energy henergy
  have hb' : (2:ℝ)^(((m+3:ℕ):ℝ)*(v-a)) *
      (∫ r, ‖twoProfileInverseNormalizedSum k R A B T Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
        Af Ag U δ W hδ hW s μ ν M P a v r‖^2
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      descriptorInverseShellCost f g k A B Af Ag U δ W hδ hW *
        energy := by
    apply hb.trans_eq
    unfold descriptorInverseShellCost
    rw [mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    ring
  apply scalar_shell_of_stationary_approximation (m+3) a v Ψ hΨ hpos hzero hone H
    (twoProfileInverseNormalizedSum k R A B T Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
      Af Ag U δ W hδ hW s μ ν M P a v) hH hi _ hb'
  filter_upwards [herr] with r hr
  rw [← two_profile_inverse_normalized_sum_eq k R A B T hD hA hB Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
    hF hG Af Ag hU δ W hδ hW hs μ ν hsep M P a v r]
  have he : (v-a)*(((m+3:ℕ):ℝ)-1)/2 = (v-a)*(((m+2:ℕ):ℝ)/2) := by
    push_cast
    ring
  rw [he,mul_div_cancel₀ _ (by exact_mod_cast
    (ne_of_gt (show 0 < (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) by positivity)))]
  exact hr
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
 theorem endpointDistanceWeight_measurable {d : ℕ} (s : ℝ)
    (B C : Space d → Space d → ℝ)
    (hB : Measurable (Function.uncurry B)) (hC : Measurable (Function.uncurry C)) :
    Measurable (endpointDistanceWeight s B C) := by
  have hn : Measurable (fun z : Space d × Space d => NormedSpace.normalize (z.1-z.2)) := by
    unfold NormedSpace.normalize
    fun_prop
  exact (((measurable_fst.dist measurable_snd).div_const s).pow_const _).mul
    (hB.comp (measurable_fst.prodMk hn)) |>.mul (hC.comp (measurable_snd.prodMk hn))
 theorem endpointDistanceWeight_nonneg {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (B C : Space d → Space d → ℝ)
    (hB : ∀ x w, 0 ≤ B x w) (hC : ∀ x w, 0 ≤ C x w) (z : Space d × Space d) :
    0 ≤ endpointDistanceWeight s B C z :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg dist_nonneg hs) _) (hB _ _)) (hC _ _)
 theorem endpointDistanceWeight_bound {d : ℕ} (hd : 1 ≤ d) {s δ : ℝ} (hδ : 0 < δ)
    (B C : Space d → Space d → ℝ)
    (hB : ∀ x w, B x w ∈ Icc (0:ℝ) 1) (hC : ∀ x w, C x w ∈ Icc (0:ℝ) 1)
    (z : Space d × Space d) (hz : δ ≤ dist z.1 z.2/s) :
    endpointDistanceWeight s B C z ≤ δ^(-(((d:ℝ)-1)/2)) := by
  have hr : 0 ≤ (dist z.1 z.2/s)^(-(((d:ℝ)-1)/2)) := Real.rpow_nonneg (hδ.trans_le hz).le _
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply (mul_le_of_le_one_right (mul_nonneg hr (hB _ _).1) (hC _ _).2).trans
  exact (mul_le_of_le_one_right hr (hB _ _).2).trans
    (Real.rpow_le_rpow_of_nonpos hδ hz (by linarith))
 theorem endpointWeightedDistance_finite {d : ℕ} (hd : 1 ≤ d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P s δ : ℝ} (hM : 0 < M) (hP : 0 < P) (hδ : 0 < δ)
    (B C : Space d → Space d → ℝ)
    (hB : ∀ x w, B x w ∈ Icc (0:ℝ) 1) (hC : ∀ x w, C x w ∈ Icc (0:ℝ) 1)
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) :
    IsFiniteMeasure (endpointWeightedDistance μ ν M P s B C) := by
  have hbound : ∀ᵐ z ∂μ.prod ν,
      ENNReal.ofReal ((M⁻¹*P⁻¹)*endpointDistanceWeight s B C z) ≤
        ENNReal.ofReal ((M⁻¹*P⁻¹)*δ^(-(((d:ℝ)-1)/2))) := by
    filter_upwards [hsep] with z hz
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (endpointDistanceWeight_bound hd hδ B C hB hC z hz) (by positivity))
  let := finite_withDensity_of_bounded (μ.prod ν) _ ENNReal.ofReal_lt_top hbound
  unfold endpointWeightedDistance
  infer_instance
 theorem endpointWeightedDistance_fourier (n : ℕ)
    (μ ν : Measure (Space (n+3))) {M P : ℝ} (hM : 0 < M) (hP : 0 < P)
    {s : ℝ} (hs : 0 < s) (B C : Space (n+3) → Space (n+3) → ℝ)
    (hB : Measurable (Function.uncurry B)) (hC : Measurable (Function.uncurry C))
    (hB0 : ∀ x w, 0 ≤ B x w) (hC0 : ∀ x w, 0 ≤ C x w) (r : ℝ) :
    charFun (endpointWeightedDistance μ ν M P s B C) r =
      (M⁻¹*P⁻¹) • ∫ z, scaledDistanceKernel n s r
        (fun x y w => (B x w : ℂ)*(C y w : ℂ)) z ∂μ.prod ν := by
  rw [charFun_apply_real,endpointWeightedDistance,integral_map (by fun_prop) (by fun_prop)]
  have hw : Measurable (fun z => ENNReal.ofReal
      ((M⁻¹*P⁻¹)*endpointDistanceWeight s B C z)) :=
    ((endpointDistanceWeight_measurable s B C hB hC).const_mul _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hw
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity)
    (endpointDistanceWeight_nonneg hs.le B C hB0 hC0 z))]
  have he : -((((n+3:ℕ):ℝ)-1)/2) = -(((n+2:ℕ):ℝ)/2) := by push_cast; ring
  simp only [endpointDistanceWeight,scaledDistanceKernel,he,Complex.real_smul,Complex.ofReal_mul]
  push_cast
  ring_nf
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
 theorem exists_two_profile_masked_shell_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (n : ℕ) {κ T : ℝ} (hκ : 0 < κ) :
    ∃ k : ℕ, ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ L : ℕ,
      ∃ A B : Fin (k+1) → ℝ, (∀ j, 1 ≤ A j) ∧ (∀ j, 1 ≤ B j) ∧
      ∀ R E δ W C₀ : ℝ, 1 ≤ R → 1 ≤ E → E ≤ R^2 → ∀ (hδ : 0 < δ) (hW : 0 < W), 1 ≤ C₀ →
      ∀ (Q₁ Q₂ : DyadicCube (n+3)) (ρ₁ ρ₂ : Measure (Space (n+3)))
        (profile₁ profile₂ : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
        (F G : Finset PolicyDescriptor) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (n+3))),
      (∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E) →
      (∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E) →
      ∀ (μ ν : Measure (Space (n+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
        (M P s : ℝ), 0 < M → 0 < P → 0 < s →
      (∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W) →
      (∀ᵐ z : Space (n+3) × Space (n+3) ∂μ.prod ν,
        ‖NormedSpace.normalize (z.1-z.2)-(gnomonicChart (0 : Space (n+2)) : Space (n+3))‖ ≤ 1/8) →
      (∀ x y l, l ≤ 2*(k+1)+(n+2)+1 → ∀ w : Sphere (n+3),
        ‖iteratedFDeriv ℝ l (fun t =>
          (descriptorAmbientProduct Q₁ ρ₁ profile₁ N σ J i F S₁ x t : ℂ)*
          (descriptorAmbientProduct Q₂ ρ₂ profile₂ N σ J i G S₂ y t : ℂ)) w‖ ≤ C₀*E^l) →
      ∀ U : ℝ, 0 < U → ∀ (a v : ℝ) (Ψ : ℝ → ℝ),
      Measurable Ψ → (∀ x, 0 ≤ Ψ x) → (∀ x ≤ 0, Ψ x = 0) →
      (∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) →
      ∀ [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)],
      (∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
        0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a)) →
      (∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
        ∀ᵐ z ∂μ.prod ν, 1 ≤ r*dist z.1 z.2 ∧ E^2/(r*dist z.1 z.2) ≤ R^(-κ)) →
      ∀ energy : ℝ,
      (∀ (u : DescriptorJetSymbol (n+1) (2*k) L F 1)
        (w : DescriptorJetSymbol (n+1) (2*k) L G 1),
        independentAngularEnergy a v Ψ
          (fun z => endpointTransform μ M (u.value Q₁ ρ₁ profile₁ N σ J i S₁ U) z.1 z.2)
          (fun z => endpointTransform ν P (w.value Q₂ ρ₂ profile₂ N σ J i S₂ U) z.1 z.2) ≤ energy) →
      let f := descriptorRootSymbol (n+1) F (L+2*k)
      let g := descriptorRootSymbol (n+1) G (L+2*k)
      let left := descriptorAmbientProduct Q₁ ρ₁ profile₁ N σ J i F S₁
      let right := descriptorAmbientProduct Q₂ ρ₂ profile₂ N σ J i G S₂
      (2:ℝ)^(-a) * (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)),
        ‖charFun (endpointWeightedDistance μ ν M P s left right) r‖^2) ≤
        2*(descriptorInverseShellCost f g k A B 1 1 U δ W hδ hW*energy)+
        2*(2:ℝ)^(v-a)*
          (|M⁻¹*P⁻¹| *((δ^(-(((n+2:ℕ):ℝ)/2))*A₀*C₀*R^(-T))*(μ.prod ν).real univ))^2*
          (PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ := by
  obtain ⟨k,A₀,hA₀,hrem⟩ := exists_integrated_scaled_inverse_order hgnomonic hquadratic n (T := T) hκ
  refine ⟨k,A₀,hA₀,?_⟩
  intro L
  choose A B hA hB hfamily using fun j : Fin (k+1) => exists_descriptorInverseSymbols n j.val L
  refine ⟨A,B,hA,hB,?_⟩
  intro R E δ W C₀ hR hE hER hδ hW hC₀ Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i F G S₁ S₂
    hsepF hsepG hFE hGE μ ν _ _ M P s hM hP hs hsep hnear hderiv U hU a v Ψ hΨ hpos hzero hone _
    hregime hfreq energy henergy
  let f := descriptorRootSymbol (n+1) F (L+2*k)
  let g := descriptorRootSymbol (n+1) G (L+2*k)
  let family (j : Fin (k+1)) : DescriptorInverseSymbols f g j.val L (A j) (B j) :=
    Classical.choice (hfamily j 0 0 (L+2*k) F G 1 f g (by norm_num) (by have := j.isLt; omega))
  let left := descriptorAmbientProduct Q₁ ρ₁ profile₁ N σ J i F S₁
  let right := descriptorAmbientProduct Q₂ ρ₂ profile₂ N σ J i G S₂
  have hleft (x t : Space (n+3)) : f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ 1 x t = (left x t : ℂ) := by
    simp only [f,descriptorRootSymbol,DescriptorJetSymbol.base_ambient,inv_one,
      Complex.ofReal_one,mul_one,left]
  have hright (x t : Space (n+3)) : g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ 1 x t = (right x t : ℂ) := by
    simp only [g,descriptorRootSymbol,DescriptorJetSymbol.base_ambient,inv_one,
      Complex.ofReal_one,mul_one,right]
  have hInt (r : ℝ) := two_profile_scaled_inverse_integrable k L A B family (by norm_num)
    (fun j => zero_lt_one.trans_le (hA j)) (fun j => zero_lt_one.trans_le (hB j))
    Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ hsepF hsepG 1 1 hU δ hδ s μ ν
    (hsep.mono fun _ hz => hz.1) r
  have hleftB (x t) : left x t ∈ Icc (0:ℝ) 1 :=
    descriptorAmbientProduct_global_bounds Q₁ ρ₁ profile₁ N σ J i F S₁ x t
  have hrightB (x t) : right x t ∈ Icc (0:ℝ) 1 :=
    descriptorAmbientProduct_global_bounds Q₂ ρ₂ profile₂ N σ J i G S₂ x t
  have hmleft : Measurable (Function.uncurry left) := descriptorAmbientProduct_measurable _ _ _ _ _ _ _ _ _
  have hmright : Measurable (Function.uncurry right) := descriptorAmbientProduct_measurable _ _ _ _ _ _ _ _ _
  let := endpointWeightedDistance_finite (by omega : 1 ≤ n+3) μ ν hM hP hδ left right hleftB hrightB
    (hsep.mono fun _ hz => hz.1)
  have hscalar := scalar_shell_of_two_profile_inverse k L A B family (by norm_num)
    (fun j => zero_lt_one.trans_le (hA j)) (fun j => zero_lt_one.trans_le (hB j))
    Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ hsepF hsepG 1 1 hU hE hE hFE hGE δ W hδ hW
    hs μ ν hsep hM hP a v Ψ hΨ hpos hzero hone hregime energy
    (by
      intro u w
      exact henergy (u.relax (by omega) le_rfl (by norm_num) le_rfl)
        (w.relax (by omega) le_rfl (by norm_num) le_rfl))
    (charFun (endpointWeightedDistance μ ν M P s left right)) measurable_charFun
    (ε := |M⁻¹*P⁻¹| *((δ^(-(((n+2:ℕ):ℝ)/2))*A₀*C₀*R^(-T))*(μ.prod ν).real univ))
  have hb := hscalar (by
    filter_upwards [hfreq] with r hr
    rw [norm_sub_rev,endpointWeightedDistance_fourier n μ ν hM hP hs left right hmleft hmright
      (fun x w => (hleftB x w).1) (fun x w => (hrightB x w).1)]
    simp only [hleft,hright]
    apply hrem R E s r δ hR hE hER hs hδ μ ν (hsep.mono fun _ hz => hz.1) hnear hr
      (fun x y w => (left x w : ℂ)*(right y w : ℂ))
    · exact (hmleft.comp (measurable_fst.fst.prodMk measurable_snd)).complex_ofReal |>.mul
        (hmright.comp (measurable_fst.snd.prodMk measurable_snd)).complex_ofReal
    · intro x y
      exact (Complex.ofRealCLM.contDiff.comp (descriptorAmbientProduct_contDiff _ _ _ _ _ _ _ _ _ x)).mul
        (Complex.ofRealCLM.contDiff.comp (descriptorAmbientProduct_contDiff _ _ _ _ _ _ _ _ _ y))
    · exact zero_le_one.trans hC₀
    · intro x y w
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hleftB x w).1,
        abs_of_nonneg (hrightB y w).1]
      exact (mul_le_mul (hleftB x w).2 (hrightB y w).2 (hrightB y w).1 (by norm_num)).trans
        (by simpa only [one_mul] using hC₀)
    · exact hderiv
    · simpa only [hleft,hright] using hInt r)
  exact hb.2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem exists_two_profile_root_shell_cost (m k : ℕ) (A B : Fin (k+1) → ℝ)
    (U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F G : Finset PolicyDescriptor) (L : ℕ),
      descriptorInverseShellCost (descriptorRootSymbol (m+1) F L)
        (descriptorRootSymbol (m+1) G L) k A B 1 1 U δ W hδ hW ≤
        C*((1+(2+F.card+G.card)*(m+3):ℕ):ℝ)^(4*k) := by
  let c : Fin (k+1) → ℝ := fun j => MaskJetExpansion.inverseMultiplicity (m+2) j.val
  let b : Fin (k+1) → ℝ := fun j =>
    ((|U*A j| *|U*B j| *|(1:ℝ)⁻¹| *|(1:ℝ)⁻¹|)*4^(((m+2:ℕ):ℝ)/2))^2*
      (spatialFourierCost (d := m+3) δ W hδ hW j.val)^2
  let C₁ : ℝ := ∑ j, c j
  let C₂ : ℝ := ∑ j, b j
  have hc (j) : 0 ≤ c j := Nat.cast_nonneg _
  have hb (j) : 0 ≤ b j := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg (fun j _ => hc j)
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg (fun j _ => hb j)
  refine ⟨C₁^2*C₂,mul_nonneg (sq_nonneg _) hC₂,?_⟩
  intro F G L
  let f := descriptorRootSymbol (m+1) F L
  let g := descriptorRootSymbol (m+1) G L
  let I := DescriptorInverseFamilyIndex f g k
  let Q : ℝ := ((1+(2+F.card+G.card)*(m+3):ℕ):ℝ)
  have hQ : 1 ≤ Q := by dsimp [Q]; exact_mod_cast Nat.le_add_right 1 _
  have hcard : (Fintype.card I : ℝ) ≤ C₁*Q^(2*k) := by
    have he : (Fintype.card I : ℝ) = ∑ j : Fin (k+1), c j*Q^(2*j.val) := by
      simp only [I,DescriptorInverseFamilyIndex,Fintype.card_sigma,card_descriptorInverseIndex,
        Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,c,Q]
    rw [he]
    dsimp only [C₁]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hc j)
    exact pow_le_pow_right₀ hQ (by have := j.isLt; omega)
  have hsum : (∑ z : I, b z.1) ≤ (Fintype.card I:ℝ)*C₂ := by
    calc
      _ ≤ ∑ _z : I, C₂ := Finset.sum_le_sum (fun z _ =>
        Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ z.1))
      _ = _ := by simp
  have hcost : descriptorInverseShellCost f g k A B 1 1 U δ W hδ hW ≤
      (Fintype.card I:ℝ)^2*C₂ := by
    change (Fintype.card I:ℝ)*(∑ z : I, b z.1) ≤ _
    exact (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans_eq (by ring)
  apply hcost.trans
  calc
    _ ≤ (C₁*Q^(2*k))^2*C₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hC₂
    _ = (C₁^2*C₂)*Q^(4*k) := by
      rw [mul_pow,← pow_mul]
      have he : 2*k*2 = 4*k := by omega
      rw [he]
      ring
theorem eventual_two_profile_root_shell_cost (m k : ℕ) (A B : Fin (k+1) → ℝ)
    (U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (F G : Finset PolicyDescriptor) (L : ℕ),
      F.card ≤ (N+1)^4 → G.card ≤ (N+1)^4 →
      descriptorInverseShellCost (descriptorRootSymbol (m+1) F L)
        (descriptorRootSymbol (m+1) G L) k A B 1 1 U δ W hδ hW ≤ ((2:ℝ)^N)^ε := by
  obtain ⟨C,hC,hbound⟩ := exists_two_profile_root_shell_cost m k A B U δ W hδ hW
  let H : ℝ := 1+4*(m+3:ℕ)
  obtain ⟨N₁,hN₁⟩ := PlanarFalconer.fixed_polynomial_subpower (16*k) (half_pos hε)
  obtain ⟨N₂,hN₂⟩ := Regularization.fixed_constant_absorbed (half_pos hε) (C*H^(4*k))
  refine ⟨max N₁ N₂,?_⟩
  intro N hN F G L hF hG
  have hx : (1:ℝ) ≤ (N:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hX : (1:ℝ) ≤ ((N:ℝ)+1)^4 := one_le_pow₀ hx
  have hFc : (F.card:ℝ) ≤ ((N:ℝ)+1)^4 := by exact_mod_cast hF
  have hGc : (G.card:ℝ) ≤ ((N:ℝ)+1)^4 := by exact_mod_cast hG
  have hM : (0:ℝ) ≤ (m+3:ℕ) := Nat.cast_nonneg _
  have hQ : ((1+(2+F.card+G.card)*(m+3):ℕ):ℝ) ≤ H*((N:ℝ)+1)^4 := by
    dsimp [H]
    push_cast at hM ⊢
    calc
      _ ≤ 1+(2+((N:ℝ)+1)^4+((N:ℝ)+1)^4)*((m:ℝ)+3) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hM (sub_nonneg.mpr hX)]
  have hp : ((1+(2+F.card+G.card)*(m+3):ℕ):ℝ)^(4*k) ≤
      H^(4*k)*((N:ℝ)+1)^(16*k) := by
    calc
      _ ≤ (H*((N:ℝ)+1)^4)^(4*k) := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _
      _ = _ := by rw [mul_pow,← pow_mul]; congr 2; omega
  calc
    _ ≤ C*((1+(2+F.card+G.card)*(m+3):ℕ):ℝ)^(4*k) := hbound F G L
    _ ≤ (C*H^(4*k))*((N:ℝ)+1)^(16*k) := by
      convert mul_le_mul_of_nonneg_left hp hC using 1 <;> (first | rfl | ring)
    _ ≤ (C*H^(4*k))*(4*(N:ℝ)+1)^(16*k) := by
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) N]
    _ ≤ ((2:ℝ)^N)^(ε/2)*((2:ℝ)^N)^(ε/2) :=
      mul_le_mul (hN₂ N ((le_max_right _ _).trans hN))
        (hN₁ N ((le_max_left _ _).trans hN)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
theorem uniform_two_profile_derivatives (d K P : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (Q₁ Q₂ : DyadicCube d) (ρ₁ ρ₂ : Measure (Space d)) (f₁ f₂ : ℝ → ℝ)
        (J i L : ℕ) (F G : Finset PolicyDescriptor)
        (S₁ S₂ : PolicyDescriptor → Finset (Sphere d)),
      F.card ≤ (N+1)^P → G.card ≤ (N+1)^P →
      (∀ b ∈ F, PlanarFalconer.descriptorLength b ≤ L) →
      (∀ b ∈ G, PlanarFalconer.descriptorLength b ≤ L) →
      (∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ x y k, k ≤ K → ∀ w : Space d,
        ‖iteratedFDeriv ℝ k (fun t =>
          (descriptorAmbientProduct Q₁ ρ₁ f₁ N σ J i F S₁ x t : ℂ)*
          (descriptorAmbientProduct Q₂ ρ₂ f₂ N σ J i G S₂ y t : ℂ)) w‖ ≤
          (2:ℝ)^K*(descriptorDerivativeScale N σ L)^k := by
  obtain ⟨N₀,hN₀⟩ := uniform_descriptor_global_scale d K P hσ
  refine ⟨N₀,?_⟩
  intro N hN Q₁ Q₂ ρ₁ ρ₂ f₁ f₂ J i L F G S₁ S₂ hF hG hFL hGL hsepF hsepG x y k hk w
  exact equal_scale_product_derivatives
    (zero_le_one.trans (descriptorDerivativeScale_ge_one N hσ.le L)) _ _
    (Complex.ofRealCLM.contDiff.comp (descriptorAmbientProduct_contDiff Q₁ ρ₁ f₁ N σ J i F S₁ x))
    (Complex.ofRealCLM.contDiff.comp (descriptorAmbientProduct_contDiff Q₂ ρ₂ f₂ N σ J i G S₂ y))
    (fun l hl z => hN₀ N hN Q₁ ρ₁ f₁ J i L F S₁ hF hFL hsepF x z l hl)
    (fun l hl z => hN₀ N hN Q₂ ρ₂ f₂ J i L G S₂ hG hGL hsepG y z l hl)
    k hk w
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor sourcePolicyBlock sourceSmoothingLevels)
 theorem descriptorNets_cover (d N : ℕ) (σ : ℝ) (b : PolicyDescriptor) (w : Sphere d) :
    ∃ c ∈ descriptorNets d N σ b, dist w c ≤ descriptorMaskRadius N σ b/2 :=
  (Classical.choose_spec (finite_separated_cap_net d (descriptorMaskRadius_pos N σ b))).2.1 w
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
 theorem regularOuterList_subset_valid {d N : ℕ} (profile : ℝ → ℝ) {κ : ℝ}
    (hN : 0 < N) (hκ : 0 < κ) {c : ℕ} (hc : c ≤ N) :
    regularOuterList (d := d) profile N κ c ⊆ validDescriptors N := by
  intro b hb
  apply (mem_validDescriptors N b).mpr
  obtain rfl | hb := Finset.mem_insert.mp hb
  · exact ⟨Nat.zero_le c,hc⟩
  · exact policy_descriptor_valid _ (PlanarFalconer.sourcePolicyBlock_pos hN hκ) le_rfl
      (Finset.mem_filter.mp hb).1
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem regularOuterMask_measurable (Q : DyadicCube d) (ρ : Measure (Space d))
    (profile : ℝ → ℝ) (N : ℕ) (σ κ : ℝ) (c : ℕ) :
    Measurable (Function.uncurry (regularOuterMask Q ρ profile N σ κ c)) :=
  descriptorAmbientProduct_measurable ..
theorem regularOuterMask_bounds (Q : DyadicCube d) (ρ : Measure (Space d))
    (profile : ℝ → ℝ) (N : ℕ) (σ κ : ℝ) (c : ℕ) (x w : Space d) :
    regularOuterMask Q ρ profile N σ κ c x w ∈ Icc (0:ℝ) 1 := by
  unfold regularOuterMask descriptorAmbientProduct
  constructor
  · exact Finset.prod_nonneg (fun b _ => (descriptorAmbientMask_global_bounds Q ρ _ N σ _ 0 b _ x w).1)
  · exact Finset.prod_le_one
      (fun b _ => (descriptorAmbientMask_global_bounds Q ρ _ N σ _ 0 b _ x w).1)
      (fun b _ => (descriptorAmbientMask_global_bounds Q ρ _ N σ _ 0 b _ x w).2)
theorem uniform_regularOuterMask_restoration {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N → ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (profile : ℝ → ℝ),
      ∀ c ≤ N, ∀ (w₀ : Sphere d) (G : Set (Space d × Space d)) (x y : Space d),
      x ∈ Q.carrier → x ≠ y → (x,y) ∈ G →
      (x,y) ∉ allDescriptorTestBad w₀ Q ρ (fun u => profile (u/N)) N σ
        (PlanarFalconer.sourceSmoothingLevels σ κ) G →
      regularOuterMask Q ρ profile N σ κ c x (NormedSpace.normalize (x-y)) = 1 ∧
      regularOuterMask Q ρ profile N σ κ c x (NormedSpace.normalize (y-x)) = 1 := by
  have hJ := PlanarFalconer.sourceSmoothingLevels_pos hσ hκ
  obtain ⟨N₁,h₁⟩ := uniform_all_tests_restoration (d := d) hσ hJ
  obtain ⟨N₂,h₂⟩ := uniform_descriptorProduct_core (d := d) hσ hJ
  refine ⟨max N₁ N₂,?_⟩
  intro N hN hNp Q hQ ρ _ profile c hc w₀ G x y hx hxy hG hgood
  have hvalid := regularOuterList_subset_valid (d := d) profile hNp hκ hc
  constructor
  · exact h₁ N ((le_max_left _ _).trans hN) Q hQ ρ _ _ hvalid _
      (fun b _ => descriptorNets_cover d N σ b) w₀ G x y hx hxy hG hgood
  · have hh := h₂ N ((le_max_right _ _).trans hN) Q hQ ρ _ _
      (fun b hb => (mem_validDescriptors N b).mp (hvalid hb)) _
      (fun b _ => descriptorNets_cover d N σ b) 0 x hx (normalizeToSphere w₀ (y-x)) (by
        intro b hb
        by_contra hn
        exact hgood (mem_iUnion₂.mpr ⟨b,hvalid hb,hG,hn⟩))
    rw [← descriptorAmbientProduct_sphere] at hh
    simpa only [regularOuterMask,normalizeToSphere_coe_of_ne w₀ (sub_ne_zero.mpr hxy.symm)] using hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {X ι : Type} [MeasurableSpace X]
 theorem finitePartitionMask_measurable (F : Finset ι) (C : ι → Set X) (w : ι → X → ℝ)
    (hC : ∀ i ∈ F, MeasurableSet (C i)) (hw : ∀ i ∈ F, Measurable (w i)) :
    Measurable (finitePartitionMask F C w) :=
  Finset.measurable_sum F (fun i hi => (hw i hi).indicator (hC i hi))
omit [MeasurableSpace X] in
 theorem finitePartitionMask_on (F : Finset ι) (C : ι → Set X) (w : ι → X → ℝ)
    (hdis : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (C i) (C j))
    {i : ι} (hi : i ∈ F) {x : X} (hx : x ∈ C i) :
    finitePartitionMask F C w x = w i x := by
  classical
  unfold finitePartitionMask
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact indicator_of_mem hx _
  · intro j hj hji
    apply indicator_of_notMem
    intro hjx
    exact Set.disjoint_left.mp (hdis i hi j hj hji.symm) hx hjx
omit [MeasurableSpace X] in
 theorem finitePartitionMask_off (F : Finset ι) (C : ι → Set X) (w : ι → X → ℝ)
    {x : X} (hx : x ∉ ⋃ i ∈ F, C i) : finitePartitionMask F C w x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact indicator_of_notMem (fun hxi => hx (mem_iUnion₂.mpr ⟨i,hi,hxi⟩)) _
omit [MeasurableSpace X] in
 theorem finitePartitionMask_bounds (F : Finset ι) (C : ι → Set X) (w : ι → X → ℝ)
    (hdis : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (C i) (C j))
    (hw : ∀ i ∈ F, ∀ x, w i x ∈ Icc (0:ℝ) 1) (x : X) :
    finitePartitionMask F C w x ∈ Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ ⋃ i ∈ F, C i
  · obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
    rw [finitePartitionMask_on F C w hdis hi hxi]
    exact hw i hi x
  · rw [finitePartitionMask_off F C w hx]
    exact ⟨le_rfl,zero_le_one⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X ι : Type} [MeasurableSpace X]
theorem withDensity_finset_sum (π : Measure X) (F : Finset ι) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i ∈ F, Measurable (f i)) :
    π.withDensity (fun x => ∑ i ∈ F, f i x) = ∑ i ∈ F, π.withDensity (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    have he : (fun x => ∑ i ∈ insert a F, f i x) =
        f a + (fun x => ∑ i ∈ F, f i x) := by ext x; simp [ha]
    rw [he,withDensity_add_left (hf a (Finset.mem_insert_self a F)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),Finset.sum_insert ha]
theorem finitePartitionMask_weighted_measure (π : Measure X) (F : Finset ι)
    (C : ι → Set X) (w : X → ℝ) (v : ι → X → ℝ)
    (hC : ∀ i ∈ F, MeasurableSet (C i)) (hw : Measurable w)
    (hv : ∀ i ∈ F, Measurable (v i))
    (hw0 : ∀ x, 0 ≤ w x) (hv0 : ∀ i ∈ F, ∀ x, 0 ≤ v i x) :
    π.withDensity (fun x => ENNReal.ofReal (w x * finitePartitionMask F C v x)) =
      ∑ i ∈ F, (π.restrict (C i)).withDensity (fun x => ENNReal.ofReal (w x*v i x)) := by
  classical
  have he : (fun x => ENNReal.ofReal (w x * finitePartitionMask F C v x)) =
      (fun x => ∑ i ∈ F, (C i).indicator (fun y => ENNReal.ofReal (w y*v i y)) x) := by
    funext x
    rw [finitePartitionMask,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro i hi
      by_cases hx : x ∈ C i <;> simp [hx]
    · intro i hi
      exact mul_nonneg (hw0 x) (indicator_nonneg (fun y _ => hv0 i hi y) x)
  rw [he,withDensity_finset_sum π F
    (fun i x => (C i).indicator (fun y => ENNReal.ofReal (w y*v i y)) x)
    (fun i hi => ((hw.mul (hv i hi)).ennreal_ofReal.indicator (hC i hi)))]
  apply Finset.sum_congr rfl
  intro i hi
  exact withDensity_indicator (hC i hi) _
theorem finitePartitionMask_weighted_map (π : Measure X) (F : Finset ι)
    (C : ι → Set X) (w : X → ℝ) (v : ι → X → ℝ) (f : X → ℝ)
    (hC : ∀ i ∈ F, MeasurableSet (C i)) (hw : Measurable w)
    (hv : ∀ i ∈ F, Measurable (v i)) (hf : Measurable f)
    (hw0 : ∀ x, 0 ≤ w x) (hv0 : ∀ i ∈ F, ∀ x, 0 ≤ v i x) :
    (π.withDensity (fun x => ENNReal.ofReal (w x * finitePartitionMask F C v x))).map f =
      ∑ i ∈ F, ((π.restrict (C i)).withDensity (fun x => ENNReal.ofReal (w x*v i x))).map f := by
  rw [finitePartitionMask_weighted_measure π F C w v hC hw hv hw0 hv0,
    ← Measure.sum_coe_finset,Measure.map_sum hf.aemeasurable]
  exact Measure.sum_coe_finset F
    (fun i => ((π.restrict (C i)).withDensity (fun x => ENNReal.ofReal (w x*v i x))).map f)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
 theorem filteredEndpointDistance_product_sum {ι : Type} [Fintype ι]
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A D : ι → Set (Space d))
    (hm : ∀ i, MeasurableSet (A i) ∧ MeasurableSet (D i))
    (hd : Pairwise fun i j => Disjoint (A i ×ˢ D i) (A j ×ˢ D j))
    (B C : Space d → Space d → ℝ) :
    filteredEndpointDistance μ ν (⋃ i, A i ×ˢ D i) B C =
      ∑ i, endpointWeightedDistance (μ.restrict (A i)) (ν.restrict (D i)) 1 1 1 B C := by
  classical
  unfold filteredEndpointDistance endpointWeightedDistance
  simp only [inv_one,one_mul]
  rw [finite_product_restriction μ ν A D hm hd,← Measure.sum_fintype,
    withDensity_sum,Measure.map_sum (by fun_prop),Measure.sum_fintype]
end Falconer
end OAI
end

theorem _falc_cut_5_proved : FalcCut5 := {
  t0 := OAI.Falconer.descriptorNets_cover
  t1 := OAI.Falconer.endpointWeightedDistance_finite
  t2 := OAI.Falconer.eventual_descriptor_pair_shell_regime
  t3 := OAI.Falconer.eventual_scalar_shell_error_budget
  t4 := OAI.Falconer.eventual_two_profile_root_shell_cost
  t5 := OAI.Falconer.exists_transverse_row_frame
  t6 := OAI.Falconer.exists_two_profile_masked_shell_order
  t7 := OAI.Falconer.exists_uniform_outer_angular_decay
  t8 := OAI.Falconer.exists_unit_axis_isometry
  t9 := OAI.Falconer.filteredEndpointDistance_product_sum
  t10 := OAI.Falconer.finitePartitionMask_bounds
  t11 := OAI.Falconer.finitePartitionMask_measurable
  t12 := OAI.Falconer.finitePartitionMask_on
  t13 := OAI.Falconer.finitePartitionMask_weighted_map
  t14 := OAI.Falconer.frozen_radial_tube_error
  t15 := OAI.Falconer.gaussianLocalBandConstant_pos
  t16 := OAI.Falconer.gaussianPointMass_integrated
  t17 := OAI.Falconer.gaussianPointMass_measurable
  t18 := OAI.Falconer.gaussianPointSliceMeasure_finite
  t19 := OAI.Falconer.gaussianPointSliceMeasure_univ
  t20 := OAI.Falconer.gaussianPointSlice_close_identity
  t21 := OAI.Falconer.gaussianRowNeighborhood_measurable
  t22 := OAI.Falconer.gaussian_controlled_incidence_mean_lower
  t23 := OAI.Falconer.gaussian_direction_band_kernel_distance
  t24 := OAI.Falconer.gaussian_point_band_kernel_difference
  t25 := OAI.Falconer.gaussian_point_close_average
  t26 := OAI.Falconer.gaussian_point_pair_kernel
  t27 := OAI.Falconer.linearIsometryEquiv_normalize_sub
  t28 := OAI.Falconer.normalize_dist_le_twice
  t29 := OAI.Falconer.normalize_distance_scaled
  t30 := OAI.Falconer.perpendicular_normalize_self
  t31 := OAI.Falconer.planarSlope_small_of_axis_close
  t32 := OAI.Falconer.planar_slope_ball_subset
  t33 := OAI.Falconer.planar_tube_strip
  t34 := OAI.Falconer.regularOuterMask_bounds
  t35 := OAI.Falconer.regularOuterMask_measurable
  t36 := OAI.Falconer.reverseNorthRotation_cap_norm
  t37 := OAI.Falconer.row_kernel_finrank
  t38 := OAI.Falconer.row_kernel_projection_bound
  t39 := OAI.Falconer.slicePointCoordinates_continuous
  t40 := OAI.Falconer.transverse_frame_chart_bound
  t41 := OAI.Falconer.uniform_regularOuterMask_restoration
  t42 := OAI.Falconer.uniform_two_profile_derivatives
}
end

theorem OMA.solution : OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _c0 _c1 _c2 _c3 _c4; exact @_falc_cut_5_proved _c0 _c1 _c2 _c3 _c4
